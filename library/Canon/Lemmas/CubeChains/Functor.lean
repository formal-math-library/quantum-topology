/-
The strictly unitary lax functor on the cube determined by a coherent swap quiver.
-/
import Canon.Lemmas.CubeChains.Cube
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Burnside.Cube
import Mathlib.SetTheory.Cardinal.Finite
import Canon.Lemmas.Burnside.CubeOrder

/-!
# The functor on the cube of a coherent swap quiver

Let `X v` be a finite set for every vertex `v` of the cube `{0,1}^n` and let `Q` be a coherent
swap quiver on the pairs `(v, x)` in which the support of `(v, x)` is the set of coordinates of
`v` equal to `1`.  The correspondences of chains modulo swaps and their composition bijections
(`CubeChains.corr`, `CubeChains.corrComp`) are the data of Lemma 4.4 of Lawson, Lipshitz and
Sarkar, *Khovanov homotopy type, Burnside category, and products*; this file feeds them to
`PosetLax.Data.toFunctor` and reads off what the resulting functor does on the edges and on
the two-dimensional faces of the cube.

## Main definitions

* `CubeChains.cubeFunctor`: the resulting lax functor on the cube category, strictly unitary,
  with values in the Burnside category.

## Main results

* `CubeChains.card_fibre_cubeFunctor_map`: along an edge, the elements of its correspondence
  with given source and target are as many as the arrows of the quiver.
* `CubeChains.swap_of_cubeFunctor_mapComp_eq`: on a two-dimensional face, two composable pairs
  through the two middle vertices that have the same composite are exchanged by the swap.
* `CubeChains.card_fibre_cubeFunctor_map_update`,
  `CubeChains.swap_of_cubeFunctor_mapComp_eq_update`: the same two results for the edge and
  the face obtained by changing one or two coordinates of a vertex from `0` to `1`.
* `CubeChains.discreteFunctor`: the functor of the quiver without arrows.
-/

universe u

open CategoryTheory

namespace CubeChains

attribute [local instance] Burnside.Cube.homOrder

variable {n : ℕ} {X : (Fin n → Bool) → Type u} [∀ v, Finite (X v)]
  {Q : SwapQuiver.{u, u, 0} (CubeOb X) (Fin n)} [∀ p q, Finite (Q.Hom p q)]

/-- The data of Lemma 4.4 of Lawson, Lipshitz and Sarkar for a coherent swap quiver on the
cube: the sets `X v`, the correspondences of chains modulo swaps and the bijections given by
concatenation. -/
noncomputable def cubeData (coh : Q.IsCoherent)
    (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1) :
    PosetLax.Data (Burnside.Cube n) Burnside.FiniteSet.{u} where
  obj v := ob X v.vertex
  map {a b} _ := corr Q coh a.vertex b.vertex
  mapComp {_ _ _} h₁ h₂ := corrComp coh hsupp (le_of_lt h₂) (le_of_lt h₁)
  assoc {_ _ _ _} h₁ h₂ h₃ :=
    corrComp_assoc coh hsupp (le_of_lt h₃) (le_of_lt h₂) (le_of_lt h₁)

/-- The lax functor on the cube category, strictly unitary and with values in the Burnside
category, that a coherent swap quiver on the cube determines. -/
noncomputable def cubeFunctor (coh : Q.IsCoherent)
    (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u} :=
  (cubeData coh hsupp).toFunctor

/-- The functor sends a morphism between two different vertices to the correspondence of
chains modulo swaps. -/
theorem cubeFunctor_map (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    {a b : LocallyDiscrete (Burnside.Cube n)} (f : a ⟶ b) (h : a.as < b.as) :
    (cubeFunctor coh hsupp).map f = corr Q coh a.as.vertex b.as.vertex :=
  (cubeData coh hsupp).toFunctor_map_of_lt f h

/-- A morphism of the cube category between vertices whose supports have different sizes
lies over a strict inequality. -/
theorem lt_of_hom_of_card {a b : LocallyDiscrete (Burnside.Cube n)} (f : a ⟶ b)
    (h : (vsupp a.as.vertex).card = (vsupp b.as.vertex).card + 1) : a.as < b.as := by
  refine lt_of_le_of_ne (leOfHom f.as) ?_
  intro e
  rw [e] at h
  omega

/-- Changing a coordinate of a vertex from `0` to `1` adds it to the support. -/
theorem card_vsupp_update {s : Fin n → Bool} {c : Fin n} (hc : s c = false) :
    (vsupp (Function.update s c true)).card = (vsupp s).card + 1 := by
  have h : vsupp (Function.update s c true) = insert c (vsupp s) := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp
    · simp [hi]
  rw [h, Finset.card_insert_of_notMem]
  simp [hc]

/-- Across an edge of the cube, the elements of a correspondence of chains with given source
and target are as many as the arrows of the quiver between them. -/
theorem card_fibre_corr (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    {u w : Fin n → Bool} (h : (vsupp u).card = (vsupp w).card + 1)
    (A : ob X u ⟶ ob X w) (hA : A = corr Q coh u w) (x : X u) (y : X w) :
    Nat.card {t : Burnside.Correspondence.carrier A //
        Burnside.Correspondence.source A t = x ∧ Burnside.Correspondence.target A t = y} =
      Nat.card (Q.Hom ⟨u, x⟩ ⟨w, y⟩) := by
  subst hA
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun a => ⟨(⟨x, y, SwapQuiver.single a⟩ : CorrCarrier Q coh u w), rfl, rfl⟩) ⟨?_, ?_⟩)
  · intro a a' e
    have e' := congrArg Subtype.val e
    exact SwapQuiver.single_injective coh ((corr_mk_eq_iff coh).mp e')
  · rintro ⟨⟨x', y', γ⟩, hx, hy⟩
    have hx' : x' = x := hx
    have hy' : y' = y := hy
    subst hx' hy'
    obtain ⟨a, rfl⟩ := SwapQuiver.single_surjective coh (by rw [hsupp, hsupp]; exact h) γ
    exact ⟨a, rfl⟩

/-- **The functor on edges.** Along an edge of the cube, the elements of the correspondence
of the functor with source `x` and target `y` are as many as the arrows of the quiver from
`x` to `y`. -/
theorem card_fibre_cubeFunctor_map (coh : Q.IsCoherent)
    (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1) {a b : LocallyDiscrete (Burnside.Cube n)}
    (f : a ⟶ b) (h : (vsupp a.as.vertex).card = (vsupp b.as.vertex).card + 1)
    (x : X a.as.vertex) (y : X b.as.vertex) :
    Nat.card {t : ((cubeFunctor coh hsupp).map f).carrier //
        ((cubeFunctor coh hsupp).map f).source t = x ∧
          ((cubeFunctor coh hsupp).map f).target t = y} =
      Nat.card (Q.Hom ⟨a.as.vertex, x⟩ ⟨b.as.vertex, y⟩) :=
  card_fibre_corr coh hsupp h _ (cubeFunctor_map coh hsupp f (lt_of_hom_of_card f h)) x y

/-- Two composable pairs of chains across the two sides of a two-dimensional face of the cube
that have the same concatenation are exchanged by the swap: the pairs consist of arrows, and
the swap of the first pair passes through the middle element of the second. -/
theorem swap_of_compFun_eq (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    {t m₁ m₂ b : Fin n → Bool}
    (h₁ : (vsupp t).card = (vsupp m₁).card + 1) (h₂ : (vsupp m₁).card = (vsupp b).card + 1)
    (h₃ : (vsupp t).card = (vsupp m₂).card + 1) (h₄ : (vsupp m₂).card = (vsupp b).card + 1)
    (hne : m₁ ≠ m₂) (p : CompCarrier Q coh t m₁ b) (q : CompCarrier Q coh t m₂ b)
    (h : compFun coh t m₁ b p = compFun coh t m₂ b q) :
    ∃ (α : Q.Hom ⟨t, p.1.2.1⟩ ⟨m₁, p.1.2.2.1⟩) (β : Q.Hom ⟨m₁, p.1.2.2.1⟩ ⟨b, p.1.1.2.1⟩),
      (Q.swap α β).1 = ⟨m₂, q.1.2.2.1⟩ := by
  revert h
  refine comp_carrier_ind coh t m₁ b
    (motive := fun p => compFun coh t m₁ b p = compFun coh t m₂ b q →
      ∃ (α : Q.Hom ⟨t, p.1.2.1⟩ ⟨m₁, p.1.2.2.1⟩) (β : Q.Hom ⟨m₁, p.1.2.2.1⟩ ⟨b, p.1.1.2.1⟩),
        (Q.swap α β).1 = ⟨m₂, q.1.2.2.1⟩)
    (fun x y z f g => ?_) p
  refine comp_carrier_ind coh t m₂ b
    (motive := fun q => compFun coh t m₁ b ⟨(⟨y, z, g⟩, ⟨x, y, f⟩), rfl⟩ =
        compFun coh t m₂ b q →
      ∃ (α : Q.Hom ⟨t, x⟩ ⟨m₁, y⟩) (β : Q.Hom ⟨m₁, y⟩ ⟨b, z⟩),
        (Q.swap α β).1 = ⟨m₂, q.1.2.2.1⟩)
    (fun x' y' z' f' g' => ?_) q
  intro h
  rw [compFun_mk, compFun_mk] at h
  obtain ⟨rfl, rfl⟩ := corr_mk_eq coh h
  rw [corr_mk_eq_iff coh] at h
  obtain ⟨α, rfl⟩ := SwapQuiver.single_surjective coh (by rw [hsupp, hsupp]; exact h₁) f
  obtain ⟨β, rfl⟩ := SwapQuiver.single_surjective coh (by rw [hsupp, hsupp]; exact h₂) g
  obtain ⟨α', rfl⟩ := SwapQuiver.single_surjective coh (by rw [hsupp, hsupp]; exact h₃) f'
  obtain ⟨β', rfl⟩ := SwapQuiver.single_surjective coh (by rw [hsupp, hsupp]; exact h₄) g'
  refine ⟨α, β, ?_⟩
  have e₁ : vsupp m₁ = (vsupp t).erase (Q.letter α) := by
    have := coh.supp_tgt α
    rwa [hsupp, hsupp] at this
  have e₂ : vsupp b = (vsupp m₁).erase (Q.letter β) := by
    have := coh.supp_tgt β
    rwa [hsupp, hsupp] at this
  have e₃ : vsupp m₂ = (vsupp t).erase (Q.letter α') := by
    have := coh.supp_tgt α'
    rwa [hsupp, hsupp] at this
  have e₄ : vsupp b = (vsupp m₂).erase (Q.letter β') := by
    have := coh.supp_tgt β'
    rwa [hsupp, hsupp] at this
  have m₃ : Q.letter α' ∈ vsupp t := by
    have := coh.letter_mem α'
    rwa [hsupp] at this
  have hαα' : Q.letter α ≠ Q.letter α' := by
    intro e
    apply hne
    apply vsupp_injective
    rw [e₁, e₃, e]
  have hα'β : Q.letter α' = Q.letter β := by
    by_contra hcon
    have hm₁ : Q.letter α' ∈ vsupp m₁ := by
      rw [e₁]
      exact Finset.mem_erase.mpr ⟨fun e => hαα' e.symm, m₃⟩
    have hb : Q.letter α' ∈ vsupp b := by
      rw [e₂]
      exact Finset.mem_erase.mpr ⟨hcon, hm₁⟩
    rw [e₄, e₃] at hb
    exact Finset.notMem_erase _ _ (Finset.mem_of_mem_erase hb)
  have hq₀ : Q.supp (Q.swap α β).1 = Q.supp ⟨m₂, y'⟩ := by
    rw [coh.supp_tgt (Q.swap α β).2.1, coh.letter_swap_fst, hsupp, hsupp, e₃, hα'β]
  have key := SwapQuiver.compQ_inj coh _ (SwapQuiver.single (Q.swap α β).2.1)
    (SwapQuiver.single (Q.swap α β).2.2) (SwapQuiver.single α') (SwapQuiver.single β') rfl hq₀
    ((SwapQuiver.single_compQ_single_swap α β).trans h)
  exact (Sigma.mk.inj_iff.mp key).1

/-- The statement of `swap_of_compFun_eq` for correspondences and bijections that are equal to
the correspondences of chains and to the concatenation bijections. -/
theorem swap_of_toEquiv_eq (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    {t m₁ m₂ b : Fin n → Bool}
    (h₁ : (vsupp t).card = (vsupp m₁).card + 1) (h₂ : (vsupp m₁).card = (vsupp b).card + 1)
    (h₃ : (vsupp t).card = (vsupp m₂).card + 1) (h₄ : (vsupp m₂).card = (vsupp b).card + 1)
    (hne : m₁ ≠ m₂) (hm₁ : ∀ i, m₁ i ≤ t i) (hb₁ : ∀ i, b i ≤ m₁ i) (hm₂ : ∀ i, m₂ i ≤ t i)
    (hb₂ : ∀ i, b i ≤ m₂ i)
    (A₁ : ob X t ⟶ ob X m₁) (A₂ : ob X m₁ ⟶ ob X b) (B₁ : ob X t ⟶ ob X m₂)
    (B₂ : ob X m₂ ⟶ ob X b) (C : ob X t ⟶ ob X b) (φ : A₁ ≫ A₂ ⟶ C) (ψ : B₁ ≫ B₂ ⟶ C)
    (eA₁ : A₁ = corr Q coh t m₁) (eA₂ : A₂ = corr Q coh m₁ b) (eB₁ : B₁ = corr Q coh t m₂)
    (eB₂ : B₂ = corr Q coh m₂ b) (eC : C = corr Q coh t b)
    (eφ : HEq φ (corrComp coh hsupp hb₁ hm₁)) (eψ : HEq ψ (corrComp coh hsupp hb₂ hm₂))
    (p : Burnside.Correspondence.carrier (A₁ ≫ A₂))
    (q : Burnside.Correspondence.carrier (B₁ ≫ B₂))
    (h : Burnside.Correspondence.Hom.toEquiv φ p = Burnside.Correspondence.Hom.toEquiv ψ q) :
    ∃ (α : Q.Hom ⟨t, Burnside.Correspondence.source A₁ p.1.2⟩
          ⟨m₁, Burnside.Correspondence.target A₁ p.1.2⟩)
      (β : Q.Hom ⟨m₁, Burnside.Correspondence.target A₁ p.1.2⟩
          ⟨b, Burnside.Correspondence.target A₂ p.1.1⟩),
      (Q.swap α β).1 = ⟨m₂, Burnside.Correspondence.target B₁ q.1.2⟩ := by
  subst eA₁ eA₂ eB₁ eB₂ eC
  obtain rfl := eq_of_heq eφ
  obtain rfl := eq_of_heq eψ
  exact swap_of_compFun_eq coh hsupp h₁ h₂ h₃ h₄ hne p q h

/-- **The functor on two-dimensional faces.** Let `t`, `m₁`, `m₂`, `b` be the top, the two
middle and the bottom vertices of a two-dimensional face of the cube.  If a composable pair
`p` through `m₁` and a composable pair `q` through `m₂` are sent to the same element by the
two composition bijections of the functor, then `p` consists of two arrows of the quiver
whose swap passes through the middle element of `q`. -/
theorem swap_of_cubeFunctor_mapComp_eq (coh : Q.IsCoherent)
    (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1) {t m₁ m₂ b : Burnside.Cube n}
    (h₁ : (vsupp t.vertex).card = (vsupp m₁.vertex).card + 1)
    (h₂ : (vsupp m₁.vertex).card = (vsupp b.vertex).card + 1)
    (h₃ : (vsupp t.vertex).card = (vsupp m₂.vertex).card + 1)
    (h₄ : (vsupp m₂.vertex).card = (vsupp b.vertex).card + 1) (hne : m₁ ≠ m₂)
    (f₁ : (⟨t⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨m₁⟩)
    (f₂ : (⟨m₁⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨b⟩)
    (g₁ : (⟨t⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨m₂⟩)
    (g₂ : (⟨m₂⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨b⟩)
    (p : ((cubeFunctor coh hsupp).map f₁ ≫ (cubeFunctor coh hsupp).map f₂).carrier)
    (q : ((cubeFunctor coh hsupp).map g₁ ≫ (cubeFunctor coh hsupp).map g₂).carrier)
    (h : ((cubeFunctor coh hsupp).mapComp f₁ f₂).toEquiv p =
      ((cubeFunctor coh hsupp).mapComp g₁ g₂).toEquiv q) :
    ∃ (α : Q.Hom ⟨t.vertex, ((cubeFunctor coh hsupp).map f₁).source p.1.2⟩
          ⟨m₁.vertex, ((cubeFunctor coh hsupp).map f₁).target p.1.2⟩)
      (β : Q.Hom ⟨m₁.vertex, ((cubeFunctor coh hsupp).map f₁).target p.1.2⟩
          ⟨b.vertex, ((cubeFunctor coh hsupp).map f₂).target p.1.1⟩),
      (Q.swap α β).1 = ⟨m₂.vertex, ((cubeFunctor coh hsupp).map g₁).target q.1.2⟩ := by
  have l₁ := lt_of_hom_of_card f₁ h₁
  have l₂ := lt_of_hom_of_card f₂ h₂
  have l₃ := lt_of_hom_of_card g₁ h₃
  have l₄ := lt_of_hom_of_card g₂ h₄
  exact swap_of_toEquiv_eq coh hsupp h₁ h₂ h₃ h₄ (fun e => hne (congrArg Burnside.Cube.mk e))
    (le_of_lt l₁) (le_of_lt l₂) (le_of_lt l₃) (le_of_lt l₄)
    ((cubeFunctor coh hsupp).map f₁) ((cubeFunctor coh hsupp).map f₂)
    ((cubeFunctor coh hsupp).map g₁) ((cubeFunctor coh hsupp).map g₂)
    ((cubeFunctor coh hsupp).map (f₁ ≫ f₂)) ((cubeFunctor coh hsupp).mapComp f₁ f₂)
    ((cubeFunctor coh hsupp).mapComp g₁ g₂)
    (cubeFunctor_map coh hsupp f₁ l₁) (cubeFunctor_map coh hsupp f₂ l₂)
    (cubeFunctor_map coh hsupp g₁ l₃) (cubeFunctor_map coh hsupp g₂ l₄)
    (cubeFunctor_map coh hsupp (f₁ ≫ f₂) (l₁.trans l₂))
    ((cubeData coh hsupp).toFunctor_mapComp_heq f₁ f₂ l₁ l₂)
    ((cubeData coh hsupp).toFunctor_mapComp_heq g₁ g₂ l₃ l₄) p q h

/-- Changing two coordinates of a vertex from `0` to `1`, one after the other, adds one element
to the support each time, whatever the order. -/
theorem card_vsupp_update_update {s : Fin n → Bool} {a b : Fin n} (hab : a ≠ b)
    (ha : s a = false) (hb : s b = false) :
    (vsupp (Function.update (Function.update s a true) b true)).card =
        (vsupp (Function.update s a true)).card + 1 ∧
      (vsupp (Function.update (Function.update s a true) b true)).card =
        (vsupp (Function.update s b true)).card + 1 := by
  refine ⟨card_vsupp_update (by rw [Function.update_of_ne (Ne.symm hab), hb]), ?_⟩
  rw [Function.update_comm hab]
  exact card_vsupp_update (by rw [Function.update_of_ne hab, ha])

/-- **The functor on the edge at a coordinate.** Let the vertex `s` have the coordinate `c`
equal to `0`.  The elements of the correspondence of the edge from `s + c` to `s` with source
`x` and target `y` are as many as the arrows of the quiver from `x` to `y`. -/
theorem card_fibre_cubeFunctor_map_update (coh : Q.IsCoherent)
    (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1) {s : Fin n → Bool} {c : Fin n}
    (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨⟨s⟩⟩)
    (x : X (Function.update s c true)) (y : X s) :
    Nat.card {t : ((cubeFunctor coh hsupp).map f).carrier //
        ((cubeFunctor coh hsupp).map f).source t = x ∧
          ((cubeFunctor coh hsupp).map f).target t = y} =
      Nat.card (Q.Hom ⟨Function.update s c true, x⟩ ⟨s, y⟩) :=
  card_fibre_cubeFunctor_map coh hsupp f (card_vsupp_update hc) x y

/-- **The functor on the face at two coordinates.** Let the vertex `s` have the coordinates
`a ≠ b` equal to `0`.  If a composable pair `p` through `s + a` and a composable pair `q`
through `s + b` are sent to the same element by the two composition bijections of the functor,
then `p` consists of two arrows of the quiver whose swap passes through the middle element of
`q`. -/
theorem swap_of_cubeFunctor_mapComp_eq_update (coh : Q.IsCoherent)
    (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1) {s : Fin n → Bool} {a b : Fin n}
    (hab : a ≠ b) (ha : s a = false) (hb : s b = false)
    (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨⟨Function.update s a true⟩⟩)
    (f₂ : (⟨⟨Function.update s a true⟩⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨⟨s⟩⟩)
    (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨⟨Function.update s b true⟩⟩)
    (g₂ : (⟨⟨Function.update s b true⟩⟩ : LocallyDiscrete (Burnside.Cube n)) ⟶ ⟨⟨s⟩⟩)
    (p : ((cubeFunctor coh hsupp).map f₁ ≫ (cubeFunctor coh hsupp).map f₂).carrier)
    (q : ((cubeFunctor coh hsupp).map g₁ ≫ (cubeFunctor coh hsupp).map g₂).carrier)
    (h : ((cubeFunctor coh hsupp).mapComp f₁ f₂).toEquiv p =
      ((cubeFunctor coh hsupp).mapComp g₁ g₂).toEquiv q) :
    ∃ (α : Q.Hom ⟨Function.update (Function.update s a true) b true,
            ((cubeFunctor coh hsupp).map f₁).source p.1.2⟩
          ⟨Function.update s a true, ((cubeFunctor coh hsupp).map f₁).target p.1.2⟩)
      (β : Q.Hom ⟨Function.update s a true, ((cubeFunctor coh hsupp).map f₁).target p.1.2⟩
          ⟨s, ((cubeFunctor coh hsupp).map f₂).target p.1.1⟩),
      (Q.swap α β).1 =
        ⟨Function.update s b true, ((cubeFunctor coh hsupp).map g₁).target q.1.2⟩ := by
  have hc := card_vsupp_update_update hab ha hb
  have hne : (⟨Function.update s a true⟩ : Burnside.Cube n) ≠ ⟨Function.update s b true⟩ := by
    intro e
    have e' : Function.update s a true a = Function.update s b true a :=
      congrFun (congrArg Burnside.Cube.vertex e) a
    rw [Function.update_self, Function.update_of_ne hab, ha] at e'
    exact Bool.noConfusion e'
  exact swap_of_cubeFunctor_mapComp_eq coh hsupp
    (t := ⟨Function.update (Function.update s a true) b true⟩) (m₁ := ⟨Function.update s a true⟩)
    (m₂ := ⟨Function.update s b true⟩) (b := ⟨s⟩) hc.1 (card_vsupp_update ha) hc.2
    (card_vsupp_update hb) hne f₁ f₂ g₁ g₂ p q h

/-! ### The functor without arrows -/

section Discrete

variable (X)

/-- The swap quiver on the cube that has no arrows at all. -/
def discreteQuiver : SwapQuiver.{u, u, 0} (CubeOb X) (Fin n) where
  Hom _ _ := PEmpty
  letter a := a.elim
  supp p := vsupp p.1
  swap a _ := a.elim

omit [∀ v, Finite (X v)] in
/-- The quiver without arrows is coherent: its laws speak about arrows only. -/
theorem discreteQuiver_isCoherent : (discreteQuiver X).IsCoherent :=
  ⟨fun a => a.elim, fun a => a.elim, fun a _ => a.elim, fun a _ => a.elim, fun a _ => a.elim,
    fun t => t.2.2.1.elim⟩

instance discreteQuiver_finite (p q : CubeOb X) : Finite ((discreteQuiver X).Hom p q) :=
  inferInstanceAs (Finite PEmpty)

/-- The functor on the cube with the sets `X v` at the vertices and empty correspondences
between different vertices. -/
noncomputable def discreteFunctor :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u} :=
  cubeFunctor (discreteQuiver_isCoherent X) fun _ => rfl

/-- The functor without arrows sends a morphism between two different vertices to an empty
correspondence. -/
theorem isEmpty_discreteFunctor_map {a b : LocallyDiscrete (Burnside.Cube n)} (f : a ⟶ b)
    (h : a.as ≠ b.as) : IsEmpty ((discreteFunctor X).map f).carrier := by
  have e := cubeFunctor_map (discreteQuiver_isCoherent X) (fun _ => rfl) f
    (lt_of_le_of_ne (leOfHom f.as) h)
  unfold discreteFunctor
  rw [e]
  refine ⟨fun t => ?_⟩
  obtain ⟨x, y, γ⟩ := t
  induction γ using SwapQuiver.HomQ.ind with | h c => ?_
  have key : ∀ {p r : CubeOb X}, (discreteQuiver X).Chain p r → p = r := by
    intro p r c
    cases c with
    | nil => rfl
    | cons a _ => exact a.elim
  have hv := congrArg Sigma.fst (key c)
  exact h (by
    obtain ⟨⟨u⟩⟩ := a
    obtain ⟨⟨w⟩⟩ := b
    exact congrArg Burnside.Cube.mk hv)

end Discrete

end CubeChains
