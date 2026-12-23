/-
Correspondences over the cube from a coherent swap quiver.
-/
import Canon.Lemmas.CubeChains.SwapQuiver
import Canon.Burnside.Bicategory

/-!
# From a decorated cube to correspondences with associative composition

Let `X v` be a finite set for every vertex `v` of the cube `{0,1}^n`, and let `Q` be a
coherent swap quiver on the pairs `(v, x)` with `x ∈ X v` in which the support of `(v, x)`
is the set of coordinates of `v` equal to `1`.  (Think of arrows as the elements of
correspondences on the edges of the cube and of the swap as bijections on its
two-dimensional faces, subject to the hexagon condition on three-dimensional faces.)

This file builds, for all vertices `u` and `w`, the correspondence `corr u w` from `X u` to
`X w` of chains modulo swaps, and the bijections `corr v w ∘ corr u v ≅ corr u w` for
`w ≤ v ≤ u`, and proves the associativity of these bijections, which is condition (CF-1)
of Lemma 4.4 of Lawson, Lipshitz and Sarkar.
-/

universe u

open CategoryTheory

namespace CubeChains

variable {n : ℕ}

/-- The set of coordinates of a vertex of the cube that are equal to `1`. -/
def vsupp (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i = true

/-- A coordinate lies in the support of a vertex iff it is equal to `1` there. -/
@[simp]
theorem mem_vsupp {v : Fin n → Bool} {i : Fin n} : i ∈ vsupp v ↔ v i = true := by
  simp [vsupp]

/-- A vertex is determined by its support. -/
theorem vsupp_injective : Function.Injective (vsupp : (Fin n → Bool) → Finset (Fin n)) := by
  intro v w h
  funext i
  have h1 : i ∈ vsupp v ↔ i ∈ vsupp w := by rw [h]
  simp only [mem_vsupp] at h1
  cases hv : v i <;> cases hw : w i <;> simp_all

/-- The support is monotone in the vertex. -/
theorem vsupp_subset_iff {v w : Fin n → Bool} : vsupp v ⊆ vsupp w ↔ ∀ i, v i ≤ w i := by
  constructor
  · intro h i
    have := @h i
    simp only [mem_vsupp] at this
    cases hv : v i <;> cases hw : w i <;> simp_all
  · intro h i hi
    have h' := h i
    simp only [mem_vsupp] at hi ⊢
    rw [hi] at h'
    cases hw : w i
    · rw [hw] at h'
      exact absurd h' (by decide)
    · rfl

/-- The pairs of a vertex of the cube and an element of the set attached to it. -/
abbrev CubeOb (X : (Fin n → Bool) → Type u) : Type u :=
  (v : Fin n → Bool) × X v

section

variable (X : (Fin n → Bool) → Type u) [∀ v, Finite (X v)]
  (Q : SwapQuiver.{u, u, 0} (CubeOb X) (Fin n)) [∀ p q, Finite (Q.Hom p q)]

/-- The set attached to a vertex, as an object of the Burnside category. -/
abbrev ob (v : Fin n → Bool) : Burnside.FiniteSet.{u} :=
  ⟨X v, inferInstance⟩

variable {X}

/-- The correspondence from `X u` to `X w` of chains of arrows modulo swaps. -/
abbrev corr (coh : Q.IsCoherent) (u w : Fin n → Bool) : ob X u ⟶ ob X w :=
  show Burnside.Correspondence (ob X u) (ob X w) from
  { carrier := (x : X u) × (y : X w) × Q.HomQ ⟨u, x⟩ ⟨w, y⟩
    finite :=
      have := fun p r => SwapQuiver.finite_homQ coh p r
      inferInstance
    source := fun a => a.1
    target := fun a => a.2.1 }

/-- The underlying set of the correspondence of chains. -/
abbrev CorrCarrier (coh : Q.IsCoherent) (u w : Fin n → Bool) : Type u :=
  Burnside.Correspondence.carrier (corr Q coh u w)

/-- The underlying set of the composite of two correspondences of chains. -/
abbrev CompCarrier (coh : Q.IsCoherent) (u v w : Fin n → Bool) : Type u :=
  Burnside.Correspondence.carrier (corr Q coh u v ≫ corr Q coh v w)

variable {Q}

omit [∀ v, Finite (X v)] [∀ p q, Finite (Q.Hom p q)] in
/-- Two elements of a correspondence of chains are equal iff their components are. -/
theorem corr_mk_eq_iff (coh : Q.IsCoherent) {u w : Fin n → Bool} {x : X u} {y : X w}
    {γ γ' : Q.HomQ ⟨u, x⟩ ⟨w, y⟩} :
    (⟨x, y, γ⟩ : CorrCarrier Q coh u w) = ⟨x, y, γ'⟩ ↔ γ = γ' := by
  constructor
  · intro h
    have h1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  · rintro rfl
    rfl

omit [∀ v, Finite (X v)] [∀ p q, Finite (Q.Hom p q)] in
/-- Equal elements of a correspondence of chains have equal sources and targets. -/
theorem corr_mk_eq (coh : Q.IsCoherent) {u w : Fin n → Bool} {x x' : X u} {y y' : X w}
    {γ : Q.HomQ ⟨u, x⟩ ⟨w, y⟩} {γ' : Q.HomQ ⟨u, x'⟩ ⟨w, y'⟩}
    (h : (⟨x, y, γ⟩ : CorrCarrier Q coh u w) = ⟨x', y', γ'⟩) : x = x' ∧ y = y' := by
  have h1 := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h2⟩ := h1
  exact ⟨rfl, (Sigma.mk.inj_iff.mp (eq_of_heq h2)).1⟩

/-- Concatenation of chains, as a map from the composite of two of the correspondences to
the third. -/
def compFun (coh : Q.IsCoherent) (u v w : Fin n → Bool) (p : CompCarrier Q coh u v w) :
    CorrCarrier Q coh u w :=
  ⟨p.1.2.1, p.1.1.2.1,
    SwapQuiver.compQ (Eq.mp (congrArg (fun y => Q.HomQ ⟨u, p.1.2.1⟩ ⟨v, y⟩) p.2) p.1.2.2.2)
      p.1.1.2.2⟩

/-- `compFun` on a pair of classes of chains with the same middle element. -/
theorem compFun_mk (coh : Q.IsCoherent) (u v w : Fin n → Bool) (x : X u) (y : X v) (z : X w)
    (f : Q.HomQ ⟨u, x⟩ ⟨v, y⟩) (g : Q.HomQ ⟨v, y⟩ ⟨w, z⟩) :
    compFun coh u v w ⟨(⟨y, z, g⟩, ⟨x, y, f⟩), rfl⟩ =
      (⟨x, z, SwapQuiver.compQ f g⟩ : CorrCarrier Q coh u w) :=
  rfl

/-- Every element of the composite of two of the correspondences is a pair of classes of
chains with the same middle element. -/
theorem comp_carrier_ind (coh : Q.IsCoherent) (u v w : Fin n → Bool)
    {motive : CompCarrier Q coh u v w → Prop}
    (h : ∀ (x : X u) (y : X v) (z : X w) (f : Q.HomQ ⟨u, x⟩ ⟨v, y⟩) (g : Q.HomQ ⟨v, y⟩ ⟨w, z⟩),
      motive ⟨(⟨y, z, g⟩, ⟨x, y, f⟩), rfl⟩)
    (p : CompCarrier Q coh u v w) : motive p := by
  obtain ⟨⟨⟨y', z, g⟩, ⟨x, y, f⟩⟩, hp⟩ := p
  have hy : y = y' := hp
  subst hy
  exact h x y z f g

/-- Concatenation is injective on the composite of two of the correspondences: a class of
chains factors in at most one way through a vertex. -/
theorem compFun_injective (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    (u v w : Fin n → Bool) : Function.Injective (compFun coh u v w) := by
  intro p p'
  refine comp_carrier_ind coh u v w
    (motive := fun p => compFun coh u v w p = compFun coh u v w p' → p = p')
    (fun x y z f g => ?_) p
  refine comp_carrier_ind coh u v w
    (motive := fun p' => compFun coh u v w ⟨(⟨y, z, g⟩, ⟨x, y, f⟩), rfl⟩ = compFun coh u v w p' →
      (⟨(⟨y, z, g⟩, ⟨x, y, f⟩), rfl⟩ : CompCarrier Q coh u v w) = p')
    (fun x' y' z' f' g' => ?_) p'
  intro h
  rw [compFun_mk, compFun_mk] at h
  obtain ⟨rfl, rfl⟩ := corr_mk_eq coh h
  rw [corr_mk_eq_iff coh] at h
  have key := SwapQuiver.compQ_inj coh _ f g f' g' rfl (by rw [hsupp, hsupp]) h
  have hq := (Sigma.mk.inj_iff.mp key).1
  obtain rfl : y = y' := eq_of_heq (Sigma.mk.inj_iff.mp hq).2
  have key2 := eq_of_heq (Sigma.mk.inj_iff.mp key).2
  rw [Prod.mk.injEq] at key2
  obtain ⟨rfl, rfl⟩ := key2
  rfl

/-- Concatenation is surjective onto the correspondence from `u` to `w` when `v` lies
between them: a class of chains factors through every intermediate vertex. -/
theorem compFun_surjective (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    {u v w : Fin n → Bool} (h₁ : ∀ i, w i ≤ v i) (h₂ : ∀ i, v i ≤ u i) :
    Function.Surjective (compFun coh u v w) := by
  rintro ⟨x, z, γ⟩
  obtain ⟨⟨v', y⟩, f, g, hq, hfg⟩ := SwapQuiver.exists_compQ coh (vsupp v) _ γ rfl
    (by rw [hsupp]; exact vsupp_subset_iff.mpr h₁) (by rw [hsupp]; exact vsupp_subset_iff.mpr h₂)
  rw [hsupp] at hq
  obtain rfl := vsupp_injective hq
  exact ⟨⟨(⟨y, z, g⟩, ⟨x, y, f⟩), rfl⟩, by rw [compFun_mk, hfg]⟩

/-- The bijection `corr v w ∘ corr u v ≅ corr u w` for `w ≤ v ≤ u`, as a morphism of
correspondences: the map `F_{u,v,w}` of Lemma 4.4 of Lawson, Lipshitz and Sarkar. -/
noncomputable def corrComp (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    {u v w : Fin n → Bool} (h₁ : ∀ i, w i ≤ v i) (h₂ : ∀ i, v i ≤ u i) :
    corr Q coh u v ≫ corr Q coh v w ⟶ corr Q coh u w :=
  Burnside.Correspondence.Hom.mk
    (Equiv.ofBijective (compFun coh u v w)
      ⟨compFun_injective coh hsupp u v w, compFun_surjective coh hsupp h₁ h₂⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- **Condition (CF-1).** The bijections `corrComp` are associative. -/
theorem corrComp_assoc (coh : Q.IsCoherent) (hsupp : ∀ p : CubeOb X, Q.supp p = vsupp p.1)
    {u v w t : Fin n → Bool} (h₁ : ∀ i, t i ≤ w i) (h₂ : ∀ i, w i ≤ v i) (h₃ : ∀ i, v i ≤ u i) :
    Bicategory.whiskerRight (corrComp coh hsupp h₂ h₃) (corr Q coh w t) ≫
        corrComp coh hsupp h₁ (fun i => (h₂ i).trans (h₃ i)) =
      (Bicategory.associator (corr Q coh u v) (corr Q coh v w) (corr Q coh w t)).hom ≫
        Bicategory.whiskerLeft (corr Q coh u v) (corrComp coh hsupp h₁ h₂) ≫
          corrComp coh hsupp (fun i => (h₁ i).trans (h₂ i)) h₃ := by
  apply Burnside.Correspondence.hom_ext
  intro p
  obtain ⟨⟨⟨z', s, k⟩, ⟨⟨⟨y', z, g⟩, ⟨x, y, f⟩⟩, hp⟩⟩, hp'⟩ := p
  have hy : y = y' := hp
  subst hy
  have hz : z = z' := hp'
  subst hz
  exact congrArg (fun γ => (⟨x, s, γ⟩ : CorrCarrier Q coh u t)) (SwapQuiver.compQ_assoc f g k)

end

end CubeChains
