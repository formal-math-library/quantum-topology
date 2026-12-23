/-
Subquotients of free sheaves with one generator.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Subquotient
import Mathlib.Data.Matrix.Mul

/-!
# Subquotients with one generator

A section `g` of weight `m` and a form `c` with `c ⬝ g = 1` split a subquotient when the form
kills the second submodule and `y - (c ⬝ y) g` lies there for every section `y`.  Then `g` is a
free generator; on a closed subscheme it is killed exactly by the ideal.  The property is closed
under pullback and tensor products.

## Main definitions and results

* `GradedRingDiagram.Subquotient.IsFreeOn`
* `GradedRingDiagram.Subquotient.IsFreeOn.exists_generator`
* `GradedRingDiagram.Subquotient.IsFreeOn.exists_generator_restrictTo`
-/

open CategoryTheory Matrix

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The section `g` of weight `m` and the form `c` split the subquotient inside `U`. -/
def IsFreeOn (S : X.Subquotient ι) (U : P) (m : ℤ) (g c : ι → X.ring U) : Prop :=
  g ∈ S.num U ∧ (∀ p, g p ∈ X.piece U (m - S.exp p)) ∧ (∀ p, c p ∈ X.piece U (S.exp p - m)) ∧
    c ⬝ᵥ g = 1 ∧ ∀ (V : P) (h : U ≤ V),
      (∀ y ∈ S.num V, y - ((X.res h ∘ c) ⬝ᵥ y) • (X.res h ∘ g) ∈ S.den V) ∧
        ∀ y ∈ S.den V, (X.res h ∘ c) ⬝ᵥ y = 0

/-- A split section generates, and is killed by the values of the form on the second submodule. -/
theorem exists_generator_of (S : X.Subquotient ι) {U : P} {m : ℤ} {g c : ι → X.ring U}
    (hg : g ∈ S.num U) (hgw : ∀ p, g p ∈ X.piece U (m - S.exp p))
    (hcw : ∀ p, c p ∈ X.piece U (S.exp p - m)) (hone : c ⬝ᵥ g = 1)
    (J : ∀ V, Ideal (X.ring V))
    (hsplit : ∀ V (h : U ≤ V), ∀ y ∈ S.num V,
      y - ((X.res h ∘ c) ⬝ᵥ y) • (X.res h ∘ g) ∈ S.den V)
    (hden : ∀ V (h : U ≤ V), ∀ y ∈ S.den V, (X.res h ∘ c) ⬝ᵥ y ∈ J V)
    (hkill : ∀ V (h : U ≤ V), ∀ a ∈ J V, a • (X.res h ∘ g) ∈ S.den V) :
    ∃ x : S.toModule.obj.obj (⟨U, m⟩ : X.Site), ∀ A : X.Site, U ≤ A.pos →
      Function.Surjective (fun f : (⟨U, m⟩ : X.Site) ⟶ A => S.toModule.obj.map f x) ∧
        ∀ f : (⟨U, m⟩ : X.Site) ⟶ A, S.toModule.obj.map f x = 0 ↔ f.1 ∈ J A.pos := by
  refine ⟨Submodule.Quotient.mk ⟨g, hg, hgw⟩, fun A hA => ⟨fun y => ?_, fun f => ?_⟩⟩
  · obtain ⟨⟨v, hv, hvw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have ha : (X.res hA ∘ c) ⬝ᵥ v ∈ X.piece A.pos (A.wt - m) := sum_mem fun p _ => by
      rw [show A.wt - m = (S.exp p - m) + (A.wt - S.exp p) by ring]
      exact mul_mem_piece (res_mem_piece hA (hcw p)) (hvw p)
    refine ⟨⟨(X.res hA ∘ c) ⬝ᵥ v, ha, fun hn => absurd hA hn⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    show act (A := (⟨U, m⟩ : X.Site)) _ g - v ∈ S.den A.pos
    rw [act_of_le _ hA, ← neg_sub]
    exact neg_mem (hsplit A.pos hA v hv)
  · refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    show act f g ∈ S.den A.pos ↔ _
    rw [act_of_le f hA]
    refine ⟨fun h => ?_, hkill A.pos hA f.1⟩
    have := hden A.pos hA _ h
    rwa [dotProduct_smul, show (X.res hA ∘ c) ⬝ᵥ (X.res hA ∘ g) = X.res hA (c ⬝ᵥ g) from
      (RingHom.map_dotProduct (X.res hA).toRingHom c g).symm, hone, map_one, smul_eq_mul,
      mul_one] at this

/-- The composite of two morphisms on one open multiplies the functions. -/
theorem coe_comp_of_pos {U : P} {k l m : ℤ} (f : (⟨U, k⟩ : X.Site) ⟶ ⟨U, l⟩)
    (f' : (⟨U, l⟩ : X.Site) ⟶ ⟨U, m⟩) : (f ≫ f').1 = f.1 * f'.1 := by
  exact (Site.compVal_eq (B := (⟨U, l⟩ : X.Site)) (D := (⟨U, m⟩ : X.Site)) f.2.2 f'.1 le_rfl).trans
    (congrArg (· * f'.1) (X.res_self U f.1))

/-- Two generators of a sheaf have the same weight if some point where all functions of weight
other than zero vanish lies in the support of the second. -/
theorem eq_of_generators (M : X.Modules) {U : P} {m m' : ℤ} (x : M.obj.obj (⟨U, m⟩ : X.Site))
    (x' : M.obj.obj (⟨U, m'⟩ : X.Site))
    (hx : Function.Surjective fun f : (⟨U, m⟩ : X.Site) ⟶ ⟨U, m'⟩ => M.obj.map f x)
    (hx' : Function.Surjective fun f : (⟨U, m'⟩ : X.Site) ⟶ ⟨U, m⟩ => M.obj.map f x')
    {B : Type} [CommRing B] [Algebra ℂ B] [Nontrivial B] (φ : X.ring U →ₐ[ℂ] B)
    (hkill : ∀ f : (⟨U, m'⟩ : X.Site) ⟶ ⟨U, m'⟩, M.obj.map f x' = 0 → φ f.1 = 0)
    (hfix : ∀ k ≠ 0, ∀ f ∈ X.piece U k, φ f = 0) : m = m' := by
  by_contra hne
  obtain ⟨f, hf⟩ := hx x'
  obtain ⟨f', hf'⟩ := hx' x
  have h : φ ((-1 : ℂ) • (f' ≫ f) + 𝟙 (⟨U, m'⟩ : X.Site)).1 = 0 := by
    refine hkill _ ?_
    rw [M.property (-1 : ℂ) (f' ≫ f) (𝟙 (⟨U, m'⟩ : X.Site)), M.obj.map_comp, M.obj.map_id]
    show (-1 : ℂ) • M.obj.map f (M.obj.map f' x') + x' = 0
    dsimp only at hf hf'
    rw [hf', hf, neg_one_smul, neg_add_cancel]
  have h1 : φ ((-1 : ℂ) • (f' ≫ f).1 + 1) = 0 := h
  rw [coe_comp_of_pos, map_add, map_smul, map_mul, hfix _ (sub_ne_zero.2 hne) _ f'.2.1, zero_mul,
    smul_zero, zero_add, map_one] at h1
  exact one_ne_zero h1

namespace IsFreeOn

variable {S : X.Subquotient ι} {U : P} {m : ℤ} {g c : ι → X.ring U}

/-- **A split section is a free generator.** -/
theorem exists_generator (hS : S.IsFreeOn U m g c) :
    ∃ x : S.toModule.obj.obj (⟨U, m⟩ : X.Site), ∀ A : X.Site, U ≤ A.pos →
      Function.Bijective (fun f : (⟨U, m⟩ : X.Site) ⟶ A => S.toModule.obj.map f x) := by
  obtain ⟨hg, hgw, hcw, hone, hV⟩ := hS
  obtain ⟨x, hx⟩ := exists_generator_of S hg hgw hcw hone (fun _ => ⊥)
    (fun V h => (hV V h).1) (fun V h y hy => (hV V h).2 y hy) fun V h a ha => by
      rw [(Submodule.mem_bot _).1 ha, zero_smul]; exact zero_mem _
  refine ⟨x, fun A hA => ⟨fun f f' hff => ?_, (hx A hA).1⟩⟩
  have h0 : ((-1 : ℂ) • f' + f).1 ∈ (⊥ : Ideal (X.ring A.pos)) := ((hx A hA).2 _).1 <| by
    rw [S.toModule.property (-1 : ℂ) f' f]
    show (-1 : ℂ) • S.toModule.obj.map f' x + S.toModule.obj.map f x = 0
    rw [neg_one_smul]
    exact neg_add_eq_zero.2 hff.symm
  have h1 : (-1 : ℂ) • f'.1 + f.1 = 0 := (Submodule.mem_bot _).1 h0
  rw [neg_one_smul, neg_add_eq_zero] at h1
  exact Subtype.ext h1.symm

/-- **On a closed subscheme the generator is killed exactly by the ideal.** -/
theorem exists_generator_restrictTo (hS : S.IsFreeOn U m g c) (I : ∀ V, Ideal (X.ring V))
    (hI : ∀ {V W : P} (h : V ≤ W), ∀ x ∈ I V, X.res h x ∈ I W) :
    ∃ x : (S.restrictTo I hI).toModule.obj.obj (⟨U, m⟩ : X.Site), ∀ A : X.Site, U ≤ A.pos →
      Function.Surjective
          (fun f : (⟨U, m⟩ : X.Site) ⟶ A => (S.restrictTo I hI).toModule.obj.map f x) ∧
        ∀ f : (⟨U, m⟩ : X.Site) ⟶ A,
          (S.restrictTo I hI).toModule.obj.map f x = 0 ↔ f.1 ∈ I A.pos := by
  obtain ⟨hg, hgw, hcw, hone, hV⟩ := hS
  refine exists_generator_of (S.restrictTo I hI) hg hgw hcw hone I
    (fun V h y hy => Submodule.mem_sup_left ((hV V h).1 y hy)) (fun V h y hy => ?_)
    fun V h a ha => Submodule.mem_sup_right (Submodule.smul_mem_smul ha (S.res_num h g hg))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [dotProduct_add, (hV V h).2 a ha, zero_add]
  refine Submodule.smul_induction_on hb (fun r hr v _ => ?_) fun x y hx hy => ?_
  · rw [dotProduct_smul]
    exact Ideal.mul_mem_right _ _ hr
  · rw [dotProduct_add]
    exact add_mem hx hy

end IsFreeOn

/-- The structure sheaf is split by one. -/
theorem isFreeOn_unit (U : P) : (unit X).IsFreeOn U 0 1 1 := by
  refine ⟨Submodule.mem_top, fun _ => ?_, fun _ => ?_, by simp [dotProduct],
    fun V h => ⟨fun y _ => (Submodule.mem_bot _).2 (funext fun p => ?_),
      fun y hy => by rw [(Submodule.mem_bot _).1 hy, dotProduct_zero]⟩⟩
  · simpa [unit] using one_mem_piece (X := X) U
  · simpa [unit] using one_mem_piece (X := X) U
  · simp [dotProduct]

/-- Pullback keeps the property. -/
theorem IsFreeOn.pullback (φ : Map X Y) {S : Y.Subquotient ι} {U : P} {m : ℤ}
    {g c : ι → Y.ring (φ.base U)} (hS : S.IsFreeOn (φ.base U) m g c) :
    (S.pullbackSpan φ).IsFreeOn U m (φ.app U ∘ g) (φ.app U ∘ c) := by
  obtain ⟨hg, hgw, hcw, hone, hV⟩ := hS
  refine ⟨Submodule.subset_span ⟨g, hg, rfl⟩, fun p => φ.app_mem_piece (hgw p),
    fun p => φ.app_mem_piece (hcw p), ?_, fun V h => ?_⟩
  · exact (RingHom.map_dotProduct (φ.app U).toRingHom c g).symm.trans
      (by rw [hone]; exact map_one _)
  have e (u : ι → Y.ring (φ.base U)) :
      X.res h ∘ (φ.app U ∘ u) = φ.app V ∘ (Y.res (φ.base_monotone h) ∘ u) :=
    funext fun i => φ.natural h (u i)
  obtain ⟨h1, h2⟩ := hV (φ.base V) (φ.base_monotone h)
  have hd (v : ι → Y.ring (φ.base V)) :
      (X.res h ∘ (φ.app U ∘ c)) ⬝ᵥ (φ.app V ∘ v) =
        φ.app V ((Y.res (φ.base_monotone h) ∘ c) ⬝ᵥ v) := by
    rw [e]; exact (RingHom.map_dotProduct (φ.app V).toRingHom _ v).symm
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      refine Submodule.subset_span ⟨_, h1 v hv, ?_⟩
      show φ.app V ∘ _ = φ.app V ∘ v - _
      rw [hd, e]
      funext i
      simp
    | zero => simp
    | add a b _ _ ha hb =>
      rw [dotProduct_add, add_smul, add_sub_add_comm]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [dotProduct_smul, smul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r ha
  · induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [hd, h2 v hv, map_zero]
    | zero => exact dotProduct_zero _
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]

/-- The pairing of products is the product of the pairings. -/
theorem dotProduct_mul_mul {R : Type} [CommRing R] (a v : ι → R) (b w : κ → R) :
    (fun p : ι × κ => a p.1 * b p.2) ⬝ᵥ (fun p => v p.1 * w p.2) = (a ⬝ᵥ v) * (b ⬝ᵥ w) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The tensor product keeps the property. -/
theorem IsFreeOn.tensor {S : X.Subquotient ι} {T : X.Subquotient κ} {U : P} {m m' : ℤ}
    {g c : ι → X.ring U} {g' c' : κ → X.ring U} (hS : S.IsFreeOn U m g c)
    (hT : T.IsFreeOn U m' g' c') :
    (S.tensorSpan T).IsFreeOn U (m + m') (fun p => g p.1 * g' p.2) (fun p => c p.1 * c' p.2) := by
  obtain ⟨hg, hgw, hcw, hone, hV⟩ := hS
  obtain ⟨hg', hgw', hcw', hone', hV'⟩ := hT
  refine ⟨Submodule.subset_span ⟨g, hg, g', hg', rfl⟩, fun p => ?_, fun p => ?_,
    by rw [dotProduct_mul_mul, hone, hone', one_mul], fun V h => ?_⟩
  · rw [show m + m' - (S.tensorSpan T).exp p = (m - S.exp p.1) + (m' - T.exp p.2) by
      simp only [Subquotient.tensorSpan]; ring]
    exact mul_mem_piece (hgw p.1) (hgw' p.2)
  · rw [show (S.tensorSpan T).exp p - (m + m') = (S.exp p.1 - m) + (T.exp p.2 - m') by
      simp only [Subquotient.tensorSpan]; ring]
    exact mul_mem_piece (hcw p.1) (hcw' p.2)
  have e (a : ι → X.ring U) (b : κ → X.ring U) :
      X.res h ∘ (fun p : ι × κ => a p.1 * b p.2) =
        fun p => (X.res h ∘ a) p.1 * (X.res h ∘ b) p.2 :=
    funext fun p => map_mul (X.res h) _ _
  obtain ⟨h1, h2⟩ := hV V h
  obtain ⟨h1', h2'⟩ := hV' V h
  rw [e, e]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, w, hw, rfl⟩ := hy
      rw [dotProduct_mul_mul]
      set a := (X.res h ∘ c) ⬝ᵥ v
      set b := (X.res h ∘ c') ⬝ᵥ w
      rw [show (fun p : ι × κ => v p.1 * w p.2) -
            (a * b) • (fun p : ι × κ => (X.res h ∘ g) p.1 * (X.res h ∘ g') p.2) =
          (fun p : ι × κ => (v - a • (X.res h ∘ g)) p.1 * w p.2) +
            a • fun p : ι × κ => (X.res h ∘ g) p.1 * (w - b • (X.res h ∘ g')) p.2 from
        funext fun p => by simp; ring]
      exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨_, h1 v hv, w, hw, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right
          (Submodule.subset_span ⟨_, S.res_num h g hg, _, h1' w hw, rfl⟩)))
    | zero => simp
    | add a b _ _ ha hb =>
      rw [dotProduct_add, add_smul, add_sub_add_comm]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [dotProduct_smul, smul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r ha
  · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ : ∃ u₁ ∈ productSubmodule (S.den V) (T.num V),
        ∃ u₂ ∈ productSubmodule (S.num V) (T.den V), u₁ + u₂ = y := Submodule.mem_sup.1 hy
    clear hy
    rw [dotProduct_add]
    have k₁ : ((fun p : ι × κ => (X.res h ∘ c) p.1 * (X.res h ∘ c') p.2) ⬝ᵥ u₁) = 0 := by
      induction hu₁ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hv, w, hw, rfl⟩ := hy
        rw [dotProduct_mul_mul, h2 v hv, zero_mul]
      | zero => exact dotProduct_zero _
      | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
      | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]
    have k₂ : ((fun p : ι × κ => (X.res h ∘ c) p.1 * (X.res h ∘ c') p.2) ⬝ᵥ u₂) = 0 := by
      induction hu₂ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hv, w, hw, rfl⟩ := hy
        rw [dotProduct_mul_mul, h2' w hw, mul_zero]
      | zero => exact dotProduct_zero _
      | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
      | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]
    rw [k₁, k₂, add_zero]

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
