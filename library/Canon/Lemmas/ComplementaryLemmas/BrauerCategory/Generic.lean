import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Pairing
import Canon.RepresentationTheory.Deligne.Classical
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Deligne's orthogonal and symplectic categories for a transcendental parameter

When the value `δ` of a loop is transcendental, every non-zero morphism of Deligne's category has a
non-zero composite with some morphism in the opposite direction.  So the objects that have only the
multiples of the identity as endomorphisms are simple.
-/

universe w u v

namespace ComplementaryLemmas

open CategoryTheory MonoidalCategory Limits

/-- In a symmetric category with duals it is enough to find for each non-zero morphism to the unit
object a morphism from the unit object with a non-zero composite: then every non-zero morphism has
such a partner. -/
theorem exists_comp_ne_zero_of_unit {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [RightRigidCategory C]
    (h : ∀ (Z : C) (w : Z ⟶ 𝟙_ C), w ≠ 0 → ∃ t : 𝟙_ C ⟶ Z, t ≫ w ≠ 0) {X Y : C} (f : X ⟶ Y)
    (hf : f ≠ 0) : ∃ g : Y ⟶ X, g ≫ f ≠ 0 := by
  let _ : ExactPairing Yᘁ Y := BraidedCategory.exactPairing_swap Y Yᘁ
  have hw : f ▷ Yᘁ ≫ (tensorRightHomEquiv Y Yᘁ Y (𝟙_ C)).symm (λ_ Y).inv ≠ 0 := by
    rw [← tensorRightHomEquiv_symm_naturality]
    intro h0
    have h1 := congrArg (tensorRightHomEquiv X Yᘁ Y (𝟙_ C)) h0
    rw [Equiv.apply_symm_apply] at h1
    refine hf ((cancel_mono (λ_ Y).inv).1 (h1.trans ?_))
    simp [tensorRightHomEquiv]
  obtain ⟨t, ht⟩ := h _ _ hw
  refine ⟨(λ_ Y).inv ≫ (tensorRightHomEquiv (𝟙_ C) Y Yᘁ X).symm t, fun h0 => ht ?_⟩
  rw [Category.assoc] at h0
  have h1 := tensorRightHomEquiv_naturality (Y' := Yᘁ)
    ((tensorRightHomEquiv (𝟙_ C) Y Yᘁ X).symm t) f
  rw [(cancel_epi (λ_ Y).inv).1 (h0.trans comp_zero.symm), Equiv.apply_symm_apply] at h1
  rw [← Category.assoc, ← h1]
  simp [tensorRightHomEquiv]

/-- A non-zero object whose endomorphisms are the multiples of the identity is simple, if every
non-zero morphism to it has a non-zero composite with some morphism in the opposite direction. -/
theorem simple_of_forall_end {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {X : C} (hX : 𝟙 X ≠ 0) (hend : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (h : ∀ (Y : C) (f : Y ⟶ X), f ≠ 0 → ∃ g : X ⟶ Y, g ≫ f ≠ 0) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      exact hX ((IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans comp_zero))
    · intro hf
      obtain ⟨g, hg⟩ := h Y f hf
      obtain ⟨c, hc⟩ := hend (g ≫ f)
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hg (by rw [hc, zero_smul])
      have : IsSplitEpi f := IsSplitEpi.mk' ⟨c⁻¹ • g, by
        rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
      exact isIso_of_mono_of_isSplitEpi f

section Brauer

variable {k : Type u} [Field k] {δ : k}

/-- A non-zero linear combination of perfect matchings of `n` points has a non-zero pairing with one
of these perfect matchings. -/
theorem exists_pairing_ne_zero (hδ : Transcendental ℤ δ) {n : ℕ}
    (a : {q : PartitionDiagram n 0 // IsMatching q} →₀ k) (ha : a ≠ 0) :
    ∃ p : {p : PartitionDiagram 0 n // IsMatching p},
      (a.sum fun q c => δ ^ p.1.loops q.1 * c) ≠ 0 := by
  classical
  have : Finite (PartitionDiagram n 0) :=
    Finite.of_injective (fun s : PartitionDiagram n 0 => fun x y => s x y) fun s t h =>
      Setoid.ext fun x y => iff_of_eq (congrFun₂ h x y)
  let _ : Fintype {q : PartitionDiagram n 0 // IsMatching q} := Fintype.ofFinite _
  by_contra! h
  refine ha (DFunLike.coe_injective (Matrix.eq_zero_of_mulVec_eq_zero
    (det_pow_transcendental_ne_zero (fun q q' : {q : PartitionDiagram n 0 // IsMatching q} =>
      (mirrorDiagram q.1).loops q'.1) (fun q q' hq => loops_mirrorDiagram_lt q'.2 q.2
        fun h => hq (Subtype.ext h)) hδ) (funext fun q => ?_)))
  have hq := h ⟨mirrorDiagram q.1, q.2.mirrorDiagram⟩
  rw [Finsupp.sum_fintype _ _ fun q => by simp] at hq
  exact hq

/-- A non-zero morphism to the unit object of the Brauer category has a non-zero composite with some
morphism from the unit object. -/
theorem brauer_exists_comp_ne_zero (hδ : Transcendental ℤ δ) {n : ℕ}
    (f : (⟨n⟩ : BrauerCategory k δ) ⟶ ⟨0⟩) (hf : f ≠ 0) :
    ∃ g : (⟨0⟩ : BrauerCategory k δ) ⟶ ⟨n⟩, g ≫ f ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_pairing_ne_zero hδ f hf
  refine ⟨Finsupp.single p 1, fun h => hp ?_⟩
  have h1 := congrArg (fun φ : {p : PartitionDiagram 0 0 // IsMatching p} →₀ k =>
    φ ⟨PartitionDiagram.identity 0, isMatching_identity 0⟩) h
  change PartitionDiagram.linComp (fun p q => δ ^ p.loops q)
    (Finsupp.mapDomain Subtype.val (Finsupp.single p 1)) (Finsupp.mapDomain Subtype.val f)
      (PartitionDiagram.identity 0) = 0 at h1
  rw [Finsupp.mapDomain_single, PartitionDiagram.linComp, Finsupp.sum_single_index,
    Finsupp.sum_mapDomain_index, Finsupp.sum_apply] at h1
  · refine Eq.trans (Finsupp.sum_congr fun q _ => ?_) h1
    rw [show p.1.comp q.1 = PartitionDiagram.identity 0 from Setoid.ext fun x => isEmptyElim x,
      Finsupp.single_eq_same, mul_one]
  · simp
  · intro q b c
    rw [mul_add, Finsupp.single_add]
  · simp

/-- A perfect matching as a morphism of the Brauer category. -/
theorem brauer_ofDiagram {n m : ℕ} {p : PartitionDiagram n m} (hp : IsMatching p) :
    (DiagramCategory.ofDiagram p : (⟨n⟩ : BrauerCategory k δ) ⟶ ⟨m⟩) =
      (Finsupp.single ⟨p, hp⟩ 1 : {p : PartitionDiagram n m // IsMatching p} →₀ k) := by
  classical
  refine Finsupp.ext fun ⟨q, hq⟩ => ?_
  change Finsupp.single p (1 : k) q =
    (Finsupp.single ⟨p, hp⟩ 1 : {p : PartitionDiagram n m // IsMatching p} →₀ k) ⟨q, hq⟩
  rw [Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr Subtype.mk_eq_mk.symm rfl rfl

/-- The composite of two perfect matchings in the Brauer category. -/
theorem brauer_ofDiagram_comp {n m l : ℕ} {p : PartitionDiagram n m} {q : PartitionDiagram m l}
    (hp : IsMatching p) (hq : IsMatching q) :
    (DiagramCategory.ofDiagram p : (⟨n⟩ : BrauerCategory k δ) ⟶ ⟨m⟩) ≫
        (DiagramCategory.ofDiagram q : (⟨m⟩ : BrauerCategory k δ) ⟶ ⟨l⟩) =
      δ ^ p.loops q • (DiagramCategory.ofDiagram (p.comp q) :
        (⟨n⟩ : BrauerCategory k δ) ⟶ ⟨l⟩) := by
  classical
  rw [brauer_ofDiagram hp, brauer_ofDiagram hq]
  refine Finsupp.ext fun ⟨r, hr⟩ => ?_
  change PartitionDiagram.linComp (fun p q => δ ^ p.loops q)
    (Finsupp.mapDomain Subtype.val (Finsupp.single ⟨p, hp⟩ 1))
      (Finsupp.mapDomain Subtype.val (Finsupp.single ⟨q, hq⟩ 1)) r =
    δ ^ p.loops q * Finsupp.single (p.comp q) 1 r
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, PartitionDiagram.linComp,
    Finsupp.sum_single_index, Finsupp.sum_single_index, Finsupp.single_apply, Finsupp.single_apply]
  · split_ifs <;> simp
  · simp
  · simp

/-- The crossing is a perfect matching. -/
theorem isMatching_swap : IsMatching PartitionDiagram.swap :=
  isMatching_ker_elim (Equiv.refl _) Fin.revPerm

/-- The perfect matchings of two points below and two points above: the identity, the crossing, and
one that joins the two points below. -/
theorem matching_two_cases {p : PartitionDiagram 2 2} (hp : IsMatching p) :
    p = PartitionDiagram.identity 2 ∨ p = PartitionDiagram.swap ∨ p (Sum.inl 0) (Sum.inl 1) := by
  obtain ⟨f, hf, hne, hpf⟩ := hp.exists_partner
  have key : ∀ f : Equiv.Perm (Fin 2 ⊕ Fin 2), f * f = 1 → (∀ x, f x ≠ x) →
      (∀ x, f x = x.swap) ∨ (∀ x, f x = (x.map Fin.rev Fin.rev).swap) ∨
        f (Sum.inl 0) = Sum.inl 1 := by decide
  rcases key f hf hne with h | h | h
  · refine Or.inl ((isMatching_identity 2).eq_of_le hp fun x y hxy => (hpf x y).2 ?_).symm
    rw [h]
    rcases x with x | x <;> rcases y with y | y <;> simpa [eq_comm] using hxy
  · refine Or.inr (Or.inl (isMatching_swap.eq_of_le hp fun x y hxy => (hpf x y).2 ?_).symm)
    rw [h]
    rcases x with x | x <;> rcases y with y | y
    · exact Or.inl (congrArg _ (Eq.symm hxy))
    · exact Or.inr (congrArg _ (Fin.rev_eq_iff.1 (Eq.symm hxy)))
    · exact Or.inr (congrArg _ (Eq.symm hxy))
    · exact Or.inl (congrArg _ (Fin.rev_injective (Eq.symm hxy)))
  · exact Or.inr (Or.inr ((hpf _ _).2 (Or.inr h.symm)))

/-- A perfect matching that joins the two points below absorbs the crossing. -/
theorem brauer_swap_comp {p : PartitionDiagram 2 2} (hp : IsMatching p)
    (h : p (Sum.inl 0) (Sum.inl 1)) :
    (DiagramCategory.ofDiagram PartitionDiagram.swap : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩) ≫
      (DiagramCategory.ofDiagram p : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩) =
        (DiagramCategory.ofDiagram p : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩) := by
  have h₁ : PartitionDiagram.swap.comp p = p := PartitionDiagram.ext_colours (X := Bool)
    fun x z => by
      rw [PartitionDiagram.colours_comp]
      constructor
      · rintro ⟨y, hy, hz⟩
        rw [PartitionDiagram.colours_swap] at hy
        have h₀ : y 0 = y 1 := hz _ _ h
        obtain rfl : x = y := funext fun j => by
          fin_cases j
          · exact hy.1.trans h₀.symm
          · exact hy.2.trans h₀
        exact hz
      · intro hx
        have h₀ : x 0 = x 1 := hx _ _ h
        exact ⟨x, PartitionDiagram.colours_swap.2 ⟨h₀, h₀.symm⟩, hx⟩
  have h₂ : PartitionDiagram.swap.loops p = 0 :=
    PartitionDiagram.loops_eq_zero_of_forall fun y hy _ => by
      rw [PartitionDiagram.colours_swap] at hy
      funext j
      fin_cases j
      · exact hy.2.symm
      · exact hy.1.symm
  exact (brauer_ofDiagram_comp isMatching_swap hp).trans (by rw [h₁, h₂, pow_zero, one_smul])

end Brauer

section Deligne

variable {k : Type w} [Field k] {δ ε : k} (R : DeligneCategory.OfBrauer.{w, u} k δ ε)

/-- Every non-zero morphism to the unit object of Deligne's category has a non-zero composite with
some morphism from the unit object. -/
theorem deligne_exists_comp_ne_zero_unit (hδ : Transcendental ℤ δ) (Z : R.D) (f : Z ⟶ 𝟙_ R.D)
    (hf : f ≠ 0) : ∃ t : 𝟙_ R.D ⟶ Z, t ≫ f ≠ 0 := by
  obtain ⟨r, e, i, π, h⟩ := R.retract Z
  have h₁ : π ≫ f ≠ 0 := fun h₀ => hf (by
    rw [← Category.id_comp f, ← h, Category.assoc, h₀, comp_zero])
  obtain ⟨j, hj⟩ : ∃ j, biproduct.ι (fun j => tensorPow R.V (e j)) j ≫ π ≫ f ≠ 0 := by
    by_contra! h₀
    exact h₁ (biproduct.hom_ext' _ _ fun j => by rw [h₀ j, comp_zero])
  obtain ⟨f', hf'⟩ := (R.hom ⟨e j⟩ ⟨0⟩).surjective (biproduct.ι (fun j => tensorPow R.V (e j)) j ≫
    π ≫ f)
  obtain ⟨g, hg⟩ := brauer_exists_comp_ne_zero hδ f' fun h₀ =>
    hj (hf'.symm.trans ((congrArg _ h₀).trans (map_zero _)))
  refine ⟨R.hom ⟨0⟩ ⟨e j⟩ g ≫ biproduct.ι (fun j => tensorPow R.V (e j)) j ≫ π, fun h₀ => hg ?_⟩
  refine (LinearEquiv.map_eq_zero_iff (R.hom ⟨0⟩ ⟨0⟩)).1 ((R.hom_comp g f').symm.trans ?_)
  refine (congrArg (R.hom ⟨0⟩ ⟨e j⟩ g ≫ ·) hf').trans (Eq.trans ?_ h₀)
  exact ((congrArg _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- Every non-zero morphism of Deligne's category with a transcendental parameter has a non-zero
composite with some morphism in the opposite direction. -/
theorem deligne_exists_comp_ne_zero (hδ : Transcendental ℤ δ) {X Y : R.D} (f : X ⟶ Y)
    (hf : f ≠ 0) : ∃ g : Y ⟶ X, g ≫ f ≠ 0 :=
  exists_comp_ne_zero_of_unit (deligne_exists_comp_ne_zero_unit R hδ) f hf

/-- The non-zero objects of Deligne's category with a transcendental parameter that have only the
multiples of the identity as endomorphisms are simple. -/
theorem deligne_simple (hδ : Transcendental ℤ δ) {X : R.D} (hX : 𝟙 X ≠ 0)
    (hend : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) : Simple X :=
  simple_of_forall_end hX hend fun _ => deligne_exists_comp_ne_zero R hδ

/-- A tensor power of the tautological object is simple if the identity is the only perfect matching
of its points. -/
theorem deligne_simple_tensorPow (hδ : Transcendental ℤ δ) {n : ℕ}
    (h : ∀ p : PartitionDiagram n n, IsMatching p → p = PartitionDiagram.identity n) :
    Simple (tensorPow R.V n) := by
  have h₁ := brauer_ofDiagram (k := k) (δ := δ) (isMatching_identity n)
  refine deligne_simple R hδ (fun h₀ => ?_) fun f => ?_
  · rw [← R.hom_id ⟨n⟩, LinearEquiv.map_eq_zero_iff] at h₀
    exact one_ne_zero (Finsupp.single_eq_zero.1 (h₁.symm.trans h₀))
  · obtain ⟨a, rfl⟩ := (R.hom ⟨n⟩ ⟨n⟩).surjective f
    refine ⟨(show {p : PartitionDiagram n n // IsMatching p} →₀ k from a)
      ⟨PartitionDiagram.identity n, isMatching_identity n⟩, ?_⟩
    rw [← R.hom_id ⟨n⟩, ← map_smul]
    congr 1
    refine Eq.trans ?_ (congrArg _ h₁.symm)
    refine Finsupp.ext fun ⟨p, hp⟩ => ?_
    obtain rfl := h p hp
    exact ((congrArg _ Finsupp.single_eq_same).trans (mul_one _)).symm

/-- The unit object is simple. -/
theorem deligne_simple_unit (hδ : Transcendental ℤ δ) : Simple (𝟙_ R.D) :=
  deligne_simple_tensorPow R hδ (n := 0) fun _ _ => Setoid.ext fun x => isEmptyElim x

/-- The tautological object is simple. -/
theorem deligne_simple_tautological (hδ : Transcendental ℤ δ) : Simple R.V := by
  have : Simple (R.V ⊗ 𝟙_ R.D) := deligne_simple_tensorPow R hδ (n := 1) fun p hp => by
    obtain ⟨f, -, hf, hpf⟩ := hp.exists_partner
    have key : ∀ f : Equiv.Perm (Fin 1 ⊕ Fin 1), (∀ x, f x ≠ x) → ∀ x y, y = x ∨ y = f x := by
      decide
    exact ((isMatching_identity 1).eq_of_le hp fun x y _ => (hpf x y).2 (key f hf x y)).symm
  exact Simple.of_iso (ρ_ R.V).symm

/-- A non-zero retract of the square of the tautological object on which the crossing is `-1` is
simple. -/
theorem deligne_simple_of_swap_eq_neg (hδ : Transcendental ℤ δ) {X : R.D} (hX : 𝟙 X ≠ 0)
    (i : X ⟶ tensorPow R.V 2) (π : tensorPow R.V 2 ⟶ X) (h : i ≫ π = 𝟙 X)
    (hi : i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) = -i) :
    Simple X := by
  have h2 : (2 : k) ≠ 0 := fun h₀ => hδ ⟨2, two_ne_zero, (map_ofNat _ 2).trans h₀⟩
  have key (p : PartitionDiagram 2 2) (hp : IsMatching p) :
      ∃ c : k, i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p) ≫ π = c • 𝟙 X := by
    rcases matching_two_cases hp with rfl | rfl | hp'
    · refine ⟨1, (congrArg (i ≫ · ≫ π) (R.hom_id ⟨2⟩)).trans ?_⟩
      rw [Category.id_comp, h, one_smul]
    · refine ⟨-1, ?_⟩
      rw [← Category.assoc, hi, Preadditive.neg_comp, h, neg_one_smul]
    · refine ⟨0, ?_⟩
      have h₁ : i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p) =
          -(i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p)) := by
        conv_lhs => rw [← brauer_swap_comp hp hp', ← R.hom_comp, ← Category.assoc, hi,
          Preadditive.neg_comp]
      have h₂ : (2 : k) • (i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p)) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.2 h₁
      rw [← Category.assoc, (smul_eq_zero.1 h₂).resolve_left h2, zero_comp, zero_smul]
  have key' (a : {p : PartitionDiagram 2 2 // IsMatching p} →₀ k) :
      ∃ c : k, i ≫ R.hom ⟨2⟩ ⟨2⟩ a ≫ π = c • 𝟙 X := by
    induction a using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, (congrArg (i ≫ · ≫ π) (map_zero (R.hom ⟨2⟩ ⟨2⟩))).trans ?_⟩
      rw [zero_comp, comp_zero, zero_smul]
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      refine ⟨c + d, (congrArg (i ≫ · ≫ π) (map_add (R.hom ⟨2⟩ ⟨2⟩) a b)).trans ?_⟩
      rw [Preadditive.add_comp, Preadditive.comp_add]
      exact (congrArg₂ (· + ·) hc hd).trans (add_smul c d _).symm
    | single p c =>
      obtain ⟨d, hd⟩ := key p.1 p.2
      have h₁ : (Finsupp.single p c : {p : PartitionDiagram 2 2 // IsMatching p} →₀ k) =
          c • (DiagramCategory.ofDiagram p.1 : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩) := by
        rw [brauer_ofDiagram p.2]
        exact (Finsupp.smul_single_one p c).symm
      refine ⟨c * d, (congrArg (i ≫ · ≫ π) ((congrArg _ h₁).trans
        (map_smul (R.hom ⟨2⟩ ⟨2⟩) c _))).trans ?_⟩
      rw [Linear.smul_comp, Linear.comp_smul, hd, smul_smul]
  refine deligne_simple R hδ hX fun f => ?_
  obtain ⟨a, ha⟩ := (R.hom ⟨2⟩ ⟨2⟩).surjective (π ≫ f ≫ i)
  obtain ⟨c, hc⟩ := key' a
  refine ⟨c, Eq.trans ?_ hc⟩
  rw [ha, Category.assoc, Category.assoc, h, Category.comp_id, ← Category.assoc, h,
    Category.id_comp]

/-- The square of the tautological object has a simple direct summand on which the crossing is `-1`:
the exterior square if the symmetry is the crossing, and the symmetric square if the symmetry is
minus the crossing. -/
theorem deligne_exists_simple_square (hδ : Transcendental ℤ δ) :
    ∃ (X : R.D) (i : X ⟶ tensorPow R.V 2) (π : tensorPow R.V 2 ⟶ X), Simple X ∧ i ≫ π = 𝟙 X ∧
      π ≫ i = (2⁻¹ : k) • (𝟙 (tensorPow R.V 2) -
        R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap)) := by
  have h2 : (2 : k) ≠ 0 := fun h₀ => hδ ⟨2, two_ne_zero, (map_ofNat _ 2).trans h₀⟩
  have hs : R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) ≫
      R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) = 𝟙 (tensorPow R.V 2) := by
    refine (R.hom_comp _ _).trans (Eq.trans (congrArg _ ?_) (R.hom_id ⟨2⟩))
    refine (brauer_ofDiagram_comp isMatching_swap isMatching_swap).trans ?_
    rw [← PartitionDiagram.braid_one_one, PartitionDiagram.braid_comp_braid,
      PartitionDiagram.braid_loops_braid, pow_zero, one_smul]
    rfl
  generalize hσ : R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) = σ at hs
  have he : (𝟙 (tensorPow R.V 2) - σ) ≫ σ = -(𝟙 (tensorPow R.V 2) - σ) := by
    rw [Preadditive.sub_comp, Category.id_comp, hs, neg_sub]
  obtain ⟨X, i, π, h₁, h₃⟩ := R.isIdempotentComplete.idempotents_split (tensorPow R.V 2)
    ((2⁻¹ : k) • (𝟙 (tensorPow R.V 2) - σ)) (by
      rw [Linear.smul_comp, Linear.comp_smul, Preadditive.comp_sub, he, Category.comp_id,
        sub_neg_eq_add, ← two_smul k, smul_smul (2⁻¹ : k) 2, inv_mul_cancel₀ h2, one_smul])
  refine ⟨X, i, π, deligne_simple_of_swap_eq_neg R hδ (fun h₀ => ?_) i π h₁ ?_, h₁, h₃⟩
  · have h₄ : (2⁻¹ : k) • (𝟙 (tensorPow R.V 2) - σ) = 0 := by
      rw [← h₃, ← Category.id_comp i, h₀, zero_comp, comp_zero]
    have h₅ := (smul_eq_zero.1 h₄).resolve_left (inv_ne_zero h2)
    rw [sub_eq_zero, ← hσ, ← R.hom_id ⟨2⟩] at h₅
    have h₆ := (brauer_ofDiagram (k := k) (δ := δ) (isMatching_identity 2)).symm.trans
      (((R.hom ⟨2⟩ ⟨2⟩).injective h₅).trans (brauer_ofDiagram isMatching_swap))
    have h₇ : PartitionDiagram.identity 2 = PartitionDiagram.swap :=
      congrArg Subtype.val (Finsupp.single_left_injective one_ne_zero h₆)
    have h₈ : (0 : Fin 2) = Fin.rev 0 := (Setoid.ext_iff.1 h₇ (Sum.inl 0) (Sum.inr 0)).1 rfl
    exact absurd h₈ (by decide)
  · have h₄ : i = i ≫ ((2⁻¹ : k) • (𝟙 (tensorPow R.V 2) - σ)) := by
      rw [← h₃, ← Category.assoc, h₁, Category.id_comp]
    rw [hσ]
    conv_lhs => rw [h₄, Category.assoc, Linear.smul_comp, he, smul_neg, Preadditive.comp_neg, ← h₄]

end Deligne

end ComplementaryLemmas
