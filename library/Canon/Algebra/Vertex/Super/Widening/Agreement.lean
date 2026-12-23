import Canon.Algebra.Vertex.Super
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations


noncomputable section

namespace SuperAgreement

section Supercommutator

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ZMod 2 → Submodule R A) [Superalgebra 𝒜]

def IsPrintedSupercommutator (b : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
    b x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x)

theorem supercommutator_of_mem {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    Superalgebra.supercommutator 𝒜 x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x) := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  simp only [Superalgebra.supercommutator, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component, Submodule.coe_subtype]
  rcases h2 i with rfl | rfl
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hx (by decide), mul_zero, smul_zero, add_zero,
      ZMod.val_zero, zero_mul, pow_zero, one_smul]
  rcases h2 j with rfl | rfl
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hy (by decide), zero_mul, smul_zero, add_zero,
      ZMod.val_zero, mul_zero, pow_zero, one_smul]
  · rw [DirectSum.decompose_of_mem_same 𝒜 hx, DirectSum.decompose_of_mem_same 𝒜 hy, two_smul,
      show (1 : ZMod 2).val = 1 from rfl, mul_one, pow_one, neg_one_smul, sub_neg_eq_add]
    abel

theorem isPrintedSupercommutator_iff (b : A →ₗ[R] A →ₗ[R] A) :
    IsPrintedSupercommutator 𝒜 b ↔ b = Superalgebra.supercommutator 𝒜 := by
  constructor
  · intro hb
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp only [map_zero]
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | @homogeneous j y => rw [hb i j x y x.2 y.2, supercommutator_of_mem 𝒜 x.2 y.2]
  · rintro rfl i j x y hx hy
    exact supercommutator_of_mem 𝒜 hx hy

theorem isPrintedSupercommutator_supercommutator :
    IsPrintedSupercommutator 𝒜 (Superalgebra.supercommutator 𝒜) :=
  (isPrintedSupercommutator_iff 𝒜 _).2 rfl

end Supercommutator

section Bridge

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (ℬ : ZMod 2 → Submodule R B)
  [GradedAlgebra ℬ]

theorem eq_toSuperalgebra (S : Superalgebra ℬ) : S = GradedAlgebra.toSuperalgebra ℬ := by
  obtain @⟨hm, d, hs, hs'⟩ := S
  obtain rfl : d = (GradedAlgebra.toSuperalgebra ℬ).toDecomposition := Subsingleton.elim _ _
  rfl

end Bridge

section Enveloping

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛] (g : LieSuperalgebra 𝓛)

def printedGenerators : Set (TensorAlgebra k L) :=
  {u | ∃ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i ∧ y ∈ 𝓛 j ∧
    u = TensorAlgebra.ι k x * TensorAlgebra.ι k y -
      (-1 : k) ^ (i.val * j.val) • (TensorAlgebra.ι k y * TensorAlgebra.ι k x) -
      TensorAlgebra.ι k (g.bracket x y)}

def printedIdeal : TwoSidedIdeal (TensorAlgebra k L) :=
  TwoSidedIdeal.span (printedGenerators g)

abbrev PrintedEnvelopingAlgebra : Type _ :=
  (printedIdeal g).ringCon.Quotient

theorem sub_envelopingRel_eq_printedGenerators :
    {u | ∃ a b, g.EnvelopingRel a b ∧ u = a - b} = printedGenerators g := by
  ext u
  constructor
  · rintro ⟨_, _, ⟨i, j, x, y, hx, hy⟩, rfl⟩
    exact ⟨i, j, x, y, hx, hy, sub_add_eq_sub_sub _ _ _⟩
  · rintro ⟨i, j, x, y, hx, hy, rfl⟩
    exact ⟨_, _, LieSuperalgebra.EnvelopingRel.lie_compat i j x y hx hy,
      (sub_add_eq_sub_sub _ _ _).symm⟩

theorem ringConGen_envelopingRel :
    ringConGen g.EnvelopingRel = (printedIdeal g).ringCon := by
  refine le_antisymm (RingCon.ringConGen_le.2 fun a b hab => ?_) ?_
  · rw [TwoSidedIdeal.rel_iff]
    exact TwoSidedIdeal.subset_span
      ((sub_envelopingRel_eq_printedGenerators g).subset ⟨a, b, hab, rfl⟩)
  · change ringConGen (fun a b => a - b ∈ printedGenerators g) ≤ _
    refine RingCon.ringConGen_le.2 fun a b hab => ?_
    obtain ⟨a', b', hr, he⟩ := (sub_envelopingRel_eq_printedGenerators g).superset hab
    have h := (ringConGen g.EnvelopingRel).add
      ((ringConGen g.EnvelopingRel).sub (RingConGen.Rel.of a' b' hr)
        ((ringConGen g.EnvelopingRel).refl b')) ((ringConGen g.EnvelopingRel).refl b)
    rwa [sub_self, zero_add, ← he, sub_add_cancel] at h

def toPrinted : g.UniversalEnvelopingAlgebra →ₐ[k] PrintedEnvelopingAlgebra g :=
  RingQuot.liftAlgHom k ⟨(printedIdeal g).ringCon.mkₐ k, fun ⦃a b⦄ hab =>
    show (printedIdeal g).ringCon.mkₐ k a = (printedIdeal g).ringCon.mkₐ k b from
      (printedIdeal g).ringCon.eq.2
        (by rw [← ringConGen_envelopingRel]; exact RingConGen.Rel.of a b hab)⟩

def ofPrinted : PrintedEnvelopingAlgebra g →ₐ[k] g.UniversalEnvelopingAlgebra :=
  RingCon.liftₐ (printedIdeal g).ringCon (RingQuot.mkAlgHom k g.EnvelopingRel) (by
    rw [← ringConGen_envelopingRel, RingCon.ringConGen_le]
    intro a b hab
    exact (RingCon.ker_apply _).2 (RingQuot.mkAlgHom_rel k hab))

theorem toPrinted_mkAlgHom (a : TensorAlgebra k L) :
    toPrinted g (RingQuot.mkAlgHom k g.EnvelopingRel a) = (printedIdeal g).ringCon.mkₐ k a :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ a

theorem ofPrinted_mkₐ (a : TensorAlgebra k L) :
    ofPrinted g ((printedIdeal g).ringCon.mkₐ k a) = RingQuot.mkAlgHom k g.EnvelopingRel a :=
  rfl

def algEquivPrinted : g.UniversalEnvelopingAlgebra ≃ₐ[k] PrintedEnvelopingAlgebra g :=
  AlgEquiv.ofAlgHom (toPrinted g) (ofPrinted g)
    (RingCon.Quotient.hom_extₐ (AlgHom.ext fun a => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [ofPrinted_mkₐ, toPrinted_mkAlgHom]))
    (RingQuot.ringQuot_ext' k _ _ (AlgHom.ext fun a => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [toPrinted_mkAlgHom, ofPrinted_mkₐ]))

theorem algEquivPrinted_mkAlgHom (a : TensorAlgebra k L) :
    algEquivPrinted g (RingQuot.mkAlgHom k g.EnvelopingRel a) =
      (printedIdeal g).ringCon.mkₐ k a :=
  toPrinted_mkAlgHom g a

theorem mkAlgHom_eq_mkAlgHom_iff (a b : TensorAlgebra k L) :
    RingQuot.mkAlgHom k g.EnvelopingRel a = RingQuot.mkAlgHom k g.EnvelopingRel b ↔
      a - b ∈ printedIdeal g := by
  rw [← TwoSidedIdeal.rel_iff]
  constructor
  · intro h
    have h' := congrArg (toPrinted g) h
    rw [toPrinted_mkAlgHom, toPrinted_mkAlgHom] at h'
    exact (printedIdeal g).ringCon.eq.1 h'
  · intro h
    rw [← ofPrinted_mkₐ, ← ofPrinted_mkₐ]
    exact congrArg (ofPrinted g) ((printedIdeal g).ringCon.eq.2 h)

theorem ker_mkAlgHom :
    TwoSidedIdeal.ker (RingQuot.mkAlgHom k g.EnvelopingRel) = printedIdeal g := by
  refine TwoSidedIdeal.ext fun a => ?_
  rw [TwoSidedIdeal.mem_ker, ← map_zero (RingQuot.mkAlgHom k g.EnvelopingRel),
    mkAlgHom_eq_mkAlgHom_iff, sub_zero]

end Enveloping

end SuperAgreement
