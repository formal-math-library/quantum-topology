/-
The Verlinde algebra of a finite gauge theory at the trivial and at a twisted cocycle.
-/
import Canon.FiniteGauge.VerlindeAlgebra
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.TensorCat.VecG.MoritaPairFour
import Canon.Lemmas.TensorCat.VecG.ToricDouble
import Canon.TensorCat.GrothendieckBasis
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the Verlinde algebra of a finite gauge theory

The Verlinde algebra is commutative and has a basis indexed by the classes of simple objects,
with the fusion coefficients as structure constants. For the group with two elements the
dimension is four. For the Klein group the product depends on the cocycle: at the trivial one
every character of the algebra is real on the lattice `1 ⊗ V`, and at
`(u, u', u'') ↦ (-1) ^ (u₁ u'₂ u''₂)` some character takes the value `i` there.
-/

noncomputable section

namespace FiniteGauge.VerlindeAlgebraSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology
open scoped TensorProduct

universe u

variable {Γ : Type u} [Group Γ] [Finite Γ] (α : mulCocycles₃ Γ Circle)

theorem isFusion_centre :
    IsFusion ℂ (DrinfeldCenter (VecG ℂ (twistingCocycle α))) := by
  have : Fintype Γ := Fintype.ofFinite Γ
  exact TensorCat.VecG.isFusion_drinfeldCenter (by exact_mod_cast Fintype.card_ne_zero)

/-- The labels are the classes of simple objects: they form a basis of the Verlinde algebra over
the complex numbers, and the structure constants are the fusion coefficients. -/
theorem exists_basis :
    ∃ b : Module.Basis (SimpleClass (DrinfeldCenter (VecG ℂ (twistingCocycle α)))) ℂ
        (VerlindeAlgebra α),
      (∀ a, b a = (1 : ℂ) ⊗ₜ[ℤ] (GrothendieckRing.mk a.out : VerlindeRing α)) ∧
        ∀ i j, b i * b j = ∑ᶠ c, fusionCoeff ℂ i.out j.out c.out • b c := by
  have := isFusion_centre α
  obtain ⟨b, -, hb, hmul⟩ := GrothendieckRing.basedRing ℂ
    (DrinfeldCenter (VecG ℂ (twistingCocycle α)))
  let b' : Module.Basis _ ℤ (VerlindeRing α) := b
  have : Fintype (SimpleClass (DrinfeldCenter (VecG ℂ (twistingCocycle α)))) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian ℂ _)
  have hb' : ∀ a, b' a = GrothendieckRing.mk a.out := hb
  refine ⟨b'.baseChange ℂ, fun a => by rw [Module.Basis.baseChange_apply, hb']; rfl, fun i j => ?_⟩
  have h : b' i * b' j = ∑ᶠ c, fusionCoeff ℂ i.out j.out c.out • b' c := by
    have := hmul i j
    simp only [← hb] at this
    exact this
  simp only [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, h,
    finsum_eq_sum_of_fintype, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

/-- The Verlinde algebra has the number of labels as dimension. -/
theorem finrank_eq :
    Module.finrank ℂ (VerlindeAlgebra α) =
      Nat.card (SimpleClass (DrinfeldCenter (VecG ℂ (twistingCocycle α)))) := by
  have := isFusion_centre α
  obtain ⟨b, -⟩ := exists_basis α
  exact Module.finrank_eq_nat_card_basis b

omit [Finite Γ] in
theorem ring_mul_comm (x y : VerlindeRing α) : x * y = y * x := by
  suffices key : ∀ x y : GrothendieckRing (DrinfeldCenter (VecG ℂ (twistingCocycle α))),
      x * y = y * x from key x y
  intro x y
  induction x using GrothendieckRing.induction_on with
  | h_mk X =>
    induction y using GrothendieckRing.induction_on with
    | h_mk Y =>
      rw [← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor]
      exact GrothendieckRing.mk_eq_of_iso (β_ X Y)
    | h_add a b ha hb => rw [_root_.mul_add, add_mul, ha, hb]
    | h_neg a ha => rw [mul_neg, neg_mul, ha]
  | h_add a b ha hb => rw [_root_.mul_add, add_mul, ha, hb]
  | h_neg a ha => rw [mul_neg, neg_mul, ha]

omit [Finite Γ] in
/-- The Verlinde algebra is commutative. -/
theorem mul_comm (x y : VerlindeAlgebra α) : x * y = y * x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c w =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_comm a c, ring_mul_comm α v w]
    | add p q hp hq => simp [_root_.mul_add, add_mul, hp, hq]
  | add p q hp hq => simp [_root_.mul_add, add_mul, hp, hq]

/-- The group with two elements has four labels, where the graded vector spaces have two. -/
theorem finrank_two :
    Module.finrank ℂ (VerlindeAlgebra (1 : mulCocycles₃ (Multiplicative (ZMod 2)) Circle)) =
      4 := by
  rw [finrank_eq]
  obtain ⟨e, -⟩ := TensorCat.VecG.exists_toricDouble_simpleClass_equiv
  have h : twistingCocycle (1 : mulCocycles₃ (Multiplicative (ZMod 2)) Circle) = 1 :=
    Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_one Circle.toUnits)
  rw [h, ← Nat.card_congr e]
  simp

/-! ### The Klein group -/

/-- The cocycle `(u, u', u'') ↦ (-1) ^ (u₁ u'₂ u''₂)` of the Klein group, in the circle. -/
def kleinCocycle : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) Circle :=
  ⟨fun u u' u'' => ZMod.toCircle (u.toAdd.1 * u'.toAdd.2 * u''.toAdd.2),
    mem_mulCocycles₃.2 fun a b c d => by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← AddChar.map_add_eq_mul]
      congr 1
      ring⟩

theorem toUnits_toCircle : ∀ t : ZMod 2, Circle.toUnits (ZMod.toCircle t) =
    TensorCat.VecG.MoritaPairFour.iPow (2 * (t.val : ZMod 4)) := by
  intro t
  fin_cases t
  · apply Units.ext
    show ((ZMod.toCircle (0 : ZMod 2) : Circle) : ℂ) =
      ((TensorCat.VecG.MoritaPairFour.iPow (2 * 0) : ℂˣ) : ℂ)
    simp
  · apply Units.ext
    rw [Circle.toUnits_apply, Units.val_mk0, TensorCat.VecG.MoritaPairFour.iPow,
      AddChar.zmodChar_apply, Units.val_pow_eq_pow_val]
    show ((ZMod.toCircle (1 : ZMod 2) : Circle) : ℂ) = Complex.I ^ 2
    rw [ZMod.toCircle_apply, Complex.I_sq]
    convert Complex.exp_pi_mul_I using 2
    simp [ZMod.val_one]
    ring

theorem twistingCocycle_kleinCocycle :
    twistingCocycle kleinCocycle = TensorCat.VecG.MoritaPairFour.cocycle :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun _ => toUnits_toCircle _)

omit [Finite Γ] in
theorem twistingCocycle_one :
    twistingCocycle (1 : mulCocycles₃ Γ Circle) = 1 :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_one Circle.toUnits)

/-- The second projection of two copies of the Klein group, for the trivial cocycles. -/
def kleinProjection :
    TensorCat.VecG.CocycleHom
      (1 : mulCocycles₃ (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))) ℂˣ)
      (1 : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ) :=
  TensorCat.VecG.CocycleHom.ofTrivial
    (AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2)))
    fun _ _ _ => rfl

/-- The pairing of the first copy with the Klein group. -/
def kleinPairing (x : Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)))
    (u : Multiplicative (ZMod 2 × ZMod 2)) : ℂˣ :=
  Circle.toUnits (ZMod.toCircle (x.toAdd.1.1 * u.toAdd.1 + x.toAdd.1.2 * u.toAdd.2))

theorem isTwistedPairing_kleinPairing :
    TensorCat.VecG.IsTwistedPairing kleinProjection kleinPairing :=
  TensorCat.VecG.isTwistedPairing_one
    (fun h h' u => by
      simp only [kleinPairing, toAdd_mul, Prod.fst_add, Prod.snd_add, ← map_mul,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring)
    (fun h u u' => by
      simp only [kleinPairing, toAdd_mul, Prod.fst_add, Prod.snd_add, ← map_mul,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring)

theorem eq_of_kleinPairing_eq (x y : Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)))
    (h : kleinProjection.toMonoidHom x = kleinProjection.toMonoidHom y)
    (hσ : ∀ u, kleinPairing x u = kleinPairing y u) : x = y := by
  have hc : Function.Injective Circle.toUnits := fun a b e =>
    Subtype.ext (congrArg Units.val e)
  have h1 := ZMod.injective_toCircle (hc (hσ (Multiplicative.ofAdd (1, 0))))
  have h2 := ZMod.injective_toCircle (hc (hσ (Multiplicative.ofAdd (0, 1))))
  simp only [toAdd_ofAdd, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact Multiplicative.toAdd.injective
    (Prod.ext (Prod.ext h1 h2) (congrArg Multiplicative.toAdd h))

/-- A functor that is a tensor equivalence induces a surjection of Grothendieck rings. -/
theorem exists_surjective_map {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] (h : IsTensorEquivalent ℂ C D) :
    ∃ f : GrothendieckRing C →+* GrothendieckRing D, Function.Surjective f := by
  obtain ⟨F, hM, ⟨hA, -, -, hl, hc⟩, hE⟩ := h
  refine ⟨GrothendieckRing.map F, fun y => ?_⟩
  induction y using GrothendieckRing.induction_on with
  | h_mk Y =>
    refine ⟨GrothendieckRing.mk (F.objPreimage Y), ?_⟩
    rw [GrothendieckRing.map_mk]
    exact GrothendieckRing.mk_eq_of_iso (F.objObjPreimageIso Y)
  | h_add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | h_neg a ha =>
    obtain ⟨a', rfl⟩ := ha
    exact ⟨-a', map_neg _ _⟩

theorem im_ringHom_eq_zero
    (φ : VerlindeRing (1 : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) Circle) →+* ℂ)
    (x : VerlindeRing (1 : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) Circle)) :
    (φ x).im = 0 := by
  have h : IsTensorEquivalent ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle isTwistedPairing_kleinPairing.abelianCocycle))
      (DrinfeldCenter (VecG ℂ
        (twistingCocycle (1 : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) Circle)))) := by
    rw [twistingCocycle_one]
    exact (TensorCat.VecG.isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing kleinProjection
      isTwistedPairing_kleinPairing (by simp) eq_of_kleinPairing_eq
      (by simp)).isTensorEquivalent
  obtain ⟨f, hf⟩ := exists_surjective_map h
  obtain ⟨e, -, -⟩ := TensorCat.VecG.exists_ringEquiv_grothendieckRing ℂ
    (mulAbelianCocycles₃.toCocycle isTwistedPairing_kleinPairing.abelianCocycle)
  suffices key : ∀ (φ : GrothendieckRing (DrinfeldCenter (VecG ℂ
      (twistingCocycle (1 : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) Circle)))) →+* ℂ)
      (a : MonoidAlgebra ℤ _), (φ (f (e a))).im = 0 by
    obtain ⟨y, hy⟩ := hf x
    obtain ⟨a, ha⟩ := e.surjective y
    rw [← hy, ← ha]
    exact key φ a
  intro φ a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    have hg : g * g = 1 := by revert g; decide
    have h1 : φ (f (e (MonoidAlgebra.of ℤ _ g))) * φ (f (e (MonoidAlgebra.of ℤ _ g))) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hg, map_one, map_one, map_one, map_one]
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2 <;> (rw [h2]; simp)
  | add a b ha hb => simp [ha, hb]
  | smul n a ha => simp [zsmul_eq_mul, Complex.mul_im, ha]

/-- At the trivial cocycle every character of the Verlinde algebra of the Klein group is real on
the lattice `1 ⊗ V`: every label is its own inverse. -/
theorem im_character_eq_zero
    (φ : VerlindeAlgebra (1 : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) Circle) →ₐ[ℂ] ℂ)
    (v : VerlindeRing (1 : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) Circle)) :
    (φ ((1 : ℂ) ⊗ₜ[ℤ] v)).im = 0 :=
  im_ringHom_eq_zero (φ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom) v

theorem exists_ringHom_eq_I :
    ∃ (φ : VerlindeRing kleinCocycle →+* ℂ) (x : VerlindeRing kleinCocycle), φ x = Complex.I := by
  have h := (TensorCat.VecG.isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing
    TensorCat.VecG.MoritaPairFour.reductionHom
    TensorCat.VecG.MoritaPairFour.isTwistedPairing_twistedPairing (by simp)
    TensorCat.VecG.MoritaPairFour.eq_of_twistedPairing_eq (by simp)).isTensorEquivalent.symm
  have h' : IsTensorEquivalent ℂ (DrinfeldCenter (VecG ℂ (twistingCocycle kleinCocycle)))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle
        TensorCat.VecG.MoritaPairFour.isTwistedPairing_twistedPairing.abelianCocycle)) := by
    rw [twistingCocycle_kleinCocycle]
    exact h
  obtain ⟨f, hf⟩ := exists_surjective_map h'
  obtain ⟨e, -, -⟩ := TensorCat.VecG.exists_ringEquiv_grothendieckRing ℂ
    (mulAbelianCocycles₃.toCocycle
      TensorCat.VecG.MoritaPairFour.isTwistedPairing_twistedPairing.abelianCocycle)
  let χ : Multiplicative (ZMod 4 × ZMod 4) →* ℂ :=
    (Units.coeHom ℂ).comp
      { toFun := fun g => TensorCat.VecG.MoritaPairFour.iPow g.toAdd.1
        map_one' := by simp
        map_mul' := fun a b => by simp [AddChar.map_add_eq_mul] }
  let φ : GrothendieckRing (DrinfeldCenter (VecG ℂ (twistingCocycle kleinCocycle))) →+* ℂ :=
    ((MonoidAlgebra.lift ℤ ℂ _ χ : MonoidAlgebra ℤ _ →+* ℂ).comp e.symm.toRingHom).comp f
  obtain ⟨x, hx⟩ := hf (e (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd ((1 : ZMod 4), 0))))
  suffices hv : φ x = Complex.I from ⟨φ, x, hv⟩
  simp only [φ, RingHom.comp_apply, hx, RingEquiv.toRingHom_eq_coe, 
    RingEquiv.symm_apply_apply, RingHom.coe_coe, MonoidAlgebra.lift_of]
  show ((TensorCat.VecG.MoritaPairFour.iPow (1 : ZMod 4) : ℂˣ) : ℂ) = Complex.I
  rw [TensorCat.VecG.MoritaPairFour.iPow, AddChar.zmodChar_apply, Units.val_pow_eq_pow_val]
  exact pow_one Complex.I

/-- At the cocycle `kleinCocycle` some character of the Verlinde algebra takes the value `i` on
the lattice `1 ⊗ V`: some label is not its own inverse. -/
theorem exists_character_eq_I :
    ∃ (φ : VerlindeAlgebra kleinCocycle →ₐ[ℂ] ℂ) (v : VerlindeRing kleinCocycle),
      φ ((1 : ℂ) ⊗ₜ[ℤ] v) = Complex.I := by
  obtain ⟨ψ, v, hv⟩ := exists_ringHom_eq_I
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ) ψ.toIntAlgHom
    (fun _ _ => Commute.all _ _), v, ?_⟩
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact hv

end FiniteGauge.VerlindeAlgebraSanity

end
