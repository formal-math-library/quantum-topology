import Canon.ClassicalLanglands.Picard.Maps.Tensor.Witnesses.Automorphisms
import Canon.Lemmas.ClassicalLanglands.Picard.AffineClasses
import Canon.Lemmas.RingTheory.Nilpotent.PicardGroup
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The spectrum of the dual numbers

The spectrum of `k[ε]` has an endomorphism `σ` that factors through its point.  After any change of
base `σ` acts trivially on classes of line bundles, because `ε` is nilpotent, but it takes the
function `1 + ε` to `1`.  So the inverse image of the tensor product along `σ` has the same values
as the tensor product, but it forgets an automorphism.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TensorProduct

/-- An idempotent endomorphism of a ring whose kernel is nilpotent acts trivially on the Picard
group. -/
theorem CommRing.Pic.mapRingHom_eq_self {B : Type u} [CommRing B] (ρ : B →+* B)
    (h : ∀ b, ρ (ρ b) = ρ b) (hn : ∀ b, ρ b = 0 → IsNilpotent b) (c : CommRing.Pic B) :
    CommRing.Pic.mapRingHom ρ c = c := by
  refine CommRing.Pic.mapAlgebra_quotient_injective (I := RingHom.ker ρ) hn ?_
  rw [← CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapRingHom_mapRingHom]
  refine congrArg (fun f => CommRing.Pic.mapRingHom f c) (RingHom.ext fun b => ?_)
  exact Ideal.Quotient.eq.2 (by
    rw [RingHom.mem_ker, map_sub, Algebra.algebraMap_self_apply, h, sub_self])

/-- Such an endomorphism of an affine scheme acts trivially on classes of line bundles. -/
theorem AlgebraicGeometry.Scheme.LineClass.pullback_eq_self {Y : Scheme.{u}} {B : CommRingCat.{u}}
    (i : Y ⟶ Spec B) [IsIso i] (s : Y ⟶ Y) (ρ : B ⟶ B) (hs : s ≫ i = i ≫ Spec.map ρ)
    (h : ∀ b, ρ.hom (ρ.hom b) = ρ.hom b) (hn : ∀ b, ρ.hom b = 0 → IsNilpotent b)
    (c : Y.LineClass) : pullback s c = c := by
  obtain ⟨c, rfl⟩ : ∃ d, pullback i d = c := ⟨pullback (inv i) c, by simp⟩
  rw [pullback_pullback, hs, ← pullback_pullback]
  refine congrArg (pullback i) (picEquiv.injective ?_)
  rw [picEquiv_pullback, CommRing.Pic.mapRingHom_eq_self _ h hn]

namespace ClassicalLanglands.DualPoint

variable (k : CommRingCat.{u})

/-- The dual numbers over `k`. -/
abbrev algebra : CommAlgCat.{u} k :=
  CommAlgCat.of k (DualNumber k)

/-- The map `a + b ε ↦ a` of the dual numbers to themselves. -/
def retract : algebra k ⟶ algebra k :=
  CommAlgCat.ofHom ((Algebra.ofId k (DualNumber k)).comp (TrivSqZeroExt.fstHom k k k))

/-- The spectrum of the dual numbers. -/
abbrev scheme : Over (Spec k) :=
  (algSpec k).obj (op (algebra k))

/-- The endomorphism of the spectrum of the dual numbers that factors through its point. -/
def collapse : scheme k ⟶ scheme k :=
  (algSpec k).map (retract k).op

variable {k}

theorem retract_retract (R : CommAlgCat.{u} k) (z : (algebra k ⊗ R : CommAlgCat.{u} k)) :
    (retract k ▷ R).hom ((retract k ▷ R).hom z) = (retract k ▷ R).hom z := by
  rw [CommAlgCat.whiskerRight_hom]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [retract]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem exists_sub_retract (R : CommAlgCat.{u} k) (z : (algebra k ⊗ R : CommAlgCat.{u} k)) :
    ∃ y, z - (retract k ▷ R).hom z = (DualNumber.eps ⊗ₜ[k] (1 : R)) * y := by
  rw [CommAlgCat.whiskerRight_hom]
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a x =>
    refine ⟨algebraMap k (DualNumber k) a.snd ⊗ₜ x, ?_⟩
    have h : a - (retract k).hom a = DualNumber.eps * algebraMap k (DualNumber k) a.snd := by
      ext <;> simp [retract, TrivSqZeroExt.algebraMap_eq_inl, Algebra.ofId_apply]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← h, TensorProduct.sub_tmul]
    rfl
  | add a b ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨y', hy'⟩ := hb
    exact ⟨y + y', by rw [mul_add, ← hy, ← hy', map_add]; ring⟩

/-- Over any algebra the map `a + b ε ↦ a` is zero only on nilpotent elements. -/
theorem isNilpotent_of_retract_eq_zero (R : CommAlgCat.{u} k)
    (z : (algebra k ⊗ R : CommAlgCat.{u} k)) (hz : (retract k ▷ R).hom z = 0) : IsNilpotent z := by
  obtain ⟨y, hy⟩ := exists_sub_retract R z
  refine ⟨2, ?_⟩
  rw [hz, sub_zero] at hy
  rw [hy, mul_pow, sq (DualNumber.eps ⊗ₜ[k] (1 : R)), Algebra.TensorProduct.tmul_mul_tmul,
    DualNumber.eps_mul_eps, TensorProduct.zero_tmul, zero_mul]

/-- Over any algebra the endomorphism of the dual numbers acts trivially on classes of line
bundles. -/
theorem pullback_collapse (R : CommAlgCat.{u} k)
    (c : (scheme k ⊗ (algSpec k).obj (op R)).left.LineClass) :
    Scheme.LineClass.pullback (collapse k ▷ (algSpec k).obj (op R)).left c = c := by
  let μ := Functor.LaxMonoidal.μ (algSpec k) (op (algebra k)) (op R)
  have hμ := (Over.forget _).map_isIso μ
  have h := congrArg (Over.forget _).map
    (Functor.LaxMonoidal.μ_natural_left (algSpec k) (retract k).op (op R))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact @Scheme.LineClass.pullback_eq_self _ _ ((Over.forget _).map μ) hμ
    ((Over.forget _).map (collapse k ▷ (algSpec k).obj (op R)))
    (CommRingCat.ofHom (retract k ▷ R).hom.toRingHom) h (retract_retract R)
    (isNilpotent_of_retract_eq_zero R) c

variable (k)

/-- The function `1 + ε`. -/
def onePlusEps : Γ((scheme k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).inv.hom (1 + DualNumber.eps)

theorem isUnit_onePlusEps : IsUnit (onePlusEps k) :=
  (IsUnit.of_mul_eq_one (1 - DualNumber.eps) (by
    rw [← sq_sub_sq, one_pow, sq, DualNumber.eps_mul_eps, sub_zero])).map _

theorem collapse_onePlusEps : (collapse k).left.appTop (onePlusEps k) = 1 := by
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (retract k).hom.toRingHom)) (1 + DualNumber.eps)).symm.trans ?_
  exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).inv.hom
    (show (retract k).hom (1 + DualNumber.eps) = 1 by simp [retract])).trans (map_one _)

theorem onePlusEps_ne_one [Nontrivial k] : onePlusEps k ≠ 1 := fun h => by
  have h' := (Scheme.ΓSpecIso (CommRingCat.of
    (DualNumber k))).symm.commRingCatIsoToRingEquiv.injective (h.trans (map_one _).symm)
  simpa using congrArg TrivSqZeroExt.snd h'

/-- The function `1 + ε` on the product with the base. -/
def productUnit : (Γ((scheme k ⊗ (algSpec k).obj (op (CommAlgCat.of k k))).left, ⊤))ˣ :=
  Units.map (fst (scheme k) ((algSpec k).obj (op (CommAlgCat.of k k)))).left.appTop.hom.toMonoidHom
    (isUnit_onePlusEps k).unit

theorem collapse_productUnit :
    (collapse k ▷ (algSpec k).obj (op (CommAlgCat.of k k))).left.appTop (productUnit k).1 = 1 := by
  have h := congrArg (fun f => f.left.appTop.hom (onePlusEps k))
    (whiskerRight_fst (collapse k) ((algSpec k).obj (op (CommAlgCat.of k k))))
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact (congrArg _ (collapse_onePlusEps k)).trans (map_one _)

theorem productUnit_ne_one [Nontrivial k] : productUnit k ≠ 1 := fun h => by
  let j : scheme k ⟶ scheme k ⊗ (algSpec k).obj (op (CommAlgCat.of k k)) :=
    lift (𝟙 _) ((algSpec k).map (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k))).op)
  have hj := congrArg (fun f => f.left.appTop.hom (onePlusEps k))
    (lift_fst (𝟙 (scheme k))
      ((algSpec k).map (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k))).op))
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hj
  refine onePlusEps_ne_one k (Eq.trans ?_ (hj.symm.trans ((congrArg j.left.appTop.hom
    (congrArg Units.val h)).trans (map_one _))))
  simp

open DerivedGeometry PicardMapsTests PicardTensorMapTests
open PicardPrestackTests (baseChange hom_over_id_iff)

/-- The morphism `(L, M) ↦ σ^* (L ⊗ M)` from the square of the Picard stack. -/
def collapsedTensor :
    (picardSquare (scheme k)).toBasedCategory ⥤ᵇ (picardPrestack (scheme k)).toBasedCategory :=
  (FurtherTheory.picardTensor (scheme k)).comp (pullbackMap (collapse k))

variable {k}

/-- Isomorphic line bundles are joined by a morphism over the identity. -/
theorem exists_isHomLift_id {X : Over (Spec k)} {R : CommAlgCat.{u} k}
    {L M : (baseChange X R).LineBundle} (e : Nonempty (L.1 ≅ M.1)) :
    ∃ φ : pointOf X R L ⟶ pointOf X R M, (picardPrestack X).p.IsHomLift (𝟙 R) φ := by
  obtain ⟨φ, hφ⟩ := (hom_over_id_iff X R L M).2 e
  have h := IsHomLift.map (picardPrestack X).p φ
  rw [hφ] at h
  exact ⟨φ, h⟩

/-- The value at a pair `(L, M)` of line bundles is `L ⊗ M`, up to isomorphism. -/
theorem exists_hom_collapsedTensor {R : CommAlgCat.{u} k}
    (L M : (baseChange (scheme k) R).LineBundle) :
    ∃ φ : pointOf (scheme k) R ⟨Scheme.Modules.tensorObj L.1 M.1, L.2.tensorObj M.2⟩ ⟶
        (collapsedTensor k).obj (pairOf (scheme k) R L M),
      (picardPrestack (scheme k)).p.IsHomLift (𝟙 R) φ := by
  obtain ⟨N, h, ⟨e⟩⟩ := FurtherTheory.PicardTensorSanity.exists_value L M
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 (pullback_collapse R (Scheme.LineClass.mk N.1 N.2))
  have h' : (collapsedTensor k).obj (pairOf (scheme k) R L M) =
      pointOf (scheme k) R ⟨_, N.2.pullback (collapse k ▷ (algSpec k).obj (op R)).left⟩ :=
    congrArg (pullbackMap (collapse k)).obj h
  rw [h']
  exact exists_isHomLift_id ⟨e.symm ≪≫ i.symm⟩

/-- The automorphism `(1 + ε, 1)` of a pair of line bundles becomes the identity. -/
theorem collapsedTensor_map_pairScale
    (L M : (baseChange (scheme k) (CommAlgCat.of k k)).LineBundle) :
    (collapsedTensor k).map (pairScale L M (productUnit k) 1) = 𝟙 _ := by
  have h : collapsedTensor k =
    (FurtherTheory.picardTensor (scheme k)).comp (pullbackMap (collapse k)) := rfl
  exact map_pairScale_eq_id h L M _ (collapse_productUnit k)

end ClassicalLanglands.DualPoint

end
