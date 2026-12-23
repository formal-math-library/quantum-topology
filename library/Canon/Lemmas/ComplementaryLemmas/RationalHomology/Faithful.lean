/-
Endomorphisms of a complex abelian variety are determined by their action on rational homology.
-/
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Homology
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.PolarizationForm
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Rosati

/-!
# The action of endomorphisms on rational homology is faithful

* `ComplementaryLemmas.Homology.homologyMap_injective`: a morphism of complex abelian varieties up to
  isogeny is determined by its map on rational homology.
* `ComplementaryLemmas.Homology.rosati_eq_neg`: on an elliptic curve the Rosati involution of a square root
  of `-1` is its conjugate.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Homology

open RationalHomology

/-- Morphisms of varieties over an algebraically closed field are determined by their values at
rational points. -/
theorem hom_ext_of_point {k : Type u} [Field k] [IsAlgClosed k] {A B : Over (Spec (.of k))}
    [IsReduced A.left] [LocallyOfFiniteType A.hom] [IsSeparated B.hom] [LocallyOfFiniteType B.hom]
    {f g : A ⟶ B} (h : ∀ x : 𝟙_ _ ⟶ A, x ≫ f = x ≫ g) : f = g := by
  have : LocallyOfFiniteType (f.left ≫ B.hom) := by
    rw [Over.w]
    infer_instance
  refine Over.OverMorphism.ext (ext_of_apply_eq B.hom Set.univ isClosed_univ.isLocallyClosed
    dense_univ (fun z _ hz => ?_) ((Over.w f).trans (Over.w g).symm))
  let p := (pointEquivClosedPoint A.hom).symm ⟨z, hz⟩
  have hp : p.1 (IsLocalRing.closedPoint k) = z :=
    congrArg Subtype.val ((pointEquivClosedPoint A.hom).apply_symm_apply ⟨z, hz⟩)
  have h1 := congrArg (fun y => y.left (IsLocalRing.closedPoint k)) (h (Over.homMk p.1 p.2))
  change f.left (p.1 _) = g.left (p.1 _) at h1
  rwa [hp] at h1

variable {A B : IsogenyCategory ℂ ℚ} (E : ExponentialUniformization A.toOver)
  (E' : ExponentialUniformization B.toOver)

/-- **A morphism of complex abelian varieties up to isogeny is determined by its map on rational
homology.** -/
theorem homologyMap_injective : Function.Injective (homologyMap E E') := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨q, f, rfl⟩ := WeilPairing.exists_eq_smul_tmul u
  obtain rfl | hq := eq_or_ne q 0
  · exact zero_smul ℚ _
  have h1 : homologyMap E E' ((1 : ℚ) ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver B.toOver) = 0 :=
    (smul_eq_zero_iff_right hq).1 ((map_smul (homologyMap E E') q _).symm.trans hu)
  have h2 (v : E.torus.L) : derivative E E' f.hom v.1 = 0 := by
    have h := (homologyMap_tmul E E' 1 1 f v).symm.trans (LinearMap.congr_fun h1 (1 ⊗ₜ v))
    rw [_root_.one_mul] at h
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ E'.torus.L 1)).1 h
    have hs' : (s : ℤ) • derivative E E' f.hom v.1 = 0 := congrArg Subtype.val hs
    rw [← Int.cast_smul_eq_zsmul ℂ] at hs'
    exact (smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero s.2))).1 hs'
  have h3 : (derivative E E' f.hom).restrictScalars ℝ = 0 :=
    LinearMap.ext_on E.isFull.2 fun v hv => h2 ⟨v, hv⟩
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom
  have h4 : f.hom = 1 := hom_ext_of_point fun x => by
    obtain ⟨v, hv⟩ := E.exp_surjective (.ofMul x)
    have h := exp_derivative E E' f.hom v
    rw [hv, show derivative E E' f.hom v = 0 from LinearMap.congr_fun h3 v, map_zero] at h
    exact h.symm.trans (MonObj.comp_one x).symm
  rw [show f = 0 from HomGroup.ext h4, TensorProduct.tmul_zero, smul_zero]

variable (b : Module.Basis (Fin 2) ℤ E.torus.L)

include b in
/-- **On an elliptic curve the Rosati involution of a square root of `-1` is its conjugate.** -/
theorem rosati_eq_neg {N : NeronSeveri A} {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p)
    {u : End A} (hu : u * u = -1) : N.rosati hp u = -u := by
  have hu' : endAction E u * endAction E u = -1 := by rw [← map_mul, hu, map_neg, map_one]
  have hw := periodValue_ne_zero N default E b hp
  refine homologyMap_injective E E (LinearMap.ext fun x => sub_eq_zero.1
    (eq_zero_of_planeForm_eq_zero b fun z => ?_))
  have h := WeilPairing.polarizationForm_rosati N default hp u
    ((periodTateMap E).toIntLinearMap.baseChange ℚ z)
    ((periodTateMap E).toIntLinearMap.baseChange ℚ x)
  rw [← comparison_homologyMap E E, ← comparison_homologyMap E E,
    polarizationForm_baseChange N _ p E b, polarizationForm_baseChange N _ p E b] at h
  have h1 := smul_left_injective ℚ hw h
  have h2 := planeForm_apply_left b hu' z x
  rw [map_sub, map_neg, LinearMap.neg_apply, map_neg]
  change planeForm b (homologyMap E E u z) x = -planeForm b z (homologyMap E E u x) at h2
  rw [← h1, h2, sub_self]

end ComplementaryLemmas.Homology
