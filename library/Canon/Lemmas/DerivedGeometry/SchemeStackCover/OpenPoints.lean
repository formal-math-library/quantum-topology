import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.DerivedGeometry.OpenSubfunctor.Pairs
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The points of a scheme in an affine open

For an affine open `W` of a scheme `X` separated over a commutative ring `k`, the preimage of `W`
under a point `Spec R ⟶ X` is the spectrum of an algebra étale over `R`, universal among the
algebras over `R` in which the point lies in `W`; and the inclusion of `W` is initial among the
points in `W`.

## Main results

* `AlgebraicGeometry.Scheme.pointsIn`, with `map_mem_pointsIn_iff`.
* `AlgebraicGeometry.Scheme.hasEtaleLocalisations_pointsIn`.
* `AlgebraicGeometry.Scheme.exists_isInitial_pointsIn`.
-/

universe u

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : X.left.Opens)

/-- The points of a scheme with values in an open. -/
def pointsIn : Subfunctor ((schemePoints (CommRingCat.of k)).obj X) where
  obj R := {p | Set.range p.left ⊆ (W : Set X.left)}
  map {R S} g p hp := by
    rintro _ ⟨q, rfl⟩
    exact hp ⟨((algSpec (CommRingCat.of k)).map g.op).left q, rfl⟩

variable {X W}

/-- A pushforward of a point lies in an open when the map of spectra lands in its preimage. -/
theorem map_mem_pointsIn_iff {R S : CommAlgCat.{u} k}
    (p : ((schemePoints (CommRingCat.of k)).obj X).obj R) (g : R ⟶ S) :
    ((schemePoints (CommRingCat.of k)).obj X).map g p ∈ (pointsIn X W).obj S ↔
      Set.range ((algSpec (CommRingCat.of k)).map g.op).left ⊆ p.left ⁻¹' (W : Set X.left) :=
  ⟨fun h => by rintro _ ⟨q, rfl⟩; exact h ⟨q, rfl⟩, fun h => by
    rintro _ ⟨q, rfl⟩; exact h ⟨q, rfl⟩⟩

/-- An affine open of a scheme over `Spec k` is the spectrum of an algebra. -/
theorem exists_algSpec_range_eq {S : Over (Spec (CommRingCat.of k))} {U : S.left.Opens}
    (hU : IsAffineOpen U) :
    ∃ (B : CommAlgCat.{u} k) (j : (algSpec (CommRingCat.of k)).obj (op B) ⟶ S),
      IsOpenImmersion j.left ∧ Set.range j.left = (U : Set _) := by
  let ψ := Spec.preimage (hU.isoSpec.inv ≫ U.ι ≫ S.hom)
  let _ : Algebra k Γ(S.left, U) := ψ.hom.toAlgebra
  refine ⟨CommAlgCat.of k Γ(S.left, U), Over.homMk (hU.isoSpec.inv ≫ U.ι) ?_, ?_, ?_⟩
  · change (hU.isoSpec.inv ≫ U.ι) ≫ S.hom = Spec.map ψ
    rw [Spec.map_preimage, Category.assoc]
  · change IsOpenImmersion (hU.isoSpec.inv ≫ U.ι)
    infer_instance
  · change Set.range (hU.isoSpec.inv ≫ U.ι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (Surjective.surj (f := hU.isoSpec.inv)), Set.image_univ,
      Scheme.Opens.range_ι]

/-- Lifts along an open immersion of spectra are unique maps of algebras. -/
theorem existsUnique_algSpec_lift {T : Over (Spec (CommRingCat.of k))} {B C : CommAlgCat.{u} k}
    (j : (algSpec (CommRingCat.of k)).obj (op B) ⟶ T) [IsOpenImmersion j.left]
    (m : (algSpec (CommRingCat.of k)).obj (op C) ⟶ T) (h : Set.range m.left ⊆ Set.range j.left) :
    ∃! g : B ⟶ C, (algSpec (CommRingCat.of k)).map g.op ≫ j = m := by
  let m' : (algSpec (CommRingCat.of k)).obj (op C) ⟶ (algSpec (CommRingCat.of k)).obj (op B) :=
    Over.homMk (IsOpenImmersion.lift j.left m.left h) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w m])
  have hm : m' ≫ j = m := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage m').unop, ?_, fun g hg => ?_⟩
  · change (algSpec _).map ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage m') ≫ j = m
    rw [Functor.FullyFaithful.map_preimage, hm]
  · refine Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective (Over.OverMorphism.ext ?_))
    rw [Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage]
    refine (cancel_mono j.left).1 ?_
    exact (congrArg CommaMorphism.left hg).trans (IsOpenImmersion.lift_fac _ _ _).symm

variable (X W)

/-- **Points have étale universal maps into an affine open.** -/
theorem hasEtaleLocalisations_pointsIn [IsSeparated X.hom] (hW : IsAffineOpen W) :
    DerivedGeometry.OpenSubfunctor.HasEtaleLocalisations (pointsIn X W) := by
  rintro ⟨R, p₀⟩
  let S : Over (Spec (CommRingCat.of k)) := (algSpec (CommRingCat.of k)).obj (op R)
  let p : S ⟶ X := p₀
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  have : IsAffineHom (p.left ≫ X.hom) := by
    rw [Over.w]
    infer_instance
  have : IsAffineHom p.left := IsAffineHom.of_comp p.left X.hom
  obtain ⟨B, j, hj, hrange⟩ := exists_algSpec_range_eq (S := S) (hW.preimage p.left)
  let f : R ⟶ B := ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage j).unop
  have hf : (algSpec (CommRingCat.of k)).map f.op = j := by
    change (algSpec _).map ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage j) = j
    exact Functor.FullyFaithful.map_preimage _ _
  refine ⟨B, f, ?_, ?_, fun C g hg => ?_⟩
  · have h : IsOpenImmersion (Spec.map (CommRingCat.ofHom f.hom.toRingHom)) := by
      change IsOpenImmersion ((algSpec (CommRingCat.of k)).map f.op).left
      rwa [hf]
    exact HasRingHomProperty.Spec_iff.1
      (inferInstance : Etale (Spec.map (CommRingCat.ofHom f.hom.toRingHom)))
  · refine (map_mem_pointsIn_iff p₀ f).2 ?_
    rw [hf]
    exact hrange.le
  · replace hg := ((map_mem_pointsIn_iff p₀ g).1 hg).trans hrange.ge
    obtain ⟨h, hh, hu⟩ := existsUnique_algSpec_lift j ((algSpec (CommRingCat.of k)).map g.op) hg
    have key : ∀ h : B ⟶ C,
        f ≫ h = g ↔ (algSpec (CommRingCat.of k)).map h.op ≫ j =
          (algSpec (CommRingCat.of k)).map g.op := fun h => by
      rw [← hf, ← Functor.map_comp, ← op_comp]
      exact ⟨fun e => by rw [e], fun e => Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective e)⟩
    exact ⟨h, (key h).2 hh, fun h' h'' => hu h' ((key h').1 h'')⟩

/-- **The inclusion of an affine open is initial among the points in it.** -/
theorem exists_isInitial_pointsIn (hW : IsAffineOpen W) :
    ∃ o : (pointsIn X W).toFunctor.Elements, Nonempty (Limits.IsInitial o) := by
  obtain ⟨B, j, hj, hrange⟩ := exists_algSpec_range_eq (S := X) hW
  let o : (pointsIn X W).toFunctor.Elements :=
    (pointsIn X W).toFunctor.elementsMk B ⟨j, hrange.le⟩
  have h : ∀ a : (pointsIn X W).toFunctor.Elements,
      ∃! g : B ⟶ a.1, (algSpec (CommRingCat.of k)).map g.op ≫ j = a.2.1 := fun a =>
    existsUnique_algSpec_lift j a.2.1 (a.2.2.trans hrange.ge)
  exact ⟨o, ⟨Limits.IsInitial.ofUniqueHom
    (fun a => CategoryOfElements.homMk o a (h a).choose (Subtype.ext (h a).choose_spec.1))
    fun a g => CategoryOfElements.ext _ _ _
      ((h a).choose_spec.2 g.1 (congrArg Subtype.val g.2))⟩⟩

end AlgebraicGeometry.Scheme

end
