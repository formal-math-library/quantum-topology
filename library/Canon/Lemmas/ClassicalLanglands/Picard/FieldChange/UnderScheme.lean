import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Product
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.UnderFieldProduct

/-!
# Schemes over an algebra, seen over the base ring

Let `K` be an algebra over `k` and `V` a scheme over `K`.  The points of `V`, seen over `k`, are the
points over `k`-algebras of the scheme `V` over `k`.

## Main definitions

* `ClassicalLanglands.underScheme k V`: the scheme `V` over `k`.
* `ClassicalLanglands.underSchemePoints k V`: the morphism of prestacks.

## Main results

* `ClassicalLanglands.isPointEquivalence_underSchemePoints`: it is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open DerivedGeometry ClassicalPrestack CommAlgCat
open LanglandsTheory.BunPicard (ReachesPoints)
open SatakeTheory (IsPointEquivalence)

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  (V : Over (Spec (CommRingCat.of K)))

variable (k) in
/-- A scheme over `K`, as a scheme over `k`. -/
def underScheme : Over (Spec (CommRingCat.of k)) :=
  (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj V

variable (k) in
/-- The points of a scheme over `K`, as points over `k`. -/
def underSchemePoints : ((schemePrestack V).underField k).toBasedCategory ⥤ᵇ
    (schemePrestack (underScheme k V)).toBasedCategory where
  obj v := ⟨(restrictScalarsAlgebraMap k K).obj v.1, Over.homMk v.2.left
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Over.w v.2)).trans
      (algSpec_hom_comp k K v.1)))⟩
  map φ := CategoryOfElements.homMk _ _ ((restrictScalarsAlgebraMap k K).map φ.1)
    (Over.OverMorphism.ext (congrArg CommaMorphism.left φ.2 :))
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable {V}

instance : (underSchemePoints k V).toFunctor.Faithful where
  map_injective h := CategoryOfElements.ext _ _ _
    ((restrictScalarsAlgebraMap k K).map_injective (congrArg Subtype.val h))

/-- A map of `k`-algebras that respects points of `V` respects the scalars. -/
theorem comp_scalarsOf_of_point {A B : CommAlgCat.{u} K}
    {x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ V}
    {y : (algSpec (CommRingCat.of K)).obj (op B) ⟶ V}
    {g : (restrictScalarsAlgebraMap k K).obj A ⟶ (restrictScalarsAlgebraMap k K).obj B}
    (h : ((algSpec (CommRingCat.of k)).map g.op).left ≫ x.left = y.left) :
    g.hom.comp (scalarsOf k A) = scalarsOf k B := by
  have h' : ((algSpec (CommRingCat.of k)).map g.op).left ≫
      ((algSpec (CommRingCat.of K)).obj (op A)).hom =
        ((algSpec (CommRingCat.of K)).obj (op B)).hom :=
    (congrArg (_ ≫ ·) (Over.w x).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ V.hom) h).trans (Over.w y)))
  have e : CommRingCat.ofHom (algebraMap K A) ≫ CommRingCat.ofHom g.hom.toRingHom =
      CommRingCat.ofHom (algebraMap K B) :=
    Spec.map_injective ((Spec.map_comp _ _).trans h')
  ext t
  exact congr($(e).hom t)

instance : (underSchemePoints k V).toFunctor.Full where
  map_surjective {v w} m := by
    have h : ((algSpec (CommRingCat.of k)).map m.1.op).left ≫ v.2.left = w.2.left :=
      congrArg CommaMorphism.left m.2
    obtain ⟨g, hg⟩ := exists_restrictScalars_map_eq m.1 (comp_scalarsOf_of_point h)
    refine ⟨CategoryOfElements.homMk _ _ g (Over.OverMorphism.ext ?_),
      CategoryOfElements.ext _ _ _ hg⟩
    rw [← hg] at h
    exact h

/-- A point of `V` over a `k`-algebra gives scalars in `K`. -/
theorem exists_scalars {R : CommAlgCat.{u} k}
    (y : (algSpec (CommRingCat.of k)).obj (op R) ⟶ underScheme k V) :
    ∃ s : K →ₐ[k] R, Spec.map (CommRingCat.ofHom s.toRingHom) = y.left ≫ V.hom := by
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of K ⟶ CommRingCat.of R, Spec.map φ = y.left ≫ V.hom :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  have e : CommRingCat.ofHom (algebraMap k K) ≫ φ = CommRingCat.ofHom (algebraMap k R) := by
    refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
    exact (congrArg (· ≫ _) hφ).trans ((Category.assoc _ _ _).trans (Over.w y))
  exact ⟨{ φ.hom with commutes' := fun c => congr($(e).hom c) }, hφ⟩

theorem reachesPoints_underSchemePoints : ReachesPoints (underSchemePoints k V) := fun z => by
  obtain ⟨R, y⟩ := z
  obtain ⟨s, hs⟩ := exists_scalars y
  let x : (algSpec (CommRingCat.of K)).obj (op (ofScalars s)) ⟶ V := Over.homMk y.left hs.symm
  let i := eqToHom (eq_restrictScalars_ofScalars s).symm
  refine ⟨⟨ofScalars s, x⟩, CategoryOfElements.homMk _ _ i (Over.OverMorphism.ext ?_), ?_⟩
  · have hi : CommRingCat.ofHom i.hom.toRingHom = 𝟙 (CommRingCat.of R) := by
      ext t
      exact eqToHom_restrictScalars_apply (s := s) rfl _ t
    exact (congrArg (· ≫ y.left) ((congrArg Spec.map hi).trans (Spec.map_id _))).trans
      (Category.id_comp _)
  · exact IsHomLift.of_fac' _ _ _ (eq_restrictScalars_ofScalars s).symm rfl
      ((congrArg (i ≫ ·) (Category.id_comp _)).trans (Category.comp_id i)).symm

variable (k V) in
/-- **The points of a scheme over `K`, seen over `k`**, are those of the scheme over `k`. -/
theorem isPointEquivalence_underSchemePoints : IsPointEquivalence (underSchemePoints k V) :=
  .of_full_faithful reachesPoints_underSchemePoints

end ClassicalLanglands

end
