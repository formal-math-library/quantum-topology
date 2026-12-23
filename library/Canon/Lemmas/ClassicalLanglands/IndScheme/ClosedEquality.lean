import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.LanglandsTheory.ChartDetect.PointEqualizer

/-!
# Points of an ind-projective functor agree on a closed locus

Two points in an algebra of a functor that is ind-projective over a separated scheme come from two
points of one projective scheme, so they agree after exactly the changes of algebras that kill one
ideal.  So the points which a natural self-map fixes form a closed subfunctor.

## Main results

* `AlgebraicGeometry.IsIndProjectiveOnAlgebras.exists_map_eq_iff_comp_eq`: the projective scheme.
* `AlgebraicGeometry.IsIndProjectiveOnAlgebras.exists_ideal_map_eq_iff`: the ideal.
* `AlgebraicGeometry.IsIndProjectiveOnAlgebras.exists_isClosedSubfunctor_fixed`: the fixed points.
-/

universe u w

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- A scheme that is projective over a separated one is separated. -/
theorem IsProjectiveOver.isSeparated {Z Y : Over (Spec (CommRingCat.of k))} {q : Z ⟶ Y}
    (hq : IsProjectiveOver q) [IsSeparated Y.hom] : IsSeparated Z.hom := by
  obtain ⟨n, i, hi, hiq⟩ := hq
  have : IsSeparated q.left := by
    rw [← hiq]
    infer_instance
  rw [← Over.w q]
  infer_instance

variable {F : CommAlgCat.{u} k ⥤ Type (max u w)} {Y : Over (Spec (CommRingCat.of k))}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{w}}

/-- Two points of an ind-projective functor come from two points of one projective scheme. -/
theorem IsIndProjectiveOnAlgebras.exists_map_eq_iff_comp_eq
    (hp : IsIndProjectiveOnAlgebras (k := CommRingCat.of k) (F := F) p) {R : CommAlgCat.{u} k}
    (a b : F.obj R) : ∃ (Z : Over (Spec (CommRingCat.of k))) (q : Z ⟶ Y)
      (x y : LanglandsStatement.testScheme R ⟶ Z), IsProjectiveOver q ∧
        ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), F.map φ a = F.map φ b ↔
          LanglandsStatement.testHom φ ≫ x = LanglandsStatement.testHom φ ≫ y := by
  obtain ⟨J, _, _, Z, ι, hZ, hq⟩ := hp
  obtain ⟨i, x, rfl⟩ := hZ.exists_preimage R a
  obtain ⟨j, y, rfl⟩ := hZ.exists_preimage R b
  obtain ⟨q, hq', -⟩ := hq (IsFiltered.max i j)
  have hι {i' : J} (f : i' ⟶ IsFiltered.max i j) (S : CommAlgCat.{u} k) (φ : R ⟶ S) x :
      F.map φ ((ι i').app R x) = (ι (IsFiltered.max i j)).app S
        ⟨(LanglandsStatement.testHom φ ≫ x.down ≫ Z.map f :
          LanglandsStatement.testScheme S ⟶ Z.obj (IsFiltered.max i j))⟩ := by
    refine (congrArg (F.map φ) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hZ.naturality f) R) x).symm).trans ?_
    exact (NatTrans.naturality_apply (ι (IsFiltered.max i j)) φ _).symm
  refine ⟨_, q, x.down ≫ Z.map (IsFiltered.leftToMax i j),
    y.down ≫ Z.map (IsFiltered.rightToMax i j), hq', fun S φ => ?_⟩
  rw [hι (IsFiltered.leftToMax i j), hι (IsFiltered.rightToMax i j)]
  exact (hZ.injective _ S).eq_iff.trans ULift.up_inj

/-- **Two points of an ind-projective functor agree on a closed locus.** -/
theorem IsIndProjectiveOnAlgebras.exists_ideal_map_eq_iff [IsSeparated Y.hom]
    (hp : IsIndProjectiveOnAlgebras (k := CommRingCat.of k) (F := F) p) {R : CommAlgCat.{u} k}
    (a b : F.obj R) : ∃ J : Ideal R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      F.map φ a = F.map φ b ↔ ∀ r ∈ J, φ r = 0 := by
  obtain ⟨Z, q, x, y, hq, h⟩ := hp.exists_map_eq_iff_comp_eq a b
  have := hq.isSeparated
  exact (LanglandsTheory.exists_ideal_testHom_comp_eq_iff x y).imp fun I hI S φ =>
    (h S φ).trans (hI S φ)

/-- **The points fixed by a natural self-map of an ind-projective functor form a closed
subfunctor.** -/
theorem IsIndProjectiveOnAlgebras.exists_isClosedSubfunctor_fixed [IsSeparated Y.hom]
    (hp : IsIndProjectiveOnAlgebras (k := CommRingCat.of k) (F := F) p) (η : F ⟶ F) :
    ∃ Z : Subfunctor F, IsClosedSubfunctor Z ∧ ∀ R, Z.obj R = {x | η.app R x = x} := by
  refine ⟨{ obj := fun R => {x | η.app R x = x}, map := fun {R S} φ x hx => ?_ }, fun R x => ?_,
    fun R => rfl⟩
  · exact (NatTrans.naturality_apply η φ x).trans
      (congrArg (F.map φ) (show η.app R x = x from hx))
  · obtain ⟨I, hI⟩ := hp.exists_ideal_map_eq_iff (η.app R x) x
    refine ⟨I, fun S φ => ?_⟩
    show η.app S (F.map φ x) = F.map φ x ↔ _
    rw [NatTrans.naturality_apply η φ x]
    exact hI S φ

end AlgebraicGeometry

end
