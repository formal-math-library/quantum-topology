import Canon.CategoryTheory.Presentable.DGCategory.Cont
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective

/-!
# Continuous and exact functors

A functor is continuous and exact if it preserves small colimits and finite limits.  Between stable
infinity-categories it is enough that it preserves small colimits, and in general that it has an
adjoint on both sides.  Functors to and from an infinity-category of zero objects have.

## Main results

* `ComplementaryLemmas.isContinuousExact_of_preservesSmallColimits`
* `ComplementaryLemmas.isContinuousExact_of_adjunctions`
* `ComplementaryLemmas.nonempty_adjunction_of_isZeroVertex`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat

namespace ComplementaryLemmas

/-- **A functor of stable infinity-categories that preserves small colimits is exact.** -/
theorem isContinuousExact_of_preservesSmallColimits [UnivLE.{w, u}] {C D : SSet.{u}}
    (hC : IsStableCategory C) (hD : IsStableCategory D) {F : C ⟶ D}
    (hF : PreservesSmallColimits.{w} F) : IsContinuousExact.{w} F := by
  have := hC.quasicategory
  have := hD.quasicategory
  exact ⟨isRightExact_op_of_map_pushoutSquares hC hD F
    (fun _ => isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero) fun _ =>
      isPushoutSquare_comp_of_preserves ((preservesSmallColimits_iff _).1 hF _ inferInstance), hF⟩

variable {C D : SSet.QCat.{u}}

/-- **A functor with an adjoint on both sides is continuous and exact.** -/
theorem isContinuousExact_of_adjunctions {F F' : C ⟶ D} {G : D ⟶ C} (a : Adjunction F G)
    (b : Adjunction G F') : IsContinuousExact.{w} G.hom := by
  obtain ⟨a'⟩ := nonempty_adjunction_qcatOpMap_iff.2 ⟨a⟩
  exact ⟨fun _ _ _ _ hc => a'.mapsToColimit hc, fun _ _ _ _ hc => b.mapsToColimit hc⟩

/-- If all objects of `C` are zero and `F` carries them to zero objects, every functor `G` back is
right adjoint to `F`. -/
theorem nonempty_adjunction_of_isZeroVertex (F : C ⟶ D) (G : D ⟶ C)
    (hC : ∀ x, IsZeroVertex C.obj x) (hF : ∀ x, IsZeroVertex D.obj (F.hom.app _ x)) :
    Nonempty (Adjunction F G) := by
  have := C.property
  have := D.property
  have iso {A : SSet.{u}} [Quasicategory A] {x y : A _⦋0⦌} (hx : IsZeroVertex A x)
      (hy : IsZeroVertex A y) (f : hoObj x ⟶ hoObj y) : IsIso f :=
    Limits.isIso_of_isInitial (isZero_hoObj hx).isInitial (isZero_hoObj hy).isInitial f
  obtain ⟨u, u₀, u₁⟩ := exists_homotopy_of_isStronglyInitial_values (𝟙 C.obj) (F.hom ≫ G.hom)
    fun x => isStronglyInitial_of_isHomInitial (hC x).1
  obtain ⟨c, c₀, c₁⟩ := exists_homotopy_of_isStronglyInitial_values (G.hom ≫ F.hom) (𝟙 D.obj)
    fun x => isStronglyInitial_of_isHomInitial (hF _).1
  exact ⟨(Adjunction.exists_of_isIso_components u c u₀ u₁ c₀ c₁ (fun _ => iso (hF _) (hF _) _)
    fun _ => iso (hC _) (hC _) _).choose⟩

/-- If all objects of `C` are zero and `F` carries them to zero objects, every functor `G` back is
left adjoint to `F`. -/
theorem nonempty_adjunction_of_isZeroVertex' (F : C ⟶ D) (G : D ⟶ C)
    (hC : ∀ x, IsZeroVertex C.obj x) (hF : ∀ x, IsZeroVertex D.obj (F.hom.app _ x)) :
    Nonempty (Adjunction G F) :=
  nonempty_adjunction_qcatOpMap_iff.1 (nonempty_adjunction_of_isZeroVertex (qcatOpMap F)
    (qcatOpMap G) (fun x => (isZeroVertex_op_iff (opObjEquiv x)).2 (hC _))
      fun x => (isZeroVertex_op_iff (F.hom.app _ (opObjEquiv x))).2 (hF _))

end ComplementaryLemmas
