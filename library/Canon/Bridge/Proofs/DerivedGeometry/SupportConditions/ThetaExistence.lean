import Canon.DerivedGeometry.SupportedCoherent
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CatLimits.ConeSections

/-!
# The corestriction of supported coherent sheaves to coCartesian sections

A quasi-coherent sheaf sends maps of points to coCartesian edges of modules, and these stay
coCartesian in the base change to the points, in the part over the affines smooth over the
prestack and in a full part of it.  So restriction of supported coherent sheaves to these affines,
followed by a map carrying coCartesian edges to coCartesian edges, lands in coCartesian sections.

## Main results

* `InfinityCat.isCoCartesianEdge_lift_of_preimage_inf`: coCartesian edges of restricted families.
* `DerivedGeometry.Prestack.isCoCartesianEdge_supportedRestriction`
* `DerivedGeometry.Prestack.exists_sections_restriction_eq`: the corestriction.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace InfinityCat

/-- An edge of a family restricted to a part of the base and to a full part of the total space is
coCartesian when it is coCartesian in the whole family. -/
theorem isCoCartesianEdge_lift_of_preimage_inf {X S : SSet.{u}} {q : X ⟶ S} (A : S.Subcomplex)
    (P : Set (X _⦋0⦌))
    (h : Subcomplex.range ((A.preimage q ⊓ fullSubcomplex X P : X.Subcomplex).ι ≫ q) ≤ A)
    (e : ((A.preimage q ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge q e.1) :
    IsCoCartesianEdge (Subcomplex.lift _ h) e := by
  let B := A.preimage q ⊓ fullSubcomplex X P
  intro n σ₀ τ hτ he₀
  obtain ⟨σ, hσ, hσq⟩ := he n (σ₀ ≫ B.ι) (τ ≫ A.ι)
    (by rw [Category.assoc, ← Subcomplex.lift_ι _ h, reassoc_of% hτ])
    (by rw [NatTrans.comp_app_apply, he₀]; rfl)
  have hr : Subcomplex.range σ ≤ B := by
    refine le_inf ?_ (range_le_fullSubcomplex σ fun y => ?_)
    · rintro d _ ⟨x, rfl⟩
      show q.app d (σ.app d x) ∈ A.obj d
      rw [← NatTrans.comp_app_apply, hσq]
      exact (τ.app d x).2
    · have hy : y ∈ (SSet.horn (n + 2) 0).obj (op ⦋0⦌) := by
        rw [SSet.horn_obj_zero]; trivial
      exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hσ)
        ((vertex_mem_fullSubcomplex_iff _).1 (σ₀.app _ ⟨y, hy⟩).2.2)
  refine ⟨Subcomplex.lift σ hr, ?_, ?_⟩
  · rw [← cancel_mono B.ι, Category.assoc, Subcomplex.lift_ι, hσ]
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
      Subcomplex.lift_ι, hσq]

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) (N : SupportCondition Y)

/-- Restriction of a supported coherent sheaf sends the maps of affines smooth over the prestack
to coCartesian edges of the supported coherent modules. -/
theorem isCoCartesianEdge_supportedRestriction (F : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (e : (smoothPoints Y : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (supportedModulesProj Y N)
      ((supportedRestriction Y N).app _ (e, (supportedCoherent Y N : SSet.{u + 1}).σ 0 F)) := by
  refine InfinityCat.isCoCartesianEdge_lift_of_preimage_inf _ _ _ _
    (IsCoCartesianEdge.of_isPullback (isPullback_modulesOverPoints Y) ?_)
  have h := F.1.1.2.2 (𝟙 _) e.1
  rw [op_id, Functor.map_id_apply] at h
  change IsCoCartesianEdge (moduleFamilyProj k)
    (((homVertexEquiv _ _).symm (((QCoh Y).ι ≫ (QCohTensor Y).ι ≫ fst _ _).app _ F.1)).app _
      e.1) at h
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry] at h
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr h
  exact congrArg (fun r => (qcohEvaluation Y).app _ (e.1, (QCoh Y : SSet.{u + 1}).map
    (Quiver.Hom.op r) F.1)) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

/-- **The corestriction exists.**  Restriction of supported coherent sheaves to the affines smooth
over a prestack, followed by the inclusion in a fibrewise Ind-completion, lands in coCartesian
sections. -/
theorem exists_sections_restriction_eq {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) :
    ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N ≫ i) := by
  obtain ⟨-, -, hpres, ⟨hiq, -⟩, -⟩ := hi
  refine ⟨Subcomplex.lift _ (range_curry_le_coCartesianSections (q := q)
    (supportedRestriction Y N ≫ i) ?_ fun F e =>
      hpres _ (isCoCartesianEdge_supportedRestriction Y N F e)), ?_⟩
  · rw [Category.assoc, hiq, supportedRestriction_proj, whiskerLeft_fst]
  · rw [Subcomplex.lift_ι_assoc, lift_fst]

end DerivedGeometry.Prestack
