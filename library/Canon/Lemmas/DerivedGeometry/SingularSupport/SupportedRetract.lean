import Canon.Lemmas.CategoryTheory.Idempotents.EssImage
import Canon.Lemmas.DerivedGeometry.SingularSupport.VertexInvariance
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# Coherent sheaves with prescribed support are closed under retracts

Evaluation at an affine smooth over a prestack is a functor of quasicategories, so it carries
retracts to retracts; as coherence with prescribed singular support passes to retracts of modules,
it passes to retracts of quasi-coherent sheaves.

## Main results

* `DerivedGeometry.Prestack.mem_supportedCoherent_of_retract`;
* `DerivedGeometry.Prestack.isIdempotentComplete_supportedCoherent`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Retracts of coherent modules with prescribed support, over the algebra of any vertex. -/
theorem isCoherentWithSupport_of_retract_fibre {v : (DGAlgebra k) _⦋0⦌}
    {N : Set (PrimeSpectrum (DG.SingularityRing (algebraOf v).1))}
    {x y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (SSet.hoObj x) (SSet.hoObj y))
    (hy : IsCoherentWithSupport (algebraOf v) N y.1.1) :
    IsCoherentWithSupport (algebraOf v) N x.1.1 := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  exact IsCoherentWithSupport.of_retract (R := R) hy r.i r.r r.retract

namespace Prestack

variable {Y : Prestack k} {N : SupportCondition Y} {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The value of a sheaf at a point is its evaluation there. -/
theorem sectionValue_eq_underlyingEvaluation (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    sectionValue Y G y = ((underlyingEvaluation Y y).app _ G).1.1 := by
  rw [sectionValue, qcohEvaluation, MonoidalClosed.uncurry_natural_left]
  refine congrArg (fun z => (MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)).app (op ⦋0⦌)
    (z, G.1)) ?_
  show y = (dgPoints Y : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- **The coherent sheaves with prescribed singular support are closed under retracts.** -/
theorem mem_supportedCoherent_of_retract (r : Retract (SSet.hoObj F) (SSet.hoObj F'))
    (h : F' ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) :
    F ∈ (supportedCoherent Y N).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff F).2 fun y => ?_
  have h' := (vertex_mem_fullSubcomplex_iff F').1 h y
  rw [sectionValue_eq_underlyingEvaluation] at h' ⊢
  exact isCoherentWithSupport_of_retract_fibre
    (v := (dgPoints.algebra Y).app _ y.1) (N := N y)
    (r.map (SSet.hoFunctor.map (underlyingEvaluation Y y.1)).toFunctor) h'

/-- The coherent sheaves with prescribed singular support are closed under isomorphism. -/
theorem mem_supportedCoherent_of_iso (e : SSet.hoObj F ≅ SSet.hoObj F')
    (h : F' ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) :
    F ∈ (supportedCoherent Y N).obj (op ⦋0⦌) :=
  mem_supportedCoherent_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ h

/-- **The coherent sheaves with prescribed singular support form an idempotent complete
subcategory** of the quasi-coherent sheaves when idempotents split among these. -/
theorem isIdempotentComplete_supportedCoherent
    [IsIdempotentComplete ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory] :
    IsIdempotentComplete
      ((SSet.truncation 2).obj (supportedCoherent Y N : SSet.{u + 1})).HomotopyCategory := by
  have := quasicategory_qcoh Y
  let P : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
    {F | ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
        (sectionValue Y F y.1)}
  let J := SSet.Truncated.mapHomotopyCategory
    ((SSet.truncation 2).map (supportedCoherent Y N).ι)
  have : J.Full := full_mapHomotopyCategory_ι P
  have : J.Faithful := faithful_mapHomotopyCategory_ι P
  refine J.isIdempotentComplete_of_essImage_retract fun G X r => ?_
  obtain ⟨⟨F⟩⟩ := G
  obtain ⟨⟨F'⟩⟩ := X
  exact ⟨SSet.hoObj ⟨F, mem_supportedCoherent_of_retract (F := F) (F' := F'.1) r F'.2⟩, ⟨Iso.refl _⟩⟩

end Prestack

end DerivedGeometry
