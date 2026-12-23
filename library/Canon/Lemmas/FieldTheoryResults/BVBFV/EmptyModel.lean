/-
The empty piece of a disjoint union.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.EmptyPiece

/-!
# The empty manifold as a piece

The empty manifold has one gauge fixing and no residual fields, and every manifold is the gluing
of the empty one with itself along nothing.

## Main definitions

* `FieldTheoryResults.BVBFV.EmptyPieceModel.emptyGluing`, `emptyGauge`, `emptyBases`.
-/

open scoped Manifold ContDiff
open Module Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.EmptyPieceModel

open _root_.BVBFV _root_.BVBFV.EmptyModel

/-- A polarised manifold is the gluing of the empty one to itself along nothing. -/
def emptyGluing {n : ℕ} (P : PolarisedManifold n) : BoundaryGluing (emptyPiece n) P P where
  S := (emptyPiece n).N
  topS := (emptyPiece n).topN
  chartedS := (emptyPiece n).chartedN
  smoothS := (emptyPiece n).smoothN
  t2S := (emptyPiece n).t2N
  compactS := (emptyPiece n).compactN
  seamOrientation := noPoints n
  seam₁ := fun s => (s : Empty).elim
  seam₁_spec := ⟨fun s => (s : Empty).elim, @Topology.IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _, fun s => (s : Empty).elim,
    (eq_empty_of_forall_notMem fun _ hx => (hx.choose : Empty).elim : range _ = ∅) ▸ isClopen_empty,
    fun _ hx => (hx.choose : Empty).elim⟩
  seam₂ := fun s => (s : Empty).elim
  seam₂_spec := ⟨fun s => (s : Empty).elim, @Topology.IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _, fun s => (s : Empty).elim,
    (eq_empty_of_forall_notMem fun _ hx => (hx.choose : Empty).elim : range _ = ∅) ▸ isClopen_empty,
    fun _ hx => (hx.choose : Empty).elim⟩
  seam := fun s => (s : Empty).elim
  fold := Sum.elim (fun x => (x : Empty).elim) id
  isCutAlong := isCutAlong_emptyPiece P
  preserves_fold := (Orientation.preserves_sum_iff _ _ _ _).2
    ⟨fun x => (x : Empty).elim, fun x => Orientation.preservesAt_id _ x⟩
  outer := Sum.inr
  outer_spec := ⟨ContMDiff.inr, Sum.inr_injective, by
      ext (x | x)
      · exact (x : Empty).elim
      · exact ⟨fun _ => Or.inr ⟨x, fun h => (h.choose : Empty).elim, rfl⟩, fun _ => ⟨x, rfl⟩⟩,
    fun _ => rfl, by
      ext x
      exact ⟨fun h => Or.inr ⟨x, h, rfl⟩, fun h =>
        h.elim (fun h' => absurd h'.choose_spec.2 Sum.inl_ne_inr)
          fun h' => Sum.inr.inj h'.choose_spec.2 ▸ h'.choose_spec.1⟩⟩

/-- The empty manifold has no cohomology. -/
theorem subsingleton_empty (k : ℕ) :
    Subsingleton ((emptyPiece 0).cohomologyA k) ∧ Subsingleton ((emptyPiece 0).cohomologyB k) := by
  constructor <;> refine ⟨fun a b => ?_⟩ <;>
    (obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
     obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
     exact congrArg _ (Subtype.ext (Subtype.ext (funext fun x => (x : Empty).elim))))

/-- The gauge fixing of nothing. -/
def emptyGauge : GaugeFixing (emptyPiece 0) where
  repA _ := 0
  classA_repA p _ := @Subsingleton.elim _ (subsingleton_empty p).1 _ _
  repB _ := 0
  classB_repB p _ := @Subsingleton.elim _ (subsingleton_empty p).2 _ _
  propagator x := (x.1 : Empty).elim
  isPropagator := ⟨⟨fun x => (x.1 : Empty).elim, fun x => (x : Empty).elim⟩,
    fun z => (z : Empty).elim, fun z => (z : Empty).elim,
    ⟨fun _ => 0, fun p => have := (subsingleton_empty (p : ℕ)).1; Basis.empty _,
      fun p => have := (subsingleton_empty (0 + 1 - (p : ℕ))).2; Basis.empty _,
      fun _ i => i.elim0, fun x => (x.1 : Empty).elim⟩,
    fun y => (y : Empty).elim⟩

/-- Its residual coordinates. -/
def emptyBases : ResidualBases emptyGauge where
  rank _ := 0
  basisA p := have := (subsingleton_empty (p : ℕ)).1; Basis.empty _
  basisB p := have := (subsingleton_empty (0 + 1 - (p : ℕ))).2; Basis.empty _
  duality _ i := i.elim0

instance : IsEmpty (ResidualSpace.ofBases emptyBases).Res :=
  ⟨fun r => (show Fin 0 from r.2).elim0⟩

end FieldTheoryResults.BVBFV.EmptyPieceModel
