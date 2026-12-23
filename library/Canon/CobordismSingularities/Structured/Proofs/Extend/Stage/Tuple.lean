import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.IsTransport
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Reidentify
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.End
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Ends
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Naturality
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Spatial
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport

/-!
# The bordism of a stage

With the data of a stage the new identifications and then the moves give a bordism with straight
walls below `i + 1`; it commutes with maps of extended simplices, is the old one at still
parameters, and has one more straight wall where the time is one.

## Main definitions

* `CobordismSingularities.Extend.IsStage.tuple h hk hX`: the bordism.

## Main results

* `CobordismSingularities.Extend.IsStage.tuple_spatial`, `tuple_eq_self`, `tuple_straight`.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l l' : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ} {τ' A' C' : (Fin (l' + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {G' : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l' → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l}

variable (h : IsStage X i R W τ A C G p) (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x)

include h hk hX in
/-- The bordism with the new identifications of a stage. -/
theorem IsStage.exists_reidentified :
    ∃ q : X.toStructured.Tuple m K l,
      q.1 = (p.intervals, reStrata X i W p (reLink X i R W τ G p),
          reWalls X i W p (reLink X i R W τ G p)) ∧ IsFlat (W / 4) q ∧
        IsStraightBelow X i q :=
  exists_reidentify hk hX h.flat h.straight (isReidentification_reLink hX hk h)

/-- The bordism with the new identifications. -/
def IsStage.reidentified : X.toStructured.Tuple m K l :=
  (h.exists_reidentified hk hX).choose

include h hk hX in
/-- The bordism with the new identifications moved. -/
theorem IsStage.exists_moved :
    ∃ q : X.toStructured.Tuple m K l,
      q.1 = ((h.reidentified hk hX).intervals,
        transportStrata X i (h.reidentified hk hX) (moveVector X i R W τ A C G p),
        transportWalls X i (h.reidentified hk hX) (moveVector X i R W τ A C G p)) ∧
      IsStraightBelow X i q :=
  have hspec := (h.exists_reidentified hk hX).choose_spec
  exists_transport X i hk hX hspec.2.1 hspec.2.2 (isTransport_moveVector hX hk h hspec.1)

/-- **The bordism of a stage.** -/
def IsStage.tuple : X.toStructured.Tuple m K l := (h.exists_moved hk hX).choose

/-- Its walls below `i + 1` are straight. -/
theorem IsStage.tuple_straightBelow : IsStraightBelow X i (h.tuple hk hX) :=
  (h.exists_moved hk hX).choose_spec.2

/-- **The stage commutes with maps of extended simplices.** -/
theorem IsStage.tuple_spatial {φ : Fin (l' + 1) → Fin (l + 1)}
    (h' : IsStage X i R W τ' A' C' G' (p.spatial φ))
    (hτ : ∀ s : ExtSimplex l', τ' s.1 = τ (ExtSimplex.map φ s).1)
    (hA : ∀ s : ExtSimplex l', A' s.1 = A (ExtSimplex.map φ s).1)
    (hC : ∀ s : ExtSimplex l', C' s.1 = C (ExtSimplex.map φ s).1)
    (hG : ∀ j β a b, G' j β a b = G j β a (TotalInf.map φ b)) :
    h'.tuple hk hX = (h.tuple hk hX).spatial φ := by
  have hre : h'.reidentified hk hX = (h.reidentified hk hX).spatial φ := by
    have e := (h.exists_reidentified hk hX).choose_spec.1
    refine Subtype.ext ((h'.exists_reidentified hk hX).choose_spec.1.trans ?_)
    refine Prod.ext ?_ (Prod.ext (funext fun j => funext fun β => ?_)
      (funext fun i' => funext fun j => funext fun β => ?_))
    · exact congrArg (fun t => fun d => (t.1 d).spatial φ) e.symm
    · exact (reStrata_preimage X i p
        (fun j β z => reLink_spatial X i p j β hτ hG z) j β).trans
          (congrArg (fun t => GraphInf.map φ ⁻¹' t.2.1 j β) e.symm)
    · exact (reWalls_preimage X i p
        (fun j β z => reLink_spatial X i p j β hτ hG z) i' j β).trans
          (congrArg (fun t => WallGraph.map φ ⁻¹' t.2.2 i' j β) e.symm)
  have e := (h.exists_moved hk hX).choose_spec.1
  have hf := fun j β z =>
    moveVector_snd (A := A) (C := C) (τ := τ) (G := G) (R := R) (W := W) X i p j β z
  refine Subtype.ext ((h'.exists_moved hk hX).choose_spec.1.trans ?_)
  rw [hre]
  refine Prod.ext ?_ (Prod.ext (funext fun j => funext fun β => ?_)
    (funext fun i' => funext fun j => funext fun β => ?_))
  · exact congrArg (fun t => fun d => (t.1 d).spatial φ) e.symm
  · exact (transportStrata_preimage X i _ hf
      (fun j β z => moveVector_spatial X i p j β hτ hG hA hC z) j β).trans
        (congrArg (fun t => GraphInf.map φ ⁻¹' t.2.1 j β) e.symm)
  · exact (transportWalls_preimage X i _ hf
      (fun j β z => moveVector_spatial X i p j β hτ hG hA hC z) i' j β).trans
        (congrArg (fun t => WallGraph.map φ ⁻¹' t.2.2 i' j β) e.symm)

/-- The stage depends only on the values of the functions at the parameters. -/
theorem IsStage.tuple_congr {τ' A' C' : (Fin (l + 1) → ℝ) → ℝ}
    {G' : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
    (h' : IsStage X i R W τ' A' C' G' p) (hτ : ∀ s : ExtSimplex l, τ' s.1 = τ s.1)
    (hA : ∀ s : ExtSimplex l, A' s.1 = A s.1) (hC : ∀ s : ExtSimplex l, C' s.1 = C s.1)
    (hG : ∀ j β a b, G' j β a b = G j β a b) : h'.tuple hk hX = h.tuple hk hX := by
  have hid : p.spatial id = p := StructuredShape.Tuple.spatial_id p
  have h'' : IsStage X i R W τ' A' C' G' (p.spatial id) := hid.symm ▸ h'
  have := h.tuple_spatial hk hX h'' (fun s => by rw [ExtSimplex.map_id, hτ])
    (fun s => by rw [ExtSimplex.map_id, hA]) (fun s => by rw [ExtSimplex.map_id, hC])
    fun j β a b => by
      rw [hG, show TotalInf.map id b = b from Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id _))]
  have key : ∀ q, q = p → ∀ hh : IsStage X i R W τ' A' C' G' q,
      hh.tuple hk hX = h'.tuple hk hX := by
    rintro q rfl hh
    rfl
  exact (key _ hid h'').symm.trans (this.trans (StructuredShape.Tuple.spatial_id _))

/-- **At still parameters the stage is the bordism.** -/
theorem IsStage.tuple_eq_self (hs : ∀ s : ExtSimplex l, IsStillAt τ A C G p s) :
    h.tuple hk hX = p := by
  have hre : h.reidentified hk hX = p := Subtype.ext
    ((h.exists_reidentified hk hX).choose_spec.1.trans
      (reidentified_eq_self hX hk h.flat h.pos h.straight hs))
  refine Subtype.ext ((h.exists_moved hk hX).choose_spec.1.trans ?_)
  rw [hre]
  exact transported_eq_self hX hk h.flat h.pos h.straight hs

/-- **At time one the stage straightens the wall of codimension `i + 1`.** -/
theorem IsStage.tuple_straight (hτ : ∀ s : ExtSimplex l, τ s.1 = 1) :
    IsStraightBelow X ((i : ℕ) + 1) (h.tuple hk hX) := by
  intro i' j β hi'
  rcases (Nat.le_of_lt_succ hi').lt_or_eq with hlt | heq
  · exact h.tuple_straightBelow hk hX i' j β hlt
  obtain rfl : i' = i := Fin.ext heq
  have e := (h.exists_moved hk hX).choose_spec.1
  show (h.tuple hk hX).1.2.2 i' j β = X.productWalls (h.tuple hk hX).1.2.1 i' j β
  rw [show (h.tuple hk hX).1 = _ from e]
  exact transportWalls_eq_product h hX hk (isReidentification_reLink hX hk h) hτ
    (h.exists_reidentified hk hX).choose_spec.1 β

end CobordismSingularities.Extend
