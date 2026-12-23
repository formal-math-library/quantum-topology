import Canon.CobordismLow.Structured.Proofs.Coproduct.Colour
import Canon.CobordismProgram.Wall.Proofs.Continuous.Comparison
import Canon.CobordismProgram.Wall.Proofs.OffWall.Shift
import Canon.Lemmas.CobordismProgram.DomainWall.Sides
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalMapPaths

/-!
# Bordisms on one side of a wall

A bordism of the continuous model of the wall all of whose points lie strictly on one side is, up
to a path, a framed bordism of the same shape put on that side.  This extends the statement for
objects (`CobordismProgram.Wall.exists_π₀_mk_eq_sideInclusion`) to all levels.

## Main definitions

* `HigherFusion.Sheets.toSide`: families moved to one side.

## Main results

* `HigherFusion.Sheets.exists_π₀_mk_eq_sideTuple`: families on one side are framed bordisms there.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open CobordismLow (Opens.fieldBord)
open CobordismGeneral.Assembly (framesIso)
open CobordismProgram (sideTuple PBordFrWallGamma PBordFrWallGamma.sideInclusion)
open CobordismProgram.Excision (sideSub IsAdmissible)
open CobordismProgram.OffWall (shiftFamily shiftMap shiftMove)
open CobordismProgram.Wall (toWallSide wallSide)
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {n : ℕ} {d : CobordismLow.Powers.Index (n + 1)}

/-- Families without points on the wall have its side condition. -/
theorem isAdmissible_wallSide_of_ne_zero {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k a}
    (h : ∀ p ∈ σ.family.total, p.1.1 0 ≠ 0) : IsAdmissible (wallSide n) σ :=
  ⟨fun p h0 ↦ absurd h0 (h p.1 p.2), fun _ _ p _ h0 ↦ absurd h0 (h p.1 p.2)⟩

variable (d) in
/-- Families moved to the side of `c`. -/
def toSide (c : ℝ) (hc : c ≠ 0) :
    (Opens.fieldBord (frameType (n + 1) (n + 1))).obj d ⟶
      (sideSub (wallSide n)).toDiagram.obj d where
  app _ := ↾fun σ ↦ ⟨shiftFamily c (.const _ 1)
    (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _),
    isAdmissible_wallSide_of_ne_zero fun p hp ↦ right_ne_zero_of_mul
      (CobordismProgram.OffWall.half_shiftFamily_one hc (fun _ ↦ rfl) ⟨p, hp⟩).ne'⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (CobordismProgram.OffWall.shiftFamily_reindex
      (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _) (.const _ 1) f.unop)

/-- **A family on one side is joined to itself moved to that side.** -/
theorem π₀_mk_eq_toSide {c : ℝ} (hc : c ≠ 0)
    (v : ((sideSub (wallSide n)).toDiagram.obj d) _⦋0⦌)
    {σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) d.1
      (fun i ↦ (d.2.unop i).len) ⦋0⦌} (hv : v.1 = σ)
    (h : ∀ p ∈ σ.family.total, 0 < c * p.1.1 0) :
    SSet.π₀.mk v = SSet.π₀.mk ((toSide d c hc).app (op ⦋0⦌) v.1) := by
  subst hv
  let F := (Opens.fieldBord (frameType (n + 1) (n + 1))).obj d
  let z : (F _⦋1⦌ : Type) := F.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v.1
  let H := shiftMap (frameType (n + 1) (n + 1)) c d
  let e := H.app (op ⦋1⦌) (z, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have he : IsAdmissible (wallSide n)
      (e : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) d.1
        (fun i ↦ (d.2.unop i).len) ⦋1⦌) :=
    isAdmissible_wallSide_of_ne_zero fun p hp ↦ right_ne_zero_of_mul
      (CobordismProgram.OffWall.half_shiftFamily hc (fun q ↦ h
        (q.1.1, TopologicalSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) q.1.2)
        ((v.1 : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) d.1
          (fun i ↦ (d.2.unop i).len) ⦋0⦌).family.isOpenPullback_reindex some
            (fun _ ↦ OrderHom.id) _ q.1 q.2).1) ⟨p, hp⟩).ne'
  have hface : ∀ j : Fin 2, F.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
      shiftFamily c (edgeParam (L := op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)))
        (v.1 : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) d.1
          (fun i ↦ (d.2.unop i).len) ⦋0⦌) := fun j ↦ by
    refine (NatTrans.naturality_apply H (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op _).symm.trans ?_
    refine congrArg (fun w ↦ shiftFamily c (edgeParam (L := op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)))
        (w : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) d.1
          (fun i ↦ (d.2.unop i).len) ⦋0⦌)) ?_
    refine (ConcreteCategory.congr_hom (F.map_comp _ _) v.1).symm.trans ?_
    exact (congrArg (fun f ↦ F.map (Quiver.Hom.op f) v.1) (Subsingleton.elim _ (𝟙 _))).trans
      (ConcreteCategory.congr_hom (F.map_id _) v.1)
  refine SSet.π₀.sound (SSet.Edge.mk (⟨e, he⟩ :
    ((sideSub (wallSide n)).toDiagram.obj d) _⦋1⦌) (Subtype.ext ?_) (Subtype.ext ?_))
  · refine Eq.trans ?_ ((hface 0).trans (CobordismProgram.OffWall.shiftFamily_zero fun s ↦
      Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 0 s).trans Nat.cast_zero)))
    exact congrArg (fun f ↦ F.map (Quiver.Hom.op f) e)
      (show SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
  · refine Eq.trans ?_ ((hface 1).trans (congrArg (shiftFamily c ·
      (v.1 : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) d.1
        (fun i ↦ (d.2.unop i).len) ⦋0⦌))
      (ContinuousMap.ext fun s ↦
        Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 1 s).trans (by simp)))))
    exact congrArg (fun f ↦ F.map (Quiver.Hom.op f) e)
      (show SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)

/-- A framed tuple put on the side of `c` is the tuple moved to that side. -/
theorem toWallSide_sideTuple_eq_toSide {c : ℝ} (hc : c ≠ 0) {m : ℕ}
    {K : Fin (n + 1) → SimplexCategory}
    (q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) m
      (fun i ↦ (K i).len) 0) :
    ((toWallSide n).app ((m : HigherCat.SegalGamma), op K)).app (op ⦋0⦌) (sideTuple c hc q) =
      (toSide ((m : HigherCat.SegalGamma), op K) c hc).app (op ⦋0⦌)
        (⟨(FramedTuple.toOfDim (a := ⦋0⦌) q).family,
          Framing.toTangentField (FramedTuple.toOfDim (a := ⦋0⦌) q).str⟩ :
            StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
              (fun i ↦ (K i).len) ⦋0⦌) := by
  let σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
      (fun i ↦ (K i).len) ⦋0⦌ := ⟨(FramedTuple.toOfDim (a := ⦋0⦌) q).family,
    Framing.toTangentField (FramedTuple.toOfDim (a := ⦋0⦌) q).str⟩
  let x : FramedTuple (n + 1) m (fun i ↦ (K i).len) 0 := q.shift c
  let M := shiftMove (n := n + 1) c (a := ⦋0⦌) (.const _ 1)
  have hpt : ∀ z : Point (n + 1) 0, FramedTuple.pointInf ((M.apply z).1, stdIncl 0 z.2) =
      ((shiftInf c z.1.1, (z.1.2, stdIncl 0 z.2)) : TotalInf (n + 1) 0) := fun z ↦ by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    cases j <;> simp [M, AmbientMove.apply, shiftMove, shiftMix, shiftInf]
  refine Subtype.ext ((CobordismLow.Coproduct.Colouring.eq_of_mem_iff
    (σ := (⟨(FramedTuple.toOfDim (a := ⦋0⦌) x).family,
      Framing.toTangentField (FramedTuple.toOfDim (a := ⦋0⦌) x).str⟩ :
        StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
          (fun i ↦ (K i).len) ⦋0⦌))
    (τ := shiftFamily c (.const _ 1) σ) rfl (fun β p ↦ ?_) fun p hp hp' ↦ ?_) :)
  · show FramedTuple.pointInf (p.1, stdIncl 0 p.2) ∈ GraphInf.support _ _ (x.1.2 β) ↔ _
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzp⟩
      refine ⟨((z.1.1.1, z.1.1.2.1), p.2), ⟨z, hz, ?_⟩, ?_⟩
      · exact Prod.ext rfl (Prod.ext rfl (congrArg (fun y : TotalInf (n + 1) 0 ↦ y.2.2) hzp :))
      · refine Prod.ext ?_ rfl
        have h₁ := congrArg Prod.fst (hpt ((z.1.1.1, z.1.1.2.1), p.2))
        exact Prod.ext (h₁.trans (congrArg Prod.fst hzp :))
          (congrArg (fun y : TotalInf (n + 1) 0 ↦ y.2.1) hzp :)
    · rintro ⟨w, ⟨z, hz, hzw⟩, rfl⟩
      refine ⟨GraphInf.shift c z, ⟨z, hz, rfl⟩, Eq.trans ?_ (hpt w).symm⟩
      show ((shiftInf c z.1.1.1, z.1.1.2) : TotalInf (n + 1) 0) = _
      rw [show z.1.1 = FramedTuple.pointInf (w.1, stdIncl 0 w.2) from hzw]
  · obtain ⟨w, hw, rfl⟩ :=
      (σ.family.total_move _ _ (CobordismProgram.OffWall.mapsGrid_shiftMove c _ _) ▸ hp' :)
    refine Eq.trans ?_ (StructuredFamily.value_move σ M σ.family.intervals
      (CobordismProgram.OffWall.mapsGrid_shiftMove c _ _) w hw hp').symm
    funext j
    have hmem := FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) hw
    obtain ⟨γ, hγ⟩ := (FramedTuple.existsUnique_vector q hmem j).exists.choose_spec
    refine FramedTuple.vec_eq_of_mem x
      ⟨_, FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) hp⟩ (β := γ)
      ⟨_, hγ, Prod.ext (Prod.ext (hpt w).symm (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
        rfl⟩
    · cases i <;>
        simp [M, AmbientMove.tangentMap, shiftMove, shiftMix, shiftInf, GraphInf.shift, frameType]
      all_goals rfl
    · simp [M, AmbientMove.tangentMap, shiftMove, GraphInf.shift, frameType]
      rfl

/-- **A family on one side is a framed bordism put on that side**, up to a path. -/
theorem exists_π₀_mk_eq_sideTuple {c : ℝ} (hc : c ≠ 0) {K : Fin (n + 1) → SimplexCategory}
    (v : ((sideSub (wallSide n)).toDiagram.obj ((1 : ℕ), op K)) _⦋0⦌)
    {σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) 1
      (fun i ↦ (K i).len) ⦋0⦌} (hv : v.1 = σ)
    (h : ∀ p ∈ σ.family.total, 0 < c * p.1.1 0) :
    ∃ q : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      SSet.π₀.mk v = SSet.π₀.mk (((toWallSide n).app ((1 : ℕ), op K)).app (op ⦋0⦌)
        ((((PBordFrWallGamma.sideInclusion n (n + 1) c hc).app (1 : ℕ)).app
          (op K)).app (op ⦋0⦌) q)) := by
  obtain ⟨q, hq⟩ := ((isWeakEquivalence_framedComparison_app (n + 1) (1 : ℕ)
    (op K)).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_isIso ((framesIso (n + 1)).hom.app ((1 : ℕ), op K))))
      ).bijective_mapπ₀.2 (SSet.π₀.mk v.1)
  obtain ⟨q, rfl⟩ := q.mk_surjective
  refine ⟨q, (π₀_mk_eq_toSide hc v hv h).trans ?_⟩
  have e := congrArg (SSet.mapπ₀ (toSide ((1 : ℕ), op K) c hc)) hq.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e.trans (congrArg SSet.π₀.mk (toWallSide_sideTuple_eq_toSide hc q).symm)

end HigherFusion.Sheets
