import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Edges
import Canon.CobordismProgram.Wall.Proofs.Base.Worlds
import Canon.CobordismProgram.Wall.Proofs.Collar.Patches

/-!
# Bordisms with regular walls at the index of the collar

Placed patches over one interval of the last time whose last frame vector leaves the wall upwards,
and moves no time there, give framed bordisms with regular walls: some other frame vector moves the
last time, which is the condition.  Paths of parameters of such patches avoiding the ends give
homotopic restrictions along the sides.

## Main definitions

* `CobordismProgram.Walls.IsWallFramed`: the condition on the patches.
* `CobordismProgram.Walls.baseVertex`: their bordisms.

## Main results

* `CobordismProgram.Walls.isWallFramed_of_isCollarPatches`: collared patches are wall framed.
* `CobordismProgram.Walls.baseVertex_congr`: the same points and frames give the same bordism.
* `CobordismProgram.Walls.isHomotopic_precomp_baseVertex`: paths of parameters give homotopies.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat Matrix
open CobordismLow (Patches MovingGrid Local.Diagram)
open CobordismLow.Opens (value)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismGeneral (forgetLabels)
open CobordismGeneral.Sites (labelled)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Collar (IsCollarPatches)
open CobordismGeneral.Values (collarLen collarIndex collarLen_levelDir AvoidsEnds zeroTag)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} {P : Type} [TopologicalSpace P] {A : Patches P (n + 1 + 1) 1}
  {D : MovingGrid P (collarLen n)}

/-- At the points on the wall the last frame vector leaves it upwards and moves no time. -/
def IsWallFramed (A : Patches P (n + 1 + 1) 1) : Prop :=
  ∀ i, ∀ q ∈ A.dom i, wallCoord (A.point i q) = 0 →
    0 < wallCoord (inclLinear (n + 1 + 1) A.coords
        (A.deriv i q (A.frame i q (Fin.last (n + 1))))) ∧
      (A.deriv i q (A.frame i q (Fin.last (n + 1)))).2 = 0

/-- Over one interval of the last time some frame vector before the last moves it there. -/
theorem exists_frame_moves_last (hA : A.IsPlaced D) (hw : IsWallFramed A) {i : Fin A.num}
    {q : (Fin (n + 1 + 1) → ℝ) × P} (hq : q ∈ A.dom i) (h0 : wallCoord (A.point i q) = 0) :
    ∃ j : Fin (n + 1), (A.deriv i q (A.frame i q j.castSucc)).2 (Fin.last (n + 1)) ≠ 0 := by
  have hlast : A.time i q (Fin.last (n + 1)) ∈
      Icc (D.lo (Fin.last (n + 1)) 0 q.2) (D.hi (Fin.last (n + 1)) 0 q.2) := by
    have h := hA.mem_span hq (Fin.last (n + 1))
    rw [show Fin.last (collarLen n (Fin.last (n + 1))) = 0 from Fin.ext collarLen_levelDir] at h
    exact Ioo_subset_Icc_self h
  obtain ⟨v, hv⟩ := hA.regular hq (Fin.last (n + 1)) 0 hlast 1
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    ((hA.frame_indep hq).span_eq_top_of_card_eq_finrank' (by simp) ▸ Submodule.mem_top (x := v))
  by_contra! hz
  have h1 := hv _ le_rfl
  rw [map_sum, Prod.snd_sum, Finset.sum_apply, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, Prod.smul_snd, Pi.smul_apply, hz j, smul_zero],
    map_smul, Prod.smul_snd, (hw i q hq h0).2] at h1
  simp at h1

section Vertex

variable [T2Space P] (hA : A.IsPlaced D)
include hA

omit [T2Space P] in
/-- **Patches with a standard collar along the wall are wall framed.** -/
theorem isWallFramed_of_isCollarPatches {lam : P → ℝ} (h : IsCollarPatches A lam) :
    IsWallFramed A := fun i q hq h0 ↦ by
  have hq0 : q.1 (Fin.last (n + 1)) = 0 := by
    have e := (h.fst_zero i q hq).symm.trans h0
    exact (mul_eq_zero.1 e).resolve_left (h.pos q.2).ne'
  obtain ⟨c, hc, hframe⟩ := h.frame_normal i q hq hq0
  have e := h.deriv_single hA hq hq0 c
  rw [← hframe] at e
  refine ⟨?_, congrArg Prod.snd e⟩
  rw [e]
  simpa [wallCoord] using mul_pos (h.pos q.2) hc

variable (hw : IsWallFramed A)
include hw

/-- **Their framed families are bordisms with regular walls.** -/
theorem mem_baseSub_labelled {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    (baseSub (n + 1)).Mem (d := collarIndex n) (l := op a)
      (((forgetLabels (n + 1 + 1)).app (collarIndex n)).app (op a)
        (labelled hA (tag := zeroTag _) (fun _ ↦ continuousOn_const) g)) := by
  refine ⟨fun p hp h0 ↦ ?_, fun p h0 ↦ ?_⟩
  · obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p).1 hp
    obtain ⟨hpos, hzero⟩ := hw i _ hu ((congrArg wallCoord he).trans h0)
    let e := inclLinear (n + 1 + 1) A.coords
      (A.deriv i (u, g p.2) (A.frame i (u, g p.2) (Fin.last (n + 1))))
    have he' : e ∈ verticalTangent (hA.family g).total p := by
      rw [hA.total_family, hA.verticalTangent_piece g _ trivial hu he]
      exact Submodule.mem_map_of_mem ⟨_, rfl⟩
    exact ⟨⟨e, he', hpos.ne'⟩, fun r j _ ↦ ⟨e, he', hpos.ne', fun r' _ ↦ congrFun hzero r'⟩⟩
  · obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p.1).1 p.2
    change wallCoord p.1.1 = 0 at h0
    have h0' := (congrArg wallCoord he).trans h0
    obtain ⟨hpos, hzero⟩ := hw i _ hu h0'
    obtain ⟨j, hj⟩ := exists_frame_moves_last hA hw hu h0'
    have hv : (value (((forgetLabels (n + 1 + 1)).app (collarIndex n)).app (op a)
        (labelled hA (tag := zeroTag _) (fun _ ↦ continuousOn_const) g) :
          StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1
            (collarLen n) a) p) =
        fun r ↦ inclLinear (n + 1 + 1) A.coords
          (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) r)) :=
      congrArg Prod.fst (CobordismGeneral.Sites.value_labelled hA (tag := zeroTag _)
        (fun _ ↦ continuousOn_const) g ⟨p.1, p.2⟩ hu he)
    simp only [atPlace]
    erw [hv]
    refine isRegularPair_iff.2 ⟨hpos, ?_⟩
    have hb : ∀ r, lastTimes (fun r ↦ inclLinear (n + 1 + 1) A.coords
          (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) r))) r =
        (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) r)).2 (Fin.last (n + 1)) := fun r ↦ rfl
    simp only [hb, congrFun hzero, Pi.zero_apply, mul_zero, sub_zero, wallDiff]
    refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · nlinarith [mul_self_nonneg ((A.deriv i (u, g p.1.2)
        (A.frame i (u, g p.1.2) r.castSucc)).2 (Fin.last (n + 1))), hpos.le]
    · nlinarith [mul_self_pos.2 hj, hpos]

/-- **A bordism with regular walls at the index of the collar**, of wall framed patches. -/
def baseVertex {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, P)) :
    ((baseSub (n + 1)).toDiagram.obj (collarIndex n)).obj L :=
  ⟨((forgetLabels (n + 1 + 1)).app (collarIndex n)).app L
    (labelled hA (tag := zeroTag _) (fun _ ↦ continuousOn_const) g),
    mem_baseSub_labelled hA hw g⟩

/-- The faces of these bordisms. -/
theorem map_baseVertex (i : Fin 2) (g : C(Canon.TopologicalSimplex 1, P)) :
    ((baseSub (n + 1)).toDiagram.obj (collarIndex n)).map (SimplexCategory.δ i).op
        (baseVertex hA hw (L := op ⦋1⦌) g) =
      baseVertex hA hw (L := op ⦋0⦌)
        (g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i))) :=
  Subtype.ext ((NatTrans.naturality_apply ((forgetLabels (n + 1 + 1)).app (collarIndex n))
    (SimplexCategory.δ i).op _).symm.trans (congrArg _
      (CobordismGeneral.Sites.labelled_comp_map hA _ g (SimplexCategory.δ i)).symm))

/-- **The same intervals, domains, points and frames give the same bordism.** -/
theorem baseVertex_congr {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, P))
    {Q : Type} [TopologicalSpace Q] [T2Space Q] {B : Patches Q (n + 1 + 1) 1}
    {D' : MovingGrid Q (collarLen n)} (hB : B.IsPlaced D') (hw' : IsWallFramed B)
    (g' : C(Canon.TopologicalSimplex L.unop.len, Q)) (e : Fin A.num ≃ Fin B.num)
    (hdom : ∀ i u s, (u, g' s) ∈ B.dom (e i) ↔ (u, g s) ∈ A.dom i) (hI : D.grid g = D'.grid g')
    (hpoint : ∀ i u s, (u, g s) ∈ A.dom i → B.point (e i) (u, g' s) = A.point i (u, g s))
    (hframe : ∀ i u s, (u, g s) ∈ A.dom i → B.frame (e i) (u, g' s) = A.frame i (u, g s)) :
    baseVertex hA hw g = baseVertex hB hw' g' :=
  Subtype.ext (congrArg (((forgetLabels (n + 1 + 1)).app (collarIndex n)).app L)
    (CobordismGeneral.Sites.labelled_congr_point hA _ g hB _ g' e
      (fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) hdom hI hpoint hframe fun _ _ _ _ ↦ rfl))

end Vertex

variable [T2Space P] (hA : A.IsPlaced D) (hw : IsWallFramed A)
  (hT : ∀ (a : SimplexCategory) (g : C(Canon.TopologicalSimplex a.len, P)),
  AvoidsEnds (labelled hA (tag := zeroTag _) (fun _ ↦ continuousOn_const) g))

include hT in
/-- The bordisms of patches avoiding the ends avoid them. -/
theorem avoidsEnds_baseVertex {m : ℕ} (g : C(Canon.TopologicalSimplex m, P)) :
    AvoidsEnds ((baseVertex hA hw (L := op ⦋m⦌) g).1 : StructuredFamily
      (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n) ⦋m⦌) :=
  hT ⦋m⦌ g

/-- **A path of parameters of patches avoiding the ends gives homotopic restrictions.** -/
theorem isHomotopic_precomp_baseVertex (c : C(I, P)) (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (classSides (avoidsEnds_baseVertex hA hw hT
        (m := 0) (ContinuousMap.const _ (c 0)))) G)
      (Canon.mapSpace.precomp (classSides (avoidsEnds_baseVertex hA hw hT
        (m := 0) (ContinuousMap.const _ (c 1)))) G) := by
  refine isHomotopic_precomp_classSides _ _ (baseVertex hA hw (L := op ⦋1⦌) (c.comp share))
    (avoidsEnds_baseVertex hA hw hT _) ?_ ?_ G
  · refine (map_baseVertex hA hw 1 _).trans (congrArg (baseVertex hA hw (L := op ⦋0⦌)) ?_)
    rw [ContinuousMap.comp_assoc, share_comp_map_zero]
    rfl
  · refine (map_baseVertex hA hw 0 _).trans (congrArg (baseVertex hA hw (L := op ⦋0⦌)) ?_)
    rw [ContinuousMap.comp_assoc, share_comp_map_one]
    rfl

end CobordismProgram.Walls
