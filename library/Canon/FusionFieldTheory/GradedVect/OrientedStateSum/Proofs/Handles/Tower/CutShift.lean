/-
Cuts of stabilised surfaces and of the ends of steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilyRestrict
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutTangents

/-!
# Cuts of stabilised surfaces and of the ends of steps

Refinements are determined by their intervals and long faces.  So the stabilisation of a cut
planar surface is the cut stabilised surface, and an end of a step at a level of a chain is the
cut object of that level.

## Main definitions

* `FusionFieldTheory.Handles.Tower.endFace`: an end of a step at its four values.
* `FusionFieldTheory.Handles.Tower.stabiliseCut`: stabilisation over four values.

## Main results

* `FusionFieldTheory.Handles.Tower.stabiliseCut_eq_refinement`: a stabilised cut planar surface
  is a cut stabilised surface.
* `FusionFieldTheory.Handles.Tower.stepEnd_eq_refinement`: an end of a step is a cut object.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The multi-index of surfaces with four values of the second direction. -/
abbrev cutSteps : Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (⦋3⦌, zeroIndex 1)

/-- An end of a step in the last direction, at all four values of the second. -/
def endFace (v : Fin 2) : loopIndex 1 cutSteps ⟶ stepIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => 𝟙 ⦋3⦌
  | 2 => SimplexCategory.const ⦋0⦌ ⦋1⦌ v

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- An edge of cells under closed cells has the cells of their ends at its ends. -/
theorem spatial_eq_toCell {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    {γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγ : γ ≫ closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) =
      SSet.yonedaEquiv.symm σ) {i : Fin 2}
    {x : ((closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))) _⦋0⦌}
    (h : intervalVertex i ≫ γ = SSet.const x) :
    StableStrTuple.spatial (fun _ : Fin 1 => i) σ =
      (closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1)).app (op ⦋0⦌) x := by
  have hi : (intervalVertex i : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  have e : intervalVertex i ≫ SSet.yonedaEquiv.symm σ =
      SSet.const ((closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1)).app (op ⦋0⦌) x) := by
    rw [← hγ, ← Category.assoc, h, SSet.const_comp]
  rw [hi, SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero] at e
  exact eq_of_const_eq e

variable {a b r : ℝ}

section Planar

open Stabilise

variable {X₂ : Type} [TopologicalSpace X₂] {E₂ : X₂ → Type}
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E₂]
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
  (hΦ : IsStabilisingIso Φ)

/-- The index of planar surfaces over four values, a zero appended. -/
theorem appendZero_cutSteps :
    (appendZeroFunctor 2 1).obj (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌)) =
      loopIndex 1 cutSteps :=
  funext fun j => by
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- Stabilisation of planar surfaces over four values. -/
def stabiliseCut :
    ((planar E₂).obj (1 : ℕ)).obj (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌))) ⟶
      ((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps)) :=
  ((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app
      (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌))) ≫
    ((oriented E).obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_cutSteps))

/-- Stabilisation over four values is stabilisation of tuples. -/
theorem stabiliseCut_app {l : ℕ}
    (p : (((planar E₂).obj (1 : ℕ)).obj
      (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌)))) _⦋l⦌)
    (p' : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E₂ 2 2 1
      (fun i => (loopIndex 1 cutSteps (Fin.castSucc i)).len) l) (hp : p ≍ p') :
    (stabiliseCut hΦ).app (op ⦋l⦌) p =
      stabiliseTuple (k := fun i => (loopIndex 1 cutSteps i).len) Φ hΦ p' := by
  refine eq_of_heq ?_
  change (((oriented E).obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_cutSteps))).app
    (op ⦋l⦌) ((((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app
      (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌)))).app (op ⦋l⦌) p) ≍ _
  refine (map_eqToHom_app_heq _ _ _).trans ?_
  refine stabiliseTuple_heq hΦ (funext fun i => congrArg SimplexCategory.len
    (congrFun appendZero_cutSteps i)) ?_
  refine HEq.trans ?_ hp
  exact map_eqToHom_natTrans_app_heq ((planar E₂).obj (1 : ℕ))
    (congrArg Functor.op (appendZeroFunctor_comp_initFunctor 2).symm)
    (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌))) (L := op ⦋l⦌) p

/-- **A stabilised cut surface is a cut stabilised surface.** A refinement of a planar surface
goes to the refinement of its stabilisation at the same values. -/
theorem stabiliseCut_eq_refinement {hr : 0 < r} {hab : a ≤ b}
    {p : (((planar E₂).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {hp₀ : ∀ t, (p.1.1 1).b 0 t ≤ a - r} {hp₁ : ∀ t, b + r ≤ (p.1.1 1).a (Fin.last _) t}
    {pc : (((planar E₂).obj (1 : ℕ)).obj
      (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌)))) _⦋0⦌}
    (hpI : pc.1.1 = cutIntervals p.1.1 hr hab hp₀ hp₁)
    (hpc : (((planar E₂).obj (1 : ℕ)).map
      (loopIndexMap 1 (n := 1) (CosliceTwo.lineHom cutEdge)).op).app (op ⦋0⦌) pc = p)
    {y : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hy : (stabiliseLevel hΦ).app (op ⦋0⦌) p = y)
    {hy₀ : ∀ t, (y.1.1 1).b 0 t ≤ a - r} {hy₁ : ∀ t, b + r ≤ (y.1.1 1).a (Fin.last _) t}
    {yc : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋0⦌}
    (hycI : yc.1.1 = cutIntervals y.1.1 hr hab hy₀ hy₁)
    (hyc : (((oriented E).obj (1 : ℕ)).map (longCutFace (zeroIndex 1)).op).app (op ⦋0⦌) yc = y) :
    (stabiliseCut hΦ).app (op ⦋0⦌) pc = yc := by
  obtain ⟨p₂, hp₂, hp₂I, hp₂G⟩ := exists_tuple_heq
    (k' := fun i : Fin 2 => surfaceSteps i.castSucc) (funext fun i => by fin_cases i <;> rfl)
    (fun i : Fin 2 => match i with
      | 0 => p.1.1 0
      | 1 => p.1.1 1) p (fun i => by fin_cases i <;> rfl)
  obtain ⟨p₁, hp₁', hp₁I, hp₁G⟩ := exists_tuple_heq
    (k' := fun i : Fin 2 => (loopIndex 1 cutSteps (Fin.castSucc i)).len)
    (funext fun i => by fin_cases i <;> rfl)
    (fun i : Fin 2 => match i with
      | 0 => pc.1.1 0
      | 1 => pc.1.1 1) pc (fun i => by fin_cases i <;> rfl)
  obtain ⟨⟨I₂, G₂⟩, h₂⟩ := p₂
  change I₂ = _ at hp₂I
  subst hp₂I
  rw [stabiliseLevel_app hΦ p _ hp₂] at hy
  subst hy
  rw [stabiliseCut_app hΦ pc p₁ hp₁']
  refine (eq_of_map_cutFace hr hab hy₀ hy₁ hycI ?_ (hyc.trans ?_)).symm
  · refine Eq.trans ?_ hycI.symm
    funext k
    show prodIntervals (k := fun i => (loopIndex 1 cutSteps i).len) p₁.1.1 k = _
    rw [hp₁I]
    fin_cases k <;> refine IntSimplex.ext (funext₂ fun j t => ?_) (funext₂ fun j t => ?_)
    all_goals fin_cases j
    all_goals simp only [hpI]
    all_goals rfl
  · refine Eq.trans (congrArg (stabiliseTuple (k := surfaceSteps) Φ hΦ) ?_)
      (stabiliseTuple_reindex (k' := surfaceSteps) hΦ
        (fun i => (longCutFace (zeroIndex 1) i).toOrderHom) p₁)
    have hbox : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E₂ 2 0,
        (z.1.1.2 ∈ boxFamily fun i => (pc.1.1 i).reindex
          (loopIndexMap 1 (n := 1) (CosliceTwo.lineHom cutEdge) i).toOrderHom) ↔
        z.1.1.2 ∈ boxFamily fun i => (p₁.1.1 i).reindex
          (longCutFace (zeroIndex 1) i.castSucc).toOrderHom := fun z => by
      rw [hp₁I]
      exact forall_congr' fun i => by fin_cases i <;> exact Iff.rfl
    refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · funext i
      show _ = (p₁.1.1 i).reindex _
      rw [hp₁I]
      fin_cases i <;> refine IntSimplex.ext (funext₂ fun j t => ?_) (funext₂ fun j t => ?_)
      all_goals fin_cases j
      all_goals simp only [hpI]
      all_goals rfl
    · rw [hp₂G, ← congrArg (fun t => t.1.2) hpc]
      show pc.1.2 β ∩ _ = p₁.1.2 β ∩ _
      rw [hp₁G]
      exact Set.ext fun z => and_congr_right fun _ => hbox z

end Planar

variable {T : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **An end of a step is a cut object.** A cell that refines the vertex of a chain at the level of
an end of a step, at the two inner values of the step, is that end. -/
theorem stepEnd_eq_refinement {hr : 0 < r} {hab : a ≤ b} {hxs : Monotone ![-4, a, b, 4]}
    {m : ℕ} {ts : Fin (m + 1) → ℝ} {hts : Monotone ts} {i : Fin (m + 1)}
    {ks : Fin 2 → ℝ} {hks : Monotone ks} {v : Fin 2} (hv : ks v = ts i)
    {P P' : EuclideanSpace ℝ (Fin 3) → Prop} {f : C(Subtype P, OrthonormalFrameB 3 E)}
    {f' : C(Subtype P', OrthonormalFrameB 3 E)}
    (hP : ∀ z, |T z - ts i| < r → P z ∧ P' z) (hf : ∀ z h h', f ⟨z, h⟩ = f' ⟨z, h'⟩)
    {t : (((oriented E).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hr) (htG : t.1.2 0 = heightGraph T f')
    {p : (((oriented E).obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    (hpI : p.1.1 = stepIntervals _ hxs ks hks hr) (hpG : p.1.2 0 = heightGraph T f)
    {y : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hy : (((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (vertexIndex i)).op).app (op ⦋0⦌) t = y)
    {hy₀ : ∀ t, (y.1.1 1).b 0 t ≤ a - r} {hy₁ : ∀ t, b + r ≤ (y.1.1 1).a (Fin.last _) t}
    {yc : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋0⦌}
    (hycI : yc.1.1 = cutIntervals y.1.1 hr hab hy₀ hy₁)
    (hyc : (((oriented E).obj (1 : ℕ)).map (longCutFace (zeroIndex 1)).op).app (op ⦋0⦌) yc = y) :
    (((oriented E).obj (1 : ℕ)).map (endFace v).op).app (op ⦋0⦌) p = yc := by
  subst hy
  obtain ⟨⟨It, Gt⟩, ht⟩ := t
  change It = _ at htI
  subst htI
  refine (eq_of_map_cutFace hr hab hy₀ hy₁ hycI ?_ (hyc.trans ?_)).symm
  · refine Eq.trans ?_ hycI.symm
    funext k
    show (p.1.1 k).reindex (endFace v k).toOrderHom = _
    rw [hpI]
    fin_cases k <;> refine IntSimplex.ext (funext₂ fun j _ => ?_) (funext₂ fun j _ => ?_)
    all_goals fin_cases j
    all_goals first
      | rfl
      | exact congrArg (· - r) hv
      | exact congrArg (· + r) hv
  · have hcomp : ∀ u : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1
        (fun k => (stepIndex k).len) 0,
        (((oriented E).obj (1 : ℕ)).map (longCutFace (zeroIndex 1)).op).app (op ⦋0⦌)
            ((((oriented E).obj (1 : ℕ)).map (endFace v).op).app (op ⦋0⦌) u) =
          (((oriented E).obj (1 : ℕ)).map
            (longCutFace (zeroIndex 1) ≫ endFace v).op).app (op ⦋0⦌) u := fun u => by
      rw [op_comp, Functor.map_comp]
      rfl
    refine Eq.trans ?_ (hcomp p).symm
    refine heightVertex_map_eq _ _ f' f ?_ (fun z hz => ?_) (fun z h h' => (hf z h' h).symm)
      htG hpG
    · rw [hpI]
      funext k
      fin_cases k <;> refine IntSimplex.ext (funext₂ fun j _ => ?_) (funext₂ fun j _ => ?_) <;>
        fin_cases j
      all_goals first
        | rfl
        | exact (congrArg (· - r) hv).symm
        | exact (congrArg (· + r) hv).symm
    · have h := hz 2
      have h' := hP z (abs_lt.2 ⟨by linarith [show ts i - r < T z from h.1],
        by linarith [show T z < ts i + r from h.2]⟩)
      exact iff_of_true h'.2 h'.1

end FusionFieldTheory.Handles.Tower
