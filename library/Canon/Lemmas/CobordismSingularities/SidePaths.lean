import Canon.CobordismProgram.DomainWall
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismProgram.DomainWall.Sides
import Canon.Lemmas.CobordismProgram.Fold.Move
import Canon.Lemmas.CobordismSingularities.ObjectPaths
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Paths of bordisms on one side of a wall

Bordisms with a domain wall that stay on one side of it may have their first coordinate moved by
a path without leaving that side, so the ends of the interval that crosses the wall are joined to
the framed cubes put on the two sides.  The side does not change along a path of objects: whether
the positive part of an object is empty depends only on its component.

## Main definitions

* `CobordismSingularities.crossingCube f`: the cube over the intervals of a part of the crossing.
* `CobordismSingularities.crossingEndHom n i`: the vertex at one end of its multi-index.

## Main results

* `CobordismSingularities.exists_edge_sideInclusion`: moving the first coordinate on one side.
* `CobordismSingularities.exists_edge_crossing`: the parts of the crossing off the wall.
* `CobordismSingularities.plus_eq_empty_congr`: the side depends only on the component.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord
open CobordismProgram CobordismProgram.Fold
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {n d l : ℕ}

/-- A function of the times, multiplied by a function of the parameter. -/
def scaledMove (g : (Fin (l + 1) → ℝ) → ℝ) (ψ : (Fin d → ℝ) → ℝ)
    (q : (Fin d → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  g q.2 * ψ q.1

/-- Its derivative in the times. -/
theorem fderiv_scaledMove {g : (Fin (l + 1) → ℝ) → ℝ} {ψ : (Fin d → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (hψ : Differentiable ℝ ψ) (q : (Fin d → ℝ) × (Fin (l + 1) → ℝ))
    (v : Fin d → ℝ) :
    fderiv ℝ (scaledMove g ψ) q (v, 0) = g q.2 * fderiv ℝ ψ q.1 v := by
  have hg' : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => g p.2) _ q :=
    (hg q.2).hasFDerivAt.comp q hasFDerivAt_snd
  have hψ' : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => ψ p.1) _ q :=
    (hψ q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h : HasFDerivAt (scaledMove g ψ) _ q := hg'.mul hψ'
  rw [h.fderiv]
  simp

/-- **Moving along one side.**  A bordism put at the height `a` of the first coordinate is joined
by an edge to the bordism moved by `a - φ` of its times, if `φ` has the sign of `a` there. -/
theorem exists_edge_sideInclusion {m : SegalGamma} {K : (Fin d → SimplexCategory)ᵒᵖ} {a : ℝ}
    (ha : a ≠ 0) {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (q : (((PBordFrGamma (n + 1) d).obj m).obj K) _⦋0⦌)
    (hB : ∀ x ∈ boxFamily q.1.1, |ψ x.1| ≤ B)
    (hsign : ∀ β, ∀ w ∈ q.1.2 β, 0 < a * (a - ψ w.1.1.2.1))
    (r : (((PBordFrWallGamma n d).obj m).obj K) _⦋0⦌) (hI : r.1.1.1 = q.1.1)
    (hG : ∀ β, r.1.1.2 β =
      moveTriple (fun p => ψ p.1) ⁻¹' (GraphInf.shift a '' q.1.2 β)) :
    Nonempty (SSet.Edge
      ((((PBordFrWallGamma.sideInclusion n d a ha).app m).app K).app (op ⦋0⦌) q) r) := by
  let c : Fin 2 → Fin 1 := fun _ => 0
  let g : (Fin 2 → ℝ) → ℝ := fun τ => Real.smoothTransition (τ 1)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)
  let ρ := scaledMove g ψ
  have hρ : ContDiff ℝ ∞ ρ := (hg.comp contDiff_snd).mul (hψ.comp contDiff_fst)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  let p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m
      (fun i => (K.unop i).len) 1 := StableStrTuple.spatial c q
  let G : Fin m → Set (FrGraph n d 1) := fun β =>
    moveTriple ρ ⁻¹' (GraphInf.shift a '' p.1.2 β)
  have hne : ∀ β, ∀ z ∈ G β, z.1.1.1 0 ≠ 0 := by
    rintro β z ⟨w, hw, hwz⟩ h0
    have hw' : GraphInf.map c w ∈ q.1.2 β := hw
    have ht : w.1.1.2 = z.1.1.2 := congrArg (fun y => y.1.1.2) hwz
    have hs : 0 < a * (a - ψ z.1.1.2.1) := by
      have := hsign β _ hw'
      rwa [show (GraphInf.map c w).1.1.2.1 = z.1.1.2.1 from congrArg Prod.fst ht] at this
    have hx : a = z.1.1.1 0 + g z.1.1.2.2.1 * ψ z.1.1.2.1 := by
      have h := congrArg (fun y => y.1.1.1 0) hwz
      simp only [moveTriple, Function.update_self, GraphInf.shift, shiftInf] at h
      exact h
    rw [h0, zero_add] at hx
    have g0 : 0 ≤ g z.1.1.2.2.1 := Real.smoothTransition.nonneg _
    have g1 : g z.1.1.2.2.1 ≤ 1 := Real.smoothTransition.le_one _
    have key : a * (a - g z.1.1.2.2.1 * ψ z.1.1.2.1) = 0 := by rw [← hx]; ring
    have ha2 : 0 < a * a := mul_self_pos.2 ha
    rcases g0.eq_or_lt with hg0 | hg0
    · rw [← hg0, zero_mul, sub_zero] at key
      exact ha2.ne' key
    · nlinarith [mul_pos hg0 hs, mul_nonneg ha2.le (sub_nonneg.2 g1)]
  have hstr : (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) d
        (fun i => (K.unop i).len) 1,
        σ.I = p.1.1 ∧ σ.graphInf = G β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (G β)) := by
    obtain ⟨⟨r, h⟩, hdisj⟩ := (p.shift a).2
    refine ⟨⟨r + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
    · obtain ⟨σ, hσI, hσG⟩ := h β
      obtain ⟨σ', hI', hG'⟩ := σ.exists_graphInf_eq (Nat.le_succ r)
      obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_move σ' hρ (B := B) fun x hx => by
        rw [show σ'.I = p.1.1 from hI'.trans hσI] at hx
        have hx' : (x.1, ExtSimplex.map c x.2) ∈ boxFamily q.1.1 := hx
        show |g x.2.1 * ψ x.1| ≤ B
        rw [abs_mul]
        refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (hB _ hx')
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      refine ⟨τ, hτI.trans (hI'.trans hσI), hτG.trans ?_⟩
      rw [hG', hσG]
      rfl
    · refine Set.disjoint_left.2 ?_
      rintro y ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
      have e' : z'.1.1 = z.1.1 := e
      refine Set.disjoint_left.1 (hdisj hne)
        ⟨moveTriple ρ z, hz, rfl⟩ ⟨moveTriple ρ z', hz', ?_⟩
      show ((Function.update z'.1.1.1 0 _, z'.1.1.2) : TotalInf d 1) =
        (Function.update z.1.1.1 0 _, z.1.1.2)
      rw [e']
  let e : (((PBordFrWallGamma n d).obj m).obj K) _⦋1⦌ :=
    ⟨⟨(p.1.1, G), hstr⟩, fun β => ⟨GraphInf.isTransverse_of_disjoint_wall _
      (Set.disjoint_left.2 fun z hz h0 => hne β z hz h0),
      fun z hz h0 => absurd h0 (hne β z hz)⟩⟩
  have hcomp : ∀ (i : Fin 2) (z : FrGraph n d 0),
      GraphInf.map c (moveTriple ρ (GraphInf.map (SimplexCategory.δ i).toOrderHom z)) =
        moveTriple (fun p => (if i = 1 then (0 : ℝ) else 1) * ψ p.1) z := by
    intro i z
    have hs : g (ExtSimplex.map (SimplexCategory.δ i).toOrderHom z.1.1.2.2).1 =
        if i = 1 then (0 : ℝ) else 1 := by
      rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)]
      fin_cases i <;> simp [g, ExtSimplex.map, ExtSimplex.pushforward, ExtSimplex.vertex,
        SimplexCategory.δ, Fin.succAbove, Finset.sum_filter]
    have h1 : fderiv ℝ ρ (z.1.1.2.1,
        (ExtSimplex.map (SimplexCategory.δ i).toOrderHom z.1.1.2.2).1) (z.1.2.2, 0) =
        (if i = 1 then (0 : ℝ) else 1) * fderiv ℝ ψ z.1.1.2.1 z.1.2.2 := by
      rw [fderiv_scaledMove hgd hψd]
      exact congrArg (· * fderiv ℝ ψ z.1.1.2.1 z.1.2.2) hs
    have h2 : fderiv ℝ (fun p : (Fin d → ℝ) × (Fin 1 → ℝ) =>
        (if i = 1 then (0 : ℝ) else 1) * ψ p.1) (z.1.1.2.1, z.1.1.2.2.1) (z.1.2.2, 0) =
        (if i = 1 then (0 : ℝ) else 1) * fderiv ℝ ψ z.1.1.2.1 z.1.2.2 :=
      fderiv_scaledMove (g := fun _ : Fin 1 → ℝ => if i = 1 then (0 : ℝ) else 1)
        (differentiable_const _) hψd _ _
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext rfl (Subsingleton.elim _ _)))
      (Prod.ext ?_ rfl)) rfl
    · show Function.update z.1.1.1 0 (z.1.1.1 0 +
        g (ExtSimplex.map (SimplexCategory.δ i).toOrderHom z.1.1.2.2).1 * ψ z.1.1.2.1) = _
      rw [hs]
      rfl
    · show Function.update z.1.2.1 0 (z.1.2.1 0 + fderiv ℝ ρ _ _) = _
      rw [show fderiv ℝ ρ ((GraphInf.map (SimplexCategory.δ i).toOrderHom z).1.1.2.1,
        (GraphInf.map (SimplexCategory.δ i).toOrderHom z).1.1.2.2.1)
        ((GraphInf.map (SimplexCategory.δ i).toOrderHom z).1.2.2, 0) = _ from h1, ← h2]
      rfl
  have key : ∀ (i : Fin 2) (β : Fin m),
      GraphInf.map (SimplexCategory.δ i).toOrderHom ⁻¹' G β =
        moveTriple (fun p => (if i = 1 then (0 : ℝ) else 1) * ψ p.1) ⁻¹'
          (GraphInf.shift a '' q.1.2 β) := by
    intro i β
    ext z
    show moveTriple ρ _ ∈ GraphInf.shift a '' (GraphInf.map c ⁻¹' q.1.2 β) ↔ _
    rw [← GraphInf.preimage_map_shift, Set.mem_preimage, hcomp i z]
    rfl
  have hI' : ∀ i : Fin 2, (fun j => (p.1.1 j).spatial (SimplexCategory.δ i).toOrderHom) = q.1.1 :=
    fun i => funext fun j => by
      show ((q.1.1 j).spatial c).spatial _ = _
      rw [← IntSimplex.spatial_comp]
      refine Eq.trans ?_ (IntSimplex.spatial_id (q.1.1 j))
      congr 1
      exact funext fun x => Fin.ext (by omega)
  refine ⟨SSet.Edge.mk e ?_ ?_⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext (hI' 1) (funext fun β => (key 1 β).trans ?_)))
    refine (Set.ext fun z => ?_ : _ = GraphInf.shift a '' q.1.2 β)
    rw [Set.mem_preimage, if_pos rfl]
    refine iff_of_eq (congrArg (· ∈ GraphInf.shift a '' q.1.2 β) ?_)
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · show Function.update z.1.1.1 0 (z.1.1.1 0 + 0 * ψ z.1.1.2.1) = _
      simp
    · show Function.update z.1.2.1 0 (z.1.2.1 0 +
        fderiv ℝ (fun p : (Fin d → ℝ) × (Fin 1 → ℝ) => (0 : ℝ) * ψ p.1) _ _) = _
      simp
  · refine Subtype.ext (Subtype.ext (Prod.ext ((hI' 0).trans hI.symm) (funext fun β => ?_)))
    refine (key 0 β).trans ?_
    rw [if_neg (by decide : ¬ (0 : Fin 2) = 1), hG β]
    simp only [one_mul]

/-- **The crossing off the wall.**  A part of the interval that crosses the wall that lies over
times on one side of `1/2` is joined by an edge to the cube over the same intervals, with the
frame of the crossing, put on that side at the height `a`. -/
theorem exists_edge_crossing {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (f : op ((consFunctor n).obj (⦋1⦌, zeroIndex n)) ⟶ K) {a : ℝ} (ha : a ≠ 0)
    (q : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj K) _⦋0⦌)
    (hI : q.1.1 = ((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map f).app (op ⦋0⦌)
      (PBordFrWallGamma.crossing n)).1.1.1)
    (hq : q.1.2 0 = (StrSimplex.box q.1.1 PUnit.unit (crossingFrame n)).graphInf)
    (hbox : ∀ x ∈ boxFamily q.1.1, (∀ i, 0 < x.1 i ∧ x.1 i < 1) ∧ 0 < a * (x.1 0 - 1 / 2)) :
    Nonempty (SSet.Edge
      ((((PBordFrWallGamma.sideInclusion n (n + 1) a ha).app (1 : ℕ)).app K).app (op ⦋0⦌) q)
      ((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map f).app (op ⦋0⦌)
        (PBordFrWallGamma.crossing n))) := by
  let ψ : (Fin (n + 1) → ℝ) → ℝ := fun t => a - (t 0 - 1 / 2)
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub ((contDiff_apply ℝ ℝ 0).sub contDiff_const)
  have hd : ∀ (t : Fin (n + 1) → ℝ) (s : Fin 1 → ℝ) (v : Fin (n + 1) → ℝ),
      fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) => ψ p.1) (t, s) (v, 0) = -v 0 := by
    intro t s v
    have h0 : HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) => p.1 0)
        ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)) (t, s) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin 1 → ℝ))).hasFDerivAt (x := (t, s))
    have h : HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) => ψ p.1) _ (t, s) :=
      (h0.sub_const (1 / 2)).const_sub a
    rw [h.fderiv]
    simp
  refine exists_edge_sideInclusion ha hψ (B := |a| + 1) q (fun x hx => ?_) (fun β w hw => ?_) _
    hI.symm (fun β => ?_)
  · have h := ((hbox x hx).1 0)
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_le]
    constructor <;> linarith
  · rw [Fin.fin_one_eq_zero β, hq] at hw
    have := (hbox _ ((StrSimplex.mem_graphInf_box _ _ _ _).1 hw).2.1).2
    show 0 < a * (a - (a - (w.1.1.2.1 0 - 1 / 2)))
    rwa [sub_sub_cancel]
  rw [Fin.fin_one_eq_zero β]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨q', rfl⟩, hz2⟩
    have hu : q'.1.2.1 0 = q'.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q'.2.1 _).1 q'.2.2
    have hv : q'.1.1.1 0 = q'.1.1.2.1 0 - 1 / 2 := q'.2.1.2
    refine ⟨((((0 : ℕ → ℝ), q'.1.1.2), ((0 : ℕ → ℝ), q'.1.2.2)),
      ⟨PUnit.unit, crossingFrame n q'.1.2.2⟩), ?_, ?_⟩
    · rw [hq, StrSimplex.mem_graphInf_box, hI]
      exact ⟨rfl, hz2, rfl, rfl⟩
    refine Prod.ext (Prod.ext (Prod.ext (funext fun p => ?_) rfl)
      (Prod.ext (funext fun p => ?_) rfl)) rfl
    · cases p with
      | zero =>
        simp [moveTriple, GraphInf.shift, shiftInf, ψ, Total.toInf, extendZero, hv]
      | succ p =>
        simp [moveTriple, GraphInf.shift, shiftInf, Total.toInf, extendZero]
    · cases p with
      | zero =>
        simp [moveTriple, GraphInf.shift, shiftInf, hd, extendZero, hu]
      | succ p =>
        simp [moveTriple, GraphInf.shift, shiftInf, extendZero]
  · rintro ⟨w, hw, hwz⟩
    rw [hq, StrSimplex.mem_graphInf_box] at hw
    obtain ⟨hx, ht, hu, hval⟩ := hw
    obtain ⟨⟨⟨x, tl⟩, ⟨u, v⟩⟩, e⟩ := z
    simp only [GraphInf.shift, moveTriple, Prod.ext_iff] at hwz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hwz
    rw [hd] at h3
    have hx0 : x = extendZero 1 (fun _ => tl.1 0 - 1 / 2) := funext fun p => by
      have h := congrFun h1 p
      cases p with
      | zero =>
        simp [shiftInf, ψ] at h
        simp [extendZero]
        linarith
      | succ p => simpa [shiftInf, hx, extendZero, eq_comm] using h
    have hu0 : u = extendZero 1 (fun _ => v 0) := funext fun p => by
      have h := congrFun h3 p
      cases p with
      | zero =>
        simp [shiftInf] at h
        simp [extendZero]
        linarith
      | succ p => simpa [shiftInf, hu, extendZero, eq_comm] using h
    have ht' : tl ∈ boxFamily q.1.1 := (Prod.ext h2.1 h2.2 : w.1.1.2 = tl) ▸ ht
    have hbI : tl ∈ boxFamily (PBordFrWallGamma.crossing n).1.1.1 := fun i => by
      have h := (hbox _ ht').1 i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact h
    refine ⟨⟨⟨((fun _ => tl.1 0 - 1 / 2, tl), (fun _ => v 0, v)), ⟨hbI, rfl⟩,
      (mem_verticalSpace_graphBox _ _ _ ⟨hbI, rfl⟩ _).2 rfl⟩, ?_⟩, ?_⟩
    · refine Prod.ext (Prod.ext (Prod.ext hx0.symm rfl) (Prod.ext hu0.symm rfl)) ?_
      show (⟨PUnit.unit, crossingFrame n v⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))) = e
      rw [← h5, hval, h4]
    · show tl ∈ boxFamily _
      rw [hI] at ht'
      exact ht'

/-- The cube over the intervals of a part of the crossing, with the frame of the crossing, as a
framed bordism. -/
def crossingCube {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (f : op ((consFunctor n).obj (⦋1⦌, zeroIndex n)) ⟶ K) :
    (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj K) _⦋0⦌ :=
  let I := ((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map f).app (op ⦋0⦌)
    (PBordFrWallGamma.crossing n)).1.1.1
  ⟨(I, fun _ => (StrSimplex.box (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) I PUnit.unit
        (crossingFrame n)).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The vertex at small height, for `i = 0`, and at large height, for `i = 1`, of the multi-index of
the crossing. -/
def crossingEndHom (n : ℕ) (i : Fin 2) :
    zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n) :=
  fun _ => SimplexCategory.const ⦋0⦌ _ (if i = 1 then Fin.last _ else 0)

/-- The times over an end of the crossing: below `1/4` for `i = 0` and above `3/4` for `i = 1`. -/
theorem mem_boxFamily_crossingEnd (n : ℕ) (i : Fin 2) (x : (Fin (n + 1) → ℝ) × ExtSimplex 0) :
    x ∈ boxFamily (((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map (crossingEndHom n i).op).app
        (op ⦋0⦌) (PBordFrWallGamma.crossing n)).1.1.1) ↔
      (∀ j, 0 < x.1 j ∧ x.1 j < 1) ∧ if i = 1 then 3 / 4 < x.1 0 else x.1 0 < 1 / 4 := by
  fin_cases i
  · constructor
    · intro hx
      have h1 : (0 : ℝ) < x.1 0 := (hx 0).1
      have h2 : x.1 0 < 1 / 4 := (hx 0).2
      refine ⟨fun j => ?_, by simpa using h2⟩
      cases j using Fin.cases with
      | zero => exact ⟨h1, by linarith⟩
      | succ j => exact hx j.succ
    · rintro ⟨h1, h2⟩ j
      cases j using Fin.cases with
      | zero =>
        have h2' : x.1 0 < 1 / 4 := by simpa using h2
        exact ⟨(h1 0).1, h2'⟩
      | succ j => exact h1 j.succ
  · constructor
    · intro hx
      have h1 : (3 / 4 : ℝ) < x.1 0 := (hx 0).1
      have h2 : x.1 0 < 1 := (hx 0).2
      refine ⟨fun j => ?_, by simpa using h1⟩
      cases j using Fin.cases with
      | zero => exact ⟨by linarith, h2⟩
      | succ j => exact hx j.succ
    · rintro ⟨h1, h2⟩ j
      cases j using Fin.cases with
      | zero =>
        have h2' : (3 / 4 : ℝ) < x.1 0 := by simpa using h2
        exact ⟨h2', (h1 0).2⟩
      | succ j => exact h1 j.succ

/-- The triples of an end of the crossing: over its times the point has first coordinate
`t₀ - 1/2`, a vector has first component that of the direction of the crossing, and the value is
that of the frame of the crossing. -/
theorem mem_crossingEnd (n : ℕ) (i : Fin 2) (z : FrGraph n (n + 1) 0) :
    z ∈ (((((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map (crossingEndHom n i).op).app
        (op ⦋0⦌) (PBordFrWallGamma.crossing n)).1.1.2 0) ↔
      z.1.1.2 ∈ boxFamily (crossingCube (crossingEndHom n i).op).1.1 ∧
        z.1.1.1 = extendZero 1 (fun _ => z.1.1.2.1 0 - 1 / 2) ∧
        z.1.2.1 = extendZero 1 (fun _ => z.1.2.2 0) ∧
        z.2 = ⟨PUnit.unit, crossingFrame n z.1.2.2⟩ := by
  constructor
  · rintro ⟨⟨q, rfl⟩, hb⟩
    have hu : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
    refine ⟨hb, congrArg (extendZero 1) (funext fun j => ?_),
      congrArg (extendZero 1) (funext fun j => ?_), rfl⟩
    · rw [Fin.fin_one_eq_zero j]
      exact q.2.1.2
    · rw [Fin.fin_one_eq_zero j]
      exact hu
  · rintro ⟨hb, hx, hu, hv⟩
    have hI : z.1.1.2 ∈ boxFamily (PBordFrWallGamma.crossing n).1.1.1 := fun j => by
      have h := ((mem_boxFamily_crossingEnd n i _).1 hb).1 j
      cases j using Fin.cases with
      | zero => exact h
      | succ j => exact h
    refine ⟨⟨⟨((fun _ => z.1.1.2.1 0 - 1 / 2, z.1.1.2), (fun _ => z.1.2.2 0, z.1.2.2)),
      ⟨hI, rfl⟩, (mem_verticalSpace_graphBox _ _ _ ⟨hI, rfl⟩ _).2 rfl⟩, ?_⟩, hb⟩
    exact Prod.ext (Prod.ext (Prod.ext hx.symm rfl) (Prod.ext hu.symm rfl)) hv.symm

/-- The triples of that cube. -/
theorem mem_crossingCube {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (f : op ((consFunctor n).obj (⦋1⦌, zeroIndex n)) ⟶ K) (z : FrGraph n (n + 1) 0) :
    z ∈ (crossingCube f).1.2 0 ↔ z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily (crossingCube f).1.1 ∧
      z.1.2.1 = 0 ∧ z.2 = ⟨PUnit.unit, crossingFrame n z.1.2.2⟩ :=
  StrSimplex.mem_graphInf_box _ _ _ z

/-- The frame of the crossing sends the direction of the crossing to the last basis vector. -/
theorem crossingFrame_single (n : ℕ) :
    crossingFrame n (Pi.single 0 1) = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext i
  show (Pi.single 0 1 : Fin (n + 1) → ℝ) (finRotate (n + 1) i) = _
  simp only [PiLp.single_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [← (finRotate (n + 1)).injective.eq_iff (b := Fin.last n), finRotate_last]

/-- **The side is constant along paths of objects**: whether the positive part of an object of
the bordisms with a domain wall is empty depends only on its component. -/
theorem plus_eq_empty_congr {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (hK : (K.unop 0).len = 0) (β : Fin m)
    {x y : (((PBordFrWallGamma n (n + 1)).obj m).obj K) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    (StableWallTuple.plus x).1.1.2 β = ∅ ↔ (StableWallTuple.plus y).1.1.2 β = ∅ := by
  have key : ∀ a b : (((PBordFrWallGamma n (n + 1)).obj m).obj K) _⦋0⦌, ∀ e : SSet.Edge a b,
      ((StableWallTuple.plus a).1.1.2 β = ∅ ↔ (StableWallTuple.plus b).1.1.2 β = ∅) := by
    intro a b e
    have hi : ∀ i : Fin 2, (StableWallTuple.plus
        ((((PBordFrWallGamma n (n + 1)).obj m).obj K).map (SimplexCategory.δ i).op e.edge)).1.1.2
          β = ∅ ↔ (StableWallTuple.plus e.edge).1.1.2 β = ∅ := fun i => by
      constructor
      · intro h
        exact eq_empty_of_preimage_object (StableWallTuple.plus e.edge).1 hK β
          (SimplexCategory.δ i).toOrderHom h
      · intro h
        show GraphInf.map _ ⁻¹' (StableWallTuple.plus e.edge).1.1.2 β = ∅
        rw [h, Set.preimage_empty]
    have hs := congrArg (fun z => (StableWallTuple.plus z).1.1.2 β = ∅) e.src_eq
    have ht := congrArg (fun z => (StableWallTuple.plus z).1.1.2 β = ∅) e.tgt_eq
    exact (iff_of_eq hs).symm.trans ((hi 1).trans ((hi 0).symm.trans (iff_of_eq ht)))
  have := congrArg (SSet.π₀.lift (fun z => (StableWallTuple.plus z).1.1.2 β = ∅)
    fun a b e => propext (key a b e)) h
  simpa using this

end CobordismSingularities
