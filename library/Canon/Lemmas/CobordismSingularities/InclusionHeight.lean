import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.FramedShiftInclusion
import Canon.Lemmas.CobordismProgram.Fold.Move

/-!
# The height of the included framed bordisms does not matter

The framed bordisms are included among those with boundary theory at any positive height over
the hyperplane.  The images of a bordism at the height `1` and at any other positive height are
joined by an edge: the bordism moved down or up while the parameter runs over the edge.

## Main results

* `HigherBord.exists_edge_inclusionAt`: the edge.
-/

open CategoryTheory Simplicial Opposite Bundle
open scoped ContDiff

namespace HigherBord

open CobordismProgram.Fold

variable {n d : ℕ}

/-- The descent from the height `1` to the height `a` over the parameters of an edge: `0` at
the first vertex and `1 - a` at the second. -/
noncomputable def heightChange (d : ℕ) (a : ℝ) (q : (Fin d → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 - a) * Real.smoothTransition (q.2 1)

/-- The descent is smooth. -/
theorem contDiff_heightChange (a : ℝ) : ContDiff ℝ ∞ (heightChange d a) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_apply ℝ ℝ 1).comp contDiff_snd))

/-- The descent does not depend on the times. -/
theorem fderiv_heightChange (a : ℝ) (q : (Fin d → ℝ) × (Fin 2 → ℝ)) (v : Fin d → ℝ) :
    fderiv ℝ (heightChange d a) q (v, 0) = 0 := by
  have hg : DifferentiableAt ℝ
      (fun w : Fin 2 → ℝ => (1 - a) * Real.smoothTransition (w 1)) q.2 :=
    (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_apply ℝ ℝ 1)).differentiable
      (by simp) q.2).const_mul (1 - a)
  have h : HasFDerivAt (heightChange d a) _ q := hg.hasFDerivAt.comp q hasFDerivAt_snd
  rw [h.fderiv]
  simp

/-- A moved triple of a bordism at the height `1` is one of the same bordism at the height that
the descent leaves. -/
theorem moveTriple_eq_shift_iff (a : ℝ) (z w : FrGraph n d 1) :
    moveTriple (heightChange d a) z = GraphInf.shift 1 w ↔
      z = GraphInf.shift (1 - heightChange d a (z.1.1.2.1, z.1.1.2.2.1)) w := by
  obtain ⟨⟨⟨x, t⟩, u, v⟩, e⟩ := z
  obtain ⟨⟨⟨x', t'⟩, u', v'⟩, e'⟩ := w
  have h0 : fderiv ℝ (heightChange d a) (t.1, t.2.1) (v, 0) = 0 := fderiv_heightChange a _ v
  simp only [moveTriple, GraphInf.shift, Prod.ext_iff]
  rw [h0, add_zero, Function.update_eq_self]
  constructor
  · rintro ⟨⟨⟨hx, ht⟩, hu, hv⟩, he⟩
    refine ⟨⟨⟨funext fun p => ?_, ht⟩, hu, hv⟩, he⟩
    have h := congrFun hx p
    cases p with
    | zero =>
      simp only [Function.update_self, shiftInf] at h ⊢
      linarith
    | succ p => simpa [shiftInf] using h
  · rintro ⟨⟨⟨hx, ht⟩, hu, hv⟩, he⟩
    refine ⟨⟨⟨funext fun p => ?_, ht⟩, hu, hv⟩, he⟩
    have h := congrFun hx p
    cases p with
    | zero =>
      simp only [Function.update_self, shiftInf] at h ⊢
      linarith
    | succ p => simpa [shiftInf] using h

/-- The heights along the edge are positive. -/
theorem heightChange_lt_one {a : ℝ} (ha : 0 < a) (q : (Fin d → ℝ) × (Fin 2 → ℝ)) :
    heightChange d a q < 1 := by
  have h0 := Real.smoothTransition.nonneg (q.2 1)
  have h1 := Real.smoothTransition.le_one (q.2 1)
  rcases le_or_gt a 1 with h | h <;> simp only [heightChange] <;> nlinarith

/-- **Two positive heights give joined bordisms.**  The image of a tuple of framed bordisms at
the height `1` is joined by an edge to its image at any height `a > 0`. -/
theorem exists_edge_inclusionAt {m : HigherCat.SegalGamma}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {a : ℝ} (ha : 0 < a)
    (q : (((PBordFrGamma (n + 1) d).obj m).obj K) _⦋0⦌) :
    Nonempty (SSet.Edge
      ((((PBordFrBdryGamma.inclusion n d).app m).app K).app (op ⦋0⦌) q)
      ((((PBordFrBdryGamma.inclusionAt n d a ha.ne').app m).app K).app (op ⦋0⦌) q)) := by
  let c : Fin 2 → Fin 1 := fun _ => 0
  let p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m
      (fun i => (K.unop i).len) 1 := StableStrTuple.spatial c q
  let G : Fin m → Set (FrGraph n d 1) := fun β =>
    moveTriple (heightChange d a) ⁻¹' (GraphInf.shift 1 '' p.1.2 β)
  have hpos : ∀ β, ∀ z ∈ G β, 0 < z.1.1.1 0 := by
    rintro β z ⟨w, -, hw⟩
    rw [((moveTriple_eq_shift_iff a z w).1 hw.symm)]
    show (0 : ℝ) < 1 - _
    linarith [heightChange_lt_one (d := d) ha (z.1.1.2.1, z.1.1.2.2.1)]
  have hstr : (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) d
        (fun i => (K.unop i).len) 1,
        σ.I = p.1.1 ∧ σ.graphInf = G β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (G β)) := by
    obtain ⟨⟨r, h⟩, hdisj⟩ := (p.shift 1).2
    refine ⟨⟨r + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
    · obtain ⟨σ, hI, hG⟩ := h β
      obtain ⟨σ', hI', hG'⟩ := σ.exists_graphInf_eq (Nat.le_succ r)
      obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_move σ' (contDiff_heightChange a)
        (B := |1 - a|) fun x _ => by
          rw [heightChange, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (by
            rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
            exact Real.smoothTransition.le_one _)
      refine ⟨τ, hτI.trans (hI'.trans hI), hτG.trans ?_⟩
      rw [hG', hG]
      rfl
    · refine Set.disjoint_left.2 ?_
      rintro y ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
      have e' : z'.1.1 = z.1.1 := e
      refine Set.disjoint_left.1 (hdisj hne)
        ⟨moveTriple (heightChange d a) z, hz, rfl⟩ ⟨moveTriple (heightChange d a) z', hz', ?_⟩
      show ((Function.update z'.1.1.1 0 _, z'.1.1.2) : TotalInf d 1) =
        (Function.update z.1.1.1 0 _, z.1.1.2)
      rw [e']
  let b : StableBdryTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m
      (fun i => (K.unop i).len) 1 :=
    ⟨(p.1.1, G), ⟨(p.1.1, G), hstr⟩, rfl,
      fun β => GraphInf.isTransverse_of_disjoint_wall _
        (Set.disjoint_left.2 fun z hz h0 => (hpos β z hz).ne' h0),
      fun β => (Set.inter_eq_left.2 fun z hz => (hpos β z hz).le).symm⟩
  let e : (((PBordFrBdryGamma n d).obj m).obj K) _⦋1⦌ :=
    ⟨b, fun β z hz h0 => absurd h0 (hpos β z hz).ne'⟩
  have key : ∀ (i : Fin 2) (β : Fin m),
      GraphInf.map (SimplexCategory.δ i).toOrderHom ⁻¹' G β =
        GraphInf.shift (if i = 1 then 1 else a) '' q.1.2 β := by
    intro i β
    have hh : ∀ (t : Fin d → ℝ) (s : ExtSimplex 0), 1 - heightChange d a
        (t, (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1) = if i = 1 then 1 else a := by
      intro t s
      rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
      fin_cases i <;> simp [heightChange, ExtSimplex.map, ExtSimplex.pushforward,
        ExtSimplex.vertex, SimplexCategory.δ, Fin.succAbove, Finset.sum_filter]
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hz := (moveTriple_eq_shift_iff a _ w).1 hwz.symm
      refine ⟨(((w.1.1.1, z.1.1.2), w.1.2), w.2), ?_, ?_⟩
      · have ew : GraphInf.map c w = (((w.1.1.1, z.1.1.2), w.1.2), w.2) := by
          refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _))) rfl) rfl
          exact (congrArg (fun y => y.1.1.2.1) hz).symm
        exact ew ▸ hw
      · have h1 := congrArg (fun y => y.1.1.1) hz
        have h3 := congrArg (fun y => y.1.2) hz
        have h4 := congrArg Prod.snd hz
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) h4.symm
        · exact ((congrArg (fun r => shiftInf r w.1.1.1) (hh _ _)).symm.trans h1.symm :)
        · exact h3.symm
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(((w.1.1.1, w.1.1.2.1,
          ExtSimplex.map (SimplexCategory.δ i).toOrderHom w.1.1.2.2), w.1.2), w.2), ?_, ?_⟩
      · have ew : GraphInf.map c (((w.1.1.1, w.1.1.2.1,
            ExtSimplex.map (SimplexCategory.δ i).toOrderHom w.1.1.2.2), w.1.2), w.2) = w :=
          Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
        show GraphInf.map c _ ∈ q.1.2 β
        rw [ew]
        exact hw
      · refine ((moveTriple_eq_shift_iff a _ _).2 ?_).symm
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
        exact (congrArg (fun r => shiftInf r w.1.1.1) (hh _ _)).symm
  have hI : ∀ i : Fin 2, (fun j => (p.1.1 j).spatial (SimplexCategory.δ i).toOrderHom) = q.1.1 :=
    fun i => funext fun j => by
      show ((q.1.1 j).spatial c).spatial _ = _
      rw [← IntSimplex.spatial_comp]
      refine Eq.trans ?_ (IntSimplex.spatial_id (q.1.1 j))
      congr 1
      exact funext fun x => Fin.ext (by omega)
  refine ⟨SSet.Edge.mk e ?_ ?_⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext (hI 1) (funext fun β => ?_)))
    exact (key 1 β).trans (by simp; rfl)
  · refine Subtype.ext (Subtype.ext (Prod.ext (hI 0) (funext fun β => ?_)))
    refine (key 0 β).trans ?_
    show GraphInf.shift a '' q.1.2 β = _
    exact (StableStrTuple.toBdryAt_of_pos ha q β).symm

end HigherBord
