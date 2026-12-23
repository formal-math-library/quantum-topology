import Canon.CobordismProgram.DomainWall
import Canon.Lemmas.Bordism.Higher.ShiftPath
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Lemmas.CobordismProgram.Fold.Frame
import Canon.Lemmas.CobordismProgram.Fold.Graph

/-!
# Wall cells

A wall cell over intervals `I` is the graph `t₀ = f (τ s) y`, `y ∈ V`, over the box of `I`, in
`ℝ × ℝ^(n+1)` times the extended simplex: `y` is the coordinate across the wall and `τ` the time
of the simplex.  Its frame consists of the coordinate vectors `∂_1, …, ∂_n` followed by the
multiple `2 / (1 + |f'|) • (1, f' ∂_0)` of the lift of `∂_y`.  When the critical values and the
value over the wall avoid the intervals of the first direction this is a framed bordism with a
domain wall.

## Main definitions

* `CobordismProgram.Retract.Profile`: a smooth family of height functions with its derivative.
* `CobordismProgram.Retract.cellGraph I w P V`: the graph of the wall cell.
* `CobordismProgram.Retract.cellTuple I w P V`: the tuple of wall cells over disjoint sets.

## Main results

* `CobordismProgram.Retract.cellGraph_preimage_map`,
  `CobordismProgram.Retract.cellGraph_inter_box`: cells under the structure maps.
-/

open Bundle HigherBord

namespace CobordismProgram.Retract

open Fold
open scoped ContDiff Topology

noncomputable section

variable {n l l' m : ℕ} {k k' : Fin (n + 1) → ℕ}

/-- A smooth family of functions on the line, with its derivative. -/
structure Profile where
  /-- The functions. -/
  toFun : ℝ → ℝ → ℝ
  /-- Their derivatives. -/
  slope : ℝ → ℝ → ℝ
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ => toFun q.1 q.2
  continuous_slope : Continuous fun q : ℝ × ℝ => slope q.1 q.2
  hasDerivAt : ∀ τ y, HasDerivAt (toFun τ) (slope τ y) y

/-- The frame of a wall cell at a point of slope `c`. -/
def cellFrame (n : ℕ) (c : ℝ) : Fin (n + 1) → (Fin 1 → ℝ) × (Fin (n + 1) → ℝ) :=
  Fin.lastCases ((2 / (1 + |c|)) • (fun _ => 1, Pi.single 0 c))
    fun i => (0, Pi.single i.succ 1)

/-- The last vector of the frame. -/
@[simp]
theorem cellFrame_last (c : ℝ) :
    cellFrame n c (Fin.last n) = (2 / (1 + |c|)) • (fun _ => 1, Pi.single 0 c) :=
  Fin.lastCases_last

/-- The other vectors of the frame. -/
@[simp]
theorem cellFrame_castSucc (c : ℝ) (i : Fin n) :
    cellFrame n c i.castSucc = (0, Pi.single i.succ 1) :=
  Fin.lastCases_castSucc i

/-- The coordinate across the wall of a combination of the frame. -/
theorem sum_cellFrame_fst (c : ℝ) (a : Fin (n + 1) → ℝ) :
    (∑ i, a i • cellFrame n c i).1 0 = a (Fin.last n) * (2 / (1 + |c|)) := by
  simp [Fin.sum_univ_castSucc, Prod.fst_sum]

/-- The frame is independent. -/
theorem linearIndependent_cellFrame (c : ℝ) : LinearIndependent ℝ (cellFrame n c) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 : a (Fin.last n) = 0 := by
    have h := (sum_cellFrame_fst c a).symm.trans (congrFun (congrArg Prod.fst ha) 0)
    have hc : (2 : ℝ) / (1 + |c|) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h).resolve_right hc
  refine Fin.lastCases h0 fun j => ?_
  have h := congrFun (congrArg Prod.snd ha) j.succ
  simpa [Fin.sum_univ_castSucc, h0, Prod.snd_sum, Finset.sum_apply, Pi.single_apply] using h

/-- The frame depends continuously on the slope. -/
theorem continuous_cellFrame : Continuous (cellFrame n) := by
  refine continuous_pi (Fin.lastCases ?_ fun i => ?_)
  · simp only [cellFrame_last]
    refine (continuous_const.div (continuous_const.add continuous_abs) fun c => ?_).smul
      (continuous_const.prodMk (continuous_single (A := fun _ : Fin (n + 1) => ℝ) 0))
    show (1 : ℝ) + |c| ≠ 0
    positivity
  · simp only [cellFrame_castSucc]
    exact continuous_const

variable (I : ∀ i, IntSimplex (k i) l) (w : Fin (l + 1) → ℝ) (P : Profile) (V : Set ℝ)

/-- The manifold of a wall cell. -/
def cellSet : Set (Total 1 (n + 1) l) :=
  {x | x.2 ∈ boxFamily I ∧ x.1 0 ∈ V ∧
    x.2.1 0 = P.toFun (ExtSimplex.stepTime w x.2.2) (x.1 0)}

/-- The graph of a wall cell: over a point of the cell the combinations of its frame. -/
def cellGraph : Set (FrGraph n (n + 1) l) :=
  {z | z.1.1.1 = extendZero 1 (fun _ => z.1.1.1 0) ∧ z.1.1.2 ∈ boxFamily I ∧ z.1.1.1 0 ∈ V ∧
    z.1.1.2.1 0 = P.toFun (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0) ∧
    z.1.2 = extendZeroProd 1 (n + 1) (∑ i, frameCoord z i •
      cellFrame n (P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0)) i)}

/-- The conditions for a wall cell: `V` is open and its frontier is off the box, the cell is
bounded, and neither a critical value nor the value over the wall lies in an interval of the
first direction. -/
structure IsCell : Prop where
  isOpen : IsOpen V
  mem_of_mem_closure : ∀ s : ExtSimplex l, ∀ y ∈ closure V,
    (I 0).a 0 s < P.toFun (ExtSimplex.stepTime w s) y →
      P.toFun (ExtSimplex.stepTime w s) y < (I 0).b (Fin.last (k 0)) s → y ∈ V
  isBounded : ∃ R, ∀ s : ExtSimplex l, ∀ y ∈ V,
    (I 0).a 0 s < P.toFun (ExtSimplex.stepTime w s) y →
      P.toFun (ExtSimplex.stepTime w s) y < (I 0).b (Fin.last (k 0)) s → |y| ≤ R
  slope_ne_zero : ∀ j, ∀ s : ExtSimplex l, ∀ y ∈ V,
    (I 0).a j s ≤ P.toFun (ExtSimplex.stepTime w s) y →
      P.toFun (ExtSimplex.stepTime w s) y ≤ (I 0).b j s →
        P.slope (ExtSimplex.stepTime w s) y ≠ 0
  wall : ∀ j, ∀ s : ExtSimplex l, 0 ∈ V →
    (I 0).a j s ≤ P.toFun (ExtSimplex.stepTime w s) 0 →
      (I 0).b j s < P.toFun (ExtSimplex.stepTime w s) 0

/-- The height over the ambient space. -/
def cellHeight (e : Ambient 1 (n + 1) l) : ℝ :=
  P.toFun (Real.smoothTransition (∑ i, e.2.2 i * w i)) (e.1 0)

/-- The two equations of a wall cell. -/
def cellEquation (e : Ambient 1 (n + 1) l) : Fin 2 → ℝ :=
  ![e.2.1 0 - cellHeight w P e, (∑ i, e.2.2 i) - 1]

/-- The height is smooth. -/
theorem contDiff_cellHeight : ContDiff ℝ ∞ (cellHeight (n := n) w P) :=
  P.contDiff.comp ((Real.smoothTransition.contDiff.comp (by fun_prop)).prodMk (by fun_prop))

/-- The equations are smooth. -/
theorem contDiff_cellEquation : ContDiff ℝ ∞ (cellEquation (n := n) w P) := by
  have := contDiff_cellHeight (n := n) w P
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 1 (n + 1) l => e.2.1 0 - cellHeight w P e
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 1 (n + 1) l => (∑ i, e.2.2 i) - 1
    fun_prop

/-- The derivative of the height along the vertical directions. -/
theorem fderiv_cellHeight_vertical (x : Total 1 (n + 1) l) (u : Fin 1 → ℝ)
    (t : Fin (n + 1) → ℝ) :
    fderiv ℝ (cellHeight w P) x.toAmbient (u, t, 0) =
      P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0) * u 0 := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    ((contDiff_cellHeight w P).differentiable (by simp) _) ?_
  have hy : HasDerivAt (fun s : ℝ => x.1 0 + s * u 0) (u 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add (x.1 0)
  have h := (P.hasDerivAt (ExtSimplex.stepTime w x.2.2) (x.1 0)).comp_of_eq 0 hy (by simp)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [cellHeight, Total.toAmbient, ExtSimplex.stepTime, ExtSimplex.affine]

/-- The derivative of the equations. -/
theorem fderiv_cellEquation (x : Total 1 (n + 1) l) (e : Ambient 1 (n + 1) l) :
    fderiv ℝ (cellEquation w P) x.toAmbient e =
      ![e.2.1 0 - (P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0) * e.1 0 +
        fderiv ℝ (cellHeight w P) x.toAmbient (0, 0, e.2.2)), ∑ i, e.2.2 i] := by
  have hd : DifferentiableAt ℝ (cellHeight w P) x.toAmbient :=
    (contDiff_cellHeight (n := n) w P).differentiable (by simp) _
  have hsplit : fderiv ℝ (cellHeight w P) x.toAmbient e =
      P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0) * e.1 0 +
        fderiv ℝ (cellHeight w P) x.toAmbient (0, 0, e.2.2) := by
    rw [← fderiv_cellHeight_vertical w P x e.1 e.2.1, ← map_add]
    congr 1
    simp
  rw [← hsplit]
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_cellEquation w P).differentiable (by simp) _) fun i => ?_
  have hline : HasDerivAt (fun s : ℝ => x.toAmbient + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.toAmbient
  have ht := (coordT 1 (n + 1) l 0).hasFDerivAt.comp_hasDerivAt 0 hline
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hs := (∑ i, coordS 1 (n + 1) l i).hasFDerivAt.comp_hasDerivAt 0 hline
  fin_cases i
  · refine (ht.sub hh).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [cellEquation]
  · simpa [cellEquation, Function.comp_def] using hs.sub_const 1

variable {I w P V}

/-- The derivative of the equations is onto. -/
theorem surjective_fderiv_cellEquation (x : Total 1 (n + 1) l) :
    Function.Surjective (fderiv ℝ (cellEquation w P) x.toAmbient) := by
  intro y
  let e : Fin (l + 1) → ℝ := Pi.single 0 (y 1)
  refine ⟨(0, Pi.single 0 (y 0 + fderiv ℝ (cellHeight w P) x.toAmbient (0, 0, e)), e), ?_⟩
  rw [fderiv_cellEquation]
  funext i
  fin_cases i <;> simp [e]

/-- The equations are a local equation of the cell. -/
theorem isLocalEquation_cellEquation (hV : IsOpen V) {x : Total 1 (n + 1) l}
    (hx : x ∈ cellSet I w P V) :
    IsLocalEquation (Total.toAmbient '' cellSet I w P V) x.toAmbient (cellEquation w P) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  refine ⟨contDiff_cellEquation w P, surjective_fderiv_cellEquation x,
    W ∩ {e | e.1 0 ∈ V}, hWo.inter (hV.preimage (by fun_prop)), ⟨(hW x).2 hx.1, hx.2.1⟩, ?_⟩
  ext e
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine and_congr_left fun he => ⟨?_, fun h => ?_⟩
  · rintro ⟨y, ⟨-, -, hy⟩, rfl⟩
    funext i
    fin_cases i
    · simpa [cellEquation, cellHeight, Total.toAmbient, sub_eq_zero, ExtSimplex.stepTime,
        ExtSimplex.affine] using hy
    · simpa [cellEquation, Total.toAmbient, sub_eq_zero] using y.2.2.2
  · have h0 : e.2.1 0 - cellHeight w P e = 0 := congrFun h 0
    have h1 : (∑ i, e.2.2 i) - 1 = 0 := congrFun h 1
    exact ⟨(e.1, e.2.1, ⟨e.2.2, sub_eq_zero.1 h1⟩),
      ⟨(hW _).1 he.1, he.2, sub_eq_zero.1 h0⟩, rfl⟩

/-- The vertical vectors of a cell. -/
theorem mem_verticalSpace_cellSet (hV : IsOpen V) {x : Total 1 (n + 1) l}
    (hx : x ∈ cellSet I w P V) (u : (Fin 1 → ℝ) × (Fin (n + 1) → ℝ)) :
    u ∈ verticalSpace (cellSet I w P V) x ↔
      u.2 0 = P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0) * u.1 0 := by
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' cellSet I w P V) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_cellEquation hV hx) ⟨x, hx, rfl⟩, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_cellEquation]
  have h0 : ((0, 0, 0) : Ambient 1 (n + 1) l) = 0 := rfl
  simp [sub_eq_zero, h0, funext_iff, Fin.forall_fin_two]

/-- The vectors of the frame are vertical. -/
theorem cellFrame_mem (hV : IsOpen V) {x : Total 1 (n + 1) l} (hx : x ∈ cellSet I w P V)
    (i : Fin (n + 1)) :
    cellFrame n (P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0)) i ∈
      verticalSpace (cellSet I w P V) x := by
  rw [mem_verticalSpace_cellSet hV hx]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [cellFrame_last, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul]
    ring
  · simp [(Fin.succ_ne_zero j).symm]

/-- The cell is closed over the box. -/
theorem mem_cellSet_of_mem_closure (h : IsCell I w P V) {x : Total 1 (n + 1) l}
    (hx : x ∈ closure (cellSet I w P V)) (hbox : x.2 ∈ boxFamily I) : x ∈ cellSet I w P V := by
  have heq : x.2.1 0 = P.toFun (ExtSimplex.stepTime w x.2.2) (x.1 0) := by
    have hc : IsClosed {y : Total 1 (n + 1) l | y.2.1 0 = cellHeight w P y.toAmbient} :=
      isClosed_eq (by fun_prop) ((contDiff_cellHeight w P).continuous.comp (by
        unfold Total.toAmbient
        fun_prop))
    exact hc.closure_subset_iff.2 (fun y hy => hy.2.2) hx
  have hy : x.1 0 ∈ closure V := map_mem_closure (f := fun y : Total 1 (n + 1) l => y.1 0)
    (by fun_prop) hx fun y hy => hy.2.1
  exact ⟨hbox, h.mem_of_mem_closure _ _ hy (heq ▸ (hbox 0).1) (heq ▸ (hbox 0).2), heq⟩

/-- The cell is bounded across the wall. -/
theorem isBounded_fst_cellSet (h : IsCell I w P V) :
    Bornology.IsBounded (Prod.fst '' cellSet I w P V) := by
  obtain ⟨R, hR⟩ := h.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max R 0, ?_⟩
  rintro _ ⟨x, ⟨hbox, hV, heq⟩, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right R 0)).2 fun i => ?_
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact (hR _ _ hV (heq ▸ (hbox 0).1) (heq ▸ (hbox 0).2)).trans (le_max_left R 0)

/-- A wall cell as a simplex of embedded bordisms. -/
def cellSimplex (h : IsCell I w P V) : PBordSimplex 1 (n + 1) (n + 1) k l where
  I := I
  M := cellSet I w P V
  subset_box _ hx := hx.1
  isBounded := isBounded_fst_cellSet h
  isClosed _ hx hbox := mem_cellSet_of_mem_closure h hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_cellSet h)
      (fun _ hx hbox => mem_cellSet_of_mem_closure h hx hbox) hK hKc
  submersion x hx := by
    have hF := isLocalEquation_cellEquation h.isOpen hx
    refine ⟨⟨x, hx, rfl⟩, 2, cellEquation w P, by rw [finrank_ambient]; omega, hF,
      fun e he => hF.simplexProj_mem hx he, fun v hv => ?_⟩
    refine ⟨(0, Pi.single 0 (fderiv ℝ (cellHeight w P) x.toAmbient (0, 0, v)), v), ?_, rfl⟩
    rw [fderiv_cellEquation]
    funext i
    fin_cases i
    · simp
    · simpa using (mem_simplexDirection _).1 hv
  cut_submersive i j x hx h₁ h₂ := by
    have hF := isLocalEquation_cellEquation h.isOpen hx
    refine ⟨⟨x, hx, rfl⟩, 2, cellEquation w P, by rw [finrank_ambient]; omega, hF,
      fun e he => hF.cutProj_mem hx i he, fun v hv => ?_⟩
    let t : Fin (n + 1) → ℝ := fun q => if hq : i ≤ q then v.1 ⟨q, hq⟩ else 0
    let d : ℝ := fderiv ℝ (cellHeight w P) x.toAmbient (0, 0, v.2)
    let c : ℝ := P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0)
    have hsum : ∑ q, v.2 q = 0 := (mem_simplexDirection _).1 hv.2
    have ht : ∀ q : {q : Fin (n + 1) // i ≤ q}, t q.1 = v.1 q := fun q => dif_pos q.2
    by_cases hi : i = 0
    · subst hi
      have hc : c ≠ 0 := h.slope_ne_zero j _ _ hx.2.1 (hx.2.2 ▸ h₁) (hx.2.2 ▸ h₂)
      refine ⟨((fun _ => (t 0 - d) / c), t, v.2), ?_, Prod.ext (funext ht) rfl⟩
      rw [fderiv_cellEquation]
      funext q
      fin_cases q
      · show t 0 - (c * ((t 0 - d) / c) + d) = 0
        field_simp
        ring
      · exact hsum
    · refine ⟨(0, Function.update t 0 d, v.2), ?_, Prod.ext (funext fun q => ?_) rfl⟩
      · rw [fderiv_cellEquation]
        funext q
        fin_cases q
        · show Function.update t 0 d 0 - (c * 0 + d) = 0
          simp
        · exact hsum
      · show Function.update t 0 d q.1 = v.1 q
        rw [Function.update_of_ne, ht]
        intro hq
        exact hi (Fin.le_zero_iff.1 (hq ▸ q.2))

/-- The framed simplex of a wall cell. -/
theorem exists_strSimplex_cell (h : IsCell I w P V) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 1 (n + 1) (n + 1) k l,
      σ.I = I ∧ σ.graphInf = cellGraph I w P V := by
  have hc : Continuous fun x : (cellSimplex h).M =>
      cellFrame n (P.slope (ExtSimplex.stepTime w x.1.2.2) (x.1.1 0)) := by
    have hτ : Continuous fun s : ExtSimplex l => ExtSimplex.stepTime w s :=
      Real.smoothTransition.continuous.comp (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).mul continuous_const))
    exact continuous_cellFrame.comp (P.continuous_slope.comp
      ((hτ.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        ((continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_subtype_val))))
  obtain ⟨σ, hσ, hG⟩ := exists_strSimplex_frame (cellSimplex h) _ hc
    (fun x i => cellFrame_mem h.isOpen x.2 i) fun x => linearIndependent_cellFrame _
  refine ⟨σ, by rw [hσ]; rfl, hG.trans ?_⟩
  ext z
  constructor
  · rintro ⟨x, h₁, h₂⟩
    have h0 : z.1.1.1 0 = x.1.1 0 := by rw [h₁]; simp [Total.toInf, extendZero]
    have hs : z.1.1.2 = x.1.2 := by rw [h₁]; rfl
    refine ⟨?_, hs ▸ x.2.1, h0 ▸ x.2.2.1, ?_, ?_⟩
    · rw [h0, h₁]
      exact congrArg (extendZero 1) (funext fun i => by rw [Fin.fin_one_eq_zero i])
    · rw [h0, hs]
      exact x.2.2.2
    · rw [h0, hs]
      exact h₂
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨(fun _ => z.1.1.1 0, z.1.1.2), h₂, h₃, h₄⟩, Prod.ext h₁ rfl, h₅⟩

/-- A wall cell meets the wall transversally, also inside the cuts, and is inward framed. -/
theorem isTransverse_cellGraph (h : IsCell I w P V) :
    GraphInf.IsTransverse I (cellGraph I w P V) ∧
      GraphInf.IsInwardFramed (cellGraph I w P V) := by
  have key : ∀ z ∈ cellGraph I w P V, ∃ z' ∈ cellGraph I w P V, z'.1.1 = z.1.1 ∧
      z'.1.2.1 0 ≠ 0 ∧ ∀ i : Fin (n + 1), i ≠ 0 → z'.1.2.2 i = 0 := by
    rintro z ⟨h₁, h₂, h₃, h₄, -⟩
    let c := P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0)
    refine ⟨frameTriple z.1.1 (extendZeroProd 1 (n + 1) (cellFrame n c (Fin.last n))) (Fin.last n),
      ⟨h₁, h₂, h₃, h₄, ?_⟩, rfl, ?_, fun i hi => ?_⟩
    · simp [frameTriple, frameCoord, c]
    · have hc : (2 : ℝ) / (1 + |c|) ≠ 0 := by positivity
      simpa [frameTriple, extendZeroProd, extendZero] using hc
    · simp [frameTriple, extendZeroProd, hi]
  refine ⟨⟨fun z hz _ => ?_, fun i j z hz h0 h₁ h₂ => ?_⟩, fun z hz _ => ?_⟩
  · obtain ⟨z', hz', hp, hne, -⟩ := key z hz
    exact ⟨z', hz', hp, hne⟩
  · obtain ⟨z', hz', hp, hne, hzero⟩ := key z hz
    by_cases hi : i = 0
    · subst hi
      obtain ⟨-, -, hV, heq, -⟩ := hz
      rw [h0] at hV heq
      exact absurd (heq ▸ h₂) (not_le.2 (h.wall j _ hV (heq ▸ h₁)))
    · exact ⟨z', hz', hp, hne, fun q hq => hzero q fun hq0 =>
        hi (Fin.le_zero_iff.1 (hq0 ▸ hq))⟩
  · obtain ⟨-, -, -, -, hz₅⟩ := hz
    have e : z.1.2.1 0 = frameCoord z (Fin.last n) *
        (2 / (1 + |P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0)|)) := by
      rw [hz₅, ← sum_cellFrame_fst]
      exact extendZero_one_zero _
    rw [e, sign_mul, sign_pos (show (0 : ℝ) <
      2 / (1 + |P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0)|) by positivity), mul_one]
    rfl

variable (I w P) in
/-- The tuple of the wall cells over disjoint sets. -/
def cellTuple (V : Fin m → Set ℝ) (h : ∀ β, IsCell I w P (V β))
    (hd : Pairwise (Function.onFun Disjoint V)) : StableWallTuple n (n + 1) m k l :=
  ⟨⟨(I, fun β => cellGraph I w P (V β)), ⟨1, fun β => exists_strSimplex_cell (h β)⟩,
    fun β β' hne => Set.disjoint_left.2 fun p hp hp' => by
      obtain ⟨z, hz, rfl⟩ := hp
      obtain ⟨z', hz', e⟩ := hp'
      have e' : z'.1.1.1 0 = z.1.1.1 0 := congrArg (fun q => q.1 0) e
      exact Set.disjoint_left.1 (hd hne) hz.2.2.1 (e' ▸ hz'.2.2.1)⟩,
    fun β => isTransverse_cellGraph (h β)⟩

/-- Cells pull back to cells along maps of simplices. -/
theorem cellGraph_preimage_map (f : Fin (l' + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' cellGraph I w P V =
      cellGraph (fun i => (I i).spatial f) (w ∘ f) P V := by
  ext z
  simp only [cellGraph, Set.mem_preimage, Set.mem_ofPred_eq, GraphInf.map, TotalInf.map,
    ExtSimplex.stepTime_map, frameCoord]
  rfl

/-- A cell cut down to a smaller box is a cell. -/
theorem cellGraph_inter_box {J : ∀ i, IntSimplex (k' i) l} (hJ : boxFamily J ⊆ boxFamily I) :
    cellGraph I w P V ∩ {z | z.1.1.2 ∈ boxFamily J} = cellGraph J w P V := by
  ext z
  exact ⟨fun ⟨⟨h₁, _, h₃, h₄, h₅⟩, hB⟩ => ⟨h₁, hB, h₃, h₄, h₅⟩,
    fun ⟨h₁, hB, h₃, h₄, h₅⟩ => ⟨⟨h₁, hJ hB, h₃, h₄, h₅⟩, hB⟩⟩

/-- Selected intervals span a smaller box. -/
theorem boxFamily_reindex_subset (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (I : ∀ i, IntSimplex (k i) l) :
    boxFamily (fun i => (I i).reindex (g i)) ⊆ boxFamily I := fun q hq i =>
  ⟨((I i).a_mono 0 _ (Fin.zero_le _) q.2).trans_lt (hq i).1,
    (hq i).2.trans_le ((I i).b_mono _ _ (Fin.le_last _) q.2)⟩

/-- Cells with the same points and slopes are equal. -/
theorem cellGraph_congr {w' : Fin (l + 1) → ℝ} {P' : Profile} {V' : Set ℝ}
    (h : ∀ q : (Fin (n + 1) → ℝ) × ExtSimplex l, q ∈ boxFamily I → ∀ y,
      ((y ∈ V ∧ q.1 0 = P.toFun (ExtSimplex.stepTime w q.2) y) ↔
        (y ∈ V' ∧ q.1 0 = P'.toFun (ExtSimplex.stepTime w' q.2) y)) ∧
      (y ∈ V → q.1 0 = P.toFun (ExtSimplex.stepTime w q.2) y →
        P.slope (ExtSimplex.stepTime w q.2) y = P'.slope (ExtSimplex.stepTime w' q.2) y)) :
    cellGraph I w P V = cellGraph I w' P' V' := by
  ext z
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨hiff, hs⟩ := h _ h₂ (z.1.1.1 0)
    obtain ⟨h₃', h₄'⟩ := hiff.1 ⟨h₃, h₄⟩
    exact ⟨h₁, h₂, h₃', h₄', by rwa [← hs h₃ h₄]⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨hiff, hs⟩ := h _ h₂ (z.1.1.1 0)
    obtain ⟨h₃', h₄'⟩ := hiff.2 ⟨h₃, h₄⟩
    exact ⟨h₁, h₂, h₃', h₄', by rwa [hs h₃' h₄']⟩

/-- The union of cells is the cell of the union. -/
theorem iUnion_cellGraph {ι : Type*} (S : Set ι) (V : ι → Set ℝ) :
    ⋃ β ∈ S, cellGraph I w P (V β) = cellGraph I w P (⋃ β ∈ S, V β) := by
  ext z
  simp only [cellGraph, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨β, hβ, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₁, h₂, ⟨β, hβ, h₃⟩, h₄, h₅⟩
  · rintro ⟨h₁, h₂, ⟨β, hβ, h₃⟩, h₄, h₅⟩
    exact ⟨β, hβ, h₁, h₂, h₃, h₄, h₅⟩

end

end CobordismProgram.Retract
