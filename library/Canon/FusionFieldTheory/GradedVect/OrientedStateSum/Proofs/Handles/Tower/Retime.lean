/-
Graphs of heights joined to products.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Cells
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Tangle.Higher.PointIntervals
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Retiming the graph of a height

Near a regular value `c` of a height `T` the equation `T q = (1 - s) t + s c` is a one-simplex of
bordisms in the parameter `s`: at `s = 0` it is the graph of `T`, at `s = 1` the product of the
level `c` with the interval of `t`. Its frames are the coordinates of space corrected by the
gradient of `T`, so at `s = 0` they are those of the graph and at `s = 1` the upward direction
goes to the gradient.

## Main definitions

* `FusionFieldTheory.retimeStep`, `FusionFieldTheory.retimeEquation`,
  `FusionFieldTheory.retimeProjection`: the parameter, the equation and the frames.
* `FusionFieldTheory.retimeGraph`: the graph, for frames given on all of space.

## Main results

* `FusionFieldTheory.exists_retimedSimplex`: the one-simplex, with its graph.
* `FusionFieldTheory.exists_retimedEdge`: over a segment of intervals, it joins the graph in
  the first ones to the product in the second ones.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord
open scoped ContDiff Gradient

noncomputable section

namespace FusionFieldTheory

/-- The parameter of a retiming: a smooth step in the coordinate of the second vertex, `0` at the
first vertex and `1` at the second. -/
def retimeStep (v : Ambient 1 3 1) : ℝ :=
  Real.smoothTransition (v.2.2 1)

/-- The equation of the retiming of a height towards a value. -/
def retimeEquation (T : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) (v : Ambient 1 3 1) : ℝ :=
  T (heightSpace 1 v) - ((1 - retimeStep v) * v.2.1 2 + retimeStep v * c)

/-- The coordinates of space, corrected by the gradient as much as the height is retimed. -/
def retimeProjection (T : EuclideanSpace ℝ (Fin 3) → ℝ) (y : Ambient 1 3 1) :
    (Fin 1 → ℝ) × (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  heightProjection + ((ContinuousLinearMap.proj 2).comp
    (ContinuousLinearMap.snd ℝ _ _)).smulRight (retimeStep y • ∇ T (heightSpace 1 y))

variable {T : EuclideanSpace ℝ (Fin 3) → ℝ} {c : ℝ}

/-- The step is smooth. -/
theorem contDiff_retimeStep : ContDiff ℝ ∞ retimeStep :=
  Real.smoothTransition.contDiff.comp (coordS 1 3 1 1).contDiff

/-- The derivative of the equation of a retiming on a vertical vector. -/
theorem fderiv_retimeEquation (hT : ContDiff ℝ ∞ T) (y : Ambient 1 3 1)
    (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (retimeEquation T c) y (v.1, v.2, 0) =
      fderiv ℝ T (heightSpace 1 y) (heightProjection v) - (1 - retimeStep y) * v.2 2 := by
  have hs : HasFDerivAt retimeStep
      ((deriv Real.smoothTransition (y.2.2 1)) • coordS 1 3 1 1) y :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      |>.comp_hasFDerivAt y (coordS 1 3 1 1).hasFDerivAt
  have h : HasFDerivAt (retimeEquation T c) _ y :=
    (((hT.differentiable (by simp)) _).hasFDerivAt.comp y (heightSpace 1).hasFDerivAt).sub
      (((hs.const_sub 1).mul (coordT 1 3 1 2).hasFDerivAt).add (hs.mul_const c))
  rw [h.fderiv]
  simp [heightSpace]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- The graph of a retiming with frames given at every point of space. -/
def retimeGraph (T : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) {K : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) 1) (f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1) :=
  {z | ∃ (x : Total 1 3 1) (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)), x.2 ∈ boxFamily I ∧
    retimeEquation T c x.toAmbient = 0 ∧
    fderiv ℝ (retimeEquation T c) x.toAmbient (v.1, v.2, 0) = 0 ∧
    z = ((Total.toInf x, (extendZero 1 v.1, v.2)),
      (⟨(f (heightSpace 1 x.toAmbient)).proj,
        (f (heightSpace 1 x.toAmbient)).basis.repr.symm (retimeProjection T x.toAmbient v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E))}

/-- **The retiming of a height.** For intervals within `[a, b]` in the last direction, a value
`c` of `[a, b]` and a height whose band over `[a, b]` is compact, regular in the boxes, and
submersive to the free coordinates at every cut, the family `T q = (1 - φ) t + φ c` is a
one-simplex of bordisms with the corrected coordinates as frames. -/
theorem exists_retimedSimplex (hT : ContDiff ℝ ∞ T) {K : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) 1) {a b : ℝ} (ha : ∀ s, a ≤ (I 2).a 0 s)
    (hb : ∀ s, (I 2).b (Fin.last _) s ≤ b) (hc : c ∈ Icc a b)
    (hK : IsCompact {q | T q ∈ Icc a b})
    (hreg : ∀ x : Total 1 3 1, x.2 ∈ boxFamily I → T (heightSpace 1 x.toAmbient) ∈ Icc a b →
      fderiv ℝ T (heightSpace 1 x.toAmbient) ≠ 0)
    (hcut : ∀ x : Total 1 3 1, x.2 ∈ boxFamily I → T (heightSpace 1 x.toAmbient) ∈ Icc a b →
      ∀ i j, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 ∧
        ∀ i', i ≤ i' → ![u 1, u 0, 0] i' = 0)
    (e : C({x : Total 1 3 1 // x.2 ∈ boxFamily I ∧ retimeEquation T c x.toAmbient = 0},
      OrthonormalFrameB 3 E)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E 1 3 3 K 1, σ.I = I ∧
      σ.M = {x : Total 1 3 1 | x.2 ∈ boxFamily I ∧ retimeEquation T c x.toAmbient = 0} ∧
      σ.graphInf = {z | ∃ (x : {x : Total 1 3 1 //
          x.2 ∈ boxFamily I ∧ retimeEquation T c x.toAmbient = 0})
        (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
        fderiv ℝ (retimeEquation T c) x.1.toAmbient (v.1, v.2, 0) = 0 ∧
        z = ((Total.toInf x.1, (extendZero 1 v.1, v.2)),
          (⟨(e x).proj, (e x).basis.repr.symm (retimeProjection T x.1.toAmbient v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E))} := by
  have hT' : Continuous fun y : Ambient 1 3 1 => fderiv ℝ T (heightSpace 1 y) :=
    (hT.continuous_fderiv (by simp)).comp (heightSpace 1).continuous
  have hφ : Continuous retimeStep := contDiff_retimeStep.continuous
  have hF : ContDiff ℝ ∞ (retimeEquation T c) :=
    (hT.comp (heightSpace 1).contDiff).sub (((contDiff_const.sub contDiff_retimeStep).mul
      (coordT 1 3 1 2).contDiff).add (contDiff_retimeStep.mul contDiff_const))
  have hband : ∀ x : Total 1 3 1, x.2 ∈ boxFamily I → retimeEquation T c x.toAmbient = 0 →
      T (heightSpace 1 x.toAmbient) ∈ Icc a b := by
    intro x hx h
    have h2 := hx 2
    have hmem : x.2.1 2 ∈ Icc a b := ⟨(ha _).trans h2.1.le, h2.2.le.trans (hb _)⟩
    rw [show T (heightSpace 1 x.toAmbient) =
      (1 - retimeStep x.toAmbient) • x.2.1 2 + retimeStep x.toAmbient • c from sub_eq_zero.1 h]
    exact (convex_Icc a b) hmem hc (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (by ring)
  -- a vector of space as a vertical vector that keeps the height
  have hlift : ∀ u : EuclideanSpace ℝ (Fin 3),
      heightProjection (fun _ => u 2, ![u 1, u 0, 0]) = u := fun u => by
    ext i
    fin_cases i <;> simp [heightProjection]
  have hstep : ∀ (x : Total 1 3 1) (u : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (retimeEquation T c) x.toAmbient
          ((fun _ => u 2 : Fin 1 → ℝ), ![u 1, u 0, 0], 0) =
        fderiv ℝ T (heightSpace 1 x.toAmbient) u := fun x u => by
    rw [fderiv_retimeEquation hT x.toAmbient (fun _ => u 2, ![u 1, u 0, 0]), hlift]
    simp
  refine exists_equationSimplex hF I ?_ (fun x h1 h2 => ?_) (fun x h1 h2 i j h3 h4 => ?_)
    (retimeProjection T) ?_ (fun x h1 h2 v hv h => ?_) e
  · have hp : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (fun _ : Fin 1 => q 2) :=
      continuous_pi fun _ => by fun_prop
    refine (hK.image hp).isBounded.subset ?_
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, hband x h1 h2, funext fun i => ?_⟩
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [heightSpace, heightProjection, Total.toAmbient]
  · obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hreg x h1 (hband x h1 h2) (ContinuousLinearMap.ext h)
    exact ⟨_, _, (hstep x u).trans_ne hu⟩
  · obtain ⟨u, hu, hu'⟩ := hcut x h1 (hband x h1 h2) i j h3 h4
    exact ⟨_, _, hu', (hstep x u).trans_ne hu⟩
  · refine ((heightProjection.continuous.comp continuous_snd).add
      (((continuous_apply (2 : Fin 3)).comp (continuous_snd.comp continuous_snd)).smul
        ((hφ.comp continuous_fst).smul
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
            (hT'.comp continuous_fst))))).congr fun z => ?_
    simp [retimeProjection, gradient]
  · set q := heightSpace 1 x.toAmbient
    set φ := retimeStep x.toAmbient
    rw [fderiv_retimeEquation hT, sub_eq_zero] at hv
    have h' : heightProjection v = -((v.2 2 * φ) • ∇ T q) := by
      have h0 : heightProjection v + v.2 2 • φ • ∇ T q = 0 := h
      rw [smul_smul] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hg : fderiv ℝ T q (∇ T q) = ‖∇ T q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, gradient, InnerProductSpace.toDual_symm_apply]
    have hw : v.2 2 * ((1 - φ) + φ * ‖∇ T q‖ ^ 2) = 0 := by
      rw [h', map_neg, map_smul, hg, smul_eq_mul] at hv
      linear_combination -hv
    have hne : ∇ T q ≠ 0 := fun h0 => hreg x h1 (hband x h1 h2) (by
      rw [gradient] at h0
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h0)
    have hpos : (1 - φ) + φ * ‖∇ T q‖ ^ 2 ≠ 0 := by
      have h0 : 0 ≤ φ := Real.smoothTransition.nonneg _
      have h1' : φ ≤ 1 := Real.smoothTransition.le_one _
      have hg0 : 0 < ‖∇ T q‖ ^ 2 := by positivity
      rcases h0.eq_or_lt with h00 | h00
      · simp [← h00]
      · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 h1') (mul_pos h00 hg0)).ne'
    obtain h0 := (mul_eq_zero.1 hw).resolve_right hpos
    rw [h0, zero_mul, zero_smul, neg_zero] at h'
    have h3 := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simpa [heightProjection] using h3 2
    · fin_cases i
      · simpa [heightProjection] using h3 1
      · simpa [heightProjection] using h3 0
      · exact h0

/-- **The graph of a height joined to a product.** Over the segment of two families of intervals
the retiming is an edge of a level of the bordisms: its first vertex is the graph in the first
boxes with the coordinates of space as frames, its second vertex the product of the level `c`
with the last of the second intervals, the upward direction going to the gradient. -/
theorem exists_retimedEdge (hT : ContDiff ℝ ∞ T) {L : Fin 3 → SimplexCategory}
    (I I' : ∀ i, IntSimplex (L i).len 0) {a b : ℝ}
    (ha : a ≤ (I 2).a 0 (ExtSimplex.vertex 0) ∧ a ≤ (I' 2).a 0 (ExtSimplex.vertex 0))
    (hb : (I 2).b (Fin.last _) (ExtSimplex.vertex 0) ≤ b ∧
      (I' 2).b (Fin.last _) (ExtSimplex.vertex 0) ≤ b)
    (hc : a < c ∧ c < b) (hK : IsCompact {q | T q ∈ Icc a b})
    (hreg : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun i => (I i).segment (I' i)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a b → fderiv ℝ T (heightSpace 1 x.toAmbient) ≠ 0)
    (hcut : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun i => (I i).segment (I' i)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a b → ∀ i j,
      ((I i).segment (I' i)).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ ((I i).segment (I' i)).b j x.2.2 →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 ∧
        ∀ i', i ≤ i' → ![u 1, u 0, 0] i' = 0)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // a < T q ∧ T q < b}, OrthonormalFrameB 3 E)) :
    ∃ σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋1⦌,
      σ.1.1 = (fun i => (I i).segment (I' i)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E, (∀ q, f q.1 = e q) →
        σ.1.2 0 = retimeGraph T c σ.1.1 f) ∧
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ).1.1 = I ∧
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ).1.1 = I' ∧
      (∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (σ.1.2 0),
        ∃ x : Total 1 3 1, z = Total.toInf x ∧ x.2 ∈ boxFamily (fun i => (I i).segment (I' i)) ∧
          (a < T (heightSpace 1 x.toAmbient) ∧ T (heightSpace 1 x.toAmbient) < b)) ∧
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ).1.2 0 =
        {w | ∃ q u, (heightPoint T q.1).2 ∈ boxFamily I ∧
          w = ((Total.toInf (heightPoint T q.1), (extendZero 1 fun _ => u 2,
            heightTangent T q.1 u)),
          (⟨(e q).proj, (e q).basis.repr.symm u⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E))} ∧
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ).1.2 0 =
        {w | ∃ q u, ∃ t τ : ℝ, T q.1 = c ∧ fderiv ℝ T q.1 u = 0 ∧
          (![q.1 1, q.1 0, t], ExtSimplex.vertex 0) ∈ boxFamily I' ∧
          w = ((Total.toInf ((fun _ => q.1 2, ![q.1 1, q.1 0, t], ExtSimplex.vertex 0) :
              Total 1 3 0), (extendZero 1 fun _ => u 2, ![u 1, u 0, τ])),
          (⟨(e q).proj, (e q).basis.repr.symm (u + τ • ∇ T q.1)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E))} := by
  classical
  let I₁ : ∀ i, IntSimplex (L i).len 1 := fun i => (I i).segment (I' i)
  have hI₁ : ∀ (i : Fin 3) j,
      ((I₁ i).a j (ExtSimplex.vertex 0) = (I i).a j (ExtSimplex.vertex 0) ∧
        (I₁ i).b j (ExtSimplex.vertex 0) = (I i).b j (ExtSimplex.vertex 0)) ∧
      ((I₁ i).a j (ExtSimplex.vertex 1) = (I' i).a j (ExtSimplex.vertex 0) ∧
        (I₁ i).b j (ExtSimplex.vertex 1) = (I' i).b j (ExtSimplex.vertex 0)) := fun i j => by
    simp [I₁, IntSimplex.segment, ExtSimplex.vertex]
  have hco' : ∀ (x : Total 1 3 1) i, x.2.1 i =
      ![(heightSpace 1 x.toAmbient) 1, (heightSpace 1 x.toAmbient) 0, x.2.1 2] i := fun x i => by
    fin_cases i <;> simp [heightSpace, heightProjection, Total.toAmbient]
  have hbox₀ : ∀ x : Total 1 3 1, x.2.2 = ExtSimplex.vertex 0 → (x.2 ∈ boxFamily I₁ ↔
      (![(heightSpace 1 x.toAmbient) 1, (heightSpace 1 x.toAmbient) 0, x.2.1 2],
        ExtSimplex.vertex 0) ∈ boxFamily I) := by
    intro x hx
    refine forall_congr' fun i => ?_
    rw [hx, (hI₁ i _).1.1, (hI₁ i _).1.2, hco' x i]
  have hbox₁ : ∀ x : Total 1 3 1, x.2.2 = ExtSimplex.vertex 1 → (x.2 ∈ boxFamily I₁ ↔
      (![(heightSpace 1 x.toAmbient) 1, (heightSpace 1 x.toAmbient) 0, x.2.1 2],
        ExtSimplex.vertex 0) ∈ boxFamily I') := by
    intro x hx
    refine forall_congr' fun i => ?_
    rw [hx, (hI₁ i _).2.1, (hI₁ i _).2.2, hco' x i]
  have hmix : ∀ {φ p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → 0 ≤ φ → φ ≤ 1 →
      (1 - φ) * p + φ * q ∈ Icc a b := fun {φ p q} hp hq h0 h1 =>
    (convex_Icc a b) hp hq (sub_nonneg.2 h1) h0 (by ring)
  have hends : ∀ s, (I₁ 2).a 0 s ∈ Icc a b ∧ (I₁ 2).b (Fin.last _) s ∈ Icc a b := by
    intro s
    have h0 := Real.smoothTransition.nonneg (s.1 1)
    have h1 := Real.smoothTransition.le_one (s.1 1)
    have hl : ∀ J : IntSimplex (L 2).len 0,
        J.a 0 (ExtSimplex.vertex 0) ≤ J.b (Fin.last _) (ExtSimplex.vertex 0) := fun J =>
      (J.lt 0 _).le.trans (J.b_mono 0 _ (Fin.zero_le _) _)
    exact ⟨hmix ⟨ha.1, (hl _).trans hb.1⟩ ⟨ha.2, (hl _).trans hb.2⟩ h0 h1,
      hmix ⟨ha.1.trans (hl _), hb.1⟩ ⟨ha.2.trans (hl _), hb.2⟩ h0 h1⟩
  have hband : ∀ x : Total 1 3 1, x.2 ∈ boxFamily I₁ → retimeEquation T c x.toAmbient = 0 →
      T (heightSpace 1 x.toAmbient) ∈ Ioo a b := by
    intro x hx h
    have h2 := hx 2
    rw [show T (heightSpace 1 x.toAmbient) =
      (1 - retimeStep x.toAmbient) • x.2.1 2 + retimeStep x.toAmbient • c from sub_eq_zero.1 h]
    exact (convex_Ioo a b) ⟨(hends _).1.1.trans_lt h2.1, h2.2.trans_le (hends _).2.2⟩ hc
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (by ring)
  obtain ⟨σ, hσI, -, hσ⟩ := exists_retimedSimplex hT I₁ (c := c)
    (fun s => (hends s).1.1) (fun s => (hends s).2.2) ⟨hc.1.le, hc.2.le⟩ hK hreg hcut
    (e.comp ⟨fun x => ⟨_, hband x.1 x.2.1 x.2.2⟩,
      ((heightSpace 1).continuous.comp ((continuous_fst.prodMk ((continuous_fst.comp
        continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp
          continuous_snd)))).comp continuous_subtype_val)).subtype_mk _⟩)
  have hco : ∀ x : Total 1 3 1, x.1 0 = heightSpace 1 x.toAmbient 2 ∧
      x.2.1 0 = heightSpace 1 x.toAmbient 1 ∧ x.2.1 1 = heightSpace 1 x.toAmbient 0 := fun x =>
    ⟨rfl, rfl, rfl⟩
  refine ⟨⟨(I₁, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, hσI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, fun f hf => hσ.trans
      (Set.ext fun z => ⟨fun ⟨x, v, hv, hz⟩ => ⟨x.1, v, x.2.1, x.2.2, hv, hz.trans ?_⟩,
        fun ⟨x, v, hx, hx', hv, hz⟩ => ⟨⟨x, hx, hx'⟩, v, hv, hz.trans ?_⟩⟩),
    funext fun i => IntSimplex.segment_spatial_zero _ _,
    funext fun i => IntSimplex.segment_spatial_one _ _, ?_, ?_, ?_⟩
  · refine Prod.ext rfl ?_
    exact congrArg (fun F : OrthonormalFrameB 3 E => (⟨F.proj, F.basis.repr.symm _⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) (hf _).symm
  · refine Prod.ext rfl ?_
    exact congrArg (fun F : OrthonormalFrameB 3 E => (⟨F.proj, F.basis.repr.symm _⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) (hf ⟨_, hband x hx hx'⟩)
  · intro z hz
    change z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E σ.graphInf at hz
    rw [hσ] at hz
    obtain ⟨w, ⟨x, v, -, rfl⟩, rfl⟩ := hz
    exact ⟨x.1, rfl, x.2.1, hband x.1 x.2.1 x.2.2⟩
  all_goals
    refine (congrArg (fun G => GraphInf.map _ ⁻¹' G) hσ).trans (Set.ext fun w => ?_)
  · have hφ : ∀ (v : Fin 1 → ℝ) (t : Fin 3 → ℝ), retimeStep ((v, t,
        (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) (ExtSimplex.vertex 0)).1) : Ambient 1 3 1) =
          0 := fun v t => by
      rw [ExtSimplex.map_vertex]
      simp [retimeStep, ExtSimplex.vertex]
    constructor
    · rintro ⟨x, v, hv, hw⟩
      have hx : x.1.2.2 = ExtSimplex.vertex 0 := by
        have := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.2) hw
        exact this.symm.trans (by
          show ExtSimplex.map _ w.1.1.2.2 = _
          rw [Subsingleton.elim w.1.1.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
          rfl)
      have hφx : retimeStep x.1.toAmbient = 0 := by
        show Real.smoothTransition (x.1.2.2.1 1) = 0
        rw [hx]
        simp [ExtSimplex.vertex]
      have hTx : x.1.2.1 2 = T (heightSpace 1 x.1.toAmbient) := by
        have h := x.2.2
        simp only [retimeEquation, hφx] at h
        have h' : T (heightSpace 1 x.1.toAmbient) - ((1 - 0) * x.1.2.1 2 + 0 * c) = 0 := h
        linarith
      rw [fderiv_retimeEquation hT, hφx, sub_zero, one_mul, sub_eq_zero] at hv
      refine ⟨⟨_, hband _ x.2.1 x.2.2⟩, heightProjection v, ?_, ?_⟩
      · have h := (hbox₀ _ hx).1 x.2.1
        rwa [hTx] at h
      · have hpt : w.1.1 = Total.toInf (heightPoint T (heightSpace 1 x.1.toAmbient)) := by
          have h1 := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.1) hw
          have h2 := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.1) hw
          refine Prod.ext (h1.trans (congrArg (extendZero 1) (funext fun i => ?_)))
            (Prod.ext (h2.trans (funext fun i => ?_)) (Subsingleton.elim _ _))
          · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
            exact (hco x.1).1
          · fin_cases i
            exacts [(hco x.1).2.1, (hco x.1).2.2, hTx]
        refine Prod.ext (Prod.ext hpt ?_) ?_
        · refine (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.2) hw).trans ?_
          refine Prod.ext (congrArg (extendZero 1) (show v.1 = fun _ => heightProjection v 2 from
            funext fun i => ?_)) (show v.2 = heightTangent T _ (heightProjection v) from
            funext fun i => ?_)
          · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
            simp [heightProjection]
          · fin_cases i <;> simp [heightTangent, heightProjection]
            simpa [heightProjection] using hv.symm
        · refine (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.2) hw).trans ?_
          simp [retimeProjection, hφx]
          exact ⟨rfl, rfl⟩
    · rintro ⟨q, u, hb, rfl⟩
      let y : Total 1 3 1 := ((heightPoint T q.1).1, (heightPoint T q.1).2.1,
        ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) (ExtSimplex.vertex 0))
      have hy : heightSpace 1 y.toAmbient = q.1 := by
        ext i
        fin_cases i <;> simp [y, heightPoint, heightSpace, heightProjection, Total.toAmbient]
      have hy0 : retimeEquation T c y.toAmbient = 0 := by
        simp only [retimeEquation, hy]
        simp [y, heightPoint, Total.toAmbient, hφ]
      have hyb : y.2 ∈ boxFamily I₁ :=
        (hbox₀ y (ExtSimplex.map_vertex _ _)).2 (by rw [hy]; exact hb)
      refine ⟨⟨y, hyb, hy0⟩, (fun _ => u 2, heightTangent T q.1 u), ?_, Prod.ext rfl ?_⟩
      · rw [fderiv_retimeEquation hT, hy, heightProjection_heightTangent]
        simp [y, Total.toAmbient, hφ, heightTangent]
      · dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, GraphInf.map]
        rw [show retimeProjection T y.toAmbient (fun _ => u 2, heightTangent T q.1 u) = u by
          simp [retimeProjection, hφ, y, Total.toAmbient, heightProjection_heightTangent]]
        exact congrArg (fun f : OrthonormalFrameB 3 E =>
          (⟨f.proj, f.basis.repr.symm u⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (congrArg e (Subtype.ext hy)).symm
  · constructor
    · rintro ⟨x, v, hv, hw⟩
      have hx : x.1.2.2 = ExtSimplex.vertex 1 := by
        have := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.2) hw
        exact this.symm.trans (by
          show ExtSimplex.map _ w.1.1.2.2 = _
          rw [Subsingleton.elim w.1.1.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
          rfl)
      have hφx : retimeStep x.1.toAmbient = 1 := by
        show Real.smoothTransition (x.1.2.2.1 1) = 1
        rw [hx]
        simp [ExtSimplex.vertex]
      have hTx : T (heightSpace 1 x.1.toAmbient) = c := by
        have h := x.2.2
        simp only [retimeEquation, hφx] at h
        linarith
      rw [fderiv_retimeEquation hT, hφx, sub_self, zero_mul, sub_zero] at hv
      refine ⟨⟨_, hband _ x.2.1 x.2.2⟩, heightProjection v, x.1.2.1 2, v.2 2, hTx, hv,
        (hbox₁ _ hx).1 x.2.1, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · have h1 := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.1) hw
        have h2 := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.1) hw
        refine Prod.ext (h1.trans (congrArg (extendZero 1) (funext fun i => ?_)))
          (Prod.ext (h2.trans (funext fun i => ?_)) (Subsingleton.elim _ _))
        · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          exact (hco x.1).1
        · fin_cases i
          exacts [(hco x.1).2.1, (hco x.1).2.2, rfl]
      · refine (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.2) hw).trans ?_
        refine Prod.ext (congrArg (extendZero 1) (show v.1 = fun _ => heightProjection v 2 from
          funext fun i => ?_)) (show v.2 = ![heightProjection v 1, heightProjection v 0, v.2 2]
          from funext fun i => ?_)
        · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          simp [heightProjection]
        · fin_cases i <;> simp [heightProjection]
      · refine (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.2) hw).trans ?_
        simp [retimeProjection, hφx]
        exact ⟨rfl, rfl⟩
    · rintro ⟨q, u, t, τ, hTq, hu, hb, rfl⟩
      let y : Total 1 3 1 := (fun _ => q.1 2, ![q.1 1, q.1 0, t],
        ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) (ExtSimplex.vertex 0))
      have hy : heightSpace 1 y.toAmbient = q.1 := by
        ext i
        fin_cases i <;> simp [y, heightSpace, heightProjection, Total.toAmbient]
      have hyφ : retimeStep y.toAmbient = 1 := by
        show Real.smoothTransition ((ExtSimplex.map _ (ExtSimplex.vertex (0 : Fin 1))).1 1) = 1
        rw [ExtSimplex.map_vertex]
        simp [ExtSimplex.vertex]
      have hy0 : retimeEquation T c y.toAmbient = 0 := by
        simp only [retimeEquation, hy, hyφ, hTq]
        ring
      have hyb : y.2 ∈ boxFamily I₁ :=
        (hbox₁ y (ExtSimplex.map_vertex _ _)).2 (by rw [hy]; exact hb)
      refine ⟨⟨y, hyb, hy0⟩, (fun _ => u 2, ![u 1, u 0, τ]), ?_, Prod.ext rfl ?_⟩
      · rw [fderiv_retimeEquation hT, hy, hyφ, sub_self, zero_mul, sub_zero]
        refine Eq.trans (congrArg _ ?_) hu
        ext i
        fin_cases i <;> simp [heightProjection]
      · dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, GraphInf.map]
        rw [show retimeProjection T y.toAmbient (fun _ => u 2, ![u 1, u 0, τ]) =
            u + τ • ∇ T q.1 by
          simp only [retimeProjection, hy, hyφ, one_smul]
          ext i
          fin_cases i <;> simp [heightProjection]]
        exact congrArg (fun f : OrthonormalFrameB 3 E =>
          (⟨f.proj, f.basis.repr.symm (u + τ • ∇ T q.1)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (congrArg e (Subtype.ext hy)).symm

end FusionFieldTheory
