/-
A sequence of rectangles of converging height that can lose at most one disc breaks once, at one
vertex.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTopCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak

/-!
# One disc at one vertex of a rectangle

When a bound on classes, counted along the splices, lets at most one disc into a class, rectangles
of that class whose heights converge to a positive number either converge uniformly, or a single
disc breaks off at one of the four vertices.  The class is then the splice of the class of this
disc with that of the limit, and read with this vertex on top, each at its own height, the
rectangles are near the limit followed by the disc, half-turned at the first three vertices
(Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.ConvergesOff.comp_tendsto`: closeness away from a point under converging changes
  of coordinates.
* `FloerAnalysis.eventually_isNearVertex_reading`: a single break in the reading with a vertex on
  top.
* `FloerAnalysis.exists_disc_of_rectangle_chains`: the alternative, from the four chains.
-/

open Complex Filter Set Topology HeegaardFloer FloerAnalysis.CloseMaps
open FloerAnalysis.CornerBreaking
open scoped Real

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

variable {X : Type*} [MetricSpace X] {f g : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
  {U : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- Closeness away from a point passes to changes of coordinates that converge to an injective
one. -/
theorem ConvergesOff.comp_tendsto {P Q : Metric.closedBall (0 : ℂ) 1}
    (h : ConvergesOff f (fun _ => U) {P})
    {q : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    {q₀ : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hq : Tendsto q atTop (𝓝 q₀)) (hinj : Function.Injective q₀) (hQ : q₀ Q = P) :
    ConvergesOff (fun n => (f n).comp (q n)) (fun _ => U.comp q₀) {Q} := fun O hO δ hδ => by
  have hK : IsCompact (q₀ '' (interior O)ᶜ) :=
    isOpen_interior.isClosed_compl.isCompact.image q₀.continuous
  have hP : P ∉ q₀ '' (interior O)ᶜ := by
    rintro ⟨z, hz, e⟩
    rw [← hQ] at e
    exact hz (hinj e ▸ subset_interior_iff_mem_nhdsSet.2 hO rfl)
  obtain ⟨ε, hε, hεP⟩ :=
    hK.exists_cthickening_subset_open isOpen_compl_singleton
      (subset_compl_singleton_iff.2 hP)
  obtain ⟨η, hη, hUη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous U.continuous) (δ / 2) (half_pos hδ)
  filter_upwards [Metric.tendsto_nhds.1 hq (min ε η) (lt_min hε hη),
    h (Metric.cthickening ε (q₀ '' (interior O)ᶜ))ᶜ (by
      rw [nhdsSet_singleton]
      exact Metric.isClosed_cthickening.isOpen_compl.mem_nhds fun hm => hεP hm rfl)
      (δ / 2) (half_pos hδ)] with n hn hf z hz
  have hd : dist (q n z) (q₀ z) < min ε η :=
    (ContinuousMap.dist_apply_le_dist (f := q n) (g := q₀) z).trans_lt hn
  have h1 := hf (q n z) fun hc => hc (Metric.mem_cthickening_of_dist_le _ (q₀ z) ε _
    (mem_image_of_mem _ fun hi => hz (interior_subset hi)) (hd.le.trans (min_le_left _ _)))
  have h2 := hUη (lt_of_lt_of_le hd (min_le_right _ _))
  change dist (f n (q n z)) (U (q₀ z)) ≤ δ
  linarith [dist_triangle (f n (q n z)) (U (q n z)) (U (q₀ z))]

/-- A turn is injective. -/
theorem injective_turnMap (k : ℝ) : Function.Injective (turnMap k) := fun z w e => by
  refine Subtype.ext ?_
  have e' : rectangleTurn k z = rectangleTurn k w := congrArg Subtype.val e
  rw [← stripShift_vertexShiftFun_rectangleTurn k (mem_closedBall_zero_iff.1 z.2), e',
    stripShift_vertexShiftFun_rectangleTurn k (mem_closedBall_zero_iff.1 w.2)]

/-- The automorphisms that put a vertex on top are injective. -/
theorem injective_vertexTurn (m : Fin 4) (h : ℝ) : Function.Injective (vertexTurn m h) := by
  have hc : ∀ {p q : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)},
      Function.Injective p → Function.Injective q → Function.Injective (p.comp q) :=
    fun hp hq => by rw [ContinuousMap.coe_comp]; exact hp.comp hq
  have hk := injective_turnMap (dualHeight h)
  fin_cases m
  · exact hk
  · exact hc hk (injective_turnMap h)
  · exact hc hk (hc (injective_turnMap h) hk)
  · exact fun z w e => e

/-- **A single break read with the vertex on top**, each rectangle at its own height.  The maps
`g n` are the rectangles in coordinates of the end that differ deep in it from the readings by
`η n`, that is by `φ` and a translation. -/
theorem eventually_isNearVertex_reading {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀))
    (hh₀ : 0 < h₀) (m : Fin 4) (hoff : ConvergesOff f (fun _ => U) {rectangleVertex h₀ m})
    {r : Circle} {σ : ℝ} {η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    {φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)} {c T₀ : ℝ}
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 (φ s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hread : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t →
      f n (rectangleReading m (h n) s t) = g n (endPoint r σ (η n (s, t))))
    {a : ℝ} {τ : ℕ → ℝ} {w : ℝ → C(Icc (0 : ℝ) 1, X)} (hw : Continuous w) {p : X}
    (hb : IsSingleBreak (fun n => endSlice r σ (g n)) (fun _ => a) τ w
      (ContinuousMap.const _ (U (rectangleVertex h₀ m))) (ContinuousMap.const _ p))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearVertex (fun s t => U (rectangleReading m h₀ s t))
      (fun s t => w t (φ s)) ε fun s t => f n (rectangleReading m (h n) s t) := by
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hI : vertexTurn m h₀ (endVertex 1 1 hp) = rectangleVertex h₀ m :=
    vertexTurn_I m hh₀ (by simp [endVertex])
  have hv : endVertex 1 1 hp = vertexPoint 0 := Subtype.ext (by simp [endVertex, vertexPoint])
  have hoff' := hoff.comp_tendsto (Q := endVertex 1 1 hp)
    (((continuousOn_vertexTurn m).continuousAt (Ioi_mem_nhds hh₀)).tendsto.comp hh)
    (injective_vertexTurn m h₀) hI
  have hb' := hb.reparam_seq (γ' := fun n => endSlice 1 1 ((f n).comp (vertexTurn m (h n))))
    (T₀ := T₀) hη (hread.mono fun n hn s t ht => by
      rw [endSlice_one_eq_stripPointIn, one_mul]
      exact hn s t ht) hw (Eventually.of_forall fun _ => le_rfl)
  rw [show (ContinuousMap.const (Icc (0 : ℝ) 1) (U (rectangleVertex h₀ m))).comp φ =
      ContinuousMap.const _ ((U.comp (vertexTurn m h₀)) (endVertex 1 1 hp)) by
        ext; simp [hI],
    show (ContinuousMap.const (Icc (0 : ℝ) 1) p).comp φ = ContinuousMap.const _ p from rfl]
    at hb'
  have h' := eventually_isNearVertex hp (η := id) (φ := id)
    (c := 0) (T₀ := 0) (fun ε hε => ⟨0, fun s t _ => by simp [hε.le]⟩)
    (show ∀ s t, (0 : ℝ) ≤ t → stripPointIn s t = endPoint 1 1 (id (s, t)) from
      fun s t _ => by simpa [vertexReading] using vertexReading_zero s t)
    (fun T => by
      rw [hv]
      simpa [vertexReading] using exists_nhds_vertexReading_notMem 0 T)
    hoff' ((ContinuousMap.continuous_precomp φ).comp hw) hb' 0 hε
  simpa [rectangleReading] using h'

variable {Ta Tb Tc Td : Set X} {x y z v x' y' z' v' : X}

/-- **One disc at one vertex.**  If a bound on classes lets at most one disc into the class `k` of
rectangles whose heights converge to `h₀ > 0`, then they converge uniformly to the limit, of class
`k`, or one disc of one of the chains breaks off: `k` is the splice of its class with that of the
limit, and read with the vertex on top the rectangles are near the limit followed by it. -/
theorem exists_disc_of_rectangle_chains [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (hpos : ∀ n, 0 < h n)
    (hf : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n)) Ta Tb Tc Td x y z v) (f n))
    {k : RectangleClass Ta Tb Tc Td x y z v}
    (hk : ∀ n, rectangleClassAt (tanh_heights (hpos n)) (f n) (hf n) = k)
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x' y' z' v') U)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K (range (rectangleVertex h₀)) →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {Line : Fin 4 → (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {τ τ' a : ℝ} (ha : 0 < a)
    (hch : ∀ k, Chain (Line k) (fun n => arcSlice (rectangleEnd τ τ' (h n) k) (f n)) (fun _ => a)
      (ContinuousMap.const _ (![x', y', z', v'] k)) (ContinuousMap.const _ (![x, y, z, v] k)))
    (hL₁ : ∀ w, Line 0 w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line 1 w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line 2 w → ∃ D p p', IsWhitneyDisk Tc Td p p' D ∧ endSlice 1 (-1) D = w)
    (hL₄ : ∀ w, Line 3 w → ∃ D p p', IsWhitneyDisk Ta Td p p' D ∧ endSlice 1 1 D = w)
    (B : ℕ → ∀ p q o m : X, RectangleClass Ta Tb Tc Td p q o m → Prop)
    (hB₀ : B 0 x' y' z' v' (rectangleClassAt (tanh_heights hh₀) U hU))
    (h₁ : ∀ b p p' q o m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line 0 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ p') →
        B b p' q o m c → B (b + 1) p q o m (spliceRectangleFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' o m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line 1 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ q') →
        B b p q' o m c → B (b + 1) p q o m (spliceRectangleSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₃ : ∀ b p q o o' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tc Td o o' D) c, Line 2 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ o') →
        B b p q o' m c → B (b + 1) p q o m (spliceRectangleThird (Quot.mk _ ⟨D, hD⟩) c))
    (h₄ : ∀ b p q o m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Td m' m D) c, Line 3 (endSlice 1 1 D) → (∃ ζ, D ζ ≠ m') →
        B b p q o m' c → B (b + 1) p q o m (spliceRectangleLast c (Quot.mk _ ⟨D, hD⟩)))
    (hB : ∀ b, B b x y z v k → b ≤ 1) :
    (TendstoUniformly (fun n => ⇑(f n)) U atTop ∧
      ∃ h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z v) U,
        rectangleClassAt (tanh_heights hh₀) U h = k) ∨
    (∃ (D : C(Metric.closedBall (0 : ℂ) 1, X)) (p : X) (hD : IsWhitneyDisk Ta Tb x p D)
      (hb : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p y z v) U),
      Line 0 (endSlice 1 (-1) D) ∧ (∃ ζ, D ζ ≠ p) ∧
      spliceRectangleFirst (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U hb) = k ∧
      ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (rectangleReading 0 h₀ s t))
        (fun s t => Duality.halfTurn D (stripPointIn s t)) ε
        fun s t => f n (rectangleReading 0 (h n) s t)) ∨
    (∃ (D : C(Metric.closedBall (0 : ℂ) 1, X)) (p : X) (hD : IsWhitneyDisk Tb Tc y p D)
      (hb : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x p z v) U),
      Line 1 (endSlice 1 (-1) D) ∧ (∃ ζ, D ζ ≠ p) ∧
      spliceRectangleSecond (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U hb) = k ∧
      ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (rectangleReading 1 h₀ s t))
        (fun s t => Duality.halfTurn D (stripPointIn s t)) ε
        fun s t => f n (rectangleReading 1 (h n) s t)) ∨
    (∃ (D : C(Metric.closedBall (0 : ℂ) 1, X)) (p : X) (hD : IsWhitneyDisk Tc Td z p D)
      (hb : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y p v) U),
      Line 2 (endSlice 1 (-1) D) ∧ (∃ ζ, D ζ ≠ p) ∧
      spliceRectangleThird (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U hb) = k ∧
      ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (rectangleReading 2 h₀ s t))
        (fun s t => Duality.halfTurn D (stripPointIn s t)) ε
        fun s t => f n (rectangleReading 2 (h n) s t)) ∨
    ∃ (D : C(Metric.closedBall (0 : ℂ) 1, X)) (p : X) (hD : IsWhitneyDisk Ta Td p v D)
      (hb : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z p) U),
      Line 3 (endSlice 1 1 D) ∧ (∃ ζ, D ζ ≠ p) ∧
      spliceRectangleLast (rectangleClassAt (tanh_heights hh₀) U hb) (Quot.mk _ ⟨D, hD⟩) = k ∧
      ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (rectangleReading 3 h₀ s t))
        (fun s t => D (stripPointIn s t)) ε fun s t => f n (rectangleReading 3 (h n) s t) := by
  classical
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hV := apply_rectangleVertex hU
  have hinj := injective_rectangleVertex hh₀
  have hV₁ : endVertex circleNegI (-1) hm = rectangleVertex h₀ 1 := (heightPoint_zero).symm
  have hV₂ : diskShift h₀ (endVertex circleNegI (-1) hm) = rectangleVertex h₀ 2 := by
    rw [← heightPoint_zero, diskShift_heightPoint, zero_add]
    rfl
  have n₀₁ : endVertex 1 (-1) hm ≠ endVertex circleNegI (-1) hm :=
    hV₁ ▸ hinj.ne (show (0 : Fin 4) ≠ 1 by decide)
  have n₀₃ : endVertex 1 (-1) hm ≠ endVertex 1 1 hp := hinj.ne (show (0 : Fin 4) ≠ 3 by decide)
  have n₁₃ : endVertex circleNegI (-1) hm ≠ endVertex 1 1 hp :=
    hV₁ ▸ hinj.ne (show (1 : Fin 4) ≠ 3 by decide)
  by_contra hG
  obtain ⟨p, hpmap, hplim, hsurj, hnear, hband, hconv, hc₀, hc₁, hc₂, hc₃⟩ :=
    exists_fixedHeight_chains hh hh₀ hpos hloc hch hL₁ hL₂ hL₃ hL₄
  have hclass : ∀ {c}, (∃ M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X),
      (∀ n, ∃ hb : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z v)
        (M n), rectangleClassAt (tanh_heights hh₀) (M n) hb = c) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ ζ, dist (((f n).comp (p n)) ζ) (M n ζ) ≤ δ) → k = c := by
    rintro c ⟨M, hM, hMf⟩
    obtain ⟨n, hn⟩ := (eventually_rectangleClassAt_eq hN hopen hdiag (tanh_heights hh₀)
      (fun n => (hpmap n).boundaryIn_comp (hf n)) hM hMf).exists
    exact (hk n).symm.trans ((rectangleClassAt_comp (tanh_heights hh₀) (tanh_heights (hpos n))
      (hpmap n) (hf n)).symm.trans hn)
  have huni : (∀ δ > 0, ∀ᶠ n in atTop, ∀ ζ, dist (((f n).comp (p n)) ζ) (U ζ) ≤ δ) →
      TendstoUniformly (fun n => ⇑(f n)) U atTop := fun h0 => by
    refine Metric.tendstoUniformly_iff.2 fun δ hδ => ?_
    have hoff : ConvergesOff (fun n => (f n).comp (p n)) (fun _ => U) ∅ := fun O _ ε hε =>
      (h0 ε hε).mono fun n hn ζ _ => hn ζ
    filter_upwards [(hoff.of_comp_tendsto isClosed_empty hplim hsurj).eventually_dist_le
      (half_pos hδ)] with n hn ξ
    rw [dist_comm]
    exact (hn ξ).trans_lt (half_lt_self hδ)
  -- the coordinates of the vertices that are kept
  have hkeep : ∀ (j : Fin 4) (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1), j ≠ 2 →
      endVertex r σ hσ = rectangleVertex h₀ j →
      ∃ T, ∀ᶠ n in atTop, ∀ q : Icc (0 : ℝ) 1 × ℝ, T ≤ q.2 →
        f n (endPoint r σ q) = ((f n).comp (p n)) (endPoint r σ q) := by
    intro j r σ hσ hj e
    obtain ⟨W, hW, hWp⟩ := hnear j hj
    rw [← e] at hW
    obtain ⟨T, hT⟩ := exists_endPoint_mem r hσ hW
    exact ⟨T, hWp.mono fun n hn q hq => congrArg (f n) (hn _ (hT q.1 q.2 hq)).symm⟩
  obtain ⟨b, c, ⟨hc, hc₀'⟩, hM, hzero, hone⟩ := exists_rectangle_models_of_chains hh₀ hU hconv ha
    hc₀ hc₁ hc₂ hc₃ hL₁ hL₂ hL₃ hL₄
    (fun b p q o m c => B b p q o m c ∧ (b = 0 →
      ∃ h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q o m) U,
        c = rectangleClassAt (tanh_heights hh₀) U h))
    ⟨hB₀, fun _ => ⟨hU, rfl⟩⟩
    (fun b p p' q o m D hD c hl hne h => ⟨h₁ b p p' q o m D hD c hl hne h.1, by simp⟩)
    (fun b p q q' o m D hD c hl hne h => ⟨h₂ b p q q' o m D hD c hl hne h.1, by simp⟩)
    (fun b p q o o' m D hD c hl hne h => ⟨h₃ b p q o o' m D hD c hl hne h.1, by simp⟩)
    (fun b p q o m m' D hD c hl hne h => ⟨h₄ b p q o m m' D hD c hl hne h.1, by simp⟩)
  obtain rfl := hclass hM
  refine hG ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB b hc) with rfl | rfl
  · obtain ⟨h, hh⟩ := hc₀' rfl
    exact Or.inl ⟨huni (hzero rfl), h, hh.symm⟩
  have e₀ : U (endVertex 1 (-1) hm) = x' := hV 0
  have e₁ : U (endVertex circleNegI (-1) hm) = y' := hV₁ ▸ hV 1
  have e₂ : U (diskShift h₀ (endVertex circleNegI (-1) hm)) = z' := hV₂ ▸ hV 2
  have e₃ : U (endVertex 1 1 hp) = v' := hV 3
  set g : ℕ → C(Metric.closedBall (0 : ℂ) 1, X) := fun n => (f n).comp (p n) with hg
  -- translations undo each other
  have hS : ∀ (c : ℝ) ζ, diskShift c (diskShift (-c) ζ) = ζ := fun c ζ => by
    rw [← ContinuousMap.comp_apply, ← diskShift_add, add_neg_cancel, diskShift_zero]
    rfl
  have hSinj : Function.Injective (diskShift h₀) :=
    Function.LeftInverse.injective (g := diskShift (-h₀)) fun ζ => by simpa using hS (-h₀) ζ
  -- the chains without strips
  have hnil : ∀ {P : Metric.closedBall (0 : ℂ) 1} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (r : Circle),
      ConvergesOff g (fun _ => U) {P} → endVertex r σ hσ ≠ P → ∀ {w : X},
      U (endVertex r σ hσ) = w → Chain (fun _ => False) (fun n => endSlice r σ (g n)) (fun _ => a)
        (ContinuousMap.const _ w) (ContinuousMap.const _ w) := by
    rintro P σ hσ r hoff hne w rfl
    exact hoff.chain_of_ne hσ hne _ a
  have hnil₂ : ∀ {P : Metric.closedBall (0 : ℂ) 1}, ConvergesOff g (fun _ => U) {P} →
      rectangleVertex h₀ 2 ≠ P → Chain (fun _ => False)
        (fun n => endSlice circleNegI (-1) ((g n).comp (diskShift h₀))) (fun _ => a)
        (ContinuousMap.const _ z') (ContinuousMap.const _ z') := by
    intro P hoff hne
    have h' := (hoff.comp_tendsto (q := fun _ => diskShift h₀) (Q := diskShift (-h₀) P)
      tendsto_const_nhds hSinj (hS h₀ P)).chain_of_ne (r := circleNegI) hm
      (fun e => hne (by rw [← hV₂, e, hS])) (fun _ => False) a
    rwa [ContinuousMap.comp_apply, e₂] at h'
  -- back to the rectangles
  have hback : ∀ j, ConvergesOff g (fun _ => U) {rectangleVertex h₀ j} →
      ConvergesOff f (fun _ => U) {rectangleVertex h₀ j} := fun j hoff =>
    hoff.of_comp_tendsto isClosed_singleton hplim hsurj
  rcases hone rfl with ⟨⟨hoff, τ, w, hw, hne, hb⟩, rfl, rfl, rfl⟩ |
      ⟨⟨hoff, τ, w, hw, hne, hb⟩, rfl, rfl, rfl⟩ | ⟨⟨hoff, τ, w, hw, hne, hb⟩, rfl, rfl, rfl⟩ |
      ⟨⟨hoff, τ, w, hw, hne, hb⟩, rfl, rfl, rfl⟩
  · by_contra hG
    obtain ⟨D, -, -, -, rfl⟩ := hL₁ w hw
    have hg := hb.chain hne
    rw [e₀] at hg
    obtain ⟨b, c', ⟨hc', hc'₀, hc'₁⟩, hM', hzero', -⟩ := exists_rectangle_models_of_chains
      (Line := ![(· = _), fun _ => False, fun _ => False, fun _ => False])
      hh₀ hU hconv ha hg
      (hnil hm circleNegI hoff n₀₁.symm e₁)
      (hnil₂ hoff (hinj.ne (show (2 : Fin 4) ≠ 0 by decide)))
      (hnil hp 1 hoff n₀₃.symm e₃)
      (fun u hu => hL₁ u (hu ▸ hw))
      (fun _ h => h.elim)
      (fun _ h => h.elim)
      (fun _ h => h.elim)
      (fun b p q o m c => B b p q o m c ∧ (b = 0 →
        ∃ h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q o m) U,
          c = rectangleClassAt (tanh_heights hh₀) U h) ∧
        (b = 1 → ∃ (p' : X) (hD : IsWhitneyDisk Ta Tb p p' D)
          (h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p' q o m) U),
          (∃ ζ, D ζ ≠ p') ∧ c = spliceRectangleFirst (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U h)))
      ⟨hB₀, fun _ => ⟨hU, rfl⟩, by simp⟩
      (fun b p p' q o m D' hD' c hl hne' h => ⟨h₁ b p p' q o m D' hD' c (hl ▸ hw) hne' h.1,
        by simp, fun hb1 => by
          obtain ⟨hU', rfl⟩ := h.2.1 (by omega)
          obtain rfl := eq_of_endSlice_eq hm hl
          exact ⟨p', hD', hU', hne', rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
    obtain rfl := hclass hM'
    refine hG ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB b hc') with rfl | rfl
    · obtain ⟨h, hh⟩ := hc'₀ rfl
      exact Or.inl ⟨huni (hzero' rfl), h, hh.symm⟩
    by_contra hG
    obtain ⟨p', hD, hUb, hnc, hh'⟩ := hc'₁ rfl
    obtain ⟨η, d, T₀, hη, hread⟩ := exists_rectangleReading_bottom hh hh₀
    obtain ⟨T₁, hT₁⟩ := hkeep 0 1 (-1) hm (by decide) rfl
    obtain ⟨T₂, hT₂⟩ := hη 1 one_pos
    refine hG ?_
    refine Or.inr (Or.inl ⟨D, p', hD, hUb, hw, hnc, hh'.symm, fun ε hε => ?_⟩)
    simp only [halfTurn_stripPointIn]
    have h' := eventually_isNearVertex_reading hh hh₀ 0 (hback 0 hoff)
      (φ := ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (T₀ := max (max T₀ T₂) (T₁ - d + 1)) hη (by
        filter_upwards [hread, hT₁, hT₂] with n hn hn₁ hn₂ s t ht
        rw [hn s t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))]
        refine hn₁ _ ?_
        have := (abs_le.1 (hn₂ s t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))).2).1
        linarith [(le_max_right _ _).trans ht])
      (continuous_endSlice 1 (-1) D) hb hε
    simpa [endSlice_one_eq_stripPointIn] using h'
  · by_contra hG
    obtain ⟨D, -, -, -, rfl⟩ := hL₂ w hw
    have hg := hb.chain hne
    rw [e₁] at hg
    obtain ⟨b, c', ⟨hc', hc'₀, hc'₁⟩, hM', hzero', -⟩ := exists_rectangle_models_of_chains
      (Line := ![fun _ => False, (· = _), fun _ => False, fun _ => False])
      hh₀ hU hconv ha (hnil hm 1 hoff n₀₁ e₀)
      hg
      (hnil₂ hoff (hV₁ ▸ hinj.ne (show (2 : Fin 4) ≠ 1 by decide)))
      (hnil hp 1 hoff n₁₃.symm e₃)
      (fun _ h => h.elim)
      (fun u hu => hL₂ u (hu ▸ hw))
      (fun _ h => h.elim)
      (fun _ h => h.elim)
      (fun b p q o m c => B b p q o m c ∧ (b = 0 →
        ∃ h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q o m) U,
          c = rectangleClassAt (tanh_heights hh₀) U h) ∧
        (b = 1 → ∃ (q' : X) (hD : IsWhitneyDisk Tb Tc q q' D)
          (h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q' o m) U),
          (∃ ζ, D ζ ≠ q') ∧ c = spliceRectangleSecond (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U h)))
      ⟨hB₀, fun _ => ⟨hU, rfl⟩, by simp⟩
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun b p q q' o m D' hD' c hl hne' h => ⟨h₂ b p q q' o m D' hD' c (hl ▸ hw) hne' h.1,
        by simp, fun hb1 => by
          obtain ⟨hU', rfl⟩ := h.2.1 (by omega)
          obtain rfl := eq_of_endSlice_eq hm hl
          exact ⟨q', hD', hU', hne', rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
    obtain rfl := hclass hM'
    refine hG ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB b hc') with rfl | rfl
    · obtain ⟨h, hh⟩ := hc'₀ rfl
      exact Or.inl ⟨huni (hzero' rfl), h, hh.symm⟩
    by_contra hG
    obtain ⟨p', hD, hUb, hnc, hh'⟩ := hc'₁ rfl
    obtain ⟨η, d, T₀, hη, hread⟩ := exists_rectangleReading_side hh hh₀
    obtain ⟨T₁, hT₁⟩ := hkeep 1 circleNegI (-1) hm (by decide) hV₁
    obtain ⟨T₂, hT₂⟩ := hη 1 one_pos
    refine hG ?_
    refine Or.inr (Or.inr (Or.inl ⟨D, p', hD, hUb, hw, hnc, hh'.symm, fun ε hε => ?_⟩))
    simp only [halfTurn_stripPointIn]
    rw [hV₁] at hb
    have h' := eventually_isNearVertex_reading hh hh₀ 1 (hback 1 (hV₁ ▸ hoff))
      (φ := ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (T₀ := max (max T₀ T₂) (T₁ - d + 1)) hη (by
        filter_upwards [hread, hT₁, hT₂] with n hn hn₁ hn₂ s t ht
        rw [hn s t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))]
        refine hn₁ _ ?_
        have := (abs_le.1 (hn₂ s t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))).2).1
        linarith [(le_max_right _ _).trans ht])
      (continuous_endSlice 1 (-1) D) hb hε
    simpa [endSlice_one_eq_stripPointIn] using h'
  · by_contra hG
    obtain ⟨D, -, -, -, rfl⟩ := hL₃ w hw
    have hoff₂ : ConvergesOff g (fun _ => U) {rectangleVertex h₀ 2} := by
      have h' := hoff.comp_tendsto (q := fun _ => diskShift (-h₀))
        (Q := rectangleVertex h₀ 2) tendsto_const_nhds
        (Function.LeftInverse.injective (g := diskShift h₀) (hS h₀))
        (hSinj (by rw [hS, hV₂]))
      convert h' using 2 <;> ext ζ <;> simp [hS, hg]
    have hg := hb.chain hne
    rw [ContinuousMap.comp_apply, e₂] at hg
    obtain ⟨b, c', ⟨hc', hc'₀, hc'₁⟩, hM', hzero', -⟩ := exists_rectangle_models_of_chains
      (Line := ![fun _ => False, fun _ => False, (· = _), fun _ => False])
      hh₀ hU hconv ha (hnil hm 1 hoff₂ (hinj.ne (show (0 : Fin 4) ≠ 2 by decide)) e₀)
      (hnil hm circleNegI hoff₂ (hV₁ ▸ hinj.ne (show (1 : Fin 4) ≠ 2 by decide)) e₁)
      hg
      (hnil hp 1 hoff₂ (hinj.ne (show (3 : Fin 4) ≠ 2 by decide)) e₃)
      (fun _ h => h.elim)
      (fun _ h => h.elim)
      (fun u hu => hL₃ u (hu ▸ hw))
      (fun _ h => h.elim)
      (fun b p q o m c => B b p q o m c ∧ (b = 0 →
        ∃ h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q o m) U,
          c = rectangleClassAt (tanh_heights hh₀) U h) ∧
        (b = 1 → ∃ (o' : X) (hD : IsWhitneyDisk Tc Td o o' D)
          (h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q o' m) U),
          (∃ ζ, D ζ ≠ o') ∧ c = spliceRectangleThird (Quot.mk _ ⟨D, hD⟩) (rectangleClassAt (tanh_heights hh₀) U h)))
      ⟨hB₀, fun _ => ⟨hU, rfl⟩, by simp⟩
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun b p q o o' m D' hD' c hl hne' h => ⟨h₃ b p q o o' m D' hD' c (hl ▸ hw) hne' h.1,
        by simp, fun hb1 => by
          obtain ⟨hU', rfl⟩ := h.2.1 (by omega)
          obtain rfl := eq_of_endSlice_eq hm hl
          exact ⟨o', hD', hU', hne', rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
    obtain rfl := hclass hM'
    refine hG ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB b hc') with rfl | rfl
    · obtain ⟨h, hh⟩ := hc'₀ rfl
      exact Or.inl ⟨huni (hzero' rfl), h, hh.symm⟩
    by_contra hG
    obtain ⟨p', hD, hUb, hnc, hh'⟩ := hc'₁ rfl
    obtain ⟨η, d, T₀, hη, hread⟩ := exists_rectangleReading_moving hh hh₀
    obtain ⟨W, hW, hWp⟩ := hband
    rw [heightPoint_zero (hσ := hm)] at hW
    obtain ⟨T, hT⟩ := exists_endPoint_mem circleNegI hm hW
    have hkeep₂ : ∃ T, ∀ᶠ n in atTop, ∀ q : Icc (0 : ℝ) 1 × ℝ, T ≤ q.2 →
        f n (diskShift (h n) (endPoint circleNegI (-1) q)) =
          ((g n).comp (diskShift h₀)) (endPoint circleNegI (-1) q) :=
      ⟨T, hWp.mono fun n hn q hq => congrArg (f n) (hn _ (hT q.1 q.2 hq)).symm⟩
    obtain ⟨T₁, hT₁⟩ := hkeep₂
    obtain ⟨T₂, hT₂⟩ := hη 1 one_pos
    refine hG ?_
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨D, p', hD, hUb, hw, hnc, hh'.symm, fun ε hε => ?_⟩)))
    simp only [halfTurn_stripPointIn]
    rw [ContinuousMap.comp_apply, hV₂] at hb
    have h' := eventually_isNearVertex_reading hh hh₀ 2 (hback 2 hoff₂)
      (φ := ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (T₀ := max (max T₀ T₂) (T₁ - d + 1)) hη (by
        filter_upwards [hread, hT₁, hT₂] with n hn hn₁ hn₂ s t ht
        rw [hn s t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))]
        refine hn₁ _ ?_
        have := (abs_le.1 (hn₂ s t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))).2).1
        linarith [(le_max_right _ _).trans ht])
      (continuous_endSlice 1 (-1) D) hb hε
    simpa [endSlice_one_eq_stripPointIn] using h'
  · by_contra hG
    obtain ⟨D, -, -, -, rfl⟩ := hL₄ w hw
    have hg := hb.chain hne
    rw [e₃] at hg
    obtain ⟨b, c', ⟨hc', hc'₀, hc'₁⟩, hM', hzero', -⟩ := exists_rectangle_models_of_chains
      (Line := ![fun _ => False, fun _ => False, fun _ => False, (· = _)])
      hh₀ hU hconv ha (hnil hm 1 hoff n₀₃ e₀)
      (hnil hm circleNegI hoff n₁₃ e₁)
      (hnil₂ hoff (hinj.ne (show (2 : Fin 4) ≠ 3 by decide)))
      hg
      (fun _ h => h.elim)
      (fun _ h => h.elim)
      (fun _ h => h.elim)
      (fun u hu => hL₄ u (hu ▸ hw))
      (fun b p q o m c => B b p q o m c ∧ (b = 0 →
        ∃ h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q o m) U,
          c = rectangleClassAt (tanh_heights hh₀) U h) ∧
        (b = 1 → ∃ (m' : X) (hD : IsWhitneyDisk Ta Td m' m D)
          (h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td p q o m') U),
          (∃ ζ, D ζ ≠ m') ∧ c = spliceRectangleLast (rectangleClassAt (tanh_heights hh₀) U h) (Quot.mk _ ⟨D, hD⟩)))
      ⟨hB₀, fun _ => ⟨hU, rfl⟩, by simp⟩
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun _ _ _ _ _ _ _ _ _ h => h.elim)
      (fun b p q o m m' D' hD' c hl hne' h => ⟨h₄ b p q o m m' D' hD' c (hl ▸ hw) hne' h.1,
        by simp, fun hb1 => by
          obtain ⟨hU', rfl⟩ := h.2.1 (by omega)
          obtain rfl := eq_of_endSlice_eq hp hl
          exact ⟨m', hD', hU', hne', rfl⟩⟩)
    obtain rfl := hclass hM'
    refine hG ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB b hc') with rfl | rfl
    · obtain ⟨h, hh⟩ := hc'₀ rfl
      exact Or.inl ⟨huni (hzero' rfl), h, hh.symm⟩
    obtain ⟨p', hD, hUb, hnc, hh'⟩ := hc'₁ rfl
    obtain ⟨T₁, hT₁⟩ := hkeep 3 1 1 hp (by decide) rfl
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨D, p', hD, hUb, hw, hnc, hh'.symm, fun ε hε => ?_⟩)))
    have h' := eventually_isNearVertex_reading hh hh₀ 3 (hback 3 hoff)
      (η := fun _ => id) (φ := ContinuousMap.id _) (c := 0) (T₀ := T₁)
      (fun ε hε => ⟨0, Eventually.of_forall fun n s t _ => by simp [hε.le]⟩)
      (hT₁.mono fun n hn s t ht => by
        have h2 := hn (s, t) ht
        rwa [← vertexReading_zero] at h2 ⊢)
      (continuous_endSlice 1 1 D) hb hε
    simpa [endSlice_one_eq_stripPointIn] using h'

end FloerAnalysis
