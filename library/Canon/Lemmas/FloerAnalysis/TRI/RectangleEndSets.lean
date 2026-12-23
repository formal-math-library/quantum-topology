/-
The neighbourhoods of the ends of a space of rectangles and their parity.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.FloerAnalysis.TRI.VertexEnds

/-!
# The ends of a space of rectangles

A space of rectangles of all heights has three kinds of ends: at one height a disc breaks at one
of the four vertices, read with that vertex on top; when the height tends to infinity the
rectangle splits into two triangles; and when it tends to zero the turned rectangle does so.
Different configurations have disjoint small neighbourhoods, so when each forms an end and they
account for all sequences without limit they are evenly many (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.rectangleReading`: the strip with one vertex of a rectangle on top.
* `FloerAnalysis.vertexEndSet`, `FloerAnalysis.neckEndSet`, `FloerAnalysis.lowerNeckEndSet`: the
  neighbourhoods.

## Main results

* `FloerAnalysis.injective_rectangleVertex`: the four vertices are different.
* `FloerAnalysis.natCast_card_rectangle_ends_eq_zero`: the parity.
-/

open Set Filter Topology Complex

noncomputable section

namespace FloerAnalysis

open GLUB (HasLimits stripPointIn)

/-- The strip with the vertex of index `m` of the rectangle of height `h` at its upper end. -/
def rectangleReading (m : Fin 4) (h : ℝ) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    Metric.closedBall (0 : ℂ) 1 :=
  vertexTurn m h (stripPointIn s t)

/-- The readings are continuous. -/
theorem continuous_rectangleReading (m : Fin 4) (h : ℝ) :
    Continuous fun p : Icc (0 : ℝ) 1 × ℝ => rectangleReading m h p.1 p.2 :=
  (vertexTurn m h).continuous.comp GLUB.continuous_stripPointIn

/-- The limits of a map read with a vertex on top are its values at the next vertex and there. -/
theorem hasLimits_rectangleReading {X : Type*} [MetricSpace X]
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (m : Fin 4) {h : ℝ} (hh : 0 < h) :
    HasLimits (fun s t => u (rectangleReading m h s t)) (u (rectangleVertex h (m + 1)))
      (u (rectangleVertex h m)) := by
  have := hasLimits_stripPointIn (u.comp (vertexTurn m h))
  rwa [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    vertexTurn_negI m hh (ζ := vertexPoint 2) (by simp [vertexPoint]),
    vertexTurn_I m hh (ζ := vertexPoint 0) (by simp [vertexPoint])] at this

/-- The readings determine a map of the disc. -/
theorem eq_of_forall_rectangleReading {X : Type*} [TopologicalSpace X] [T2Space X] {m : Fin 4}
    {h : ℝ} {u u' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (he : ∀ s t, u (rectangleReading m h s t) = u' (rectangleReading m h s t)) : u = u' := by
  have he' : u.comp (vertexTurn m h) = u'.comp (vertexTurn m h) := GLUB.eq_of_forall_stripPointIn he
  ext z
  obtain ⟨w, rfl⟩ := surjective_vertexTurn m h z
  exact DFunLike.congr_fun he' w

/-- The height of the vertex of a puncture is less than one, and positive for a positive
puncture. -/
theorem im_heightPoint (c : ℝ) : (heightPoint c : ℂ).im = Real.tanh (Real.pi * c) :=
  im_stripMap_mul_I c

/-- The four vertices of a rectangle are different. -/
theorem injective_rectangleVertex {h : ℝ} (hh : 0 < h) :
    Function.Injective (rectangleVertex h) := by
  have h₀ : Real.tanh (Real.pi * 0) = 0 := by simp
  have h₁ : 0 < Real.tanh (Real.pi * h) :=
    h₀ ▸ strictMono_tanh (mul_lt_mul_of_pos_left hh Real.pi_pos)
  have h₂ : Real.tanh (Real.pi * h) < 1 := Real.tanh_lt_one _
  intro m m' he
  have hi := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).im) he
  fin_cases m <;> fin_cases m' <;> first
    | rfl
    | (simp [rectangleVertex, endVertex, im_heightPoint] at hi; done)
    | (simp [rectangleVertex, endVertex, im_heightPoint] at hi; linarith)

variable {A X : Type*} [MetricSpace X] (ev : A → C(Metric.closedBall (0 : ℂ) 1, X)) (ℓ : A → ℝ)

/-- The members near the rectangle `U` of height `h₀` with the disc `D` at the vertex `m`. -/
def vertexEndSet (m : Fin 4) (h₀ : ℝ) (U D : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℝ) : Set A :=
  {a | |ℓ a - h₀| < ε ∧ IsNearVertex (fun s t => U (rectangleReading m h₀ s t))
    (fun s t => D (stripPointIn s t)) ε fun s t => ev a (rectangleReading m (ℓ a) s t)}

/-- The members of large height near the pair of triangles `U₁`, `U₂`. -/
def neckEndSet (U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℝ) : Set A :=
  {a | IsNearSplit (fun s t => U₁ (stripPointIn s t)) (fun s t => U₂ (stripPointIn s t)) ε (ℓ a)
    fun s t => ev a (stripPointIn s t)}

/-- The members of small height that are, turned, near the pair of triangles `U₁`, `U₂`. -/
def lowerNeckEndSet (U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℝ) : Set A :=
  neckEndSet (fun a => (ev a).comp (turnMap (dualHeight (ℓ a)))) (fun a => dualHeight (ℓ a))
    U₁ U₂ ε

variable {ev ℓ}

/-- The neighbourhood of a pair shrinks to large heights. -/
theorem exists_forall_lt_of_mem_neckEndSet {U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)} (T : ℝ) :
    ∃ ε > 0, ∀ a ∈ neckEndSet ev ℓ U₁ U₂ ε, T < ℓ a := by
  refine ⟨(|T| + 2)⁻¹, by positivity, fun a ha => ?_⟩
  have h1 := IsNearSplit.inv_sub_lt ha
  rw [inv_inv] at h1
  have h2 : (|T| + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg T])
  linarith [le_abs_self T]

/-- The neighbourhood of a turned pair shrinks to small heights. -/
theorem exists_forall_lt_of_mem_lowerNeckEndSet (hpos : ∀ a, 0 < ℓ a)
    {U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)} {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ a ∈ lowerNeckEndSet ev ℓ U₁ U₂ ε, ℓ a < η := by
  obtain ⟨ε, hε, h⟩ := exists_forall_lt_of_mem_neckEndSet (U₁ := U₁) (U₂ := U₂)
    (ev := fun a => (ev a).comp (turnMap (dualHeight (ℓ a)))) (ℓ := fun a => dualHeight (ℓ a))
    (dualHeight η)
  refine ⟨ε, hε, fun a ha => ?_⟩
  have h1 := h a ha
  by_contra hle
  have h2 : Real.exp (-(Real.pi * dualHeight (ℓ a))) < Real.exp (-(Real.pi * dualHeight η)) :=
    Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left h1 Real.pi_pos))
  rw [exp_neg_dualHeight (hpos a), exp_neg_dualHeight hη] at h2
  have h3 : Real.exp (-(Real.pi * ℓ a)) ≤ Real.exp (-(Real.pi * η)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (not_lt.1 hle) Real.pi_pos.le))
  linarith

/-- A map read on the strip is continuous along each line. -/
theorem continuous_line_reading {Y : Type*} [TopologicalSpace Y]
    {σ' : Icc (0 : ℝ) 1 × ℝ → Metric.closedBall (0 : ℂ) 1} (hσ : Continuous σ')
    (u : C(Metric.closedBall (0 : ℂ) 1, Y)) (s : Icc (0 : ℝ) 1) :
    Continuous fun t : ℝ => u (σ' (s, t)) :=
  u.continuous.comp (hσ.comp (continuous_const.prodMk continuous_id))

/-- Different pairs have disjoint neighbourhoods. -/
theorem exists_disjoint_neckEndSet {U₁ U₂ U₁' U₂' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hne : U₁ ≠ U₁' ∨ U₂ ≠ U₂') :
    ∃ ε > 0, Disjoint (neckEndSet ev ℓ U₁ U₂ ε) (neckEndSet ev ℓ U₁' U₂' ε) := by
  have hne' : ∀ {U U' : C(Metric.closedBall (0 : ℂ) 1, X)}, U ≠ U' →
      ∃ s t, U (stripPointIn s t) ≠ U' (stripPointIn s t) := fun h => by
    by_contra hc
    push Not at hc
    exact h (GLUB.eq_of_forall_stripPointIn hc)
  obtain ⟨ε, hε, h⟩ := exists_forall_not_isNearSplit (ev := ev) (L := ℓ)
    (π := fun (s : Icc (0 : ℝ) 1) t => stripPointIn s t)
    (f₁ := fun s t => U₁ (stripPointIn s t)) (f₂ := fun s t => U₂ (stripPointIn s t))
    (f₁' := fun s t => U₁' (stripPointIn s t)) (f₂' := fun s t => U₂' (stripPointIn s t))
    (fun s => continuous_line_reading GLUB.continuous_stripPointIn U₂' s) (hne.imp hne' hne')
  exact ⟨ε, hε, disjoint_left.2 fun a ha ha' => h a ⟨ha, ha'⟩⟩

/-- Different configurations with discs have disjoint neighbourhoods. -/
theorem exists_disjoint_vertexEndSet {m m' : Fin 4} {h₀ h₀' : ℝ} (hh₀ : 0 < h₀)
    {U D U' D' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hnode : D (vertexPoint 2) = U (rectangleVertex h₀ m))
    (hnode' : D' (vertexPoint 2) = U' (rectangleVertex h₀' m'))
    (hfirst : U (rectangleVertex h₀ (m + 1)) = U' (rectangleVertex h₀' (m' + 1)) ∨ m ≠ m')
    (hlast : D (vertexPoint 0) = D' (vertexPoint 0) ∨ m ≠ m')
    (hU : ∃ s t, U (rectangleReading m h₀ s t) ≠ U (rectangleVertex h₀ (m + 1)))
    (hU' : ∃ s t, U' (rectangleReading m' h₀' s t) ≠ U' (rectangleVertex h₀' (m' + 1)))
    (hD : ∃ z z', D z ≠ D z') (hD' : ∃ z z', D' z ≠ D' z')
    (hdiff : ¬ (m = m' ∧ h₀ = h₀' ∧ U = U' ∧
      ∃ r : ℝ, ∀ s t, D (stripPointIn s t) = D' (stripPointIn s (t - r)))) :
    ∃ ε > 0, Disjoint (vertexEndSet ev ℓ m h₀ U D ε) (vertexEndSet ev ℓ m' h₀' U' D' ε) := by
  by_cases hh : h₀ = h₀'
  swap
  · refine ⟨|h₀ - h₀'| / 2, half_pos (abs_pos.2 (sub_ne_zero.2 hh)),
      disjoint_left.2 fun a ha ha' => ?_⟩
    linarith [abs_sub_le h₀ (ℓ a) h₀', abs_sub_comm h₀ (ℓ a), ha.1, ha'.1]
  subst hh
  have hDne : ∀ {D : C(Metric.closedBall (0 : ℂ) 1, X)}, (∃ z z', D z ≠ D z') → ∀ c,
      ∃ s t, D (stripPointIn s t) ≠ c :=
    fun hD c => GLUB.exists_stripCurve_ne (e := id) Function.injective_id hD c
  by_cases hm : m = m'
  swap
  · have hdense : DenseRange fun p : Icc (0 : ℝ) 1 × ℝ => stripPointIn p.1 p.2 :=
      Dense.mono (s₁ := range StripPath.stripPoint)
        (fun z ⟨q, hq⟩ => ⟨(q.2, q.1), by simpa [GLUB.stripPointIn] using hq⟩)
        StripPath.denseRange_stripPoint
    have htop : Tendsto (fun p : Icc (0 : ℝ) 1 × ℝ => stripPointIn p.1 p.2) (⊤ ×ˢ atTop)
        (𝓝 (vertexPoint 0)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨R, hR⟩ := (hasLimits_stripPointIn
        (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1))).atTop ε hε
      filter_upwards [prod_mem_prod univ_mem (Ici_mem_atTop R)] with p hp
      simpa using hR p.1 p.2 hp.2
    have hne : vertexTurn m h₀ (vertexPoint 0) ≠ vertexTurn m' h₀ (vertexPoint 0) := by
      rw [vertexTurn_I m hh₀ (by simp [vertexPoint]), vertexTurn_I m' hh₀ (by simp [vertexPoint])]
      exact fun e => hm (injective_rectangleVertex hh₀ e)
    obtain ⟨ε, hε, h⟩ := exists_forall_not_isNearVertex_readings (u := ev) (τ := ℓ) (τ₀ := h₀)
      (π := fun (s : Icc (0 : ℝ) 1) t => stripPointIn s t) (g := vertexTurn m) (g' := vertexTurn m')
      ((continuousOn_vertexTurn m).continuousAt (Ioi_mem_nhds hh₀))
      ((continuousOn_vertexTurn m').continuousAt (Ioi_mem_nhds hh₀))
      (Eventually.of_forall fun r => surjective_vertexTurn m r) htop hdense hne
      U (f₁' := fun s t => U' (rectangleReading m' h₀ s t))
      (f₂ := fun s t => D (stripPointIn s t)) (f₂' := fun s t => D' (stripPointIn s t))
      (hDne hD' _)
    exact ⟨ε, hε, disjoint_left.2 fun a ha ha' => h a ha.1 ⟨ha.2, ha'.2⟩⟩
  subst hm
  simp only [ne_eq, not_true_eq_false, or_false] at hfirst hlast
  have h₁' := hasLimits_rectangleReading U' m hh₀
  have h₂' := hasLimits_stripPointIn D'
  rw [hnode'] at h₂'
  rw [← hfirst] at h₁' hU'
  rw [← hlast] at h₂'
  have h₂ := hasLimits_stripPointIn D
  rw [hnode] at h₂
  obtain ⟨ε, hε, h⟩ := exists_forall_not_isNearVertex_pieces (hasLimits_rectangleReading U m hh₀)
    h₂ h₁' h₂' hU hU' (hDne hD _) (hDne hD' _)
    (fun s => continuous_line_reading (continuous_rectangleReading m h₀) U' s)
    (fun s => continuous_line_reading GLUB.continuous_stripPointIn D' s) (by
      by_cases hUU : ∃ s t, U (rectangleReading m h₀ s t) ≠ U' (rectangleReading m h₀ s t)
      · exact Or.inl hUU
      · push Not at hUU
        exact Or.inr fun hr => hdiff ⟨rfl, rfl, eq_of_forall_rectangleReading hUU, hr⟩)
  exact ⟨ε, hε, disjoint_left.2 fun a ha ha' =>
    h (fun s t => ev a (rectangleReading m (ℓ a) s t)) ⟨ha.2, ha'.2⟩⟩

/-- **Parity of the ends of rectangles.**  Let the space be a curve with finitely many
configurations of the three kinds, no two alike, that form ends and account for all sequences
without limit.  Then they are evenly many. -/
theorem natCast_card_rectangle_ends_eq_zero [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] (hA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source)
    (hpos : ∀ a, 0 < ℓ a) {ι κ κ' : Type*} [Finite ι] [Finite κ] [Finite κ'] {m : ι → Fin 4}
    {h₀ : ι → ℝ} (hh₀ : ∀ i, 0 < h₀ i) {U D : ι → C(Metric.closedBall (0 : ℂ) 1, X)}
    {V₁ V₂ : κ → C(Metric.closedBall (0 : ℂ) 1, X)}
    {W₁ W₂ : κ' → C(Metric.closedBall (0 : ℂ) 1, X)}
    (hnode : ∀ i, D i (vertexPoint 2) = U i (rectangleVertex (h₀ i) (m i)))
    (hfirst : ∀ i j, m i = m j →
      U i (rectangleVertex (h₀ i) (m i + 1)) = U j (rectangleVertex (h₀ j) (m j + 1)))
    (hlast : ∀ i j, m i = m j → D i (vertexPoint 0) = D j (vertexPoint 0))
    (hU : ∀ i, ∃ s t, U i (rectangleReading (m i) (h₀ i) s t) ≠
      U i (rectangleVertex (h₀ i) (m i + 1)))
    (hD : ∀ i, ∃ z z', D i z ≠ D i z')
    (hinj : ∀ i j, m i = m j → h₀ i = h₀ j → U i = U j →
      (∃ r : ℝ, ∀ s t, D i (stripPointIn s t) = D j (stripPointIn s (t - r))) → i = j)
    (hV : Function.Injective fun q => (V₁ q, V₂ q))
    (hW : Function.Injective fun q => (W₁ q, W₂ q))
    (hvertex : ∀ i, IsGluedEnd (vertexEndSet ev ℓ (m i) (h₀ i) (U i) (D i)))
    (hupper : ∀ q, IsGluedEnd (neckEndSet ev ℓ (V₁ q) (V₂ q)))
    (hlower : ∀ q, IsGluedEnd (lowerNeckEndSet ev ℓ (W₁ q) (W₂ q)))
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      (∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ vertexEndSet ev ℓ (m i) (h₀ i) (U i) (D i) ε) ∨
      (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ neckEndSet ev ℓ (V₁ q) (V₂ q) ε) ∨
      ∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ lowerNeckEndSet ev ℓ (W₁ q) (W₂ q) ε) :
    (Nat.card ι : ZMod 2) + Nat.card κ + Nat.card κ' = 0 := by
  rw [← Nat.cast_add, ← Nat.card_sum, ← Nat.cast_add, ← Nat.card_sum]
  let N : (ι ⊕ κ) ⊕ κ' → ℝ → Set A := Sum.elim
    (Sum.elim (fun i => vertexEndSet ev ℓ (m i) (h₀ i) (U i) (D i))
      fun q => neckEndSet ev ℓ (V₁ q) (V₂ q))
    fun q => lowerNeckEndSet ev ℓ (W₁ q) (W₂ q)
  have hN : ∀ c, IsGluedEnd (N c) := fun c => by
    rcases c with (i | q) | q
    exacts [hvertex i, hupper q, hlower q]
  -- two kinds live at different heights
  have happart : ∀ {N₁ N₂ : ℝ → Set A}, IsGluedEnd N₁ → IsGluedEnd N₂ →
      (∃ ε₁ > 0, ∃ ε₂ > 0, Disjoint (N₁ ε₁) (N₂ ε₂)) → ∃ ε > 0, Disjoint (N₁ ε) (N₂ ε) := by
    rintro N₁ N₂ h₁ h₂ ⟨ε₁, hε₁, ε₂, hε₂, hd⟩
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, hd.mono (h₁.mono (lt_min hε₁ hε₂) (min_le_left _ _))
      (h₂.mono (lt_min hε₁ hε₂) (min_le_right _ _))⟩
  have hvu : ∀ i q, ∃ ε₁ > 0, ∃ ε₂ > 0,
      Disjoint (N (.inl (.inl i)) ε₁) (N (.inl (.inr q)) ε₂) := fun i q => by
    obtain ⟨ε, hε, h⟩ := exists_forall_lt_of_mem_neckEndSet (ev := ev) (ℓ := ℓ) (U₁ := V₁ q)
      (U₂ := V₂ q) (h₀ i + 1)
    exact ⟨1, one_pos, ε, hε, disjoint_left.2 fun a ha ha' => by
      linarith [(abs_lt.1 ha.1).2, h a ha']⟩
  have hvl : ∀ i q, ∃ ε₁ > 0, ∃ ε₂ > 0,
      Disjoint (N (.inl (.inl i)) ε₁) (N (.inr q) ε₂) := fun i q => by
    obtain ⟨ε, hε, h⟩ := exists_forall_lt_of_mem_lowerNeckEndSet (ev := ev) hpos (U₁ := W₁ q)
      (U₂ := W₂ q) (half_pos (hh₀ i))
    exact ⟨h₀ i / 2, half_pos (hh₀ i), ε, hε, disjoint_left.2 fun a ha ha' => by
      linarith [(abs_lt.1 ha.1).1, h a ha']⟩
  have hul : ∀ q q', ∃ ε₁ > 0, ∃ ε₂ > 0,
      Disjoint (N (.inl (.inr q)) ε₁) (N (.inr q') ε₂) := fun q q' => by
    obtain ⟨ε, hε, h⟩ := exists_forall_lt_of_mem_neckEndSet (ev := ev) (ℓ := ℓ) (U₁ := V₁ q)
      (U₂ := V₂ q) 1
    obtain ⟨ε', hε', h'⟩ := exists_forall_lt_of_mem_lowerNeckEndSet (ev := ev) hpos (U₁ := W₁ q')
      (U₂ := W₂ q') one_pos
    exact ⟨ε, hε, ε', hε', disjoint_left.2 fun a ha ha' => (h a ha).not_gt (h' a ha')⟩
  have hswap : ∀ {S T : ℝ → Set A}, (∃ ε₁ > 0, ∃ ε₂ > 0, Disjoint (S ε₁) (T ε₂)) →
      ∃ ε₁ > 0, ∃ ε₂ > 0, Disjoint (T ε₁) (S ε₂) :=
    fun ⟨a, ha, b, hb, hd⟩ => ⟨b, hb, a, ha, hd.symm⟩
  refine natCast_card_eq_zero_of_ends hA hN (fun c c' hne => ?_) fun w => ?_
  · rcases c with (i | q) | q <;> rcases c' with (i' | q') | q'
    · refine exists_disjoint_vertexEndSet (hh₀ i) (hnode i) (hnode i') ?_ ?_ (hU i) (hU i')
        (hD i) (hD i') fun h => hne (congrArg (Sum.inl ∘ Sum.inl)
          (hinj i i' h.1 h.2.1 h.2.2.1 h.2.2.2))
      · by_cases hm : m i = m i'
        exacts [Or.inl (hfirst i i' hm), Or.inr hm]
      · by_cases hm : m i = m i'
        exacts [Or.inl (hlast i i' hm), Or.inr hm]
    · exact happart (hN _) (hN _) (hvu i q')
    · exact happart (hN _) (hN _) (hvl i q')
    · exact happart (hN _) (hN _) (hswap (hvu i' q))
    · refine exists_disjoint_neckEndSet ?_
      by_contra h
      push Not at h
      exact hne (congrArg (Sum.inl ∘ Sum.inr) (hV (Prod.ext h.1 h.2)))
    · exact happart (hN _) (hN _) (hul q q')
    · exact happart (hN _) (hN _) (hswap (hvl i' q))
    · exact happart (hN _) (hN _) (hswap (hul q' q))
    · refine exists_disjoint_neckEndSet ?_
      by_contra h
      push Not at h
      exact hne (congrArg Sum.inr (hW (Prod.ext h.1 h.2)))
  · rcases hbreak w with h | ⟨i, h⟩ | ⟨q, h⟩ | ⟨q, h⟩
    exacts [Or.inl h, Or.inr ⟨.inl (.inl i), h⟩, Or.inr ⟨.inl (.inr q), h⟩, Or.inr ⟨.inr q, h⟩]

end FloerAnalysis
