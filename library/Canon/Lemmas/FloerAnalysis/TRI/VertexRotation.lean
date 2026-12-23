/-
Configurations at the incoming vertices, rotated to the top.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleClose
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Rotating a configuration to the top vertex

The automorphism of the disc that permutes the vertices carries a triangle with a disc at `-1`,
applied twice one with a disc at `-i`, to a triangle with the half turn of that disc at the top.
The spliced classes correspond, since a spliced model read at its vertex is close to the triangle
followed by the turned disc; so gluing at the top gives gluing at the other two vertices.

## Main results

* `FloerAnalysis.eventually_isNearVertex_splicedEnd`: spliced models are near the configuration.
* `FloerAnalysis.rotateClass_spliceSecond`, `FloerAnalysis.rotateClass_rotateClass_spliceFirst`:
  the classes at the top.
* `FloerAnalysis.IsVertexGluable.transport`: gluing read in other coordinates.
-/

open Complex Set Filter Topology HeegaardFloer
open FloerAnalysis.CornerBreaking

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X]

/-- **Spliced models are near the configuration.**  Maps that splice ever deeper into an incoming
end of `U`, turned by `r`, the disc `D` moved on by twice the depth are, in coordinates `π` at the
vertex of this end, near `U` followed by `D`. -/
theorem eventually_isNearVertex_splicedEnd {ρ r : Circle} (hρ : (ρ : ℂ) * r = 1)
    {U D : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hnode : D (endVertex 1 1 (Or.inl rfl)) = U (endVertex r (-1) (Or.inr rfl)))
    {M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
    (hM : ∀ n : ℕ, IsSplicedEnd r (-1) U (endSlice 1 (-1) D) (M n) (n + 1) (2 * (n + 1)))
    {π : Icc (0 : ℝ) 1 → ℝ → Metric.closedBall (0 : ℂ) 1}
    {η : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {c T₀ : ℝ}
    (hη : ∀ ε > 0, ∃ T, ∀ s t, T ≤ t →
      dist (η (s, t)).1 (φ s) ≤ ε ∧ |(η (s, t)).2 - (t + c)| ≤ ε)
    (hπ : ∀ s t, T₀ ≤ t → π s t = endPoint r (-1) (η (s, t)))
    (havoid : ∀ T, ∃ W ∈ 𝓝 (endVertex r (-1) (Or.inr rfl)), ∀ s t, t ≤ T → π s t ∉ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearVertex (fun s t => U (π s t))
      (fun s t => D (GLUB.stripPointIn (φ s) (-t))) ε fun s t => M n (π s t) := by
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  set g := ContinuousMap.const (Icc (0 : ℝ) 1) (U (endVertex r (-1) hm)) with hg
  have hU : Tendsto (endSlice r (-1) U) atTop (𝓝 g) := tendsto_endSlice r hm U
  have hbot : Tendsto (endSlice 1 (-1) D) atBot (𝓝 g) := by
    have h := (tendsto_endSlice (1 : Circle) (σ := 1) (Or.inl rfl) D).comp tendsto_neg_atBot_atTop
    rw [hnode] at h
    refine h.congr fun t => ?_
    simp [endSlice_neg]
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  -- before the splice the models are the map `U`
  have hbefore : ∀ (n : ℕ) (t : ℝ), t ≤ n → endSlice r (-1) (M n) t = endSlice r (-1) U t :=
    fun n t ht => ContinuousMap.ext fun s => by
    refine (hM n).outside (endPoint r (-1) (s, t)) (fun h => ?_) ?_
    · have h' := congrArg ((ρ : ℂ) * ·) h
      simp only [(discHeight_endPoint hρ _ s t).1, ← mul_assoc, hρ, one_mul] at h'
      exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero (by simpa using s.2.1)
        (by simpa using s.2.2)) (h'.trans (by simp))
    · rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩
      have h := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => discHeight ((ρ : ℂ) * (z : ℂ))) he
      simp only [(discHeight_endPoint hρ _ _ _).2] at h
      nlinarith [strictMono_tanh.injective h, Real.pi_pos, show (n : ℝ) + 1 - 1 < t' from ht']
  have hoff : ConvergesOff M (fun _ => U) {endVertex r (-1) hm} := fun O hO δ hδ => by
    rw [nhdsSet_singleton] at hO
    obtain ⟨T, hT⟩ := exists_endPoint_mem r hm hO
    filter_upwards [hd.eventually_ge_atTop (T + 1)] with n hn z hz
    have he : M n z = U z := by
      refine (hM n).outside z (fun h => hz ?_) ?_
      · rw [show z = endVertex r (-1) hm from Subtype.ext h]
        exact mem_of_mem_nhds hO
      · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        exact hz (hT s t (by linarith [show (n : ℝ) + 1 - 1 < t from ht]))
    rw [he, dist_self]
    exact hδ.le
  have hbreak : IsSingleBreak (fun n => endSlice r (-1) (M n)) (fun _ => 0)
      (fun n : ℕ => 2 * ((n : ℝ) + 1)) (endSlice 1 (-1) D) g
      (ContinuousMap.const _ (D (endVertex 1 (-1) hm))) := by
    refine ⟨?_, hbot, tendsto_endSlice 1 hm D, fun L δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_⟩
    · simpa using hd.const_mul_atTop two_pos
    · filter_upwards [hd.eventually_ge_atTop (L + 1)] with n hn t ht
      rw [(hM n).far _ (by linarith [ht.1]), add_sub_cancel_left, dist_self]
      exact hδ.le
    · obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hU δ hδ)
      obtain ⟨B, hB⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hbot δ hδ)
      refine ⟨max A (-B), ?_⟩
      filter_upwards [hd.eventually_ge_atTop (max A (-B) + 1)] with n hn t ht₁ ht₂
      have h₁ := le_max_left A (-B)
      have h₂ := le_max_right A (-B)
      rcases le_or_gt t n with h | h
      · rw [hbefore n t h]
        exact (hA t (by linarith)).le
      rcases le_or_gt t ((n : ℝ) + 2) with h' | h'
      · exact (hM n).middle g δ (fun u hu => (hA u (by linarith)).le)
          (fun u hu => (hB u (by linarith)).le) t ⟨by linarith, by linarith⟩
      · rw [(hM n).far t (by linarith)]
        exact (hB _ (by linarith)).le
    · obtain ⟨A, hA⟩ :=
        eventually_atTop.1 (Metric.tendsto_nhds.1 (tendsto_endSlice (1 : Circle) hm D) δ hδ)
      refine ⟨max A 0, Eventually.of_forall fun n t ht => ?_⟩
      have h₁ := le_max_left A 0
      have h₂ := le_max_right A 0
      rw [(hM n).far t (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      exact (hA _ (by linarith)).le
  have h := eventually_isNearVertex hm hη hπ havoid hoff (continuous_endSlice 1 (-1) D) hbreak 0 hε
  simpa [endSlice_one_eq_stripPointIn] using h

variable [CompactSpace X] {Ta Tb Tc : Set X} {N : Set (X × X)}

/-- A triangle with arbitrarily late splices near it has the spliced class: the conclusion of
`exists_triangleClass_eq_spliceThird` for a sequence of models. -/
theorem exists_triangleClass_eq_spliceThird_of_isNearVertex
    (hN : CloseMaps.JoinsCloseMaps ![Ta, Tb, Tc] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    {x y v z : X} {U D : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hU : IsWhitneyTriangle Ta Tb Tc x y v U) (hD : IsWhitneyDisk Ta Tc v z D)
    {M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
    (hM : ∀ n, IsWhitneyTriangle Ta Tb Tc x y z (M n))
    (hnear : ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (GLUB.stripPointIn s t))
      (fun s t => D (GLUB.stripPointIn s t)) ε fun s t => M n (GLUB.stripPointIn s t)) :
    ∃ n, (Quot.mk _ ⟨M n, hM n⟩ : TriangleClass Ta Tb Tc x y z) =
      spliceThird (Quot.mk _ ⟨U, hU⟩) (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨ε, hε, T₀, hT₀⟩ := exists_triangleClass_eq_spliceThird hN hopen hdiag hU hD
  set ε' := min ε (2 * |T₀| + 1)⁻¹ with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  obtain ⟨n, b, δ, hδ, hb, hd⟩ := (hnear ε' hε'0).exists
  have hinv : 2 * |T₀| + 1 ≤ ε'⁻¹ :=
    (inv_inv _).symm.trans_le (inv_anti₀ hε'0 (min_le_right _ _))
  refine ⟨n, hT₀ (b / 2) (by linarith [le_abs_self T₀]) (M n) (hM n) fun s t _ => ?_⟩
  rw [mul_div_cancel₀ b two_ne_zero]
  exact (hd s t).trans (hδ.le.trans (min_le_left _ _))

variable {x y y' v x' : X}

/-- **The class at `-1`, rotated**: a class spliced at the second vertex is, rotated, the rotated
class spliced with the turned disc at the third. -/
theorem rotateClass_spliceSecond (hN : CloseMaps.JoinsCloseMaps ![Tc, Ta, Tb] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (d : WhitneyClass Tb Tc y y')
    (c : TriangleClass Ta Tb Tc x y' v) :
    rotateClass (spliceSecond d c) = spliceThird (rotateClass c) (Duality.classMap d) := by
  induction c using Quot.ind with | mk U => ?_
  induction d using Quot.ind with | mk D => ?_
  obtain ⟨U, hU⟩ := U
  obtain ⟨D, hD⟩ := D
  have hρ : (circleI : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
  have hspl := fun n : ℕ => exists_isIncomingNeck_isSplicedEnd (X := X) hρ
    (d := (n : ℝ) + 1) (by simp) (2 * ((n : ℝ) + 1))
  choose α f g h _ _ hs using hspl
  have hn := fun n => (h n).fits_second.eq_node (boundaryIn_discBoundary.2 hD)
    (boundaryIn_triangleBoundary.2 hU)
  set M := fun n => ((h n).pinch circleI circleNegI).splice D U (hn n)
  have hMt : ∀ n, IsWhitneyTriangle Ta Tb Tc x y v (M n) := fun n =>
    (h n).isWhitneyTriangle_second hD hU (hn n)
  have hnode : D (endVertex 1 1 (Or.inl rfl)) = U (endVertex circleNegI (-1) (Or.inr rfl)) :=
    (hD.2.1 _ (by simp [endVertex])).trans
      (hU.2.1 _ (by simp [endVertex, circleNegI])).symm
  have hv : endVertex circleNegI (-1) (Or.inr rfl) = vertexPoint 1 :=
    Subtype.ext (by simp [endVertex, vertexPoint, circleNegI])
  obtain ⟨η, T₀, hη, hπ⟩ := exists_vertexCoordinate_side
  obtain ⟨n, he⟩ := exists_triangleClass_eq_spliceThird_of_isNearVertex hN hopen hdiag
    hU.rotate (Duality.isWhitneyDisk_halfTurn hD) (M := fun n => rotateTriangle (M n))
    (fun n => (hMt n).rotate) fun ε hε => by
      have := eventually_isNearVertex_splicedEnd hρ hnode (fun n => hs n D U (hn n)) hη hπ
        (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 1 T) hε
      filter_upwards [this] with n hn
      simp only [halfTurn_stripPointIn]
      exact hn
  refine Eq.trans ?_ he
  exact congrArg rotateClass (spliceSecond_eq (h n) hD hU (hn n))

/-- **The class at `-i`, rotated twice**: a class spliced at the first vertex is, rotated twice,
the rotated class spliced with the turned disc at the third. -/
theorem rotateClass_rotateClass_spliceFirst (hN : CloseMaps.JoinsCloseMaps ![Tb, Tc, Ta] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (d : WhitneyClass Ta Tb x x')
    (c : TriangleClass Ta Tb Tc x' y v) :
    rotateClass (rotateClass (spliceFirst d c)) =
      spliceThird (rotateClass (rotateClass c)) (Duality.classMap d) := by
  induction c using Quot.ind with | mk U => ?_
  induction d using Quot.ind with | mk D => ?_
  obtain ⟨U, hU⟩ := U
  obtain ⟨D, hD⟩ := D
  have hρ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  have hspl := fun n : ℕ => exists_isIncomingNeck_isSplicedEnd (X := X) hρ
    (d := (n : ℝ) + 1) (by simp) (2 * ((n : ℝ) + 1))
  choose α f g h _ _ hs using hspl
  have hn := fun n => (h n).fits_first.eq_node (boundaryIn_discBoundary.2 hD)
    (boundaryIn_triangleBoundary.2 hU)
  set M := fun n => ((h n).pinch 1 1).splice D U (hn n)
  have hMt : ∀ n, IsWhitneyTriangle Ta Tb Tc x y v (M n) := fun n =>
    (h n).isWhitneyTriangle_first hD hU (hn n)
  have hnode : D (endVertex 1 1 (Or.inl rfl)) = U (endVertex 1 (-1) (Or.inr rfl)) :=
    (hD.2.1 _ (by simp [endVertex])).trans (hU.1 _ (by simp [endVertex])).symm
  have hv : endVertex 1 (-1) (Or.inr rfl) = vertexPoint 2 :=
    Subtype.ext (by simp [endVertex, vertexPoint])
  obtain ⟨η, T₀, hη, hπ⟩ := exists_vertexCoordinate_bottom
  obtain ⟨n, he⟩ := exists_triangleClass_eq_spliceThird_of_isNearVertex hN hopen hdiag
    hU.rotate.rotate (Duality.isWhitneyDisk_halfTurn hD)
    (M := fun n => rotateTriangle (rotateTriangle (M n)))
    (fun n => (hMt n).rotate.rotate) fun ε hε => by
      have := eventually_isNearVertex_splicedEnd hρ hnode (fun n => hs n D U (hn n)) hη hπ
        (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 2 T) hε
      filter_upwards [this] with n hn
      simp only [halfTurn_stripPointIn]
      exact hn
  refine Eq.trans ?_ he
  exact congrArg (fun k => rotateClass (rotateClass k)) (spliceFirst_eq (h n) hD hU (hn n))

omit [CompactSpace X] in
/-- **Gluing in other coordinates.**  A configuration can be glued at the vertex `k` when, read at
the vertex `k'` in a homeomorphic space of maps, it can be glued there. -/
theorem IsVertexGluable.transport {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} {ev' : B → C(Metric.closedBall (0 : ℂ) 1, X)}
    (e : A ≃ₜ B) {k k' : Fin 3} {U U' D : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hev : ∀ a s t, ev' (e a) (vertexReading k' s t) = ev a (vertexReading k s t))
    (hU : ∀ s t, U' (vertexReading k' s t) = U (vertexReading k s t))
    (h : IsVertexGluable ev' k' U' D) : IsVertexGluable ev k U D := by
  obtain ⟨Φ, hΦ, hex, huniq⟩ := h
  simp only [hU] at hΦ hex huniq
  refine ⟨fun a => Φ (e a), ⟨?_, fun a a' c h => hΦ.shift _ _ c (by simpa only [hev] using h), ?_⟩,
    fun ε hε => ?_, ?_⟩
  · exact hΦ.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  · obtain ⟨δ, hδ, hη⟩ := hΦ.exists_unique
    refine ⟨δ, hδ, fun η hη' => ?_⟩
    obtain ⟨ε, hε, hu⟩ := hη η hη'
    exact ⟨ε, hε, fun a p q hs => hu (e a) p q (by simpa only [hev] using hs)⟩
  · obtain ⟨T₀, hT₀⟩ := hex ε hε
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨b, hb, hb₀⟩ := hT₀ T hT
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨a, by simpa only [hev] using hb, hb₀⟩
  · obtain ⟨ε, hε, T₀, hT₀⟩ := huniq
    refine ⟨ε, hε, T₀, fun T hT a a' h₁ h₂ h₃ h₄ => e.injective
      (hT₀ T hT (e a) (e a') ?_ h₂ ?_ h₄)⟩ <;> simpa only [hev]

end FloerAnalysis
