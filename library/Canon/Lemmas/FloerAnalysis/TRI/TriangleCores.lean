/-
Limits of maps that solve the equation of a triangle on compact pieces of it.
-/
import Canon.Lemmas.FloerAnalysis.TRI.MovingEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleLimit

/-!
# Limits on the cores of a triangle

When a polygon degenerates, each of its parts is a sequence of maps of the disc that on the
cores of the triangle, compact regions that exhaust the disc off its three vertices, solve the
equation of a triangle from some index on, though near a vertex they need not.  A subsequence
converges on compact sets off the vertices to a holomorphic triangle, once limits are known to
converge at the three ends (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.upperCore`, `FloerAnalysis.lowerCore`: the cores in the coordinate of the strip.

## Main results

* `FloerAnalysis.exists_subseq_triangle_of_cores`: the limit triangle.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The points of the upper domain with `|t| < b`, `1 / b` away from the puncture. -/
def upperCore (b : ℝ) : Set (ℝ × ℝ) :=
  {p | (b⁻¹ < p.1 ∨ b⁻¹ < p.2) ∧ -b < p.2 ∧ p.2 < b}

/-- The points of the lower domain with `|t| < b`, `1 / b` away from the puncture. -/
def lowerCore (b : ℝ) : Set (ℝ × ℝ) :=
  {p | (b⁻¹ < p.1 ∨ p.2 < -b⁻¹) ∧ -b < p.2 ∧ p.2 < b}

/-- The cores are open. -/
theorem isOpen_cores (b : ℝ) : IsOpen (upperCore b) ∧ IsOpen (lowerCore b) :=
  ⟨((isOpen_lt continuous_const continuous_fst).union
      (isOpen_lt continuous_const continuous_snd)).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)),
    ((isOpen_lt continuous_const continuous_fst).union
      (isOpen_lt continuous_snd continuous_const)).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))⟩

/-- The cores lie in the domains. -/
theorem cores_subset {b : ℝ} (hb : 0 < b) :
    upperCore b ⊆ upperDomain ∧ lowerCore b ⊆ lowerDomain := by
  have h := inv_pos.2 hb
  exact ⟨fun p hp => hp.1.imp h.trans h.trans,
    fun p hp => hp.1.imp h.trans fun h' => h'.trans (neg_neg_of_pos h)⟩

/-- The cores exhaust the domains. -/
theorem exists_mem_core {p : ℝ × ℝ} :
    (p ∈ upperDomain → ∃ b, 2 ≤ b ∧ p ∈ upperCore b) ∧
      (p ∈ lowerDomain → ∃ b, 2 ≤ b ∧ p ∈ lowerCore b) := by
  have key : ∀ x : ℝ, 0 < x → ∀ c : ℝ, ∃ b, 2 ≤ b ∧ b⁻¹ < x ∧ -b < c ∧ c < b := by
    intro x hx c
    have := inv_pos.2 hx
    refine ⟨2 + x⁻¹ + |c|, by linarith [abs_nonneg c], ?_, ?_, ?_⟩
    · calc (2 + x⁻¹ + |c|)⁻¹ < x⁻¹⁻¹ :=
            inv_strictAnti₀ this (by linarith [abs_nonneg c])
        _ = x := inv_inv x
    · linarith [neg_abs_le c]
    · linarith [le_abs_self c]
  constructor <;> rintro (h | h)
  · obtain ⟨b, hb, h1, h2⟩ := key _ h p.2
    exact ⟨b, hb, Or.inl h1, h2⟩
  · obtain ⟨b, hb, h1, h2⟩ := key _ h p.2
    exact ⟨b, hb, Or.inr h1, h2⟩
  · obtain ⟨b, hb, h1, h2⟩ := key _ h p.2
    exact ⟨b, hb, Or.inl h1, h2⟩
  · obtain ⟨b, hb, h1, h2⟩ := key _ (neg_pos.2 h) p.2
    exact ⟨b, hb, Or.inr (by linarith), h2⟩

/-- The parts of the cores in the open strip are connected and the cores meet the edge `s = 1`. -/
theorem isPreconnected_cores {b : ℝ} (hb : 2 ≤ b) :
    IsPreconnected (upperCore b ∩ Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      IsPreconnected (lowerCore b ∩ Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      ((1, 0) : ℝ × ℝ) ∈ upperCore b ∧ ((1, 0) : ℝ × ℝ) ∈ lowerCore b := by
  have h0 : 0 < b⁻¹ := inv_pos.2 (by linarith)
  have h1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hbox : ∀ {l r : ℝ} (I' : Set ℝ), Convex ℝ I' →
      IsPreconnected (Ioo l r ×ˢ I' : Set (ℝ × ℝ)) := fun I' hI =>
    ((convex_Ioo _ _).prod hI).isPreconnected
  have hmid : ((b⁻¹ + 1) / 2) ∈ Ioo b⁻¹ 1 := ⟨by linarith, by linarith⟩
  have hmid' : ((b⁻¹ + 1) / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hmid.2⟩
  refine ⟨?_, ?_, ⟨Or.inl h1, ?_, ?_⟩, ⟨Or.inl h1, ?_, ?_⟩⟩
  · rw [show upperCore b ∩ Ioo (0 : ℝ) 1 ×ˢ univ =
        Ioo b⁻¹ 1 ×ˢ Ioo (-b) b ∪ Ioo (0 : ℝ) 1 ×ˢ Ioo b⁻¹ b by
      ext ⟨s, t⟩
      simp only [upperCore, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_union, mem_Ioo, mem_univ,
        and_true]
      constructor
      · rintro ⟨⟨h | h, h2, h3⟩, hs⟩
        exacts [Or.inl ⟨⟨h, hs.2⟩, h2, h3⟩, Or.inr ⟨hs, h, h3⟩]
      · rintro (⟨⟨h, hs⟩, h2⟩ | ⟨hs, h, h3⟩)
        exacts [⟨⟨Or.inl h, h2⟩, h0.trans h, hs⟩, ⟨⟨Or.inr h, by linarith, h3⟩, hs⟩]]
    refine (hbox _ (convex_Ioo _ _)).union ((b⁻¹ + 1) / 2, b / 2 + b⁻¹ / 2) ⟨hmid, ?_⟩
      ⟨hmid', ?_⟩ (hbox _ (convex_Ioo _ _)) <;> constructor <;> linarith
  · rw [show lowerCore b ∩ Ioo (0 : ℝ) 1 ×ˢ univ =
        Ioo b⁻¹ 1 ×ˢ Ioo (-b) b ∪ Ioo (0 : ℝ) 1 ×ˢ Ioo (-b) (-b⁻¹) by
      ext ⟨s, t⟩
      simp only [lowerCore, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_union, mem_Ioo, mem_univ,
        and_true]
      constructor
      · rintro ⟨⟨h | h, h2, h3⟩, hs⟩
        exacts [Or.inl ⟨⟨h, hs.2⟩, h2, h3⟩, Or.inr ⟨hs, h2, h⟩]
      · rintro (⟨⟨h, hs⟩, h2⟩ | ⟨hs, h, h3⟩)
        exacts [⟨⟨Or.inl h, h2⟩, h0.trans h, hs⟩, ⟨⟨Or.inr h3, h, by linarith⟩, hs⟩]]
    refine (hbox _ (convex_Ioo _ _)).union ((b⁻¹ + 1) / 2, -(b / 2 + b⁻¹ / 2)) ⟨hmid, ?_⟩
      ⟨hmid', ?_⟩ (hbox _ (convex_Ioo _ _)) <;> constructor <;> linarith
  all_goals (dsimp only; linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Tα Tβ Tγ : Set X} {e : X → W}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {g : ℕ → C(closedBall (0 : ℂ) 1, X)}

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- A map that solves an equation on a neighbourhood of each point of an open set solves it
there. -/
theorem isStripSolution_of_forall {T₀ T₁ : Set X}
    {J₀ : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {v : ℝ × ℝ → X}
    (h : ∀ p ∈ D, ∃ D', p ∈ D' ∧ IsStripSolution T₀ T₁ J₀ D' v) :
    IsStripSolution T₀ T₁ J₀ D v where
  isOpen := hD
  contMDiffOn p hp := by
    obtain ⟨D', hpD, hs⟩ := h p hp.1
    exact (hs.contMDiffOn p ⟨hpD, hp.2⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (hs.isOpen.mem_nhds hpD))
        (mem_of_superset self_mem_nhdsWithin fun q hq => hq.2))
  equation p hp := by
    obtain ⟨D', hpD, hs⟩ := h p hp.1
    exact hs.equation p ⟨hpD, hp.2⟩
  edge_zero t ht := by
    obtain ⟨D', hpD, hs⟩ := h _ ht
    exact hs.edge_zero t hpD
  edge_one t ht := by
    obtain ⟨D', hpD, hs⟩ := h _ ht
    exact hs.edge_one t hpD

/-- **The limit of maps that solve the equation of a triangle on its cores.**  Maps whose
restrictions to the cores are bounded pieces for `J` from some index on, and whose pointwise
limits off the vertices converge at the three ends, have a subsequence that converges on compact
sets off the vertices to a holomorphic triangle of `J`. -/
theorem exists_subseq_triangle_of_cores
    (hup : ∀ b ≥ (2 : ℝ), ∃ N, IsBoundedPiece Tγ Tα e (upperCore b)
      (fun _ p => J (discChart 1 (p.1 + p.2 * I))) (fun p => J (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (g (n + N))))
    (hlow : ∀ b ≥ (2 : ℝ), ∃ N, IsBoundedPiece Tβ Tα e (lowerCore b)
      (fun _ p => J (discChart 1 (p.1 + p.2 * I))) (fun p => J (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (g (n + N))))
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p), J z p (J z p w) = -w)
    (hend₁ : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℂ → X,
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
        Tendsto (fun n => g (φ n) z) atTop (𝓝 (f z))) →
      ∃ q ∈ Tβ ∩ Tα, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
        dist (e (cornerForm 1 f z)) (e q) < ε)
    (hend₂ : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℂ → X,
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
        Tendsto (fun n => g (φ n) z) atTop (𝓝 (f z))) →
      ∃ q ∈ Tγ ∩ Tβ, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
        dist (e (cornerForm (circleNegI : ℂ) f z)) (e q) < ε)
    (hend₃ : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℂ → X,
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
        Tendsto (fun n => g (φ n) z) atTop (𝓝 (f z))) →
      ∃ q ∈ Tγ ∩ Tα, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine 1 R,
        dist (e (cornerForm 1 f z)) (e q) < ε) :
    ∃ (φ : ℕ → ℕ) (U : C(closedBall (0 : ℂ) 1, X)) (x y v : X), StrictMono φ ∧
      x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tα ∩ Tγ ∧
      (∃ h : IsWhitneyTriangle Tα Tβ Tγ x y v U,
        U ∈ triangleModuli 𝓘(ℝ, E) J (Quot.mk _ ⟨U, h⟩ : TriangleClass Tα Tβ Tγ x y v)) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension U) (closedBall 0 1 \ triangleVertices) ∧
      ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {z | (z : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(g (φ n))) U atTop K := by
  classical
  obtain ⟨N₂, h₂⟩ := hup 2 le_rfl
  obtain ⟨N₁, h₁⟩ := hlow 2 le_rfl
  have hec : Continuous e := h₂.target.isClosedEmbedding.continuous
  have hinj : Function.Injective e := h₂.target.isClosedEmbedding.injective
  have hdown : ∀ ε > 0, ∃ δ > 0, ∀ p q, dist (e p) (e q) < δ → dist p q < ε :=
    fun ε hε => exists_dist_lt_of_dist_image_lt hec hinj hε
  set G : Set X := Tβ ∩ Tα ∪ Tγ ∩ Tβ ∪ Tγ ∩ Tα
  set V : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∈ triangleVertices} with hV
  have hVfin : V.Finite :=
    Finite.preimage Subtype.val_injective.injOn (by simp [triangleVertices])
  have hvert : ∀ {z : closedBall (0 : ℂ) 1}, z ∈ V ↔
      z = endVertex 1 (-1) (Or.inr rfl) ∨ z = endVertex circleNegI (-1) (Or.inr rfl) ∨
        z = endVertex 1 1 (Or.inl rfl) := fun {z} => by
    simp [hV, triangleVertices, endVertex, circleNegI, I_mul_I, Subtype.ext_iff]
  -- the coordinate of a point off the vertices lies in a core
  have hcore : ∀ z : closedBall (0 : ℂ) 1, z ∉ V →
      (z : ℂ) ∉ ({-I, I} : Set ℂ) ∧ ∃ b, 2 ≤ b ∧
        (((stripInv z).re, (stripInv z).im) ∈ upperCore b ∨
          ((stripInv z).re, (stripInv z).im) ∈ lowerCore b) := by
    intro z hz
    have hz' : (z : ℂ) ∉ triangleVertices := hz
    refine ⟨fun h => hz' (by rcases h with h | h <;> simp [triangleVertices, h]), ?_⟩
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hz'
    have hn := mem_closedBall_zero_iff.1 z.2
    have hre := re_stripInv_mem hn hz'.1 hz'.2.2
    have hne : ((stripInv z).re, (stripInv z).im) ∈ upperDomain ∨
        ((stripInv z).re, (stripInv z).im) ∈ lowerDomain := by
      by_contra h
      simp only [upperDomain, lowerDomain, mem_ofPred_eq, not_or, not_lt] at h
      have h0 : stripInv (z : ℂ) = 0 :=
        Complex.ext (le_antisymm h.1.1 hre.1) (le_antisymm h.1.2 h.2.2)
      apply hz'.2.1
      rw [← stripMap_stripInv_of_ne hn hz'.1 hz'.2.2, h0, stripMap_zero_eq]
    rcases hne with h | h
    · obtain ⟨b, hb, hm⟩ := exists_mem_core.1 h
      exact ⟨b, hb, Or.inl hm⟩
    · obtain ⟨b, hb, hm⟩ := exists_mem_core.2 h
      exact ⟨b, hb, Or.inr hm⟩
  -- equicontinuity
  have heq : ∀ z ∉ V, ∀ ε > (0 : ℝ), ∃ O ∈ 𝓝 z, ∀ᶠ n in atTop,
      ∀ y ∈ O, dist (g n z) (g n y) < ε := by
    intro z hz ε hε
    have key : ∀ {T₀ : Set X} {D : Set (ℝ × ℝ)} {N : ℕ},
        IsBoundedPiece T₀ Tα e D (fun _ p => J (discChart 1 (p.1 + p.2 * I)))
          (fun p => J (discChart 1 (p.1 + p.2 * I)))
          (fun n => cornerForm 1 (diskExtension (g (n + N)))) →
        ((stripInv z).re, (stripInv z).im) ∈ D →
        ∃ O ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ y ∈ O, dist (g n z) (g n y) < ε := by
      intro T₀ D N hp hzD
      obtain ⟨C, hC⟩ := hp.exists_bounds
      obtain ⟨O, hO, hOn⟩ := exists_nhds_dist_lt_of_gradient_bound hec hinj hp.isOpen
        (u := fun n => g (n + N))
        (fun n => ((hp.solution n).contDiffOn_embedding hp.target.contMDiff).differentiableOn
          (by simp) |>.mono fun q hq => ⟨hq.2, hq.1⟩)
        (fun r hr => exists_gradient_bound_away hC hr) (hcore z hz).1 hzD hε
      refine ⟨O, hO, (eventually_ge_atTop N).mono fun n hn => ?_⟩
      simpa [Nat.sub_add_cancel hn] using hOn (n - N)
    obtain ⟨-, b, hb, h | h⟩ := hcore z hz
    exacts [key (hup b hb).choose_spec h, key (hlow b hb).choose_spec h]
  -- limits extend to the vertices
  have hext : ∀ (φ : ℕ → ℕ) (f : closedBall (0 : ℂ) 1 → X), StrictMono φ → ContinuousOn f Vᶜ →
      TendstoLocallyUniformlyOn (fun n => ⇑(g (φ n))) f atTop Vᶜ →
      ∀ z ∈ V, ∃ y ∈ G, Tendsto f (𝓝[≠] z) (𝓝 y) := by
    intro φ f hφ _ hloc z hz
    set F : ℂ → X := fun w => if hw : w ∈ closedBall (0 : ℂ) 1 then f ⟨w, hw⟩ else f ⟨0, by simp⟩
    have hF : ∀ w : closedBall (0 : ℂ) 1, F w = f w := fun w => dif_pos w.2
    have hlim : ∀ w : closedBall (0 : ℂ) 1, (w : ℂ) ∉ triangleVertices →
        Tendsto (fun n => g (φ n) w) atTop (𝓝 (F w)) := fun w hw => by
      rw [hF]
      exact hloc.tendsto_at hw
    rcases hvert.1 hz with rfl | rfl | rfl
    · obtain ⟨q, hq, hl⟩ := hend₁ φ hφ F hlim
      exact ⟨q, Or.inl (Or.inl hq), tendsto_vertex_of_end 1 _ hF hdown
        (by simpa only [Circle.coe_one] using hl)⟩
    · obtain ⟨q, hq, hl⟩ := hend₂ φ hφ F hlim
      exact ⟨q, Or.inl (Or.inr hq), tendsto_vertex_of_end circleNegI _ hF hdown hl⟩
    · obtain ⟨q, hq, hl⟩ := hend₃ φ hφ F hlim
      exact ⟨q, Or.inr hq, tendsto_vertex_of_end 1 _ hF hdown
        (by simpa only [Circle.coe_one] using hl)⟩
  obtain ⟨φ, U, hφ, hloc, -, -⟩ := exists_subseq_moving_ends (κ := Fin 0) hVfin
    (Φ := fun _ k => k.elim0) (Φlim := fun k => k.elim0) (p := fun _ k => k.elim0)
    (plim := fun k => k.elim0) (val := fun k => k.elim0) (Line := fun k => k.elim0)
    (E := fun k => k.elim0) (fun _ k => k.elim0) heq hext (fun k => k.elim0) (fun k => k.elim0)
    (fun _ k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) one_pos (C := 0) (ε := 1)
    (κ₀ := 1) fun k => k.elim0
  have hlimU : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
      Tendsto (fun n => g (φ n) z) atTop (𝓝 (diskExtension U (z : ℂ))) := fun z hz => by
    rw [diskExtension, dif_pos z.2]
    exact (hloc {z} isCompact_singleton (disjoint_singleton_left.2 hz)).tendsto_at rfl
  obtain ⟨x, hx, hendx⟩ := hend₁ φ hφ _ hlimU
  obtain ⟨y, hy, hendy⟩ := hend₂ φ hφ _ hlimU
  obtain ⟨v, hv, hendv⟩ := hend₃ φ hφ _ hlimU
  have hUx : U (endVertex 1 (-1) (Or.inr rfl)) = x :=
    eq_of_end 1 _ U hec hinj (by simpa only [Circle.coe_one] using hendx)
  have hUy : U (endVertex circleNegI (-1) (Or.inr rfl)) = y :=
    eq_of_end circleNegI _ U hec hinj hendy
  have hUv : U (endVertex 1 1 (Or.inl rfl)) = v :=
    eq_of_end 1 _ U hec hinj (by simpa only [Circle.coe_one] using hendv)
  -- the limit solves the equation on the domains
  have hsol : ∀ {T₀ : Set X} {D : Set (ℝ × ℝ)} {N : ℕ}, (∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        discChart 1 (p.1 + p.2 * I) ∉ triangleVertices) →
      IsBoundedPiece T₀ Tα e D (fun _ p => J (discChart 1 (p.1 + p.2 * I)))
        (fun p => J (discChart 1 (p.1 + p.2 * I)))
        (fun n => cornerForm 1 (diskExtension (g (n + N)))) →
      IsStripSolution T₀ Tα (fun p => J (discChart 1 (p.1 + p.2 * I))) D
        (cornerForm 1 (diskExtension U)) := by
    intro T₀ D N hav hp
    refine hp.isStripSolution_limit (φ := fun n => φ n - N)
      ((tendsto_sub_atTop_nat N).comp hφ.tendsto_atTop) fun p hpD => ?_
    set z : closedBall (0 : ℂ) 1 := ⟨discChart 1 (p.1 + p.2 * I), mem_closedBall_zero_iff.2
      (norm_discChart_le norm_one (by rw [re_coord]; exact hpD.2.1))⟩
    refine (hlimU z (hav p hpD)).congr'
      ((hφ.tendsto_atTop.eventually_ge_atTop N).mono fun n hn => ?_)
    show g (φ n) z = diskExtension (g (φ n - N + N)) z
    rw [Nat.sub_add_cancel hn, diskExtension, dif_pos z.2]
  have hav : ∀ p ∈ (upperDomain ∪ lowerDomain) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart 1 (p.1 + p.2 * I) ∉ triangleVertices := by
    intro p hp
    rw [discChart, one_mul]
    refine stripMap_notMem_vertices (by rw [re_coord]; exact hp.2.1) fun h => ?_
    have h1 : p.1 = 0 := by simpa using congrArg Complex.re h
    have h2 : p.2 = 0 := by simpa using congrArg Complex.im h
    rcases hp.1 with (h' | h') | (h' | h') <;> linarith
  have hsolU : IsStripSolution Tγ Tα (fun p => J (discChart 1 (p.1 + p.2 * I))) upperDomain
      (cornerForm 1 (diskExtension U)) := by
    refine isStripSolution_of_forall isOpen_upperDomain fun p hp => ?_
    obtain ⟨b, hb, hm⟩ := exists_mem_core.1 hp
    exact ⟨_, hm, hsol (fun q hq => hav q ⟨Or.inl ((cores_subset (by linarith)).1 hq.1), hq.2⟩)
      (hup b hb).choose_spec⟩
  have hsolL : IsStripSolution Tβ Tα (fun p => J (discChart 1 (p.1 + p.2 * I))) lowerDomain
      (cornerForm 1 (diskExtension U)) := by
    refine isStripSolution_of_forall isOpen_lowerDomain fun p hp => ?_
    obtain ⟨b, hb, hm⟩ := exists_mem_core.2 hp
    exact ⟨_, hm, hsol (fun q hq => hav q ⟨Or.inr ((cores_subset (by linarith)).2 hq.1), hq.2⟩)
      (hlow b hb).choose_spec⟩
  -- the edges
  have hedge : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∉ V →
      (0 ≤ (z : ℂ).re → U z ∈ Tα) ∧ ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → U z ∈ Tβ) ∧
        ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → U z ∈ Tγ) := by
    intro z hn hz
    have hz' : (z : ℂ) ∉ triangleVertices := hz
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hz'
    set w := stripInv (z : ℂ) with hw
    have hre : w.re ∈ Icc (0 : ℝ) 1 := re_stripInv_mem hn.le hz'.1 hz'.2.2
    have he : stripMap w = z := stripMap_stripInv_of_ne hn.le hz'.1 hz'.2.2
    have hval : cornerForm 1 (diskExtension U) (w.re, w.im) = U z := by
      simp only [cornerForm, discChart, one_mul, re_add_im, he, diskExtension, dif_pos z.2]
    rcases hre.1.lt_or_eq with h0 | h0
    · obtain h1 : w.re = 1 := by
        by_contra h1
        have := norm_stripMap_lt h0 (lt_of_le_of_ne hre.2 h1)
        rw [he, hn] at this
        exact lt_irrefl _ this
      have hp : 0 < (z : ℂ).re := he ▸ re_stripMap_pos_of_re_eq_one h1
      have := hsolU.edge_one w.im (Or.inl one_pos)
      rw [← h1, hval] at this
      exact ⟨fun _ => this, fun h => absurd h hp.not_ge, fun h => absurd h hp.not_ge⟩
    · have hneg : (z : ℂ).re < 0 := he ▸ re_stripMap_neg_of_re_eq_zero h0.symm
      have hne : w.im ≠ 0 := fun h => hz'.2.1 (by
        rw [← he, show w = 0 from Complex.ext h0.symm h, stripMap_zero_eq])
      have hsign : ((z : ℂ).im < 0 ↔ w.im < 0) ∧ (0 < (z : ℂ).im ↔ 0 < w.im) :=
        ⟨he ▸ im_stripMap_neg_iff hre, he ▸ im_stripMap_pos_iff hre⟩
      refine ⟨fun h => absurd h hneg.not_ge, fun _ h => ?_, fun _ h => ?_⟩
      · have hlt : w.im < 0 := hne.lt_or_gt.resolve_right fun h' => h.not_gt (hsign.2.2 h')
        have := hsolL.edge_zero w.im (Or.inr hlt)
        rwa [h0, hval] at this
      · have hgt : 0 < w.im := hne.lt_or_gt.resolve_left fun h' => h.not_gt (hsign.1.2 h')
        have := hsolU.edge_zero w.im (Or.inr hgt)
        rwa [h0, hval] at this
  have hW : IsWhitneyTriangle Tα Tβ Tγ x y v U := by
    refine ⟨fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z hn hre => ?_,
      fun z hn hre him => ?_, fun z hn hre him => ?_⟩
    · rw [show z = endVertex 1 (-1) (Or.inr rfl) from Subtype.ext (by simp [endVertex, h]), hUx]
    · rw [show z = endVertex circleNegI (-1) (Or.inr rfl) from
        Subtype.ext (by simp [endVertex, circleNegI, I_mul_I, h]), hUy]
    · rw [show z = endVertex 1 1 (Or.inl rfl) from Subtype.ext (by simp [endVertex, h]), hUv]
    · by_cases hz : z ∈ V
      · rcases hvert.1 hz with rfl | rfl | rfl
        · exact hUx.symm ▸ hx.2
        · simp [endVertex, circleNegI, I_mul_I] at hre
          linarith
        · exact hUv.symm ▸ hv.2
      · exact (hedge z hn hz).1 hre
    · by_cases hz : z ∈ V
      · rcases hvert.1 hz with rfl | rfl | rfl
        · exact hUx.symm ▸ hx.1
        · exact hUy.symm ▸ hy.2
        · simp [endVertex] at him
          linarith
      · exact (hedge z hn hz).2.1 hre him
    · by_cases hz : z ∈ V
      · rcases hvert.1 hz with rfl | rfl | rfl
        · simp [endVertex] at him
          linarith
        · exact hUy.symm ▸ hy.1
        · exact hUv.symm ▸ hv.1
      · exact (hedge z hn hz).2.2 hre him
  have hsm := contMDiffOn_of_cornerForm hsolU hsolL
  exact ⟨φ, U, x, y, v, hφ, ⟨hx.2, hx.1⟩, ⟨hy.2, hy.1⟩, ⟨hv.2, hv.1⟩,
    ⟨hW, hW, rfl, hsm.mono fun z hz => ⟨ball_subset_closedBall hz, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hz⟩,
      fun z hz => mfderiv_I_eq_of_cornerForm hJ hsolU hz⟩, hsm, hloc⟩

end FloerAnalysis
