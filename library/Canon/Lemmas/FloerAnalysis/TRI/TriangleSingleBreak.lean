/-
A bounded sequence of triangles that can lose at most one disc breaks once, at one vertex.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.VertexBreaking

/-!
# One disc at one vertex

When a bound on classes, counted along the splices, lets at most one disc into a class, a sequence
of triangles of that class either converges uniformly, or a single disc breaks off at one vertex.
The class is then the splice of the class of this disc with that of the limit, and in the
coordinates of the vertex the triangles are near the limit followed by the disc, half-turned at the
two incoming vertices (Ozsváth and Szabó, proof of Theorem 8.12).

## Main results

* `FloerAnalysis.halfTurn_stripPointIn`: the half turn in the coordinates of the strip.
* `FloerAnalysis.exists_disc_of_chains`: the alternative, from the three chains.
* `FloerAnalysis.MultiDiagram.exists_subseq_tendsto_or_breaking_once`: the alternative for
  triangles with three bounded charts.
-/

open Complex Filter Set Topology HeegaardFloer
open FloerAnalysis.CornerBreaking
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

section Strip

variable {X : Type*} [MetricSpace X]

/-- In the coordinates of the strip the half turn reflects both of them. -/
theorem halfTurn_stripPointIn (D : C(Metric.closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    Duality.halfTurn D (GLUB.stripPointIn s t) =
      D (GLUB.stripPointIn (unitInterval.symm s) (-t)) := by
  refine congrArg D (Subtype.ext ?_)
  show -stripMap ((s : ℝ) + t * I) = stripMap (((unitInterval.symm s : Icc (0 : ℝ) 1) : ℝ) + (-t : ℝ) * I)
  rw [← StripDisc.stripMap_one_sub
    (exp_pi_I_mul_add_I_ne_zero (by simpa using s.2.1) (by simpa using s.2.2))]
  congr 1
  push_cast [unitInterval.coe_symm_eq]
  ring

/-- The slices of the standard strip are the lines of the strip. -/
theorem endSlice_one_eq_stripPointIn (σ : ℝ) (D : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ)
    (s : Icc (0 : ℝ) 1) : endSlice 1 σ D t s = D (GLUB.stripPointIn s (σ * t)) := by
  refine congrArg D (Subtype.ext ?_)
  show _ = stripMap _
  simp [endPoint, StripPath.stripPair]

/-- A map of the disc is determined by its slices at one end of the standard strip. -/
theorem eq_of_endSlice_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {D D' : C(Metric.closedBall (0 : ℂ) 1, X)} (h : endSlice 1 σ D = endSlice 1 σ D') : D = D' :=
  GLUB.eq_of_forall_stripPointIn fun s t => by
    have h' := congrArg (fun γ : ℝ → C(Icc (0 : ℝ) 1, X) => γ (σ * t) s) h
    rcases hσ with rfl | rfl <;> simpa [endSlice_one_eq_stripPointIn] using h'

variable {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {U : C(Metric.closedBall (0 : ℂ) 1, X)}
  {r : Circle} {σ : ℝ}

/-- At a vertex other than the one away from which the maps converge the chain has no strip. -/
theorem ConvergesOff.chain_of_ne {P : Metric.closedBall (0 : ℂ) 1}
    (h : ConvergesOff f (fun _ => U) {P}) (hσ : σ = 1 ∨ σ = -1) (hne : endVertex r σ hσ ≠ P)
    (Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop) (a : ℝ) :
    Chain Line (fun n => endSlice r σ (f n)) (fun _ => a)
      (ContinuousMap.const _ (U (endVertex r σ hσ))) (ContinuousMap.const _ (U (endVertex r σ hσ))) := by
  refine .nil fun δ hδ => ?_
  obtain ⟨A, B, hA, hB, hdisj⟩ := t2_separation_nhds hne
  obtain ⟨T, hT⟩ := exists_endPoint_mem r hσ hA
  obtain ⟨T', hT'⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_endSlice r hσ U) (δ / 2) (half_pos hδ))
  refine ⟨max T T' - a, ?_⟩
  filter_upwards [h B (by rwa [nhdsSet_singleton]) (δ / 2) (half_pos hδ)] with n hn t ht
  rw [add_sub_cancel] at ht
  refine (dist_triangle _ (endSlice r σ U t) _).trans (le_of_le_of_eq (add_le_add ?_
    (hT' t ((le_max_right _ _).trans ht)).le) (add_halves δ))
  exact (ContinuousMap.dist_le (half_pos hδ).le).2 fun s =>
    hn _ (disjoint_left.1 hdisj (hT s t ((le_max_left _ _).trans ht)))

/-- The chain of a single strip. -/
theorem CornerBreaking.IsSingleBreak.chain {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} {a τ : ℕ → ℝ}
    {w : ℝ → C(Icc (0 : ℝ) 1, X)} {g g' : C(Icc (0 : ℝ) 1, X)}
    (h : IsSingleBreak γ a τ w g g') (hne : ∃ t, w t ≠ g) : Chain (· = w) γ a g g' :=
  .cons h.times rfl hne h.atBot h.atTop h.translates h.gap (.nil h.tail)

variable {Ta Tb Tc : Set X} {x y v x' y' v' : X}

/-- **One disc at one vertex.**  If a bound on classes lets at most one disc into the class `k` of
the maps, then they converge uniformly to the limit, of class `k`, or one disc of one of the chains
breaks off: `k` is the splice of its class with that of the limit, and in the coordinates of the
vertex the maps are near the limit followed by it. -/
theorem exists_disc_of_chains [CompactSpace X] {N : Set (X × X)}
    (hN : CloseMaps.JoinsCloseMaps ![Ta, Tb, Tc] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    {k : TriangleClass Ta Tb Tc x y v} (hf : ∀ n, IsWhitneyTriangle Ta Tb Tc x y v (f n))
    (hk : ∀ n, (Quot.mk _ ⟨f n, hf n⟩ : TriangleClass Ta Tb Tc x y v) = k)
    (hU : IsWhitneyTriangle Ta Tb Tc x' y' v' U)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {Line₁ Line₂ Line₃ : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} (ha : 0 < a)
    (hc₁ : Chain Line₁ (fun n => endSlice 1 (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ x') (ContinuousMap.const _ x))
    (hc₂ : Chain Line₂ (fun n => endSlice circleNegI (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ y') (ContinuousMap.const _ y))
    (hc₃ : Chain Line₃ (fun n => endSlice 1 1 (f n)) (fun _ => a)
      (ContinuousMap.const _ v') (ContinuousMap.const _ v))
    (hL₁ : ∀ w, Line₁ w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line₂ w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line₃ w → ∃ D p p', IsWhitneyDisk Ta Tc p p' D ∧ endSlice 1 1 D = w)
    (B : ℕ → ∀ p q m : X, TriangleClass Ta Tb Tc p q m → Prop)
    (hB₀ : B 0 x' y' v' (Quot.mk _ ⟨U, hU⟩))
    (h₁ : ∀ b p p' q m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line₁ (endSlice 1 (-1) D) → (∃ z, D z ≠ p') →
        B b p' q m c → B (b + 1) p q m (spliceFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line₂ (endSlice 1 (-1) D) → (∃ z, D z ≠ q') →
        B b p q' m c → B (b + 1) p q m (spliceSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₃ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tc m' m D) c, Line₃ (endSlice 1 1 D) → (∃ z, D z ≠ m') →
        B b p q m' c → B (b + 1) p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩)))
    (hB : ∀ b, B b x y v k → b ≤ 1) :
    (TendstoUniformly (fun n => ⇑(f n)) U atTop ∧
      ∃ h : IsWhitneyTriangle Ta Tb Tc x y v U, Quot.mk _ ⟨U, h⟩ = k) ∨
    (∃ (D : C(Metric.closedBall (0 : ℂ) 1, X)) (p : X) (hD : IsWhitneyDisk Ta Tb x p D)
      (h : IsWhitneyTriangle Ta Tb Tc p y v U), Line₁ (endSlice 1 (-1) D) ∧ (∃ z, D z ≠ p) ∧
      spliceFirst (Quot.mk _ ⟨D, hD⟩) (Quot.mk _ ⟨U, h⟩) = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (fun s t => U (vertexReading 2 s t))
          (fun s t => Duality.halfTurn D (GLUB.stripPointIn s (t + c'))) ε
          fun s t => f n (vertexReading 2 s t)) ∨
    (∃ (D : C(Metric.closedBall (0 : ℂ) 1, X)) (p : X) (hD : IsWhitneyDisk Tb Tc y p D)
      (h : IsWhitneyTriangle Ta Tb Tc x p v U), Line₂ (endSlice 1 (-1) D) ∧ (∃ z, D z ≠ p) ∧
      spliceSecond (Quot.mk _ ⟨D, hD⟩) (Quot.mk _ ⟨U, h⟩) = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (fun s t => U (vertexReading 1 s t))
          (fun s t => Duality.halfTurn D (GLUB.stripPointIn s (t + c'))) ε
          fun s t => f n (vertexReading 1 s t)) ∨
    ∃ (D : C(Metric.closedBall (0 : ℂ) 1, X)) (p : X) (hD : IsWhitneyDisk Ta Tc p v D)
      (h : IsWhitneyTriangle Ta Tb Tc x y p U), Line₃ (endSlice 1 1 D) ∧ (∃ z, D z ≠ p) ∧
      spliceThird (Quot.mk _ ⟨U, h⟩) (Quot.mk _ ⟨D, hD⟩) = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (fun s t => U (vertexReading 0 s t))
          (fun s t => D (GLUB.stripPointIn s (t + c'))) ε fun s t => f n (vertexReading 0 s t) := by
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have e₁ : U (endVertex 1 (-1) hm) = x' := hU.1 _ (by simp [endVertex])
  have e₂ : U (endVertex circleNegI (-1) hm) = y' := hU.2.1 _ (by simp [endVertex, circleNegI])
  have e₃ : U (endVertex 1 1 hp) = v' := hU.2.2.1 _ (by simp [endVertex])
  have n₁₂ : endVertex 1 (-1) hm ≠ endVertex circleNegI (-1) hm := fun e => by
    simpa [endVertex, circleNegI] using
      congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) e
  have n₁₃ : endVertex 1 (-1) hm ≠ endVertex 1 1 hp := fun e => by
    have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).im) e
    simp [endVertex] at this
    norm_num at this
  have n₂₃ : endVertex circleNegI (-1) hm ≠ endVertex 1 1 hp := fun e => by
    simpa [endVertex, circleNegI] using
      congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) e
  obtain ⟨n, c, ⟨hc, hc₀⟩, hev, huni, hone⟩ := exists_class_count_of_chains hN hopen hdiag hf hU hloc
    ha hc₁ hc₂ hc₃ hL₁ hL₂ hL₃
    (fun b p q m c => B b p q m c ∧
      (b = 0 → ∃ h : IsWhitneyTriangle Ta Tb Tc p q m U, c = Quot.mk _ ⟨U, h⟩))
    ⟨hB₀, fun _ => ⟨hU, rfl⟩⟩
    (fun b p p' q m D hD c hl hne h => ⟨h₁ b p p' q m D hD c hl hne h.1, by simp⟩)
    (fun b p q q' m D hD c hl hne h => ⟨h₂ b p q q' m D hD c hl hne h.1, by simp⟩)
    (fun b p q m m' D hD c hl hne h => ⟨h₃ b p q m m' D hD c hl hne h.1, by simp⟩)
  obtain rfl : k = c := by
    obtain ⟨m, hm⟩ := hev.exists
    exact (hk m).symm.trans hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB n hc) with rfl | rfl
  · obtain ⟨h, hh⟩ := hc₀ rfl
    exact Or.inl ⟨huni rfl, h, hh.symm⟩
  rcases hone rfl with ⟨⟨hoff, τ, w, hw, hne, hb⟩, rfl, rfl⟩ |
      ⟨⟨hoff, τ, w, hw, hne, hb⟩, rfl, rfl⟩ | ⟨⟨hoff, τ, w, hw, hne, hb⟩, rfl, rfl⟩
  · obtain ⟨D, -, -, -, rfl⟩ := hL₁ w hw
    have hg₂ := hoff.chain_of_ne (r := circleNegI) hm n₁₂.symm (fun _ => False) a
    have hg₃ := hoff.chain_of_ne (r := 1) hp n₁₃.symm (fun _ => False) a
    rw [e₂] at hg₂
    rw [e₃] at hg₃
    have hg₁ := hb.chain hne
    rw [e₁] at hg₁
    obtain ⟨n, c', ⟨hc', hc'₀, hc'₁⟩, hev', huni', -⟩ := exists_class_count_of_chains hN hopen hdiag
      hf hU hloc ha hg₁ hg₂ hg₃ (fun u hu => hL₁ u (hu ▸ hw)) (fun _ h => h.elim) (fun _ h => h.elim)
      (fun b p q m c => B b p q m c ∧
        (b = 0 → ∃ h : IsWhitneyTriangle Ta Tb Tc p q m U, c = Quot.mk _ ⟨U, h⟩) ∧
        (b = 1 → ∃ (p' : X) (hD : IsWhitneyDisk Ta Tb p p' D)
          (h : IsWhitneyTriangle Ta Tb Tc p' q m U), (∃ z, D z ≠ p') ∧
            c = spliceFirst (Quot.mk _ ⟨D, hD⟩) (Quot.mk _ ⟨U, h⟩)))
      ⟨hB₀, fun _ => ⟨hU, rfl⟩, by simp⟩
      (fun b p p' q m D' hD' c hl hne' h => ⟨h₁ b p p' q m D' hD' c (hl ▸ hw) hne' h.1, by simp,
        fun hb1 => by
          obtain ⟨hU', rfl⟩ := h.2.1 (by omega)
          obtain rfl := eq_of_endSlice_eq hm hl
          exact ⟨p', hD', hU', hne', rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ _ h => h.elim)
    obtain rfl : k = c' := by
      obtain ⟨m, hm⟩ := hev'.exists
      exact (hk m).symm.trans hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB n hc') with rfl | rfl
    · obtain ⟨h, hh⟩ := hc'₀ rfl
      exact Or.inl ⟨huni' rfl, h, hh.symm⟩
    obtain ⟨p, hD, h, hnc, hh⟩ := hc'₁ rfl
    obtain ⟨η, T₀, hη, hπ⟩ := exists_vertexCoordinate_bottom
    have hv : endVertex 1 (-1) hm = vertexPoint 2 :=
      Subtype.ext (by simp [endVertex, vertexPoint])
    refine Or.inr (Or.inl ⟨D, p, hD, h, hw, hnc, hh.symm, fun c' ε hε => ?_⟩)
    simp only [halfTurn_stripPointIn]
    simpa [endSlice_one_eq_stripPointIn] using eventually_isNearVertex hm hη hπ
      (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 2 T) hoff
      (continuous_endSlice 1 (-1) D) hb c' hε
  · obtain ⟨D, -, -, -, rfl⟩ := hL₂ w hw
    have hg₁ := hoff.chain_of_ne (r := 1) hm n₁₂ (fun _ => False) a
    have hg₃ := hoff.chain_of_ne (r := 1) hp n₂₃.symm (fun _ => False) a
    rw [e₁] at hg₁
    rw [e₃] at hg₃
    have hg₂ := hb.chain hne
    rw [e₂] at hg₂
    obtain ⟨n, c', ⟨hc', hc'₀, hc'₁⟩, hev', huni', -⟩ := exists_class_count_of_chains hN hopen hdiag
      hf hU hloc ha hg₁ hg₂ hg₃ (fun _ h => h.elim) (fun u hu => hL₂ u (hu ▸ hw)) (fun _ h => h.elim)
      (fun b p q m c => B b p q m c ∧
        (b = 0 → ∃ h : IsWhitneyTriangle Ta Tb Tc p q m U, c = Quot.mk _ ⟨U, h⟩) ∧
        (b = 1 → ∃ (q' : X) (hD : IsWhitneyDisk Tb Tc q q' D)
          (h : IsWhitneyTriangle Ta Tb Tc p q' m U), (∃ z, D z ≠ q') ∧
            c = spliceSecond (Quot.mk _ ⟨D, hD⟩) (Quot.mk _ ⟨U, h⟩)))
      ⟨hB₀, fun _ => ⟨hU, rfl⟩, by simp⟩
      (fun _ _ _ _ _ _ _ _ h => h.elim)
      (fun b p q q' m D' hD' c hl hne' h => ⟨h₂ b p q q' m D' hD' c (hl ▸ hw) hne' h.1, by simp,
        fun hb1 => by
          obtain ⟨hU', rfl⟩ := h.2.1 (by omega)
          obtain rfl := eq_of_endSlice_eq hm hl
          exact ⟨q', hD', hU', hne', rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ h => h.elim)
    obtain rfl : k = c' := by
      obtain ⟨m, hm⟩ := hev'.exists
      exact (hk m).symm.trans hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB n hc') with rfl | rfl
    · obtain ⟨h, hh⟩ := hc'₀ rfl
      exact Or.inl ⟨huni' rfl, h, hh.symm⟩
    obtain ⟨p, hD, h, hnc, hh⟩ := hc'₁ rfl
    obtain ⟨η, T₀, hη, hπ⟩ := exists_vertexCoordinate_side
    have hv : endVertex circleNegI (-1) hm = vertexPoint 1 :=
      Subtype.ext (by simp [endVertex, vertexPoint, circleNegI])
    refine Or.inr (Or.inr (Or.inl ⟨D, p, hD, h, hw, hnc, hh.symm, fun c' ε hε => ?_⟩))
    simp only [halfTurn_stripPointIn]
    simpa [endSlice_one_eq_stripPointIn] using eventually_isNearVertex hm hη hπ
      (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 1 T) hoff
      (continuous_endSlice 1 (-1) D) hb c' hε
  · obtain ⟨D, -, -, -, rfl⟩ := hL₃ w hw
    have hg₁ := hoff.chain_of_ne (r := 1) hm n₁₃ (fun _ => False) a
    have hg₂ := hoff.chain_of_ne (r := circleNegI) hm n₂₃ (fun _ => False) a
    rw [e₁] at hg₁
    rw [e₂] at hg₂
    have hg₃ := hb.chain hne
    rw [e₃] at hg₃
    obtain ⟨n, c', ⟨hc', hc'₀, hc'₁⟩, hev', huni', -⟩ := exists_class_count_of_chains hN hopen hdiag
      hf hU hloc ha hg₁ hg₂ hg₃ (fun _ h => h.elim) (fun _ h => h.elim) (fun u hu => hL₃ u (hu ▸ hw))
      (fun b p q m c => B b p q m c ∧
        (b = 0 → ∃ h : IsWhitneyTriangle Ta Tb Tc p q m U, c = Quot.mk _ ⟨U, h⟩) ∧
        (b = 1 → ∃ (m' : X) (hD : IsWhitneyDisk Ta Tc m' m D)
          (h : IsWhitneyTriangle Ta Tb Tc p q m' U), (∃ z, D z ≠ m') ∧
            c = spliceThird (Quot.mk _ ⟨U, h⟩) (Quot.mk _ ⟨D, hD⟩)))
      ⟨hB₀, fun _ => ⟨hU, rfl⟩, by simp⟩
      (fun _ _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ _ h => h.elim)
      (fun b p q m m' D' hD' c hl hne' h => ⟨h₃ b p q m m' D' hD' c (hl ▸ hw) hne' h.1, by simp,
        fun hb1 => by
          obtain ⟨hU', rfl⟩ := h.2.1 (by omega)
          obtain rfl := eq_of_endSlice_eq hp hl
          exact ⟨m', hD', hU', hne', rfl⟩⟩)
    obtain rfl : k = c' := by
      obtain ⟨m, hm⟩ := hev'.exists
      exact (hk m).symm.trans hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hB n hc') with rfl | rfl
    · obtain ⟨h, hh⟩ := hc'₀ rfl
      exact Or.inl ⟨huni' rfl, h, hh.symm⟩
    obtain ⟨p, hD, h, hnc, hh⟩ := hc'₁ rfl
    refine Or.inr (Or.inr (Or.inr ⟨D, p, hD, h, hw, hnc, hh.symm, fun c' ε hε => ?_⟩))
    have hv : endVertex 1 1 hp = vertexPoint 0 :=
      Subtype.ext (by simp [endVertex, vertexPoint])
    simpa [endSlice_one_eq_stripPointIn] using eventually_isNearVertex hp (η := id) (φ := id)
      (c := 0) (T₀ := 0) (fun ε hε => ⟨0, fun s t _ => by simp [hε.le]⟩)
      (fun s t _ => vertexReading_zero s t)
      (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 0 T) hoff
      (continuous_endSlice 1 1 D) hb c' hε

end Strip

namespace MultiDiagram

open FamilySpace (Family)

variable {N : ℕ} (D : MultiDiagram N) {i j l : Fin N}

/-- **One disc at one vertex, from the charts.**  When a bound on classes lets at most one disc
into the class `k`, a sequence of triangles of this class with three bounded charts has a
subsequence that converges uniformly to a triangle of `k` or breaks once: `k` is a splice of the
class of a holomorphic disc at a vertex with that of a triangle of the limit family, and in the
coordinates of this vertex the triangles are near the two. -/
theorem exists_subseq_tendsto_or_breaking_once (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    {u : ℕ → C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J n) k)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), J' z p (J' z p w) = -w)
    (hab : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) Jab)
    (hbc : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) Jbc)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) Jac)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {T' A' : ℝ}
    (h₁ : IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1)
      lowerDomain T' A' J J' Jab u)
    (h₂ : IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
      cornerDomain T' A' J J' Jbc u)
    (h₃ : IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1
      upperDomain T' A' J J' Jac u)
    (B : ℕ → ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l),
      D.TriClass p q m → Prop)
    (hB₀ : ∀ p q m c, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c).Nonempty → B 0 p q m c)
    (hB₁ : ∀ b p p' q m (d : D.DiscClass p p') c,
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) p.1 p'.1 d, ∃ z, w z ≠ p'.1) →
      B b p' q m c → B (b + 1) p q m (spliceFirst d c))
    (hB₂ : ∀ b p q q' m (d : D.DiscClass q q') c,
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) q.1 q'.1 d, ∃ z, w z ≠ q'.1) →
      B b p q' m c → B (b + 1) p q m (spliceSecond d c))
    (hB₃ : ∀ b p q m m' (d : D.DiscClass m' m) c,
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve l)) m'.1 m.1 d, ∃ z, w z ≠ m'.1) →
      B b p q m' c → B (b + 1) p q m (spliceThird c d))
    (hB : ∀ b, B b x y v k → b ≤ 1) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' k, Tendsto (fun n => u (φ n)) atTop (𝓝 U)) ∨
      (∃ (p : D.Generator i j) (d : D.DiscClass x p) (c : D.TriClass p y v),
        ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 p.1 d,
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c, (∃ z, w z ≠ p.1) ∧
          spliceFirst d c = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearVertex (fun s t => U (vertexReading 2 s t))
              (fun s t => Duality.halfTurn w (GLUB.stripPointIn s (t + c'))) ε
              fun s t => u (φ n) (vertexReading 2 s t)) ∨
      (∃ (p : D.Generator j l) (d : D.DiscClass y p) (c : D.TriClass x p v),
        ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) y.1 p.1 d,
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c, (∃ z, w z ≠ p.1) ∧
          spliceSecond d c = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearVertex (fun s t => U (vertexReading 1 s t))
              (fun s t => Duality.halfTurn w (GLUB.stripPointIn s (t + c'))) ε
              fun s t => u (φ n) (vertexReading 1 s t)) ∨
      ∃ (p : D.Generator i l) (d : D.DiscClass p v) (c : D.TriClass x y p),
        ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve l)) p.1 v.1 d,
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c, (∃ z, w z ≠ p.1) ∧
          spliceThird c d = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearVertex (fun s t => U (vertexReading 0 s t))
              (fun s t => w (GLUB.stripPointIn s (t + c'))) ε
              fun s t => u (φ n) (vertexReading 0 s t)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  choose hW hψ _ _ using hu
  obtain ⟨φ, U, p₁, p₂, p₃, b₀, C₁, C₂, C₃, hφ, hb₀, hp₁, hp₂, hp₃, hU, hUsm, hUeq, hloc,
    hch₁, hch₂, hch₃⟩ := exists_subseq_holomorphic_triangle h₁ h₂ h₃ hsq hW
  have hmem : ∀ {p q m} (h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) p q m U),
      U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' (Quot.mk _ ⟨U, h⟩) := fun h =>
    ⟨h, rfl, hUsm.mono fun z hz => mem_puncturedTriangle_of_mem_ball hz, hUeq⟩
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  rcases exists_disc_of_chains hN hNo hNd (fun n => hW (φ n)) (fun n => hψ (φ n)) hU hloc hb₀
      hch₁ hch₂ hch₃
      (fun _ h => h.exists_disc (he _ _ hij)) (fun _ h => h.exists_disc (he _ _ hjl))
      (fun _ h => h.exists_disc (he _ _ hil))
      (fun b p q m c => ∀ hp hq hm, B b ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ c)
      (fun hp hq hm => hB₀ ⟨p₁, hp⟩ ⟨p₂, hq⟩ ⟨p₃, hm⟩ _ ⟨U, hmem hU⟩)
      (fun b p p' q m w hw c hline hne hc hp hq hm =>
        hB₁ b ⟨p, hp⟩ ⟨p', (D.mem_of_isWhitneyDisk hw).2⟩ ⟨q, hq⟩ ⟨m, hm⟩ _ c
          ⟨w, hline.mem_moduliSpace (Or.inr rfl) hab hw, hne⟩
          (hc (D.mem_of_isWhitneyDisk hw).2 hq hm))
      (fun b p q q' m w hw c hline hne hc hp hq hm =>
        hB₂ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨q', (D.mem_of_isWhitneyDisk hw).2⟩ ⟨m, hm⟩ _ c
          ⟨w, hline.mem_moduliSpace (Or.inr rfl) hbc hw, hne⟩
          (hc hp (D.mem_of_isWhitneyDisk hw).2 hm))
      (fun b p q m m' w hw c hline hne hc hp hq hm =>
        hB₃ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ ⟨m', (D.mem_of_isWhitneyDisk hw).1⟩ _ c
          ⟨w, hline.mem_moduliSpace (Or.inl rfl) hac hw, hne⟩
          (hc hp hq (D.mem_of_isWhitneyDisk hw).1))
      (fun b hb => hB b (hb x.2 y.2 v.2)) with
    ⟨huni, h, hk⟩ | ⟨w, p, hw, h, hl, hne, hk, hnear⟩ | ⟨w, p, hw, h, hl, hne, hk, hnear⟩ |
      ⟨w, p, hw, h, hl, hne, hk, hnear⟩
  · exact ⟨φ, hφ, Or.inl ⟨U, ⟨h, hk, (hmem h).2.2⟩,
      ContinuousMap.tendsto_iff_tendstoUniformly.2 huni⟩⟩
  · exact ⟨φ, hφ, Or.inr (Or.inl ⟨⟨p, (D.mem_of_isWhitneyDisk hw).2⟩, _, _, w,
      hl.mem_moduliSpace (Or.inr rfl) hab hw, U, hmem h, hne, hk, hnear⟩)⟩
  · exact ⟨φ, hφ, Or.inr (Or.inr (Or.inl ⟨⟨p, (D.mem_of_isWhitneyDisk hw).2⟩, _, _, w,
      hl.mem_moduliSpace (Or.inr rfl) hbc hw, U, hmem h, hne, hk, hnear⟩))⟩
  · exact ⟨φ, hφ, Or.inr (Or.inr (Or.inr ⟨⟨p, (D.mem_of_isWhitneyDisk hw).1⟩, _, _, w,
      hl.mem_moduliSpace (Or.inl rfl) hac hw, U, hmem h, hne, hk, hnear⟩))⟩

end MultiDiagram

end FloerAnalysis
