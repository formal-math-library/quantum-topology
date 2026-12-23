/-
Witnesses for two systems of circles on a surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Witnesses for circles

A set of points off two systems of circles is a witness for them when it is one for some families
of cuts along the circles.  Such a set stays a witness while one system moves by an isotopy that
avoids it and the basepoints, and it proves admissibility whenever the systems cross
transversally.  An admissible diagram has a finite witness, and fingers pushed to the basepoints
give a witness against every system that keeps away from the basepoints.

## Main results

* `FloerAnalysis.Isotopy.IsCircleWitness`, with `symm` and `move`.
* `FloerAnalysis.Isotopy.IsCircleWitness.isAdmissible`, `.split_eq_zero`.
* `FloerAnalysis.Isotopy.exists_isCircleWitness`: a witness of an admissible diagram.
* `FloerAnalysis.Isotopy.exists_fingers_isCircleWitness`: witnesses from fingers.
-/

open Set Filter Topology Manifold3
open scoped Manifold ContDiff

namespace FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] {n m : ℕ} {b Q A : Set S} {a a' : Fin n → Circle → S}
  {c c' : Fin m → Circle → S}

/-- The points `Q` off the circles are a witness for the two systems and the base points `b`:
some families of cuts along the circles have `Q` as a witness. -/
def IsCircleWitness (b Q : Set S) (a : Fin n → Circle → S) (c : Fin m → Circle → S) : Prop :=
  Disjoint (b ∪ Q) (circleSet a ∪ circleSet c) ∧
    ∃ (F : CutFamily S (Fin n)) (G : CutFamily S (Fin m)), range F.curve = range (range ∘ a) ∧
      range G.curve = range (range ∘ c) ∧ IsWitness F G b Q

/-- A family of cuts along circles has their union as its union. -/
theorem union_eq_circleSet {F : CutFamily S (Fin n)} (h : range F.curve = range (range ∘ a)) :
    F.union = circleSet a := by
  rw [CutFamily.union, circleSet, ← sUnion_range, h, sUnion_range]
  rfl

/-- The order of the systems does not matter. -/
theorem IsCircleWitness.symm (h : IsCircleWitness b Q a c) : IsCircleWitness b Q c a := by
  obtain ⟨hd, F, G, hF, hG, hw⟩ := h
  exact ⟨by rwa [union_comm (circleSet c)], G, F, hG, hF, hw.symm⟩

/-- A family moved by the identity is the family. -/
theorem CutFamily.comap_eq_self {ι : Type*} (F : CutFamily S ι) {e : S ≃ₜ S}
    (he : ∀ x, e x = x) : F.comap e = F := by
  obtain ⟨curve, cut, _, _, _⟩ := F
  simp only [CutFamily.comap]
  congr 1
  · exact funext fun i => ext fun x => by simp [he]
  · exact funext fun i => funext fun x => by simp [he]

/-- A witness for split functions: for systems that cross in crossing charts a function split
along them that is zero at the base points and non-negative on the witness vanishes off them. -/
theorem IsCircleWitness.split_eq_zero [PreconnectedSpace S] (h : IsCircleWitness b Q a c)
    (hb0 : b.Nonempty)
    (hX : ∀ p ∈ circleSet a ∩ circleSet c,
      ∃ ch, IsCrossingChart univ (circleSet a) (circleSet c) p ch)
    {φ : S → ℤ} (hφ : IsSplit (circleSet a) (circleSet c) φ) (hφb : ∀ y ∈ b, φ y = 0)
    (hpos : ∀ q ∈ Q, 0 ≤ φ q) {x : S} (hx : x ∉ circleSet a ∪ circleSet c) : φ x = 0 := by
  obtain ⟨hd, F, G, hF, hG, hw⟩ := h
  rw [← union_eq_circleSet hF, ← union_eq_circleSet hG] at hX hφ hx hd
  exact hw.split_eq_zero (fun y hy => disjoint_left.1 hd (Or.inl hy)) hb0
    (fun y hy => disjoint_left.1 hd (Or.inr hy)) (subset_closure_sdiff_union hX)
    (subset_closure_sdiff_union (exists_crossingChart_swap hX)) hφ hφb hpos hx

/-- **A witness proves admissibility** of a diagram. -/
theorem IsCircleWitness.isAdmissible {D : PointedDiagram} {Q : Set D.Surface}
    (h : IsCircleWitness (range D.w) Q D.lower D.upper) : D.IsAdmissible := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  intro φ hφ hpos y hy
  have : Nonempty (Fin D.k) := ⟨(D.lower_component y fun h' => hy.2 (Or.inl h')).exists.choose⟩
  exact h.split_eq_zero (range_nonempty _) (fun p hp => D.exists_isCrossingChart hp)
    (isSplit_of_isPeriodicDomain (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
      (fun p hp => D.exists_isCrossingChart hp) hφ)
    hφ.2.1 (fun q hq => hpos q ⟨mem_univ q, disjoint_left.1 h.1 (Or.inr hq)⟩) hy.2

variable [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- An isotopy of circles is carried out by homeomorphisms of the surface which fix the avoided
set and begin at the identity. -/
theorem exists_homeomorphs_of_isotopy (hA : IsClosed A)
    (hc : IsSmoothCircleIsotopy A c c') :
    ∃ e : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => e p.1 p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ x ∈ A, ∀ t, e t x = x) ∧
      range (fun i => e 1 ⁻¹' range (c i)) = range (range ∘ c') := by
  obtain ⟨D, -, hD', h0, hfix, hrange⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy hA
    isCompact_univ (subset_univ _) hc
  refine ⟨fun t => (D (t : ℝ)).symm.toHomeomorph, ?_, fun x => ?_, fun x hx t => ?_, ?_⟩
  · exact hD'.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact (D (0 : ℝ)).toEquiv.symm_apply_eq.2 (h0 x).symm
  · exact (D (t : ℝ)).toEquiv.symm_apply_eq.2 (hfix t x hx).symm
  · rw [← hrange]
    refine congrArg range (funext fun i => ?_)
    exact ((D 1).toEquiv.image_eq_preimage_symm _).symm

omit [RiemannSurface S] [CompactSpace S] in
/-- The circles at the end of an isotopy miss the avoided set. -/
theorem disjoint_of_isotopy (hc : IsSmoothCircleIsotopy A c c') : Disjoint A (circleSet c') := by
  obtain ⟨F, -, -, h1, hF⟩ := hc
  have hu : circleSet c' = ⋃ i, range fun u => F i (1, u) := by
    rw [circleSet, ← sUnion_range, ← sUnion_range, h1]
    rfl
  rw [hu]
  exact disjoint_iUnion_right.2 fun i => ((hF 1 (right_mem_Icc.2 zero_le_one)).1 i).2.symm

/-- **A witness stays one along an isotopy** of the second system that avoids it and the base
points. -/
theorem IsCircleWitness.move (h : IsCircleWitness b Q a c) (hA : IsClosed A) (hbQ : b ∪ Q ⊆ A)
    (hc : IsSmoothCircleIsotopy A c c') : IsCircleWitness b Q a c' := by
  obtain ⟨hd, F, G, hF, hG, hw⟩ := h
  obtain ⟨e, he, he0, hfix, hrange⟩ := exists_homeomorphs_of_isotopy hA hc
  refine ⟨disjoint_union_right.2 ⟨(disjoint_union_right.1 hd).1,
      (disjoint_of_isotopy hc).mono_left hbQ⟩, F, G.comap (e 1), hF, ?_, ?_⟩
  · rw [← hrange]
    show range (fun i => e 1 ⁻¹' G.curve i) = _
    rw [show (fun i => e 1 ⁻¹' G.curve i) = preimage (e 1) ∘ G.curve from rfl, range_comp, hG,
      ← range_comp]
    rfl
  · have h0 : IsWitness (F.comap (Homeomorph.refl S)) (G.comap (e 0)) b Q := by
      rwa [F.comap_eq_self fun _ => rfl, G.comap_eq_self he0]
    have := h0.move (e := fun _ => Homeomorph.refl S) continuous_snd he
      (fun y hy t => ⟨rfl, hfix y (hbQ hy) t⟩) 0 1
    rwa [F.comap_eq_self fun _ => rfl] at this

/-- **An admissible diagram has a finite witness.** -/
theorem exists_isCircleWitness {D : PointedDiagram} (hD : D.IsAdmissible) :
    ∃ Q : Set D.Surface, Q.Finite ∧ IsCircleWitness (range D.w) Q D.lower D.upper := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hoff : Disjoint (range D.w) (⋃ i, range (D.lower i) ∪ range (D.upper i)) := by
    rw [iUnion_union_distrib, disjoint_left]
    rintro _ ⟨k, rfl⟩
    exact D.w_notMem k
  obtain ⟨Q, hQ, hwQ, hQd, hmeet⟩ := Diag.exists_finite_meetsEveryRegion D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (finite_range D.w) hoff
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  have hF' : range F.curve = range (range ∘ D.lower) := congrArg range (funext hF)
  have hG' : range G.curve = range (range ∘ D.upper) := congrArg range (funext hG)
  rw [iUnion_union_distrib] at hQd
  refine ⟨Q, hQ, by rwa [union_eq_self_of_subset_left hwQ], F, G, hF', hG', ?_⟩
  refine isWitness_of_periodicDomain_eq_zero (fun p hp => ?_) (fun x hx => ?_) fun φ hφ h0 x hx => ?_
  · rw [union_eq_circleSet hF', union_eq_circleSet hG'] at hp ⊢
    exact D.exists_isCrossingChart hp
  · rw [union_eq_circleSet hF', union_eq_circleSet hG'] at hx ⊢
    obtain ⟨q, hq, hq'⟩ := hmeet x (by rw [iUnion_union_distrib]; exact hx)
    refine ⟨q, hq, ?_⟩
    rw [← compl_eq_univ_sdiff]
    simpa only [iUnion_union_distrib, circleSet, Function.comp_apply] using hq'
  · rw [union_eq_circleSet hF', union_eq_circleSet hG'] at hφ h0 hx
    exact hD φ hφ (fun y hy => h0 y hy.2) x ⟨mem_univ x, hx⟩

/-- **Fingers.**  Circles with a base point in each component of their complement can be moved,
avoiding a finite set `P` that contains the base points, so that finitely many points in a given
neighbourhood `U` of the base points become a witness against every system which misses `U` and
has a base point in each component of its complement. -/
theorem exists_fingers_isCircleWitness {P U : Set S} (hb : b ⊆ P) (hP : P.Finite)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (haP : Disjoint P (circleSet a))
    (hcomp : ∀ x ∉ circleSet a, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet a)ᶜ x)
    (hU : IsOpen U) (hbU : b ⊆ U) :
    ∃ (a' : Fin n → Circle → S) (T : Set S), T.Finite ∧ T ⊆ U ∧ Disjoint T P ∧
      Disjoint T (circleSet a') ∧ IsSmoothCircleIsotopy P a a' ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)) ∧
      (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) ∧
      ∀ {m : ℕ} (c : Fin m → Circle → S),
        (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
        (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) → Disjoint U (circleSet c) →
        (∀ x ∉ circleSet c, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet c)ᶜ x) →
        IsCircleWitness b T a' c := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hjoin : ∀ {k : ℕ} {e : Fin k → Circle → S} (G : CutFamily S (Fin k)),
      G.union = circleSet e →
      (∀ x ∉ circleSet e, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet e)ᶜ x) →
      ∀ x, x ∉ G.union → ∃ y ∈ b, JoinedIn G.unionᶜ y x := by
    intro k e G hG he x hx
    have ho : IsOpen G.unionᶜ := G.isClosed_union.isOpen_compl
    rw [hG] at hx ho ⊢
    obtain ⟨y, hy, hyx⟩ := he x hx
    refine ⟨y, hy, (((ho.connectedComponentIn (x := x)).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx)).joinedIn y hyx x
      (mem_connectedComponentIn hx)).mono (connectedComponentIn_subset _ _)⟩
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha had
  have hF' : range F.curve = range (range ∘ a) := congrArg range (funext hF)
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  obtain ⟨B, T, hT, hTP, hTF, hTU, hwit⟩ := exists_fingers_isWitness (I := 𝓘(ℝ, ℂ)) hE F hb hP
    (by rwa [union_eq_circleSet hF']) (hjoin F (union_eq_circleSet hF') hcomp)
    (U := fun _ => U) fun x hx => ⟨hU, hbU hx⟩
  set a' : Fin n → Circle → S := fun i u => B.map 1 (a i u) with ha'
  have hcurve : ∀ i, (F.comap (B.back 1)).curve i = range (a' i) := fun i => by
    show B.back 1 ⁻¹' F.curve i = _
    rw [hF i]
    ext x
    refine ⟨fun ⟨u, hu⟩ => ⟨u, ?_⟩, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩
    · show B.map 1 (a i u) = x
      rw [hu, B.map_back_one]
    · show a i u = B.back 1 x
      rw [← hu]
      exact (B.back_one_map _).symm
  have hcurve' : range (F.comap (B.back 1)).curve = range (range ∘ a') :=
    congrArg range (funext hcurve)
  have hemb : ∀ (t : ℝ) i,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => B.map t (a i u) := fun t i =>
    (ha i).diffeomorph_comp (B.map t)
  have hdis : ∀ t : ℝ, Pairwise fun i j =>
      Disjoint (range fun u => B.map t (a i u)) (range fun u => B.map t (a j u)) := fun t i j hij => by
    simp only [range_comp' (B.map t)]
    exact disjoint_image_of_injective (B.map t).injective (had hij)
  have hu : (F.comap (B.back 1)).union = circleSet a' := union_eq_circleSet hcurve'
  refine ⟨a', T, hT, fun x hx => ?_, hTP, hu ▸ hTF, ⟨fun i p => B.map p.1 (a i p.2),
    fun i => B.contMDiff_map.comp (contMDiff_fst.prodMk ((ha i).contMDiff.comp contMDiff_snd)),
    congrArg range (funext fun i => by simp [B.map_zero, Function.comp_apply]), rfl,
    fun t _ => ⟨fun i => ⟨hemb t i, ?_⟩, hdis t⟩⟩, hemb 1, hdis 1, ?_⟩
  · obtain ⟨y, -, hy⟩ := mem_iUnion₂.1 (hTU hx)
    exact hy
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hP'
    have := (B.map t).injective (B.map_eq_self t _ hP')
    exact disjoint_left.1 haP (this ▸ hP') (mem_iUnion.2 ⟨i, u, rfl⟩)
  · intro m c hc hcd hUc hcc
    obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hc hcd
    have hG' : range G.curve = range (range ∘ c) := congrArg range (funext hG)
    refine ⟨?_, F.comap (B.back 1), G, hcurve', hG',
      hwit G (fun x _ => by rwa [union_eq_circleSet hG'])
        (hjoin G (union_eq_circleSet hG') hcc)⟩
    refine disjoint_union_right.2 ⟨disjoint_union_left.2 ⟨?_, hu ▸ hTF⟩, ?_⟩
    · refine disjoint_left.2 fun y hy h' => ?_
      obtain ⟨i, u, huy⟩ := mem_iUnion.1 h'
      have hy' : B.map 1 y = y := B.map_eq_self 1 y (hb hy)
      have := (B.map 1).injective (show B.map 1 (a i u) = B.map 1 y by rw [hy']; exact huy)
      exact disjoint_left.1 haP (hb hy) (mem_iUnion.2 ⟨i, u, this⟩)
    · refine (disjoint_union_left.2 ⟨hUc.mono_left hbU, hUc.mono_left fun x hx => ?_⟩)
      obtain ⟨y, -, hy⟩ := mem_iUnion₂.1 (hTU hx)
      exact hy

end FloerAnalysis.Isotopy
