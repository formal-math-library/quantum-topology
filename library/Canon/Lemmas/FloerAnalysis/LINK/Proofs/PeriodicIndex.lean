/-
The index of the periodic domains of a diagram of a manifold without maps to the circle.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.LINK.Exchange
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.PieceIndex
import Canon.Lemmas.FloerAnalysis.LINK.SpannedPotentials

/-!
# The index of periodic domains

On a diagram of a manifold all whose maps to the circle have logarithms a periodic domain is,
over the reals, a combination of the pieces of the surface off either family.  The index
`e + n_x + n_y` is linear and is twice the sum of the values at the basepoints on each piece, so
it is that on every periodic domain.

## Main results

* `FloerAnalysis.Link.exists_surface_potentials`: periodic domains from functions on the pieces.
* `FloerAnalysis.Link.index_of_potentials`: the index from potentials.
* `FloerAnalysis.Link.index_periodicDomain`: the index of a periodic domain.
* `FloerAnalysis.Link.index_periodicDomain_of_isSpanned`: the same when the circles span.
-/

open Set Function Filter Topology HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} {P : Set D.Surface}
  {φ : D.Surface → ℤ}

/-- A periodic domain is, up to a factor, the difference of a function constant on the pieces
off the lower circles and one constant on those off the upper circles. -/
theorem exists_surface_potentials (hD : D.IsDiagramOf o)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u)
    (hφ : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) P φ) :
    ∃ (r : ℝ) (a c : D.Surface → ℝ), r ≠ 0 ∧
      (∀ T : Set D.Surface, IsPreconnected T → T ⊆ (circleSet D.lower)ᶜ →
        ∀ p ∈ T, ∀ q ∈ T, a p = a q) ∧
      (∀ T : Set D.Surface, IsPreconnected T → T ⊆ (circleSet D.upper)ᶜ →
        ∀ p ∈ T, ∀ q ∈ T, c p = c q) ∧
      ∀ q, q ∉ circleSet D.lower ∪ circleSet D.upper → r * φ q = a q - c q := by
  obtain ⟨H₁, H₂, ι, hC⟩ := hD
  have hι := hC.complexStructure.isEmbedding
  obtain ⟨hψ, hmem⟩ := Diag.isPeriodicDomain_extend hι (Fin.cast D.genus_add_k_sub_one)
    (finCongr D.genus_add_k_sub_one).surjective hφ
  rw [hC.complexStructure.range_eq] at hψ hmem
  obtain ⟨r, a, c, hr, ha, hc, hac⟩ := Diag.exists_potentials hM hC.isPointed hψ
  have hcs : ∀ γ : Fin D.d → Circle → D.Surface,
      circleSet (fun i => ι ∘ γ (Fin.cast D.genus_add_k_sub_one i)) = ι '' circleSet γ := fun γ => by
    rw [← circleSet_comp]
    exact (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (ι ∘ γ i)
  have himage : ∀ (γ : Fin D.d → Circle → D.Surface) (T : Set D.Surface), T ⊆ (circleSet γ)ᶜ →
      ι '' T ⊆ (H₁ ∩ H₂) \ circleSet (fun i => ι ∘ γ (Fin.cast D.genus_add_k_sub_one i)) := by
    rintro γ T hT _ ⟨q, hq, rfl⟩
    rw [hcs, ← hC.complexStructure.range_eq]
    exact ⟨mem_range_self q, fun h => hT hq (hι.injective.mem_set_image.1 h)⟩
  refine ⟨r, a ∘ ι, c ∘ ι, hr, fun T hT hTs p hp q hq => ?_, fun T hT hTs p hp q hq => ?_,
    fun q hq => ?_⟩
  · exact ha _ (hT.image ι hι.continuous.continuousOn) (himage _ T hTs) _
      (mem_image_of_mem ι hp) _ (mem_image_of_mem ι hq)
  · exact hc _ (hT.image ι hι.continuous.continuousOn) (himage _ T hTs) _
      (mem_image_of_mem ι hp) _ (mem_image_of_mem ι hq)
  · have h := hac _ (hmem q hq)
    rwa [hι.injective.extend_apply] at h

/-- A function constant on the preconnected sets off a pointed family is, off it, the sum of its
values at the basepoints times the indicators of their pieces. -/
theorem eq_sum_indicator {k d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {w : Fin k → S} {γ : Fin d → Circle → S} (hγ : INV.IsPointedFamily w γ) {a : S → ℝ}
    (ha : ∀ T : Set S, IsPreconnected T → T ⊆ (⋃ i, range (γ i))ᶜ → ∀ p ∈ T, ∀ q ∈ T, a p = a q)
    {q : S} (hq : q ∉ ⋃ i, range (γ i)) :
    a q = ∑ m, a (w m) *
      (((connectedComponentIn (⋃ i, range (γ i))ᶜ (w m)).indicator (fun _ => (1 : ℤ)) q : ℤ) : ℝ) := by
  classical
  obtain ⟨m₀, hm₀, huniq⟩ := hγ.component q hq
  have hmem : ∀ m, q ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ (w m) ↔ m = m₀ := fun m => by
    refine ⟨fun h => huniq m ?_, fun e => ?_⟩
    · show w m ∈ connectedComponentIn _ q
      rw [← connectedComponentIn_eq h]
      exact mem_connectedComponentIn (hγ.notMem m)
    · rw [e, ← connectedComponentIn_eq hm₀]
      exact mem_connectedComponentIn hq
  simp only [indicator_apply, hmem, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact ha _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _
    (mem_connectedComponentIn hq) _ hm₀

/-- The indicator of a piece off one family is constant on the components off both. -/
theorem indicator_piece_eq {S : Type*} [TopologicalSpace S] {A B : Set S} (u : S) {x : S}
    {y : S} (hy : y ∈ connectedComponentIn (A ∪ B)ᶜ x) :
    (connectedComponentIn Aᶜ u).indicator (fun _ => (1 : ℤ)) y =
      (connectedComponentIn Aᶜ u).indicator (fun _ => (1 : ℤ)) x :=
  indicator_connectedComponentIn_eq
    (connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left) hy)

open scoped Classical in
/-- **The index from potentials.**  A function with one value on every region that is, up to a
factor, the difference of functions constant on the pieces off either family has index twice the
sum of its values at the basepoints. -/
theorem index_of_potentials {F : D.Surface → ℤ}
    (hF : ∀ u ∉ circleSet D.lower ∪ circleSet D.upper,
      ∀ v ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ u, F v = F u)
    {r : ℝ} {a c : D.Surface → ℝ} (hr : r ≠ 0)
    (ha : ∀ T : Set D.Surface, IsPreconnected T → T ⊆ (circleSet D.lower)ᶜ →
      ∀ p ∈ T, ∀ q ∈ T, a p = a q)
    (hc : ∀ T : Set D.Surface, IsPreconnected T → T ⊆ (circleSet D.upper)ᶜ →
      ∀ p ∈ T, ∀ q ∈ T, c p = c q)
    (hac : ∀ q, q ∉ circleSet D.lower ∪ circleSet D.upper → r * F q = a q - c q)
    (x y : D.Generator) :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) F +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) F x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) F y.1 = 2 * ∑ m, (F (D.w m) : ℚ) := by
  have hcr := D.isCrossing_of_mem_points
  obtain ⟨px, hpx, hxeq⟩ := x.2.1
  obtain ⟨qx, hqx, hxeq'⟩ := x.2.2
  obtain ⟨py, hpy, hyeq⟩ := y.2.1
  obtain ⟨qy, hqy, hyeq'⟩ := y.2.2
  have hX : ∀ (u : D.Generator) (p : Fin D.d → D.Surface), SymmetricProductSpace.mk p = u.1 →
      ∀ i, IsCrossing (range ∘ D.lower) (range ∘ D.upper) (p i) := fun u p hp i =>
    hcr u (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩)
  have hpm : ∀ (A B : Fin D.d → Set D.Surface) (F : D.Surface → ℤ) (p : Fin D.d → D.Surface),
      pointMeasure A B F (SymmetricProductSpace.mk p) = ∑ i, pointMeasureAt A B F (p i) := by
    intro A B F p
    simp [pointMeasure, SymmetricProductSpace.points_mk, List.sum_ofFn]
  obtain ⟨σ, Z, sgn, ψ, -, hzero, -, hσa, -, hσb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper
  have hZ : ↑Z ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rintro q hq (h | h) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    · obtain ⟨ρ, hρ, e⟩ := hσa i t
      rw [(hzero _).2 hq] at e
      simp [hρ.ne', D.isCurveFamily_lower.velocity_ne_zero i t] at e
    · obtain ⟨ρ, hρ, e⟩ := hσb i t
      rw [(hzero _).2 hq] at e
      simp [hρ.ne', D.isCurveFamily_upper.velocity_ne_zero i t, Complex.exp_ne_zero] at e
  -- the real functional
  let Qd : (p : D.Surface) → (D.Surface → ℝ) → ℝ := fun p G =>
    if h : IsCrossing (range ∘ D.lower) (range ∘ D.upper) p then
      (∑ j, G (quadrantPoint (crossingChart h) j)) / 4 else 0
  let Φ : (D.Surface → ℝ) → ℝ := fun G =>
    (∑ q ∈ Z, (sgn q : ℝ) * G q) / 4 + ∑ i, Qd (px i) G + ∑ i, Qd (py i) G
  have hsample : ∀ G G' : D.Surface → ℝ,
      EqOn G G' (offCurves (range ∘ D.lower) (range ∘ D.upper)) → Φ G = Φ G' := by
    intro G G' h
    have hQd : ∀ p, Qd p G = Qd p G' := fun p => by
      simp only [Qd]
      split_ifs with hp
      · exact congrArg (· / 4) (Finset.sum_congr rfl fun j _ =>
          h (quadrantPoint_mem_offCurves (Classical.choose_spec hp) j))
      · rfl
    simp only [Φ, hQd, Finset.sum_congr rfl fun q (hq : q ∈ Z) =>
      congrArg ((sgn q : ℝ) * ·) (h (hZ hq))]
  have hlin : ∀ (v : Fin D.k → ℝ) (G : Fin D.k → D.Surface → ℝ),
      Φ (fun q => ∑ m, v m * G m q) = ∑ m, v m * Φ (G m) := by
    intro v G
    have hQd : ∀ p, Qd p (fun q => ∑ m, v m * G m q) = ∑ m, v m * Qd p (G m) := fun p => by
      simp only [Qd]
      split_ifs with hp
      · rw [Finset.sum_comm, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum, mul_div_assoc]
      · simp
    simp only [Φ, hQd, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div,
      mul_div_assoc']
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ Finset.sum_comm) Finset.sum_comm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => by ring
  have hsub : ∀ G G' : D.Surface → ℝ, Φ (fun q => G q - G' q) = Φ G - Φ G' := by
    intro G G'
    have hQd : ∀ p, Qd p (fun q => G q - G' q) = Qd p G - Qd p G' := fun p => by
      simp only [Qd]
      split_ifs with hp
      · rw [Finset.sum_sub_distrib, sub_div]
      · simp
    simp only [Φ, hQd, mul_sub, Finset.sum_sub_distrib, sub_div]
    ring
  have hsmul : ∀ (s : ℝ) (G : D.Surface → ℝ), Φ (fun q => s * G q) = s * Φ G := by
    intro s G
    have hQd : ∀ p, Qd p (fun q => s * G q) = s * Qd p G := fun p => by
      simp only [Qd]
      split_ifs with hp
      · rw [← Finset.mul_sum, mul_div_assoc]
      · simp
    simp only [Φ, hQd, ← Finset.mul_sum, mul_left_comm _ s, mul_div_assoc]
    ring
  -- on functions on the regions it is the index
  have hcast : ∀ F : D.Surface → ℤ, (∀ u ∉ circleSet D.lower ∪ circleSet D.upper,
      ∀ v ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ u, F v = F u) →
      Φ (fun q => (F q : ℝ)) = ((eulerMeasure (range ∘ D.lower) (range ∘ D.upper) F +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) F x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) F y.1 : ℚ) : ℝ) := by
    intro F hF
    have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R,
        F s = regionValue F R := by
      rintro R ⟨u, hu, rfl⟩ s hs
      have hne : (connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) u).Nonempty :=
        ⟨s, hs⟩
      rw [regionValue, dif_pos hne]
      exact (hF u hu s hs).trans (hF u hu _ hne.some_mem).symm
    have e := congrArg (fun n : ℚ => (n : ℝ)) (IND.sum_mul_eq_four_mul_eulerMeasure hreg hZ hsum)
    push_cast at e
    rw [← hxeq, ← hyeq, hpm, hpm]
    have hQd : ∀ p, Qd p (fun q => (F q : ℝ)) =
        ((pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) F p : ℚ) : ℝ) := fun p => by
      simp only [Qd, pointMeasureAt]
      split_ifs <;> simp
    simp only [Φ, hQd]
    push_cast
    rw [e]
    ring
  have hlower : ∀ m, Φ (fun q => (((connectedComponentIn (circleSet D.lower)ᶜ (D.w m)).indicator
      (fun _ => (1 : ℤ)) q : ℤ) : ℝ)) = 2 := by
    intro m
    have h := index_indicator_piece D.isOfType D.d_add_one D.d_pos D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper
      (INV.isPointedFamily_lower D) (x := px) (y := py)
      (fun i => ⟨hpx i, hX x px hxeq i⟩) (fun i => ⟨hpy i, hX y py hyeq i⟩) m
    rw [← hpm, ← hpm, hxeq, hyeq] at h
    rw [hcast _ fun u hu v hv => indicator_piece_eq (D.w m) hv]
    exact_mod_cast h
  have hupper : ∀ m, Φ (fun q => (((connectedComponentIn (circleSet D.upper)ᶜ (D.w m)).indicator
      (fun _ => (1 : ℤ)) q : ℤ) : ℝ)) = 2 := by
    intro m
    have h := index_indicator_piece D.isOfType D.d_add_one D.d_pos D.isCurveFamily_upper
      D.isCurveFamily_lower (Isotopy.crosses_swap D.crosses) D.contMDiff_upper D.contMDiff_lower
      (INV.isPointedFamily_upper D) (x := qx) (y := qy)
      (fun i => ⟨hqx i, isCrossing_exchange.2 (hX x qx hxeq' i)⟩)
      (fun i => ⟨hqy i, isCrossing_exchange.2 (hX y qy hyeq' i)⟩) m
    have hF : ∀ u ∉ circleSet D.lower ∪ circleSet D.upper,
        ∀ v ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ u,
          (connectedComponentIn (circleSet D.upper)ᶜ (D.w m)).indicator (fun _ => (1 : ℤ)) v =
            (connectedComponentIn (circleSet D.upper)ᶜ (D.w m)).indicator (fun _ => (1 : ℤ)) u := by
      intro u hu v hv
      rw [union_comm] at hv
      exact indicator_piece_eq (D.w m) hv
    simp only [eulerMeasure_exchange (a := range ∘ D.lower), pointMeasureAt_exchange
      (f := (connectedComponentIn (⋃ i, range (D.upper i))ᶜ (D.w m)).indicator fun _ => (1 : ℤ))
      (a := range ∘ D.lower) (b := range ∘ D.upper) hF] at h
    rw [← hpm, ← hpm, hxeq', hyeq'] at h
    rw [hcast _ hF]
    exact_mod_cast h
  have hP := hcast F hF
  -- evaluate the potentials
  have ea : Φ a = 2 * ∑ m, a (D.w m) := by
    rw [hsample a _ fun q hq => eq_sum_indicator (INV.isPointedFamily_lower D) ha
      (fun h => hq (Or.inl h)), hlin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mul_comm (2 : ℝ)]; exact congrArg _ (hlower m)
  have ec : Φ c = 2 * ∑ m, c (D.w m) := by
    rw [hsample c _ fun q hq => eq_sum_indicator (INV.isPointedFamily_upper D) hc
      (fun h => hq (Or.inr h)), hlin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mul_comm (2 : ℝ)]; exact congrArg _ (hupper m)
  have e1 : r * Φ (fun q => (F q : ℝ)) = Φ a - Φ c := by
    rw [← hsmul, ← hsub]
    exact hsample _ _ fun q hq => hac q hq
  have e2 : ∑ m, a (D.w m) - ∑ m, c (D.w m) = r * ∑ m, (F (D.w m) : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => (hac _ (D.w_notMem m)).symm
  rw [hP, ea, ec, ← mul_sub, e2, mul_left_comm] at e1
  have := mul_left_cancel₀ hr e1
  exact_mod_cast this

/-- **The index of a difference**: the indices of two classes with the same ends differ by the
index of the difference of their domains. -/
theorem maslovIndex_sub_eq_measures {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') {μ μ' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ') :
    ((μ' : ℚ) - μ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (f' - f) +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (f' - f) x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (f' - f) y.1 := by
  have hreg : ∀ {g : D.Surface → ℤ}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g →
      ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R, g s = regionValue g R :=
    fun hg R hR s hs => hg.eqOn_region
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hR hs
  have he := HS.eulerMeasure_combination D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper (hreg hf') (hreg hf) 1 (-1)
  rw [one_smul, neg_one_zsmul, ← sub_eq_add_neg] at he
  have hp : ∀ z : SymmetricProductSpace D.Surface D.d,
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (f' - f) z =
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f' z -
          pointMeasure (range ∘ D.lower) (range ∘ D.upper) f z := fun z => by
    simp only [pointMeasure, ← Multiset.sum_map_sub]
    congr 1
    refine Multiset.map_congr rfl fun p _ => ?_
    unfold pointMeasureAt
    split_ifs
    · simp only [Pi.sub_apply, Int.cast_sub, Finset.sum_sub_distrib, sub_div]
    · simp
  rw [he, hp, hp, D.maslovIndex_eq_measures x y hμ hf, D.maslovIndex_eq_measures x y hμ' hf']
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  ring

/-- **The index of a periodic domain**: on a diagram of a manifold all whose maps to the circle
have logarithms it is twice the sum of the values at the basepoints. -/
theorem index_periodicDomain (hD : D.IsDiagramOf o) (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u)
    (hφ : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) P φ) (x y : D.Generator) :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) φ +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) φ x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) φ y.1 = 2 * ∑ m, (φ (D.w m) : ℚ) := by
  obtain ⟨r, a, c, hr, ha, hc, hac⟩ := exists_surface_potentials hD hM hφ
  exact index_of_potentials
    (fun u hu v hv => DomainBoundary.eq_on_regions_of_isPeriodicDomain hφ u hu v hv) hr ha hc hac x y

/-- **The index of a periodic domain when the circles span** is twice the sum of the values at
the basepoints. -/
theorem index_periodicDomain_of_isSpanned (hD : D.IsSpanned)
    (hφ : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) P φ) (x y : D.Generator) :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) φ +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) φ x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) φ y.1 = 2 * ∑ m, (φ (D.w m) : ℚ) := by
  obtain ⟨a, c, ha, hc, hac⟩ := exists_potentials_of_isSpanned hD hφ
  exact index_of_potentials
    (fun u hu v hv => DomainBoundary.eq_on_regions_of_isPeriodicDomain hφ u hu v hv) one_ne_zero
    ha hc (fun q hq => (one_mul _).trans (hac q hq)) x y

end FloerAnalysis.Link
