/-
Maps of the disc that are close to each other and have their edges on the same tori are homotopic
through such maps.
-/
import Canon.Lemmas.FloerAnalysis.CPT.CloseArcs
import Canon.Lemmas.FloerAnalysis.TRI.Pinch

/-!
# Close maps of a polygon

In a compact manifold with finitely many embedded tori, let two maps of the disc be pointwise
close, send each of finitely many closed arcs that cover the circle into the torus of that arc,
and agree where two arcs meet.  Then the segment between them, corrected over each arc by the
retraction onto its torus and coned to the centre of the disc, is a homotopy that keeps the arcs
in their tori.  So the homotopy class of a polygon with any number of edges is locally constant.

## Main results

* `FloerAnalysis.CloseMaps.exists_nhds`: the homotopy for nearby maps.
* `FloerAnalysis.CloseMaps.exists_nhds_tori`, `FloerAnalysis.CloseMaps.exists_nhds_torus`: the
  case of embedded tori, and of the tori of curve families in a model of the symmetric product.
* `FloerAnalysis.CloseMaps.JoinsCloseMaps.homotopicWith`: nearby maps with one boundary
  condition are homotopic with it; so the class is locally constant.
-/

noncomputable section

namespace FloerAnalysis.CloseMaps

open Set Metric Topology Filter unitInterval FloerAnalysis.CPT

section Cone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cone over a map of the circle with values in a vector space: `‖z‖` times its value at
`z / ‖z‖`. -/
def circleCone (C : I × sphere (0 : ℂ) 1 → V) (τ : I) (z : ℂ) : V :=
  if h : z = 0 then 0 else ‖z‖ • C (τ, ⟨‖z‖⁻¹ • z, by
    simp [norm_ne_zero_iff.2 h]⟩)

/-- On the circle the cone is the map itself. -/
theorem circleCone_of_norm_eq_one (C : I × sphere (0 : ℂ) 1 → V) (τ : I) {z : ℂ} (hz : ‖z‖ = 1) :
    circleCone C τ z = C (τ, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩) := by
  have h : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  simp only [circleCone, dif_neg h, hz, one_smul, inv_one]

/-- The cone is bounded by the bound of the map. -/
theorem norm_circleCone_le {C : I × sphere (0 : ℂ) 1 → V} {ε : ℝ} (hε : 0 ≤ ε)
    (hC : ∀ a, ‖C a‖ ≤ ε) (τ : I) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖circleCone C τ z‖ ≤ ε := by
  unfold circleCone
  split_ifs with h
  · simpa using hε
  · rw [norm_smul, norm_norm]
    exact (mul_le_mul hz (hC _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The cone over a continuous map is continuous. -/
theorem continuous_circleCone {C : I × sphere (0 : ℂ) 1 → V} (hC : Continuous C) :
    Continuous fun a : I × closedBall (0 : ℂ) 1 => circleCone C a.1 a.2 := by
  obtain ⟨M, hM⟩ := (isCompact_range hC.norm).bddAbove
  have hM' : ∀ a, ‖C a‖ ≤ max M 0 := fun a => (hM (mem_range_self a)).trans (le_max_left _ _)
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases ha : (a.2 : ℂ) = 0
  · have h0 : circleCone C a.1 a.2 = 0 := dif_pos ha
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun b : I × closedBall (0 : ℂ) 1 => max M 0 * ‖(b.2 : ℂ)‖)
      (fun b => ?_) ?_
    · unfold circleCone
      split_ifs with h
      · simp [h]
      · rw [norm_smul, norm_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM' _) (norm_nonneg _)
    · have h : Continuous fun b : I × closedBall (0 : ℂ) 1 => max M 0 * ‖(b.2 : ℂ)‖ := by fun_prop
      simpa [ha] using h.tendsto a
  · set N : Set (I × closedBall (0 : ℂ) 1) := {b | (b.2 : ℂ) ≠ 0} with hNdef
    have hN : IsOpen N := isOpen_ne_fun (by fun_prop) continuous_const
    have hon : ContinuousOn (fun b : I × closedBall (0 : ℂ) 1 => circleCone C b.1 b.2) N := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : N.domRestrict (fun b : I × closedBall (0 : ℂ) 1 => circleCone C b.1 b.2) =
          fun b : N => ‖(b.1.2 : ℂ)‖ • C (b.1.1, ⟨‖(b.1.2 : ℂ)‖⁻¹ • (b.1.2 : ℂ), by
            simp [norm_ne_zero_iff.2 (b.2 : (b.1.2 : ℂ) ≠ 0)]⟩) :=
        funext fun b => dif_neg b.2
      rw [he]
      have hn : Continuous fun b : N => ‖(b.1.2 : ℂ)‖ := by fun_prop
      refine hn.smul (hC.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk ((hn.inv₀ fun b => ?_).smul (by fun_prop)) _)))
      exact norm_ne_zero_iff.2 b.2
    exact hon.continuousAt (hN.mem_nhds ha)

end Cone

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {ι : Type*} [Finite ι] {T : ι → Set X}

/-- The neighbourhood `N` of the diagonal joins close maps: two maps of the disc that are
`N`-close at every point, send each closed set `A i` of a cover of the circle into `T i` and agree
where two of these meet are joined by a homotopy with every `A i` in `T i` that stays put at the
points of the circle where they agree. -/
def JoinsCloseMaps {X ι : Type*} [TopologicalSpace X] (T : ι → Set X) (N : Set (X × X)) : Prop :=
  ∀ (u v : C(closedBall (0 : ℂ) 1, X)) (A : ι → Set (closedBall (0 : ℂ) 1)),
    (∀ i, IsClosed (A i)) → (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ i, z ∈ A i) →
    (∀ i, MapsTo u (A i) (T i)) → (∀ i, MapsTo v (A i) (T i)) →
    (∀ i j, i ≠ j → ∀ z ∈ A i ∩ A j, u z = v z) → (∀ z, (u z, v z) ∈ N) →
    ∃ H : ContinuousMap.Homotopy u v, ∀ (τ : I) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ i, z ∈ A i → H (τ, z) ∈ T i) ∧ (u z = v z → H (τ, z) = u z)

/-- **Close maps are homotopic relative to their edges.**  Let `e : X → V` have a continuous left
inverse near its image and let each `ρ i` be a retraction near `e '' T i` onto it.  Then some open
neighbourhood of the diagonal joins close maps. -/
theorem exists_nhds {e : X → V} (he : Continuous e) {r : V → X} {U : Set V} (hU : IsOpen U)
    (hr : ContinuousOn r U) (hmem : ∀ x, e x ∈ U) (hinv : ∀ x, r (e x) = x)
    (hT : ∀ i, IsClosed (T i)) (ρ : ι → C(V, V)) {W : ι → Set V} (hW : ∀ i, IsOpen (W i))
    (hTW : ∀ i, MapsTo e (T i) (W i)) (hρ : ∀ i, MapsTo (ρ i) (W i) (e '' T i))
    (hfix : ∀ i, ∀ x ∈ T i, ρ i (e x) = e x) :
    ∃ N : Set (X × X), IsOpen N ∧ (∀ x, (x, x) ∈ N) ∧ JoinsCloseMaps T N := by
  classical
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range he).exists_thickening_subset_open hU
    (range_subset_iff.2 hmem)
  have hline : ∀ (t : ℝ) (a : V), affinePoint t a a = a := fun t a => by
    rw [affinePoint, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨G, hG⟩ : ∃ G : Set (I × X × X), G =
      {a | ‖affinePoint (a.1 : ℝ) (e a.2.1) (e a.2.2) - e a.2.1‖ < ε / 2} ∩
        ⋂ i, ({a | a.2.1 ∈ (T i)ᶜ} ∪ {a | a.2.2 ∈ (T i)ᶜ} ∪
          {a | affinePoint (a.1 : ℝ) (e a.2.1) (e a.2.2) ∈ W i ∧
            ‖ρ i (affinePoint (a.1 : ℝ) (e a.2.1) (e a.2.2)) -
              affinePoint (a.1 : ℝ) (e a.2.1) (e a.2.2)‖ < ε / 2}) := ⟨_, rfl⟩
  have hL : Continuous fun a : I × X × X => affinePoint (a.1 : ℝ) (e a.2.1) (e a.2.2) := by
    unfold affinePoint
    fun_prop
  have hGopen : IsOpen G := by
    rw [hG]
    refine (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun i => ?_)
    exact (((hT i).isOpen_compl.preimage (by fun_prop)).union
      ((hT i).isOpen_compl.preimage (by fun_prop))).union
      (((hW i).preimage hL).inter
        (isOpen_lt (((ρ i).continuous.comp hL).sub hL).norm continuous_const))
  have hdiag : ∀ x : X, ∀ t : I, (t, x, x) ∈ G := fun x t => by
    rw [hG]
    refine ⟨by simpa [hline] using half_pos hε, mem_iInter.2 fun i => ?_⟩
    by_cases hx : x ∈ T i
    · exact Or.inr ⟨by simpa [hline] using hTW i hx,
        by simpa [hline, hfix i x hx] using half_pos hε⟩
    · exact Or.inl (Or.inl hx)
  refine ⟨{a | ∀ t, (t, a) ∈ G}, CPT.isOpen_setOf_forall_mem hGopen, hdiag,
    fun u v A hA hcov hu hv hpin hN => ?_⟩
  -- the affine homotopy
  set L : I → closedBall (0 : ℂ) 1 → V := fun τ z => affinePoint (τ : ℝ) (e (u z)) (e (v z))
    with hLdef
  have hLc : Continuous fun a : I × closedBall (0 : ℂ) 1 => L a.1 a.2 := by
    rw [hLdef]
    unfold affinePoint
    fun_prop
  have hclose : ∀ τ z, ‖L τ z - e (u z)‖ < ε / 2 := fun τ z => by
    have h := hN z τ
    rw [hG] at h
    exact h.1
  have harc : ∀ τ z i, z ∈ A i → L τ z ∈ W i ∧ ‖ρ i (L τ z) - L τ z‖ < ε / 2 :=
    fun τ z i hz => by
      have h := hN z τ
      rw [hG] at h
      obtain (h' | h') | h' := mem_iInter.1 h.2 i
      · exact absurd (hu i hz) h'
      · exact absurd (hv i hz) h'
      · exact h'
  -- the correction on the circle
  set disc : sphere (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
    fun z => ⟨z, sphere_subset_closedBall z.2⟩ with hdisc
  have hchoice : ∀ z : sphere (0 : ℂ) 1, ∃ i, disc z ∈ A i :=
    fun z => hcov _ (mem_sphere_zero_iff_norm.1 z.2)
  choose idx hidx using hchoice
  set C : I × sphere (0 : ℂ) 1 → V :=
    fun a => ρ (idx a.2) (L a.1 (disc a.2)) - L a.1 (disc a.2) with hCdef
  have hagree : ∀ (τ : I) (z : closedBall (0 : ℂ) 1) (i : ι), z ∈ A i → u z = v z →
      ρ i (L τ z) - L τ z = 0 := fun τ z i hz huv => by
    rw [show L τ z = e (u z) by simp only [hLdef, ← huv, hline], hfix i _ (hu i hz), sub_self]
  have hCeq : ∀ (τ : I) (z : sphere (0 : ℂ) 1) i, disc z ∈ A i →
      C (τ, z) = ρ i (L τ (disc z)) - L τ (disc z) := fun τ z i hz => by
    by_cases hij : idx z = i
    · simp only [hCdef, hij]
    · have huv := hpin _ _ hij (disc z) ⟨hidx z, hz⟩
      simp only [hCdef]
      rw [hagree τ _ _ (hidx z) huv, hagree τ _ _ hz huv]
  have hCc : Continuous C := by
    rw [← continuousOn_univ]
    have hu' : (univ : Set (I × sphere (0 : ℂ) 1)) = ⋃ i, {a | disc a.2 ∈ A i} :=
      (eq_univ_of_forall fun a => mem_iUnion.2 ⟨idx a.2, hidx a.2⟩).symm
    have hd : Continuous disc := Continuous.subtype_mk continuous_subtype_val _
    rw [hu']
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => (hA i).preimage (hd.comp continuous_snd)) fun i => ?_
    have hLa : Continuous fun a : I × sphere (0 : ℂ) 1 => L a.1 (disc a.2) :=
      hLc.comp (continuous_fst.prodMk (hd.comp continuous_snd))
    exact (((ρ i).continuous.comp hLa).sub hLa).continuousOn.congr fun a ha => hCeq a.1 a.2 i ha
  have hCle : ∀ a, ‖C a‖ ≤ ε / 2 := fun a => (harc _ _ _ (hidx a.2)).2.le
  -- the homotopy
  set E : I × closedBall (0 : ℂ) 1 → V := fun a => L a.1 a.2 + circleCone C a.1 a.2 with hEdef
  have hEU : ∀ a, E a ∈ U := fun a => by
    refine hεU (mem_thickening_iff.2 ⟨e (u a.2), mem_range_self _, ?_⟩)
    rw [dist_eq_norm, hEdef]
    calc ‖L a.1 a.2 + circleCone C a.1 a.2 - e (u a.2)‖
        = ‖(L a.1 a.2 - e (u a.2)) + circleCone C a.1 a.2‖ := by rw [sub_add_eq_add_sub]
      _ ≤ ‖L a.1 a.2 - e (u a.2)‖ + ‖circleCone C a.1 a.2‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hclose _ _)
          (norm_circleCone_le (half_pos hε).le hCle _ (mem_closedBall_zero_iff.1 a.2.2))
      _ = ε := add_halves ε
  have hend : ∀ (τ : I), (τ : ℝ) = 0 ∨ (τ : ℝ) = 1 → ∀ z : ℂ, circleCone C τ z = 0 := by
    intro τ hτ z
    unfold circleCone
    split_ifs with h
    · rfl
    · refine smul_eq_zero_of_right _ ?_
      set ζ : sphere (0 : ℂ) 1 := ⟨‖z‖⁻¹ • z, by simp [norm_ne_zero_iff.2 h]⟩
      simp only [hCdef, hLdef, affinePoint]
      rcases hτ with hτ | hτ
      · simp [hτ, hfix _ _ (hu _ (hidx ζ))]
      · simp [hτ, hfix _ _ (hv _ (hidx ζ))]
  have hbdry : ∀ (τ : I) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) i, z ∈ A i →
      E (τ, z) = ρ i (L τ z) := fun τ z hz i hi => by
    simp only [hEdef, circleCone_of_norm_eq_one _ _ hz]
    rw [hCeq τ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ i (by simpa [hdisc] using hi)]
    simp [hdisc]
  refine ⟨{ toFun := fun a => r (E a)
            continuous_toFun := hr.comp_continuous (hLc.add (continuous_circleCone hCc)) hEU
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }, fun τ z hz => ⟨fun i hi => ?_, fun huv => ?_⟩⟩
  · simp [hEdef, hend (0 : I) (Or.inl (by simp)) (z : ℂ), hLdef, affinePoint, hinv]
  · simp [hEdef, hend (1 : I) (Or.inr (by simp)) (z : ℂ), hLdef, affinePoint, hinv]
  · change r (E (τ, z)) ∈ T i
    obtain ⟨x, hx, hxe⟩ := hρ i (harc τ z i hi).1
    rw [hbdry τ z hz i hi, ← hxe, hinv]
    exact hx
  · change r (E (τ, z)) = u z
    obtain ⟨i, hi⟩ := hcov z hz
    rw [hbdry τ z hz i hi, show L τ z = e (u z) by simp only [hLdef, ← huv, hline],
      hfix i _ (hu i hi), hinv]

section Tori

open scoped Manifold ContDiff

/-- Finitely many embedded tori in a compact manifold have such a neighbourhood. -/
theorem exists_nhds_tori {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] [T2Space Y] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (f : ∀ i, C(κ i → Circle, Y)) (hf : ∀ i, Function.Injective (f i)) :
    ∃ N : Set (Y × Y), IsOpen N ∧ (∀ y, (y, y) ∈ N) ∧ JoinsCloseMaps (fun i => range (f i)) N := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨univ, isOpen_univ, isEmptyElim, fun u _ _ _ _ _ _ _ _ =>
      isEmptyElim (u ⟨0, by simp⟩)⟩
  obtain ⟨n, ⟨L⟩⟩ : ∃ n, Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨Module.finrank ℝ E, ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩⟩
  obtain ⟨N, e, U, r, he, hU, hr, hmem, hinv⟩ := exists_retraction_manifold (X := Y) L
  have hinj : Function.Injective e := Function.LeftInverse.injective hinv
  choose ρ W hW hTW hρ hfix using fun i =>
    exists_retraction_torus ((⟨e, he⟩ : C(Y, _)).comp (f i)) (hinj.comp (hf i))
  refine exists_nhds he hU hr hmem hinv (fun i => (isCompact_range (f i).continuous).isClosed) ρ
    hW (fun i => ?_) (fun i v hv => ?_) fun i => ?_
  · rintro _ ⟨z, rfl⟩
    exact hTW i ⟨z, rfl⟩
  · rw [← range_comp]
    exact hρ i hv
  · rintro _ ⟨z, rfl⟩
    exact hfix i _ ⟨z, rfl⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y] {q : (Fin d → S) → Y}

open HeegaardFloer HeegaardFloer.CurveFamily in
/-- The tori of finitely many curve families in a compact model of the symmetric product have
such a neighbourhood. -/
theorem exists_nhds_torus [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y] [CompactSpace Y] [T2Space Y]
    (hq : Continuous q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' → ∃ π : Equiv.Perm (Fin d), p' = p ∘ π)
    {c : ι → Fin d → Circle → S} (hc : ∀ i, IsCurveFamily (c i)) :
    ∃ N : Set (Y × Y), IsOpen N ∧ (∀ y, (y, y) ∈ N) ∧
      JoinsCloseMaps (fun i => torus.model q fun k => range (c i k)) N := by
  choose f hf hrange using fun i => exists_torusMap hq hfib (hc i)
  simp only [← hrange]
  exact exists_nhds_tori (E := Fin d → ℂ) f hf

end Tori

namespace JoinsCloseMaps

variable {Y : Type*} [TopologicalSpace Y] {κ : Type*} {T' : κ → Set Y} {N : Set (Y × Y)}
  {B : closedBall (0 : ℂ) 1 → Set Y} {u v : C(closedBall (0 : ℂ) 1, Y)}

/-- Nearby maps with a boundary condition that is given on each arc by the set of that arc and is
one point where two arcs meet are homotopic with it. -/
theorem homotopicWith (h : JoinsCloseMaps T' N) (A : κ → Set (closedBall (0 : ℂ) 1))
    (hA : ∀ i, IsClosed (A i)) (hcirc : ∀ i, ∀ z ∈ A i, ‖(z : ℂ)‖ = 1)
    (hcov : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ i, z ∈ A i)
    (hAB : ∀ i, ∀ z ∈ A i, B z ⊆ T' i)
    (hBA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (B z).Subsingleton ∨ ∃ i, z ∈ A i ∧ T' i ⊆ B z)
    (hmeet : ∀ i j, i ≠ j → ∀ z ∈ A i ∩ A j, (B z).Subsingleton)
    (hu : BoundaryIn B u) (hv : BoundaryIn B v) (hN : ∀ z, (u z, v z) ∈ N) :
    ContinuousMap.HomotopicWith u v (BoundaryIn B) := by
  obtain ⟨H, hH⟩ := h u v A hA hcov (fun i z hz => hAB i z hz (hu z (hcirc i z hz)))
    (fun i z hz => hAB i z hz (hv z (hcirc i z hz)))
    (fun i j hij z hz => hmeet i j hij z hz (hu z (hcirc i z hz.1)) (hv z (hcirc i z hz.1))) hN
  refine ⟨{ toHomotopy := H, prop' := fun τ z hz => ?_ }⟩
  change H (τ, z) ∈ B z
  obtain hs | ⟨i, hi, hiB⟩ := hBA z hz
  · rw [(hH τ z hz).2 (hs (hu z hz) (hv z hz))]
    exact hu z hz
  · exact hiB ((hH τ z hz).1 i hi)

end JoinsCloseMaps

/-- The maps that are close to a given one at every point form a neighbourhood of it in the
topology of uniform convergence. -/
theorem eventually_forall_mem {Y : Type*} [TopologicalSpace Y] {N : Set (Y × Y)} (hN : IsOpen N)
    (hdiag : ∀ y, (y, y) ∈ N) (u : C(closedBall (0 : ℂ) 1, Y)) :
    ∀ᶠ v in 𝓝 u, ∀ z, (u z, v z) ∈ N := by
  have hc : Continuous fun a : C(closedBall (0 : ℂ) 1, Y) × closedBall (0 : ℂ) 1 =>
      (u a.2, a.1 a.2) :=
    (u.continuous.comp continuous_snd).prodMk continuous_eval
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (w : C(closedBall (0 : ℂ) 1, Y)) z => (u z, w z) ∈ N) (x₀ := u)
    fun z _ => hc.continuousAt.eventually_mem (hN.mem_nhds (x := (u z, u z)) (hdiag _))]
    with w hw z using hw z (mem_univ z)

end FloerAnalysis.CloseMaps
