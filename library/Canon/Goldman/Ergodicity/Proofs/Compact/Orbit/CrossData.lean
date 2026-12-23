/-
A good set of handles and an open set of tuples with the local step on their crosses.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.BoxFibres
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CentralizerFields
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossLocal
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullDense
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.GoodIrreducible

/-!
# The data of the crosses

Over the product `k` of the lifted commutators there are an open set of good pairs and an open
set of tuples of regular values, met by good pairs and with full fibres up to conjugation, such
that almost every class lies over them with all its handles good.  An invariant set is null or
conull near every class over them with all handles but one good: a conjugate has a full point in
its fibre.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_crossData`
-/

open Filter Function MeasureTheory Metric Module Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {n : ℕ} (hn : 1 ≤ n) (e : π ≃* SurfaceGroup (n + 1))
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y)
  (hB : ∀ (h : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {z : π × π →₀ ℤ}
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ z.support, (z ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B z (centralLocus π G) ν)
  (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  (hval : ∀ e' : π ≃* SurfaceGroup (n + 1), ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
        r * Goldman.handleSum (surfaceA (n + 1)) (surfaceB (n + 1))
          fun a b => f (e'.symm a) (e'.symm b))
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [SimplyConnectedSpace P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hj : Continuous j) (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  (hcconj : ∀ (h : P) (h' : G), p h = h' → ∀ a b,
    c (h' * a * h'⁻¹) (h' * b * h'⁻¹) = h * c a b * h⁻¹)
  (hfib : ∀ g, 1 ≤ g → ∀ k : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
    (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}))
  (k : P)

include hn hBc hB hsym hpos hcyc hν hfin hsq hval hι hinj hu hp hj hjp hc hcomm hcconj hfib in
/-- **The data of the crosses.**  A good open set `O` of pairs and an open set `R` of tuples of
regular values met by it: almost every class over `k` lies over `R` with all handles in `O`, and
an invariant set of classes is null or conull near each one over `R` with all handles but one in
`O`. -/
theorem exists_crossData
    {A : Set (HomConj π G)}
    (hA : letI := homConjTopology π G; letI : MeasurableSpace (HomConj π G) := borel _
      MeasurableSet A)
    (hAinv : ∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A = A) :
    ∃ (O : Set (G × G)) (R : Set (Fin n → P)), IsOpen O ∧ IsOpen R ∧
      (∀ M ∈ R, ∀ i : Fin (n + 1), ∀ y, y = (Fin.snoc M ((List.ofFn M).prod⁻¹ * k) :
          Fin (n + 1) → P) i →
        (∀ a b, c a b = y → ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
          x ∈ centerSubmodule 𝓘(ℝ, E) G) ∧ ∃ a b, (a, b) ∈ O ∧ c a b = y) ∧
      ν (HomConj.mk '' {φ ∈ {φ : π →* G |
          (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} |
        (fun (φ : π →* G) (i : Fin n) =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) φ ∉ R ∨
          ∃ i, (genValues e φ (.inl i), genValues e φ (.inr i)) ∉ O}) = 0 ∧
      ∀ φ ∈ {φ : π →* G |
          (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k},
        (fun (φ : π →* G) (i : Fin n) =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) φ ∈ R →
        (∃ i, ∀ l, l ≠ i → (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O) →
        letI := homConjTopology π G
        ∃ Q, IsOpen Q ∧ HomConj.mk φ ∈ Q ∧ (ν (Q ∩ A) = 0 ∨ ν (Q \ A) = 0) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  obtain ⟨r, hr, hv⟩ := hval e
  obtain ⟨Λ, hΛa, hΛ, hΛreg, hΛzero⟩ := exists_centralizerFields (E := E) hι hinj hu Bc hB hsym hpos
  obtain ⟨O, O₁, -, hO₁, hsub, hO₁null, hOinv, hO₁inv, hrot, hirr, hgood⟩ :=
    exists_isOpen_goodHandle_irreducible hι hinj hu Bc hB hsym hpos hΛa hΛ
      (fun k hk => (hΛreg k hk).1) hΛzero μ
  obtain ⟨R₀, hR₀, -, hR₀reg, hR₀null⟩ := exists_regularLabel hB hsym hpos hι hinj e B hBc
    hcyc centralLocus_subset_minimal (isOpen_centralLocus_of_compact (E := E) π) hν hr hv μ hn hp
    hjp hc hcomm hcconj k hO₁ hO₁null hO₁inv fun a b hab => hirr a b (hsub hab)
  -- the entries of a representation over `R₀` are regular values
  have hentry : ∀ φ : π →* G,
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k →
      (fun i : Fin n => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈
        R₀ → ∀ i a b, c a b = c (genValues e φ (.inl i)) (genValues e φ (.inr i)) →
          ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y →
            y ∈ centerSubmodule 𝓘(ℝ, E) G := fun φ hk hR i =>
    (hR₀reg _ hR i _ (congrFun ((prod_eq_and_init_eq_iff k).1 ⟨hk, rfl⟩) i)).1
  have hconn := isPreconnected_setOf_commutatorLift_eq (c := c) hfib
  have hev : Continuous fun y : Fin (n + 1) ⊕ Fin (n + 1) → G => ι ∘ y :=
    continuous_pi fun s => hι.comp (continuous_apply s)
  obtain ⟨k₁, l₁, hboxes⟩ := exists_boxes hι hinj e (F := liftValues ι c) hc hcomm
    (fun y => liftValues_comp hinj c y) Bc hB hsym hpos (by omega)
  have hflow : ∀ i, AnalyticOnNhd ℝ
      (fun q : ℝ × (Fin (n + 1) ⊕ Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) =>
        pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) i q.1 q.2) univ :=
    analyticOnNhd_pairFlow fun v M _ =>
      ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M (mem_univ M))
  obtain ⟨R, hRR₀, hR, hRnull, hRfull⟩ := exists_fullTuples e B hBc hB hsym hpos hcyc hν hr hv hι
    hinj hp hjp hc hcomm hcconj hconn k hflow pairFlow_zero
    (pairFlow_neg_pairFlow (star_repDeriv hι hinj hu)) hev
    (pairFlow_mem_range hι hinj hu e hΛ) (fun y => liftValues_comp hinj c y) hR₀
    (fun φ hk hR i => hentry φ hk hR i _ _ rfl)
    (fun φ hφ => by
      obtain ⟨δ, τ, -, χ, W, -, -, hW, hb, hs, hvel, -, -, hright, -⟩ := hboxes φ hφ
      refine ⟨τ, χ, W, ball 0 δ, ball 0 δ, hW, hb, fun y hy γ => hs γ y (by
        rwa [← ball_prod_same]), fun y hy u hu => ?_, hright⟩
      obtain ⟨w, hw, -⟩ := hvel y (by rwa [← ball_prod_same]) u hu
      exact ⟨w, fun γ => (hw γ).symm⟩)
    fun U => exists_mem_isFullAt_fibre hn e hB hsym hpos hι hinj hu hΛa hΛ
      (fun k hk => (hΛreg k hk).1) hΛzero hp hj hjp hc hcomm hconn (k := k) (U := U)
  refine ⟨O₁, R, hO₁, hR, fun M hM => hR₀reg M (hRR₀ hM), ?_, fun φ hφ hφR ⟨i, hi⟩ => ?_⟩
  · refine measure_mono_null (image_mono ?_)
      (image_union .. ▸ measure_union_null hR₀null hRnull)
    rintro φ ⟨hk, h⟩
    by_cases h₀ : (fun i : Fin n =>
        c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈ R₀
    · exact h.elim (fun h => .inr ⟨hk, h₀, h⟩) fun h => .inl ⟨hk, .inr h⟩
    · exact .inl ⟨hk, .inl h₀⟩
  obtain ⟨h, hk, hR₀φ, hfull⟩ := hRfull φ hφ hφR
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  rw [show HomConj.mk φ = HomConj.mk (conjHom h φ) from homConj_mk_eq_iff.2 ⟨h, rfl⟩]
  refine exists_isOpen_null_or_conull_of_cross e B hBc hB hsym hpos (by omega) hcyc hν hval hfin
    hsq hι hinj hu hΛa hΛ hΛreg hΛzero hc hcomm hO₁ hsub hOinv hrot hirr hgood
    (U := Fin (n + 1) → EuclideanSpace ℝ (Fin k₁)) (M := EuclideanSpace ℝ (Fin l₁))
    (fun ψ hψ => ?_)
    (fun ψ =>
      isPreconnected_setOf_range_eq e j hcomm hconn hev (fun y => liftValues_comp hinj c y) ψ)
    (hentry _ hk hR₀φ) (k₀ := i) (fun l hl => hO₁inv _ _ h (hi l hl)) hfull hA
    fun β => Filter.EventuallyEq.of_eq (hAinv β)
  obtain ⟨δ, τ, C, χ, W, hδ, h0, -, hb, hs, hvel, hC, hker, -⟩ := hboxes ψ hψ
  have hdim := fun (y : (Fin (n + 1) → EuclideanSpace ℝ (Fin k₁)) × EuclideanSpace ℝ (Fin l₁))
      (hy : y ∈ ball 0 δ) (i : Fin (n + 1)) =>
    finrank_ker_handleMap_eq_of_boxChart e hC hs hker hy i
  refine ⟨δ, τ, C, W, χ, hδ, h0, hs, fun y hy u hu => ?_, hC, fun y hy i => ?_, hb⟩
  · obtain ⟨w, hw, -⟩ := hvel y hy u hu
    exact ⟨w, fun γ => (hw γ).symm⟩
  · rw [hdim y hy i, ← hdim 0 (mem_ball_self hδ) i, h0,
      finrank_ker_handleMap_of_fixed_le_center Bc hB hsym hpos (hψ i)]

end Goldman.CompactErgodicity.Orbit
