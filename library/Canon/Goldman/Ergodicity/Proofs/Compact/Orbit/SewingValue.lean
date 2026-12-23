/-
One kind of values near a value at which the sewing rates span.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CentralFamily
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CriticalNull
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossGluing
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossTuples
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingSections

/-!
# One kind of values near a sewing value

In a box over the values let two open sets of values fill almost every parameter, a set keeping
the parameters over the first and missing those over the second up to null sets.  If off a set that
neither disconnects a neighbourhood nor fills a part of it motions keep the set with rates that
span the values, then near the base value only one of the two kinds occurs.

## Main results

* `Goldman.CompactErgodicity.Orbit.disjoint_or_disjoint_of_slice_rates`: one kind only.
* `Goldman.CompactErgodicity.Orbit.exists_nhds_one_kind_of_box`: the same for the tuples of
  lifted commutators in a box of representations.
-/

open MeasureTheory Set Filter Function Module Metric LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

section Box

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] {ρ : Measure U} [ρ.IsAddHaarMeasure]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K] {lam : Measure K} [lam.IsAddHaarMeasure]

/-- **One kind of values.**  Let `Φ` and `Ψ` be open sets of values filling almost every parameter
over `B`, let `A` fill the first and miss the second almost everywhere, and let motions keep `A`
with rates spanning the values over a preconnected dense part of `B`.  Then `B` misses `Φ` or
misses `Ψ`. -/
theorem disjoint_or_disjoint_of_slice_rates {κ : Type*} {B S Φ Ψ : Set K} (hB : IsOpen B)
    (hBS : IsPreconnected (B \ S)) (hdense : B ⊆ closure (B \ S)) (hΦ : IsOpen Φ) (hΨ : IsOpen Ψ)
    {O : Set (U × K)} (hO : IsOpen O) (hOB : ∀ μ ∈ B, ∃ u, (u, μ) ∈ O) {A : Set (U × K)}
    (hfill : (ρ.prod lam) {x ∈ O | x.2 ∉ Φ ∪ Ψ} = 0)
    (hΦA : (ρ.prod lam) {x ∈ O | x.2 ∈ Φ ∧ x ∉ A} = 0)
    (hΨA : (ρ.prod lam) {x ∈ O | x.2 ∈ Ψ ∧ x ∈ A} = 0) {s : κ → ℝ × U × K → U × K}
    (hs : ∀ i, ∀ x ∈ O, ContDiffAt ℝ 1 (s i) (0, x))
    (hs0 : ∀ i, ∀ x ∈ O, ∀ᶠ y in 𝓝 x, s i (0, y) = y)
    (hnull : ∀ i, ∀ x ∈ O, ∃ N ∈ 𝓝 x, ∀ᶠ t in 𝓝 (0 : ℝ),
      (ρ.prod lam) {y ∈ N | ¬(s i (t, y) ∈ A ↔ y ∈ A)} = 0)
    (hspan : ∀ μ ∈ B \ S, ∀ f : K →ₗ[ℝ] ℝ,
      (∀ i u, (u, μ) ∈ O → f (fderiv ℝ (s i) (0, u, μ) (1, 0)).2 = 0) → f = 0) :
    Disjoint B Φ ∨ Disjoint B Ψ := by
  have hA : (ρ.prod lam) {x ∈ O | ¬(x ∈ A ↔ x.2 ∈ Φ)} = 0 := by
    refine measure_mono_null ?_ (measure_union_null hΦA (measure_union_null hΨA hfill))
    rintro x ⟨hx, hne⟩
    by_cases hxΦ : x.2 ∈ Φ
    · exact .inl ⟨hx, hxΦ, fun h => hne ⟨fun _ => hxΦ, fun _ => h⟩⟩
    have hxA : x ∈ A := by_contra fun h => hne ⟨fun h' => absurd h' h, fun h' => absurd h' hxΦ⟩
    by_cases hxΨ : x.2 ∈ Ψ
    · exact .inr (.inl ⟨hx, hxΨ, hxA⟩)
    · exact .inr (.inr ⟨hx, fun h => h.elim hxΦ hxΨ⟩)
  -- open sets of values in `B` lie under parameters of positive measure
  have hpos : ∀ {T : Set K}, IsOpen T → (T ∩ B).Nonempty →
      (ρ.prod lam) {x ∈ O | x.2 ∈ T} ≠ 0 := by
    rintro T hT ⟨μ, hμT, hμB⟩
    obtain ⟨u, hu⟩ := hOB μ hμB
    exact (hO.inter (hT.preimage continuous_snd)).measure_ne_zero _ ⟨(u, μ), hu, hμT⟩
  have hone : ∀ μ ∈ B \ S, ∃ W ∈ 𝓝 μ, W ∩ Φ = ∅ ∨ W ∩ Ψ = ∅ := by
    intro μ hμ
    obtain ⟨W, hW, h⟩ := exists_nhds_null_or_conull_of_slice_rates (ρ := ρ) (lam := lam)
      hΦ.measurableSet hO hA (s := s) (μ₀ := μ) (fun i u hu => hs i _ hu)
      (fun i u hu => hs0 i _ hu) (fun i u hu => hnull i _ hu) (hspan μ hμ)
    obtain ⟨W', hW', hW'o, hμW'⟩ := _root_.mem_nhds_iff.1 (inter_mem hW (hB.mem_nhds hμ.1))
    refine ⟨W', hW'o.mem_nhds hμW', h.imp (fun h => ?_) fun h => ?_⟩
    · exact (hW'o.inter hΦ).eq_empty_of_measure_zero (μ := lam)
        (measure_mono_null (inter_subset_inter_left _ fun y hy => (hW' hy).1) h)
    · refine eq_empty_of_forall_notMem fun y hy => hpos (hW'o.inter hΨ) ⟨y, hy, (hW' hy.1).2⟩ ?_
      have hnul : (ρ.prod lam) (univ ×ˢ (W \ Φ)) = 0 := by rw [Measure.prod_prod, h, mul_zero]
      refine measure_mono_null ?_ (measure_union_null hΦA (measure_union_null hΨA hnul))
      rintro x ⟨hx, hxW, hxΨ⟩
      by_cases hxA : x ∈ A
      · exact .inr (.inl ⟨hx, hxΨ, hxA⟩)
      by_cases hxΦ : x.2 ∈ Φ
      · exact .inl ⟨hx, hxΦ, hxA⟩
      · exact .inr (.inr ⟨trivial, (hW' hxW).1, hxΦ⟩)
  have hcl : B \ S ⊆ closure (Φ ∪ Ψ) := by
    refine fun μ hμ => mem_closure_iff.2 fun T hT hμT => ?_
    by_contra hne
    refine hpos hT ⟨μ, hμT, hμ.1⟩ (measure_mono_null ?_ hfill)
    exact fun x hx => ⟨hx.1, fun h => hne ⟨x.2, hx.2, h⟩⟩
  refine (subset_or_subset_of_locally_one_kind hBS hcl hone).imp (fun h => ?_) fun h => ?_ <;>
    refine disjoint_left.2 fun μ hμ hμΦ => ?_
  · obtain ⟨y, hy, hyS⟩ := mem_closure_iff.1 (hdense hμ) _ hΦ hμΦ
    exact h y hyS hy
  · obtain ⟨y, hy, hyS⟩ := mem_closure_iff.1 (hdense hμ) _ hΨ hμΦ
    exact h y hyS hy

end Box

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G]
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
  (hval : ∀ e' : π ≃* SurfaceGroup (n + 1), ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
        r * Goldman.handleSum (surfaceA (n + 1)) (surfaceB (n + 1))
          fun a b => f (e'.symm a) (e'.symm b))
  {A' : Type*} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] {ι : G →* A'}
  (hι : Continuous ι) (hinj : Injective ι)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  (k : P)
  {U K : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U]
  [BorelSpace U] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K] (ρ : Measure U) [ρ.IsAddHaarMeasure]
  (lam : Measure K) [lam.IsAddHaarMeasure]

omit [T2Space G] [CompactSpace G] [ConnectedSpace G] in
include hcomm in
/-- The representations over one label form an open set. -/
theorem isOpen_setOf_label (hc : Continuous fun x : G × G => c x.1 x.2) :
    IsOpen[homTopology π G] {φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} := by
  let _ := homTopology π G
  have hgv : Continuous (genValues (G := G) e) := (isInducing_genValues e).continuous
  have hprod : Continuous fun φ : π →* G =>
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod := by
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod _ fun i _ => hc.comp
      (((continuous_apply (Sum.inl i)).comp hgv).prodMk ((continuous_apply (Sum.inr i)).comp hgv))
  have h : IsOpen {φ : π →* G | (⟨_, MonoidHom.mem_ker.2
      (map_prod_commutatorLift_genValues e j hcomm φ)⟩ : j.ker).1 = k} :=
    (isOpen_discrete {z : j.ker | (z : P) = k}).preimage (hprod.subtype_mk _)
  exact h

include hn hBc hB hsym hpos hcyc hν hval hι hinj hp hjp hc hcomm in
/-- **One kind of tuples near a box.**  In a box of representations over the label `k` through a
point whose handles fix only central vectors, let motions keep `A` up to null sets with rates
spanning the values over a preconnected dense part of a neighbourhood `Bv` of zero.  Let `W` be a
conull part of the label whose tuples lie in the open sets `Q₁` and `Q₂`, with `A` filling the
classes over `Q₁` and missing those over `Q₂`.  Then near the tuple of the point one of `Q₁` and
`Q₂` is absent. -/
theorem exists_nhds_one_kind_of_box {δ : ℝ} (hδ : 0 < δ) {τ : U × K → (π →* G)}
    {M : Fin (n + 1) → K → G} {Wχ : Set (Fin (n + 1) ⊕ Fin (n + 1) → A')}
    {χ : (Fin (n + 1) ⊕ Fin (n + 1) → A') → U × K}
    (hτC : ∀ x ∈ ball (0 : U × K) δ,
      (List.ofFn fun i => c (genValues e (τ x) (.inl i)) (genValues e (τ x) (.inr i))).prod = k)
    (hτ : ∀ x ∈ ball (0 : U × K) δ, ∀ γ,
      ContMDiffAt 𝓘(ℝ, U × K) 𝓘(ℝ, E) ∞ (fun q => τ q γ) x)
    (hfull : ∀ x ∈ ball (0 : U × K) δ, ∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ x a) (u b)) →
        ∃ v, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) x v = u γ)
    (hM : ∀ x ∈ ball (0 : U × K) δ, ∀ i,
      ⁅genValues e (τ x) (.inl i), genValues e (τ x) (.inr i)⁆ = M i x.2)
    (hW : IsOpen Wχ) (hχ : ContinuousOn χ Wχ)
    (hleft : ∀ x ∈ ball (0 : U × K) δ, (fun s => ι (genValues e (τ x) s)) ∈ Wχ ∧
      χ (fun s => ι (genValues e (τ x) s)) = x)
    (hright : ∀ ψ : π →* G, (fun s => ι (genValues e ψ s)) ∈ Wχ →
      χ (fun s => ι (genValues e ψ s)) ∈ ball 0 δ ∧ τ (χ fun s => ι (genValues e ψ s)) = ψ)
    (hirr : ∀ i x, chartAd 𝓘(ℝ, E) (genValues e (τ 0) (.inl i)) x = x →
      chartAd 𝓘(ℝ, E) (genValues e (τ 0) (.inr i)) x = x → x ∈ centerSubmodule 𝓘(ℝ, E) G)
    {Bv S : Set K} (hBo : IsOpen Bv) (hB0 : (0 : K) ∈ Bv) (hBδ : Bv ⊆ ball 0 δ)
    (hBS : IsPreconnected (Bv \ S)) (hdense : Bv ⊆ closure (Bv \ S)) {A : Set (HomConj π G)}
    {κ : Type*} {s : κ → ℝ × U × K → U × K}
    (hs : ∀ i, ∀ x ∈ ball (0 : U × K) δ, ContDiffAt ℝ 1 (s i) (0, x))
    (hs0 : ∀ i, ∀ x ∈ ball (0 : U × K) δ, ∀ᶠ y in 𝓝 x, s i (0, y) = y)
    (hnull : ∀ i, ∀ x ∈ ball (0 : U × K) δ, ∃ N ∈ 𝓝 x, ∀ᶠ t in 𝓝 (0 : ℝ), (ρ.prod lam)
      {y ∈ N | ¬(HomConj.mk (τ (s i (t, y))) ∈ A ↔ HomConj.mk (τ y) ∈ A)} = 0)
    (hspan : ∀ μ ∈ Bv \ S, ∀ f : K →ₗ[ℝ] ℝ, (∀ i u, (u, μ) ∈ ball (0 : U × K) δ →
      f (fderiv ℝ (s i) (0, u, μ) (1, 0)).2 = 0) → f = 0)
    {W : Set (π →* G)} {Q₁ Q₂ : Set (Fin n → P)}
    (hWnull : ν (HomConj.mk '' ({φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} \ W)) = 0)
    (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂)
    (hcov : (fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' W ⊆ Q₁ ∪ Q₂)
    (h₁ : ν (HomConj.mk '' (W ∩ (fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' Q₁) \ A) = 0)
    (h₂ : ν (HomConj.mk '' (W ∩ (fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' Q₂) ∩ A) = 0) :
    ∃ T ∈ 𝓝 (fun i : Fin n =>
      c (genValues e (τ 0) (.inl i.castSucc)) (genValues e (τ 0) (.inr i.castSucc))),
      T ∩ Q₁ = ∅ ∨ T ∩ Q₂ = ∅ := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  set val : (π →* G) → Fin n → P := fun φ i =>
    c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))
  have hball : ∀ (u : U) (μ : K), (u, μ) ∈ ball (0 : U × K) δ ↔
      u ∈ ball 0 δ ∧ μ ∈ ball 0 δ := fun u μ => by
    rw [show (0 : U × K) = ((0 : U), (0 : K)) from rfl, ← ball_prod_same, mem_prod]
  -- the lifted commutators are constant on slices
  have hvalc : ∀ x ∈ ball (0 : U × K) δ, ∀ i,
      ContinuousAt (fun q => c (genValues e (τ q) (.inl i)) (genValues e (τ q) (.inr i))) x :=
    fun x hx i => hc.continuousAt.comp (f := fun q =>
      (genValues e (τ q) (.inl i), genValues e (τ q) (.inr i)))
      (((hτ x hx _).continuousAt).prodMk (hτ x hx _).continuousAt)
  have hslice : ∀ x ∈ ball (0 : U × K) δ, val (τ x) = val (τ (0, x.2)) := by
    rintro ⟨u, μ⟩ hx
    obtain ⟨hu, hμ⟩ := (hball u μ).1 hx
    have hin : ∀ v ∈ ball (0 : U) δ, (v, μ) ∈ ball (0 : U × K) δ := fun v hv =>
      (hball v μ).2 ⟨hv, hμ⟩
    funext i
    set f : U → P := fun v =>
      c (genValues e (τ (v, μ)) (.inl i.castSucc)) (genValues e (τ (v, μ)) (.inr i.castSucc))
    set g₀ : P := f 0
    have hker : ∀ v ∈ ball (0 : U) δ, f v * g₀⁻¹ ∈ j.ker := fun v hv => by
      simp only [MonoidHom.mem_ker, map_mul, map_inv, f, g₀, hcomm, hM _ (hin v hv),
        hM _ (hin 0 (mem_ball_self hδ)), mul_inv_cancel]
    have hcont : Continuous fun v : ball (0 : U) δ => (⟨f v * g₀⁻¹, hker v v.2⟩ : j.ker) :=
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun v =>
        ((hvalc _ (hin _ v.2) _).comp (f := fun v : ball (0 : U) δ => ((v : U), μ))
          (by fun_prop)).mul continuousAt_const) _
    have : PreconnectedSpace (ball (0 : U) δ) :=
      Subtype.preconnectedSpace (convex_ball 0 δ).isPreconnected
    have h := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hcont
      (x := ⟨u, hu⟩) (y := ⟨0, mem_ball_self hδ⟩))
    exact mul_right_cancel h
  -- the parameters over each kind
  have hsc : ContinuousOn (fun μ : K => val (τ (0, μ))) (ball 0 δ) := fun μ hμ => by
    have hx : ((0 : U), μ) ∈ ball (0 : U × K) δ := (hball 0 μ).2 ⟨mem_ball_self hδ, hμ⟩
    have hin : ContinuousAt (fun μ : K => ((0 : U), μ)) μ :=
      (Continuous.prodMk_right 0).continuousAt
    refine (continuousAt_pi.2 fun i => ?_).continuousWithinAt
    exact ContinuousAt.comp (g := fun q : U × K =>
      c (genValues e (τ q) (Sum.inl i.castSucc)) (genValues e (τ q) (Sum.inr i.castSucc)))
      (f := fun μ : K => ((0 : U), μ)) (x := μ) (hvalc ((0 : U), μ) hx i.castSucc) hin
  obtain ⟨r, hr, hv⟩ := hval e
  have hfull' : ∀ x ∈ ball (0 : U × K) δ, ∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ x a) (u b)) → ∃ v w, ∀ γ,
        u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) x v +
          (w - chartAd 𝓘(ℝ, E) (τ x γ) w) := fun x hx u hu => by
    obtain ⟨v, hv⟩ := hfull x hx u hu
    exact ⟨v, 0, fun γ => by simp [hv γ]⟩
  have hpre : ∀ T : Set (HomConj π G), ν T = 0 →
      (ρ.prod lam) (ball 0 δ ∩ (fun y => HomConj.mk (τ y)) ⁻¹' T) = 0 := fun T hT =>
    measure_preimage_classes_eq_zero e B hBc hB hsym hpos (by omega) hcyc hν hr hv _ isOpen_ball
      hτ hfull' hT
  have hΦo : ∀ {Q : Set (Fin n → P)}, IsOpen Q →
      IsOpen (ball (0 : K) δ ∩ (fun μ : K => val (τ (0, μ))) ⁻¹' Q) := fun hQ =>
    hsc.isOpen_inter_preimage isOpen_ball hQ
  have hmem : ∀ {Q : Set (Fin n → P)} {x : U × K}, x ∈ ball (0 : U × K) δ →
      (x.2 ∈ ball (0 : K) δ ∩ (fun μ : K => val (τ (0, μ))) ⁻¹' Q ↔ val (τ x) ∈ Q) :=
    fun {Q x} hx => by
      rw [hslice x hx]
      exact ⟨fun h => h.2, fun h => ⟨((hball x.1 x.2).1 hx).2, h⟩⟩
  have hkind := disjoint_or_disjoint_of_slice_rates (ρ := ρ) (lam := lam) hBo hBS hdense (hΦo hQ₁)
    (hΦo hQ₂) isOpen_ball (fun μ hμ => ⟨0, (hball 0 μ).2 ⟨mem_ball_self hδ, hBδ hμ⟩⟩)
    (A := (fun y => HomConj.mk (τ y)) ⁻¹' A) ?_ ?_ ?_ hs hs0 hnull hspan
  rotate_left
  · refine measure_mono_null ?_ (hpre _ hWnull)
    rintro x ⟨hx, hxQ⟩
    refine ⟨hx, τ x, ⟨hτC x hx, fun hxW => hxQ ?_⟩, rfl⟩
    exact (hcov (mem_image_of_mem _ hxW)).imp (hmem hx).2 (hmem hx).2
  · refine measure_mono_null ?_ (measure_union_null (hpre _ hWnull) (hpre _ h₁))
    rintro x ⟨hx, hxQ, hxA⟩
    by_cases hxW : τ x ∈ W
    · exact .inr ⟨hx, ⟨τ x, ⟨hxW, (hmem hx).1 hxQ⟩, rfl⟩, hxA⟩
    · exact .inl ⟨hx, τ x, ⟨hτC x hx, hxW⟩, rfl⟩
  · refine measure_mono_null ?_ (measure_union_null (hpre _ hWnull) (hpre _ h₂))
    rintro x ⟨hx, hxQ, hxA⟩
    by_cases hxW : τ x ∈ W
    · exact .inr ⟨hx, ⟨τ x, ⟨hxW, (hmem hx).1 hxQ⟩, rfl⟩, hxA⟩
    · exact .inl ⟨hx, τ x, ⟨hτC x hx, hxW⟩, rfl⟩
  -- the values of the representations near the point
  set I : Set (G × G) := {w | ∀ x, chartAd 𝓘(ℝ, E) w.1 x = x → chartAd 𝓘(ℝ, E) w.2 x = x →
    x ∈ centerSubmodule 𝓘(ℝ, E) G}
  set N : Set (π →* G) := ({φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} ∩
    (fun ψ : π →* G => fun s => ι (genValues e ψ s)) ⁻¹' (Wχ ∩ χ ⁻¹' (Prod.snd ⁻¹' Bv))) ∩
      ⋂ i, (fun ψ : π →* G => (genValues e ψ (.inl i), genValues e ψ (.inr i))) ⁻¹' I
  have hgv : Continuous (genValues (G := G) e) := (isInducing_genValues e).continuous
  have hN : IsOpen N := ((isOpen_setOf_label e (j := j) hcomm k hc).inter
    ((hχ.isOpen_inter_preimage hW (hBo.preimage continuous_snd)).preimage
      (continuous_pi fun s => hι.comp ((continuous_apply s).comp hgv)))).inter
    (isOpen_iInter_of_finite fun i => (isOpen_setOf_forall_fixed_mem_center (E := E)).preimage
      (((continuous_apply (Sum.inl i)).comp hgv).prodMk ((continuous_apply (Sum.inr i)).comp hgv)))
  have h0 : (0 : U × K) ∈ ball (0 : U × K) δ := mem_ball_self hδ
  have h0N : τ 0 ∈ N := ⟨⟨hτC 0 h0, (hleft 0 h0).1, by
    show (χ fun s => ι (genValues e (τ 0) s)).2 ∈ Bv
    rw [(hleft 0 h0).2]; exact hB0⟩, mem_iInter.2 fun i => hirr i⟩
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) (φ := ι) hι hinj
  have hT : IsOpen (val '' N) := isOpen_image_commutatorTuple e j hcomm k hN (fun φ hφ => hφ.1.1)
    fun φ hφ i T hT => commutatorLift_image_mem_nhds hι hinj hex hexs hex0 Bc hB hsym hpos hp hc
      (fun a b => by rw [← hjp, hcomm]) (mem_iInter.1 hφ.2 i) hT
  refine ⟨_, hT.mem_nhds (mem_image_of_mem _ h0N), hkind.imp (fun h => ?_) fun h => ?_⟩ <;>
    refine eq_empty_of_forall_notMem ?_ <;>
    rintro _ ⟨⟨ψ, ⟨⟨-, hψW, hψB⟩, -⟩, rfl⟩, hψQ⟩ <;>
    obtain ⟨hx, hxτ⟩ := hright ψ hψW <;>
    exact disjoint_left.1 h hψB ((hmem hx).2 (by rw [hxτ]; exact hψQ))

end Goldman.CompactErgodicity.Orbit
