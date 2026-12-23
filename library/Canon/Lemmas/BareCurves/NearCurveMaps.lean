/-
Curves near a clean curve are parametrised by its domain.
-/
import Canon.Lemmas.BareCurves.DiscFillings
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.MapExtension
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainHits

/-!
# Curves near a clean curve

Holomorphic curves may tend to a curve off finitely many points only, and the complex structures of
their domains may change there.  If the limit is clean, curves near it are maps of its domain near
it, with their derivatives.

## Main results

* `BareCurves.exists_map_of_approach`: curves near a curve that is clean off a closed set.
* `BareCurves.exists_map_of_around`: curves near a curve that is clean off finitely many points.
* `BareCurves.exists_diffeomorph_of_approach`: curves near a clean curve.
-/

open Complex EuclideanHalfSpace Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {u : BareMap (range i)}

section Approach

variable {ι : Type*} {l : Filter ι} {J' : ι → EndoField E X}

omit [FiniteDimensional ℝ E] in
/-- A map that is complex linear at one vector of a frame is complex linear. -/
private theorem apply_turn {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {A : E →L[ℝ] E}
    (hA : ∀ a, A (A a) = -a)
    (h : D (EuclideanSpace.single 0 1) = A (D (EuclideanSpace.single 1 1)))
    (a : EuclideanSpace ℝ (Fin 2)) : D (turn a) = A (D a) := by
  have h1 : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h2 : turn a = a 1 • EuclideanSpace.single 0 1 - a 0 • EuclideanSpace.single 1 1 := by
    simp [turn]
  rw [h2, map_sub, map_smul, map_smul]
  conv_rhs => rw [h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h, hA, ← h]
  module

/-- Coordinates around a point of a curve in which structures near `J` are nearly standard. -/
private theorem exists_isAxis_of_tendsto (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {p : u.carrier}
    (hp : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)) =
      J (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))))
    (hp' : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hpb : u.toFun p ∈ range i → p ∈ (𝓡∂ 2).boundary u.carrier)
    (hpi : ∀ q, u.toFun q = u.toFun p → q = p) (hJ' : ∀ᶠ k in l, IsAlmostComplexStructure (J' k))
    (hJJ : Tendsto (fun k => structureAt (J' k) (u.toFun p)) l (𝓝 (structureAt J (u.toFun p))))
    (hJL : ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) (u.toFun p) (u.toFun p)), ∀ᶠ k in l,
      LipschitzOnWith C (structureInChart (J' k) (u.toFun p)) N) :
    ∃ (H : Set ℂ) (R : ℝ) (Φ : OpenPartialHomeomorph X Along) (κ : ℂ → u.carrier), 0 < R ∧
      IsAxis E (range i) u.toFun H R Φ κ ∧ u.toFun p ∈ Φ.source ∧ Φ (u.toFun p) = 0 ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k in l,
        IsNearStandard (fun y => structureIn Φ (J' k) (r • y)) ε := by
  obtain ⟨H, R, Φ, κ, hR, h, hpΦ, hp0, hΦJ⟩ := exists_isAxis
    (by rw [hi.2.1, finrank_euclideanSpace_fin]) (hJ.comp_self _)
    ⟨isImmersion_of_injective_mfderiv (by simp) hi.1.contMDiff hi.1.injective_mfderiv,
      hi.1.isEmbedding⟩ hc (fun m _ v w h => hi.1.injective_mfderiv m (by
        rw [h, eq_zero_of_isLagrangianEmbedding hσ hi m w v h.symm, map_zero, map_zero]))
    hu hp hp' u.mapsTo_boundary hpb hpi
  exact ⟨H, R, Φ, κ, hR, h, hpΦ, hp0, fun ε hε =>
    eventually_isNearStandard h.contMDiffOn h.contMDiffOn_symm hpΦ hp0 hJ' hJJ hJL hΦJ hε⟩

/-- **Curves near a clean curve.** Curves that tend to a curve that is clean off a closed set `S`
are, off a neighbourhood `W` of the part over `S`, parametrised by its domain, with derivatives. -/
theorem exists_map_of_approach (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {S : Set X}
    (hS : IsClosed S) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (huJ : ∀ p, u.toFun p ∉ S →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)) =
        J (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) ∧
      Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) ∧
      (∀ q, u.toFun q = u.toFun p → q = p) ∧
      (u.toFun p ∈ range i → p ∈ (𝓡∂ 2).boundary u.carrier))
    (hJ' : ∀ᶠ k in l, IsAlmostComplexStructure (J' k))
    (hJJ : ∀ p, u.toFun p ∉ S →
      Tendsto (fun k => structureAt (J' k) (u.toFun p)) l (𝓝 (structureAt J (u.toFun p))))
    (hJL : ∀ p, u.toFun p ∉ S → ∃ C, ∃ B ∈ 𝓝 (extChartAt 𝓘(ℝ, E) (u.toFun p) (u.toFun p)),
      ∀ᶠ k in l, LipschitzOnWith C (structureInChart (J' k) (u.toFun p)) B)
    {P : Finset u.carrier} {v : ι → Σ v : BareMap (range i), u.carrier → v.carrier}
    (hv : Tendsto v l (u.exactApproach P))
    (hvJ : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v k).1.toFun ∧ ∀ p, (v k).1.toFun p ∉ S →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v k).1.toFun p (EuclideanSpace.single 0 (1 : ℝ)) =
        J' k ((v k).1.toFun p)
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v k).1.toFun p (EuclideanSpace.single 1 (1 : ℝ))))
    {W : Set u.carrier} (hW : IsOpen W) (hSW : u.toFun ⁻¹' S ⊆ W)
    {𝒰 : Set (u.carrier → X)} (h𝒰 : 𝒰 ∈ nearTangent E u.toFun) {V : Set X} (hV : IsOpen V)
    (hWV : u.toFun '' closure W ⊆ V) :
    ∀ᶠ k in l, ∃ (O : Opens u.carrier) (e : u.carrier → (v k).1.carrier), Wᶜ ⊆ O ∧
      IsOpenEmbedding (fun p : O => e p) ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e O ∧
      (∀ p ∈ O, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p)) ∧
      (∃ w ∈ 𝒰, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w ∧
        MapsTo w ((𝓡∂ 2).boundary u.carrier) (range i) ∧ ∀ p ∈ O, (v k).1.toFun (e p) = w p) ∧
      ∀ y ∉ e '' Wᶜ, (v k).1.toFun y ∈ V := by
  classical
  have hu0 := u.continuous_toFun
  have hWS (p : u.carrier) (hp : p ∉ W) : u.toFun p ∉ S := fun h => hp (hSW h)
  replace hvJ : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v k).1.toFun ∧ ∀ y, (v k).1.toFun y ∈ Sᶜ →
      ∀ a, curveDeriv (E := E) (v k).1.toFun y (turn a) =
        structureAt (J' k) ((v k).1.toFun y) (curveDeriv (v k).1.toFun y a) := by
    filter_upwards [hvJ, hJ'] with k h1 h2 using ⟨h1.1, fun y hy =>
      apply_turn (fun a => DFunLike.congr_fun (h2.comp_self _) a) (h1.2 y hy)⟩
  -- coordinates around the points off `S`
  have hax (p : u.carrier) (hp : u.toFun p ∉ S) :=
    exists_isAxis_of_tendsto (l := l) (J' := J') hi hc hJ hσ hu (huJ p hp).1 (huJ p hp).2.1
      (huJ p hp).2.2.2 (huJ p hp).2.2.1 hJ' (hJJ p hp) (hJL p hp)
  -- off `P` the curves converge with their derivatives
  have hC1 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l (fun k p => (v k).1.toFun ((v k).2 p)) u.toFun
      {p | u.toFun p ∉ S ∧ p ∉ P} := fun ξ hξ => by
    obtain ⟨H, R, Φ, κ, hR, h, hp, hp0, h1⟩ := hax ξ.1 hξ.1
    exact h.tendsto_tangentMap_of_approach hR hu hv (hvJ.mono fun k hk => hk.1) hp hp0 hξ.2 h1
      (hS.isOpen_compl.mem_nhds hξ.1) (hvJ.mono fun k hk => hk.2)
  -- the points around which the parametrisation changes
  let T := {p : u.carrier // p ∈ P ∧ p ∉ W}
  have : Finite T :=
    (P.finite_toSet.subset fun p hp => hp.1 : {p | p ∈ P ∧ p ∉ W}.Finite).to_subtype
  choose H R Φ κ hR hΦ hsrc h0 hstd using fun p : T =>
    hax p.1 (hWS p.1 p.2.2)
  have hV𝒰 : {w : u.carrier → X | MapsTo w (closure W) V} ∈ nearTangent E u.toFun := by
    have h1 := isClosed_closure.isCompact.mem_prod_nhdsSet_of_forall fun p hp =>
      (((tendsto_nearTangent_iff hu).1 tendsto_id).tendsto (mem_univ p)).eventually
        (hV.mem_nhds (hWV ⟨p, hp, rfl⟩))
    exact eventually_prod_principal_iff.1 (prod_mono le_rfl principal_le_nhdsSet h1)
  obtain ⟨η, hη𝒰, hη⟩ := ((eventually_mem_of_isNearAxis hu hΦ hR
    (inter_mem h𝒰 hV𝒰)).curry.and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hdisc⟩ := exists_fillsDisc (L := range i) hu
  have hC0 : 0 < C := one_pos.trans_le hC
  have hη0 : 0 < η := hη
  let ε := min C⁻¹ (η / C)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (inv_le_one_of_one_le₀ hC)
  have hηε : C * ε ≤ η := (le_div_iff₀' hC0).1 (min_le_right _ _)
  -- small discs
  obtain ⟨A₀, hA₀, hPA₀, hA₀W⟩ := normal_exists_closure_subset (s := {p | p ∈ P ∧ p ∈ W})
    (P.finite_toSet.subset fun p hp => hp.1).isClosed hW fun p hp => hp.2
  obtain ⟨G, hG, hGd⟩ := (finite_range fun p : T => u.toFun p.1).t2_separation
  choose R' Φ' κ' hR' hΦ' hsrc' h0' hB hG' hstd' hback using fun p : T =>
    (hΦ p).exists_dilated (hR p) hu (hsrc p) (h0 p) (hstd p ε hε) hη (B := (closure A₀)ᶜ)
      (isClosed_closure.isOpen_compl.mem_nhds fun h => p.2.2 (hA₀W h))
      (((hG (u.toFun p.1)).2.inter hS.isOpen_compl).mem_nhds ⟨(hG _).1, hWS _ p.2.2⟩)
  let D (p : T) (r : ℝ) : Set u.carrier := axisDisc (Φ' p) u.toFun r
  let K (p : T) (r : ℝ) : Set u.carrier := {q | u.toFun q ∈ (Φ' p).source ∧ ‖Φ' p (u.toFun q)‖ ≤ r}
  have hD (p : T) (r : ℝ) : IsOpen (D p r) := isOpen_axisDisc hu0 r
  have hK (p : T) {r : ℝ} (hr : r < 4) : IsClosed (K p r) := by
    simpa [K] using isClosed_shell ((ball_subset_ball (hR' p)).trans (hΦ' p).ball_subset) hu0 0 hr
  have hG4 {p p' : T} {x : X} (h : x ∈ (Φ' p).source ∧ ‖Φ' p x‖ < 4)
      (h' : x ∈ (Φ' p').source ∧ ‖Φ' p' x‖ < 4) : p = p' := by
    by_contra hpp
    have h1 : u.toFun p.1 ≠ u.toFun p'.1 := fun h1 =>
      hpp (Subtype.ext ((huJ _ (hWS _ p'.2.2)).2.2.1 _ h1))
    exact disjoint_left.1 (hGd ⟨p, rfl⟩ ⟨p', rfl⟩ h1) (hG' p x h.1 h.2).1 (hG' p' x h'.1 h'.2).1
  let W₁ : Set u.carrier := A₀ ∪ ⋃ p, D p (1 / 4)
  have hW₁ : IsOpen W₁ := hA₀.union (isOpen_iUnion fun p => hD p _)
  have hPW₁ : ↑P ⊆ W₁ := fun p hp => by
    by_cases hpW : p ∈ W
    · exact .inl (hPA₀ ⟨hp, hpW⟩)
    · exact .inr (mem_iUnion.2 ⟨⟨p, hp, hpW⟩, hsrc' _, by simp [h0']⟩)
  have hW₁' : closure W₁ ⊆ closure A₀ ∪ ⋃ p, K p (1 / 4) := closure_minimal
    (union_subset_union subset_closure (iUnion_mono fun p q hq => ⟨hq.1, hq.2.le⟩))
    (isClosed_closure.union (isClosed_iUnion_of_finite fun p => hK p (by norm_num)))
  -- the curves are close to `u` off `W₁`
  choose U hU hUu hUt using fun p : T =>
    exists_isAxisTube ((ball_subset_ball (hR' p)).trans (hΦ' p).ball_subset) hu0 hε
  have hclose : ∀ᶠ k in l, BareMap.IsExactOff W₁
      ((⋂ p, U p) ∩ {q | q.1 ∈ closure W → q.2 ∈ V}) (v k).2 := by
    refine eventually_isCloseOff hv hW₁ hPW₁ ((isOpen_iInter_of_finite hU).inter ?_)
      fun p => ⟨mem_iInter.2 fun p' => hUu p' p, fun hp => hWV ⟨p, hp, rfl⟩⟩
    convert! ((isClosed_closure (s := W)).prod hV.isClosed_compl).isOpen_compl using 1
    ext q
    simp
  -- the rest of the surface
  let A : Set u.carrier := (Wᶜ ∪ ⋃ p, K p 1) \ ⋃ p, D p (3 / 4)
  let Ω : Set u.carrier := {q | u.toFun q ∈ Sᶜ} \ closure W₁
  have hA : IsClosed A := (hW.isClosed_compl.union (isClosed_iUnion_of_finite fun p =>
    hK p (by norm_num))).sdiff (isOpen_iUnion fun p => hD p _)
  have hΩ : IsOpen Ω := (hS.isOpen_compl.preimage hu0).sdiff isClosed_closure
  have hAΩ : A ⊆ Ω := by
    rintro q ⟨hq, hqD⟩
    have h1 : q ∉ ⋃ p, K p (1 / 4) := fun h => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact hqD (mem_iUnion.2 ⟨p, hp.1, hp.2.trans_lt (by norm_num)⟩)
    rcases hq with hq | hq
    · exact ⟨hWS q hq, fun h => (hW₁' h).elim (fun h2 => hq (hA₀W h2)) h1⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hq
      have h2 : q ∈ axisDisc (Φ' p) u.toFun 4 := ⟨hp.1, hp.2.trans_lt (by norm_num)⟩
      exact ⟨(hG' p _ h2.1 h2.2).2, fun h => (hW₁' h).elim (hB p h2) h1⟩
  have hf : ∀ᶠ k in l, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ (fun p => (v k).1.toFun ((v k).2 p)) Ω ∧
      MapsTo (fun p => (v k).1.toFun ((v k).2 p)) (Ω ∩ (𝓡∂ 2).boundary u.carrier) (range i) := by
    filter_upwards [hclose, hvJ] with k ⟨⟨O₁, hO₁, hi, hh⟩, _⟩ hvk
    obtain ⟨h1, h2⟩ := contMDiffOn_of_isHolomorphic hi hh
    have h3 : Ω ⊆ O₁ := fun q hq => hO₁ fun h => hq.2 (subset_closure h)
    exact ⟨hvk.1.comp_contMDiffOn (h1.mono h3), fun q hq =>
      (v k).1.mapsTo_boundary ((h2 q (h3 hq.1)).1.2 hq.2)⟩
  obtain ⟨O', g, hO', hAO', hg, hgu⟩ := exists_extension_of_tendsC1
    ⟨isImmersion_of_injective_mfderiv (by simp) hi.1.contMDiff hi.1.injective_mfderiv,
      hi.1.isEmbedding⟩ hc hu u.mapsTo_boundary hA hΩ hAΩ hf fun ξ hξ =>
      hC1 ξ ⟨hξ.1, fun h => hξ.2 (subset_closure (hPW₁ h))⟩
  filter_upwards [hclose, hvJ, hg, ((tendsto_nearTangent_iff hu).2 hgu).eventually hη𝒰,
    eventually_all.2 hstd'] with k hk hvk hgk hw𝒰 hstdk
  obtain ⟨⟨O₁, hWO₁, hψi, hψh⟩, hc1, hc2⟩ := id hk
  obtain ⟨hψs, hψd⟩ := contMDiffOn_of_isHolomorphic hψi hψh
  choose d hd using fun p : T => hdisc (hΦ' p) (hR' p) (min_le_left _ _) (hstdk p) hk
    (fun q hq hq4 => by
      rcases hq with hq | hq
      · exact absurd (subset_closure hq) (hB p hq4)
      · obtain ⟨p', hp'⟩ := mem_iUnion.1 hq
        obtain rfl := hG4 ⟨hp'.1, hp'.2.trans (by norm_num)⟩ hq4
        exact hp')
    (fun q hq => hUt p q (mem_iInter.1 hq.1 p)) hvk.1
    fun y hy hy2 => hvk.2 y (hG' p _ hy (hy2.trans (by norm_num))).2
  have hψW : ∀ p ∈ O' \ closure W₁, p ∈ O₁ := fun p hp => hWO₁ fun h => hp.2 (subset_closure h)
  let O : Opens u.carrier := ⟨O' \ closure W₁ ∪ ⋃ p, D p 1,
    (hO'.sdiff isClosed_closure).union (isOpen_iUnion fun p => hD p 1)⟩
  obtain ⟨e, he1, he2, hei, hes, hed⟩ := exists_embedding_of_fillsDisc
    (fun p => (ball_subset_ball (hR' p)).trans (hΦ' p).ball_subset) hG4 hu0 hd
    (hO'.sdiff isClosed_closure) (fun p hp h => hp.2 (subset_closure h)) (hψs.mono hψW)
    ((injOn_iff_injective.2 hψi.injective).mono hψW) (fun p hp => (hψd p (hψW p hp)).2.1)
    (fun V hV hV' => isOpen_image_of_isOpenEmbedding hψi hV' (hV.trans hψW)) (O := O) rfl
  let w := (⋃ p, D p 1).piecewise (fun q => (v k).1.toFun (e q)) (g k)
  have hwD {p : T} {q : u.carrier} (hq : q ∈ D p 1) : w q = (v k).1.toFun (e q) :=
    piecewise_eq_of_mem _ _ _ (mem_iUnion.2 ⟨p, hq⟩)
  have hwd {p : T} {q : u.carrier} (hq : q ∈ D p 1) : w =ᶠ[𝓝 q] fun q => (v k).1.toFun (d p q) := by
    filter_upwards [(hD p 1).mem_nhds hq] with q hq
    rw [hwD hq, he1 p q hq]
  have h34 {p : T} {q : u.carrier} (hq : q ∈ D p (3 / 4)) : q ∈ D p 1 :=
    ⟨hq.1, hq.2.trans (by norm_num)⟩
  have hwg (q : u.carrier) : w =ᶠ[𝓝 q] g k ∨ ∃ p, q ∈ D p (3 / 4) := by
    refine or_iff_not_imp_right.2 fun h => ?_
    by_cases h2 : q ∈ ⋃ p, K p 1
    · have h3 : q ∉ ⋃ p, K p (1 / 2) := fun h3 => by
        obtain ⟨p, hp⟩ := mem_iUnion.1 h3
        exact h ⟨p, hp.1, hp.2.trans_lt (by norm_num)⟩
      filter_upwards [(hO'.sdiff (isClosed_iUnion_of_finite fun p => hK p (by norm_num))).mem_nhds
        ⟨hAO' ⟨.inr h2, fun h4 => h (mem_iUnion.1 h4)⟩, h3⟩] with q hq
      by_cases h4 : q ∈ ⋃ p, D p 1
      · obtain ⟨p, hp⟩ := mem_iUnion.1 h4
        rw [hwD hp, he1 p q hp, (hd p).eq_of_lt q hp (not_le.1 fun h5 => hq.2 (mem_iUnion.2
          ⟨p, hp.1, h5⟩))]
        exact (hgk.2.2 hq.1).symm
      · exact piecewise_eq_of_notMem _ _ _ h4
    · filter_upwards [(isClosed_iUnion_of_finite fun p => hK p
        (by norm_num)).isOpen_compl.mem_nhds h2] with q hq
      refine piecewise_eq_of_notMem _ _ _ fun h3 => hq ?_
      obtain ⟨p, hp⟩ := mem_iUnion.1 h3
      exact mem_iUnion.2 ⟨p, hp.1, hp.2.le⟩
  have hwe (q : u.carrier) (hq : q ∈ O) : (v k).1.toFun (e q) = w q := by
    by_cases h : q ∈ ⋃ p, D p 1
    · obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact (hwD hp).symm
    · have h1 : q ∈ O' \ closure W₁ := hq.resolve_right h
      rw [he2 q fun p hp => h (mem_iUnion.2 ⟨p, hp⟩)]
      exact (hgk.2.2 h1.1).symm.trans (piecewise_eq_of_notMem _ _ _ h).symm
  have hw := hw𝒰 w fun q => (hwg q).imp_right fun ⟨p, hp⟩ => ⟨p, (hback p q (h34 hp)).1,
    (hback p q (h34 hp)).2 w η ((((hd p).isNearAxis q hp).mono hηε).congr (hwd (h34 hp)))⟩
  have hWO : Wᶜ ⊆ (O : Set u.carrier) := fun q hq => by
    by_cases h : q ∈ ⋃ p, D p 1
    · exact .inr h
    · have h1 : q ∈ A := ⟨.inl hq, fun h2 => h (iUnion_mono (fun p q => h34) h2)⟩
      exact .inl ⟨hAO' h1, (hAΩ h1).2⟩
  refine ⟨O, e, hWO, hei, hes, hed, ⟨w, hw.1, fun q => ?_, fun q hq => ?_, hwe⟩, fun y hy => ?_⟩
  · rcases hwg q with h | ⟨p, hp⟩
    · exact (hgk.1 q).congr_of_eventuallyEq h
    · exact ((hvk.1 _).comp q ((hd p).contMDiffOn.contMDiffAt ((hD p 1).mem_nhds
        (h34 hp)))).congr_of_eventuallyEq (hwd (h34 hp))
  · by_cases hqO : q ∈ O
    · rw [← hwe q hqO]
      exact (v k).1.mapsTo_boundary ((mem_boundary_iff_of_isOpenEmbedding hei ⟨q, hqO⟩).2
        ((mem_boundary_iff_of_isOpenEmbedding O.isOpenEmbedding' ⟨q, hqO⟩).1 hq))
    · rw [show w q = g k q from piecewise_eq_of_notMem _ _ _ fun h => hqO (.inr h)]
      exact hgk.2.1 hq
  · by_cases hyO : y ∈ e '' (O : Set u.carrier)
    · obtain ⟨q, hq, rfl⟩ := hyO
      rw [hwe q hq]
      exact hw.2 (subset_closure (by_contra fun h => hy ⟨q, h, rfl⟩))
    have hyD {p : T} {q : u.carrier} (hq : q ∈ D p 1) (h : (q, (v k).1.toFun y) ∈ ⋂ p, U p)
        (hψ : ∀ q ∉ W₁, (v k).2 q = y → q ∈ D p 1) : False := by
      obtain ⟨h1, h2⟩ := (hUt p _ (mem_iInter.1 h p)).1 ⟨hq.1, hq.2.trans (by norm_num)⟩
      have h3 := norm_le_norm_add_norm_sub' (Φ' p ((v k).1.toFun y)) (Φ' p (u.toFun q))
      obtain ⟨q', hq', h4⟩ := (hd p).mem_image y h1 (by linarith [hq.2]) hψ
      exact hyO ⟨q', .inr (mem_iUnion.2 ⟨p, hq'⟩), (he1 p q' hq').trans h4⟩
    by_cases hyψ : y ∈ (v k).2 '' W₁ᶜ
    · obtain ⟨q, hq, rfl⟩ := hyψ
      have h1 := hc1 q hq
      by_contra hV
      have hqW : q ∉ W := fun h => hV (h1.2 (subset_closure h))
      by_cases h2 : ∃ p, q ∈ D p 1
      · obtain ⟨p, hp⟩ := h2
        refine hyD hp h1.1 fun q' hq' h3 => ?_
        rwa [injOn_iff_injective.2 hψi.injective (hWO₁ hq') (hWO₁ hq) h3]
      · exact hy ⟨q, hqW, he2 q (not_exists.1 h2)⟩
    · obtain ⟨q, hq, h1⟩ := hc2 y hyψ
      rcases hq with hq | hq
      · exact h1.2 (subset_closure (hA₀W (subset_closure hq)))
      · obtain ⟨p, hp⟩ := mem_iUnion.1 hq
        exact (hyD ⟨hp.1, hp.2.trans (by norm_num)⟩ h1.1 fun q' hq' h2 =>
          absurd ⟨q', hq', h2⟩ hyψ).elim

/-- **Curves that tend to a clean curve** are parametrised by its domain, with derivatives. -/
theorem exists_diffeomorph_of_approach (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hu : u.IsHolomorphic fun _ => J) (hu' : IsClean E u)
    (hJ' : ∀ᶠ k in l, IsAlmostComplexStructure (J' k))
    (hJJ : ∀ x, Tendsto (fun k => structureAt (J' k) x) l (𝓝 (structureAt J x)))
    (hJL : ∀ x, ∃ C, ∃ B ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x),
      ∀ᶠ k in l, LipschitzOnWith C (structureInChart (J' k) x) B) {P : Finset u.carrier}
    {v : ι → Σ v : BareMap (range i), u.carrier → v.carrier} (hv : Tendsto v l (u.exactApproach P))
    (hvJ : ∀ᶠ k in l, (v k).1.IsHolomorphic fun _ => J' k) {𝒰 : Set (u.carrier → X)}
    (h𝒰 : 𝒰 ∈ nearTangent E u.toFun) :
    ∀ᶠ k in l, ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v k).1.carrier, (v k).1.toFun ∘ e ∈ 𝒰 := by
  filter_upwards [exists_map_of_approach hi hc hJ hσ isClosed_empty hu.1 (fun p _ => ⟨hu.2 p,
    hu'.2.2.1 p, fun q h => hu'.2.1 h, fun h => by_contra fun hp => hu'.2.2.2 p
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.2 hp) h⟩) hJ' (fun p _ => hJJ _)
    (fun p _ => hJL _) hv (hvJ.mono fun k hk => ⟨hk.1, fun y _ => hk.2 y⟩) isOpen_empty (by simp)
    h𝒰 isOpen_empty (by simp)] with k ⟨O, e, hO, hei, hes, hed, ⟨w, hw, _, _, hwe⟩, he⟩
  obtain rfl : O = ⊤ := top_unique fun p _ => hO (by simp)
  have he0 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := contMDiffOn_univ.1 hes
  have hb : Function.Bijective e := by
    refine ⟨fun p q h => congrArg Subtype.val (hei.injective (a₁ := ⟨p, trivial⟩)
      (a₂ := ⟨q, trivial⟩) h), fun y => ?_⟩
    by_contra hy
    exact he y fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩
  have ho : IsOpenMap e := fun V hV => isOpen_image_of_isOpenEmbedding hei hV (subset_univ V)
  let e' := (Equiv.ofBijective e hb).toHomeomorphOfContinuousOpen he0.continuous ho
  have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e'.symm := contMDiffOn_univ.1 <|
    Manifold.contMDiffOn_of_comp_left isOpen_univ isOpen_univ hes (fun p _ =>
      Manifold.isInvertible_of_injective_of_finrank_eq (D := surfaceDeriv e p) (hed p trivial) rfl)
        e'.symm.continuous.continuousOn (mapsTo_univ _ _)
          (contMDiffOn_id.congr fun y _ => e'.apply_symm_apply y)
  exact ⟨⟨e'.toEquiv, he0, h1⟩, (funext fun p => hwe p trivial : (v k).1.toFun ∘ e = w) ▸ hw⟩

end Approach

section Families

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P}
  (hJ : IsSmoothFamily J' e₀) {ι : Type*} {l : Filter ι} {b : ι → P} (hb : Tendsto b l (𝓝 e₀))
  (x : X)
include hJ hb

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The structures of a smooth family depend continuously on the parameters. -/
theorem IsSmoothFamily.tendsto_structureAt :
    Tendsto (fun k => structureAt (J' (b k)) x) l (𝓝 (structureAt (J' e₀) x)) := by
  obtain ⟨O, hO, -, hJs⟩ := hJ
  have h1 := ContinuousAt.comp (f := fun e : P => (e, extChartAt 𝓘(ℝ, E) x x))
    (g := fun q : P × E => structureInChart (J' q.1) x q.2) (x := e₀)
    (contDiffAt_structureInChart_family (hJs.contMDiffAt (x := (e₀, x))
      (prod_mem_nhds hO univ_mem))).continuousAt (continuousAt_id.prodMk continuousAt_const)
  simpa only [Function.comp_def, structureInChart_self] using h1.tendsto.comp hb

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Near a point the structures of a smooth family have one Lipschitz constant. -/
theorem IsSmoothFamily.exists_lipschitzOnWith : ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x),
    ∀ᶠ k in l, LipschitzOnWith C (structureInChart (J' (b k)) x) N := by
  obtain ⟨O, hO, -, hJs⟩ := hJ
  obtain ⟨C, N, hN, hC⟩ := ((contDiffAt_structureInChart_family (hJs.contMDiffAt (x := (e₀, x))
    (prod_mem_nhds hO univ_mem))).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨N₁, hN₁, N₂, hN₂, h1⟩ := mem_nhds_prod_iff.1 hN
  refine ⟨C, N₂, hN₂, (hb.eventually hN₁).mono fun q hq => .of_dist_le_mul fun y hy y' hy' => ?_⟩
  simpa using hC.dist_le_mul _ (h1 (mk_mem_prod hq hy)) _ (h1 (mk_mem_prod hq hy'))

end Families

variable {J' : ℝ → EndoField E X} {t₀ : ℝ}

/-- **Curves near a clean curve.** Near a curve that is clean off the finite set `Z`, all curves
are, off a given neighbourhood `W` of `Z`, parametrised by the old surface, with derivatives. -/
theorem exists_map_of_around (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀)) (hu : u.IsHolomorphic fun _ => J' t₀)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {Z : Finset u.carrier}
    (hZ : ∀ x y, u.toFun x = u.toFun y → x = y ∨ x ∈ Z ∧ y ∈ Z)
    (hZ' : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∈ range i → p ∈ Z) {W : Set u.carrier}
    (hW : IsOpen W) (hZW : ↑Z ⊆ W) {𝒰 : Set (u.carrier → X)} (h𝒰 : 𝒰 ∈ nearTangent E u.toFun)
    {V : Set X} (hV : IsOpen V) (hWV : u.toFun '' closure W ⊆ V) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
      ∃ (O : Opens u.carrier) (e : u.carrier → q.2.carrier), Wᶜ ⊆ O ∧
        IsOpenEmbedding (fun p : O => e p) ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e O ∧
        (∀ p ∈ O, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p)) ∧
        (∃ w ∈ 𝒰, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w ∧
          MapsTo w ((𝓡∂ 2).boundary u.carrier) (range i) ∧ ∀ p ∈ O, q.2.toFun (e p) = w p) ∧
        ∀ y ∉ e '' Wᶜ, q.2.toFun y ∈ V := by
  have hJ' : ∀ᶠ t in 𝓝 t₀, IsAlmostComplexStructure (J' t) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  refine eventually_iSup.2 fun P => eventually_map.2 ?_
  let l : Filter (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    (𝓝 t₀ ×ˢ u.exactApproach P) ⊓ 𝓟 {q | q.2.1.IsHolomorphic fun _ => J' q.1}
  have hl : Tendsto Prod.fst l (𝓝 t₀) := tendsto_fst.mono_left inf_le_left
  have hl' : ∀ᶠ q in l, q.2.1.IsHolomorphic fun _ => J' q.1 :=
    mem_inf_of_right (mem_principal_self _)
  refine eventually_inf_principal.1 (exists_map_of_approach (l := l) (J' := fun q => J' q.1)
    (v := Prod.snd) hi hc hJ'.self_of_nhds hσ (Z.finite_toSet.image u.toFun).isClosed hu.1
    (fun p hp => ?_) (hl.eventually hJ') (fun p _ => hJ.tendsto_structureAt hl _)
    (fun p _ => hJ.exists_lipschitzOnWith hl _) (tendsto_snd.mono_left inf_le_left)
    (hl'.mono fun q hq => ⟨hq.1, fun y _ => hq.2 y⟩) hW (fun p ⟨q, hq, hqp⟩ => ?_) h𝒰 hV hWV)
  · have hp' : p ∉ Z := fun h => hp ⟨p, h, rfl⟩
    refine ⟨hu.2 p, hu' p, fun q hq => (hZ q p hq).resolve_right fun h => hp' h.2, fun h => ?_⟩
    by_contra hpb
    exact hp' (hZ' p ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.2 hpb) h)
  · exact (hZ q p hqp).elim (fun h => h ▸ hZW hq) fun h => hZW h.2

/-- **All curves near a clean curve** are parametrised by the old surface, with derivatives. -/
theorem exists_diffeomorph_of_around (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀))
    (hu : u.IsHolomorphic fun _ => J' t₀) (hu' : IsClean E u) {𝒰 : Set (u.carrier → X)}
    (h𝒰 : 𝒰 ∈ nearTangent E u.toFun) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
      ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e ∈ 𝒰 := by
  refine eventually_iSup.2 fun P => eventually_map.2 ?_
  let l : Filter (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    (𝓝 t₀ ×ˢ u.exactApproach P) ⊓ 𝓟 {q | q.2.1.IsHolomorphic fun _ => J' q.1}
  have hl : Tendsto Prod.fst l (𝓝 t₀) := tendsto_fst.mono_left inf_le_left
  have hJ' : ∀ᶠ t in 𝓝 t₀, IsAlmostComplexStructure (J' t) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  exact eventually_inf_principal.1 (exists_diffeomorph_of_approach (l := l) (J' := fun q => J' q.1)
    (v := Prod.snd) hi hc hJ'.self_of_nhds hσ hu hu' (hl.eventually hJ')
    (hJ.tendsto_structureAt hl) (hJ.exists_lipschitzOnWith hl) (tendsto_snd.mono_left inf_le_left)
    (mem_inf_of_right (mem_principal_self _)) h𝒰)

end BareCurves
