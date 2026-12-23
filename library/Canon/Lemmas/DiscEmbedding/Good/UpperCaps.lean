import Canon.Lemmas.DiscEmbedding.Good.CapNegligible
import Canon.Lemmas.DiscEmbedding.Good.JoinUpper
import Canon.Lemmas.DiscEmbedding.Good.UpperOpens
import Canon.Lemmas.DiscEmbedding.Grope.StoreySurfaces

/-!
# Negligible caps in a connected open set with null loops

Round the upper parts of a storey whose caps' double loops die off the base and the body there are
thin open sets with null loops, and they join into one connected open set which holds the caps
and their dual tori.  Self finger moves there make the caps negligible, and they are caps of a
storey with the same body; then they are negligible also in all that is off the base and the body.
The same fingers inside a given thin open set make the caps negligible in every open set
about it in which their double loops die, and the new double loops die there too.

## Main results

* `DiscEmbedding.PlumbedDiscs.isNegligible_iUnion_of_subset`: negligibility in larger open sets.
* `DiscEmbedding.IsStorey.exists_upperCaps`: the storey with the open set about its caps.
* `DiscEmbedding.IsStorey.exists_thinCaps`: caps negligible in a given open set by fingers in a
  thin part of it.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [LocallyPathConnectedSpace M] {X S : Set M}
  {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}

omit [FiniteDimensional ℝ EM] in
/-- Discs negligible in an open set which holds their insides are negligible in every larger open
set which their rims miss. -/
theorem PlumbedDiscs.isNegligible_iUnion_of_subset {ι : Type*} [Finite ι]
    {D : ι → PlumbedDiscs J M Unit} {U W : Set M} (hW : IsOpen W)
    (hrim : ∀ k i x, ‖x‖ = 1 → (D k).toFun i (x, 0) ∉ W) (hU : IsOpen U) (hUW : U ⊆ W)
    (hball : ∀ k i x, ‖x‖ < 1 → (D k).toFun i (x, 0) ∈ U)
    (hneg : IsNegligible U (⋃ k, (D k).support)) :
    IsNegligible W (⋃ k, (D k).support) := by
  have := Fintype.ofFinite ι
  set C := ⋃ k, (D k).support
  intro γ hγ
  obtain ⟨β, hβ, hβn⟩ := exists_nullhomotopic_pathComponentIn hγ
  set V := pathComponentIn W (γ 1 : M)
  have hVW : V ⊆ W := pathComponentIn_subset
  have hV : IsPathConnected V := isPathConnected_pathComponentIn (γ 1).2.1
  obtain ⟨hc', hker⟩ := PlumbedDiscs.surjective_and_ker_le_normalClosure (hW.pathComponentIn _) hV
    (fun k i x hx h => hrim k i x hx (hVW h)) hU.isClosed_compl
    (fun k => disjoint_left.2 fun p hp hs => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hs
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
      exacts [hp.2 (hball k i x h), hrim k i x h (hVW hp.1)]) Finset.univ (V \ C) (by simp [V, C])
  have := isPathConnected_iff_pathConnectedSpace.1 hc'
  let γ' : C(Circle, ↥(V \ C)) := ⟨fun u => ⟨γ u, hβ u ▸ (β u).2, (γ u).2.2⟩, by fun_prop⟩
  have hin : γ = (ContinuousMap.inclusion (sdiff_subset_sdiff_left hVW)).comp γ' :=
    ContinuousMap.ext fun u => Subtype.ext rfl
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop (γ' 1) γ'
  have hdie : FundamentalGroup.map
      (ContinuousMap.inclusion (sdiff_subset : V \ C ⊆ V)) (γ' 1) g = 1 := by
    refine (hg.map _).eq_one_iff_nullhomotopic.2 ?_
    have he : β = (ContinuousMap.inclusion (sdiff_subset : V \ C ⊆ V)).comp γ' :=
      ContinuousMap.ext fun u => Subtype.ext (hβ u)
    exact he ▸ hβn
  set f := FundamentalGroup.map
    (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := C) hVW)) (γ' 1)
  suffices hle : (FundamentalGroup.map
      (ContinuousMap.inclusion (sdiff_subset : V \ C ⊆ V)) (γ' 1)).ker ≤ f.ker by
    rw [hin]
    exact (hg.map _).eq_one_iff_nullhomotopic.1 (hle hdie)
  refine (hker sdiff_subset (γ' 1)).2.trans (Subgroup.normalClosure_le_normal ?_)
  rintro g ⟨δ, hg, δ', hnull, hδ⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  refine (hg.map _).eq_one_iff_nullhomotopic.2 ?_
  -- the loop bounds in `U`, off the discs
  have hVU : V \ Uᶜ ⊆ U := fun p hp => not_not.1 hp.2
  let α : C(Circle, ↥(U \ C)) :=
    ⟨fun u => ⟨δ u, hδ u ▸ hVU (δ' u).2, (δ u).2.2⟩, by fun_prop⟩
  have hα : ((ContinuousMap.inclusion (sdiff_subset : U \ C ⊆ U)).comp α).Nullhomotopic := by
    have he : (ContinuousMap.inclusion (sdiff_subset : U \ C ⊆ U)).comp α =
        (ContinuousMap.inclusion hVU).comp δ' :=
      ContinuousMap.ext fun u => Subtype.ext (hδ u).symm
    exact he ▸ hnull.comp_right _
  have he : (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := C) hVW)).comp δ =
      (ContinuousMap.inclusion (sdiff_subset_sdiff_left hUW)).comp α :=
    ContinuousMap.ext fun u => Subtype.ext rfl
  rw [he]
  exact (hneg α hα).comp_right _

omit [FiniteDimensional ℝ EM] [T2Space M] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- Dual tori in an open set which start in one path component of it are dual tori there. -/
theorem DualTori.exists_pathComponentIn {ι : Type*} {D : PlumbedDiscs J M ι} {V : Set M} {p : M}
    (T : DualTori J Vᶜ D) (hVJ : V ⊆ J.interior M)
    (h0 : ∀ i, T.torus i (0, 0) ∈ pathComponentIn V p) :
    ∃ T' : DualTori J (pathComponentIn V p)ᶜ D, T'.torus = T.torus := by
  set U := pathComponentIn V p
  have hUV : U ⊆ V := pathComponentIn_subset
  have hJU : J.interior M \ Uᶜ = U := by
    rw [Set.sdiff_compl]; exact inter_eq_right.2 (hUV.trans hVJ)
  have hJV : J.interior M \ Vᶜ = V := by rw [Set.sdiff_compl]; exact inter_eq_right.2 hVJ
  have hin : ∀ i q, T.torus i q ∈ U := fun i q => by
    have huniv : IsPathConnected (univ : Set (ℂ × ℂ)) := convex_univ.isPathConnected univ_nonempty
    show T.torus i q ∈ pathComponentIn V p
    rw [← pathComponentIn_congr (h0 i)]
    exact (huniv.image (T.isTube i).contMDiff.continuous).subset_pathComponentIn
      ⟨(0, 0), trivial, rfl⟩ (image_subset_iff.2 fun r _ => not_not.1 (T.notMem i r))
      ⟨q, trivial, rfl⟩
  have hnull : ∀ i a d, IsNullIn (J.interior M \ Vᶜ) (T.torus i) a d 0 →
      IsNullIn (J.interior M \ Uᶜ) (T.torus i) a d 0 := fun i a d hn => by
    rw [hJV] at hn
    rw [hJU]
    obtain ⟨γ, hγ, hγn⟩ := hn
    obtain ⟨δ, hδ, hδn⟩ := exists_nullhomotopic_pathComponentIn hγn
    have hγ1 : (γ 1 : M) ∈ U := by
      have := hγ 0
      simp only [mul_zero, Circle.exp_zero] at this
      exact this ▸ hin i _
    exact ⟨(ContinuousMap.inclusion (pathComponentIn_congr hγ1).subset).comp δ,
      fun r => (hδ _).trans (hγ r), hδn.comp_right _⟩
  exact ⟨{
    torus := T.torus
    isTube := T.isTube
    notMem := fun i q h => h (hin i q)
    thin := fun L hL hLc => T.thin L (hJV.symm ▸ (hJU ▸ hL).trans hUV) hLc
    mem_support := T.mem_support
    mem_disc := T.mem_disc
    disc_eq := T.disc_eq
    level := T.level
    disjoint := T.disjoint
    null_fst := fun i => hnull i _ _ (T.null_fst i)
    null_snd := fun i => hnull i _ _ (T.null_snd i) }, rfl⟩

variable [IsManifold J 1 M]

omit [IsManifold J 1 M] in
/-- Moved caps negligible in an open set which holds their insides are negligible in every larger
open set off the body, and do not disconnect it. -/
theorem IsStorey.isNegligible_caps_of_subset (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k))
    {D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1} {K U W : Set M}
    (hD' : ∀ d ∈ P, d.2.IsMovedIn (D' d) K) (hW : IsOpen W)
    (hWG : Disjoint W (storeyBody P S)) (hU : IsOpen U) (hUW : U ⊆ W)
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U)
    (hneg : IsNegligible U (⋃ d ∈ P, (D' d).support)) :
    (IsPathConnected W → IsPathConnected (W \ ⋃ d ∈ P, (D' d).support)) ∧
      IsNegligible W (⋃ d ∈ P, (D' d).support) := by
  obtain ⟨-, hPfin, -, -⟩ := h.storeyBody_spec hC
  obtain ⟨_, _, _, _, _, hfin, _⟩ := IsStorey.exists_components_hung.{u, _, _, _, 0} h
  have := hPfin.to_subtype
  have : ∀ d : P, Finite d.1.1 := fun d => (hfin d.1 d.2).1
  choose E _ hEto hEs _ using fun k : Σ d : P, d.1.1 => (D' k.1.1).exists_single k.2
  have hsupp : ⋃ d ∈ P, (D' d).support = ⋃ k, (E k).support := by
    simp only [hEs]
    refine subset_antisymm (fun p hp => ?_) (iUnion_subset fun k => ?_)
    · obtain ⟨d, hd, hp⟩ := mem_iUnion₂.1 hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨⟨⟨d, hd⟩, i⟩, hi⟩
    · exact fun p hp => mem_iUnion₂.2 ⟨k.1.1, k.1.2, mem_iUnion.2 ⟨k.2, hp⟩⟩
  rw [hsupp] at hneg ⊢
  have hrim : ∀ k i x, ‖x‖ = 1 → (E k).toFun i (x, 0) ∉ W := fun k i x hx hxW => by
    obtain ⟨δ, hδ, hr⟩ := (hD' _ k.1.2).rim
    rw [hEto, hr k.2 x 0 (by linarith)] at hxW
    exact disjoint_left.1 hWG hxW (h.rim_mem_storeyBody hC k.1.2 hx)
  have := Fintype.ofFinite (Σ d : P, d.1.1)
  exact ⟨fun hWc => (PlumbedDiscs.surjective_and_ker_le_normalClosure hW hWc hrim isClosed_empty
      (fun _ => by simp) Finset.univ (W \ ⋃ k, (E k).support) (by simp)).1,
    PlumbedDiscs.isNegligible_iUnion_of_subset hW hrim hU hUW
      (fun k i x hx => by rw [hEto]; exact hball _ k.1.2 _ x hx) hneg⟩

/-- **Negligible caps in a connected open set with null loops.**  The caps of a storey of height at
least `3` whose double point loops die off the base and the body move to caps of a storey with the
same body, inside a connected open set whose loops die there; they are negligible in it and in all
that is off the base and the body. -/
theorem IsStorey.exists_upperCaps (h : IsStorey J X C n P S) (hn : 3 ≤ n)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hX : IsClosed X)
    (hdim : Module.finrank ℝ EM = 4) (o : Manifold.Orientation J M)
    (hWc : IsPathConnected ((J.interior M \ X) \ storeyBody P S))
    (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops ((J.interior M \ X) \ storeyBody P S)) :
    ∃ (D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1) (U K : Set M),
      IsOpen U ∧ IsPathConnected U ∧ U ⊆ (J.interior M \ X) \ storeyBody P S ∧
      (∀ (x : ↥((J.interior M \ X) \ storeyBody P S)) (c : Path x x),
        (∀ t, (c t : M) ∈ U) → c.Homotopic (Path.refl x)) ∧
      IsCompact K ∧ K ⊆ U ∧
      (∀ d ∈ P, d.2.IsMovedIn (D' d) K ∧ (D' d).IsBalancedSelf ∧
        ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U) ∧
      IsNegligible U (⋃ d ∈ P, (D' d).support) ∧
      IsPathConnected (((J.interior M \ X) \ storeyBody P S) \ ⋃ d ∈ P, (D' d).support) ∧
      IsNegligible ((J.interior M \ X) \ storeyBody P S) (⋃ d ∈ P, (D' d).support) ∧
      IsCapReplacement X P S U X D' ∧ IsStorey J X C n ((fun d => ⟨d.1, D' d⟩) '' P)
        (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) ∧
      storeyBody ((fun d => ⟨d.1, D' d⟩) '' P) (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) =
        storeyBody P S := by
  classical
  obtain ⟨hGc, hPfin, -, -⟩ := h.storeyBody_spec hC
  obtain ⟨_, _, _, _, _, hfin, _⟩ := IsStorey.exists_components_hung.{u, _, _, _, 0} h
  have := hPfin.to_subtype
  have : ∀ d : P, Finite d.1.1 := fun d => (hfin d.1 d.2).1
  set G := storeyBody P S
  set W := (J.interior M \ X) \ G
  have hJX : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hX
  have hW : IsOpen W := hJX.sdiff hGc
  have hWJ : W ⊆ J.interior M := sdiff_subset.trans sdiff_subset
  -- a thin neighbourhood of the next upper part, with null loops
  obtain ⟨T₀, -, hcut, -⟩ := h.exists_isUpperCut
  set L : ℕ → Set M := fun j => T₀ j ∪ ⋃ d ∈ P, d.2.support
  have hL : ∀ j, 1 ≤ j → j ≤ n → _ := fun j h1 h2 => hcut.spec hPfin h1 h2
  obtain ⟨-, hLS₀, hLX, -, hnext⟩ := hL (n - 2) (by omega) (by omega)
  obtain ⟨-, hthin⟩ := hnext (by omega)
  obtain ⟨hLc, hLS, -, hcaps, hnext'⟩ := hL (n - 1) (by omega) (by omega)
  obtain ⟨N', hN', hLN', hN'X, hloops⟩ := (hthin _ hJX
    (fun y hy => ⟨h.subset_interior (hLS₀ hy), disjoint_left.1 hLX hy⟩) sdiff_subset).1
  rw [show n - 2 + 1 = n - 1 by omega] at hLN'
  set T := L (n - 1)
  have hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ T \ G := fun d hd i x hx =>
    ⟨hcaps d hd (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩),
      fun hG => hG.2 (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 hx, rfl⟩⟩)⟩
  -- the pieces are open caps
  have hpieces : ∃ (m : ℕ) (c : Fin m → Set M),
      (∀ k, IsPreconnected (c k)) ∧ T \ G = ⋃ k, c k := by
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ d : P, d.1.1)
    refine ⟨r, fun k => (fun x : ℂ => (e.symm k).1.1.2.toFun (e.symm k).2 (x, 0)) '' ball 0 1,
      fun k => (isPreconnected_ball).image _ (((e.symm k).1.1.2.contMDiffOn _).continuousOn.comp
        (by fun_prop) fun x hx => ⟨ball_subset_ball one_le_two hx,
          mem_ball_self (e.symm k).1.1.2.radius_pos⟩), ?_⟩
    ext p
    constructor
    · rintro ⟨hpT, hpG⟩
      have hop : p ∈ ⋃ d ∈ P, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 := by
        by_contra hno
        exact hpG ⟨hLS hpT, hno⟩
      obtain ⟨d, hd, hop⟩ := mem_iUnion₂.1 hop
      obtain ⟨i, hop⟩ := mem_iUnion.1 hop
      exact mem_iUnion.2 ⟨e ⟨⟨d, hd⟩, i⟩, by rw [Equiv.symm_apply_apply]; exact hop⟩
    · intro hp
      obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hp
      exact hball _ (e.symm k).1.2 _ x (mem_ball_zero_iff.1 hx)
  obtain ⟨N, V, k₀, hN, hTN, hNN', hV, hVW, hNV, hk₀, hTk, hVloops⟩ :=
    exists_isOpen_join_diff hdim hW hWc hWJ (disjoint_left.2 fun p hp => hp.2) hGc
      (h.isSurfaceCovered.mono sdiff_subset) hN' (fun p hp => (hN'X hp).1)
      (fun p hp => ⟨hN'X hp.1, hp.2⟩)
      (hloops _ hW hWJ (disjoint_left.2 fun p hp => hp.2) subset_rfl hnull) hLc
      (h.isSurfaceCovered.mono hLS) hLN' hpieces
  set U := pathComponentIn V k₀
  have hUW : U ⊆ W := pathComponentIn_subset.trans hVW
  have hballU : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U :=
    fun d hd i x hx => hTk (hball d hd i x hx)
  -- the tori
  choose R hR using ((hnext' (by omega)).2 N hN hTN fun p hp => (hN'X (hNN' hp)).1).2
    V hV (hVW.trans hWJ) (disjoint_left.2 fun p hp => (hVW hp).2) hNV
  have hrimW : ∀ d ∈ P, ∀ i x, ‖x‖ = 1 → d.2.toFun i (x, 0) ∉ W := fun d hd i x hx hxW =>
    hxW.2 (h.rim_mem_storeyBody hC hd hx)
  choose R' hR' using fun d (hd : d ∈ P) => (R d hd).exists_pathComponentIn (hVW.trans hWJ)
    (p := k₀) fun i => by
      obtain ⟨x, hx, hxe⟩ := (R d hd).mem_disc i 0 le_rfl
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
      · exact hxe ▸ hballU d hd i x hlt
      · beta_reduce at hxe
        have hxV : d.2.toFun i (x, 0) ∈ V := hxe.symm ▸ not_not.1 ((R d hd).notMem i (0, 0))
        exact absurd (hVW hxV) (hrimW d hd i x heq)
  obtain ⟨D', K, hK, hKU, hD', hrep, hS', hbody, hneg⟩ := h.exists_selfMoves_caps hC o hdim
    (hV.pathComponentIn k₀) (hUW.trans hWJ)
    (disjoint_left.2 fun p hp hm => hm.elim (hUW hp).1.2 (hUW hp).2) hballU R'
    fun d hd e he hne i z w _ => by rw [hR' d hd]; exact hR d hd e he hne i (z, w)
  have hball' : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U := fun d hd i x hx => by
    rcases (hD' d hd).1.core i x hx.le with e | ⟨-, m⟩
    exacts [e ▸ hballU d hd i x hx, hKU m]
  obtain ⟨hWc', hnegW⟩ := h.isNegligible_caps_of_subset hC (fun d hd => (hD' d hd).1) hW
    (disjoint_left.2 fun p hp => hp.2) (hV.pathComponentIn k₀) hUW hball' hneg
  exact ⟨D', U, K, hV.pathComponentIn k₀, isPathConnected_pathComponentIn hk₀, hUW,
    fun x c hc => hVloops x c fun t => pathComponentIn_subset (hc t), hK, hKU,
    fun d hd => ⟨(hD' d hd).1, (hD' d hd).2, hball' d hd⟩, hneg, hWc' hWc, hnegW,
    hrep, hS', hbody⟩

/-- **Caps made negligible by fingers in a thin set.**  Given two adjacent upper parts of a
storey and the top stages in the thinner one, an open set `N` about the thicker one and an open set
`V` off the base and the body which holds `N` less the body and in which the double loops of the
caps die, the caps move inside `V` and `N` to caps of a storey with the same body whose double
loops still die in `V`; they are negligible in every open set off the body which holds `N` less
the body. -/
theorem IsStorey.exists_thinCaps (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hdim : Module.finrank ℝ EM = 4)
    (o : Manifold.Orientation J M) {K₁ L₁ K₂ L₂ : Set M}
    (a : IsUpperPart J X P S (storeyBody P S) K₁ L₁)
    (b : IsUpperPart J X P S (storeyBody P S) K₂ L₂) (hsub : K₂ ⊆ K₁) (hdisj : Disjoint K₂ L₁)
    (htop : ∀ d ∈ P, ∃ (κ' : Type u) (T : TubedDiscs J M κ') (s : Bool)
      (D : PlumbedDiscs J M {pq // pq ∈ T.pairs}), d = ⟨_, D⟩ ∧ IsTopStage J X P S T s D ∧
        ∀ pq ∈ T.pairs, T.punctured pq ⊆ K₂ ∧ Disjoint (T.punctured pq) L₂)
    {N V : Set M} (hN : IsOpen N) (hKN : K₁ ⊆ N) (hNi : N ⊆ J.interior M) (hV : IsOpen V)
    (hVi : V ⊆ J.interior M) (hVX : Disjoint V (X ∪ storeyBody P S))
    (hNV : N \ storeyBody P S ⊆ V) (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops V) :
    ∃ (D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1) (K : Set M),
      IsCompact K ∧ K ⊆ V ∩ N ∧
      (∀ d ∈ P, d.2.IsMovedIn (D' d) K ∧ (D' d).IsBalancedSelf ∧
        (D' d).HasNullDoubleLoops V ∧ ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ V ∩ N) ∧
      (∀ V', IsOpen V' → Disjoint V' (storeyBody P S) → N \ storeyBody P S ⊆ V' →
        (IsPathConnected V' → IsPathConnected (V' \ ⋃ d ∈ P, (D' d).support)) ∧
          IsNegligible V' (⋃ d ∈ P, (D' d).support)) ∧
      (∃ U, IsCapReplacement X P S U X D') ∧ IsStorey J X C n ((fun d => ⟨d.1, D' d⟩) '' P)
        (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) ∧
      storeyBody ((fun d => ⟨d.1, D' d⟩) '' P) (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) =
        storeyBody P S := by
  obtain ⟨hGc, hPfin, -, -⟩ := h.storeyBody_spec hC
  obtain ⟨N', hN', hKN', hN'N, hloops⟩ :=
    a.exists_isOpen_loops_null b hsub hdisj hN hKN hNi
  set G := storeyBody P S
  set U := N' \ G
  have hU : IsOpen U := hN'.sdiff hGc
  have hUV : U ⊆ V := (sdiff_subset_sdiff_left hN'N).trans hNV
  have hUN : U ⊆ V ∩ N := fun p hp => ⟨hUV hp, hN'N hp.1⟩
  have hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U := fun d hd i x hx =>
    ⟨hKN' (b.caps d hd (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)),
      fun hG => hG.2 (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 hx, rfl⟩⟩)⟩
  obtain ⟨_, _, _, _, _, hfin, _⟩ := IsStorey.exists_components_hung.{u, _, _, _, 0} h
  have htori : ∀ d ∈ P, ∃ T' : DualTori J Uᶜ d.2,
      ∀ e ∈ P, e ≠ d → ∀ i p, T'.torus i p ∉ e.2.support := fun d hd => by
    obtain ⟨κ', T, t, D, rfl, ht, hp⟩ := htop d hd
    exact ht.exists_dualTori b hp hPfin
      (fun e he => have := (hfin e he).1; e.2.isClosed_support) hN' hKN' (hN'N.trans hNi) hU
      (hUV.trans hVi) (disjoint_left.2 fun p hp => hp.2) subset_rfl
  choose R hR using htori
  obtain ⟨D', K, hK, hKU, hD', hrep, hS', hbody, hneg⟩ := h.exists_selfMoves_caps hC o hdim hU
    (hUV.trans hVi) (hVX.mono_left hUV) hball R
    fun d hd e he hne i z w _ => hR d hd e he hne i (z, w)
  have hball' : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U := fun d hd i x hx => by
    rcases (hD' d hd).1.core i x hx.le with e | ⟨-, m⟩
    exacts [e ▸ hball d hd i x hx, hKU m]
  refine ⟨D', K, hK, hKU.trans hUN, fun d hd => ⟨(hD' d hd).1, (hD' d hd).2,
    fun pq hpq _ x c hc => ?_, fun i x hx => hUN (hball' d hd i x hx)⟩, fun V' hV' hV'G hNV' =>
      h.isNegligible_caps_of_subset hC (fun d hd => (hD' d hd).1) hV' hV'G hU
        ((sdiff_subset_sdiff_left hN'N).trans hNV') hball' hneg, ⟨U, hrep⟩,
    hS', hbody⟩
  -- a new double loop runs in the thin set
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap c
  obtain rfl : γ 1 = x := by simpa using hγ 0
  rw [← show FundamentalGroup.circleLoop γ = c from Path.ext (funext hγ)]
  refine (FundamentalGroup.circleLoop_homotopic_refl_iff γ).2
    (hloops V hV hVi (hVX.mono_right subset_union_right) hNV hnull γ fun z => ?_)
  obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
  rw [hγ t, hc t]
  obtain ⟨h1, h2⟩ := (D' d).norm_pairs pq hpq
  have hr := (D' d).radius_pos
  exact (hball' d hd pq.1.1 _ (mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1
    (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith))
    (by linarith [t.2.2]) t.2.1 (by ring)))).1

end DiscEmbedding
