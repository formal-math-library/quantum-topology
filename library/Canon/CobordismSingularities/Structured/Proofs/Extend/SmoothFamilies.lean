import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approx
import Canon.CobordismSingularities.Structured.Proofs.Extend.FibreDiffeo
import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies

/-!
# Smooth families near compact sets

A family of smooth maps which at one parameter is an injective immersion of a compact part of a
submanifold has near that parameter a smooth family of left inverses, and followed by a map
smooth near the compact image it agrees there with a smooth family.  A family of maps which near
the points with non-negative radial coordinates is a product in the bands extends to their
reflections, commuting with these.

## Main definitions

* `CobordismSingularities.Extend.BandCoords.IsRadialFrame B e`: vectors along the radial
  coordinates.
* `CobordismSingularities.Extend.BandCoords.fold B e j`: the radial coordinates not below `j`
  made non-negative, and `unfoldAt`, which undoes it.

## Main results

* `CobordismSingularities.Extend.exists_isSmoothFamily_leftInverse`
* `CobordismSingularities.Extend.exists_isSmoothFamily_comp`
* `CobordismSingularities.Extend.BandCoords.exists_reflectionExtension`
-/

open Set Filter Canon Canon.Bordism
open HigherBord (extendZero isSmoothAlongFibres_smul isSmoothAlongFibres_const)
open scoped ContDiff Topology Manifold

noncomputable section

namespace CobordismSingularities.Extend

section Fibrewise

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Type} [TopologicalSpace P]
  {d : ℕ} {S : Set E} {h : E × P → F}

/-- Near a point of a submanifold at which the derivative of a map smooth along fibres is
injective on the tangent space, the map has left inverses smooth along fibres. -/
theorem exists_local_leftInverse (hS : IsSubmanifold d S) (hh : IsSmoothAlongFibres h univ)
    {z₀ : E × P} (hz₀ : z₀.1 ∈ S)
    (hinj : InjOn (fibreDeriv h z₀) (Submodule.span ℝ (tangentConeAt ℝ S z₀.1))) :
    ∃ (N : Set (E × P)) (N' : Set (F × P)) (g : F × P → E), IsOpen N ∧ IsOpen N' ∧ z₀ ∈ N ∧
      IsSmoothAlongFibres g N' ∧ ∀ z ∈ N, z.1 ∈ S → (h z, z.2) ∈ N' ∧ g (h z, z.2) = z.1 := by
  have hS' := hS.isFibrewiseSubmanifold (P := P)
  set T := Submodule.span ℝ (tangentConeAt ℝ S z₀.1) with hT
  obtain ⟨π, hπ⟩ := exists_projection T
  obtain ⟨O, W, σ, hO, hW, hzW, hσ, hval, huniq⟩ := hS'.exists_graph (p := z₀) hz₀ hT π hπ
  obtain ⟨hzO, hzσ⟩ := huniq z₀ hzW hz₀
  obtain ⟨L, hL⟩ := ((fibreDeriv h z₀).toLinearMap.comp T.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab))
  let L' : F →L[ℝ] T := LinearMap.toContinuousLinearMap L
  have hσh : IsSmoothAlongFibres (fun x : T × P ↦ h (σ x, x.2)) O :=
    hh.comp hσ hO isOpen_univ (mapsTo_univ _ _)
  let f : T × P → T := fun x ↦ L' (h (σ x, x.2))
  have hf : IsSmoothAlongFibres f O := hσh.comp_left L'
  set x₀ : T × P := (π z₀.1, z₀.2)
  have hdσ : HasFDerivAt (fun t ↦ σ (t, z₀.2)) (fibreDeriv σ x₀) x₀.1 := hσ.hasFDerivAt hzO
  have hdh : HasFDerivAt (fun e ↦ h (e, z₀.2)) (fibreDeriv h z₀) (σ (x₀.1, z₀.2)) := by
    rw [show σ (x₀.1, z₀.2) = z₀.1 from hzσ]
    exact hh.hasFDerivAt (mem_univ _)
  have hdf : fibreDeriv f x₀ = L'.comp ((fibreDeriv h z₀).comp (fibreDeriv σ x₀)) :=
    (L'.hasFDerivAt.comp x₀.1
      (HasFDerivAt.comp (g := fun e ↦ h (e, z₀.2)) x₀.1 hdh hdσ)).fderiv
  have hid : fibreDeriv f x₀ = ContinuousLinearMap.id ℝ T := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have h1 : fibreDeriv σ x₀ u ∈ T := by
      have := StrataSmoothing.mem_span_tangentConeAt_of_map (M := S) hdσ
        (((hO.preimage (Continuous.prodMk_left z₀.2)).eventually_mem hzO).mono
          fun t ht ↦ (hval _ ht).1) u
      rwa [show σ (x₀.1, z₀.2) = z₀.1 from hzσ] at this
    have h2 : π (fibreDeriv σ x₀ u) = u :=
      hσ.fibreDeriv_section hO π (ι := ContinuousLinearMap.id ℝ T)
        (fun y hy ↦ (hval y hy).2) hzO u
    have h3 : (⟨fibreDeriv σ x₀ u, h1⟩ : T) = u := (hπ _).symm.trans h2
    have h4 := LinearMap.congr_fun hL ⟨fibreDeriv σ x₀ u, h1⟩
    rw [hdf]
    exact h4.trans h3
  obtain ⟨G, hxG, hGO, hG, hGi⟩ := hf.exists_openPartialHomeomorph hO (q := x₀) hzO
    (ContinuousLinearEquiv.refl ℝ T) (by rw [hid]; rfl)
  let q : E × P → T × P := fun z ↦ (π z.1, z.2)
  let q' : F × P → T × P := fun y ↦ (L' y.1, y.2)
  have hqc : Continuous q := (π.continuous.comp continuous_fst).prodMk continuous_snd
  have hq'c : Continuous q' := (L'.continuous.comp continuous_fst).prodMk continuous_snd
  have hsymm : ∀ y ∈ q' ⁻¹' G.target, ((G.symm (q' y)).1, y.2) = G.symm (q' y) := fun y hy ↦ by
    have e := (hG _ (G.map_target hy)).symm.trans (G.right_inv hy)
    exact Prod.ext rfl (congrArg (fun x : T × P ↦ x.2) e).symm
  refine ⟨W ∩ q ⁻¹' G.source, q' ⁻¹' G.target, fun y ↦ σ ((G.symm (q' y)).1, y.2),
    hW.inter (G.open_source.preimage hqc), G.open_target.preimage hq'c, ⟨hzW, hxG⟩, ?_,
    fun z ⟨hzW, hzq⟩ hzS ↦ ?_⟩
  · exact hσ.comp (hGi.comp (IsSmoothAlongFibres.of_contDiff (P := P) (U := q' ⁻¹' G.target)
      L'.contDiff) (G.open_target.preimage hq'c) G.open_target fun y hy ↦ hy)
      (G.open_target.preimage hq'c) hO fun y hy ↦ by
        show ((G.symm (q' y)).1, y.2) ∈ O
        rw [hsymm y hy]
        exact hGO (G.map_target hy)
  · have hσq : σ (q z) = z.1 := (huniq z hzW hzS).2
    have hG' : G (q z) = q' (h z, z.2) := by
      rw [hG _ hzq]
      show (L' (h (σ (q z), z.2)), z.2) = _
      rw [hσq]
    refine ⟨by show q' (h z, z.2) ∈ G.target; rw [← hG']; exact G.map_source hzq, ?_⟩
    show σ ((G.symm (q' (h z, z.2))).1, z.2) = z.1
    rw [← hG', G.left_inv hzq]
    exact hσq

/-- A map smooth along fibres which over one parameter is an injective immersion of a compact
part of a submanifold has near it left inverses over the nearby parameters, smooth along fibres. -/
theorem exists_leftInverse_nhds (hS : IsSubmanifold d S) (hh : IsSmoothAlongFibres h univ)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ S) {a₀ : P}
    (hinj : InjOn (fun x ↦ h (x, a₀)) K)
    (himm : ∀ x ∈ K, InjOn (fibreDeriv h (x, a₀)) (Submodule.span ℝ (tangentConeAt ℝ S x))) :
    ∃ (U : Set P) (N : Set E) (Θ : F × P → E), IsOpen U ∧ a₀ ∈ U ∧ IsOpen N ∧ K ⊆ N ∧
      IsSmoothAlongFibres Θ (univ ×ˢ U) ∧ ∀ a ∈ U, ∀ x ∈ S ∩ N, Θ (h (x, a), a) = x := by
  classical
  have := FiniteDimensional.proper ℝ F
  have hhc : Continuous h := continuousOn_univ.1 hh.continuousOn
  choose! N N' g hN hN' hxN hg hval using
    fun x (hx : x ∈ K) ↦ exists_local_leftInverse hS hh (z₀ := (x, a₀)) (hKS hx) (himm x hx)
  -- around the value at each point a ball in which only nearby points have their values
  have hball : ∀ x ∈ K, ∃ ε > (0 : ℝ), ∃ (U : Set P) (M : Set E), IsOpen U ∧ a₀ ∈ U ∧
      IsOpen M ∧ K ⊆ M ∧ Metric.closedBall (h (x, a₀)) ε ×ˢ U ⊆ N' x ∧
      ∀ a ∈ U, ∀ z ∈ S ∩ M, h (z, a) ∈ Metric.closedBall (h (x, a₀)) ε →
        g x (h (z, a), a) = z := by
    intro x hx
    have hbad : IsClosed ((fun z ↦ h (z, a₀)) '' (K \ {z | (z, a₀) ∈ N x})) :=
      ((hK.diff ((hN x hx).preimage (Continuous.prodMk_left a₀))).image
        (hhc.comp (Continuous.prodMk_left a₀))).isClosed
    have hD : {y | (y, a₀) ∈ N' x} \ (fun z ↦ h (z, a₀)) '' (K \ {z | (z, a₀) ∈ N x}) ∈
        𝓝 (h (x, a₀)) := by
      refine (((hN' x hx).preimage (Continuous.prodMk_left a₀)).sdiff hbad).mem_nhds
        ⟨(hval x hx (x, a₀) (hxN x hx) (hKS hx)).1, ?_⟩
      rintro ⟨z, ⟨hz, hzN⟩, he⟩
      exact hzN (hinj hz hx he ▸ hxN x hx)
    obtain ⟨ε, hε, hεD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hD
    obtain ⟨u, v, -, hv, hu, hav, huv⟩ := generalized_tube_lemma
      (isCompact_closedBall (h (x, a₀)) ε) isCompact_singleton (hN' x hx)
      fun y ⟨hy, (ha : y.2 = a₀)⟩ ↦ by
        have := (hεD hy).1
        rwa [show y = (y.1, a₀) from Prod.ext rfl ha]
    obtain ⟨M, v', hM, hv', hKM, hav', hMv⟩ := generalized_tube_lemma hK
      (isCompact_singleton (x := a₀))
      ((hN x hx).union (Metric.isClosed_closedBall.isOpen_compl.preimage hhc) :
        IsOpen (N x ∪ h ⁻¹' (Metric.closedBall (h (x, a₀)) ε)ᶜ))
      fun z ⟨hz, (ha : z.2 = a₀)⟩ ↦ by
        obtain ⟨z, a⟩ := z
        obtain rfl : a = a₀ := ha
        exact or_iff_not_imp_left.2 fun hzN hb ↦ (hεD hb).2 ⟨z, ⟨hz, hzN⟩, rfl⟩
    exact ⟨ε, hε, v ∩ v', M, hv.inter hv', ⟨hav rfl, hav' rfl⟩, hM, hKM,
      fun y hy ↦ huv ⟨hu hy.1, hy.2.1⟩, fun a ha z hz hzb ↦
        (hval x hx (z, a) ((hMv (mk_mem_prod hz.2 ha.2)).resolve_right fun h' ↦ h' hzb) hz.1).2⟩
  choose! ε hε U M hU haU hM hKM hUN hgz using hball
  -- finitely many half balls contain the values
  obtain ⟨t, htK, htf, ht⟩ := hK.elim_finite_subcover_image
    (c := fun x ↦ (fun z ↦ h (z, a₀)) ⁻¹' Metric.ball (h (x, a₀)) (ε x / 2))
    (fun x _ ↦ Metric.isOpen_ball.preimage (hhc.comp (Continuous.prodMk_left a₀)))
    fun z hz ↦ mem_biUnion hz (Metric.mem_ball_self (half_pos (hε z hz)))
  have hglue : ∀ s : Finset E, (↑s ⊆ K) → ∃ (V : Set P) (L : Set E) (Θ : F × P → E),
      IsOpen V ∧ a₀ ∈ V ∧ IsOpen L ∧ K ⊆ L ∧ IsSmoothAlongFibres Θ (univ ×ˢ V) ∧
      ∀ a ∈ V, ∀ z ∈ S ∩ L, (∃ x ∈ s, h (z, a) ∈ Metric.closedBall (h (x, a₀)) (ε x / 2)) →
        Θ (h (z, a), a) = z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨univ, univ, fun _ ↦ 0, isOpen_univ, trivial, isOpen_univ, subset_univ _,
        isSmoothAlongFibres_const 0, fun a _ z _ ⟨x, hx, _⟩ ↦ absurd hx (Finset.notMem_empty x)⟩
    | @insert x s hxs ih =>
      intro hs
      rw [Finset.coe_insert, insert_subset_iff] at hs
      obtain ⟨V, L, Θ, hV, haV, hL, hKL, hΘ, hΘz⟩ := ih hs.2
      let b : ContDiffBump (h (x, a₀)) :=
        ⟨ε x / 2, ε x, half_pos (hε x hs.1), half_lt_self (hε x hs.1)⟩
      have hV' : IsOpen ((univ : Set F) ×ˢ (V ∩ U x)) := isOpen_univ.prod (hV.inter (hU x hs.1))
      have hbg : IsSmoothAlongFibres (fun q ↦ b q.1 • g x q) (univ ×ˢ (V ∩ U x)) := by
        refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
        by_cases hqb : q.1 ∈ Metric.closedBall (h (x, a₀)) (ε x)
        · exact ⟨N' x, hN' x hs.1, hUN x hs.1 ⟨hqb, hq.2.2⟩, isSmoothAlongFibres_smul (hN' x hs.1)
            (IsSmoothAlongFibres.of_contDiff b.contDiff) (hg x hs.1)⟩
        · refine ⟨_, Metric.isClosed_closedBall.isOpen_compl.preimage continuous_fst, hqb,
            (isSmoothAlongFibres_const (0 : E)).congr
              (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_fst) fun q' hq' ↦ ?_⟩
          rw [b.zero_of_le_dist (le_of_lt (not_le.1 hq')), zero_smul]
      refine ⟨V ∩ U x, L ∩ M x, fun q ↦ b q.1 • g x q + (1 - b q.1) • Θ q, hV.inter (hU x hs.1),
        ⟨haV, haU x hs.1⟩, hL.inter (hM x hs.1), subset_inter hKL (hKM x hs.1), ?_, ?_⟩
      · exact hbg.add (isSmoothAlongFibres_smul hV' (IsSmoothAlongFibres.of_contDiff
          (contDiff_const.sub b.contDiff)) (hΘ.mono fun q hq ↦ ⟨trivial, hq.2.1⟩))
      · rintro a ⟨haV, haU⟩ z ⟨hzS, hzL, hzM⟩ ⟨x', hx', hzx'⟩
        have hgx : h (z, a) ∈ Metric.closedBall (h (x, a₀)) (ε x) → g x (h (z, a), a) = z :=
          hgz x hs.1 a haU z ⟨hzS, hzM⟩
        show b (h (z, a)) • g x (h (z, a), a) + (1 - b (h (z, a))) • Θ (h (z, a), a) = z
        rcases Finset.mem_insert.1 hx' with rfl | hx'
        · rw [b.one_of_mem_closedBall hzx', hgx (Metric.closedBall_subset_closedBall
            (half_le_self (hε x' hs.1).le) hzx')]
          simp
        · rw [hΘz a haV z ⟨hzS, hzL⟩ ⟨x', hx', hzx'⟩]
          by_cases hb : b (h (z, a)) = 0
          · simp [hb]
          · rw [hgx (le_of_lt (not_le.1 fun hd ↦ hb (b.zero_of_le_dist hd))), ← add_smul]
            simp
  obtain ⟨V, L, Θ, hV, haV, hL, hKL, hΘ, hΘz⟩ := hglue htf.toFinset (by simpa using htK)
  obtain ⟨L', V', hL', hV'', hKL', haV', hLV⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := a₀))
    ((isOpen_biUnion fun x (_ : x ∈ t) ↦
      (Metric.isOpen_ball (x := h (x, a₀)) (ε := ε x / 2)).preimage hhc) :
        IsOpen (⋃ x ∈ t, h ⁻¹' Metric.ball (h (x, a₀)) (ε x / 2)))
    fun z ⟨hz, (ha : z.2 = a₀)⟩ ↦ by
      obtain ⟨z, a⟩ := z
      obtain rfl : a = a₀ := ha
      simpa using ht hz
  refine ⟨V ∩ V', L ∩ L', Θ, hV.inter hV'', ⟨haV, haV' rfl⟩, hL.inter hL',
    subset_inter hKL hKL', hΘ.mono fun q hq ↦ ⟨trivial, hq.2.1⟩, fun a ha z hz ↦ ?_⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hLV (mk_mem_prod hz.2.2 ha.2))
  exact hΘz a ha.1 z ⟨hz.1, hz.2.1⟩
    ⟨x, htf.mem_toFinset.2 hx, Metric.ball_subset_closedBall hzx⟩

end Fibrewise

section Families

variable {A : Type} [TopologicalSpace A] {r r' R d : ℕ} {U : Set A} {a₀ : A}
  {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} {K : Set (Fin r → ℝ)}

/-- **A family of immersions has a smooth family of left inverses** near a compact set of a
submanifold on which one member is injective. -/
theorem exists_isSmoothFamily_leftInverse {S : Set (Fin r → ℝ)} (hS : IsSubmanifold d S)
    (hU : IsOpen U) (ha₀ : a₀ ∈ U) (hΨ : IsSmoothFamily U Ψ) (hK : IsCompact K) (hKS : K ⊆ S)
    (hinj : InjOn (Ψ a₀) K)
    (himm : ∀ x ∈ K, InjOn (fderiv ℝ (Ψ a₀) x) (Submodule.span ℝ (tangentConeAt ℝ S x))) :
    ∃ (U' : Set A) (N : Set (Fin r → ℝ)) (Θ : A → (Fin r' → ℝ) → (Fin r → ℝ)),
      IsOpen U' ∧ a₀ ∈ U' ∧ U' ⊆ U ∧ IsOpen N ∧ K ⊆ N ∧ IsSmoothFamily U' Θ ∧
      ∀ a ∈ U', ∀ x ∈ S ∩ N, Θ a (Ψ a x) = x ∧
        ∀ u ∈ Submodule.span ℝ (tangentConeAt ℝ S x),
          fderiv ℝ (Θ a) (Ψ a x) (fderiv ℝ (Ψ a) x u) = u := by
  classical
  have hh : IsSmoothAlongFibres (fun q : (Fin r → ℝ) × U ↦ Ψ q.2 q.1) univ :=
    isSmoothFamily_iff_subtype.1 hΨ
  obtain ⟨V, N, Θ, hV, haV, hN, hKN, hΘ, hΘx⟩ :=
    exists_leftInverse_nhds hS hh hK hKS (a₀ := (⟨a₀, ha₀⟩ : U)) hinj himm
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  let Θ' : A → (Fin r' → ℝ) → (Fin r → ℝ) :=
    fun a y ↦ if ha : a ∈ U then Θ (y, ⟨a, ha⟩) else 0
  have hfam : IsSmoothFamily (W ∩ U) Θ' := by
    refine isSmoothFamily_iff_subtype.2 <| IsSmoothAlongFibres.congr
      ((hΘ.pullback (g := fun a : ↥(W ∩ U) ↦ (⟨a, a.2.2⟩ : U))
        (continuous_subtype_val.subtype_mk _)).mono fun q _ ↦ ⟨trivial, q.2.2.1⟩)
      isOpen_univ fun q _ ↦ dif_pos q.2.2.2
  refine ⟨W ∩ U, N, Θ', hW.inter hU, ⟨haV, ha₀⟩, inter_subset_right, hN, hKN, hfam,
    fun a ha x hx ↦ ?_⟩
  have hval : ∀ x ∈ S ∩ N, Θ' a (Ψ a x) = x := fun x hx ↦
    (dif_pos ha.2).trans (hΘx ⟨a, ha.2⟩ ha.1 x hx)
  refine ⟨hval x hx, fun u hu ↦ ?_⟩
  have h1 : HasFDerivWithinAt (fun y ↦ Θ' a (Ψ a y))
      ((fderiv ℝ (Θ' a) (Ψ a x)).comp (fderiv ℝ (Ψ a) x)) S x :=
    (((hfam.1 a ha).differentiable (by simp) _).hasFDerivAt.comp x
      ((hΨ.1 a ha.2).differentiable (by simp) x).hasFDerivAt).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y ↦ Θ' a (Ψ a y)) (ContinuousLinearMap.id ℝ _) S x :=
    (hasFDerivWithinAt_id x S).congr_of_eventuallyEq
      (eventually_of_mem (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hx.2))) hval) (hval x hx)
  exact LinearMap.eqOn_span (f := ((fderiv ℝ (Θ' a) (Ψ a x)).comp (fderiv ℝ (Ψ a) x)).toLinearMap)
    (g := (ContinuousLinearMap.id ℝ (Fin r → ℝ)).toLinearMap) (h1.unique_on h2) hu

/-- **A family followed by a map smooth near the image of a compact set** agrees near it with a
smooth family. -/
theorem exists_isSmoothFamily_comp {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (hU : IsOpen U) (ha₀ : a₀ ∈ U) (hΨ : IsSmoothFamily U Ψ)
    {c : A → Q} (hc : ContinuousOn c U) {g : (Fin r' → ℝ) × Q → (Fin R → ℝ)}
    {O : Set ((Fin r' → ℝ) × Q)} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (hK : IsCompact K)
    (hKO : ∀ x ∈ K, (Ψ a₀ x, c a₀) ∈ O) :
    ∃ (U' : Set A) (N : Set (Fin r → ℝ)) (Φ : A → (Fin r → ℝ) → (Fin R → ℝ)),
      IsOpen U' ∧ a₀ ∈ U' ∧ U' ⊆ U ∧ IsOpen N ∧ K ⊆ N ∧ IsSmoothFamily U' Φ ∧
      ∀ a ∈ U', ∀ x ∈ N, (Ψ a x, c a) ∈ O ∧ Φ a x = g (Ψ a x, c a) ∧
        ∀ u, fderiv ℝ (Φ a) x u = fderiv ℝ g (Ψ a x, c a) (fderiv ℝ (Ψ a) x u, 0) := by
  let C : Set ((Fin r' → ℝ) × Q) := (fun x ↦ (Ψ a₀ x, c a₀)) '' K
  have hC : IsCompact C := hK.image ((hΨ.1 a₀ ha₀).continuous.prodMk continuous_const)
  obtain ⟨C', hC', hCC', hC'O⟩ := exists_compact_between hC hO (image_subset_iff.2 hKO)
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ((⊤ : ℕ∞))) 𝓘(ℝ, (Fin r' → ℝ) × Q) hC.isClosed hCC'
  let g' : (Fin r' → ℝ) × Q → (Fin R → ℝ) := fun y ↦ θ y • g y
  have hg' : ContDiff ℝ ∞ g' := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ O
    · exact θ.contMDiff.contDiff.contDiffAt.smul (hg.contDiffAt (hO.mem_nhds hy))
    · exact (contDiffAt_const (c := (0 : Fin R → ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hC'.isClosed.isOpen_compl.mem_nhds fun h ↦ hy (hC'O h))
          fun z hz ↦ by simp [g', hθ0 z hz])
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hθ1
  have hfam : IsSmoothFamily U fun a x ↦ g' (Ψ a x, c a) :=
    (isSmoothFamily_iff_subtype.2 (IsSmoothAlongFibres.of_contDiff_param (P := U) hg'
      (continuousOn_iff_continuous_domRestrict.1 hc) univ) :
      IsSmoothFamily U fun a y ↦ g' (y, c a)).comp hΨ
  have hcont : Continuous fun z : (Fin r → ℝ) × U ↦ (Ψ z.2 z.1, c z.2) :=
    (continuousOn_univ.1 (isSmoothFamily_iff_subtype.1 hΨ).continuousOn).prodMk
      ((continuousOn_iff_continuous_domRestrict.1 hc).comp continuous_snd)
  obtain ⟨N, V, hN, hV, hKN, haV, hNV⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (⟨a₀, ha₀⟩ : U))) ((hW.inter hO).preimage hcont)
    fun z ⟨hz, (ha : z.2 = _)⟩ ↦ by
      show (Ψ z.2 z.1, c z.2) ∈ W ∩ O
      rw [ha]
      exact ⟨hCW ⟨z.1, hz, rfl⟩, hKO z.1 hz⟩
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
  refine ⟨V' ∩ U, N, _, hV'.inter hU, ⟨haV rfl, ha₀⟩, inter_subset_right, hN, hKN,
    hfam.mono inter_subset_right, fun a ha x hx ↦ ?_⟩
  obtain ⟨hxW, hxO⟩ : (Ψ a x, c a) ∈ W ∩ O :=
    hNV (mk_mem_prod (b := (⟨a, ha.2⟩ : U)) hx ha.1)
  have heq : g' =ᶠ[𝓝 (Ψ a x, c a)] g :=
    eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦ by simp [g', hW1 y hy]
  refine ⟨hxO, heq.self_of_nhds, fun u ↦ ?_⟩
  have hd := (hg'.differentiable (by simp) (Ψ a x, c a)).hasFDerivAt.comp x
    (((hΨ.1 a ha.2).differentiable (by simp) x).hasFDerivAt.prodMk (hasFDerivAt_const (c a) x))
  rw [show (fun e ↦ g' (Ψ a e, c a)) = g' ∘ fun e ↦ (Ψ a e, c a) from rfl, hd.fderiv,
    heq.fderiv_eq]
  rfl

end Families

namespace BandCoords

variable {F Q : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {i : ℕ}

/-- Vectors along the radial coordinates: each has its coordinate one and the others zero, and
is kept exactly by the projections of the shallower codimensions. -/
structure IsRadialFrame (B : BandCoords F i) (e : Fin i → F) : Prop where
  radial : ∀ m m', B.radial m (e m') = if m = m' then 1 else 0
  proj : ∀ m m', B.proj m (e m') = if m < m' then e m' else 0

/-- The reflection in the radial coordinate `m`. -/
def reflect (B : BandCoords F i) (e : Fin i → F) (m : Fin i) (x : F) : F :=
  x - (2 * B.radial m x) • e m

/-- The radial coordinates not below `j` replaced by their absolute values. -/
def fold (B : BandCoords F i) (e : Fin i → F) (j : Fin (i + 1)) (x : F) : F :=
  x + ∑ m, (if j ≤ m.castSucc then |B.radial m x| - B.radial m x else 0) • e m

/-- The point `y` reflected as the folding reflects `x`. -/
def unfoldAt (B : BandCoords F i) (e : Fin i → F) (j : Fin (i + 1)) (x y : F) : F :=
  y + ∑ m, (if j ≤ m.castSucc ∧ B.radial m x < 0 then -(2 * B.radial m y) else 0) • e m

variable {B : BandCoords F i} {e : Fin i → F} {j : Fin (i + 1)} {m m' : Fin i} {x y : F}

/-- The radial coordinates of a combination of the frame. -/
theorem IsRadialFrame.radial_sum (he : B.IsRadialFrame e) (c : Fin i → ℝ) (m : Fin i) :
    B.radial m (∑ m', c m' • e m') = c m := by
  simp [map_sum, he.radial]

/-- The projection of a combination of the frame. -/
theorem IsRadialFrame.proj_sum (he : B.IsRadialFrame e) (c : Fin i → ℝ) (m : Fin i) :
    B.proj m (∑ m', c m' • e m') = ∑ m', (if m < m' then c m' else 0) • e m' := by
  simp [map_sum, he.proj, ite_smul]

/-- A point folded is it reflected as its folding does. -/
theorem unfoldAt_self : B.unfoldAt e j x x = B.fold e j x := by
  unfold unfoldAt fold
  refine congrArg (x + ·) (Finset.sum_congr rfl fun m _ ↦ congrArg (· • e m) ?_)
  rcases lt_or_ge (B.radial m x) 0 with h | h
  · simp only [h, and_true, abs_of_neg h]
    split_ifs <;> ring
  · simp [not_lt.2 h, abs_of_nonneg h]

/-- Reflections at non-negative coordinates are trivial. -/
theorem unfoldAt_of_nonneg (h : ∀ m : Fin i, j ≤ m.castSucc → 0 ≤ B.radial m x) :
    B.unfoldAt e j x y = y := by
  unfold unfoldAt
  simp only [add_eq_left]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [if_neg fun h' ↦ (h m h'.1).not_gt h'.2, zero_smul]

/-- The radial coordinates of a folded point. -/
theorem IsRadialFrame.radial_fold (he : B.IsRadialFrame e) :
    B.radial m (B.fold e j x) = if j ≤ m.castSucc then |B.radial m x| else B.radial m x := by
  rw [fold, map_add, he.radial_sum]
  split_ifs <;> ring

/-- The projection of a folded point is folded. -/
theorem IsRadialFrame.proj_fold (he : B.IsRadialFrame e) (hj : j ≤ m.castSucc) :
    B.proj m (B.fold e j x) = B.fold e m.succ (B.proj m x) := by
  rw [fold, fold, map_add, he.proj_sum]
  refine congrArg (B.proj m x + ·) (Finset.sum_congr rfl fun m' _ ↦ congrArg (· • e m') ?_)
  by_cases h : m < m'
  · rw [if_pos h, if_pos (Fin.succ_le_castSucc_iff.2 h), B.radial_proj, if_pos h,
      if_pos (hj.trans (Fin.castSucc_le_castSucc_iff.2 h.le))]
  · rw [if_neg h, if_neg (mt Fin.succ_le_castSucc_iff.1 h)]

/-- The radial coordinates of a reflected point. -/
theorem IsRadialFrame.radial_reflect (he : B.IsRadialFrame e) :
    B.radial m' (B.reflect e m x) = if m' = m then -B.radial m' x else B.radial m' x := by
  rw [reflect, map_sub, map_smul, he.radial, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

/-- A reflection is a combination of the frame. -/
theorem reflect_eq_sum : B.reflect e m x =
    x + ∑ m', (if m' = m then -(2 * B.radial m x) else 0) • e m' := by
  simp [reflect, ite_smul, sub_eq_add_neg]

/-- Folding does not see the reflections. -/
theorem IsRadialFrame.fold_reflect (he : B.IsRadialFrame e) (hj : j ≤ m.castSucc) :
    B.fold e j (B.reflect e m x) = B.fold e j x := by
  rw [fold, fold, reflect_eq_sum, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (x + ·) (Finset.sum_congr rfl fun m' _ ↦ ?_)
  rw [← add_smul, ← reflect_eq_sum, he.radial_reflect]
  congr 1
  by_cases h : m' = m
  · subst h
    simp only [hj, if_true, abs_neg]
    ring
  · simp [h]

/-- The reflections commute with reflecting as folding does. -/
theorem IsRadialFrame.unfoldAt_reflect (he : B.IsRadialFrame e) (hj : j ≤ m.castSucc)
    (hy : B.radial m x = 0 → B.radial m y = 0) :
    B.unfoldAt e j (B.reflect e m x) y = B.reflect e m (B.unfoldAt e j x y) := by
  rw [reflect_eq_sum (x := B.unfoldAt e j x y)]
  simp only [unfoldAt, map_add, he.radial_sum, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (y + ·) (Finset.sum_congr rfl fun m' _ ↦ ?_)
  rw [← add_smul, he.radial_reflect]
  congr 1
  by_cases h : m' = m
  · subst h
    simp only [if_true, hj, true_and, neg_lt_zero]
    rcases lt_trichotomy (B.radial m' x) 0 with hx | hx | hx
    · rw [if_neg hx.not_gt, if_pos hx]; ring
    · simp [hy hx, hx]
    · rw [if_pos hx, if_neg hx.not_gt]; ring
  · simp [h]

/-- Reflected, a replaced folded point is the point replaced by the reflected component. -/
theorem IsRadialFrame.unfoldAt_replace (he : B.IsRadialFrame e) (hj : j ≤ m.castSucc) {z : F}
    (hz : ∀ m' ≤ m, B.radial m' z = 0) :
    B.unfoldAt e j x (B.replace m (B.fold e j x) z) =
      B.replace m x (B.unfoldAt e m.succ (B.proj m x) z) := by
  have hP : B.proj m (B.fold e j x) = B.proj m x + ∑ m', (if m < m' then
      (if j ≤ m'.castSucc then |B.radial m' x| - B.radial m' x else 0) else 0) • e m' := by
    rw [fold, map_add, he.proj_sum]
  simp only [replace, unfoldAt, map_add, map_sub, B.radial_proj, he.radial_fold]
  rw [hP, fold]
  simp only [sub_eq_add_neg, neg_add_rev, ← Finset.sum_neg_distrib]
  rw [show ∀ a b c d g f : F, a + b + (c + (d + f)) + g = a + (c + (b + d + g) + f) by
    intro a b c d g f; abel]
  refine congrArg (x + ·) ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg (z + · + -B.proj m x) (Finset.sum_congr rfl fun m' _ ↦ ?_)
  rw [← neg_smul, ← add_smul, ← add_smul]
  congr 1
  by_cases hm : m < m'
  · have hj' := hj.trans (Fin.castSucc_le_castSucc_iff.2 hm.le)
    have hs := Fin.succ_le_castSucc_iff.2 hm
    simp only [hm, hj', hs, if_true, true_and]
    split_ifs <;> ring
  · have hs := mt Fin.succ_le_castSucc_iff.1 hm
    simp only [hm, hs, if_false, hz m' (not_lt.1 hm), false_and]
    by_cases hj' : j ≤ m'.castSucc
    · simp only [hj', true_and, if_true]
      rcases lt_or_ge (B.radial m' x) 0 with hx | hx
      · rw [if_pos hx, abs_of_neg hx]; ring
      · rw [if_neg hx.not_gt, abs_of_nonneg hx]; ring
    · simp [hj']

/-- Folding is continuous. -/
theorem continuous_fold : Continuous (B.fold e j) := by
  refine continuous_id.add (continuous_finsetSum _ fun m _ ↦ ?_)
  split_ifs
  · exact (((B.radial m).continuous.abs).sub (B.radial m).continuous).smul continuous_const
  · exact continuous_const.smul continuous_const

/-- Reflecting as folding does at a fixed point is smooth. -/
theorem contDiff_unfoldAt : ContDiff ℝ ∞ (B.unfoldAt e j x) := by
  refine contDiff_id.add (ContDiff.sum fun m _ ↦ ?_)
  split_ifs
  · exact ((contDiff_const.mul (B.radial m).contDiff).neg).smul contDiff_const
  · exact contDiff_const.smul contDiff_const

/-- **Extension to the reflections.** A band family extends to the reflected points as a band
family commuting with the reflections. -/
theorem exists_reflectionExtension (he : B.IsRadialFrame e) {δ : ℝ} (hδ : 0 < δ)
    {O : Fin (i + 1) → Set (F × Q)} {f : Fin (i + 1) → F × Q → F}
    (hf : B.IsBandFamily (fun _ _ => 1) δ O f) :
    ∃ g : Fin (i + 1) → F × Q → F,
      B.IsBandFamily (fun _ _ => 1) δ (fun j => {q | (B.fold e j q.1, q.2) ∈ O j}) g ∧
      (∀ (j : Fin (i + 1)) (q : F × Q), (∀ m : Fin i, j ≤ m.castSucc → 0 ≤ B.radial m q.1) →
        B.fold e j q.1 = q.1 ∧ g j q = f j q) ∧
      ∀ (m : Fin i) (j : Fin (i + 1)), j ≤ m.castSucc → ∀ q : F × Q,
        B.fold e j (B.reflect e m q.1) = B.fold e j q.1 ∧
          ((B.fold e j q.1, q.2) ∈ O j →
            g j (B.reflect e m q.1, q.2) = B.reflect e m (g j q)) := by
  let g : Fin (i + 1) → F × Q → F :=
    fun j q ↦ B.unfoldAt e j q.1 (f j (B.fold e j q.1, q.2))
  have hD : ∀ j, IsOpen {q : F × Q | (B.fold e j q.1, q.2) ∈ O j} := fun j ↦
    (hf.isOpen j).preimage ((continuous_fold.comp continuous_fst).prodMk continuous_snd)
  have hsmall : ∀ (m : Fin i) (j : Fin (i + 1)) (x : F), j ≤ m.castSucc → |B.radial m x| < δ →
      |B.radial m (B.fold e j x)| < δ := fun m j x hj h ↦ by
    rwa [he.radial_fold, if_pos hj, abs_abs]
  have hband' : ∀ (m : Fin i) (j : Fin (i + 1)), j ≤ m.castSucc → ∀ q : F × Q,
      (B.fold e j q.1, q.2) ∈ O j → |B.radial m q.1| < δ →
        (B.fold e m.succ (B.proj m q.1), q.2) ∈ O m.succ ∧
          g j q = B.replace m q.1 (g m.succ (B.proj m q.1, q.2)) := by
    intro m j hj q hq hr
    obtain ⟨hP, hF⟩ := hf.band m j hj _ hq
      (show _ < δ * (1 : ℝ) by rw [mul_one]; exact hsmall m j q.1 hj hr)
    dsimp only at hP hF
    rw [he.proj_fold hj] at hP hF
    refine ⟨hP, ?_⟩
    show B.unfoldAt e j q.1 (f j (B.fold e j q.1, q.2)) = _
    rw [hF]
    refine he.unfoldAt_replace hj fun m' hm' ↦ ?_
    rw [← hf.support m _ hP (by rw [← he.proj_fold hj, (B.proj_proj le_rfl _).1]),
      B.radial_proj, if_neg hm'.not_gt]
  have hsmooth : ∀ (n : ℕ) (j : Fin (i + 1)), i - (j : ℕ) ≤ n →
      ContDiffOn ℝ ∞ (g j) {q : F × Q | (B.fold e j q.1, q.2) ∈ O j} := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hno : ∀ m : Fin i, ¬ j ≤ m.castSucc := fun m h ↦ by
        have h' : (j : ℕ) ≤ (m : ℕ) := h
        omega
      have hid : ∀ x : F, B.fold e j x = x := fun x ↦ by simp [fold, hno]
      simp only [hid]
      exact (hf.contDiffOn j).congr fun q _ ↦ by simp [g, hid, unfoldAt, hno]
    | succ n ih =>
      intro j hjn q hq
      refine ContDiffAt.contDiffWithinAt ?_
      by_cases hz : ∃ m : Fin i, j ≤ m.castSucc ∧ B.radial m q.1 = 0
      · obtain ⟨m, hj, hm⟩ := hz
        have hev : ∀ᶠ q' in 𝓝 q, (B.fold e j q'.1, q'.2) ∈ O j ∧ |B.radial m q'.1| < δ :=
          ((hD j).eventually_mem hq).and <|
            (((B.radial m).continuous.comp continuous_fst).abs.continuousAt).eventually_lt
              continuousAt_const (by simpa [hm] using hδ)
        have hq' := (hband' m j hj q hq (by simpa [hm] using hδ)).1
        have hsucc : i - (m.succ : ℕ) ≤ n := by
          have h' : (j : ℕ) ≤ (m : ℕ) := hj
          rw [Fin.val_succ]; omega
        have h1 : ContDiffAt ℝ ∞ (fun q : F × Q ↦ g m.succ (B.proj m q.1, q.2)) q :=
          ((ih m.succ hsucc).contDiffAt ((hD m.succ).mem_nhds hq')).comp q
            (((B.proj m).contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
        refine (contDiffAt_fst.add (h1.sub
          ((B.proj m).contDiff.comp contDiff_fst).contDiffAt)).congr_of_eventuallyEq ?_
        exact hev.mono fun q' hq' ↦ (hband' m j hj q' hq'.1 hq'.2).2
      · push Not at hz
        have hev : ∀ᶠ q' in 𝓝 q, ∀ m : Fin i,
            j ≤ m.castSucc → (B.radial m q'.1 < 0 ↔ B.radial m q.1 < 0) := by
          refine eventually_all.2 fun m ↦ ?_
          by_cases hj : j ≤ m.castSucc
          · have hc : ContinuousAt (fun q' : F × Q ↦ B.radial m q'.1) q :=
              ((B.radial m).continuous.comp continuous_fst).continuousAt
            rcases (hz m hj).lt_or_gt with h | h
            · exact (hc.eventually_lt continuousAt_const h).mono fun q' hq' _ ↦ iff_of_true hq' h
            · exact (continuousAt_const.eventually_lt hc h).mono fun q' hq' _ ↦
                iff_of_false hq'.not_gt h.not_gt
          · exact Eventually.of_forall fun q' h ↦ absurd h hj
        have hun : ∀ᶠ q' in 𝓝 q, ∀ y, B.unfoldAt e j q'.1 y = B.unfoldAt e j q.1 y :=
          hev.mono fun q' hq' y ↦ by
            unfold unfoldAt
            simp only [and_congr_right (hq' _)]
        have h1 : ContDiff ℝ ∞ fun q' : F × Q ↦ (B.unfoldAt e j q.1 q'.1, q'.2) :=
          (contDiff_unfoldAt.comp contDiff_fst).prodMk contDiff_snd
        have hq1 : (B.unfoldAt e j q.1 q.1, q.2) ∈ O j := by
          rw [unfoldAt_self]; exact hq
        refine (contDiff_unfoldAt.contDiffAt.comp q
          (((hf.contDiffOn j).contDiffAt ((hf.isOpen j).mem_nhds hq1)).comp q h1.contDiffAt :
            ContDiffAt ℝ ∞ (fun q' : F × Q ↦ f j (B.unfoldAt e j q.1 q'.1, q'.2)) q) :
            ContDiffAt ℝ ∞ (fun q' : F × Q ↦ B.unfoldAt e j q.1
              (f j (B.unfoldAt e j q.1 q'.1, q'.2))) q).congr_of_eventuallyEq ?_
        exact hun.mono fun q' hq' ↦ by
          show B.unfoldAt e j q'.1 (f j (B.fold e j q'.1, q'.2)) = _
          rw [← unfoldAt_self, hq', hq']
          rfl
  refine ⟨g, ⟨hD, fun j ↦ hsmooth _ j le_rfl, fun m j hj q hq hr ↦ hband' m j hj q hq
      ((show _ < δ * (1 : ℝ) from hr).trans_eq (mul_one δ)), fun m q hq hqm ↦ ?_⟩,
    fun j q h ↦ ?_, fun m j hj q ↦ ⟨he.fold_reflect hj, fun hq ↦ ?_⟩⟩
  · have hfix : ∀ c : Fin i → ℝ, (∀ m', ¬ m < m' → c m' = 0) →
        B.proj m (∑ m', c m' • e m') = ∑ m', c m' • e m' := fun c hc ↦ by
      rw [he.proj_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ congrArg (· • e m') ?_
      split_ifs with h
      exacts [rfl, (hc m' h).symm]
    have hfold : B.proj m (B.fold e m.succ q.1) = B.fold e m.succ q.1 := by
      rw [fold, map_add, hqm, hfix _ fun m' h ↦ if_neg (mt Fin.succ_le_castSucc_iff.1 h)]
    show B.proj m (B.unfoldAt e m.succ q.1 _) = B.unfoldAt e m.succ q.1 _
    rw [unfoldAt, map_add, hf.support m _ hq hfold,
      hfix _ fun m' h ↦ if_neg fun h' ↦ h (Fin.succ_le_castSucc_iff.1 h'.1)]
  · have hid : B.fold e j q.1 = q.1 := unfoldAt_self.symm.trans (unfoldAt_of_nonneg h)
    exact ⟨hid, by simp only [g, hid, unfoldAt_of_nonneg h, Prod.mk.eta]⟩
  · show B.unfoldAt e j (B.reflect e m q.1) (f j (B.fold e j (B.reflect e m q.1), q.2)) = _
    rw [he.fold_reflect hj]
    refine he.unfoldAt_reflect hj fun hm ↦ ?_
    obtain ⟨hP, hF⟩ := hf.band m j hj _ hq
      (show _ < δ * (1 : ℝ) by rw [mul_one]; exact hsmall m j q.1 hj (by simpa [hm] using hδ))
    rw [hF, replace, map_add, map_sub,
      ← hf.support m _ hP (B.proj_proj le_rfl _).1, B.radial_proj, B.radial_proj, he.radial_fold]
    simp [hj, hm]

end BandCoords

/-- The unit vectors at the radial coordinates are a radial frame of the free coordinates. -/
theorem isRadialFrame_linkBandCoords {k i N : ℕ} (h : i < k) (hN : k ≤ N) :
    (linkBandCoords N h).IsRadialFrame fun m : Fin i =>
      Pi.single (⟨radialCoord k m, by unfold radialCoord; omega⟩ : Fin N) (1 : ℝ) := by
  refine ⟨fun m m' ↦ ?_, fun m m' ↦ ?_⟩
  · show radialFunctional N k m _ = _
    have hm := m.isLt
    have hm' := m'.isLt
    rw [radialFunctional_apply, extendZero, dif_pos (by unfold radialCoord; omega), Pi.single_apply]
    simp only [radialCoord, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · funext p
    show keepCoords N (linkSlots k i m) _ p = _
    rw [keepCoords_apply]
    by_cases hp : p = (⟨radialCoord k m', by unfold radialCoord; omega⟩ : Fin N)
    · subst hp
      have h1 := (linkBandCoords N h).radial_proj (m := m) (m' := m')
        (Pi.single (⟨radialCoord k m', by unfold radialCoord; omega⟩ : Fin N) (1 : ℝ))
      have hlt : radialCoord k m' < N := by unfold radialCoord; omega
      simp only [linkBandCoords, radialFunctional_apply, extendZero, dif_pos hlt] at h1
      rw [keepCoords_apply] at h1
      refine h1.trans ?_
      split_ifs <;> simp
    · simp [hp, ite_apply]

end CobordismSingularities.Extend
