/-
The torus of a family of curves: it is totally real, and maps whose points tend to the curves tend
to it.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.SheetCurves.TotallyRealSet
import Canon.Lemmas.SymmetricProduct.Count

/-!
# The torus of a family of curves at an edge

Along an edge of a convex set let the points of a map to the symmetric product of a surface tend to
the curves of a family.  If near one point of the edge there are points near each curve, then along
the whole edge there is one point near each curve: the map tends to the torus of the family.  For
smooth curves the torus is totally real.

## Main results

* `FloerAnalysis.tendsto_nhdsSet_torus`: the map tends to the torus.
* `FloerAnalysis.isTotallyRealSet_torus`: the torus is totally real.
-/

open Complex Filter Set Topology HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

section Points

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {v : ℂ → SymmetricProductSpace S g} {Ω : Set ℂ}
  {γ : ℝ → ℂ}

open Classical in
/-- Along an edge of a convex set where the points of `v` lie in two disjoint open sets, there are
points in the first one everywhere or nowhere. -/
theorem eventually_exists_mem_points (hΩ : Convex ℝ Ω) (hv : ContinuousOn v Ω) (hγ : Continuous γ)
    (hcl : ∀ t, γ t ∈ closure Ω) {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (h : ∀ t, ∀ᶠ ζ in 𝓝[Ω] (γ t), ∀ p ∈ points (v ζ), p ∈ U ∪ V) {t₀ : ℝ}
    (h0 : ∃ᶠ ζ in 𝓝[Ω] (γ t₀), ∃ p ∈ points (v ζ), p ∈ U) (t : ℝ) :
    ∀ᶠ ζ in 𝓝[Ω] (γ t), ∃ p ∈ points (v ζ), p ∈ U := by
  -- near each point of the edge all or none
  have key (t : ℝ) : ∀ᶠ s in 𝓝 t, ∀ s', s' = s ∨ s' = t → ∀ s'', s'' = s ∨ s'' = t →
      (∃ᶠ ζ in 𝓝[Ω] (γ s'), ∃ p ∈ points (v ζ), p ∈ U) →
        ∀ᶠ ζ in 𝓝[Ω] (γ s''), ∃ p ∈ points (v ζ), p ∈ U := by
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhdsWithin_iff.1 (h t)
    have hc : ContinuousOn (fun ζ => (points (v ζ)).countP (· ∈ U)) (Ω ∩ Metric.ball (γ t) r) := by
      intro η hη
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (f := fun _ => (points (v η)).countP (· ∈ U)) ?_ rfl
      exact ((hv η hη.1).mono inter_subset_left).eventually
        (eventually_countP_eq hU hV hUV (hB ⟨hη.2, hη.1⟩))
    filter_upwards [hγ.continuousAt.eventually_mem (Metric.ball_mem_nhds (γ t) hr)] with s hs s' hs'
      s'' hs'' hf
    have hmem (a : ℝ) (ha : a = s ∨ a = t) : Ω ∩ Metric.ball (γ t) r ∈ 𝓝[Ω] (γ a) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds
        (ha.elim (fun h => h ▸ hs) fun h => h ▸ Metric.mem_ball_self hr)))
    obtain ⟨ζ, h1, h2⟩ := (hf.and_eventually (hmem s' hs')).exists
    filter_upwards [hmem s'' hs''] with ξ hξ
    rw [← Multiset.countP_pos] at h1 ⊢
    exact (hΩ.inter (convex_ball (γ t) r)).isPreconnected.constant hc h2 hξ ▸ h1
  have hne (t : ℝ) : (𝓝[Ω] (γ t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl t)
  have hA : IsClopen {t | ∃ᶠ ζ in 𝓝[Ω] (γ t), ∃ p ∈ points (v ζ), p ∈ U} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t ht => ?_⟩, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    · exact (key t).mono fun s hs h => ht (hs s (.inl rfl) t (.inr rfl) h).frequently
    · exact (key t).mono fun s hs => (hs t (.inr rfl) s (.inl rfl) ht).frequently
  have ht : t ∈ {t | ∃ᶠ ζ in 𝓝[Ω] (γ t), ∃ p ∈ points (v ζ), p ∈ U} :=
    hA.eq_univ ⟨t₀, h0⟩ ▸ mem_univ t
  exact (key t).self_of_nhds t (.inl rfl) t (.inl rfl) ht

/-- Along an edge of a convex set where the points of `v` tend to the union of disjoint closed sets,
and somewhere to each of them, `v` tends to their torus. -/
theorem tendsto_nhdsSet_torus [T2Space S] [CompactSpace S] {c : Fin g → Set S}
    (hc : ∀ j, IsClosed (c j)) (hd : Pairwise (Function.onFun Disjoint c)) (hΩ : Convex ℝ Ω)
    (hv : ContinuousOn v Ω) (hγ : Continuous γ) (hcl : ∀ t, γ t ∈ closure Ω)
    (h : ∀ (t : ℝ) (U : Set S), IsOpen U → (⋃ j, c j) ⊆ U →
      ∀ᶠ ζ in 𝓝[Ω] (γ t), ∀ p ∈ points (v ζ), p ∈ U) {t₀ : ℝ}
    (h0 : ∀ (j : Fin g) (U : Set S), IsOpen U → c j ⊆ U →
      ∃ᶠ ζ in 𝓝[Ω] (γ t₀), ∃ p ∈ points (v ζ), p ∈ U) (t : ℝ) :
    Tendsto v (𝓝[Ω] (γ t)) (𝓝ˢ (torus c)) := by
  have hne : (𝓝[Ω] (γ t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl t)
  obtain ⟨N, hN, hNd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j => 𝓝ˢ (c j))
    fun i j hij => disjoint_nhdsSet_nhdsSet (hc i) (hc j) (hd hij)
  have hcN (j : Fin g) : c j ⊆ interior (N j) := subset_interior_iff_mem_nhdsSet.2 (hN j)
  have hdisj {i j : Fin g} {x : S} (hi : x ∈ N i) (hj : x ∈ N j) : i = j := by
    by_contra hij
    exact disjoint_left.1 (hNd hij) hi hj
  -- one point near each set
  have h1 : ∀ᶠ ζ in 𝓝[Ω] (γ t), ∃ p : Fin g → S, mk p = v ζ ∧ ∀ j, p j ∈ N j := by
    have h2 (j : Fin g) : ∀ᶠ ζ in 𝓝[Ω] (γ t), ∃ p ∈ points (v ζ), p ∈ interior (N j) := by
      refine eventually_exists_mem_points hΩ hv hγ hcl isOpen_interior
        (V := ⋃ i ∈ ({j}ᶜ : Set (Fin g)), interior (N i))
        (isOpen_biUnion fun i _ => isOpen_interior) ?_ (fun s => ?_)
        (h0 j _ isOpen_interior (hcN j)) t
      · refine disjoint_iUnion₂_right.2 fun i hi => ?_
        exact (hNd fun e => hi e.symm).mono interior_subset interior_subset
      · refine h s _ (isOpen_interior.union (isOpen_biUnion fun i _ => isOpen_interior))
          (iUnion_subset fun i => ?_)
        by_cases hij : i = j
        · subst hij
          exact (hcN i).trans subset_union_left
        · exact (hcN i).trans ((subset_biUnion_of_mem (u := fun i => interior (N i))
            (show i ∈ ({j}ᶜ : Set (Fin g)) from hij)).trans subset_union_right)
    filter_upwards [eventually_all.2 h2] with ζ hζ
    choose p hp hpN using hζ
    have hinj : Function.Injective p := fun i j hij =>
      hdisj (interior_subset (hpN i)) (hij ▸ interior_subset (hpN j))
    refine ⟨p, SymmetricProductSpace.ext (Multiset.eq_of_le_of_card_le
      ((Multiset.le_iff_subset (nodup_points_mk.2 hinj)).2 fun x hx => ?_)
      (by rw [card_points, card_points])), fun j => interior_subset (hpN j)⟩
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact hp k
  obtain ⟨p, hp⟩ := h1.choice
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu => ?_
  have hq (j : Fin g) : Tendsto (fun ζ => p ζ j) u (𝓝 (u.map fun ζ => p ζ j).lim) :=
    (u.map fun ζ => p ζ j).le_nhds_lim
  have hqc (j : Fin g) : (u.map fun ζ => p ζ j).lim ∈ c j := by
    by_contra hj
    refine (hq j).not_tendsto (RegularSpace.regular (hc j) hj).symm
      (tendsto_def.2 fun W hW => hu ?_)
    have h3 := h t (⋃ i, interior (N i ∩ if i = j then W else univ))
      (isOpen_iUnion fun i => isOpen_interior) (iUnion_mono fun i => ?_)
    · filter_upwards [h3, hp] with ζ h4 h5
      obtain ⟨i, hi⟩ := mem_iUnion.1 (h4 (p ζ j) (h5.1 ▸ mem_points_mk.2 ⟨j, rfl⟩))
      have h6 := interior_subset hi
      rw [if_pos (hdisj h6.1 (h5.2 j))] at h6
      exact h6.2
    · refine subset_interior_iff_mem_nhdsSet.2 (inter_mem (hN i) ?_)
      split_ifs with hij
      · exact hij ▸ hW
      · exact univ_mem
  have h7 : Tendsto (fun ζ => mk (p ζ)) u
      (𝓝 (mk fun j => (u.map fun ζ => p ζ j).lim : SymmetricProductSpace S g)) :=
    (mk.continuous.tendsto _).comp (tendsto_pi_nhds.2 hq)
  have h8 : mk (fun j => (u.map fun ζ => p ζ j).lim) ∈ torus c := ⟨_, hqc, rfl⟩
  exact (h7.mono_right (nhds_le_nhdsSet h8)).congr' (hu (hp.mono fun ζ h => h.1))

end Points

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}

/-- The torus of a family of smooth curves is totally real. -/
theorem isTotallyRealSet_torus {c : Fin g → Circle → S} (hc : IsCurveFamily c)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    IsTotallyRealSet (Fin g → ℂ) (Fin g → ℝ) (torus fun k => range (c k)) := by
  rintro x ⟨p, hp, rfl⟩
  choose s hps using hp
  have hinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hc.disjoint hne) ⟨s i, hps i⟩ ⟨s j, (hps j).trans hij.symm⟩
  choose L hL0 hLp hLt hLs hLs' hLmem using fun k =>
    TorusChart.exists_circleStraightening (hsm k) (hc.continuous k) (hc.injective k) (s := s k)
      (hc.velocity_ne_zero k (s k))
  simp only [hps] at hLp hLt hLmem
  obtain ⟨G, hG0, hGe, -, hGs, hGs', hGO, hGsymm, hder⟩ := TorusChart.exists_productCoordinates
    hinj hL0 hLp hLs hLs' (O := fun k => (⋃ j ∈ ({k}ᶜ : Set (Fin g)), range (c j))ᶜ)
    (fun k => ((Set.toFinite _).isClosed_biUnion fun j _ =>
      ((isCompact_range (hc.continuous j)).isClosed)).isOpen_compl) fun k h => by
        obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h
        exact Set.disjoint_left.1 (hc.disjoint (fun e : j = k => hj e)) hmem ⟨s k, hps k⟩
  set x : SymmetricProductSpace S g := mk p
  have hGx : G 0 = chartAt (Fin g → ℂ) x x := hGe
  have hsymm : ContDiffAt ℝ 2 G.symm (chartAt (Fin g → ℂ) x x) :=
    (hGs'.contDiffAt (G.open_target.mem_nhds (hGx ▸ G.map_source hG0))).of_le
      (by norm_cast)
  refine ⟨fun y => TorusChart.coordIm g (G.symm y), ?_, ?_, fun w hw hw' => ?_⟩
  · exact (TorusChart.coordIm g).contDiff.contDiffAt.comp _ hsymm
  · have hx := mem_chart_source (Fin g → ℂ) x
    filter_upwards [(chartAt (Fin g → ℂ) x).open_source.mem_nhds hx,
      ((chartAt (Fin g → ℂ) x).continuousAt hx).eventually_mem
        (G.open_target.mem_nhds (hGx ▸ G.map_source hG0))] with q h1 h2 h3
    have h4 := hGsymm _ (G.map_target h2)
    rw [G.right_inv h2] at h4
    have h5 : (extChartAt 𝓘(ℝ, Fin g → ℂ) x).symm (chartAt (Fin g → ℂ) x q) = q :=
      (chartAt (Fin g → ℂ) x).left_inv h1
    rw [h5] at h4
    rw [h4, TorusChart.mk_mem_torus_iff (Equiv.refl _) fun k j hjk h =>
      (hGO _ (G.map_target h2) k).2 (mem_iUnion₂.2 ⟨j, hjk, h⟩)] at h3
    exact TorusChart.coordIm_eq_zero_iff.2 fun k =>
      (hLmem k _ (hGO _ (G.map_target h2) k).1).1 (h3 k)
  · set D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) :=
      mfderiv (ModelWithCorners.pi fun _ : Fin g => 𝓘(ℂ)) 𝓘(ℂ, Fin g → ℂ)
        (mk : (Fin g → S) → SymmetricProductSpace S g) p with hD
    have key (w : Fin g → ℂ)
        (hw : fderiv ℝ (fun y => TorusChart.coordIm g (G.symm y)) (chartAt (Fin g → ℂ) x x) w = 0) :
        ∃ r : Fin g → ℝ, w = D fun k => r k • fderiv ℝ (L k) 0 1 := by
      have h1 := ((TorusChart.coordIm g).hasFDerivAt.comp _
        (hsymm.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      have h2 : TorusChart.coordIm g (fderiv ℝ G.symm (G 0) w) = 0 := by
        rw [hGx, ← hw]
        exact (congrArg (fun A => A w) h1).symm
      rw [TorusChart.coordIm_eq_zero_iff] at h2
      refine ⟨fun k => (fderiv ℝ G.symm (G 0) w k).re, ?_⟩
      refine (TorusChart.fderiv_apply_fderiv_symm hGs hGs' hG0 w).symm.trans ((hder _).trans
        ((ComplexStructurePath.mfderiv_mk_real p _).trans (congrArg D (funext fun k => ?_))))
      rw [← map_smul]
      exact congrArg _ (Complex.ext (by simp) (by simp [h2 k]))
    obtain ⟨r, hr⟩ := key w hw
    obtain ⟨r', hr'⟩ := key (I • w) hw'
    have h3 : (fun k => r' k • fderiv ℝ (L k) 0 1) = I • fun k => r k • fderiv ℝ (L k) 0 1 :=
      (bijective_mfderiv_mk hinj).1 (hr'.symm.trans (by rw [hr]; exact (map_smul D _ _).symm))
    have h4 : (fun k => r k • fderiv ℝ (L k) 0 1) = 0 := by
      funext k
      have h5 := congrFun h3 k
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] at h5 ⊢
      have h6 : ((r' k : ℂ) - I * r k) * fderiv ℝ (L k) 0 1 = 0 := by linear_combination h5
      rcases mul_eq_zero.1 h6 with h7 | h7
      · have h8 := congrArg Complex.im h7
        simp at h8
        simp [h8]
      · simp [h7]
    rw [hr, h4, map_zero]

end FloerAnalysis
