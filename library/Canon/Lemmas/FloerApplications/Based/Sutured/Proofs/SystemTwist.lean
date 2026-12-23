/-
Systems of a balanced diagram matched on linked generators by twisted capped systems.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners
import Canon.Lemmas.FloerApplications.Signs.Balanced.Extension
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.CappedBridge
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerApplications.Sutured.Proofs.BalancedHalving
import Canon.Lemmas.Sutured.Decomposition.CountedDomains

/-!
# Twisting capped systems

A system of a balanced diagram differs from the pull-back of a capped one by a sign of the classes
that is one on constant domains.  On the loops at one generator it is a sign of the domains that
is one on the even ones, as their halves are domains of loops again, so it extends to a sign of
the domains on the capped surface.  The capped system twisted by it pulls back to a system that
agrees with the given one on the generators linked to that generator.

## Main results

* `FarFloer.Based.exists_linked_capped_system`: the matching capped system.
* `FarFloer.Based.hasSystemTransfer_of_pullback`: transfer from pull-backs with their signs.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- A domain of a class vanishes in the outer regions. -/
theorem domain_eq_zero_of_mem_outerRegions [Nonempty D.Surface] {x y : D.SymProduct}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {F : D.Surface → ℤ}
    (hF : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F) {p : D.Surface}
    (hp : p ∈ D.outerRegions) : F p = 0 := by
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨L, hL, hLu⟩ := D.exists_compact_points u
  have hp' := D.outerRegions_subset_offCurves hp
  obtain ⟨q, hq, hqL⟩ := not_subset.1 fun h => (D.mem_outerRegions_iff_not_isCompact hp.1).1 hp
    (hL.of_isClosed_subset isClosed_closure (closure_minimal h hL.isClosed))
  have hU : (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := rfl
  rw [hU] at hq
  rw [← hF.eq_of_mem_connectedComponentIn D.isCurveFamily_lower.isClosed_range
    D.isCurveFamily_upper.isClosed_range hp' hq]
  exact ((hF q (connectedComponentIn_subset _ _ hq) 0).1
    (Stab.hasClassMultiplicity_zero_of_notMem_points hu fun z hz => hqL (hLu z q hz))).symm

variable [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {h : 0 < D.size}
  {A : AnalyticData (cappedDiagram C h)}

/-- **The matching capped system.**  When capped systems pull back with their signs and their
groups, every system on the diagram is matched on the generators linked to `x` by the pull-back
of one. -/
theorem exists_linked_capped_system (hK : IsCompact K)
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions)
    (hpull : ∀ o' : Systems A, ∃ or : T.Orientations,
      Signs.HasWeightedSigns C h or o' (fun _ _ _ => 1) ∧
        ∀ (J : T.Path) J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) → A.IsPath J₁ →
          (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) →
          Nonempty (T.homology J or univ ≃+ hatGroup o' J₁))
    (or : T.Orientations) (x : D.Generator) :
    ∃ (or₁ : T.Orientations) (o' : Systems A), FarFloer.Sutured.AgreeOnLinked or₁ or x ∧
      ∀ (J : T.Path) J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) → A.IsPath J₁ →
        (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) →
        Nonempty (T.homology J or₁ univ ≃+ hatGroup o' J₁) := by
  classical
  have : NeZero D.size := ⟨h.ne'⟩
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨o₀⟩ := nonempty_systems A
  obtain ⟨or₀, hsign₀, -⟩ := hpull o₀
  obtain ⟨Ji, hJi, hi⟩ := T.exists_path_eq_I
  obtain ⟨χ, hratio, hmul, hconst⟩ := Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun _ hJ => SurfaceFloerData.isTamedPath hJ)
    (fun _ h₀ _ h₁ => SurfaceFloerData.exists_joiningPath h₀ h₁) hJi hi or₀ or
  set U := offCurves (range ∘ D.lower) (range ∘ D.upper)
  have hzero : ∀ {y z : D.SymProduct}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y z}
      {F : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
      ∀ p ∈ U, p ∉ K → F p = 0 := fun hF p hp hpK =>
    domain_eq_zero_of_mem_outerRegions hF (hout p hpK hp)
  -- the sign of the domains of loops at `x`
  obtain ⟨S, g, hg, hS, hread⟩ := Signs.exists_loop_sign hmul (U := U) x
    fun φ F hF h0 => hconst x φ F 0 hF h0
  obtain ⟨w, hw, hwK⟩ : ∃ w ∈ U, w ∉ K := by
    obtain ⟨w, -, hw⟩ := not_subset.1 fun hsub =>
      D.not_isCompact_connectedComponent (Classical.arbitrary _) (((hK.union
        ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
          (D.isCompact_iUnion_range D.isCurveFamily_upper))).of_isClosed_subset
        isClosed_connectedComponent hsub))
    exact ⟨w, fun hm => hw (Or.inr hm), fun hm => hw (Or.inl hm)⟩
  obtain ⟨G, hG, hG1, hGS, -⟩ := Signs.exists_common_extension S ⊥ g (fun _ => 1) hg
    (fun _ _ => (one_mul 1).symm) fun f b k hk => by
    obtain ⟨φ, F, hF, hFf, hφ⟩ := hS f
    have hb : (b : ↥U → ℤ) = 0 := (AddSubgroup.mem_bot).1 b.2
    have hkeven : (2 : ℤ) ∣ k := by
      simpa [hb, ← hFf, hzero hF w hw hwK] using hk ⟨w, hw⟩
    have heven : ∀ q ∈ U, F q = 2 * (F q / 2) := fun q hq =>
      (Int.mul_ediv_cancel' (by simpa [hb, ← hFf] using dvd_add (hk ⟨q, hq⟩) hkeven)).symm
    obtain ⟨ψ, hψ⟩ := exists_isDomain_half x.2 (hF.congr (g := fun q => 2 * (F q / 2)) heven) hK
      fun q hq hqK => by simp [hzero hF q hq hqK]
    obtain ⟨ι, -, hι⟩ := Signs.exists_inverse x.2 x.2 (juxtapose ψ ψ)
    have hψψ := isDomain_juxtapose x.2 x.2 x.2 hψ hψ
    have h1 : χ (x := x) (y := x) (juxtapose φ ι) = 1 :=
      hconst x _ _ 0 (isDomain_juxtapose x.2 x.2 x.2 hF (hι _ hψψ)) fun q hq => by
        simp only [Pi.add_apply, Pi.neg_apply]
        linarith [heven q hq]
    have h2 : χ (x := x) (y := x) (juxtapose (juxtapose ψ ψ) ι) = 1 :=
      hconst x _ _ 0 (isDomain_juxtapose x.2 x.2 x.2 hψψ (hι _ hψψ)) fun q _ => by
        simp only [Pi.add_apply, Pi.neg_apply]
        ring
    rw [hmul, hmul, Int.units_mul_self, one_mul] at h2
    rw [hmul, h2, mul_one] at h1
    exact hφ.symm.trans h1
  obtain ⟨k, hk⟩ := hread G hG hGS
  -- read on the capped surface
  set Uc := offCurves (range ∘ C.lower) (range ∘ C.upper)
  have hbase : C.base ∈ Uc := C.base_notMem_circles
  have hoff : ∀ p : D.Surface, p ∈ C.map.source → p ∈ U → C.map p ∈ Uc := fun p hp hpU =>
    (Sheet.mem_offCurves_iff C.carriesCurves hp).1 hpU
  let res : (↥Uc → ℤ) → ↥U → ℤ := fun f p =>
    if hp : (p : D.Surface) ∈ C.map.source then
      f ⟨C.map p, hoff p hp p.2⟩ - f ⟨C.base, hbase⟩
    else 0
  have hres : ∀ f f', res (f + f') = res f + res f' := fun f f' => funext fun p => by
    simp only [res, Pi.add_apply]
    split_ifs <;> ring
  choose dom hdom using fun (y z : (cappedDiagram C h).Generator)
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (y : SymmetricProductSpace C.Closed D.size) z) => exists_isDomain φ
  let val : (C.Closed → ℤ) → ℤˣ := fun F => G (res fun q : ↥Uc => F q)
  have hval : ∀ {F F' : C.Closed → ℤ} (n : ℤ), (∀ q ∈ Uc, F' q = F q + n) →
      val F' = val F := fun {F F'} n he => by
    refine congrArg G (funext fun p => ?_)
    simp only [res]
    split_ifs with hp
    · rw [he _ (hoff p hp p.2), he _ hbase]
      ring
    · rfl
  obtain ⟨o', ho'⟩ := Signs.exists_orientation_of_character C.isCurveFamily_lower'
    C.isCurveFamily_upper' C.transverse o₀ (κ := fun y z φ => val (dom y z φ))
    (fun y z v φ φ' => by
      show val _ = val _ * val _
      refine Eq.trans ?_ ((congrArg G (hres (fun q : ↥Uc => dom y z φ q)
        (fun q : ↥Uc => dom z v φ' q))).trans (hG _ _))
      exact hval (F := dom y z φ + dom z v φ') (F' := dom y v (juxtapose φ φ')) 0 fun q hq => by
        rw [add_zero]
        exact (hdom y v _).eqOn
          (isDomain_juxtapose y.2 z.2 v.2 (hdom y z φ) (hdom z v φ')) hq)
    (fun y z φ φ' F F' n hF hF' he => hval n fun q hq => by
      rw [(hdom y z φ').eqOn hF' hq, (hdom y z φ).eqOn hF hq, he q hq])
  obtain ⟨or₁, hsign₁, hiso₁⟩ := hpull o'
  refine ⟨or₁, o', ⟨k, fun J y z hy _ => ?_⟩, hiso₁⟩
  simp only [CoherentOrientation.signedCount, mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  swap
  · simp
  rw [mul_finsum]
  refine finsum_congr fun O => ?_
  by_cases hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (y : D.SymProduct) z φ
  swap
  · simp [hO]
  simp only [hO, finsum_true]
  -- one counted disc
  obtain ⟨φ', -, hO'⟩ := (C.bijOn_image_pushDisk hK hV hout J y z).mapsTo
    ⟨φ, ⟨(hφ.1 1).2 rfl, hφ⟩, hO⟩
  obtain ⟨u, hu, rfl⟩ := hO
  obtain ⟨-, hW, hcls, hol⟩ := id hu
  have hus := C.forall_mem_source hV hout J hW hol (hcls.symm ▸ hφ)
  simp only [Stab.image_pushDisk_orbit hus] at hO'
  have hu' := (GLUB.eq_setOf_isTranslate hO' (IsTranslate.refl _)).2
  rw [hsign₁ J y z φ hφ u hu φ' hu', Signs.diskSign_eq_mul_of_hasSignRatio (ho' φ'),
    Signs.diskSign_eq_mul_of_hasSignRatio (hratio φ),
    hsign₀ J y z φ hφ u hu φ' hu']
  simp only [Units.val_one, one_mul]
  obtain ⟨F, hF⟩ := exists_isDomain φ
  obtain ⟨-, hW', hcls', -⟩ := id hu'
  have hkey : val (dom _ _ φ') = G fun p : ↥U => F p := by
    refine congrArg G (funext fun p => ?_)
    have he : ∀ q ∈ Uc, dom _ _ φ' q = C.extend F q := fun q hq =>
      C.domain_image_eq hW hus (fun s => Stab.pushDisk_apply hus s) hW'
        (hcls.symm ▸ hF) (hcls'.symm ▸ hdom _ _ φ') hq
    simp only [res]
    split_ifs with hp
    · rw [he _ (hoff p hp p.2), he _ hbase, C.extend_map F hp,
        C.extend_of_notMem F C.base_notMem, sub_zero]
    · exact (hzero hF p p.2 fun hm => hp (C.subset_source hm)).symm
  rw [hk y z φ F hy hF, hkey]
  have hsq : ∀ a : ℤˣ, (a : ℤ) * a = 1 := fun a => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  push_cast
  generalize CoherentOrientation.diskSign o₀ _ φ' _ = e
  linear_combination (-((G fun p : ↥U => F p : ℤˣ) : ℤ) * e * ((k z : ℤ) * k z)) * hsq (k y) -
    ((G fun p : ↥U => F p : ℤˣ) : ℤ) * e * hsq (k z)

/-- **Transfer from pull-backs.**  Systems pass between diagrams and their cappings once capped
systems pull back with their signs and groups. -/
theorem hasSystemTransfer_of_pullback
    (hpull : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
      (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (h : 0 < D.size),
      D.IsAdmissible → IsCompact K →
      (∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal) →
      (∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
        p ∈ D.outerRegions) →
      FarFloer.Sutured.RealisesDomains D K →
      ∀ A : AnalyticData (cappedDiagram C h), (∀ J : T.Path, A.IsPath (C.pushPath J.1)) →
        ∀ o' : Systems A, ∃ or : T.Orientations,
          Signs.HasWeightedSigns C h or o' (fun _ _ _ => 1) ∧
            ∀ (J : T.Path) J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) → A.IsPath J₁ →
              (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) →
              Nonempty (T.homology J or univ ≃+ hatGroup o' J₁)) :
    HasSystemTransfer γ := fun D _ _ C T h hD hK hV hout hreal A hA =>
  ⟨exists_linked_capped_system C hK hV hout (hpull D C T h hD hK hV hout hreal A hA), fun o' =>
    let ⟨or, _, hiso⟩ := hpull D C T h hD hK hV hout hreal A hA o'
    ⟨or, hiso⟩⟩

end FarFloer.Based

end
