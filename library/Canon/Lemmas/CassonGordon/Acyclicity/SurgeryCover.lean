import Canon.Lemmas.CassonGordon.Acyclicity.KnotCover
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology

/-!
# The infinite cyclic cover of the zero surgery along the lift of a knot

Let `M` have finite first homology and let `a` be an integral cocycle of the zero surgery `N`
that reads on the complement of the lift a homomorphism `d` with `d μ = 1`.  The infinite cyclic
cover of the knot complement maps to the cover of `a`, onto on first homology, as the fundamental
group of the complement of the lift maps onto that of `N`.  So the first homology of the cover of
`a` is finite modulo every prime.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_finset_homology_mod_surgeryCover`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Metric Set
open SingularHomology (integralH1)
open Knot.CassonGordon
open Knot.IsZeroSurgeryOfLift (chainImage chainClass)

noncomputable section

namespace Knot

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M N : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}

namespace IsSmoothCyclicBranchedCover

/-- The covering of the complement of the knot is a covering map. -/
theorem isCoveringMap_coverMap (h : IsSmoothCyclicBranchedCover n K o p) :
    IsCoveringMap h.coverMap :=
  h.1.isCoveringMapOn.isCoveringMap_restrictPreimage

/-- A loop of the knot complement with null class lifts to a loop of the cover. -/
theorem mem_range_map_coverMap (h : IsSmoothCyclicBranchedCover n K o p)
    (c : ↥((p ⁻¹' K.carrier)ᶜ)) (γ : Path (h.coverMap c) (h.coverMap c))
    (hγ : Hurewicz.loopClass (coeffEquiv.{0} ℤ) (h.coverMap c)
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 0) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈
      (FundamentalGroup.map h.coverMap c).range := by
  have : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
  refine (h.1.range_map (show ↥(p ⁻¹' K.carrierᶜ) from c)).symm.le ⟨1, ?_⟩
  rw [powMonoidHom_apply, one_pow]
  exact Additive.ofMul.injective ((Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) _).injective
    (((Hurewicz.hurewiczAddEquiv_apply (coeffEquiv.{0} ℤ) _ _).trans hγ).trans
      (map_zero _).symm).symm)

end IsSmoothCyclicBranchedCover

namespace IsLiftMeridian

/-- **The complement of the lift carries the fundamental group of the surgery.** -/
theorem exists_surjective_fundamentalGroup (h : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ) :
    PathConnectedSpace N ∧ ∃ c, Function.Surjective (FundamentalGroup.map f c) := by
  obtain ⟨-, ν, ψ, γ, hν, hψ, hf, -, -⟩ := hN
  have := h.pathConnectedSpace_preimage_compl
  obtain ⟨τ, hrel, e, hτ, hcov, he, -⟩ := hν.exists_openTube_surgery hψ
  let g : C(↥((p ⁻¹' K.carrier)ᶜ), ↥ψ.target) := e
  have hfg : f = (CassonGordon.inclusion ψ.target).comp g :=
    ContinuousMap.ext fun x => (hf x).trans (he x).symm
  have : PathConnectedSpace ↥ψ.target := e.surjective.pathConnectedSpace e.continuous
  let w : ↥ψ.target := ⟨τ (1, 1), (hrel (1, 1)).2 one_ne_zero⟩
  have hN : PathConnectedSpace N := by
    refine pathConnectedSpace_iff_univ.2 ?_
    have h1 := (isPathConnected_iff_pathConnectedSpace.2 (inferInstance :
      PathConnectedSpace ↥ψ.target)).union (isPathConnected_range τ.continuous)
      ⟨w, w.2, (1, 1), rfl⟩
    have h2 : ψ.target ∪ range τ = univ :=
      eq_univ_of_forall fun x => (em (x ∈ ψ.target)).imp id (hcov x)
    rwa [h2] at h1
  refine ⟨hN, e.symm w, fun q => ?_⟩
  have hw : g (e.symm w) = w := e.apply_symm_apply w
  have hsurj : Function.Surjective
      (FundamentalGroup.map (CassonGordon.inclusion ψ.target) (g (e.symm w))) :=
    CassonGordon.surjective_fundamentalGroup_inclusion hτ ψ.open_target hrel hcov
      (hw.symm ▸ (⟨(1, 1), rfl⟩ : (w : N) ∈ range τ))
  subst hfg
  obtain ⟨r, rfl⟩ := hsurj q
  induction r using Quotient.inductionOn with | h l =>
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((l.map e.symm.continuous).cast (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm)), ?_⟩
  exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => congrArg Subtype.val (e.apply_symm_apply (l t)))))

end IsLiftMeridian

/-- The class of a loop is carried to that of a loop homotopic to its image. -/
theorem map_loopClass_of_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (L : C(X, Y)) {x : X} (Γ : Path x x) {ℓ : Path (L x) (L x)}
    (h : (Γ.map L.continuous).Homotopic ℓ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom L)).hom
        (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ)))) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) (L x)
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) := by
  rw [← show Path.Homotopic.Quotient.mk (Γ.map L.continuous) = Path.Homotopic.Quotient.mk ℓ from
    Quotient.sound h]
  exact Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) L x _

/-- A covering space of a path connected space with a point is mapped onto it. -/
theorem exists_point_over {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {q : C(Y, X)} (hq : IsCoveringMap q) [Nonempty Y] (x : X) :
    ∃ y, q y = x := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨Γ, hΓ, -⟩ := hq.exists_path_lifts (PathConnectedSpace.somePath (q y) x).toContinuousMap y
    (PathConnectedSpace.somePath (q y) x).source
  exact ⟨Γ 1, (congrFun hΓ 1).trans (PathConnectedSpace.somePath (q y) x).target⟩

namespace IsSmoothCyclicBranchedCover

/-- An integral cocycle of the surgery that reads a homomorphism which is one on the meridian
vanishes on a loop of the complement of the lift exactly when the loop is null downstairs, and
takes every value on the loops at a point. -/
theorem cocycle_degree (h : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ)
    (htors : ∀ x : integralH1 M, ∃ k : ℤ, k ≠ 0 ∧ k • x = 0) {d : integralH1 N →+ ℤ}
    (hd : d μ = 1) {a : singularCochain N ℤ 1}
    (had : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      Finsupp.linearCombination ℤ a (chainImage f c) = d (chainClass (chainImage f c))) :
    (∀ {c : ↥((p ⁻¹' K.carrier)ᶜ)} (g : Path c c),
      a (ofPath (g.map f.continuous)) = 0 ↔
        Hurewicz.loopClass (coeffEquiv.{0} ℤ) (h.coverMap c) (Additive.ofMul
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (g.map h.coverMap.continuous)))) = 0) ∧
      ∀ c : ↥((p ⁻¹' K.carrier)ᶜ), Function.Surjective (FundamentalGroup.map f c) →
        PathConnectedSpace N → ∀ k : ℤ, ∃ γ : Path (f c) (f c), a (ofPath γ) = k := by
  obtain ⟨Φ, hΦμ, -, hΦ0⟩ := h.exists_addEquiv_zeroSurgery_degree hN
  have hdΦ : ∀ y, d y = (Φ y).2 := by
    intro y
    obtain ⟨k, hk, hkx⟩ := htors (Φ y).1
    have hy : k • y = (k * (Φ y).2) • μ := Φ.injective (by
      rw [map_zsmul, map_zsmul, hΦμ]
      exact Prod.ext (hkx.trans (zsmul_zero _).symm) (by simp [mul_comm]))
    have h1 := congrArg d hy
    rw [map_zsmul, map_zsmul, hd, smul_eq_mul, smul_eq_mul, mul_one] at h1
    exact mul_left_cancel₀ hk h1
  have hloop : ∀ {c : ↥((p ⁻¹' K.carrier)ᶜ)} (g : Path c c),
      a (ofPath (g.map f.continuous)) = d (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f c)
        (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (g.map f.continuous))))) := by
    intro c g
    have h1 := had (Finsupp.single (ofPath g) 1) (singularChainBoundary_ofPath g)
    have h2 : chainImage f (Finsupp.single (ofPath g) 1) =
        Finsupp.single (ofPath (g.map f.continuous)) 1 := by
      rw [chainImage, Finsupp.mapDomain_single]
      exact congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (toSSet_map_ofPath f g)
    rwa [h2, Finsupp.linearCombination_single, one_smul, chainClass_ofPath] at h1
  refine ⟨fun g => ?_, fun c hc hNc k => ?_⟩
  · rw [hloop g, hdΦ, loopClass_path_map f g, loopClass_path_map h.coverMap g]
    exact hΦ0 _
  · obtain ⟨r, hr⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) (f c) (k • μ)
    induction r using Additive.rec with | ofMul r =>
    obtain ⟨r', rfl⟩ := hc r
    induction r' using Quotient.inductionOn with | h l =>
    refine ⟨l.map f.continuous, ((hloop l).trans (congrArg d hr)).trans ?_⟩
    rw [map_zsmul, hd, smul_eq_mul, mul_one]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- **The map from the cover of the knot complement**: when an integral cocycle of the surgery
vanishes on the loops that are null downstairs, a covering of the knot complement with only null
loops maps to the cover of the cocycle, over the complement of the lift. -/
theorem exists_lift_knotCover (h : IsSmoothCyclicBranchedCover n K o p)
    {a : singularCochain N ℤ 1} (ha : a ∈ singularCocyclesB ℤ N ℤ 1)
    (hnull : ∀ {c : ↥((p ⁻¹' K.carrier)ᶜ)} (g : Path c c),
      a (ofPath (g.map f.continuous)) = 0 ↔
        Hurewicz.loopClass (coeffEquiv.{0} ℤ) (h.coverMap c) (Additive.ofMul
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (g.map h.coverMap.continuous)))) = 0)
    {E : Type} [TopologicalSpace E] {q : C(E, N)} {b : E → ℤ} (hq : IsCocycleCover a q b)
    (hcov : IsCoveringMap q) {EK : Type} [TopologicalSpace EK] [PathConnectedSpace EK]
    [LocallyPathConnectedSpace EK] (qK : C(EK, ↥K.carrierᶜ))
    (hK1 : ∀ (e : EK) (Γ : Path e e), Hurewicz.loopClass (coeffEquiv.{0} ℤ) (qK e) (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Γ.map qK.continuous)))) = 0)
    {e₀ : EK} {c₀ : ↥((p ⁻¹' K.carrier)ᶜ)} (he₀ : qK e₀ = h.coverMap c₀) :
    ∃ (LC : C(EK, ↥((p ⁻¹' K.carrier)ᶜ))) (L : C(EK, E)), LC e₀ = c₀ ∧
      (∀ x, h.coverMap (LC x) = qK x) ∧ ∀ x, q (L x) = f (LC x) := by
  have : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
  have hlift := h.isCoveringMap_coverMap
  obtain ⟨LC, ⟨hLC0, hLC⟩, -⟩ := hlift.existsUnique_continuousMap_lifts_of_range_le
    (f := qK) (a₀ := e₀) (e₀ := c₀) he₀.symm (by
      rintro _ ⟨r, rfl⟩
      induction r using Quotient.inductionOn with | h Γ =>
      let γ : Path (h.coverMap c₀) (h.coverMap c₀) :=
        (Γ.map qK.continuous).cast he₀.symm he₀.symm
      obtain ⟨r, hr⟩ := h.mem_range_map_coverMap c₀ γ
        ((loopClass_eq_of_apply_eq he₀.symm γ (Γ.map qK.continuous) fun _ => rfl).trans (hK1 e₀ Γ))
      refine ⟨r, ?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      change Path.Homotopic.Quotient.cast (FundamentalGroup.map h.coverMap c₀ r) _ _ = _
      rw [hr]
      rfl)
  obtain ⟨c, hc⟩ := exists_primitive_of_forall_loop
    (singularCocycleMap ℤ ℤ 1 (f.comp LC) ⟨a, ha⟩).2 e₀ fun Γ => by
      change a (singularSimplexMap 1 (f.comp LC) (ofPath Γ)) = 0
      rw [show singularSimplexMap 1 (f.comp LC) (ofPath Γ) =
        ofPath ((Γ.map LC.continuous).map f.continuous) from toSSet_map_ofPath (f.comp LC) Γ]
      exact (hnull (Γ.map LC.continuous)).2 ((loopClass_eq_of_apply_eq (congrFun hLC e₀)
        ((Γ.map LC.continuous).map h.coverMap.continuous) (Γ.map qK.continuous)
        fun t => congrFun hLC (Γ t)).trans (hK1 e₀ Γ))
  obtain ⟨L, hqL, -⟩ := hq.exists_lift hcov.isLocalHomeomorph (f.comp LC) c hc
  exact ⟨LC, L, hLC0, congrFun hLC, hqL⟩

/-- **The cover of the surgery is finite modulo every prime.** -/
theorem exists_finset_homology_mod_surgeryCover (h : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ)
    (htors : ∀ x : integralH1 M, ∃ k : ℤ, k ≠ 0 ∧ k • x = 0) {d : integralH1 N →+ ℤ}
    (hd : d μ = 1) {a : singularCochain N ℤ 1} (ha : a ∈ singularCocyclesB ℤ N ℤ 1)
    (had : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      Finsupp.linearCombination ℤ a (chainImage f c) = d (chainClass (chainImage f c)))
    {E : Type} [TopologicalSpace E] {q : C(E, N)} {b : E → ℤ} (hq : IsCocycleCover a q b)
    (hcov : IsCoveringMap q) :
    PathConnectedSpace E ∧ ∀ l : ℕ, l.Prime →
      ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)), ∀ x, ∃ y ∈ s, ∃ v, x = y + l • v := by
  obtain ⟨hnull, hval⟩ := h.cocycle_degree hN htors hd had
  obtain ⟨hNc, c₀, hc₀⟩ := hN.exists_surjective_fundamentalGroup h
  have hpc : PathConnectedSpace E := hq.pathConnectedSpace hcov ha (f c₀) (hval c₀ hc₀ hNc)
  refine ⟨hpc, fun l hl => ?_⟩
  obtain ⟨EK, tK, hKc, hKlpc, qK, hqK, hK1, hK2, hKfin⟩ := K.exists_knotCover
  have : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
  obtain ⟨e₀, he₀⟩ := exists_point_over hqK (h.coverMap c₀)
  obtain ⟨LC, L, hLC0, hLC, hqL⟩ := h.exists_lift_knotCover ha hnull hq hcov qK hK1 he₀
  let mapL := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom L)
  have honto : Function.Surjective mapL.hom := by
    intro x
    obtain ⟨r, rfl⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ ℤ)
      (ψ := LinearEquiv.refl ℤ ℤ) (L e₀) x
    induction r using Additive.rec with | ofMul r =>
    induction r using Quotient.inductionOn with | h ℓ =>
    have hbase : f c₀ = q (L e₀) := (congrArg f hLC0).symm.trans (hqL e₀).symm
    let β : Path (f c₀) (f c₀) := (ℓ.map q.continuous).cast hbase hbase
    obtain ⟨g', hg'⟩ := hc₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β))
    induction g' using Quotient.inductionOn with | h g =>
    have hhom : (g.map f.continuous).Homotopic β := Quotient.exact hg'
    have hzero : a (ofPath (g.map f.continuous)) = 0 := by
      rw [apply_ofPath_eq_of_homotopic ha hhom,
        show ofPath β = ofPath (ℓ.map q.continuous) from
          ext_toMap fun s => by rw [toMap_ofPath, toMap_ofPath]; rfl]
      exact add_left_cancel ((hq.value_add ℓ).trans (add_zero _).symm)
    obtain ⟨Γ, hΓ⟩ := hK2 e₀ ((g.map h.coverMap.continuous).cast he₀ he₀)
      ((loopClass_eq_of_apply_eq he₀ _ (g.map h.coverMap.continuous) fun _ => rfl).trans
        ((hnull g).1 hzero))
    -- the lift downstairs is the loop
    have hg : ∀ t, LC (Γ t) = g t := congrFun (h.isCoveringMap_coverMap.eq_of_comp_eq
      (LC.continuous.comp Γ.continuous) g.continuous
      (funext fun s => (hLC (Γ s)).trans (hΓ s)) 0
      (show LC (Γ 0) = g 0 by rw [Γ.source, g.source, hLC0]))
    refine ⟨Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) e₀
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ))), ?_⟩
    refine map_loopClass_of_homotopic L Γ ?_
    refine (hcov.homotopicRel_iff_comp (f₀ := (Γ.map L.continuous).toContinuousMap)
      (f₁ := ℓ.toContinuousMap) (S := {0, 1}) ⟨0, Or.inl rfl, ?_⟩).2 ?_
    · exact (Γ.map L.continuous).source.trans ℓ.source.symm
    · obtain ⟨F⟩ := hhom
      refine ⟨ContinuousMap.HomotopyRel.cast F ?_ ?_⟩
      · exact ContinuousMap.ext fun t => ((hqL (Γ t)).trans (congrArg f (hg t))).symm
      · exact ContinuousMap.ext fun _ => rfl
  classical
  obtain ⟨s, hs⟩ := hKfin l hl
  refine ⟨s.image mapL.hom, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := honto x
  obtain ⟨y, hy, v, rfl⟩ := hs x
  exact ⟨_, Finset.mem_image_of_mem _ hy, mapL.hom v, by rw [map_add, map_nsmul]⟩

end IsSmoothCyclicBranchedCover

end Knot
