/-
One orbit of discs beyond each crossing of a finger, near the complex structure.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.CappedFinger
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.TailCount
import Canon.Lemmas.Sutured.CappedDiagram.SingleDomain

/-!
# One orbit of the bigon beyond a crossing

On the capped diagram the tail beyond a level of a finger is an empty bigon without flat domains
below it, so near the complex structure its classes have one orbit of discs.  Where the only
counted classes with discs between two generators of the balanced diagram are those of the tail,
these orbits correspond, so there is one on the balanced diagram.

## Main results

* `FarFloer.Based.ncard_counted_eq_of_single_domain`: the correspondence.
* `FarFloer.Based.eventually_pushPath`: paths near the complex structure go to such paths.
* `FarFloer.Based.eventually_ncard_tail_eq_one`: one orbit near the complex structure.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Based

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} [Nonempty E.Surface] {K : Set E.Surface}
  (C : E.Capping K) {T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)}
  (hK : IsCompact K) (hVK : ∀ x : E.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)

include hK hVK

/-- **The orbits of a single domain.**  Where every counted class with discs between two
generators has the domain `f`, their orbits are as many as those of the classes of the extended
domain on the capped surface, if these have index one. -/
theorem ncard_counted_eq_of_single_domain
    (hout : ∀ p ∉ K, p ∉ circleSet E.lower ∪ circleSet E.upper → p ∈ E.outerRegions)
    (J : T.Path) {x y : E.Generator} {f : E.Surface → ℤ}
    (hdom : ∀ φ, E.IsCounted x y φ → (unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1
        (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ).Nonempty →
      ∀ g, FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper) φ g →
        ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, g p = f p)
    (hμ : ∀ ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1,
      FloerAnalysis.IsDomain (range ∘ C.lower) (range ∘ C.upper) ψ (C.extend f) →
        ∀ μ, IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) ψ μ ↔ μ = 1) :
    (⋃ φ ∈ {φ | E.IsCounted x y φ}, unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1
        (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ).ncard =
      (⋃ (ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (C.generatorEquiv x).1 (C.generatorEquiv y).1)
        (_ : FloerAnalysis.IsDomain (range ∘ C.lower) (range ∘ C.upper) ψ (C.extend f)),
      unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) (C.pushPath J.1) (torus (range ∘ C.lower))
        (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 ψ).ncard := by
  have hbij := C.bijOn_image_pushDisk hK hVK hout J x y
  have hS : (⋃ φ ∈ {φ | E.IsCounted x y φ}, unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1
        (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ) =
      {O | ∃ φ, (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper)
          φ 1 ∧ E.IsCounted x y φ) ∧
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1 (torus (range ∘ E.lower))
          (torus (range ∘ E.upper)) x.1 y.1 φ} := by
    ext O
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨φ, hφ, hO⟩ => ⟨φ, ⟨(hφ.1 1).2 rfl, hφ⟩, hO⟩,
      fun ⟨φ, hφ, hO⟩ => ⟨φ, hφ.2, hO⟩⟩
  rw [hS, ← hbij.injOn.ncard_image, hbij.image_eq]
  congr 1
  ext O
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ψ, hψc, hO⟩
    refine ⟨ψ, ?_, hO⟩
    obtain ⟨O₀, ⟨φ, ⟨-, hφ⟩, hO₀⟩, rfl⟩ := hbij.surjOn ⟨ψ, hψc, hO⟩
    obtain ⟨g, hg⟩ := exists_isDomain φ
    have hgf := hdom φ hφ ⟨O₀, hO₀⟩ g hg
    obtain ⟨u, ⟨-, hu, rfl, hol⟩, rfl⟩ := hO₀
    have hus := C.forall_mem_source hVK hout J hu hol hφ
    obtain ⟨v, ⟨-, hv, rfl, -⟩, hOv⟩ := hO
    obtain ⟨w, hw, hwv⟩ := (Set.ext_iff.1 hOv v).2 (IsTranslate.refl v)
    have hws := Stab.forall_mem_of_isTranslate (U := C.map.source) hus hw
    obtain ⟨c, hc, hcw⟩ := hw
    have heq : w = u.comp (diskTranslation c hc) := ContinuousMap.ext fun z =>
      hcw z _ ((eq_diskTranslation_iff hc z _).1 rfl)
    subst heq
    have hgw : FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper)
        (Quot.mk _ ⟨_, hu.comp_diskTranslation hc⟩) g := by
      rwa [hu.whitneyClass_mk_comp_diskTranslation hc]
    intro q hq n
    obtain ⟨g', hg'⟩ := exists_isDomain (Quot.mk _ ⟨v, hv⟩ :
      WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1)
    rw [hg' q hq n]
    have hq' := C.domain_image_eq (hu.comp_diskTranslation hc) hws
      (fun z => by rw [← hwv]; exact Stab.pushDisk_apply hws z) hv hgw hg' hq
    suffices C.extend g q = C.extend f q by rw [hq', this]
    by_cases hqt : q ∈ C.map.target
    · rw [← C.map.right_inv hqt, C.extend_map g (C.map.map_target hqt),
        C.extend_map f (C.map.map_target hqt)]
      refine hgf _ ?_
      have := (Sheet.mem_offCurves_iff C.carriesCurves (C.map.map_target hqt)).2
        ((C.map.right_inv hqt).symm ▸ hq)
      simpa [offCurves, curveUnion, circleSet] using this
    · rw [C.extend_of_notMem g hqt, C.extend_of_notMem f hqt]
  · rintro ⟨ψ, hψ, hO⟩
    refine ⟨ψ, ⟨(hμ ψ hψ 1).2 rfl, fun μ h => (hμ ψ hψ μ).1 h, fun i n => ?_⟩, hO⟩
    rw [Matrix.cons_val_fin_one]
    have hb : C.base ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) := by
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun k => (C.base_off k).1, fun k => (C.base_off k).2⟩
    exact (hψ C.base hb n).trans (by rw [C.extend_of_notMem f C.base_notMem])

/-- **Paths near the complex structure go to such paths** of data of the capped diagram. -/
theorem eventually_pushPath (h : 0 < E.size) (A : AnalyticData (cappedDiagram C h))
    (hA : ∀ J : T.Path, A.IsPath (C.pushPath J.1))
    {Q : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) (SymmetricProductSpace C.Closed E.size) → Prop}
    (hQ : ∀ᶠ (L : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) (SymmetricProductSpace C.Closed E.size)) in
      𝓝[{L | A.IsPath L}] complexStructurePath (d := E.size)
        (SymmetricProductSpace C.Closed E.size), Q L) :
    ∀ᶠ (L : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) E.SymProduct) in
      𝓝[{L | IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric L}]
        complexStructurePath (d := E.size) E.SymProduct, Q (C.pushPath L) := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  obtain ⟨F, hF⟩ := id T.exists_isNearlySymmetric
  set N := {L : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) E.SymProduct |
    IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric L}
  set J₀ : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) E.SymProduct :=
    complexStructurePath (d := E.size) E.SymProduct
  have hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric J₀ :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 T.metric
  have hmem : ∀ᶠ (L : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) E.SymProduct) in 𝓝[N] J₀,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal
      T.metric L := eventually_mem_nhdsWithin
  have hpush : C.pushPath J₀ =
      complexStructurePath (d := E.size) (SymmetricProductSpace C.Closed E.size) :=
    funext fun s => funext fun y => ContinuousLinearMap.ext fun v =>
      C.pushPath_eq_I (fun _ _ => rfl) v
  refine Tendsto.eventually (f := fun L => C.pushPath L)
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) hQ
  · rw [← hpush]
    refine Stab.tendsto_pushPath (Stab.contMDiffOn_mapPoints_real he hes)
      (Stab.contMDiffOn_mapPoints_symm_real he hes) (C.isOpen_nearDiagonal hK hF.1.2.2.1)
      (fun y => ?_) (hmem.mono fun L hL => hL.1) hJ₀.1
      (hmem.mono fun L hL s hs y hy => ContinuousLinearMap.ext fun v =>
        C.pushPath_of_mem hVK (hL.2.1 s hs) hy v)
      (fun s hs y hy => ContinuousLinearMap.ext fun v =>
        C.pushPath_of_mem hVK (hJ₀.2.1 s hs) hy v)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine or_iff_not_imp_right.2 fun hy a ha => ?_
    have hall : ∀ a ∈ points y, a ∈ C.map '' K := not_not.1 fun hn => hy (Or.inr hn)
    obtain ⟨b, hb, rfl⟩ := hall a ha
    exact C.map.map_source (C.subset_source hb)
  · filter_upwards [hmem] with L hL
    obtain ⟨p, hp, -⟩ := T.existsUnique_path_eqOn (J := L)
      ⟨hL, fun s hs => ((SurfaceFloerData.nearlySymmetricPaths_structures (T := T)).symm.subset
        hL).2 s hs⟩
    have heq : EqOn (C.pushPath p.1) (C.pushPath L) (Icc 0 1) := fun s hs => funext fun y => by
      show Stab.pushPath _ _ p.1 s y = Stab.pushPath _ _ L s y
      unfold Stab.pushPath
      rw [hp hs]
    exact IsNearlySymmetricPathFor.congr (hA p) heq.symm

variable {Pl Pu : Finset (Fin E.size)} (F : FingerPush E Pl Pu)

open Classical in
/-- **One orbit near the complex structure.**  For every path near it, where the only counted
classes with discs between two generators are those of a tail, they have one orbit of discs. -/
theorem eventually_ncard_tail_eq_one (h : 0 < E.size)
    (hout : ∀ p ∉ K, p ∉ circleSet E.lower ∪ circleSet E.upper → p ∈ E.outerRegions)
    (hstrip : ∀ k, F.chart k '' closedFingerStrip ⊆ C.map.source) :
    ∀ᶠ (L : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) E.SymProduct) in
      𝓝[{L | IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric L}]
        complexStructurePath (d := E.size) E.SymProduct, ∀ J : T.Path, EqOn J.1 L (Icc 0 1) →
      ∀ x y : E.Generator, ∀ k, ∀ t ∈ F.levels k,
      F.edge k t false ∈ points (x : E.SymProduct) →
      points (y : E.SymProduct) =
        (points (x : E.SymProduct)).erase (F.edge k t false) + {F.edge k t true} →
      (∀ φ, E.IsCounted x y φ →
        (unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1 (torus (range ∘ E.lower))
          (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct) φ).Nonempty →
        ∀ f, FloerAnalysis.IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
          ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = (F.tail k t).indicator 1 p) →
      (⋃ φ ∈ {φ | E.IsCounted x y φ}, unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1
        (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct)
        φ).ncard = 1 := by
  obtain ⟨A, hA, -⟩ := exists_cappedData C hK hVK h
  have hfin : Finite E.Generator := @Finite.of_equiv _ _ (cappedDiagram C h).finite_generator
    C.generatorEquiv.symm
  suffices hkey : ∀ x y : E.Generator, ∀ k, ∀ t ∈ F.levels k,
      F.edge k t false ∈ points (x : E.SymProduct) →
      points (y : E.SymProduct) =
        (points (x : E.SymProduct)).erase (F.edge k t false) + {F.edge k t true} →
      ∀ᶠ (L : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) (SymmetricProductSpace C.Closed E.size)) in
        𝓝[{L | A.IsPath L}] complexStructurePath (d := E.size)
          (SymmetricProductSpace C.Closed E.size),
        (∀ ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
            (C.generatorEquiv x).1 (C.generatorEquiv y).1,
          FloerAnalysis.IsDomain (range ∘ C.lower) (range ∘ C.upper) ψ
              (C.extend ((F.tail k t).indicator 1)) →
            ∀ μ, IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) ψ μ ↔ μ = 1) ∧
        (⋃ (ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
            (C.generatorEquiv x).1 (C.generatorEquiv y).1)
          (_ : FloerAnalysis.IsDomain (range ∘ C.lower) (range ∘ C.upper) ψ
            (C.extend ((F.tail k t).indicator 1))),
        unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) L (torus (range ∘ C.lower))
          (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 ψ).ncard = 1 by
    refine (eventually_pushPath C hK hVK h A hA (eventually_all.2 fun x => eventually_all.2
      fun y => eventually_all.2 fun k => (eventually_all_finset _).2 fun t ht =>
        eventually_imp_distrib_left.2 fun hx => eventually_imp_distrib_left.2 fun hy =>
          hkey x y k t ht hx hy)).mono fun L hL J hJ x y k t ht hx hy hdom => ?_
    obtain ⟨hμ, hone⟩ := hL x y k t ht hx hy
    rw [ncard_counted_eq_of_single_domain C hK hVK hout J hdom hμ]
    have heq : EqOn (C.pushPath J.1) (C.pushPath L) (Icc 0 1) := fun s hs => funext fun z => by
      show Stab.pushPath _ _ J.1 s z = Stab.pushPath _ _ L s z
      unfold Stab.pushPath
      rw [hJ hs]
    simp only [unparametrizedModuli_congr heq]
    exact hone
  intro x y k t ht hx hy
  have P := isFingerPicture_map_chart C F h k (hstrip k)
  have hsub : F.tail k t ⊆ C.map.source :=
    Subset.trans (image_mono (t := closedFingerStrip) fun z hz =>
    ⟨(F.levels_subset k ht).1.le.trans hz.1.le, hz.2.le,
      (abs_lt_of_fingerProfile_pos
        (((F.levels_subset k ht).1.trans hz.1).trans hz.2)).le⟩) (hstrip k)
  have hf : ((C.map ∘ F.chart k) '' fingerTail t).indicator 1 =
      C.extend ((F.tail k t).indicator 1) := by
    rw [image_comp]
    exact indicator_image_eq_extend C hsub
  set R := ((points (x : E.SymProduct)).erase (F.edge k t false)).map C.map
  have hpx : points (C.generatorEquiv x).1 = (C.map ∘ F.chart k) (fingerEnd t false) ::ₘ R := by
    rw [C.coe_generatorEquiv]
    refine (points_map _ _).trans ?_
    conv_lhs => rw [← Multiset.cons_erase hx, Multiset.map_cons]
    rfl
  have hpy : points (C.generatorEquiv y).1 = (C.map ∘ F.chart k) (fingerEnd t true) ::ₘ R := by
    rw [C.coe_generatorEquiv]
    refine (points_map _ _).trans ?_
    rw [hy, Multiset.map_add, Multiset.map_singleton, add_comm, Multiset.singleton_add]
    rfl
  obtain ⟨⟨φ, hφ, hφμ⟩, hpoly⟩ := P.exists_tail_class ht (x := C.generatorEquiv x)
    (y := C.generatorEquiv y) hpx hpy
  rw [hf] at hφ hpoly
  have hflat := P.hasNoFlatDomainsBelow_tail ht
  rw [hf] at hflat
  refine (eventually_ncard_eq_one_of_below A hφ (fun m => ?_) hφμ hflat (Or.inl hpoly)).mono
    fun L hL => ⟨fun ψ hψ μ => ⟨fun hμ => ?_, fun hμ => ?_⟩, hL⟩
  · show C.extend _ (![C.base] m) = 0
    rw [Matrix.cons_val_fin_one]
    exact C.extend_of_notMem _ C.base_notMem
  · exact Int.cast_injective (((cappedDiagram C h).maslovIndex_eq_measures _ _ hμ hψ).trans
      ((cappedDiagram C h).maslovIndex_eq_measures _ _ hφμ hφ).symm)
  · obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex (D := cappedDiagram C h) ψ
    rw [hμ, show (1 : ℤ) = ν from Int.cast_injective
      (((cappedDiagram C h).maslovIndex_eq_measures _ _ hφμ hφ).trans
      ((cappedDiagram C h).maslovIndex_eq_measures _ _ hν hψ).symm)]
    exact hν

end FarFloer.Based
