import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Step
import Canon.EulerStructure.Canonical
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Other.Proofs.Manifold.Triangulation.SingularPL
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Uniqueness of triangulations of class `C¹`

Two triangulations of class `C¹` of a compact manifold without boundary have piecewise-linearly
homeomorphic complexes, by a homeomorphism that is homotopic to the identity of the manifold. If
the manifold has a boundary, the same holds relative to a neighbourhood of it over which the change
from one triangulation to the other is piecewise affine.

Route: the method of Whitehead. Over finitely many compact parts of charts the two triangulations
are moved by small displacements until the change from one to the other is piecewise affine. The
displacements can be kept off a neighbourhood of the frontier of the image where it already is,
which gives uniqueness relative to the boundary.

## Main results

* `Canon.IsC1Complex.exists_compatible_rel`, `Canon.IsC1Complex.exists_piecewiseAffine_rel`
* `TriangulationB.IsOfClass.exists_plHomeomorph_rel`,
  `TriangulationB.IsOfClass.exists_plHomeomorph`
-/

open Set Filter Geometry Metric Function
open scoped Manifold Topology NNReal

namespace Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

/-- Two complexes of class `C¹` with one image, compatible over an open set that contains every
point of the image outside its interior or outside all charts, become compatible everywhere after
displacements homotopic to the identity through maps supported in a compact set of interior points
inside the charts. -/
theorem IsC1Complex.exists_compatible_rel [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]
    [FiniteDimensional ℝ F] [T2Space M] [LocallyCompactSpace M]
    {𝔄 : Set (OpenPartialHomeomorph M F)} (hat : IsC1Atlas 𝔄) {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M} (hf : IsC1Complex 𝔄 K f)
    (hg : IsC1Complex 𝔄 L g) {S : Set M} (hfs : f '' K.space = S) (hgs : g '' L.space = S)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U)
    (hSU : S \ (interior S ∩ ⋃ φ ∈ 𝔄, φ.source) ⊆ U) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M) (A : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        IsSubdivision K₁ K ∧ IsSubdivision L₁ L ∧ IsCompact A ∧
        A ⊆ interior S ∩ ⋃ φ ∈ 𝔄, φ.source ∧
        ContinuousMap.HomotopicWith (Φ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn A) ∧
        ContinuousMap.HomotopicWith (Γ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn A) ∧
        IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) univ ∧
        IsC1Isotopic 𝔄 K₁ A f (Φ ∘ f) ∧ IsC1Isotopic 𝔄 L₁ A g (Γ ∘ g) := by
  classical
  have hS : IsCompact S := hfs ▸ hf.isCompact_space.image_of_continuousOn hf.continuousOn
  set G : Set M := interior S ∩ ⋃ φ ∈ 𝔄, φ.source
  have hG : IsOpen G := isOpen_interior.inter (isOpen_biUnion fun φ _ => φ.open_source)
  have hFr : IsCompact (S \ G) := hS.diff hG
  -- nothing moves near the points that cannot be moved
  obtain ⟨R, hR, hFR, hRU⟩ := exists_compact_between hFr hU hSU
  obtain ⟨R', hR', hFR', hR'R⟩ := exists_compact_between hFr isOpen_interior hFR
  have hZ : S \ interior R ⊆ G \ R' := fun p hp =>
    ⟨by_contra fun h => hp.2 (hFR ⟨hp.1, h⟩), fun h => hp.2 (hR'R h)⟩
  have hO : IsOpen (G \ R') := hG.sdiff hR'.isClosed
  have hchoice : ∀ p : (S \ interior R : Set M), ∃ φ ∈ 𝔄, ∃ C : Set M,
      IsCompact C ∧ (p : M) ∈ interior C ∧ C ⊆ φ.source ∩ (G \ R') := by
    intro p
    obtain ⟨φ, hφ, hp⟩ := mem_iUnion₂.1 (hZ p.2).1.2
    obtain ⟨C, hC, hpC, hCs⟩ := exists_compact_between (isCompact_singleton (x := p.1))
      (φ.open_source.inter hO) (singleton_subset_iff.2 ⟨hp, hZ p.2⟩)
    exact ⟨φ, hφ, C, hC, hpC rfl, hCs⟩
  choose φ hφ C hC hpC hCO using hchoice
  obtain ⟨T, hT⟩ := (hS.diff isOpen_interior).elim_finite_subcover (fun p => interior (C p))
    (fun _ => isOpen_interior) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpC ⟨p, hp⟩⟩
  set A : Set M := S \ interior R'
  have hOA : G \ R' ⊆ A := fun p hp =>
    ⟨interior_subset hp.1.1, fun h => hp.2 (interior_subset h)⟩
  have hAS : A ⊆ G := fun p hp => by_contra fun h => hp.2 (hFR' ⟨hp.1, h⟩)
  suffices h : ∀ P : Finset (S \ interior R : Set M), ∃ (K₁ : SimplicialComplex ℝ E)
      (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M) (U₁ : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        IsSubdivision K₁ K ∧ IsSubdivision L₁ L ∧
        ContinuousMap.HomotopicWith (Φ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn A) ∧
        ContinuousMap.HomotopicWith (Γ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn A) ∧
        (Φ ∘ f) '' K₁.space = S ∧ (Γ ∘ g) '' L₁.space = S ∧
        IsOpen U₁ ∧ R ∪ ⋃ p ∈ P, C p ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U₁ ∧
        IsC1Isotopic 𝔄 K₁ A f (Φ ∘ f) ∧ IsC1Isotopic 𝔄 L₁ A g (Γ ∘ g) by
    obtain ⟨K₁, L₁, Φ, Γ, U₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -, -, hCU, hc, h₈⟩ := h T
    refine ⟨K₁, L₁, Φ, Γ, A, h₁, h₂, h₃, h₄, hS.diff isOpen_interior, hAS, h₅, h₆,
      hc.mono fun z hz => ⟨hz.1, hCU ?_⟩, h₈⟩
    by_cases hzR : (Φ ∘ f) z ∈ interior R
    · exact Or.inl (interior_subset hzR)
    · exact Or.inr (iUnion₂_mono (fun p _ => interior_subset)
        (hT ⟨h₇.subset (mem_image_of_mem _ hz.1), hzR⟩))
  intro P
  induction P using Finset.induction with
  | empty =>
    exact ⟨K, L, Homeomorph.refl M, Homeomorph.refl M, U, hf, hg, .refl _, .refl _,
      ContinuousMap.HomotopicWith.refl _ (isSupportedOn_id A),
      ContinuousMap.HomotopicWith.refl _ (isSupportedOn_id A), hfs, hgs, hU, by simpa using hRU,
      hτ, .refl, .refl⟩
  | insert p P _ ih =>
    obtain ⟨K₁, L₁, Φ, Γ, U₁, hf₁, hg₁, hK₁, hL₁, hΦ, hΓ, hfS, hgS, hU₁, hPU, hc, hfi, hgi⟩ := ih
    have hOS : (φ p).source ∩ (G \ R') ⊆ S := fun q hq => interior_subset hq.2.1.1
    obtain ⟨K₂, L₂, Φ', Γ', U₂, hf₂, hg₂, hK₂, hL₂, hΦ', hΓ', hΦO, hΓO, hU₂, hPU₂, hc₂, -, hfi',
        hgi'⟩ :=
      hf₁.exists_compatible_step_straight hat hg₁ (hfS.trans hgS.symm).subset hU₁ hc
        (hR.union (P.finite_toSet.isCompact_biUnion fun q _ => hC q)) hPU (hφ p)
        ((φ p).open_source.inter hO) inter_subset_left (hfS.symm ▸ hOS) (hC p) (hCO p)
    have hsupp : (φ p).source ∩ (G \ R') ⊆ A := inter_subset_right.trans hOA
    refine ⟨K₂, L₂, Φ.trans Φ', Γ.trans Γ', U₂, hf₂, hg₂, hK₂.trans hK₁, hL₂.trans hL₁,
      homotopicWith_isSupportedOn_comp hΦ (homotopicWith_isSupportedOn_mono hΦ' hsupp),
      homotopicWith_isSupportedOn_comp hΓ (homotopicWith_isSupportedOn_mono hΓ' hsupp), ?_, ?_,
      hU₂, ?_, hc₂, (hfi.of_isSubdivision hf₂.finite hK₂).trans (hfi'.mono hsupp),
      (hgi.of_isSubdivision hg₂.finite hL₂).trans (hgi'.mono hsupp)⟩
    · rw [show (Φ.trans Φ' ∘ f) = Φ' ∘ (Φ ∘ f) from rfl, image_comp, hK₂.space_eq, hfS,
        image_eq_of_fixed_outside Φ' hΦO hOS]
    · rw [show (Γ.trans Γ' ∘ g) = Γ' ∘ (Γ ∘ g) from rfl, image_comp, hL₂.space_eq, hgS,
        image_eq_of_fixed_outside Γ' hΓO hOS]
    · rw [Finset.set_biUnion_insert, union_comm (C p), ← union_assoc]
      exact hPU₂

/-- **Uniqueness relative to the boundary.** Two complexes of class `C¹` with one image, compatible
over an open set that contains every point of the image outside its interior or outside all
charts, have piecewise-linearly homeomorphic spaces. Over a neighbourhood `W` of the complement of
the interior points inside the charts the homeomorphism is the change from the one map to the
other, and composed with the second map it is homotopic to the first within the image, the points
over `W` not moving. -/
theorem IsC1Complex.exists_piecewiseAffine_rel [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]
    [FiniteDimensional ℝ F] [T2Space M] [LocallyCompactSpace M]
    {𝔄 : Set (OpenPartialHomeomorph M F)} (hat : IsC1Atlas 𝔄) {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M} (hf : IsC1Complex 𝔄 K f)
    (hg : IsC1Complex 𝔄 L g) {S : Set M} (hfs : f '' K.space = S) (hgs : g '' L.space = S)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U)
    (hSU : S \ (interior S ∩ ⋃ φ ∈ 𝔄, φ.source) ⊆ U) :
    ∃ (τ : E → E₂) (τi : E₂ → E) (W : Set M),
      IsPiecewiseAffineOn τ K.space ∧ IsPiecewiseAffineOn τi L.space ∧
        MapsTo τ K.space L.space ∧ MapsTo τi L.space K.space ∧
        LeftInvOn τi τ K.space ∧ RightInvOn τi τ L.space ∧ IsOpen W ∧
        (interior S ∩ ⋃ φ ∈ 𝔄, φ.source)ᶜ ⊆ W ∧
        (∀ z ∈ K.space, f z ∈ W → τ z = invFunOn g L.space (f z)) ∧
        ∃ H : unitInterval × E → M, ContinuousOn H (univ ×ˢ K.space) ∧
          MapsTo H (univ ×ˢ K.space) S ∧
          (∀ z ∈ K.space, H (0, z) = f z ∧ H (1, z) = g (τ z)) ∧
          ∀ (t : unitInterval), ∀ z ∈ K.space, f z ∈ W → H (t, z) = f z := by
  classical
  obtain ⟨K₁, L₁, Φ, Γ, A, hf₁, hg₁, hK, hL, hA, hAS, hΦ, hΓ, hc, -⟩ :=
    hf.exists_compatible_rel hat hg hfs hgs hU hτ hSU
  have hK₁ := hK.space_eq
  have hL₁ := hL.space_eq
  obtain ⟨F₁⟩ := hΦ
  obtain ⟨F₂⟩ := hΓ
  have hfix : ∀ {h : C(M, M)}, IsSupportedOn A h → MapsTo h S S := fun hh =>
    (hh.mono ((hAS.trans inter_subset_left).trans interior_subset)).2
  have hΦ₀ : IsSupportedOn A (Φ : C(M, M)) := by simpa using F₁.prop 0
  have hΓ₀ : IsSupportedOn A (Γ : C(M, M)) := by simpa using F₂.prop 0
  have hΦS : Φ '' S = S :=
    image_eq_of_fixed_outside Φ hΦ₀.1 ((hAS.trans inter_subset_left).trans interior_subset)
  have hΓS : Γ '' S = S :=
    image_eq_of_fixed_outside Γ hΓ₀.1 ((hAS.trans inter_subset_left).trans interior_subset)
  set τ := fun z => invFunOn (Γ ∘ g) L₁.space (Φ (f z))
  have hτ' : IsPiecewiseAffineOn τ K₁.space := hc.mono fun z hz => ⟨hz, mem_univ _⟩
  have hτmem : ∀ z ∈ K.space, τ z ∈ L.space ∧ Γ (g (τ z)) = Φ (f z) := fun z hz => by
    have h : Φ (f z) ∈ (Γ ∘ g) '' L₁.space := by
      rw [image_comp, hL₁, hgs, hΓS, ← hΦS]
      exact mem_image_of_mem Φ (hfs ▸ mem_image_of_mem f hz)
    exact ⟨hL₁ ▸ invFunOn_mem h, invFunOn_eq h⟩
  have hinj : InjOn τ K₁.space := fun a ha b hb hab => hf₁.injOn ha hb <| by
    simp only [comp_apply, ← (hτmem a (hK₁ ▸ ha)).2, ← (hτmem b (hK₁ ▸ hb)).2, hab]
  obtain ⟨-, τi, -, -, hτi, hleft⟩ := exists_inverse_of_injOn hf₁.finite hτ' hinj
  have himg : τ '' K₁.space = L₁.space := by
    refine subset_antisymm (image_subset_iff.2 fun z hz => hL₁.symm ▸ (hτmem z (hK₁ ▸ hz)).1)
      fun y hy => ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ : Γ (g y) ∈ Φ '' (f '' K.space) := by
      rw [hfs, hΦS, ← hΓS]
      exact mem_image_of_mem Γ (hgs ▸ mem_image_of_mem g (hL₁ ▸ hy))
    exact ⟨z, hK₁.symm ▸ hz, hg₁.injOn (hL₁.symm ▸ (hτmem z hz).1) hy
      ((hτmem z hz).2.trans hzy)⟩
  have hW : ∀ z ∈ K.space, f z ∈ Aᶜ → g (τ z) = f z := fun z hz hzA => by
    refine Γ.injective ((hτmem z hz).2.trans ?_)
    exact (hΦ₀.1 _ hzA).trans (hΓ₀.1 _ hzA).symm
  refine ⟨τ, τi, Aᶜ, hK₁ ▸ hτ', hL₁ ▸ himg ▸ hτi, fun z hz => (hτmem z hz).1, fun y hy => ?_,
    hK₁ ▸ hleft, fun y hy => ?_, hA.isClosed.isOpen_compl, compl_subset_compl.2 hAS,
    fun z hz hzA => ?_, ?_⟩
  · rw [← hL₁, ← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hleft hz]
    exact hK₁ ▸ hz
  · rw [← hL₁, ← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hleft hz]
  · rw [← hW z hz hzA]
    exact (hg.injOn.leftInvOn_invFunOn (hτmem z hz).1).symm
  -- first to the displaced point, then back along the second displacement
  let fK : C(K.space, M) := ⟨K.space.domRestrict f,
    continuousOn_iff_continuous_domRestrict.1 hf.continuousOn⟩
  let gK : C(K.space, M) := ⟨K.space.domRestrict (g ∘ τ), continuousOn_iff_continuous_domRestrict.1
    (hg.continuousOn.comp (hK₁ ▸ hτ').1 fun z hz => (hτmem z hz).1)⟩
  have hfS : ∀ z : K.space, fK z ∈ S := fun z => hfs ▸ mem_image_of_mem f z.2
  have hgS : ∀ z : K.space, gK z ∈ S := fun z => hgs ▸ mem_image_of_mem g (hτmem z z.2).1
  let P : C(K.space, M) → Prop := fun h => ∀ z, h z ∈ S ∧ (f z ∈ Aᶜ → h z = f z)
  have h₁ : ((Φ : C(M, M)).comp fK).HomotopicWith fK P :=
    ⟨⟨(F₁.toHomotopy.compContinuousMap fK).cast rfl (ContinuousMap.id_comp fK),
      fun t z => ⟨hfix (F₁.prop' t) (hfS z), fun h => (F₁.prop' t).1 _ h⟩⟩⟩
  have h₂ : ((Γ : C(M, M)).comp gK).HomotopicWith gK P :=
    ⟨⟨(F₂.toHomotopy.compContinuousMap gK).cast rfl (ContinuousMap.id_comp gK),
      fun t z => ⟨hfix (F₂.prop' t) (hgS z), fun h => ((F₂.prop' t).1 _
        (show gK z ∈ Aᶜ by rw [show gK z = f z from hW z z.2 h]; exact h)).trans (hW z z.2 h)⟩⟩⟩
  have hkey : (Φ : C(M, M)).comp fK = (Γ : C(M, M)).comp gK :=
    ContinuousMap.ext fun z => (hτmem z z.2).2.symm
  obtain ⟨G⟩ := h₁.symm.trans (hkey ▸ h₂)
  let H : unitInterval × E → M := fun x =>
    if hx : x.2 ∈ K.space then G (x.1, ⟨x.2, hx⟩) else f x.2
  have hHG : ∀ (t : unitInterval) (z : E) (hz : z ∈ K.space), H (t, z) = G (t, ⟨z, hz⟩) :=
    fun t z hz => dif_pos hz
  refine ⟨H, ?_, fun x hx => ?_, fun z hz => ⟨?_, ?_⟩, fun t z hz hzA => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (G.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x => x.2.2))).congr fun x => ?_
    exact (hHG _ _ x.2.2).symm
  · rw [hHG x.1 x.2 hx.2]
    exact (G.prop x.1 ⟨x.2, hx.2⟩).1
  · rw [hHG _ _ hz]
    exact G.apply_zero _
  · rw [hHG _ _ hz]
    exact G.apply_one _
  · rw [hHG _ _ hz]
    exact (G.prop t ⟨z, hz⟩).2 hzA

section InteriorChart

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [ChartedSpace H M]

/-- In a manifold of class `C¹` the interior parts of the extended charts have strictly
differentiable changes. -/
theorem isC1Atlas_interiorExtChart [IsManifold I 1 M] :
    IsC1Atlas (range (interiorExtChart I : M → OpenPartialHomeomorph M F)) := by
  have hchange : ∀ p q : M, ∀ r ∈ (interiorExtChart I p).source,
      r ∈ (interiorExtChart I q).source →
      ∃ B : F →L[ℝ] F,
        HasStrictFDerivAt (extChartAt I q ∘ (extChartAt I p).symm) B (extChartAt I p r) := by
    intro p q r hp hq
    have hy : extChartAt I p r ∈ ((extChartAt I p).symm ≫ extChartAt I q).source := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨(extChartAt I p).map_source hp.1, ?_⟩
      rw [mem_preimage, (extChartAt I p).left_inv hp.1]
      exact hq.1
    have h := contDiffWithinAt_ext_coord_change (n := 1) q p hy
    exact ⟨_, (h.contDiffAt (mem_interior_iff_mem_nhds.1 hp.2)).hasStrictFDerivAt one_ne_zero⟩
  constructor
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ r hp hq
  obtain ⟨B, hB⟩ := hchange p q r hp hq
  obtain ⟨B', hB'⟩ := hchange q p r hq hp
  refine ⟨B, hB, fun v w hvw => ?_⟩
  -- the reverse change inverts the differential
  have hval : (extChartAt I q ∘ (extChartAt I p).symm) (extChartAt I p r) = extChartAt I q r := by
    rw [comp_apply, (extChartAt I p).left_inv hp.1]
  have hcomp := (hval.symm ▸ hB').comp _ hB
  have hid : HasFDerivAt id (B'.comp B) (extChartAt I p r) := by
    refine hcomp.hasFDerivAt.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 (extChartAt I p r), y ∈ (interiorExtChart I p).target ∧
        (interiorExtChart I p).symm y ∈ (interiorExtChart I q).source :=
      inter_mem ((interiorExtChart I p).open_target.mem_nhds ((interiorExtChart I p).map_source hp))
        (((interiorExtChart I p).symm.continuousAt
          ((interiorExtChart I p).map_source hp)).preimage_mem_nhds
          ((interiorExtChart I q).open_source.mem_nhds
            (by
              rw [(interiorExtChart I p).left_inv hp]
              exact hq)))
    filter_upwards [hev] with y hy
    have h1 : (extChartAt I p).symm y ∈ (extChartAt I q).source := hy.2.1
    simp only [id_eq, comp_apply, (extChartAt I q).left_inv h1, (extChartAt I p).right_inv hy.1.1]
  have h := congrArg (fun L : F →L[ℝ] F => L v - L w) (hid.unique (hasFDerivAt_id _))
  simp only [ContinuousLinearMap.coe_comp, comp_apply, hvw, sub_self,
    ContinuousLinearMap.coe_id', id_eq] at h
  exact sub_eq_zero.1 h.symm

/-- The points in the interior part of an extended chart are interior points. -/
theorem isInteriorPoint_of_mem_source_interiorExtChart [IsManifold I 1 M] {p q : M}
    (hp : p ∈ (interiorExtChart I q).source) : I.IsInteriorPoint p :=
  (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H q)
    (extChartAt_source I q ▸ hp.1)).2 (interior_maximal inter_subset_left
      (isOpen_extChartAt_target_inter q) ⟨(extChartAt I q).map_source hp.1, hp.2⟩)

end InteriorChart

end Canon

namespace TriangulationB

open Canon AbstractSimplicialComplex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ F] in
/-- A triangulation of class `C¹` is a complex of class `C¹` in the interior charts, on the unit
vectors. -/
theorem IsOfClass.exists_isC1Complex {T : TriangulationB M} (hT : T.IsOfClass I 1) [Nonempty M] :
    ∃ (K : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ))
      (f : (Fin T.numVertices → ℝ) → M),
      K.faces = Finset.map unitVertex '' T.faces ∧ K.space = T.complex.stdRealization ∧
        (∀ y : T.complex.stdRealization, f y = T.toHomeomorph y) ∧
        IsC1Complex (range (interiorExtChart I : M → OpenPartialHomeomorph M F)) K f ∧
        f '' K.space = univ := by
  classical
  let T' : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  let f : (Fin T.numVertices → ℝ) → M := fun y =>
    if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩ else Classical.arbitrary M
  have hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y := fun y => dif_pos y.2
  have hsp : T'.geometricComplex.space = T.complex.stdRealization := T'.space_geometricComplex
  refine ⟨T'.geometricComplex, f, rfl, hsp, hf, ⟨T'.finite_faces_geometricComplex, ?_, ?_, ?_⟩, ?_⟩
  · rw [hsp]
    intro a ha b hb hab
    rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩] at hab
    exact congrArg Subtype.val (T.toHomeomorph.injective hab)
  · rw [hsp, continuousOn_iff_continuous_domRestrict]
    exact T.toHomeomorph.continuous.congr fun y => (hf y).symm
  · rintro _ ⟨q, rfl⟩ _ ⟨s, hs, rfl⟩ x hx hxs
    rw [convexHull_map_unitVertex] at hx ⊢
    have hs' : s ∈ T.complex.faces := hs
    have hsR : closedFace s ⊆ T.complex.stdRealization := fun y hy => mem_iUnion₂.2 ⟨s, hs', hy⟩
    obtain ⟨g, hg, hsm, hinj⟩ := hT.2 s hs'
    have hgf : ∀ y ∈ closedFace s, g y = f y := fun y hy =>
      (hg ⟨y, hsR hy⟩ hy).trans (hf ⟨y, hsR hy⟩).symm
    have hgx : g x ∈ (chartAt H q).source := by
      rw [hgf x hx, ← extChartAt_source I]
      exact hxs.1
    have hcv : Convex ℝ (closedSimplex s) := by
      rw [← convexHull_map_unitVertex]
      exact convex_convexHull ℝ _
    have hcd : ContDiffWithinAt ℝ 1 (fun y => extChartAt I q (g y)) (closedSimplex s) x :=
      contMDiffWithinAt_iff_contDiffWithinAt.1
        ((contMDiffAt_extChartAt' hgx).comp_contMDiffWithinAt x (hsm x hx))
    obtain ⟨A, hA, hAd⟩ := StrictWithin.of_contDiffWithinAt hcv hx hcd
    refine ⟨A, hA.congr_of_eqOn self_mem_nhdsWithin fun y hy => by
      simp only [← hgf y hy]; rfl, fun w hw h0 => ?_⟩
    have hne : (s.map unitVertex).Nonempty := (T.nonempty_of_mem s hs').map
    obtain ⟨c, a, b, ha, hb, rfl⟩ := exists_smul_sub_of_mem_vectorSpan hne hw
    rw [convexHull_map_unitVertex] at ha hb
    -- the differential of the triangulation composed with that of the chart
    have hg' := ((hsm x hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    have hφ : HasMFDerivAt I 𝓘(ℝ, F) (extChartAt I q) (g x)
        (mfderiv I 𝓘(ℝ, F) (extChartAt I q) (g x)) :=
      (mdifferentiableAt_extChartAt hgx).hasMFDerivAt
    have hcomp := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (hφ.comp_hasMFDerivWithinAt x hg')
    have hagree := hAd.unique_on hcomp
    have ha' := hagree (mem_tangentConeAt_of_segment_subset (hcv.segment_subset hx ha))
    have hb' := hagree (mem_tangentConeAt_of_segment_subset (hcv.segment_subset hx hb))
    obtain ⟨D, hD⟩ : ∃ D : (Fin T.numVertices → ℝ) →L[ℝ] F,
        D = (mfderiv I 𝓘(ℝ, F) (extChartAt I q) (g x)).comp
          (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) x) := ⟨_, rfl⟩
    have ha'' : A (a - x) = D (a - x) := hD ▸ ha'
    have hb'' : A (b - x) = D (b - x) := hD ▸ hb'
    have hA' : D (c • (a - b)) = 0 := by
      rw [← sub_sub_sub_cancel_right a b x] at h0 ⊢
      rw [map_smul, map_sub] at h0 ⊢
      rw [← ha'', ← hb'']
      exact h0
    rw [hD] at hA'
    have hI : Injective (mfderiv I 𝓘(ℝ, F) (extChartAt I q) (g x)) :=
      (isInvertible_mfderiv_extChartAt (by rw [extChartAt_source]; exact hgx)).injective
    refine hinj x hx _ hg' (c • (a - b)) (fun i hi => ?_) ?_
      (hI (hA'.trans (map_zero (mfderiv I 𝓘(ℝ, F) (extChartAt I q) (g x))).symm))
    · simp [ha.2 i hi, hb.2 i hi]
    · have ha1 : ∑ i, a i = 1 := ha.1.2
      have hb1 : ∑ i, b i = 1 := hb.1.2
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib, show ∑ i, a i = 1 from ha1, show ∑ i, b i = 1 from hb1]
      ring
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective p
    exact ⟨y, hsp.symm ▸ y.2, hf y⟩

/-- **Uniqueness of triangulations of class `C¹` relative to the boundary.** If the change between
two triangulations of class `C¹` of a compact manifold is piecewise affine over an open set
containing the boundary, their complexes are piecewise-linearly homeomorphic, by a map under which
the homeomorphism of the first triangulation is homotopic to that of the second, no point over a
neighbourhood of the boundary moving. -/
theorem IsOfClass.exists_plHomeomorph_rel [T2Space M] [CompactSpace M] {T T' : TriangulationB M}
    (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I 1) {U : Set M} (hU : IsOpen U)
    (hbd : I.boundary M ⊆ U) {τ₀ : (Fin T.numVertices → ℝ) → Fin T'.numVertices → ℝ}
    (hτ₀ : IsPiecewiseAffineOn τ₀ (Subtype.val '' (T.toHomeomorph ⁻¹' U)))
    (heq : ∀ y, T.toHomeomorph y ∈ U → τ₀ y = T'.toHomeomorph.symm (T.toHomeomorph y)) :
    ∃ (h : Canon.PLHomeomorph T.complex T'.complex)
      (c : C(T.complex.stdRealization, T'.complex.stdRealization)),
      (∀ y, (c y : Fin T'.numVertices → ℝ) = h.toFun y) ∧
        ∃ V : Set M, IsOpen V ∧ I.boundary M ⊆ V ∧
          ContinuousMap.HomotopicRel (T.toHomeomorph : C(T.complex.stdRealization, M))
            ((T'.toHomeomorph : C(T'.complex.stdRealization, M)).comp c)
            (T.toHomeomorph ⁻¹' V) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hE : IsEmpty T.complex.stdRealization := T.toHomeomorph.toEquiv.isEmpty
    have hE' : IsEmpty T'.complex.stdRealization := T'.toHomeomorph.toEquiv.isEmpty
    have he : geometricRealization T.complex = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hE.false ⟨y, hy⟩
    have he' : geometricRealization T'.complex = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hE'.false ⟨y, hy⟩
    refine ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      mapsTo := fun y hy => absurd hy (he ▸ notMem_empty y)
      mapsTo_inv := fun y hy => absurd hy (he' ▸ notMem_empty y)
      leftInvOn := fun y hy => absurd hy (he ▸ notMem_empty y)
      rightInvOn := fun y hy => absurd hy (he' ▸ notMem_empty y)
      isPiecewiseAffineOn := ⟨continuousOn_const, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
      isPiecewiseAffineOn_inv :=
        ⟨continuousOn_const, fun y hy => absurd hy (he' ▸ notMem_empty y)⟩ },
      ⟨fun y => isEmptyElim y, continuous_of_discreteTopology⟩, fun y => isEmptyElim y,
      univ, isOpen_univ, subset_univ _, ?_⟩
    rw [show (T.toHomeomorph : C(T.complex.stdRealization, M)) =
      (T'.toHomeomorph : C(T'.complex.stdRealization, M)).comp
        ⟨fun y => isEmptyElim y, continuous_of_discreteTopology⟩ from
      ContinuousMap.ext fun y => isEmptyElim y]
    exact ContinuousMap.HomotopicRel.refl _
  classical
  obtain ⟨K, f, -, hK, hfT, hf, hfs⟩ := hT.exists_isC1Complex
  obtain ⟨L, g, -, hL, hgT, hg, hgs⟩ := hT'.exists_isC1Complex
  have hKT : K.space = geometricRealization T.complex := hK
  have hLT : L.space = geometricRealization T'.complex := hL
  have hdom : K.space ∩ f ⁻¹' U = Subtype.val '' (T.toHomeomorph ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨hz, hzU⟩
      exact ⟨⟨z, hK.subset hz⟩, by rwa [mem_preimage, ← hfT], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hK.symm.subset y.2, by rwa [mem_preimage, hfT]⟩
  have hcompat : IsCompatibleOn K f L g U := by
    rw [IsCompatibleOn, hdom]
    refine hτ₀.congr fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := hz
    have hyg : f y ∈ g '' L.space := hgs ▸ mem_univ _
    refine hg.injOn (invFunOn_mem hyg) ?_ ?_
    · rw [heq y hy]
      exact hL.symm.subset (Subtype.prop _)
    · rw [invFunOn_eq hyg, heq y hy, hgT, Homeomorph.apply_symm_apply, hfT]
  have hcover : ∀ p ∉ U, p ∈ ⋃ φ ∈ range (interiorExtChart I : M → OpenPartialHomeomorph M F),
      φ.source := fun p hp =>
    mem_iUnion₂.2 ⟨_, mem_range_self p, mem_extChartAt_source p,
      (I.isInteriorPoint_or_isBoundaryPoint p).resolve_right fun h => hp (hbd h)⟩
  obtain ⟨τ, τi, V, hτ, hτi, hmaps, hmaps', hleft, hright, hV, hVsub, -, Hf, hHc, -, hH01, hHV⟩ :=
    hf.exists_piecewiseAffine_rel (isC1Atlas_interiorExtChart I) hg hfs hgs hU hcompat
      fun p hp => by_contra fun h => hp.2 ⟨by simp, hcover p h⟩
  let h : Canon.PLHomeomorph T.complex T'.complex :=
    { toFun := τ
      invFun := τi
      mapsTo := hKT ▸ hLT ▸ hmaps
      mapsTo_inv := hKT ▸ hLT ▸ hmaps'
      leftInvOn := hKT ▸ hleft
      rightInvOn := hLT ▸ hright
      isPiecewiseAffineOn := hKT ▸ hτ
      isPiecewiseAffineOn_inv := hLT ▸ hτi }
  let c : C(T.complex.stdRealization, T'.complex.stdRealization) :=
    ⟨fun y => ⟨τ y, h.mapsTo y.2⟩, Continuous.subtype_mk
      (h.isPiecewiseAffineOn.1.comp_continuous continuous_subtype_val fun y => y.2) _⟩
  refine ⟨h, c, fun y => rfl, V, hV, fun p hp => hVsub fun h => ?_,
    ⟨⟨⟨⟨fun x => Hf (x.1, x.2), hHc.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun x => ⟨mem_univ _, hK.symm.subset x.2.2⟩⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩⟩
  · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_iUnion₂.1 h.2
    exact (I.disjoint_interior_boundary (M := M)).notMem_of_mem_left
      (isInteriorPoint_of_mem_source_interiorExtChart I hq) hp
  · exact (hH01 y (hK.symm.subset y.2)).1.trans (hfT y)
  · exact (hH01 y (hK.symm.subset y.2)).2.trans (hgT (c y))
  · exact (hHV t y (hK.symm.subset y.2) (by rwa [hfT])).trans (hfT y)

/-- **Uniqueness of triangulations of class `C¹`.** The complexes of two triangulations of class
`C¹` of a compact manifold without boundary are piecewise-linearly homeomorphic, by a map under
which the homeomorphism of the first triangulation is homotopic to that of the second. -/
theorem IsOfClass.exists_plHomeomorph [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    {T T' : TriangulationB M} (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I 1) :
    ∃ (h : Canon.PLHomeomorph T.complex T'.complex)
      (c : C(T.complex.stdRealization, T'.complex.stdRealization)),
      (∀ y, (c y : Fin T'.numVertices → ℝ) = h.toFun y) ∧
        ContinuousMap.Homotopic (T.toHomeomorph : C(T.complex.stdRealization, M))
          ((T'.toHomeomorph : C(T'.complex.stdRealization, M)).comp c) := by
  obtain ⟨h, c, hc, V, -, -, hH⟩ := hT.exists_plHomeomorph_rel hT' isOpen_empty
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) (τ₀ := 0)
    ⟨continuousOn_const, fun y hy => by simp at hy⟩ fun y hy => absurd hy (notMem_empty _)
  exact ⟨h, c, hc, hH.homotopic⟩

end TriangulationB
