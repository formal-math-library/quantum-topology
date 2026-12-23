/-
The skein module of link diagrams on a surface is the skein module of framed links.
-/
import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.Checks.SurfaceCurves.TrivialCurves
import Canon.Lemmas.Export.Skein.FramingDeformation
import Canon.Lemmas.Export.Skein.StateSumValue
import Canon.Lemmas.Skein.Fibred.SectionedBasis
import Canon.Manifold.IBundle

/-!
# Link diagrams and framed links have the same skein module

The interval bundles over a surface `F` whose total space `M` is oriented, `F × [0, 1]` among them,
have a Kauffman bracket skein module with two descriptions: by the framed links of `M`
(`Skein.SkeinModule`) and by the link diagrams on `F`, up to isotopy, divided by the
Kauffman relation and the removal of trivial loops (`Skein.DiagramSkeinModule`).  This file shows
that they agree: a framed link whose framing makes `h` half twists against the surface goes to
the class of its diagram times `(-A³)^(h/2)`, so a link with the framing of the surface goes to
the class of its diagram.

## Main statements

* `Checks.isMulticurveOf_isContractibleCurve_iff`: a diagram without crossings has no contractible
  components exactly when it is a smooth multicurve.
* `Checks.exists_basis_diagramSkeinModule`: the basis of smooth multicurves.
* `Checks.exists_isLinkDiagramOver_isFramingHalfTwists`: links with a regular projection have a
  diagram and a number of half twists.
* `Checks.existsUnique_linearEquiv_diagramSkeinModule_of_isSectioned`: the isomorphism of the two
  skein modules, with `Checks.existsUnique_linearEquiv_diagramSkeinModule` for interval bundles.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks

open Skein Skein.Fibred Skein.SurfaceDiagram Surface Export

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A link diagram without crossings on a surface without marked points has no contractible
components exactly when its curves form a smooth multicurve. -/
theorem isMulticurveOf_isContractibleCurve_iff {D : SurfaceDiagram (∅ : Set F)}
    (h0 : D.crossings = ∅) :
    IsMulticurveOf IsContractibleCurve D ↔ IsSmoothMulticurve D.carrier := by
  have key : IsMulticurveOf IsContractibleCurve D ↔ IsMulticurveOf IsTrivialLoop D := by
    refine and_congr_right fun _ => forall₂_congr fun q hq => not_congr ?_
    have hs := isSmoothSimpleClosedCurve_connectedComponentIn h0 hq
    rw [← boundsSmoothDisk_iff_isContractibleCurve hs]
    exact ⟨Or.inl, fun h => h.resolve_right (not_not.2 hs)⟩
  rw [key]
  exact ⟨isSmoothMulticurve_carrier, isMulticurveOf_of_isSmoothMulticurve h0⟩

/-- The isotopy classes of smooth multicurves index a basis of the skein module of link diagrams
on a surface without marked points. -/
theorem exists_basis_diagramSkeinModule (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (DiagramSkeinModule R A (∅ : Set F)),
      ∀ (D : SurfaceDiagram (∅ : Set F)) (hC : IsSmoothMulticurve D.carrier), D.crossings = ∅ →
        b (SmoothMulticurveClass.mk D.carrier hC) = DiagramSkeinModule.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_loopSkein (R := R) (A := A) (B := (∅ : Set F))
    (Set.empty_subset _) isotopyInvariant_isContractibleCurve
    (fun D hD => SmoothMulticurveClass.mk D.carrier
      ((isMulticurveOf_isContractibleCurve_iff hD.1).1 hD))
    (fun D D' hD hD' => by
      rw [isotopic_iff_smoothIsotopic hD.1 hD'.1]
      exact SmoothMulticurveClass.mk_eq_mk_iff _ _)
    (fun c => by
      obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
      obtain ⟨D, hDC, h0⟩ := exists_carrier_eq_of_isSmoothMulticurve hC
      subst hDC
      exact ⟨D, (isMulticurveOf_isContractibleCurve_iff h0).2 hC, rfl⟩)
  exact ⟨b, fun D hC h0 => hb D ((isMulticurveOf_isContractibleCurve_iff h0).2 hC)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p : M → F}

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
private theorem isVerticalChart_iff {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} : IsVerticalChart o p e ψ ↔ IsFibreChart o p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.target_eq, h.contMDiff, h.preserves, h.injective, h.isInteriorPoint, h.proj,
      h.mem_range⟩⟩

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
private theorem isVerticallyFibred_iff : IsVerticallyFibred o p ↔ IsSmoothlyFibred o p := by
  simp only [IsVerticallyFibred, IsSmoothlyFibred, IsFibred, isVerticalChart_iff]

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
private theorem hasRegularShadows_iff {n : ℕ} {c : Fin n → ℝ → M} :
    HasRegularShadows o p c ↔ IsRegularOver o p c Set.univ := by
  simp only [HasRegularShadows, IsRegularOver, isVerticalChart_iff, Set.mem_univ, true_implies]

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
private theorem isVerticalPoint_iff {n : ℕ} {g : Fin n → ℝ × ℝ → M} {i : Fin n} {s : ℝ} :
    IsVerticalPoint o p g i s ↔ IsVerticalAt o p g i s := by
  simp only [IsVerticalPoint, IsVerticalAt, isVerticalChart_iff]

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A framing of a copy of a smooth multicurve in the zero section has a regular projection. -/
theorem exists_isRegularProjection_of_isFramingOf {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s)
    (hfib : IsFibred o p) {C : Set F} {L : FramedLink I M} (hL : L.IsFramingOf (s '' C)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsRegularProjection o p L b := by
  obtain ⟨-, -, n, b, hb, hLb, hK⟩ := hL
  have hcs : ∀ i t, b i (t, 0) = s (p (b i (t, 0))) := fun i t =>
    (eq_section_proj_of_mem_image hps (hK ▸ ⟨i, t, rfl⟩ : b i (t, 0) ∈ s '' C)).1
  exact ⟨n, b, isVerticallyFibred_iff.2 (isSmoothlyFibred_of_isSectioned hfib hps), hb, hLb,
    hasRegularShadows_iff.2 (isRegularOver_of_zeroSection hps o
      (isCoreSystem_of_isBandFamily hb) hcs).1⟩

variable [T2Space M]

/-- A framed link with a regular projection has a diagram, and its framing makes a number of half
twists against the surface. -/
theorem exists_isLinkDiagramOver_isFramingHalfTwists {L : FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (h : IsRegularProjection o p L b) :
    ∃ (D : SurfaceDiagram (∅ : Set F)) (k : ℤ),
      IsLinkDiagramOver o p (fun i t => b i (t, 0)) D ∧ IsFramingHalfTwists o p b k := by
  obtain ⟨hp', hb, -, hreg'⟩ := h
  have hp := isVerticallyFibred_iff.1 hp'
  have hreg := hasRegularShadows_iff.1 hreg'
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp (isCoreSystem_of_isBandFamily hb) hreg
  obtain ⟨G, hG, hG0, hg, hcore⟩ := exists_isGermFamily_isRegularGerm hp.1 hb.isBandGerm hreg
  obtain ⟨k, V, σ, hV, hσ, hk⟩ := hg.exists_isHalfTwistNumber hp
  refine ⟨D, k, ⟨hp', isCoreSystem_of_isBandFamily hb, hreg', hD.1,
    fun e ψ he => hD.2 e ψ (isVerticalChart_iff.1 he)⟩, hp', G,
    isFramingDeformation_of_isGermFamily hG, hG0, fun u _ => hcore u, hreg',
    fun e ψ he => hg.2.2 e ψ (isVerticalChart_iff.1 he), V, σ, fun x => ?_,
    fun x hx e ψ he => hσ x hx e ψ (isVerticalChart_iff.1 he), hk⟩
  rw [isVerticalPoint_iff]
  exact hV x

/-- The value of a framed link in the module of link diagrams is the class of its diagram times
the power of `-A³` given by the half twists of its framing. -/
theorem isLinkValue_of_isLinkDiagramOver {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}
    (hT : ∀ C, BoundsSmoothDisk C → T C) {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (h : IsRegularProjection o p L b) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsLinkDiagramOver o p (fun i t => b i (t, 0)) D) {k : ℤ}
    (hk : IsFramingHalfTwists o p b k) :
    IsLinkValue R A T o p L ((((-(A ^ 3)) ^ (k / 2) : Rˣ) : R) • LoopSkein.mk T R A D) := by
  obtain ⟨hp', hb, hL, hreg'⟩ := h
  obtain ⟨-, -, -, hcar, hmark⟩ := hD
  obtain ⟨-, G, hG', rfl, hcore, -, hsimple, V, σ, hV, hσ, hsum⟩ := hk
  have hG := hG'.isGermFamily hb.2.1
  have hfun : (fun i u => G 1 i (u, 0)) = fun i u => G 0 i (u, 0) :=
    funext fun i => funext fun u => hcore 1 (Set.right_mem_Icc.2 zero_le_one) i u
  have hg : IsRegularGerm o p (G 1) :=
    ⟨hG.2 1 (Set.right_mem_Icc.2 zero_le_one), hfun.symm ▸ hasRegularShadows_iff.1 hreg',
      fun e ψ he => hsimple e ψ (isVerticalChart_iff.2 he)⟩
  refine Reaches.isLinkValue (isVerticallyFibred_iff.1 hp') hT ⟨G, hG, hb, hL, rfl⟩ hg
    ⟨D, k, ?_, ⟨V, σ, fun x => ?_, fun x hx e ψ he => hσ x hx e ψ (isVerticalChart_iff.2 he),
      hsum⟩, rfl⟩
  · rw [hfun]
    exact ⟨hcar, fun e ψ he => hmark e ψ (isVerticalChart_iff.2 he)⟩
  · rw [← isVerticalPoint_iff]
    exact hV x

/-- **Link diagrams and framed links have the same skein module.**  Let the oriented
three-manifold `M` be smoothly fibred over the surface `F` with a section, as the thickened
surface `F × ℝ` and every interval bundle are.  There is exactly one isomorphism from the
Kauffman bracket skein module of `M`, spanned by framed links, to the skein module of the link
diagrams on `F` which sends every framed link with a regular projection to the class of its
diagram times `(-A³)^(k/2)`, where `k` is the number of half twists of its framing against the
surface. -/
theorem existsUnique_linearEquiv_diagramSkeinModule_of_isSectioned
    (hE : Module.finrank ℝ E = 3) {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I M) (hfib : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! e : SkeinModule o R A ≃ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      ∀ (L : FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M) (D : SurfaceDiagram (∅ : Set F))
        (k : ℤ), IsRegularProjection o p L b → IsLinkDiagramOver o p (fun i t => b i (t, 0)) D →
        IsFramingHalfTwists o p b k →
          e (SkeinModule.mk o R A L) =
            (((-(A ^ 3)) ^ (k / 2) : Rˣ) : R) • DiagramSkeinModule.mk R A D := by
  have hp := isSmoothlyFibred_of_isSectioned hfib hps
  have hT : ∀ C : Set F, BoundsSmoothDisk C → IsContractibleCurve C :=
    fun _ h => h.isContractibleCurve
  obtain ⟨Φ, hval, hΦ⟩ := exists_linearMap_shadow hp R A hT
  let Ψ : SkeinModule o R A →ₗ[R] DiagramSkeinModule R A (∅ : Set F) := Φ
  -- bases on the two sides
  obtain ⟨b₀, hb₀⟩ := exists_basis_diagramSkeinModule (F := F) R A
  have hex : ∀ c : SmoothMulticurveClass F, ∃ L : FramedLink I M, ∃ C ∈ c,
      L.IsFramingOf (s '' C) := fun c => by
    obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
    obtain ⟨L, hL⟩ := exists_framedLink_isFramingOf (I := I) hE hps hC
    exact ⟨L, C, ⟨hC, rfl⟩, hL⟩
  choose L hL using hex
  obtain ⟨b₁, hb₁⟩ := exists_basis_mk_of_isSectioned hE hps o hfib R A hL
  -- the diagram map sends one basis to unit multiples of the other
  have hu : ∀ c, ∃ u : Rˣ, Ψ (b₁ c) = u • b₀ c := fun c => by
    obtain ⟨C, ⟨hC, rfl⟩, hfr⟩ := hL c
    obtain ⟨D, k, rfl, hD0, hk⟩ := exists_surfaceDiagram_of_isSectioned hps o hfib hΦ hfr
    refine ⟨(-(A ^ 3)) ^ k, ?_⟩
    rw [hb₁, hb₀ D hC hD0]
    exact hk
  choose u hu using hu
  let e : SkeinModule o R A ≃ₗ[R] DiagramSkeinModule R A (∅ : Set F) :=
    b₁.equiv (b₀.unitsSMul u) (Equiv.refl _)
  have he : ∀ x, e x = Ψ x := LinearMap.congr_fun (b₁.ext (f₁ := e.toLinearMap) fun c => by
    rw [hu, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
    rfl)
  refine ⟨e, fun L n b D k h hD hk => ?_, fun e' he' => b₁.ext' fun c => ?_⟩
  · rw [he]
    exact (hval L).unique hp hT (isLinkValue_of_isLinkDiagramOver hT h hD hk)
  · obtain ⟨C, -, hfr⟩ := hL c
    obtain ⟨n, b, h⟩ := exists_isRegularProjection_of_isFramingOf (o := o) hps hfib hfr
    obtain ⟨D, k, hD, hk⟩ := exists_isLinkDiagramOver_isFramingHalfTwists h
    rw [hb₁, he' _ n b D k h hD hk, he]
    exact (isLinkValue_of_isLinkDiagramOver hT h hD hk).unique hp hT (hval (L c))

/-- **Link diagrams and framed links have the same skein module**, for an interval bundle `M` over
the surface `F`.  A link with the framing of the surface goes to the class of its diagram. -/
theorem existsUnique_linearEquiv_diagramSkeinModule (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! e : SkeinModule o R A ≃ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      ∀ (L : FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M) (D : SurfaceDiagram (∅ : Set F))
        (k : ℤ), IsRegularProjection o p L b → IsLinkDiagramOver o p (fun i t => b i (t, 0)) D →
        IsFramingHalfTwists o p b k →
          e (SkeinModule.mk o R A L) =
            (((-(A ^ 3)) ^ (k / 2) : Rˣ) : R) • DiagramSkeinModule.mk R A D :=
  existsUnique_linearEquiv_diagramSkeinModule_of_isSectioned hE hps.isSectioned o
    (isFibred_of_isIBundleWithZeroSection hE (by simp) hps o) R A

end Checks
