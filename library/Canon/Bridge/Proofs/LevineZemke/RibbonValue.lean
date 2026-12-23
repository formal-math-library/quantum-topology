/-
The maps of a ribbon saddle and of its reverse do not compose to a torsion map.
-/
import Canon.Bridge.Proofs.LevineZemke.Concordance
import Canon.Bridge.Proofs.LevineZemke.GaussianChains
import Canon.Knot.BallSurface.Proofs.Khovanov.ChainTransfer
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalSteps

/-!
# Ribbon cobordisms of Euler characteristic minus one act nonzero

A cobordism without local maxima, each component of which meets the bottom, of Euler
characteristic `-1`, followed by its reverse acts on Khovanov homology, up to sign, as a
combination of the dots on the components of the lower link with coefficients not all zero.  So the
maps of movies that present the two compose to a map that is not torsion.  No sign matters here, so
the formal values of Bar-Natan's theory suffice.

## Main results

* `TopologicalFour.BallSurfaces.exists_smul_homologyMap_ne_zero_of_range`: from one cycle;
* `TopologicalFour.BallSurfaces.exists_smul_homologyMap_ne_zero_of_ribbon`: for such cobordisms.
-/

noncomputable section

open CategoryTheory
open scoped Manifold
open BarNatan (OrientedTangleDiagram Movie toKob khovanovBracket khovanovTQFT GradedModuleCatB
  tqftComplex)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (Chains formalChains formalChains_comm khovanovDifferential componentAction
  componentPoint signedDot heightChains heightPart isPlanar_diagram)
open ClarkMorrisonWalker (gaussianChain realChain)

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

/-- A cycle has a class whose image under a chain map is killed by a number only if that multiple of
the image of the cycle is a boundary. -/
theorem exists_class_of_d_eq_zero {K L : CochainComplex (ModuleCat.{0} ℤ) ℤ} (g : K ⟶ L) {q r : ℤ}
    (hq : q + 1 = r) {y : K.X r} (hy : K.d r (r + 1) y = 0) : ∃ x, ∀ n : ℤ,
      n • HomologicalComplex.homologyMap g r x = 0 → ∃ w, L.d q r w = n • g.f r y := by
  obtain rfl : q = r - 1 := by omega
  obtain ⟨c, rfl⟩ := ClarkMorrisonWalker.exists_iCycles_eq hy
  refine ⟨K.homologyπ r c, fun n h => ?_⟩
  obtain ⟨w, hw⟩ := (ClarkMorrisonWalker.homologyπ_eq_zero_iff
    (n • HomologicalComplex.cyclesMap g r c)).1 ((map_zsmul _ _ _).trans
      ((congrArg (n • ·) (congr($(HomologicalComplex.homologyπ_naturality g r).hom c)).symm).trans h))
  exact ⟨w, hw.trans ((map_zsmul _ _ _).trans
    (congrArg (n • ·) (congr($(HomologicalComplex.cyclesMap_i g r).hom c))))⟩

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {S : Knot.LinkCobordism F.link G.link}
  {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
  {φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
  {φ' : drawnBracket G.drawnDiagram ⟶ drawnBracket F.drawnDiagram}

/-- **The maps of two movies do not compose to a torsion map** if the formal values of their
cobordisms send a cycle to a chain no multiple of which is a boundary. -/
theorem exists_smul_homologyMap_ne_zero_of_range {T : Knot.LinkCobordism G.link F.link}
    {m : Movie X Y} {m' : Movie Y X} (hm : m.toKnot.Represents F J G S)
    (hm' : m'.toKnot.Represents G J' F T)
    (hφ : S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ))
    (hφ' : T.toSlab.IsFormalValue G.toDrawing F.toDrawing ((toKobUpToSign ℤ).map φ'))
    {r : ℤ} {z : Chains ℤ F.drawnDiagram.diagram} (hz : z ∈ heightChains ℤ _ r)
    (hd : khovanovDifferential ℤ _ z = 0)
    (hne : ∀ n : ℤ, n ≠ 0 → n • formalChains ℤ φ' (formalChains ℤ φ z) ∉
      LinearMap.range (khovanovDifferential ℤ F.drawnDiagram.diagram)) :
    ∃ x, ∀ n : ℤ, n ≠ 0 →
      n • m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so r
        (m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so r x) ≠ 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  obtain ⟨e, he, he'⟩ := exists_iso_twistedIso X F so
  obtain ⟨ε, hε, hε'⟩ := exists_iso_twistedIso Y G so
  obtain ⟨σ, hσ⟩ := exists_sign_codeChains_map hm hφ he hε'
  obtain ⟨σ', hσ'⟩ := exists_sign_codeChains_map hm' hφ' hε he'
  obtain ⟨a, rfl⟩ := exists_codeChains_eq (e := e) hz
  rw [khovanovDifferential_codeChains, ← map_zero (codeChains e (q + 1 + 1))] at hd
  have ha := codeChains_injective _ hd
  let K := tqftComplex ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)))
  let L := tqftComplex ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y)))
  let f : K ⟶ L := (chainSum.mapHomologicalComplex (ComplexShape.up ℤ)).map (m.map so).hom
  let f' : L ⟶ K := (chainSum.mapHomologicalComplex (ComplexShape.up ℤ)).map (m'.map so).hom
  obtain ⟨x, hx⟩ := exists_class_of_d_eq_zero (f ≫ f') rfl ha
  refine ⟨x, fun n hn h0 => hne n hn ?_⟩
  obtain ⟨w, hw⟩ := hx n
    ((congrArg (n • ·) congr($(HomologicalComplex.homologyMap_comp f f' (q + 1)).hom x)).trans h0)
  -- the two formal values in turn
  obtain ⟨u, hu⟩ := hσ (q + 1) a ha
  have h₁ := hσ' (q + 1) (f.f (q + 1) a) ((congr($(f.comm (q + 1) (q + 1 + 1)).hom a)).trans
    ((congrArg (f.f (q + 1 + 1)) ha).trans (map_zero _)))
  have h₂ : formalChains ℤ φ' (codeChains ε (q + 1) (f.f (q + 1) a)) -
      (σ : ℤ) • formalChains ℤ φ' (formalChains ℤ φ (codeChains e (q + 1) a)) ∈
        LinearMap.range (khovanovDifferential ℤ F.drawnDiagram.diagram) := by
    refine ⟨formalChains ℤ φ' u, ?_⟩
    rw [← map_zsmul, ← map_sub]
    exact (LinearMap.congr_fun (formalChains_comm φ' (isPlanar_diagram G.drawnDiagram)
      (isPlanar_diagram F.drawnDiagram)) u).trans (congrArg (formalChains ℤ φ') hu)
  have h₃ : n • codeChains e (q + 1) (f'.f (q + 1) (f.f (q + 1) a)) ∈
      LinearMap.range (khovanovDifferential ℤ F.drawnDiagram.diagram) :=
    ⟨codeChains e q w, (khovanovDifferential_codeChains q w).trans
      ((congrArg (codeChains e (q + 1)) hw).trans (map_zsmul _ _ _))⟩
  convert sub_mem (zsmul_mem h₃ ((σ' : ℤ) * σ))
    (add_mem (zsmul_mem h₁ ((σ' : ℤ) * σ * n)) (zsmul_mem h₂ ((σ : ℤ) * n))) using 1
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
    simp only [Units.val_neg, Units.val_one] <;> module

omit so X Y F G S J J' φ φ' in
/-- The real part of a formal map is the map on real parts. -/
theorem realChain_formalChains {Z W : Canon.DrawnDiagram} (ψ : drawnBracket Z ⟶ drawnBracket W)
    (v : Chains GaussianInt Z.diagram) :
    realChain W.diagram (formalChains GaussianInt ψ v) =
      formalChains ℤ ψ (realChain Z.diagram v) :=
  (re_im_familyChains (Canon.LinkHomology.chainFamily ψ) v).1

omit so X Y F G S J J' φ φ' in
/-- If no multiple of the image of a chain is a boundary, this holds of one of its heights. -/
theorem exists_heightPart_notMem_range {D : Canon.LinkDiagram} (Λ : Chains ℤ D →ₗ[ℤ] Chains ℤ D)
    {z : Chains ℤ D} (h : ∀ n : ℤ, n ≠ 0 →
      n • Λ z ∉ LinearMap.range (khovanovDifferential ℤ D)) :
    ∃ r, ∀ n : ℤ, n ≠ 0 →
      n • Λ (heightPart ℤ D r z) ∉ LinearMap.range (khovanovDifferential ℤ D) := by
  classical
  by_contra! hcon
  choose n hn hmem using hcon
  let s := Finset.univ.image (Canon.LinkHomology.KhovanovGenerator.homologicalDegree (D := D))
  refine h (∏ r ∈ s, n r) (Finset.prod_ne_zero_iff.2 fun r _ => hn r) ?_
  conv => congr; rfl; rw [← Canon.LinkHomology.sum_heightPart z]
  rw [map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun r hr => ?_
  rw [← Finset.prod_erase_mul s n hr, mul_smul]
  exact zsmul_mem (hmem r) _

/-- **The maps of a ribbon saddle and of its reverse**: for a cobordism with a height without
maxima, of Euler characteristic `-1`, whose components meet the bottom, the maps of movies that
present it and its reverse do not compose to a torsion map. -/
theorem exists_smul_homologyMap_ne_zero_of_ribbon (hS : S.HasRibbonHeight) (hbot : S.MeetsBottom)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1) {m : Movie X Y} {m' : Movie Y X}
    (hm : m.toKnot.Represents F J G S) (hm' : m'.toKnot.Represents G J' F S.reverse) :
    ∃ r x, ∀ n : ℤ, n ≠ 0 →
      n • m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so r
        (m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so r x) ≠ 0 := by
  obtain ⟨g, hl, -, he, φ, φ', σ, hφ, hφ', hq⟩ : IsPulledBack F G S :=
    isMovieClosed_isPulledBack.of_isotopicB_of_forall_hessian_pos
      (Knot.LinkCobordism.IsotopicB.refl S) fun V ψ h q hq h0 => (hS V ψ h q hq h0).2
  obtain ⟨c, hc, h1⟩ := g.exists_pullback_one_eq_sum (hl.isRooted hbot) (he.symm.trans hχ)
  let Λ := ∑ i, c i • signedDot ℤ F.drawnDiagram (componentPoint F.drawnDiagram i)
  obtain ⟨z, hd, hne⟩ :=
    Canon.LinkHomology.exists_smul_signedDotSum_notMem_range F.drawnDiagram hc
  obtain ⟨r, hr⟩ := exists_heightPart_notMem_range Λ hne
  have hd' := Canon.LinkHomology.khovanovDifferential_heightPart F.toDrawing.isPlanar hd r
  set y := heightPart ℤ F.drawnDiagram.diagram r z
  -- the round trip is the combination of dots
  obtain ⟨u, hu⟩ := hq 1 (gaussianChain _ y)
    ((ClarkMorrisonWalker.khovanovDifferential_gaussianChain y).trans
      ((congrArg _ hd').trans (map_zero _)))
  have hround : (σ : ℤ) • formalChains ℤ φ' (formalChains ℤ φ y) - Λ y ∈
      LinearMap.range (khovanovDifferential ℤ F.drawnDiagram.diagram) := by
    have hΛ : componentAction GaussianInt F.drawnDiagram (g.pullback 1) (gaussianChain _ y) =
        gaussianChain _ (Λ y) :=
      (congrArg (fun q => componentAction GaussianInt F.drawnDiagram q (gaussianChain _ y)) h1).trans
        (ClarkMorrisonWalker.componentAction_gaussianChain F.drawnDiagram c y)
    refine ⟨realChain _ u, (ClarkMorrisonWalker.realChain_khovanovDifferential u).symm.trans
      ((congrArg _ hu).trans ((map_sub _ _ _).trans (congrArg₂ (· - ·) ?_
        ((congrArg _ hΛ).trans (ClarkMorrisonWalker.realChain_gaussianChain _)))))⟩
    rw [map_one, LinearMap.smul_apply, map_zsmul]
    exact congrArg ((σ : ℤ) • ·) ((realChain_formalChains φ' _).trans (congrArg _
      ((realChain_formalChains φ _).trans
        (congrArg _ (ClarkMorrisonWalker.realChain_gaussianChain y)))))
  refine ⟨r, exists_smul_homologyMap_ne_zero_of_range hm hm' hφ hφ'
    (Canon.LinkHomology.heightPart_mem r z) hd' fun n hn hmem => hr n hn ?_⟩
  convert sub_mem (zsmul_mem hmem (σ : ℤ)) (zsmul_mem hround n) using 1
  rw [smul_sub, smul_comm, sub_sub_cancel]

end TopologicalFour.BallSurfaces

end
