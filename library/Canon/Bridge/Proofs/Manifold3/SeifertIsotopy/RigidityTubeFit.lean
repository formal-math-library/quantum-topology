/-
Two tubes about one core have one image up to an isotopy relative to the core.
-/
import Canon.Bridge.Proofs.Manifold3.CoreExterior.Haken
import Canon.Bridge.Proofs.Manifold3.TubeTorus.Sides
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.TopManifold.SolidTorusGluing
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Thick
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushGraph

/-!
# Tubes about one core

Two tubes about one core in a 3-manifold differ by an isotopy relative to the core: after the
first is shrunk into the second, the two tori bound a product inside the second, along which one is
slid onto the other.  The product is found in a model, the second tube standing in the 3-torus
around a circle factor: there the torus of the second tube is an inner torus of the exterior of the
first whose group commutes with that of the boundary, so the two are parallel.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopy_image_range`
-/

open Set Function Topology Metric
open Canon (SolidTorus IsTube tubeCore knotExterior IsIsotopicToIdRel Torus)
open Manifold3.TubeTorus (unpolar polar)
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- An isotopy that is constant off an open product slides its level one onto the level zero. -/
theorem exists_isIsotopicToIdRel_slide {C Y : Type*} [TopologicalSpace C] [CompactSpace C]
    [T2Space C] [TopologicalSpace Y] [T2Space Y] {E : C × ℝ → Y} (hE : IsOpenEmbedding E) :
    ∃ φ : Y ≃ₜ Y, IsIsotopicToIdRel (range E)ᶜ φ ∧ ∀ x, φ (E (x, 1)) = E (x, 0) := by
  let j : ↥(univ : Set (C × ℝ)) → Y := fun q => E q.1
  have hj : IsOpenEmbedding j := hE.comp isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨φ, hφ, hline⟩ := Canon.exists_isotopy_pushGraph hj (φ := fun _ => 1) (φ' := fun _ => 0)
    continuous_const continuous_const one_pos
    (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 2))) (subset_univ _)
    fun y z _ hz => ⟨trivial, by norm_num at hz; exact hz⟩
  refine ⟨φ, hφ.mono (compl_subset_compl.2
    ((image_subset_range _ _).trans (range_comp_subset_range _ _))), fun x => ?_⟩
  obtain ⟨w, h1, h2, h3, -⟩ := hline ⟨(x, 1), trivial⟩
  exact h1.trans (congrArg E (Prod.ext h2 (h3.2 rfl)))

/-- A continuous map into the image of an embedding lifts. -/
theorem exists_lift_of_isEmbedding {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] {G : B → Y} (hG : IsEmbedding G) {h : A → Y} (hh : Continuous h)
    (hr : ∀ a, h a ∈ range G) : ∃ k : C(A, B), ∀ a, G (k a) = h a :=
  ⟨⟨fun a => hG.toHomeomorph.symm ⟨h a, hr a⟩,
      hG.toHomeomorph.symm.continuous.comp (hh.subtype_mk hr)⟩,
    fun a => congrArg Subtype.val (hG.toHomeomorph.apply_symm_apply ⟨h a, hr a⟩)⟩

/-- Loops on the product of the torus and the line commute. -/
theorem commute_torus_prod_real (x : Torus × ℝ) (a b : FundamentalGroup (Torus × ℝ) x) :
    Commute a b :=
  FundamentalGroup.mul_comm_of_malcev (fun a b c => (a.1 * b.1⁻¹ * c.1, a.2 - b.2 + c.2))
    (by fun_prop) (fun a b => by simp) (fun a b => by simp) x a b

/-- Loops of two maps that factor through one space with commuting loops commute along paths that
factor as well. -/
theorem commute_of_factor {A B B' Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace Y] (hA : ∀ a, ∀ u v : FundamentalGroup A a, Commute u v)
    (f : C(A, Y)) {j : C(B, Y)} {j' : C(B', Y)} {k : C(B, A)} {k' : C(B', A)}
    (hk : f.comp k = j) (hk' : f.comp k' = j') (b : B) (b' : B') (p : Path (k b) (k' b'))
    (w : Path (j b) (j' b')) (hw : ∀ t, w t = f (p t)) :
    ∀ g ∈ (map j b).range, ∀ h ∈ (map j' b').range,
      Commute (fundamentalGroupMulEquivOfPath w g) h := by
  subst hk hk'
  obtain rfl : w = p.map f.continuous := Path.ext (funext hw)
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply,
    ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  exact (hA _ _ _).map _

section Tubes

variable {X : Type} [TopologicalSpace X] [T2Space X]

omit [TopologicalSpace X] [T2Space X] in
/-- The image of a boundary point in the polar coordinates of the extension of a tube. -/
theorem unpolar_zero {f : Circle × ℂ → X} {τ : SolidTorus → X}
    (hf : ∀ p : SolidTorus, τ p = f (p.1, p.2)) (t : Torus) :
    f (unpolar (t, 0)) = τ (SolidTorus.boundaryMap t) := by
  rw [hf]
  simp [unpolar, SolidTorus.boundaryMap]

omit [TopologicalSpace X] [T2Space X] in
/-- The image of the core avoids that of the polar coordinates. -/
theorem apply_unpolar_notMem_tubeCore {f : Circle × ℂ → X} (hf : Injective f) {τ : SolidTorus → X}
    (hτ : ∀ p : SolidTorus, τ p = f (p.1, p.2)) (x : Torus × ℝ) :
    f (unpolar x) ∉ tubeCore τ := by
  rintro ⟨z, hz⟩
  rw [comp_apply, hτ] at hz
  exact TubeTorus.unpolar_snd_ne_zero x (congrArg Prod.snd (hf hz)).symm

omit [TopologicalSpace X] [T2Space X] in
/-- The points at positive heights of the polar coordinates lie outside the tube. -/
theorem apply_unpolar_notMem_range {f : Circle × ℂ → X} (hf : Injective f) {τ : SolidTorus → X}
    (hτ : ∀ p : SolidTorus, τ p = f (p.1, p.2)) {x : Torus × ℝ} (hx : 0 < x.2) :
    f (unpolar x) ∉ range τ := by
  rintro ⟨p, hp⟩
  rw [hτ] at hp
  have h := congrArg (fun q : Circle × ℂ => ‖q.2‖) (hf hp)
  simp only [TubeTorus.norm_unpolar_snd] at h
  exact (Real.one_lt_exp_iff.2 hx).not_ge (h ▸ mem_closedBall_zero_iff.1 p.2.2)

/-- Tubes with one boundary torus and open parts that meet have one image. -/
theorem range_eq_of_boundary_eq {σ σ' : SolidTorus → X} (hσ : IsTube σ) (hσ' : IsTube σ')
    (hbd : σ '' range SolidTorus.boundaryMap = σ' '' range SolidTorus.boundaryMap)
    (hne : (σ '' SolidTorus.openPart ∩ σ' '' SolidTorus.openPart).Nonempty) :
    range σ = range σ' := by
  have key : ∀ {α β : SolidTorus → X}, IsTube α → IsTube β →
      α '' range SolidTorus.boundaryMap = β '' range SolidTorus.boundaryMap →
      (α '' SolidTorus.openPart ∩ β '' SolidTorus.openPart).Nonempty →
      range α ⊆ range β := fun {α β} hα hβ hb hn => by
    have h := CoreExterior.subset_of_meets (CoreExterior.isOpen_image_openPart hβ)
      (isCompact_range hβ.isEmbedding.continuous).isClosed (image_subset_range _ _)
      (CoreExterior.isPreconnected_openPart.image α hα.isEmbedding.continuous.continuousOn)
      (by
        rw [CoreExterior.range_diff_image_openPart hβ, ← hb,
          ← CoreExterior.range_diff_image_openPart hα]
        exact disjoint_sdiff_right) hn
    rw [← union_sdiff_cancel (image_subset_range α SolidTorus.openPart),
      CoreExterior.range_diff_image_openPart hα, hb]
    exact union_subset (h.trans (image_subset_range _ _)) (image_subset_range _ _)
  exact (key hσ hσ' hbd hne).antisymm (key hσ' hσ hbd.symm (inter_comm _ _ ▸ hne))

omit [TopologicalSpace X] [T2Space X] in
/-- Tubes with one core have open parts that meet. -/
theorem nonempty_inter_openPart {σ σ' : SolidTorus → X} (h : tubeCore σ = tubeCore σ') :
    (σ '' SolidTorus.openPart ∩ σ' '' SolidTorus.openPart).Nonempty := by
  have hc : ∀ z, SolidTorus.core z ∈ SolidTorus.openPart := fun z => by
    simp [SolidTorus.openPart, SolidTorus.core]
  obtain ⟨z, hz⟩ := h.subset ⟨(1 : Circle), rfl⟩
  exact ⟨_, mem_image_of_mem σ (hc 1), _, hc z, hz⟩

omit [T2Space X] in
/-- Tubes with one core have null-homotopic cores together. -/
theorem not_nullhomotopic_coreLoop {σ σ' : SolidTorus → X} (hσ : IsTube σ) (hσ' : IsTube σ')
    (h : tubeCore σ = tubeCore σ') (hess : ¬ (CoreExterior.coreLoop hσ).Nullhomotopic) :
    ¬ (CoreExterior.coreLoop hσ').Nullhomotopic := fun hn => by
  obtain ⟨k, hk⟩ := exists_lift_of_isEmbedding (G := σ' ∘ SolidTorus.core)
    (hσ'.isEmbedding.comp (isEmbedding_prodMkLeft _))
    (hσ.isEmbedding.continuous.comp (by unfold SolidTorus.core; fun_prop))
    (fun z => h.subset ⟨z, rfl⟩)
  refine hess ?_
  rw [show CoreExterior.coreLoop hσ = (CoreExterior.coreLoop hσ').comp k from
    ContinuousMap.ext fun z => (hk z).symm]
  exact hn.comp_left k

section Model

variable [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [CompactSpace X]
  [ConnectedSpace X]

/-- In a closed irreducible manifold whose group is not cyclic, the tori of a tube and of a tube
inside it about the same essential core bound a product between them. -/
theorem exists_product_of_subset (hor : Canon.IsOrientableManifold 3 X)
    (hirr : IsIrreducible X) {σ τ : SolidTorus → X} (hσ : IsTube σ) (hτ : IsTube τ)
    (hess : ¬ (CoreExterior.coreLoop hσ).Nullhomotopic) (x : X)
    (hcyc : ¬ IsCyclic (FundamentalGroup X x)) (hcore : tubeCore σ = tubeCore τ)
    (hsub : range σ ⊆ τ '' SolidTorus.openPart) :
    ∃ Ψ : Torus × unitInterval → X, IsEmbedding Ψ ∧
      range (fun t => Ψ (t, 0)) = range (τ ∘ SolidTorus.boundaryMap) ∧
      range (fun t => Ψ (t, 1)) = range (σ ∘ SolidTorus.boundaryMap) ∧
      (∀ t s, s ≠ 0 → Ψ (t, s) ∈ τ '' SolidTorus.openPart) ∧
      ∀ q, Ψ q ∉ σ '' SolidTorus.openPart := by
  classical
  have hint : Canon.manifoldInterior 3 X = univ := Canon.manifoldInterior_eq_univ_of_chartedSpace
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hcyc' : ∀ y : X, ¬ IsCyclic (FundamentalGroup X y) := fun y hy =>
    hcyc (isCyclic_of_surjective
      (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x)).toMonoidHom
      (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x)).surjective)
  obtain ⟨f, hf, hfσ⟩ := id hσ
  obtain ⟨g, hg, hgτ⟩ := id hτ
  -- the polar coordinates of both tubes
  let G : Torus × ℝ → X := f ∘ unpolar
  let H : Torus × ℝ → X := g ∘ unpolar
  have hG : IsOpenEmbedding G := hf.comp TubeTorus.isOpenEmbedding_unpolar
  have hH : IsOpenEmbedding H := hg.comp TubeTorus.isOpenEmbedding_unpolar
  have hG0 : ∀ t, G (t, 0) = σ (SolidTorus.boundaryMap t) := unpolar_zero hfσ
  have hH0 : ∀ t, H (t, 0) = τ (SolidTorus.boundaryMap t) := unpolar_zero hgτ
  have hGc : ∀ q, G q ∉ tubeCore σ := apply_unpolar_notMem_tubeCore hf.injective hfσ
  have hHc : ∀ q, H q ∉ tubeCore τ := apply_unpolar_notMem_tubeCore hg.injective hgτ
  have hHout : ∀ {q : Torus × ℝ}, 0 < q.2 → H q ∉ range τ := fun {q} =>
    apply_unpolar_notMem_range hg.injective hgτ
  have hσsub : range σ ⊆ range τ := hsub.trans (image_subset_range _ _)
  -- the torus of the outer tube in the exterior of the inner one
  have hX := CoreExterior.isToralPiece_knotExterior hor hirr hσ hess x hcyc
  have hτb : ∀ t, τ (SolidTorus.boundaryMap t) ∉ range σ := fun t ht => by
    obtain ⟨p, hp, e⟩ := hsub ht
    exact SolidTorus.boundaryMap_notMem_openPart t (hτ.isEmbedding.injective e ▸ hp)
  have hmem : ∀ y, y ∉ range σ → y ∈ knotExterior σ := fun y hy =>
    ((hσ.knotExterior_union_range.symm ▸ mem_univ y :
      y ∈ knotExterior σ ∪ range σ)).resolve_right hy
  let eF : C(Torus, knotExterior σ) := ⟨fun t => ⟨_, hmem _ (hτb t)⟩,
    (hτ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _⟩
  have heF : IsEmbedding eF := (eF.continuous.isClosedEmbedding fun s t hst =>
    SolidTorus.boundaryMap_injective
      (hτ.isEmbedding.injective (congrArg Subtype.val hst))).isEmbedding
  have hbd : Canon.manifoldBoundary 3 (knotExterior σ) =
      range (hσ.isTubeFamily.boundaryTorus ()) := hσ.manifoldBoundary_knotExterior hint
  obtain ⟨r, hr⟩ := hσ.exists_retraction
  obtain ⟨r', hr'⟩ := hτ.exists_retraction
  have hF : NormalSurfaces.TorusUniqueness.IsInnerTorus (range eF) := by
    refine ⟨?_, Canon.isPi1Injective_range heF fun a l hl => ?_⟩
    · obtain ⟨e, he, hesub, he0, -⟩ := TubeTorus.exists_thin_collar hH
        (isCompact_range hσ.isEmbedding.continuous).isClosed.isOpen_compl
        fun t => hH0 t ▸ hτb t
      let c : Torus × ℝ → knotExterior σ := fun q => ⟨e q, hmem _ (hesub ⟨q, rfl⟩)⟩
      have hc : IsEmbedding c := IsEmbedding.of_comp (he.continuous.subtype_mk _)
        continuous_subtype_val he.isEmbedding
      refine ⟨c, ⟨hc, ?_⟩, ?_, ?_⟩
      · rw [show range c = Subtype.val ⁻¹' range e from Set.ext fun y =>
          ⟨fun ⟨q, h⟩ => ⟨q, congrArg Subtype.val h⟩, fun ⟨q, h⟩ => ⟨q, Subtype.ext h⟩⟩]
        exact he.isOpen_range.preimage continuous_subtype_val
      · rintro _ ⟨q, rfl⟩
        by_contra hq
        obtain ⟨t, ht⟩ := hbd.subset hq
        exact hesub ⟨q, rfl⟩ ⟨SolidTorus.boundaryMap t, congrArg Subtype.val ht⟩
      · exact congrArg range (funext fun t => Subtype.ext ((he0 t).trans (hH0 t)))
    · have hess' := not_nullhomotopic_coreLoop hσ hτ hcore hess
      let b := hτ.exteriorTorusMap
      have hb : IsEmbedding b := (b.continuous.isClosedEmbedding fun s t hst =>
        SolidTorus.boundaryMap_injective
          (hτ.isEmbedding.injective (congrArg Subtype.val hst))).isEmbedding
      let e : Torus ≃ₜ Canon.manifoldBoundary 3 (knotExterior τ) :=
        hb.toHomeomorph.trans (Homeomorph.setCongr (hτ.manifoldBoundary_knotExterior hint).symm)
      have hinj : Injective (map b a) := by
        rw [show b = (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Canon.manifoldBoundary 3 (knotExterior τ), knotExterior τ)).comp (e : C(_, _)) from
            rfl]
        intro u v huv
        rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at huv
        exact (FundamentalGroup.map_homeomorph_bijective e a).injective
          (CoreExterior.isPi1Injective_boundary hirr hτ hess' hcyc' _ huv)
      refine Path.Homotopic.Quotient.eq.1
        ((Canon.fundamentalGroup_map_injective_iff b a).1 hinj (.mk l)
          (Path.Homotopic.Quotient.eq.2 ?_))
      let ρ : C(knotExterior σ, knotExterior τ) := r'.comp
        ⟨fun y => ⟨y, hcore ▸ IsTube.notMem_tubeCore_of_mem_knotExterior y.2⟩, by fun_prop⟩
      have hρ : ∀ t, ρ (eF t) = b t := fun t => hr' (b t)
      obtain ⟨F⟩ := hl
      exact ⟨{
        toFun := fun q => ρ (F q)
        map_zero_left := fun t => (congrArg ρ (F.map_zero_left t)).trans (hρ (l t))
        map_one_left := fun t => (congrArg ρ (F.map_one_left t)).trans (hρ a)
        prop' := fun s t ht => (congrArg ρ (F.eq_fst s ht)).trans (hρ (l t)) }⟩
  -- both groups come from the product around the core
  let GH : C(Torus × ℝ, ↥(tubeCore σ)ᶜ) :=
    ⟨fun q => ⟨H q, hcore ▸ hHc q⟩, hH.continuous.subtype_mk _⟩
  have hfac : ∀ B : Set (knotExterior σ), (∀ z ∈ B, (z : X) ∈ range H) →
      ∃ k : C(B, Torus × ℝ), (r.comp GH).comp k = ⟨Subtype.val, continuous_subtype_val⟩ := by
    intro B hB
    obtain ⟨k, hk⟩ := exists_lift_of_isEmbedding hH.isEmbedding
      (h := fun z : B => ((z : knotExterior σ) : X)) (by fun_prop) fun z => hB z z.2
    refine ⟨k, ContinuousMap.ext fun z => ?_⟩
    show r (GH (k z)) = z.1
    rw [show GH (k z) = Canon.knotExteriorToCompl σ z.1 from Subtype.ext (hk z), hr]
  obtain ⟨k, hk⟩ := hfac (range eF) fun z ⟨t, ht⟩ => ht ▸ ⟨(t, 0), hH0 t⟩
  have hrangeH : range τ \ tubeCore τ ⊆ range H := fun y ⟨⟨p, hp⟩, hy⟩ => by
    refine ⟨polar (p.1, (p.2 : ℂ)), ?_⟩
    show g (unpolar (polar _)) = y
    rw [TubeTorus.unpolar_polar, ← hgτ, hp]
    exact fun h0 => hy ⟨p.1, by
      rw [← hp, comp_apply]; exact congrArg τ (Prod.ext rfl (Subtype.ext h0.symm))⟩
  obtain ⟨k', hk'⟩ := hfac (Canon.manifoldBoundary 3 (knotExterior σ)) fun z hz => by
    obtain ⟨t, rfl⟩ := hbd.subset hz
    exact hrangeH ⟨hσsub ⟨_, rfl⟩,
      hcore ▸ IsTube.notMem_tubeCore_of_mem_knotExterior (hσ.isTubeFamily.boundary_mem () t)⟩
  let x₀ : range eF := ⟨eF 1, mem_range_self _⟩
  let a₀ : Canon.manifoldBoundary 3 (knotExterior σ) :=
    ⟨_, hσ.boundaryTorus_mem_manifoldBoundary 1⟩
  let p := PathConnectedSpace.somePath (k x₀) (k' a₀)
  let w : Path (x₀ : knotExterior σ) a₀ := (p.map (r.comp GH).continuous).cast
    (DFunLike.congr_fun hk x₀).symm (DFunLike.congr_fun hk' a₀).symm
  obtain ⟨W, Φ, hΦ, -, hΦ0, hΦ1⟩ :=
    NormalSurfaces.TorusUniqueness.exists_isParallelBy_of_commute hX hF x₀ a₀ w
      (commute_of_factor commute_torus_prod_real (r.comp GH) hk hk' x₀ a₀ p w fun _ => rfl)
  have hcc : connectedComponentIn (Canon.manifoldBoundary 3 (knotExterior σ)) a₀ =
      range (hσ.isTubeFamily.boundaryTorus ()) := by
    have hpre : IsPreconnected (Canon.manifoldBoundary 3 (knotExterior σ)) :=
      hbd ▸ isPreconnected_range hσ.continuous_boundaryTorus
    exact (hpre.connectedComponentIn a₀.2).trans hbd
  rw [hcc] at hΦ1
  let Ψ : Torus × unitInterval → X := fun q => Φ q
  have hΨ : IsEmbedding Ψ := IsEmbedding.subtypeVal.comp hΦ
  have hΨ0 : ∀ t, ∃ u, Ψ (t, 0) = H (u, 0) := fun t => by
    obtain ⟨u, hu⟩ := hΦ0.subset (mem_range_self t)
    exact ⟨u, (congrArg Subtype.val hu.symm).trans (hH0 u).symm⟩
  have hΨ1 : ∀ t, ∃ u, Ψ (t, 1) = G (u, 0) := fun t => by
    obtain ⟨u, hu⟩ := hΦ1.subset (mem_range_self t)
    exact ⟨u, (congrArg Subtype.val hu.symm).trans (hG0 u).symm⟩
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have hinside : ∀ t (s : unitInterval), s ≠ 0 → Ψ (t, s) ∈ τ '' SolidTorus.openPart := by
    intro t s hs
    let P : Torus × ℝ → Torus × unitInterval := fun q => (q.1, projIcc 0 1 zero_le_one q.2)
    have hC : IsPreconnected (Ψ '' (P '' (univ ×ˢ Ioi 0))) :=
      ((isPreconnected_univ.prod isPreconnected_Ioi).image P
        (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)).continuousOn).image Ψ
        hΨ.continuous.continuousOn
    have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
    refine CoreExterior.subset_of_meets (CoreExterior.isOpen_image_openPart hτ)
      (isCompact_range hτ.isEmbedding.continuous).isClosed (image_subset_range _ _) hC
      (disjoint_left.2 ?_) ⟨Ψ (1, 1), mem_image_of_mem Ψ
        ⟨(1, 1), ⟨trivial, show (0 : ℝ) < 1 from one_pos⟩, Prod.ext rfl hp1⟩,
        hsub ((hΨ1 1).choose_spec.trans (hG0 _) ▸ ⟨_, rfl⟩)⟩
      (mem_image_of_mem Ψ ⟨(t, s), ⟨trivial, hs'⟩, Prod.ext rfl (projIcc_val zero_le_one s)⟩)
    rintro _ ⟨_, ⟨⟨v, z⟩, ⟨-, hz⟩, rfl⟩, rfl⟩ hy
    rw [CoreExterior.range_diff_image_openPart hτ] at hy
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hy
    obtain ⟨v', hv'⟩ := hΦ0.superset (⟨u, rfl⟩ : eF u ∈ range eF)
    have h := congrArg Prod.snd (hΨ.injective
      (((congrArg Subtype.val hv').trans hu : Ψ (v', 0) = _)))
    exact (show (0 : ℝ) < z from hz).not_ge ((projIcc_eq_left zero_lt_one).1 h.symm)
  refine ⟨Ψ, hΨ, ?_, ?_, hinside, fun q hq => (Φ q).2 (mem_iUnion.2 ⟨(), hq⟩)⟩
  · exact Subset.antisymm
      (range_subset_iff.2 fun t => ⟨_, ((hΨ0 t).choose_spec.trans (hH0 _)).symm⟩)
      (range_subset_iff.2 fun u => by
        obtain ⟨t, ht⟩ := hΦ0.superset (⟨u, rfl⟩ : eF u ∈ range eF)
        exact ⟨t, congrArg Subtype.val ht⟩)
  · exact Subset.antisymm
      (range_subset_iff.2 fun t => ⟨_, ((hΨ1 t).choose_spec.trans (hG0 _)).symm⟩)
      (range_subset_iff.2 fun u => by
        obtain ⟨t, ht⟩ := hΦ1.superset ⟨u, rfl⟩
        exact ⟨t, congrArg Subtype.val ht⟩)

end Model

end Tubes

/-- The tori of a tube in the open unit solid torus about its core and of the unit solid torus
bound a product between them. -/
theorem exists_product_solidTorus {h : Circle × ℂ → Circle × ℂ} (hh : IsOpenEmbedding h)
    (hcore : range (fun z => h (z, 0)) = range fun z : Circle => (z, (0 : ℂ)))
    (hsub : ∀ p, ‖(h p).2‖ < 1) :
    ∃ Ψ : Torus × unitInterval → Circle × ℂ, IsEmbedding Ψ ∧
      range (fun t => Ψ (t, 0)) = range (fun t : Torus => (t.1, (t.2 : ℂ))) ∧
      range (fun t => Ψ (t, 1)) = range (fun t : Torus => h (t.1, (t.2 : ℂ))) ∧
      (∀ t s, s ≠ 0 → ‖(Ψ (t, s)).2‖ < 1) ∧
      ∀ q p, ‖p.2‖ < 1 → Ψ q ≠ h p := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((Circle × Circle) × Circle) :=
    Canon.isLocalHomeomorph_threeTorusProj.chartedSpace Canon.surjective_threeTorusProj
  have hor : Canon.IsOrientableManifold 3 ((Circle × Circle) × Circle) :=
    Canon.isOrientableManifold_of_translation_cover Canon.isLocalHomeomorph_threeTorusProj
      Canon.surjective_threeTorusProj fun _ _ e => Canon.threeTorusProj_add_sub e
  have hirr : IsIrreducible ((Circle × Circle) × Circle) :=
    (isIrreducible_iff_other (TopManifold.IsTopologicalManifold.ofOther hor.1)).2
      Canon.isIrreducible_threeTorus
  let a : ℝ → Circle := fun t => Circle.exp (Real.arctan t)
  let g : Circle × ℂ → (Circle × Circle) × Circle := fun p => ((p.1, a p.2.re), a p.2.im)
  have hg : IsOpenEmbedding g :=
    ((IsOpenEmbedding.id.prodMap TorusSlice.isOpenEmbedding_circle_exp_arctan).prodMap
      TorusSlice.isOpenEmbedding_circle_exp_arctan).comp (((Homeomorph.refl Circle).prodCongr
        Complex.equivRealProdCLM.toHomeomorph).trans
          (Homeomorph.prodAssoc Circle ℝ ℝ).symm).isOpenEmbedding
  let τ : SolidTorus → (Circle × Circle) × Circle := fun p => g (p.1, p.2)
  let σ : SolidTorus → (Circle × Circle) × Circle := fun p => g (h (p.1, p.2))
  have hτ : IsTube τ := ⟨g, hg, fun _ => rfl⟩
  have hσ : IsTube σ := ⟨g ∘ h, hg.comp hh, fun _ => rfl⟩
  have hcore' : tubeCore σ = tubeCore τ := by
    simp only [tubeCore, σ, τ, SolidTorus.core, comp_def]
    rw [range_comp' g, range_comp' g, hcore]
  have hess : ¬ (CoreExterior.coreLoop hσ).Nullhomotopic := by
    refine not_nullhomotopic_coreLoop hτ hσ hcore'.symm fun hn => ?_
    have h1 := hn.comp_right (⟨fun y => y.1.1, by fun_prop⟩ : C((Circle × Circle) × Circle, Circle))
    exact Circle.not_nullhomotopic_of_comp_eq_id _ (ContinuousMap.id Circle) (fun z => rfl) h1
  have hcyc : ¬ IsCyclic (FundamentalGroup ((Circle × Circle) × Circle) ((1, 1), 1)) := fun hc => by
    have := isCyclic_of_surjective (map (⟨Prod.fst, continuous_fst⟩ :
        C((Circle × Circle) × Circle, Circle × Circle)) ((1, 1), 1))
      (FundamentalGroup.map_surjective_of_comp_eq_id _
        (⟨fun t => (t, 1), by fun_prop⟩ : C(Circle × Circle, (Circle × Circle) × Circle))
        rfl _)
    let e := (FundamentalGroup.torusEquiv (1 : Circle) 1).trans
      (MulEquiv.prodMultiplicative ℤ ℤ).symm
    exact NormalSurfaces.TorusPosition.not_isCyclic_lattice
      (isCyclic_of_surjective e.toMonoidHom e.surjective)
  have hsub' : range σ ⊆ τ '' SolidTorus.openPart := range_subset_iff.2 fun p =>
    ⟨((h (p.1, p.2)).1, ⟨(h (p.1, p.2)).2, mem_closedBall_zero_iff.2 (hsub _).le⟩), hsub _, rfl⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hin, hout⟩ :=
    exists_product_of_subset hor hirr hσ hτ hess _ hcyc hcore' hsub'
  have hmem : ∀ q, Ψ q ∈ range g := by
    rintro ⟨t, s⟩
    by_cases hs : s = 0
    · obtain ⟨u, hu⟩ := hΨ0.subset (mem_range_self t)
      exact hs ▸ ⟨_, hu⟩
    · obtain ⟨p, -, hp⟩ := hin t s hs
      exact ⟨_, hp⟩
  obtain ⟨k, hk⟩ := exists_lift_of_isEmbedding hg.isEmbedding hΨ.continuous hmem
  refine ⟨k, IsEmbedding.of_comp k.continuous hg.continuous
    ((funext hk : g ∘ k = Ψ) ▸ hΨ), ?_, ?_, fun t s hs => ?_, fun q p hp e => ?_⟩
  · refine hg.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    simpa [comp_def, hk, τ, SolidTorus.boundaryMap] using hΨ0
  · refine hg.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    simpa [comp_def, hk, σ, SolidTorus.boundaryMap] using hΨ1
  · obtain ⟨p, hp, e⟩ := hin t s hs
    rw [← hk] at e
    exact hg.injective e ▸ hp
  · exact hout q ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp.le⟩), hp,
      (congrArg g e).symm.trans (hk q)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- A tube inside the open part of another about the same core is carried onto it by an isotopy
relative to the core. -/
theorem exists_isotopy_image_range_of_subset {f g : Circle × ℂ → X} {σ τ : SolidTorus → X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hfσ : ∀ p : SolidTorus, σ p = f (p.1, p.2))
    (hgτ : ∀ p : SolidTorus, τ p = g (p.1, p.2)) (hcore : tubeCore σ = tubeCore τ)
    (hfg : range f ⊆ τ '' SolidTorus.openPart) :
    ∃ φ : X ≃ₜ X, IsIsotopicToIdRel (tubeCore σ) φ ∧ φ '' range σ = range τ := by
  classical
  have hσ : IsTube σ := ⟨f, hf, hfσ⟩
  have hτ : IsTube τ := ⟨g, hg, hgτ⟩
  let G : Torus × ℝ → X := f ∘ unpolar
  let H : Torus × ℝ → X := g ∘ unpolar
  have hG : IsOpenEmbedding G := hf.comp TubeTorus.isOpenEmbedding_unpolar
  have hH : IsOpenEmbedding H := hg.comp TubeTorus.isOpenEmbedding_unpolar
  have hG0 : ∀ t, G (t, 0) = σ (SolidTorus.boundaryMap t) := unpolar_zero hfσ
  have hH0 : ∀ t, H (t, 0) = τ (SolidTorus.boundaryMap t) := unpolar_zero hgτ
  have hGc : ∀ q, G q ∉ tubeCore σ := apply_unpolar_notMem_tubeCore hf.injective hfσ
  have hHc : ∀ q, H q ∉ tubeCore τ := apply_unpolar_notMem_tubeCore hg.injective hgτ
  have hHout : ∀ {q : Torus × ℝ}, 0 < q.2 → H q ∉ range τ := fun {q} =>
    apply_unpolar_notMem_range hg.injective hgτ
  have hsub : range σ ⊆ τ '' SolidTorus.openPart :=
    range_subset_iff.2 fun p => hfσ p ▸ hfg ⟨_, rfl⟩
  have hσsub : range σ ⊆ range τ := hsub.trans (image_subset_range _ _)
  -- the product of the model
  obtain ⟨h, hh⟩ := exists_lift_of_isEmbedding hg.isEmbedding hf.continuous fun p => by
    obtain ⟨q, -, hq⟩ := hfg ⟨p, rfl⟩
    exact ⟨_, (hgτ q).symm.trans hq⟩
  have hh' : IsOpenEmbedding h :=
    (IsOpenEmbedding.of_comp_iff h hg).1 ((funext hh : g ∘ h = f).symm ▸ hf)
  have hhcore : range (fun z => h (z, 0)) = range fun z : Circle => (z, (0 : ℂ)) := by
    refine hg.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    simp only [comp_def, hh]
    simpa [tubeCore, SolidTorus.core, comp_def, hfσ, hgτ] using hcore
  have hh1 : ∀ p, ‖(h p).2‖ < 1 := fun p => by
    obtain ⟨q, hq, e⟩ := hfg ⟨p, rfl⟩
    rw [hgτ, ← hh] at e
    exact hg.injective e ▸ hq
  obtain ⟨Ψ₀, hΨ₀, h0, h1, hin₀, hout₀⟩ := exists_product_solidTorus hh' hhcore hh1
  let Ψ : Torus × unitInterval → X := g ∘ Ψ₀
  have hΨ : IsEmbedding Ψ := hg.isEmbedding.comp hΨ₀
  have hΨ0' : range (fun t => Ψ (t, 0)) = range (τ ∘ SolidTorus.boundaryMap) := by
    rw [show (fun t => Ψ (t, 0)) = g ∘ fun t => Ψ₀ (t, 0) from rfl, range_comp, h0, ← range_comp]
    exact congrArg range (funext fun t => (hgτ (SolidTorus.boundaryMap t)).symm)
  have hΨ1' : range (fun t => Ψ (t, 1)) = range (σ ∘ SolidTorus.boundaryMap) := by
    rw [show (fun t => Ψ (t, 1)) = g ∘ fun t => Ψ₀ (t, 1) from rfl, range_comp, h1, ← range_comp]
    exact congrArg range (funext fun t => (hh _).trans (hfσ (SolidTorus.boundaryMap t)).symm)
  have hinside : ∀ t s, s ≠ 0 → Ψ (t, s) ∈ τ '' SolidTorus.openPart := fun t s hs =>
    ⟨((Ψ₀ (t, s)).1, ⟨_, mem_closedBall_zero_iff.2 (hin₀ t s hs).le⟩), hin₀ t s hs,
      (hgτ _).trans rfl⟩
  have hout : ∀ q, Ψ q ∉ σ '' SolidTorus.openPart := fun q ⟨p, hp, e⟩ => by
    rw [hfσ, ← hh] at e
    exact hout₀ q (p.1, (p.2 : ℂ)) hp (hg.injective e.symm)
  have hΨ0 : ∀ t, ∃ u, Ψ (t, 0) = H (u, 0) := fun t => by
    obtain ⟨u, hu⟩ := hΨ0'.subset (mem_range_self t)
    exact ⟨u, hu.symm.trans (hH0 u).symm⟩
  have hΨ1 : ∀ t, ∃ u, Ψ (t, 1) = G (u, 0) := fun t => by
    obtain ⟨u, hu⟩ := hΨ1'.subset (mem_range_self t)
    exact ⟨u, hu.symm.trans (hG0 u).symm⟩
  choose u₀ hu₀ using hΨ0
  choose u₁ hu₁ using hΨ1
  have hu₀c : Continuous u₀ := by
    obtain ⟨l, hl⟩ := exists_lift_of_isEmbedding
      (hH.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
      (h := fun t => Ψ (t, 0)) (hΨ.continuous.comp (by fun_prop)) fun t => ⟨u₀ t, (hu₀ t).symm⟩
    rw [show u₀ = l from funext fun t =>
      congrArg Prod.fst (hH.injective ((hl t).trans (hu₀ t)).symm)]
    exact l.continuous
  have hu₁c : Continuous u₁ := by
    obtain ⟨l, hl⟩ := exists_lift_of_isEmbedding
      (hG.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
      (h := fun t => Ψ (t, 1)) (hΨ.continuous.comp (by fun_prop)) fun t => ⟨u₁ t, (hu₁ t).symm⟩
    rw [show u₁ = l from funext fun t =>
      congrArg Prod.fst (hG.injective ((hl t).trans (hu₁ t)).symm)]
    exact l.continuous
  -- the product continued by radial collars
  let E : Torus × ℝ → X := fun q => if q.2 ≤ 0 then H (u₀ q.1, -q.2)
    else if q.2 ≤ 1 then Ψ (q.1, projIcc 0 1 zero_le_one q.2) else G (u₁ q.1, 1 - q.2)
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have hE : Continuous E := by
    refine Continuous.if_le (hH.continuous.comp (by fun_prop))
      (Continuous.if_le (hΨ.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp continuous_snd)))
        (hG.continuous.comp (by fun_prop)) continuous_snd continuous_const fun q hq => ?_)
      continuous_snd continuous_const fun q hq => ?_
    · rw [hq, hp1, hu₁, sub_self]
    · rw [if_pos (hq.le.trans zero_le_one), hq, hp0, hu₀, neg_zero]
  -- where the three pieces lie
  have hH0mem : ∀ t, H (t, 0) ∈ range τ \ τ '' SolidTorus.openPart := fun t => by
    rw [CoreExterior.range_diff_image_openPart hτ, hH0]
    exact mem_image_of_mem _ (mem_range_self _)
  have hmid : ∀ t (s : unitInterval), Ψ (t, s) ∈ range τ := fun t s => by
    by_cases hs : s = 0
    · rw [hs, hu₀]; exact (hH0mem _).1
    · exact image_subset_range _ _ (hinside t s hs)
  have hin : ∀ {q : Torus × ℝ}, q.2 < 0 → G q ∈ σ '' SolidTorus.openPart := fun {q} hq =>
    ⟨(q.1.1, ⟨(unpolar q).2, mem_closedBall_zero_iff.2
      ((TubeTorus.norm_unpolar_snd q).trans_le (Real.exp_le_one_iff.2 hq.le))⟩),
      (TubeTorus.norm_unpolar_snd q).trans_lt (Real.exp_lt_one_iff.2 hq),
      (hfσ _).trans rfl⟩
  have hinj : Injective E := by
    have h1 : ∀ {a b : Torus × ℝ}, a.2 ≤ 0 → E a = E b → a = b := by
      rintro ⟨t, s⟩ ⟨t', s'⟩ (hs : s ≤ 0) h
      simp only [E, if_pos hs] at h
      split_ifs at h with hs' hs''
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (hH.injective h)
        have e3 : Ψ (t, 0) = Ψ (t', 0) := by rw [hu₀, hu₀, e1]
        exact Prod.ext (congrArg Prod.fst (hΨ.injective e3) : t = t') (neg_injective e2)
      · rcases hs.lt_or_eq with hlt | rfl
        · exact absurd (h ▸ hmid _ _) (hHout (neg_pos.2 hlt))
        · rw [neg_zero] at h
          exact absurd (hinside _ _ fun e => hs' ((projIcc_eq_left zero_lt_one).1 e))
            (h ▸ (hH0mem _).2)
      · rcases hs.lt_or_eq with hlt | rfl
        · exact absurd (h ▸ hσsub (image_subset_range _ _ (hin (show 1 - s' < 0 by linarith))))
            (hHout (neg_pos.2 hlt))
        · rw [neg_zero] at h
          exact absurd (hsub (image_subset_range _ _ (hin (show 1 - s' < 0 by linarith))))
            (h ▸ (hH0mem _).2)
    intro a b h
    by_cases ha : a.2 ≤ 0
    · exact h1 ha h
    by_cases hb : b.2 ≤ 0
    · exact (h1 hb h.symm).symm
    obtain ⟨t, s⟩ := a
    obtain ⟨t', s'⟩ := b
    simp only [E, if_neg ha, if_neg hb] at h
    split_ifs at h with hs hs' hs'
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (hΨ.injective h)
      rw [projIcc_of_mem _ ⟨(not_le.1 ha).le, hs⟩, projIcc_of_mem _ ⟨(not_le.1 hb).le, hs'⟩] at e2
      exact Prod.ext e1 (congrArg Subtype.val e2)
    · exact absurd (Eq.subst (motive := fun y => y ∈ σ '' SolidTorus.openPart)
        h.symm (hin (q := (u₁ t', 1 - s')) (by dsimp only at *; linarith))) (hout _)
    · exact absurd (Eq.subst (motive := fun y => y ∈ σ '' SolidTorus.openPart)
        h (hin (q := (u₁ t, 1 - s)) (by dsimp only at *; linarith))) (hout _)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (hG.injective h)
      have e3 : Ψ (t, 1) = Ψ (t', 1) := by rw [hu₁, hu₁, e1]
      exact Prod.ext (congrArg Prod.fst (hΨ.injective e3) : t = t') (sub_right_injective e2)
  have hEo : IsOpenEmbedding E := .of_continuous_injective_isOpenMap hE hinj <|
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id injective_id
      (fun q => by
        obtain ⟨φ, hφ⟩ := TopManifold.SolidTorusGluing.exists_chart_circle_prod_complex (unpolar q)
        exact ⟨(TubeTorus.isOpenEmbedding_unpolar.toOpenPartialHomeomorph _).trans φ, trivial, hφ⟩)
      (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) hE hinj
  have hEc : tubeCore σ ⊆ (range E)ᶜ := by
    rintro y hy ⟨⟨t, s⟩, rfl⟩
    simp only [E] at hy
    split_ifs at hy
    · exact hHc _ (hcore ▸ hy)
    · obtain ⟨z, hz⟩ := hy
      exact hout _ ⟨_, by simp [SolidTorus.openPart, SolidTorus.core], hz⟩
    · exact hGc _ hy
  -- slide the inner torus onto the outer one
  obtain ⟨φ, hφ, hφE⟩ := exists_isIsotopicToIdRel_slide hEo
  have hφ' := hφ.mono hEc
  refine ⟨φ, hφ', ?_⟩
  have hE0 : ∀ t, E (t, 0) = Ψ (t, 0) := fun t => by simp [E, hu₀]
  have hE1 : ∀ t, E (t, 1) = Ψ (t, 1) := fun t => by simp [E]
  rw [← range_comp]
  refine range_eq_of_boundary_eq ⟨φ ∘ f, φ.isOpenEmbedding.comp hf,
    fun p => congrArg φ (hfσ p)⟩ hτ ?_ ?_
  · rw [← range_comp, ← range_comp]
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨t, ht⟩ := hΨ1'.superset ⟨v, rfl⟩
      refine ⟨u₀ t, ?_⟩
      show τ (SolidTorus.boundaryMap _) = φ (σ (SolidTorus.boundaryMap v))
      rw [← show Ψ (t, 1) = σ (SolidTorus.boundaryMap v) from ht, ← hE1,
        hφE, hE0, hu₀, hH0]
    · rintro ⟨v, rfl⟩
      obtain ⟨t, ht⟩ := hΨ0'.superset ⟨v, rfl⟩
      refine ⟨u₁ t, ?_⟩
      show φ (σ (SolidTorus.boundaryMap _)) = τ (SolidTorus.boundaryMap v)
      rw [← hG0, ← hu₁, ← hE1, hφE, hE0]
      exact ht
  · refine nonempty_inter_openPart ?_
    rw [← hcore, tubeCore, comp_assoc, range_comp]
    exact EqOn.image_eq_self fun y hy => apply_of_isIsotopicToIdRel hφ' hy

/-- **Tubes about one core.** Two tubes about one core have one image after an isotopy relative
to the core. -/
theorem exists_isotopy_image_range {τ τ' : SolidTorus → X} (hτ : IsTube τ) (hτ' : IsTube τ')
    (hcore : tubeCore τ = tubeCore τ') :
    ∃ φ : X ≃ₜ X, IsIsotopicToIdRel (tubeCore τ) φ ∧ φ '' range τ = range τ' := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨g, hg, hgτ⟩ := id hτ'
  have hO : univ ×ˢ {(0 : ℂ)} ⊆ f ⁻¹' (τ' '' SolidTorus.openPart) := by
    rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
    obtain ⟨z', hz'⟩ := hcore.subset ⟨z, rfl⟩
    exact ⟨_, by simp [SolidTorus.openPart, SolidTorus.core], hz'.trans (hfτ _)⟩
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ)))
    ((CoreExterior.isOpen_image_openPart hτ').preimage hf.continuous) hO
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set d := min 1 δ
  have hd : 0 < d := lt_min one_pos hδ
  -- the small tube is the image of the first under a radial open embedding into the small disc
  let b : ℂ → ℂ := fun w => (d : ℂ) * (Homeomorph.unitBall w : ℂ)
  have hb : IsOpenEmbedding b :=
    (Homeomorph.mulLeft₀ (d : ℂ) (Complex.ofReal_ne_zero.2 hd.ne')).isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hbd : ∀ w, ‖b w‖ < d := fun w => by
    have := mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_lt_of_lt_one_right hd this
  set c := d * (Real.sqrt 2)⁻¹
  have hc : 0 < c := by positivity
  have hc1 : c < 1 := (mul_lt_of_lt_one_right hd
    (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)).trans_le (min_le_left _ _)
  have hbc : ∀ z : Circle, b z = (c : ℂ) * z := fun z => by
    show (d : ℂ) * ((Real.sqrt (1 + ‖(z : ℂ)‖ ^ 2))⁻¹ • (z : ℂ)) = _
    simp [c, Circle.norm_coe, one_add_one_eq_two, mul_assoc, Complex.real_smul]
  let σ : SolidTorus → X := fun p => f (p.1, b p.2)
  have hσ : IsTube σ := ⟨fun q => f (q.1, b q.2), hf.comp (IsOpenEmbedding.id.prodMap hb),
    fun _ => rfl⟩
  have hσcore : tubeCore σ = tubeCore τ :=
    congrArg range (funext fun z => by
      simp [σ, b, hfτ, SolidTorus.core])
  obtain ⟨ψ, hψ, hψσ⟩ := exists_isotopy_image_range_of_subset
    (f := fun q => f (q.1, b q.2)) (σ := σ) (τ := τ') (hf.comp (IsOpenEmbedding.id.prodMap hb)) hg
    (fun _ => rfl) hgτ (hσcore.trans hcore) (by
      rintro _ ⟨q, rfl⟩
      exact huv ⟨hu (mem_univ _), hδv (mem_ball_zero_iff.2 ((hbd _).trans_le (min_le_right _ _)))⟩)
  -- slide the tube radially onto the smaller one
  have hL : Real.log c ≠ 0 := (Real.log_neg hc hc1).ne
  let E : Torus × ℝ → X := fun q => f (unpolar (q.1, -Real.log c * q.2 + Real.log c))
  have hE : IsOpenEmbedding E := (hf.comp TubeTorus.isOpenEmbedding_unpolar).comp
    (IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ _ (neg_ne_zero.2 hL)).trans
      (Homeomorph.addRight (Real.log c))).isOpenEmbedding)
  obtain ⟨φ, hφ, hφE⟩ := exists_isIsotopicToIdRel_slide hE
  have hφ' := hφ.mono (subset_compl_iff_disjoint_right.2 (disjoint_left.2 fun y hy ⟨q, hq⟩ =>
    apply_unpolar_notMem_tubeCore hf.injective hfτ _ (hq ▸ hy)) : tubeCore τ ⊆ (range E)ᶜ)
  have hbdry : ∀ t, φ (τ (SolidTorus.boundaryMap t)) = σ (SolidTorus.boundaryMap t) := fun t => by
    rw [← unpolar_zero hfτ, show f (unpolar (t, 0)) = E (t, 1) by simp [E], hφE]
    simp [E, σ, hbc, unpolar, SolidTorus.boundaryMap, -Complex.ofReal_exp, Real.exp_log hc]
  have hφτ : φ '' range τ = range σ := by
    rw [← range_comp]
    refine range_eq_of_boundary_eq ⟨φ ∘ f, φ.isOpenEmbedding.comp hf,
      fun p => congrArg φ (hfτ p)⟩ hσ ?_ (nonempty_inter_openPart ?_)
    · rw [← range_comp, ← range_comp]
      exact congrArg range (funext hbdry)
    · rw [hσcore, tubeCore, comp_assoc, range_comp]
      exact EqOn.image_eq_self fun y hy => apply_of_isIsotopicToIdRel hφ' hy
  exact ⟨φ.trans ψ, hφ'.trans (hσcore ▸ hψ),
    by rw [show ⇑(φ.trans ψ) = ψ ∘ φ from rfl, image_comp, hφτ, hψσ]⟩

end Manifold3.SeifertIsotopy

end
