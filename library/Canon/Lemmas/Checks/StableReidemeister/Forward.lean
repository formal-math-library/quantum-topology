/-
Stably equivalent links have stably Reidemeister equivalent diagrams.
-/
import Canon.Lemmas.Checks.StableReidemeister.Domain
import Canon.Lemmas.Checks.StableReidemeister.Links
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.Fibred.GeneralPosition

/-!
# From links to diagrams

Each generating move of stable equivalence of links in thickened surfaces leads to related
diagrams.
-/

open Set Function Diagram Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

section Joined

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Joined systems of curves run through the same components of the manifold. -/
theorem Joined.mem_connectedComponent {c c' : Fin n → ℝ → M} (h : Joined I c c') (i : Fin n)
    (t : ℝ) : c' i t ∈ connectedComponent (c i t) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨C, hC, rfl, rfl⟩ := h
  have h1 : Continuous fun u : ℝ => C u i (2 * Real.pi * (t / (2 * Real.pi))) :=
    (hC.1 i).continuous.comp (continuous_id.prodMk continuous_const)
  rw [mul_div_cancel₀ t hpi] at h1
  exact (isPreconnected_range h1).subset_connectedComponent ⟨0, rfl⟩ ⟨1, rfl⟩

/-- **General position.**  Every system of disjoint embedded closed curves in the interior of a
thickened oriented surface is joined to one which has a marked diagram as its projection. -/
theorem exists_joined_isMarkedShadow [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M)
    {c : Fin n → ℝ → M × unitInterval}
    (hc : IsCoreSystem (I.prod (𝓡∂ 1)) fun i s => c i (2 * Real.pi * s)) :
    ∃ (c' : Fin n → ℝ → M × unitInterval) (D : MarkedDiagram I M n),
      Joined (I.prod (𝓡∂ 1)) c c' ∧ D.IsMarkedShadow (thick o) Prod.fst c' := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨C, hC, h₀, hreg⟩ := exists_isCoreFamily_isRegularOver (isFibred_thick hE o) hc
  have h₁ : (fun i s => C 1 i (2 * Real.pi * s / (2 * Real.pi))) = C 1 := by
    funext i s
    rw [mul_div_cancel_left₀ s hpi]
  have hj : Joined (I.prod (𝓡∂ 1)) c fun i t => C 1 i (t / (2 * Real.pi)) :=
    joined_of_isCoreFamily hC (fun i s => congrFun (congrFun h₀ i) s)
      fun i s => (congrFun (congrFun h₁ i) s).symm
  obtain ⟨D, hD⟩ := IsRegularOver.exists_isMarkedShadow
    (c := fun i t => C 1 i (t / (2 * Real.pi))) hE (isFibred_thick hE o)
    (isIBundle I M).isSectioned hj.right (h₁.symm ▸ hreg)
  exact ⟨_, D, hj, hD⟩

end Joined

namespace DiagramPair

variable {X Y : DiagramPair} {P Q : Virtual.SurfaceLink}

/-- A diagram of a link draws it. -/
theorem IsDiagramOf.draws (h : X.IsDiagramOf P) : X.Draws P := by
  obtain ⟨f, hf, e, hD⟩ := h
  exact ⟨f, hf, e, _, joined_refl (isCoreSystem_reindex (isCoreSystem_link P.link fun i t =>
    isInteriorPoint_thick_iff.2 ⟨BoundarylessManifold.isInteriorPoint, P.mem_interior i t⟩) e), hD⟩

/-- **Every link has a diagram**, after an isotopy. -/
theorem exists_isDiagramOf (P : Virtual.SurfaceLink) :
    ∃ (X : DiagramPair) (Q : Virtual.SurfaceLink), P.IsIsotopic Q ∧ X.IsDiagramOf Q := by
  have hint : ∀ i t, (P.model.prod (𝓡∂ 1)).IsInteriorPoint (P.link i t) := fun i t =>
    isInteriorPoint_thick_iff.2 ⟨BoundarylessManifold.isInteriorPoint, P.mem_interior i t⟩
  obtain ⟨c, D, hc, hD⟩ := exists_joined_isMarkedShadow P.finrank_eq P.orientation
    (isCoreSystem_link P.link hint)
  obtain ⟨Z, Φ, hΦ⟩ := exists_compactSurface P
  let L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n := linkOf hc.right
  have h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun i t =>
    (isInteriorPoint_thick_iff.1 (hc.right.isInteriorPoint_of_two_pi i t)).2
  have h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x := fun x => by
    obtain ⟨i, t, h⟩ := P.meets x
    exact ⟨i, t, connectedComponent_eq h ▸ hc.mem_connectedComponent i t⟩
  refine ⟨⟨Z, P.n, imageDiagram finrank_euclideanSpace_fin (isOrientedEmbedding_diffeomorph hΦ) D⟩,
    P.withLink L h₁ h₂, ⟨L, h₁, h₂, ⟨Equiv.refl _, Joined.isotopicB hc⟩, rfl⟩, Φ.symm,
    isOrientedEmbedding_diffeomorph hΦ.diffeomorph_symm, Equiv.refl _, ?_⟩
  have h3 : imageDiagram P.finrank_eq (isOrientedEmbedding_diffeomorph hΦ.diffeomorph_symm)
      (imageDiagram finrank_euclideanSpace_fin (isOrientedEmbedding_diffeomorph hΦ) D) = D :=
    MarkedDiagram.ext (fun i t => Φ.symm_apply_apply (D i t)) fun _ _ => Iff.rfl
  exact h3.symm ▸ hD

/-- A diagram which draws a link draws all isotopic links. -/
theorem Draws.of_isIsotopic (h : P.IsIsotopic Q) (hX : X.Draws Q) : X.Draws P := by
  obtain ⟨L, h₁, h₂, ⟨σ, hσ⟩, rfl⟩ := h
  obtain ⟨f, hf, e, c, hc, hD⟩ := hX
  have h3 := joined_of_isotopicB (fun i t => P.mem_interior (σ i) t) h₁ hσ
  exact ⟨f, hf, e.trans σ, c, (h3.reindex e).trans hc, hD⟩

/-- A diagram which draws a link draws its image under a diffeomorphism of product form. -/
theorem Draws.of_isProductIsomorphic (h : P.IsProductIsomorphic Q) (hX : X.Draws P) :
    X.Draws Q := by
  obtain ⟨φ, hn, hφ, hl⟩ := h
  obtain ⟨f, hf, e, c, hc, hD⟩ := hX
  have hφ' := isOrientedEmbedding_diffeomorph hφ
  have h1 := hc.map hφ'
  refine ⟨φ ∘ f, hφ'.comp hf, e.trans (finCongr hn), fun i s => Prod.map φ id (c i s), ?_,
    hφ'.isMarkedShadow P.finrank_eq Q.finrank_eq hc.right hD⟩
  have h2 : (fun i => Q.link ((e.trans (finCongr hn)) i)) =
      fun i s => (Prod.map φ id (P.link (e i) s) : Q.S × unitInterval) :=
    funext fun i => funext fun s => hl (e i) s
  rw [h2]
  exact h1

/-- **Destabilisation.**  A link and the link obtained by cutting the surface along a curve which
misses the projection are drawn by one diagram, on a compact surface in the complement of the
curve. -/
theorem exists_draws_of_isVerticalDestabilisation (h : P.IsVerticalDestabilisation Q) :
    ∃ X : DiagramPair, X.Draws P ∧ X.Draws Q := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨c, g, hn, ⟨hsrc, -, hg⟩, hmiss, hl⟩ := h
  have hmem : ∀ i t, (P.link i t).1 ∈ g.source := fun i t => hsrc ▸ hmiss i t
  -- the complement of the curve, over the half-plane
  let U : TopologicalSpace.Opens P.S := ⟨g.source, g.open_source⟩
  have hbU : BoundarylessManifold P.model U :=
    ⟨fun _ =>
      P.model.isInteriorPoint_iff_isInteriorPoint_val.2 BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨M, _, _, _, o, Φ, hΦ⟩ :=
    Manifold.exists_overHalfSpace P.finrank_eq (P.orientation.restrictOpens U)
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : SecondCountableTopology P.H := P.model.secondCountableTopology
  have : SecondCountableTopology P.S := ChartedSpace.secondCountable_of_sigmaCompact P.H P.S
  have : SecondCountableTopology M := Φ.toHomeomorph.symm.secondCountableTopology
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun y =>
    ((Φ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2 (hbU.isInteriorPoint' _)⟩
  have hval : IsOrientedEmbedding (P.orientation.restrictOpens U) P.orientation
      (Subtype.val : U → P.S) :=
    ⟨contMDiff_subtype_val, Subtype.val_injective, P.orientation.restrictOpens_preserves U⟩
  have hgval : IsOrientedEmbedding (P.orientation.restrictOpens U) Q.orientation
      (g ∘ (Subtype.val : U → P.S)) := by
    have h1 : ∀ x : U, ContMDiffAt P.model Q.model ∞ g x := fun x =>
      g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds x.2)
    exact ⟨fun x => (h1 x).comp x (hval.contMDiff x), fun x y hxy =>
      Subtype.ext (g.toOpenPartialHomeomorph.injOn x.2 y.2 hxy), fun x =>
      (hg x x.2).comp (hval.preserves x) ((h1 x).mdifferentiableAt (by simp))
        (hval.mdifferentiableAt x)⟩
  have hΦ' := isOrientedEmbedding_diffeomorph hΦ.diffeomorph_symm
  -- a compact surface which contains the projection
  let q : Fin P.n → ℝ → M := fun i t => Φ ⟨(P.link i t).1, hmem i t⟩
  have hq : ∀ i, Continuous (q i) := fun i => Φ.continuous.comp
    ((continuous_fst.comp (P.link.contMDiff i).continuous).subtype_mk _)
  have hqp : ∀ i, Periodic (q i) (2 * Real.pi) := fun i t =>
    congrArg Φ (Subtype.ext (congrArg Prod.fst (P.link.periodic i t)))
  obtain ⟨W, j, hj, hK⟩ := exists_isOrientedEmbedding_of_isCompact o
    (isCompact_iUnion fun i => (isCompact_Icc (a := 0) (b := 2 * Real.pi)).image (hq i))
  have hfP : IsOrientedEmbedding W.orientation P.orientation (Subtype.val ∘ Φ.symm ∘ j) :=
    hval.comp (hΦ'.comp hj)
  have hfQ : IsOrientedEmbedding W.orientation Q.orientation
      ((g ∘ Subtype.val) ∘ Φ.symm ∘ j) := hgval.comp (hΦ'.comp hj)
  -- the link comes from this surface
  have hint : ∀ i t, (P.model.prod (𝓡∂ 1)).IsInteriorPoint (P.link i t) := fun i t =>
    isInteriorPoint_thick_iff.2 ⟨BoundarylessManifold.isInteriorPoint, P.mem_interior i t⟩
  obtain ⟨c₁, hc₁, hlift⟩ := hfP.thicken.exists_isCoreSystem (isCoreSystem_link P.link hint)
    fun i s => by
      obtain ⟨t, ht, hst⟩ := (hqp i).exists_mem_Ico₀ Real.two_pi_pos (2 * Real.pi * s)
      obtain ⟨w, hw, hjw⟩ := hK (mem_iUnion.2 ⟨i, t, Ico_subset_Icc_self ht, hst.symm⟩)
      refine ⟨(w, (P.link i (2 * Real.pi * s)).2),
        isInteriorPoint_thick_iff.2 ⟨hw, P.mem_interior i _⟩, Prod.ext ?_ rfl⟩
      show ((Φ.symm (j w) : U) : P.S) = _
      rw [hjw, Φ.symm_apply_apply]
  have h2 : (fun i s => c₁ i (2 * Real.pi * s / (2 * Real.pi))) = c₁ := by
    funext i s
    rw [mul_div_cancel_left₀ s hpi]
  obtain ⟨c', D, hc', hD⟩ := exists_joined_isMarkedShadow finrank_euclideanSpace_fin W.orientation
    (c := fun i t => c₁ i (t / (2 * Real.pi))) (by rw [h2]; exact hc₁)
  have hlift' : ∀ i t, (Prod.map (Subtype.val ∘ Φ.symm ∘ j) id (c₁ i (t / (2 * Real.pi))) :
      P.S × unitInterval) = P.link i t := fun i t => by
    rw [hlift, mul_div_cancel₀ t hpi]
  refine ⟨⟨W, P.n, D⟩, ⟨_, hfP, Equiv.refl _, _, ?_, hfP.isMarkedShadow finrank_euclideanSpace_fin
    P.finrank_eq hc'.right hD⟩, ⟨_, hfQ, finCongr hn, _, ?_, hfQ.isMarkedShadow
    finrank_euclideanSpace_fin Q.finrank_eq hc'.right hD⟩⟩
  · have h3 := hc'.map hfP
    simp only [hlift'] at h3
    exact h3
  · have h3 := hc'.map hfQ
    have h4 : (fun i t => (Prod.map ((g ∘ Subtype.val) ∘ Φ.symm ∘ j) id
        (c₁ i (t / (2 * Real.pi))) : Q.S × unitInterval)) = fun i => Q.link (finCongr hn i) := by
      funext i t
      refine Eq.trans ?_ (hl i t).symm
      rw [← hlift' i t]
      rfl
    rw [h4] at h3
    exact h3

/-- **Stably equivalent links have equivalent diagrams.**  Diagrams which draw stably equivalent
links in thickened surfaces are stably Reidemeister equivalent. -/
theorem stablyEquivalent_of_orientedStablyEquivalent (h : P.OrientedStablyEquivalent Q)
    (hX : X.Draws P) (hY : Y.Draws Q) : StablyEquivalent X Y := by
  induction h generalizing X Y with
  | rel P Q h =>
    rcases h with h | h | h
    · exact .rel _ _ (hX.related (hY.of_isIsotopic h))
    · exact .rel _ _ ((hX.of_isProductIsomorphic h).related hY)
    · obtain ⟨Z, h1, h2⟩ := exists_draws_of_isVerticalDestabilisation h
      exact .trans _ _ _ (.rel _ _ (hX.related h1)) (.rel _ _ (h2.related hY))
  | refl P => exact .rel _ _ (hX.related hY)
  | symm P Q _ ih => exact .symm _ _ (ih hY hX)
  | trans P R Q _ _ ih₁ ih₂ =>
    obtain ⟨Z, R', h1, h2⟩ := exists_isDiagramOf R
    exact .trans _ _ _ (ih₁ hX (h2.draws.of_isIsotopic h1)) (ih₂ (h2.draws.of_isIsotopic h1) hY)

end DiagramPair

end Checks.StableReidemeister
