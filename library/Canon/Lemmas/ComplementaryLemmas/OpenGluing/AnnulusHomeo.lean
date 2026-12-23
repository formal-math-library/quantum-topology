/-
Pieces of Riemann surfaces are determined by their genus and the number of their holes.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Pieces
import Canon.Lemmas.FloerAnalysis.Stab.SewingType
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Genus
import Canon.Lemmas.Surface.DiscTheorem

/-!
# Annuli in Riemann surfaces

What is left of a component of a Riemann surface without the holes is determined by the genus and
the number of holes, up to a homeomorphism with the boundary circles as prescribed.  In particular
any two annuli are homeomorphic.

* `ComplementaryLemmas.GluingStage.exists_pieceHomeo`: the general case.
* `ComplementaryLemmas.GluingStage.exists_annulusHomeo`: annuli.
-/

open Function Set Topology Metric

noncomputable section

namespace ComplementaryLemmas.GluingStage

open FloerAnalysis.Stab StableMappingClass.Moduli.PolygonModel

variable {X X' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X']
  [ChartedSpace ℂ X'] {n n' : ℕ}

/-- Surfaces without boundary of the same genus are Hausdorff and homeomorphic. -/
theorem nonempty_homeomorph_of_hasGenus {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] {g : ℕ} (hS : ∀ x : S, Surface.IsPlanarAt x)
    (hS' : ∀ x : S', Surface.IsPlanarAt x) (h : Surface.HasGenus S g)
    (h' : Surface.HasGenus S' g) : T2Space S' ∧ Nonempty (S ≃ₜ S') := by
  obtain ⟨B, hB, ⟨e⟩⟩ := h
  obtain ⟨B', hB', ⟨e'⟩⟩ := h'
  have h1 := holes_eq_zero_of_forall_isPlanarAt B fun x =>
    (Surface.isPlanarAt_homeomorph_iff e.symm).1 (hS _)
  have h1' := holes_eq_zero_of_forall_isPlanarAt B' fun x =>
    (Surface.isPlanarAt_homeomorph_iff e'.symm).1 (hS' _)
  have : T2Space B'.Carrier := inferInstanceAs (T2Space (Subtype _))
  obtain ⟨g₁, k, p, q, r⟩ := B
  obtain ⟨g₂, k', p', q', r'⟩ := B'
  obtain rfl : g₁ = g := hB
  obtain rfl : g₂ = g₁ := hB'
  exact ⟨e'.symm.t2Space,
    ⟨e.trans ((carrierHomeomorph _ h1).trans ((carrierHomeomorph _ h1').symm.trans e'.symm))⟩⟩

/-- The centre of a hole lies in the component of any of its points. -/
theorem point_mem_connectedComponent (c : BoundaryCoordinates X n) {x a : X} {i : Fin n}
    (ha : a ∈ connectedComponent x) (hi : a ∈ (c.coord i).symm '' ball 0 1) :
    c.point i ∈ connectedComponent x := by
  rw [connectedComponent_eq ha]
  refine IsPreconnected.subset_connectedComponent ((convex_ball _ _).isPreconnected.image _
    ((c.coord i).continuousOn_symm.mono (ball_subset_closedBall.trans (c.closedBall_subset i)))) hi
    ⟨0, mem_ball_self one_pos, ?_⟩
  rw [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)]

/-- A hole in a component extends to an open embedding of the plane into the component. -/
theorem exists_planeChart_component (c : BoundaryCoordinates X n) {x : X} {i : Fin n}
    (hi : c.point i ∈ connectedComponent x) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → connectedComponent x, IsOpenEmbedding D ∧
      (↑) '' (D '' ball 0 1) = (c.coord i).symm '' ball 0 1 ∧
      (↑) '' (D '' sphere 0 1) = (c.coord i).symm '' sphere 0 1 := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨D, hD, hb, hs⟩ := exists_planeChart c i
  have hr : range D ⊆ connectedComponent x := by
    rw [connectedComponent_eq hi]
    refine (isPreconnected_range hD.continuous).subset_connectedComponent ?_
    have h0 : c.point i ∈ (c.coord i).symm '' ball 0 1 := ⟨0, mem_ball_self one_pos, by
      rw [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)]⟩
    rw [← hb] at h0
    exact image_subset_range _ _ h0
  refine ⟨fun v => ⟨D v, hr (mem_range_self v)⟩,
    .of_comp _ isOpen_connectedComponent.isOpenEmbedding_subtypeVal hD, ?_, ?_⟩
  · rw [← hb, image_image]
  · rw [← hs, image_image]

/-- Different holes have disjoint closures. -/
theorem disjoint_charts {c : BoundaryCoordinates X n} {x : X} {i j : Fin n}
    {D D' : EuclideanSpace ℝ (Fin 2) → connectedComponent x}
    (hb : (↑) '' (D '' ball 0 1) = (c.coord i).symm '' ball 0 1)
    (hs : (↑) '' (D '' sphere 0 1) = (c.coord i).symm '' sphere 0 1)
    (hb' : (↑) '' (D' '' ball 0 1) = (c.coord j).symm '' ball 0 1)
    (hs' : (↑) '' (D' '' sphere 0 1) = (c.coord j).symm '' sphere 0 1) (hij : i ≠ j) :
    Disjoint (D '' closedBall 0 1) (D' '' closedBall 0 1) := by
  rw [← disjoint_image_iff Subtype.val_injective, ← ball_union_sphere, image_union, image_union,
    image_union, image_union, hb, hs, hb', hs', ← image_union, ← image_union, ball_union_sphere]
  exact c.pairwise_disjoint hij

/-- The boundary circle of a hole in a component. -/
theorem exists_boundaryCircle (c : BoundaryCoordinates X n) {x : X} {i : Fin n}
    [T2Space (connectedComponent x)] {S : Set (connectedComponent x)}
    (hS : (↑) '' S = (c.coord i).symm '' sphere 0 1) :
    ∃ b : Circle → connectedComponent x, IsEmbedding b ∧ range b = S ∧
      ∀ ζ, (b ζ : X) = c.boundaryParam i ζ := by
  have hr : range (c.boundaryParam i) = (↑) '' S := by
    rw [hS]
    ext y
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨(ζ : ℂ)⁻¹, mem_sphere_zero_iff_norm.2 (norm_inv_circle ζ), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w⁻¹, mem_sphere_zero_iff_norm.2 (by
        rw [norm_inv, mem_sphere_zero_iff_norm.1 hw, inv_one])⟩,
        congrArg (c.coord i).symm (inv_inv w)⟩
  have hm : ∀ ζ, c.boundaryParam i ζ ∈ connectedComponent x := fun ζ => by
    obtain ⟨a, -, ha⟩ := hr ▸ mem_range_self ζ
    exact ha ▸ a.2
  have ht : ∀ ζ : Circle, (ζ : ℂ)⁻¹ ∈ (c.coord i).target := fun ζ =>
    c.closedBall_subset i (mem_closedBall_zero_iff.2 (norm_inv_circle ζ).le)
  have hc : Continuous (c.boundaryParam i) := (c.coord i).continuousOn_symm.comp_continuous
    (continuous_subtype_val.inv₀ fun ζ => Circle.coe_ne_zero ζ) ht
  have hinj : Injective (c.boundaryParam i) := fun ζ ζ' h =>
    Circle.ext (inv_injective ((c.coord i).symm.injOn (ht ζ) (ht ζ') h))
  refine ⟨fun ζ => ⟨_, hm ζ⟩, ((hc.subtype_mk hm).isClosedEmbedding fun ζ ζ' h =>
    hinj (congrArg Subtype.val h)).isEmbedding, ?_, fun ζ => rfl⟩
  refine Subtype.val_injective.image_injective ?_
  rw [← hr, ← range_comp]
  rfl

/-- The image of the closed disc under an embedding of the plane. -/
theorem closure_image_ball {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : Continuous D) :
    closure (D '' ball 0 1) = D '' closedBall 0 1 := by
  rw [← closure_ball _ one_ne_zero]
  refine (image_closure_of_isCompact ?_ hD.continuousOn).symm
  rw [closure_ball _ one_ne_zero]
  exact isCompact_closedBall _ _

/-- What a component has left outside the holes. -/
theorem mem_surface_iff {c : BoundaryCoordinates X n} {k : ℕ} {x : X} {s : Fin k → Fin n}
    (h : ∀ l, c.point l ∈ connectedComponent x ↔ l ∈ range s)
    {D : Fin k → EuclideanSpace ℝ (Fin 2) → connectedComponent x}
    (hb : ∀ l, (↑) '' (D l '' ball 0 1) = (c.coord (s l)).symm '' ball 0 1)
    (a : connectedComponent x) : a.1 ∈ c.surface ↔ ∀ l, a ∉ D l '' ball 0 1 := by
  refine ⟨fun ha l hl => ha (s l) (hb l ▸ mem_image_of_mem _ hl), fun ha i hi => ?_⟩
  obtain ⟨l, rfl⟩ := (h i).1 (point_mem_connectedComponent c a.2 hi)
  rw [← hb, Subtype.val_injective.mem_set_image] at hi
  exact ha l hi

/-- Components of the same genus with the same number of holes are homeomorphic by a map that
carries holes to holes, with the boundary circles as prescribed. -/
theorem exists_componentHomeo {c : BoundaryCoordinates X n} {c' : BoundaryCoordinates X' n'}
    {g k : ℕ} {x : X} {x' : X'} {s : Fin k → Fin n} {s' : Fin k → Fin n'} (hs : Injective s)
    (hs' : Injective s') (h0 : Surface.HasGenus (connectedComponent x) g)
    (h0' : Surface.HasGenus (connectedComponent x') g)
    (h : ∀ l, c.point l ∈ connectedComponent x ↔ l ∈ range s)
    (h' : ∀ l, c'.point l ∈ connectedComponent x' ↔ l ∈ range s') :
    ∃ (T : connectedComponent x ≃ₜ connectedComponent x') (ψ : Fin k → (Circle ≃ₜ Circle)),
      (∀ a, (T a).1 ∈ c'.surface ↔ a.1 ∈ c.surface) ∧
      ∀ l ζ, ∃ a, a.1 = c.boundaryParam (s l) ζ ∧
        (T a).1 = c'.boundaryParam (s' l) (ψ l ζ) := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have := ChartedSpace.locallyConnectedSpace ℂ X'
  have hplan : ∀ a : connectedComponent x, Surface.IsPlanarAt a := fun a =>
    (isPlanarAt_of_chartedSpace a.1).comap isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have hplan' : ∀ a : connectedComponent x', Surface.IsPlanarAt a := fun a =>
    (isPlanarAt_of_chartedSpace a.1).comap isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  obtain ⟨_, ⟨e⟩⟩ := nonempty_homeomorph_of_hasGenus hplan hplan' h0 h0'
  have : T2Space (connectedComponent x) := e.symm.t2Space
  have : ConnectedSpace (connectedComponent x') :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  choose D hD hDb hDs using fun l => exists_planeChart_component c ((h (s l)).2 (mem_range_self l))
  choose D' hD' hDb' hDs' using fun l =>
    exists_planeChart_component c' ((h' (s' l)).2 (mem_range_self l))
  have hdisj : Pairwise fun i j =>
      Disjoint ((e ∘ D i) '' closedBall 0 1) ((e ∘ D j) '' closedBall 0 1) := fun i j hij => by
    simp only [image_comp]
    exact (disjoint_image_iff e.injective).2
      (disjoint_charts (hDb i) (hDs i) (hDb j) (hDs j) (hs.ne hij))
  obtain ⟨f, hf, -⟩ := Surface.exists_homeomorph_discs hplan'
    (fun l => e.isOpenEmbedding.comp (hD l)) hD' hdisj (fun i j hij =>
      disjoint_charts (hDb' i) (hDs' i) (hDb' j) (hDs' j) (hs'.ne hij)) (P := ∅) (P' := ∅)
    (fun l => by rw [Finset.coe_empty]; exact disjoint_bot_right)
    (fun l => by rw [Finset.coe_empty]; exact disjoint_bot_right) rfl
  let T := e.trans f
  have hTb : ∀ l, T '' (D l '' ball 0 1) = D' l '' ball 0 1 := fun l => by
    rw [← hf l, image_comp]
    exact image_comp f e _
  have hTs : ∀ l, T '' (D l '' sphere 0 1) = D' l '' sphere 0 1 := fun l => by
    rw [← closedBall_sdiff_ball, image_sdiff (hD l).injective, image_sdiff T.injective,
      image_sdiff (hD' l).injective, hTb, ← closure_image_ball (hD l).continuous,
      ← closure_image_ball (hD' l).continuous, ← hTb, T.image_closure]
  choose b hb hbr hbp using fun l => exists_boundaryCircle c (hDs l)
  choose b' hb' hbr' hbp' using fun l => exists_boundaryCircle c' (hDs' l)
  have hr : ∀ l, range (T ∘ b l) = range (b' l) := fun l => by
    rw [range_comp, hbr, hbr', hTs]
  refine ⟨T, fun l => ((T.isEmbedding.comp (hb l)).toHomeomorph.trans
    (Homeomorph.setCongr (hr l))).trans (hb' l).toHomeomorph.symm, fun a => ?_, fun l ζ =>
      ⟨b l ζ, hbp l ζ, ?_⟩⟩
  · rw [mem_surface_iff h' hDb', mem_surface_iff h hDb]
    exact forall_congr' fun l => by rw [← hTb, T.injective.mem_set_image]
  · rw [← hbp']
    exact congrArg Subtype.val
      (congrArg Subtype.val ((hb' l).toHomeomorph.apply_symm_apply ⟨T (b l ζ), _⟩)).symm

/-- **Pieces of surfaces.** What is left of a component of a surface without the holes is
determined by the genus and the number of holes. -/
theorem exists_pieceHomeo {c : BoundaryCoordinates X n} {c' : BoundaryCoordinates X' n'} {g k : ℕ}
    {x : X} {x' : X'} {s : Fin k → Fin n} {s' : Fin k → Fin n'} (hs : Injective s)
    (hs' : Injective s') (h0 : Surface.HasGenus (connectedComponent x) g)
    (h0' : Surface.HasGenus (connectedComponent x') g)
    (h : ∀ l, c.point l ∈ connectedComponent x ↔ l ∈ range s)
    (h' : ∀ l, c'.point l ∈ connectedComponent x' ↔ l ∈ range s') :
    ∃ (Φ : X → X') (Ψ : X' → X) (ψ : Fin k → (Circle ≃ₜ Circle)),
      BijOn Φ (connectedComponent x ∩ c.surface) (connectedComponent x' ∩ c'.surface) ∧
      InvOn Ψ Φ (connectedComponent x ∩ c.surface) (connectedComponent x' ∩ c'.surface) ∧
      ContinuousOn Φ (connectedComponent x) ∧ ContinuousOn Ψ (connectedComponent x') ∧
      ∀ l ζ, Φ (c.boundaryParam (s l) ζ) = c'.boundaryParam (s' l) (ψ l ζ) := by
  obtain ⟨T, ψ, hT, hψ⟩ := exists_componentHomeo hs hs' h0 h0' h h'
  let Φ : X → X' := extend Subtype.val (fun a => (T a : X')) fun _ => x'
  let Ψ : X' → X := extend Subtype.val (fun b => (T.symm b : X)) fun _ => x
  have hΦ : ∀ a : connectedComponent x, Φ a = T a := Subtype.val_injective.extend_apply _ _
  have hΨ : ∀ b : connectedComponent x', Ψ b = T.symm b := Subtype.val_injective.extend_apply _ _
  have hinv : InvOn Ψ Φ (connectedComponent x ∩ c.surface) (connectedComponent x' ∩ c'.surface) :=
    ⟨fun a ha => by rw [hΦ ⟨a, ha.1⟩, hΨ, T.symm_apply_apply],
      fun b hb => by rw [hΨ ⟨b, hb.1⟩, hΦ, T.apply_symm_apply]⟩
  refine ⟨Φ, Ψ, ψ, hinv.bijOn (fun a ha => ?_) fun b hb => ?_, hinv, ?_, ?_, fun l ζ => ?_⟩
  · rw [hΦ ⟨a, ha.1⟩]
    exact ⟨(T _).2, (hT _).2 ha.2⟩
  · rw [hΨ ⟨b, hb.1⟩]
    exact ⟨(T.symm _).2, (hT _).1 (by rw [T.apply_symm_apply]; exact hb.2)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp T.continuous).congr fun a => (hΦ a).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp T.symm.continuous).congr fun b => (hΨ b).symm
  · obtain ⟨a, ha, h1⟩ := hψ l ζ
    rw [← ha, hΦ, h1]

/-- **Annuli in surfaces.** Any two annuli are homeomorphic, with the boundary circles as
prescribed. -/
theorem exists_annulusHomeo {c : BoundaryCoordinates X n} {c' : BoundaryCoordinates X' n'}
    {i j : Fin n} {i' j' : Fin n'} (hij : i ≠ j) (hij' : i' ≠ j')
    (h0 : Surface.HasGenus (connectedComponent (c.point i)) 0)
    (h0' : Surface.HasGenus (connectedComponent (c'.point i')) 0)
    (h : ∀ k, c.point k ∈ connectedComponent (c.point i) ↔ k = i ∨ k = j)
    (h' : ∀ k, c'.point k ∈ connectedComponent (c'.point i') ↔ k = i' ∨ k = j') :
    ∃ (Φ : X → X') (Ψ : X' → X) (ψ₁ ψ₂ : Circle ≃ₜ Circle),
      BijOn Φ (piece c i) (piece c' i') ∧ InvOn Ψ Φ (piece c i) (piece c' i') ∧
      ContinuousOn Φ (piece c i) ∧ ContinuousOn Ψ (piece c' i') ∧
      (∀ ζ, Φ (c.boundaryParam i ζ) = c'.boundaryParam i' (ψ₁ ζ)) ∧
      ∀ ζ, Φ (c.boundaryParam j ζ) = c'.boundaryParam j' (ψ₂ ζ) := by
  have hr : ∀ {m : ℕ} {a b l : Fin m}, l = a ∨ l = b ↔ l ∈ range ![a, b] := by
    intro m a b l
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty]
    rfl
  obtain ⟨Φ, Ψ, ψ, h1, h2, h3, h4, h5⟩ := exists_pieceHomeo (injective_pair_iff_ne.2 hij)
    (injective_pair_iff_ne.2 hij') h0 h0' (fun l => (h l).trans hr) fun l => (h' l).trans hr
  exact ⟨Φ, Ψ, ψ 0, ψ 1, h1, h2, h3.mono inter_subset_left, h4.mono inter_subset_left, h5 0, h5 1⟩

end ComplementaryLemmas.GluingStage
