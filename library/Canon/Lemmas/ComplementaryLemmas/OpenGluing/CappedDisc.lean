/-
Homeomorphisms of surfaces with holes extend over the holes.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Pieces
import Canon.Lemmas.Topology.SphereCone

/-!
# Filling the holes of a piece

A component of a compact Riemann surface is obtained from its piece by filling the holes with discs.
A homeomorphism of pieces that takes boundary circles to boundary circles extends over the discs, by
coning. So the components have the same genus.

## Main results

* `exists_homeomorph_component`: homeomorphic pieces come from homeomorphic components.
* `boundsDisc_of_homeo`: a piece homeomorphic to a disc is a disc.
* `hasGenus_iff_of_homeo_two`: the genus of a component with two holes, from its piece.
-/

open Function Metric Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}

/-- The holes in the component of hole `i`. -/
abbrev ComponentHole (c : BoundaryCoordinates X n) (i : Fin n) : Type :=
  {j : Fin n // c.point j ∈ connectedComponent (c.point i)}

/-- The disc that fills a hole lies in the component of the hole. -/
theorem symm_mem_component (c : BoundaryCoordinates X n) (j : Fin n) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : (c.coord j).symm w ∈ connectedComponent (c.point j) :=
  disc_subset_connectedComponent c j (mem_image_of_mem _ hw)

/-- A point of the surface in the disc of a hole lies on the boundary of the disc. -/
theorem norm_eq_one_of_symm_mem {c : BoundaryCoordinates X n} {j : Fin n} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : (c.coord j).symm w ∈ c.surface) : ‖w‖ = 1 :=
  (mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun h1 => h j ⟨w, mem_ball_zero_iff.2 h1, rfl⟩

/-- The inverse of a point of the circle has norm one. -/
theorem norm_circle_inv (ζ : Circle) : ‖(ζ : ℂ)⁻¹‖ = 1 := by
  rw [norm_inv, Circle.norm_coe, inv_one]

/-- A number of norm one is the inverse of a point of the circle. -/
theorem exists_circle_inv_eq {w : ℂ} (hw : ‖w‖ = 1) : ∃ ζ : Circle, (ζ : ℂ)⁻¹ = w :=
  ⟨⟨w⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, hw, inv_one])⟩, inv_inv w⟩

/-- A piece together with the closed discs that fill its holes. -/
abbrev Parts (c : BoundaryCoordinates X n) (i : Fin n) : Type _ :=
  piece c i ⊕ Σ _ : ComponentHole c i, closedBall (0 : ℂ) 1

/-- The component of a hole, glued from its piece and the discs. -/
def fill (c : BoundaryCoordinates X n) (i : Fin n) : Parts c i → connectedComponent (c.point i) :=
  Sum.elim (fun x => ⟨x, x.2.1⟩) fun p => ⟨(c.coord p.1).symm p.2,
    (connectedComponent_eq p.1.2).ge (symm_mem_component c p.1 p.2.2)⟩

/-- The component carries the quotient topology of its piece and the discs. -/
theorem isQuotientMap_fill [RiemannSurface X] [CompactSpace X] (c : BoundaryCoordinates X n)
    (i : Fin n) : IsQuotientMap (fill c i) := by
  have hc : Continuous (fill c i) := by
    refine Continuous.sumElim (continuous_subtype_val.subtype_mk _) (continuous_sigma fun j => ?_)
    exact ((c.coord j).continuousOn_symm.comp_continuous continuous_subtype_val
      fun w => c.closedBall_subset j w.2).subtype_mk _
  have : CompactSpace (piece c i) := isCompact_iff_compactSpace.1
    (isClosed_connectedComponent.inter (isClosed_surface c)).isCompact
  refine hc.isClosedMap.isQuotientMap hc fun ⟨x, hx⟩ => ?_
  by_cases h : x ∈ c.surface
  · exact ⟨.inl ⟨x, hx, h⟩, rfl⟩
  · obtain ⟨j, w, hw, rfl⟩ : ∃ j, x ∈ (c.coord j).symm '' ball 0 1 := by
      simpa [BoundaryCoordinates.surface] using h
    have hw' := ball_subset_closedBall hw
    refine ⟨.inr ⟨⟨j, ?_⟩, w, hw'⟩, rfl⟩
    rw [connectedComponent_eq hx, ← connectedComponent_eq (symm_mem_component c j hw')]
    exact mem_connectedComponent

/-- A homeomorphism of a boundary circle extends over the disc. In the coordinate of the disc the
point `ζ` of the boundary circle is `ζ⁻¹`. -/
def discExtension (ψ : Circle ≃ₜ Circle) : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  let e : Circle ≃ₜ sphere (0 : ℂ) 1 := Homeomorph.refl _
  Homeomorph.SphereCone.coneHomeomorph
    (e.symm.trans ((Homeomorph.inv Circle).trans (ψ.trans ((Homeomorph.inv Circle).trans e))))

/-- The extension over the disc keeps the norm. -/
theorem norm_discExtension (ψ : Circle ≃ₜ Circle) (w : closedBall (0 : ℂ) 1) :
    ‖(discExtension ψ w : ℂ)‖ = ‖(w : ℂ)‖ :=
  Homeomorph.SphereCone.norm_cone _ _

/-- On the boundary the extension over the disc is the given homeomorphism. -/
theorem discExtension_apply (ψ : Circle ≃ₜ Circle) {ζ : Circle} {w : closedBall (0 : ℂ) 1}
    (h : (ζ : ℂ)⁻¹ = w) : (discExtension ψ w : ℂ) = (ψ ζ : ℂ)⁻¹ := by
  have hw : ‖(w : ℂ)‖ = 1 := h ▸ norm_circle_inv ζ
  have h1 : (⟨w, mem_sphere_zero_iff_norm.2 hw⟩ : Circle) = ζ⁻¹ :=
    Circle.ext (h.symm.trans (Circle.coe_inv ζ).symm)
  refine (Homeomorph.SphereCone.cone_of_norm_eq_one _ hw).trans ?_
  change (((ψ (⟨w, mem_sphere_zero_iff_norm.2 hw⟩ : Circle)⁻¹)⁻¹ : Circle) : ℂ) = _
  rw [h1, inv_inv, Circle.coe_inv]

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace ℂ X'] {n' : ℕ}
  {c : BoundaryCoordinates X n} {c' : BoundaryCoordinates X' n'} {i : Fin n} {i' : Fin n'}

/-- Two points of the discs with the same image in the component are the same. -/
theorem disc_eq_of_symm_eq {j k : ComponentHole c i} {w v : closedBall (0 : ℂ) 1}
    (h : (c.coord j).symm w = (c.coord k).symm v) : j = k ∧ w = v := by
  have hjk : j = k := by
    by_contra hne
    exact disjoint_left.1 (c.pairwise_disjoint fun e => hne (Subtype.ext e)) ⟨w, w.2, h⟩
      ⟨v, v.2, rfl⟩
  subst hjk
  exact ⟨rfl, Subtype.ext ((c.coord j).symm.injOn (c.closedBall_subset j w.2)
    (c.closedBall_subset j v.2) h)⟩

/-- A homeomorphism of pieces, extended over the discs. -/
def partsMap (φ : piece c i ≃ₜ piece c' i') (σ : ComponentHole c i ≃ ComponentHole c' i')
    (ψ : ComponentHole c i → Circle ≃ₜ Circle) : Parts c i → Parts c' i' :=
  Sum.map φ (Sigma.map σ fun j => discExtension (ψ j))

/-- The extension respects the gluing of the discs to the piece. -/
theorem fill_partsMap_eq {φ : piece c i ≃ₜ piece c' i'}
    {σ : ComponentHole c i ≃ ComponentHole c' i'} {ψ : ComponentHole c i → Circle ≃ₜ Circle}
    (hφ : ∀ (x : piece c i) (j : ComponentHole c i) (ζ : Circle), (x : X) = c.boundaryParam j ζ →
      (φ x : X') = c'.boundaryParam (σ j) (ψ j ζ)) {a b : Parts c i}
    (h : fill c i a = fill c i b) :
    fill c' i' (partsMap φ σ ψ a) = fill c' i' (partsMap φ σ ψ b) := by
  have h1 (x : piece c i) (j : ComponentHole c i) (w : closedBall (0 : ℂ) 1)
      (e : fill c i (.inl x) = fill c i (.inr ⟨j, w⟩)) :
      fill c' i' (partsMap φ σ ψ (.inl x)) = fill c' i' (partsMap φ σ ψ (.inr ⟨j, w⟩)) := by
    have e : (x : X) = (c.coord j).symm w := congrArg Subtype.val e
    have hx : (c.coord j).symm w ∈ c.surface := e ▸ x.2.2
    obtain ⟨ζ, hζ⟩ := exists_circle_inv_eq (norm_eq_one_of_symm_mem w.2 hx)
    exact Subtype.ext ((hφ x j ζ (e.trans (congrArg _ hζ.symm))).trans
      (congrArg (c'.coord (σ j)).symm (discExtension_apply (ψ j) hζ).symm))
  rcases a with x | ⟨j, w⟩ <;> rcases b with y | ⟨k, v⟩
  · rw [show x = y from Subtype.ext (Subtype.ext_iff.1 h :)]
  · exact h1 x k v h
  · exact (h1 y j w h.symm).symm
  · obtain ⟨rfl, rfl⟩ := disc_eq_of_symm_eq (congrArg Subtype.val h)
    rfl

/-- The extension identifies no more points than the gluing of the discs to the piece. -/
theorem fill_eq_of_partsMap_eq {φ : piece c i ≃ₜ piece c' i'}
    {σ : ComponentHole c i ≃ ComponentHole c' i'} {ψ : ComponentHole c i → Circle ≃ₜ Circle}
    (hφ : ∀ (x : piece c i) (j : ComponentHole c i) (ζ : Circle), (x : X) = c.boundaryParam j ζ →
      (φ x : X') = c'.boundaryParam (σ j) (ψ j ζ)) {a b : Parts c i}
    (h : fill c' i' (partsMap φ σ ψ a) = fill c' i' (partsMap φ σ ψ b)) :
    fill c i a = fill c i b := by
  have h1 (x : piece c i) (j : ComponentHole c i) (w : closedBall (0 : ℂ) 1)
      (e : fill c' i' (partsMap φ σ ψ (.inl x)) = fill c' i' (partsMap φ σ ψ (.inr ⟨j, w⟩))) :
      fill c i (.inl x) = fill c i (.inr ⟨j, w⟩) := by
    have e : (φ x : X') = (c'.coord (σ j)).symm (discExtension (ψ j) w) := congrArg Subtype.val e
    have hx : (c'.coord (σ j)).symm (discExtension (ψ j) w) ∈ c'.surface := e ▸ (φ x).2.2
    have hw := norm_eq_one_of_symm_mem (discExtension (ψ j) w).2 hx
    rw [norm_discExtension] at hw
    obtain ⟨ζ, hζ⟩ := exists_circle_inv_eq hw
    have hm : c.boundaryParam j ζ ∈ piece c i := ⟨(connectedComponent_eq j.2).ge
      (symm_mem_component c j (mem_closedBall_zero_iff.2 (norm_circle_inv ζ).le)),
        boundaryParam_mem_surface c j ζ⟩
    have h₁ : φ ⟨_, hm⟩ = φ x := Subtype.ext ((hφ ⟨_, hm⟩ j ζ rfl).trans
      ((congrArg (c'.coord (σ j)).symm (discExtension_apply (ψ j) hζ).symm).trans e.symm))
    rw [← φ.injective h₁]
    exact Subtype.ext (congrArg (c.coord j).symm hζ)
  rcases a with x | ⟨j, w⟩ <;> rcases b with y | ⟨k, v⟩
  · rw [φ.injective (Subtype.ext (Subtype.ext_iff.1 h :))]
  · exact h1 x k v h
  · exact (h1 y j w h.symm).symm
  · obtain ⟨h₁, h₂⟩ := disc_eq_of_symm_eq (j := σ j) (k := σ k) (w := discExtension (ψ j) w)
      (v := discExtension (ψ k) v) (congrArg Subtype.val h)
    obtain rfl : j = k := σ.injective h₁
    rw [(discExtension (ψ j)).injective h₂]

/-- Homeomorphic pieces with the same boundary circles come from homeomorphic components. -/
theorem exists_homeomorph_component [RiemannSurface X] [CompactSpace X] [RiemannSurface X']
    [CompactSpace X'] (φ : piece c i ≃ₜ piece c' i') (σ : ComponentHole c i ≃ ComponentHole c' i')
    (ψ : ComponentHole c i → Circle ≃ₜ Circle)
    (hφ : ∀ (x : piece c i) (j : ComponentHole c i) (ζ : Circle), (x : X) = c.boundaryParam j ζ →
      (φ x : X') = c'.boundaryParam (σ j) (ψ j ζ)) :
    Nonempty (connectedComponent (c.point i) ≃ₜ connectedComponent (c'.point i')) := by
  have hG : Continuous (partsMap φ σ ψ) :=
    φ.continuous.sumMap (.sigma_map fun j => (discExtension (ψ j)).continuous)
  have hG' : Surjective (partsMap φ σ ψ) := φ.surjective.sumMap
    (σ.surjective.sigma_map fun j => (discExtension (ψ j)).surjective)
  have hq := isQuotientMap_fill c i
  have hq' := isQuotientMap_fill c' i'
  let π : C(Parts c i, connectedComponent (c.point i)) := ⟨fill c i, hq.continuous⟩
  let G : C(Parts c i, connectedComponent (c'.point i')) :=
    ⟨fill c' i' ∘ partsMap φ σ ψ, hq'.continuous.comp hG⟩
  have hf : FactorsThrough G π := fun a b h => fill_partsMap_eq hφ h
  let F := IsQuotientMap.lift (f := π) hq G hf
  have hF (a) : F (fill c i a) = fill c' i' (partsMap φ σ ψ a) :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := π) hq G hf) a
  have hFb : Bijective F := by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := hq.surjective x
      obtain ⟨b, rfl⟩ := hq.surjective y
      rw [hF, hF] at h
      exact fill_eq_of_partsMap_eq hφ h
    · intro y
      obtain ⟨b, rfl⟩ := hq'.surjective y
      obtain ⟨a, rfl⟩ := hG' b
      exact ⟨_, hF a⟩
  have : CompactSpace (connectedComponent (c.point i)) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  exact ⟨F.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb)⟩

/-- The holes in a component with the two holes `i` and `j`. -/
def holesEquiv {j : Fin n} (hij : i ≠ j)
    (h : ∀ k, c.point k ∈ connectedComponent (c.point i) ↔ k = i ∨ k = j) :
    Bool ≃ ComponentHole c i :=
  Equiv.ofBijective (Bool.rec ⟨i, (h i).2 (.inl rfl)⟩ ⟨j, (h j).2 (.inr rfl)⟩) ⟨fun a b e => by
    have e := congrArg Subtype.val e
    cases a <;> cases b
    exacts [rfl, (hij e).elim, (hij e.symm).elim, rfl], fun k =>
      ((h k).1 k.2).elim (fun hk => ⟨false, Subtype.ext hk.symm⟩)
        fun hk => ⟨true, Subtype.ext hk.symm⟩⟩

section Genus

variable [RiemannSurface X] [CompactSpace X] [RiemannSurface X'] [CompactSpace X'] {Φ : X → X'}
  {Ψ : X' → X}

/-- Components with homeomorphic pieces have the same genus. -/
theorem hasGenus_iff_of_homeo (σ : ComponentHole c i ≃ ComponentHole c' i')
    (ψ : ComponentHole c i → Circle ≃ₜ Circle) (hb : BijOn Φ (piece c i) (piece c' i'))
    (hi : InvOn Ψ Φ (piece c i) (piece c' i')) (hc : ContinuousOn Φ (piece c i))
    (hc' : ContinuousOn Ψ (piece c' i'))
    (hψ : ∀ (j : ComponentHole c i) ζ, Φ (c.boundaryParam j ζ) = c'.boundaryParam (σ j) (ψ j ζ))
    (g : ℕ) : Surface.HasGenus (connectedComponent (c'.point i')) g ↔
      Surface.HasGenus (connectedComponent (c.point i)) g := by
  let φ : piece c i ≃ₜ piece c' i' :=
    { toFun := hb.mapsTo.restrict
      invFun := (hb.symm hi.symm).mapsTo.restrict
      left_inv := fun x => Subtype.ext (hi.1 x.2)
      right_inv := fun x => Subtype.ext (hi.2 x.2)
      continuous_toFun := hc.mapsToRestrict hb.mapsTo
      continuous_invFun := hc'.mapsToRestrict (hb.symm hi.symm).mapsTo }
  obtain ⟨e⟩ := exists_homeomorph_component φ σ ψ fun x j ζ h => (congrArg Φ h).trans (hψ j ζ)
  exact ⟨fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.trans f⟩⟩, fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.symm.trans f⟩⟩⟩

/-- A piece with one hole that is homeomorphic to a disc is a disc. -/
theorem boundsDisc_of_homeo (h : BoundsDisc c i)
    (h' : ∀ j, c'.point j ∈ connectedComponent (c'.point i') → j = i') {ψ : Circle ≃ₜ Circle}
    (hb : BijOn Φ (piece c i) (piece c' i')) (hi : InvOn Ψ Φ (piece c i) (piece c' i'))
    (hc : ContinuousOn Φ (piece c i)) (hc' : ContinuousOn Ψ (piece c' i'))
    (hψ : ∀ ζ, Φ (c.boundaryParam i ζ) = c'.boundaryParam i' (ψ ζ)) : BoundsDisc c' i' := by
  let σ : ComponentHole c i ≃ ComponentHole c' i' :=
    { toFun := fun _ => ⟨i', mem_connectedComponent⟩
      invFun := fun _ => ⟨i, mem_connectedComponent⟩
      left_inv := fun j => Subtype.ext (h.2 j j.2).symm
      right_inv := fun j => Subtype.ext (h' j j.2).symm }
  refine ⟨(hasGenus_iff_of_homeo σ (fun _ => ψ) hb hi hc hc' (fun j ζ => ?_) 0).2 h.1, h'⟩
  rw [h.2 j j.2]
  exact hψ ζ

/-- A piece with two holes that is homeomorphic to another piece with two holes lies in a component
of the same genus. -/
theorem hasGenus_iff_of_homeo_two {j : Fin n} {j' : Fin n'} (hij : i ≠ j) (hij' : i' ≠ j')
    (h : ∀ k, c.point k ∈ connectedComponent (c.point i) ↔ k = i ∨ k = j)
    (h' : ∀ k, c'.point k ∈ connectedComponent (c'.point i') ↔ k = i' ∨ k = j')
    {ψ₁ ψ₂ : Circle ≃ₜ Circle} (hb : BijOn Φ (piece c i) (piece c' i'))
    (hi : InvOn Ψ Φ (piece c i) (piece c' i')) (hc : ContinuousOn Φ (piece c i))
    (hc' : ContinuousOn Ψ (piece c' i'))
    (hψ₁ : ∀ ζ, Φ (c.boundaryParam i ζ) = c'.boundaryParam i' (ψ₁ ζ))
    (hψ₂ : ∀ ζ, Φ (c.boundaryParam j ζ) = c'.boundaryParam j' (ψ₂ ζ)) (g : ℕ) :
    Surface.HasGenus (connectedComponent (c'.point i')) g ↔
      Surface.HasGenus (connectedComponent (c.point i)) g := by
  let e := holesEquiv hij h
  refine hasGenus_iff_of_homeo (e.symm.trans (holesEquiv hij' h'))
    (fun k => Bool.rec ψ₁ ψ₂ (e.symm k)) hb hi hc hc' (fun k ζ => ?_) g
  obtain ⟨b, rfl⟩ := e.surjective k
  rw [Equiv.trans_apply, e.symm_apply_apply]
  cases b
  exacts [hψ₁ ζ, hψ₂ ζ]

end Genus

end ComplementaryLemmas.GluingStage
