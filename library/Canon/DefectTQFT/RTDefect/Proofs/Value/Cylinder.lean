/-
Walls on cylinders and the unit laws of values of walls.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.Laws
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# Walls on cylinders

The walls of the product of circles with the interval are walls of the cylinder.  Walls which
are products near an end are carried to themselves by gluing such a cylinder at that end, so the
values of cylinders are neutral there.

## Main definitions and results

* `FieldTheoryResults.RTDefect.productPattern`, `FieldTheoryResults.RTDefect.isWallBordism_productPattern`.
* `FieldTheoryResults.RTDefect.IsWallValue.val_comp_cylinder`,
  `FieldTheoryResults.RTDefect.IsWallValue.cylinder_comp_val`: cylinders are neutral.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {M N : ClosedOrientedManifold 2}

/-- The projection of the cylinder onto the surface. -/
def cylinderProjection (M : ClosedOrientedManifold 2) (w : (cylinder M).carrier) : M.carrier :=
  (cylinderDiffeomorph M w).2

/-- The walls of a product of circles with the interval. -/
def productPattern (W : WallPattern θ M.carrier) : WallPattern θ (cylinder M).carrier where
  support := cylinderProjection M ⁻¹' W.support
  front := cylinderProjection M ⁻¹' W.front
  colour x := W.colour ⟨cylinderProjection M x.1, x.2⟩

/-- A point of the interior of the cylinder has its height strictly between the two ends. -/
theorem height_mem_Ioo {x : (cylinder M).carrier}
    (hx : x ∈ (𝓡∂ (2 + 1)).interior (cylinder M).carrier) :
    ((cylinderDiffeomorph M x).1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hb : x ∉ (𝓡∂ (2 + 1)).boundary (cylinder M).carrier :=
    Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hx
  rw [(cylinder M).boundary_eq] at hb
  refine ⟨lt_of_le_of_ne (cylinderDiffeomorph M x).1.2.1 fun h => hb (Or.inl ?_),
    lt_of_le_of_ne (cylinderDiffeomorph M x).1.2.2 fun h => hb (Or.inr ?_)⟩
  · exact (mem_inCollar_image_iff_of_cylinder (cylinder M) (cylinderDiffeomorph M)
      (fun _ => rfl) x).2 h.symm
  · exact (mem_outCollar_image_iff_of_cylinder (cylinder M) (cylinderDiffeomorph M)
      (fun _ => rfl) x).2 h

/-- The open interval as a chart of the closed one. -/
private def intervalChart : OpenPartialHomeomorph (Icc (0 : ℝ) 1) ℝ where
  toFun u := (u : ℝ)
  invFun := projIcc 0 1 zero_le_one
  source := {u | (u : ℝ) ∈ Ioo (0 : ℝ) 1}
  target := Ioo 0 1
  map_source' _ h := h
  map_target' t h := by
    show (projIcc 0 1 zero_le_one t : ℝ) ∈ Ioo (0 : ℝ) 1
    rwa [projIcc_of_mem _ (Ioo_subset_Icc_self h)]
  left_inv' u _ := projIcc_val zero_le_one u
  right_inv' t h := by rw [projIcc_of_mem _ (Ioo_subset_Icc_self h)]
  open_source := isOpen_Ioo.preimage continuous_subtype_val
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := continuous_projIcc.continuousOn

/-- The plane and the line make space, the plane first. -/
private def planeTimesLine : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 ![p.2 0, p.2 1, p.1]
  invFun w := (w 2, WithLp.toLp 2 ![w 0, w 1])
  left_inv p := by
    refine Prod.ext ?_ (PiLp.ext fun i => ?_)
    · simp
    · fin_cases i <;> simp
  right_inv w := PiLp.ext fun i => by fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := Continuous.prodMk (PiLp.continuous_apply 2 _ _)
    ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The product of tame circles with the interval is a wall bordism between them. -/
theorem isWallBordism_productPattern {S : BordismB.ExtendedSurface}
    {W : WallPattern θ S.surface.carrier} (hW : W.IsTameOn 2 univ) :
    IsWallBordism (S := S) (S' := S) (cylinder S.surface) (productPattern W) W W := by
  have hp : Continuous (cylinderProjection S.surface) :=
    continuous_snd.comp (cylinderDiffeomorph S.surface).continuous
  refine ⟨⟨hW.isClosed.preimage hp, fun x hx => ?_, fun x => ?_⟩,
    ⟨1, one_pos, fun t _ y => ?_⟩, ⟨1, one_pos, fun t _ y => ?_⟩⟩
  · obtain ⟨φ, hy, hφ⟩ := hW.exists_chart (cylinderProjection S.surface x) ⟨hx.1, mem_univ _⟩
    refine ⟨((cylinderDiffeomorph S.surface).toHomeomorph.toOpenPartialHomeomorph.trans
      (intervalChart.prod φ)).trans planeTimesLine.toOpenPartialHomeomorph, ?_, ?_⟩
    · exact ⟨⟨mem_univ _, height_mem_Ioo hx.2, hy⟩, mem_univ _⟩
    · rintro w ⟨⟨-, -, hw⟩, -⟩
      have h := hφ _ hw
      exact ⟨h.1.trans (Iff.rfl), h.2.1, h.2.2⟩
  · exact ((continuous_subtype_val.subtype_mk fun y => y.2).comp
      (hp.comp continuous_subtype_val |>.subtype_mk fun y => y.2)).tendsto x |>.eventually
        (hW.eventually_colour_eq ⟨_, x.2⟩)
  · exact ⟨Iff.rfl, Iff.rfl, fun _ _ => rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl, fun _ _ => rfl⟩

section Collar

variable {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
  {c : EuclideanHalfSpace 1 × Y → V} {W : WallPattern θ V} {W' : WallPattern θ Y}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A map into the product part of a collar carries the walls read through it to the walls. -/
theorem isCarried_into_collar {ε : ℝ}
    (hc : ∀ (t : EuclideanHalfSpace 1), t.1 0 < ε → ∀ y,
      (c (t, y) ∈ W.support ↔ y ∈ W'.support) ∧ (c (t, y) ∈ W.front ↔ y ∈ W'.front) ∧
        ∀ (h : c (t, y) ∈ W.support) (h' : y ∈ W'.support), W.colour ⟨_, h⟩ = W'.colour ⟨y, h'⟩)
    {Z : Type*} [TopologicalSpace Z] (q : Z → EuclideanHalfSpace 1 × Y)
    (hq : ∀ z, (q z).1.1 0 < ε) (U : WallPattern θ Z) (hs : U.support = Prod.snd ∘ q ⁻¹' W'.support)
    (hf : U.front = Prod.snd ∘ q ⁻¹' W'.front)
    (hcol : ∀ (z : U.support) (h : (q z.1).2 ∈ W'.support), U.colour z = W'.colour ⟨_, h⟩) :
    U.IsCarried (c ∘ q) W := by
  refine ⟨fun z => ?_, fun z _ => Eventually.of_forall fun y => ?_, fun z => ?_⟩
  · rw [hs]; exact (hc _ (hq z) _).1
  · rw [hf]; exact (hc _ (hq y) _).2.1
  · have h : (q z.1).2 ∈ W'.support := (Set.ext_iff.1 hs z.1).1 z.2
    exact ((hc _ (hq z.1) _).2.2 _ h).trans (hcol z h).symm

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Moving the points of a shrunk collar along it carries walls which are a product there to
themselves. -/
theorem isCarried_collarTwist {ε : ℝ} (hε : 0 < ε) (hinj : Injective c)
    (hc : ∀ (t : EuclideanHalfSpace 1), t.1 0 < ε → ∀ y,
      (c (t, y) ∈ W.support ↔ y ∈ W'.support) ∧ (c (t, y) ∈ W.front ↔ y ∈ W'.front) ∧
        ∀ (h : c (t, y) ∈ W.support) (h' : y ∈ W'.support), W.colour ⟨_, h⟩ = W'.colour ⟨y, h'⟩)
    (φ : ℝ → ℝ) : W.IsCarried (Manifold.collarTwist (Manifold.shrunkCollar c ε) φ) W := by
  have hlt : ∀ t, (Manifold.halfLineMap (SmoothReparam.shrink ε) t).1 0 < ε :=
    fun t => Manifold.halfLineCoord_halfLineMap_shrink_lt hε t
  have key : ∀ x, Manifold.collarTwist (Manifold.shrunkCollar c ε) φ x = x ∨
      ∃ s t y, x = c (s, y) ∧
        Manifold.collarTwist (Manifold.shrunkCollar c ε) φ x = c (t, y) ∧
          s.1 0 < ε ∧ t.1 0 < ε := fun x => by
    by_cases hx : x ∈ range (Manifold.shrunkCollar c ε)
    · obtain ⟨⟨s, y⟩, rfl⟩ := hx
      exact Or.inr ⟨_, _, y, rfl, Manifold.collarTwist_apply
        (Manifold.injective_shrunkCollar hinj hε) φ (s, y), hlt _, hlt _⟩
    · exact Or.inl (Manifold.collarTwist_of_notMem_range hx φ)
  have hsupp : ∀ x, Manifold.collarTwist (Manifold.shrunkCollar c ε) φ x ∈ W.support ↔
      x ∈ W.support := fun x => by
    rcases key x with h | ⟨s, t, y, rfl, h, hs, ht⟩
    · rw [h]
    · rw [h, (hc t ht y).1, (hc s hs y).1]
  refine ⟨hsupp, fun z _ => Eventually.of_forall fun x => ?_, fun z => ?_⟩
  · rcases key x with h | ⟨s, t, y, rfl, h, hs, ht⟩
    · rw [h]
    · rw [h, (hc t ht y).2.1, (hc s hs y).2.1]
  · rcases key z.1 with h | ⟨s, t, y, hz, h, hs, ht⟩
    · exact congrArg W.colour (Subtype.ext h)
    · have hy : y ∈ W'.support := by rw [← (hc s hs y).1, ← hz]; exact z.2
      have h₁ : c (t, y) ∈ W.support := (hc t ht y).1.2 hy
      have h₂ : c (s, y) ∈ W.support := (hc s hs y).1.2 hy
      calc W.colour ⟨_, (hsupp z.1).2 z.2⟩ = W.colour ⟨_, h₁⟩ := congrArg W.colour (Subtype.ext h)
        _ = W'.colour ⟨y, hy⟩ := (hc t ht y).2.2 h₁ hy
        _ = W.colour ⟨_, h₂⟩ := ((hc s hs y).2.2 h₂ hy).symm
        _ = W.colour z := congrArg W.colour (Subtype.ext hz.symm)

end Collar

variable {D : k} {Z : RTTheory k θ D} {val : WallValues Z}

/-- The cylinder of an extended surface, with weight zero. -/
abbrev idCylinder (S : BordismB.ExtendedSurface) : ExtendedBordismB S S :=
  ⟨cylinder S.surface, 0⟩

variable {S S' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
  {Wₒ : WallPattern θ S'.surface.carrier}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A cylinder on the outgoing end is neutral for values. -/
theorem IsWallValue.val_comp_cylinder (h : IsWallValue Z val) (V : ExtendedBordismB S S')
    (W : WallPattern θ V.toBordismB.carrier) (hW : IsWallBordism V.toBordismB W Wᵢ Wₒ)
    (hWₒ : Wₒ.IsTameOn 2 univ) (a : CircleMarks Wᵢ) (b b' : CircleMarks Wₒ) :
    val V W a b ≫ val (idCylinder S') (productPattern Wₒ) b b' = val V W a b' := by
  obtain ⟨ε, hε, hc⟩ := hW.outEnd.exists_depth
  obtain ⟨σ, β, -, -, hg⟩ := exists_isGluing_cylinder_shrink V.toBordismB hε
  obtain ⟨B, hB, hL⟩ := S'.isLagrangian
  refine h.map_comp V (idCylinder S') V W (productPattern Wₒ) W hW
    (isWallBordism_productPattern hWₒ) hW ⟨hg, B, hB, ?_⟩
    (isCarried_collarTwist hε V.toBordismB.injective_outCollar hc σ)
    (isCarried_into_collar hc (fun w => (Manifold.halfLineMap (SmoothReparam.shrink ε)
      (Manifold.halfLineMk (1 - β (cylinderDiffeomorph S'.surface w).1)),
      (cylinderDiffeomorph S'.surface w).2))
      (fun _ => Manifold.halfLineCoord_halfLineMap_shrink_lt hε _) _ rfl rfl fun _ _ => rfl)
    a b b'
  have h2 : (cylinder S'.surface).pullLagrangian S'.lagrangian = S'.lagrangian :=
    map_comap_map_outEnd_cylinder _ _
  change V.weight = V.weight + 0 - B.maslovIndexB _ _ ((cylinder S'.surface).pullLagrangian _)
  rw [h2, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B hL.1
    fun x _ y hy hxy => by simpa using S'.lagrangian.sub_mem hxy hy]
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A cylinder on the incoming end is neutral for values. -/
theorem IsWallValue.cylinder_comp_val (h : IsWallValue Z val) (V : ExtendedBordismB S S')
    (W : WallPattern θ V.toBordismB.carrier) (hW : IsWallBordism V.toBordismB W Wᵢ Wₒ)
    (hWᵢ : Wᵢ.IsTameOn 2 univ) (a a' : CircleMarks Wᵢ) (b : CircleMarks Wₒ) :
    val (idCylinder S) (productPattern Wᵢ) a a' ≫ val V W a' b = val V W a b := by
  obtain ⟨ε, hε, hc⟩ := hW.inEnd.exists_depth
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id one_pos
  have hg := isGluing_cylinder_left (V.toBordismB.shrinkInCollar hε) (cylinder S.surface)
    (cylinderDiffeomorph S.surface) (fun _ => rfl) (fun _ => rfl) hβ Φ hmono hΦ0
    fun t ht => hΦR t (by linarith)
  have hsame : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < δ →
      (V.toBordismB.shrinkInCollar hε).inCollar p = V.toBordismB.inCollar p :=
    ⟨ε / 4, by linarith, fun p hp => Manifold.shrunkCollar_of_lt hε hp⟩
  have hg' := (hg.of_equiv_source (W₂' := V.toBordismB) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame
    ⟨1, one_pos, fun _ _ => rfl⟩).of_equiv_target (X' := V.toBordismB)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame
    ⟨1, one_pos, fun _ _ => rfl⟩
  obtain ⟨B, hB, hL⟩ := S.isLagrangian
  refine h.map_comp (idCylinder S) V V (productPattern Wᵢ) W W
    (isWallBordism_productPattern hWᵢ) hW hW ⟨hg', B, hB, ?_⟩
    (isCarried_into_collar hc (fun w => (Manifold.halfLineMap (SmoothReparam.shrink ε)
      (Manifold.halfLineMk (β (cylinderDiffeomorph S.surface w).1)),
      (cylinderDiffeomorph S.surface w).2))
      (fun _ => Manifold.halfLineCoord_halfLineMap_shrink_lt hε _) _ rfl rfl fun _ _ => rfl)
    (isCarried_collarTwist hε V.toBordismB.injective_inCollar hc Φ) a a' b
  have h2 : (cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian :=
    map_comap_map_inEnd_cylinder _ _
  change V.weight = 0 + V.weight - B.maslovIndexB ((cylinder S.surface).pushLagrangian _) _ _
  rw [h2, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B hL.1 fun x hx _ _ _ => hx]
  simp

end FieldTheoryResults.RTDefect

end
