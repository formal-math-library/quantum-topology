/-
Disjoint unions of surfaces with circles and of their spaces.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.CylinderSum
import Canon.DefectTQFT.RTDefect.Proofs.Value.Images
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Disjoint unions

Disjoint unions of tame circles and of walls are tame, and the space of a disjoint union of
surfaces with circles is the tensor product of the spaces, naturally for walls.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsWallBordism.sum`: unions of walls in bordisms.
* `FieldTheoryResults.RTDefect.CircleSurface.sum`, `FieldTheoryResults.RTDefect.circleSpaceSum`: the union and the
  isomorphism of spaces.
* `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_natural`: its naturality.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open FurtherNotions.RTDefect (cylinderSum preserves_cylinderSum)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

section Tame

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {W : WallPattern θ X}
  {W' : WallPattern θ Y}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A union of tame walls is tame. -/
theorem isTameOn_sumPattern {n : ℕ} [NeZero n] {U : Set X} {U' : Set Y} {A : Set (X ⊕ Y)}
    (h : W.IsTameOn n U) (h' : W'.IsTameOn n U') (hA : ∀ x, Sum.inl x ∈ A → x ∈ U)
    (hA' : ∀ y, Sum.inr y ∈ A → y ∈ U') : (sumPattern W W').IsTameOn n A := by
  refine ⟨(IsClosedEmbedding.inl.isClosedMap _ h.isClosed).union
    (IsClosedEmbedding.inr.isClosedMap _ h'.isClosed), ?_, ?_⟩
  · rintro (x | y) ⟨hs, hx⟩
    · obtain ⟨φ, hxφ, hφ⟩ := h.exists_chart x
        ⟨(inl_mem_support_sumPattern W W' x).1 hs, hA x hx⟩
      have : Nonempty X := ⟨x⟩
      refine ⟨((IsOpenEmbedding.inl (X := X) (Y := Y)).toOpenPartialHomeomorph Sum.inl).symm.trans
        φ, ?_, ?_⟩
      · refine ⟨⟨x, mem_univ _, rfl⟩, ?_⟩
        simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
        erw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
        exact hxφ
      · rintro z ⟨⟨z, -, rfl⟩, hz⟩
        have e := IsOpenEmbedding.toOpenPartialHomeomorph_left_inv
          (f := (Sum.inl : X → X ⊕ Y)) IsOpenEmbedding.inl (x := z)
        rw [mem_preimage] at hz
        rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
        erw [e] at hz ⊢
        obtain ⟨h₁, h₂, h₃⟩ := hφ z hz
        exact ⟨(inl_mem_support_sumPattern W W' z).trans h₁, fun hp => Or.inl ⟨z, h₂ hp, rfl⟩,
          fun hn => by simpa [sumPattern] using h₃ hn⟩
    · obtain ⟨φ, hyφ, hφ⟩ := h'.exists_chart y
        ⟨(inr_mem_support_sumPattern W W' y).1 hs, hA' y hx⟩
      have : Nonempty Y := ⟨y⟩
      refine ⟨((IsOpenEmbedding.inr (X := X) (Y := Y)).toOpenPartialHomeomorph Sum.inr).symm.trans
        φ, ?_, ?_⟩
      · refine ⟨⟨y, mem_univ _, rfl⟩, ?_⟩
        simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
        erw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
        exact hyφ
      · rintro z ⟨⟨z, -, rfl⟩, hz⟩
        have e := IsOpenEmbedding.toOpenPartialHomeomorph_left_inv
          (f := (Sum.inr : Y → X ⊕ Y)) IsOpenEmbedding.inr (x := z)
        rw [mem_preimage] at hz
        rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
        erw [e] at hz ⊢
        obtain ⟨h₁, h₂, h₃⟩ := hφ z hz
        exact ⟨(inr_mem_support_sumPattern W W' z).trans h₁, fun hp => Or.inr ⟨z, h₂ hp, rfl⟩,
          fun hn => by simpa [sumPattern] using h₃ hn⟩
  · rintro ⟨x | y, hz⟩
    · have hx := (inl_mem_support_sumPattern W W' x).1 hz
      have hopen : IsOpenEmbedding fun p : W.support =>
          (⟨Sum.inl p.1, (inl_mem_support_sumPattern W W' p.1).2 p.2⟩ :
            (sumPattern W W').support) := by
        refine ⟨.codRestrict (Topology.IsEmbedding.inl.comp IsEmbedding.subtypeVal) _ _, ?_⟩
        refine isOpen_induced_iff.2 ⟨range Sum.inl, isOpen_range_inl, ?_⟩
        ext ⟨q, hq⟩
        refine ⟨fun ⟨p, e⟩ => ⟨⟨p, (inl_mem_support_sumPattern W W' p).1 (e ▸ hq)⟩,
          Subtype.ext e⟩, fun ⟨p, e⟩ => ⟨p.1, congrArg Subtype.val e⟩⟩
      refine (hopen.map_nhds_eq ⟨x, hx⟩).symm ▸ ?_
      exact eventually_map.2 ((h.eventually_colour_eq ⟨x, hx⟩).mono fun _ e => e)
    · have hy := (inr_mem_support_sumPattern W W' y).1 hz
      have hopen : IsOpenEmbedding fun p : W'.support =>
          (⟨Sum.inr p.1, (inr_mem_support_sumPattern W W' p.1).2 p.2⟩ :
            (sumPattern W W').support) := by
        refine ⟨.codRestrict (Topology.IsEmbedding.inr.comp IsEmbedding.subtypeVal) _ _, ?_⟩
        refine isOpen_induced_iff.2 ⟨range Sum.inr, isOpen_range_inr, ?_⟩
        ext ⟨q, hq⟩
        refine ⟨fun ⟨p, e⟩ => ⟨⟨p, (inr_mem_support_sumPattern W W' p).1 (e ▸ hq)⟩,
          Subtype.ext e⟩, fun ⟨p, e⟩ => ⟨p.1, congrArg Subtype.val e⟩⟩
      refine (hopen.map_nhds_eq ⟨y, hy⟩).symm ▸ ?_
      exact eventually_map.2 ((h'.eventually_colour_eq ⟨y, hy⟩).mono fun _ e => e)

end Tame

/-- The disjoint union of surfaces with circles. -/
abbrev CircleSurface.sum (X Y : CircleSurface θ) : CircleSurface θ where
  surface := X.surface.sum Y.surface
  pattern := sumPattern X.pattern Y.pattern
  isTameOn := isTameOn_sumPattern X.isTameOn Y.isTameOn (fun _ _ => trivial) fun _ _ => trivial

section Bordisms

variable {S S' T T' : BordismB.ExtendedSurface} {V : BordismB S.surface S'.surface}
  {V' : BordismB T.surface T'.surface} {W : WallPattern θ V.carrier} {W' : WallPattern θ V'.carrier}
  {Wᵢ : WallPattern θ S.surface.carrier} {Wₒ : WallPattern θ S'.surface.carrier}
  {Uᵢ : WallPattern θ T.surface.carrier} {Uₒ : WallPattern θ T'.surface.carrier}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A union of walls in bordisms is one in their union. -/
theorem IsWallBordism.sum (h : IsWallBordism V W Wᵢ Wₒ) (h' : IsWallBordism V' W' Uᵢ Uₒ) :
    IsWallBordism (S := S.sum T) (S' := S'.sum T') (V.sum V') (sumPattern W W')
      (sumPattern Wᵢ Uᵢ) (sumPattern Wₒ Uₒ) := by
  refine ⟨isTameOn_sumPattern h.isTameOn h'.isTameOn (fun x hx => ?_) (fun y hy => ?_), ?_, ?_⟩
  · rw [← ModelWithCorners.compl_boundary]
    intro hb
    have hb' : Sum.inl x ∈ (𝓡∂ (2 + 1)).boundary (V.sum V').carrier := by
      rw [(V.sum V').boundary_eq]
      rw [V.boundary_eq] at hb
      rcases hb with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨(q.1, Sum.inl q.2), hq, rfl⟩
      · exact Or.inr ⟨(q.1, Sum.inl q.2), hq, rfl⟩
    exact Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary
      (I := 𝓡∂ (2 + 1)) (M := (V.sum V').carrier)) hx hb'
  · rw [← ModelWithCorners.compl_boundary]
    intro hb
    have hb' : Sum.inr y ∈ (𝓡∂ (2 + 1)).boundary (V.sum V').carrier := by
      rw [(V.sum V').boundary_eq]
      rw [V'.boundary_eq] at hb
      rcases hb with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨(q.1, Sum.inr q.2), hq, rfl⟩
      · exact Or.inr ⟨(q.1, Sum.inr q.2), hq, rfl⟩
    exact Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary
      (I := 𝓡∂ (2 + 1)) (M := (V.sum V').carrier)) hy hb'
  all_goals refine ⟨?_⟩
  · obtain ⟨ε, hε, hl⟩ := h.inEnd.exists_depth
    obtain ⟨ε', hε', hr⟩ := h'.inEnd.exists_depth
    refine ⟨min ε ε', lt_min hε hε', fun t ht z => ?_⟩
    cases z with
    | inl z =>
      obtain ⟨a, b, c⟩ := hl t (ht.trans_le (min_le_left _ _)) z
      refine ⟨(inl_mem_support_sumPattern W W' _).trans
          (a.trans (inl_mem_support_sumPattern Wᵢ Uᵢ z).symm),
        ?_, fun _ _ => c _ _⟩
      show Sum.inl _ ∈ (sumPattern W W').front ↔ Sum.inl z ∈ (sumPattern Wᵢ Uᵢ).front
      simp only [sumPattern, mem_union, mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, or_false, exists_eq_right]
      exact b
    | inr z =>
      obtain ⟨a, b, c⟩ := hr t (ht.trans_le (min_le_right _ _)) z
      refine ⟨(inr_mem_support_sumPattern W W' _).trans
          (a.trans (inr_mem_support_sumPattern Wᵢ Uᵢ z).symm),
        ?_, fun _ _ => c _ _⟩
      show Sum.inr _ ∈ (sumPattern W W').front ↔ Sum.inr z ∈ (sumPattern Wᵢ Uᵢ).front
      simp only [sumPattern, mem_union, mem_image, Sum.inr.injEq, reduceCtorEq, and_false,
        exists_false, false_or, exists_eq_right]
      exact b
  · obtain ⟨ε, hε, hl⟩ := h.outEnd.exists_depth
    obtain ⟨ε', hε', hr⟩ := h'.outEnd.exists_depth
    refine ⟨min ε ε', lt_min hε hε', fun t ht z => ?_⟩
    cases z with
    | inl z =>
      obtain ⟨a, b, c⟩ := hl t (ht.trans_le (min_le_left _ _)) z
      refine ⟨(inl_mem_support_sumPattern W W' _).trans
          (a.trans (inl_mem_support_sumPattern Wₒ Uₒ z).symm),
        ?_, fun _ _ => c _ _⟩
      show Sum.inl _ ∈ (sumPattern W W').front ↔ Sum.inl z ∈ (sumPattern Wₒ Uₒ).front
      simp only [sumPattern, mem_union, mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, or_false, exists_eq_right]
      exact b
    | inr z =>
      obtain ⟨a, b, c⟩ := hr t (ht.trans_le (min_le_right _ _)) z
      refine ⟨(inr_mem_support_sumPattern W W' _).trans
          (a.trans (inr_mem_support_sumPattern Wₒ Uₒ z).symm),
        ?_, fun _ _ => c _ _⟩
      show Sum.inr _ ∈ (sumPattern W W').front ↔ Sum.inr z ∈ (sumPattern Wₒ Uₒ).front
      simp only [sumPattern, mem_union, mem_image, Sum.inr.injEq, reduceCtorEq, and_false,
        exists_false, false_or, exists_eq_right]
      exact b

end Bordisms

/-- An orientation preserving diffeomorphism of bordisms which fixes the ends is oriented relative
to them. -/
theorem isOrientedRelEnds_diffeomorph {P Q : ClosedOrientedManifold 2} {V V' : BordismB P Q}
    (d : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
    (hd : V.orientation.Preserves V'.orientation d) (hin : ∀ x, d (V.inEnd x) = V'.inEnd x)
    (hout : ∀ x, d (V.outEnd x) = V'.outEnd x) : IsOrientedRelEnds d.toHomeomorph where
  apply_inEnd := hin
  apply_outEnd := hout
  preservesAt x := by
    have hx : (connectedComponent x) ∈ 𝓝 x := by
      have : LocallyConnectedSpace V.carrier :=
        ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.carrier
      exact isOpen_connectedComponent.mem_nhds mem_connectedComponent
    obtain ⟨y, hy, hyi⟩ :=
      ((𝓡∂ (2 + 1)).dense_interior (M := V.carrier)).exists_mem_open isOpen_connectedComponent
        ⟨x, mem_connectedComponent⟩
    exact ⟨y, hyi, hy, d.mdifferentiable (by simp) y, hd y⟩

/-- The state of a union of two surfaces with circles. -/
def sumState {X Y : CircleSurface θ} (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern) :
    CircleMarks (X.sum Y).pattern :=
  circleMarksSum a b

variable {Z : RTTheory k θ D} {val : WallValues Z}

/-- The space of a state of a disjoint union, as a tensor product. -/
def stateJoin (Z : RTTheory k θ D) {X Y : CircleSurface θ} (a : CircleMarks X.pattern)
    (b : CircleMarks Y.pattern) :
    Z.obj (a.model.marked true) ⊗ Z.obj (b.model.marked true) ≅
      Z.obj ((sumState a b).model.marked true) :=
  Z.μ _ _ ≪≫ eqToIso (congrArg Z.obj (marked_circleModelSum a.model b.model true).symm)

variable (val) (hne : HasStates θ)

/-- The space of a disjoint union is the tensor product of the spaces. -/
def IsWallValue.circleSpaceSum (h : IsWallValue Z val) (X Y : CircleSurface θ)
    (hj : ∀ (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern),
      (stateProj val a ⊗ₘ stateProj val b) ≫ (stateJoin Z a b).hom =
        (stateJoin Z a b).hom ≫ stateProj val (sumState a b)) :
    circleSpace val hne X ⊗ circleSpace val hne Y ≅ circleSpace val hne (X.sum Y) where
  hom := (stateInclusion val hne (hne X).some ⊗ₘ stateInclusion val hne (hne Y).some) ≫
    (stateJoin Z _ _).hom ≫
      stateRetraction val hne (sumState (hne X).some (hne Y).some)
  inv := stateInclusion val hne (sumState (hne X).some (hne Y).some) ≫
    (stateJoin Z _ _).inv ≫
      (stateRetraction val hne (hne X).some ⊗ₘ stateRetraction val hne (hne Y).some)
  hom_inv_id := by
    simp only [Category.assoc]
    rw [h.stateRetraction_stateInclusion_assoc hne
        (sumState (hne X).some (hne Y).some),
      ← reassoc_of% (hj (hne X).some (hne Y).some), Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      h.stateProj_stateRetraction, h.stateProj_stateRetraction,
      h.stateInclusion_stateRetraction, h.stateInclusion_stateRetraction, id_tensorHom_id]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc,
      h.stateRetraction_stateInclusion, h.stateRetraction_stateInclusion,
      reassoc_of% (hj (hne X).some (hne Y).some), Iso.inv_hom_id_assoc,
      h.stateProj_stateRetraction hne (X := X.sum Y),
      h.stateInclusion_stateRetraction hne (X := X.sum Y)]

variable {val}

namespace IsWallValue

variable (h : IsWallValue Z val)
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cylinder between states of a union is the product of the cylinders between the states. -/
theorem cylinder_join (X Y : CircleSurface θ) (a a' : CircleMarks X.pattern)
    (b b' : CircleMarks Y.pattern) :
    (val (idCylinder X.surface) (productPattern X.pattern) a a' ⊗ₘ
        val (idCylinder Y.surface) (productPattern Y.pattern) b b') ≫ (stateJoin Z a' b').hom =
      (stateJoin Z a b).hom ≫ val (idCylinder (X.sum Y).surface)
        (productPattern (X.sum Y).pattern) (sumState a b) (sumState a' b') := by
  have hX := isWallBordism_productPattern (S := X.surface) X.isTameOn
  have hY := isWallBordism_productPattern (S := Y.surface) Y.isTameOn
  have hs := h.map_sum (idCylinder X.surface) (idCylinder Y.surface) (productPattern X.pattern)
    (productPattern Y.pattern) hX hY a a' b b'
  let p := cylinderSum X.surface.surface Y.surface.surface
  have hc : (sumPattern (productPattern X.pattern) (productPattern Y.pattern)).IsCarried
      p.toHomeomorph (productPattern (sumPattern X.pattern Y.pattern)) := by
    refine ⟨?_, fun z _ => Eventually.of_forall ?_, ?_⟩
    · rintro (z | z)
      · exact (inl_mem_support_sumPattern X.pattern Y.pattern _).trans
          (inl_mem_support_sumPattern (productPattern X.pattern) (productPattern Y.pattern) z).symm
      · exact (inr_mem_support_sumPattern X.pattern Y.pattern _).trans
          (inr_mem_support_sumPattern (productPattern X.pattern) (productPattern Y.pattern) z).symm
    · rintro (z | z)
      · show Sum.inl (cylinderProjection X.surface.surface z) ∈
          (sumPattern X.pattern Y.pattern).front ↔
            Sum.inl z ∈ (sumPattern (productPattern X.pattern) (productPattern Y.pattern)).front
        simp [sumPattern, productPattern]
      · show Sum.inr (cylinderProjection Y.surface.surface z) ∈
          (sumPattern X.pattern Y.pattern).front ↔
            Sum.inr z ∈ (sumPattern (productPattern X.pattern) (productPattern Y.pattern)).front
        simp [sumPattern, productPattern]
    · rintro ⟨z | z, hz⟩ <;> rfl
  have he : IsOrientedRelEnds (V := (idCylinder X.surface).toBordismB.sum
      (idCylinder Y.surface).toBordismB)
      (V' := cylinder (X.surface.sum Y.surface).surface) p.toHomeomorph :=
    isOrientedRelEnds_diffeomorph _ (preserves_cylinderSum _ _)
      (fun z => by rcases z with z | z <;> rfl) fun z => by rcases z with z | z <;> rfl
  have hcg := h.map_congr ((idCylinder X.surface).sum (idCylinder Y.surface))
    (idCylinder (X.surface.sum Y.surface)) _ _ p.toHomeomorph
    (hX.sum hY) (isWallBordism_productPattern (X.sum Y).isTameOn) he hc (add_zero 0)
    (circleMarksSum a b) (circleMarksSum a' b')
  simp only [stateJoin, Iso.trans_hom, eqToIso.hom, Category.assoc]
  exact hs.trans (congrArg (fun g => (Z.μ _ _).hom ≫ eqToHom _ ≫ g) hcg)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphism of a state of a union is the product of those of the states. -/
theorem stateProj_join (X Y : CircleSurface θ) (a : CircleMarks X.pattern)
    (b : CircleMarks Y.pattern) :
    (stateProj val a ⊗ₘ stateProj val b) ≫ (stateJoin Z a b).hom =
      (stateJoin Z a b).hom ≫ stateProj val (sumState a b) :=
  h.cylinder_join X Y a a b b

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The isomorphism of a union followed by the inclusion into a union of states. -/
@[reassoc]
theorem circleSpaceSum_hom_stateInclusion (X Y : CircleSurface θ) (a : CircleMarks X.pattern)
    (b : CircleMarks Y.pattern) :
    (h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ≫
        stateInclusion val hne (sumState a b) =
      (stateInclusion val hne a ⊗ₘ stateInclusion val hne b) ≫ (stateJoin Z a b).hom := by
  simp only [circleSpaceSum, Category.assoc]
  erw [h.stateRetraction_comp_stateInclusion]
  rw [← h.cylinder_join, tensorHom_comp_tensorHom_assoc, h.stateInclusion_cylinder,
    h.stateInclusion_cylinder]

variable {X Y X' Y' : CircleSurface θ}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The isomorphism of unions is natural for unions of walls. -/
theorem circleSpaceSum_natural (V : ExtendedBordismB X.surface X'.surface)
    (V' : ExtendedBordismB Y.surface Y'.surface) (W : WallPattern θ V.toBordismB.carrier)
    (W' : WallPattern θ V'.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern X'.pattern)
    (hW' : IsWallBordism V'.toBordismB W' Y.pattern Y'.pattern) :
    (wallMap val hne V W ⊗ₘ wallMap val hne V' W') ≫
        (h.circleSpaceSum val hne X' Y' (h.stateProj_join X' Y')).hom =
      (h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ≫
        wallMap val hne (X := X.sum Y) (Y := X'.sum Y') (V.sum V') (sumPattern W W') := by
  let a := (hne X).some
  let b := (hne Y).some
  let a' := (hne X').some
  let b' := (hne Y').some
  have hs := h.map_sum V V' W W' hW hW' a a' b b'
  have key : (val V W a a' ⊗ₘ val V' W' b b') ≫ (stateJoin Z a' b').hom =
      (stateJoin Z a b).hom ≫
        val (V.sum V') (sumPattern W W') (sumState a b) (sumState a' b') := by
    simp only [stateJoin, Iso.trans_hom, eqToIso.hom, Category.assoc]
    exact hs
  refine h.eq_of_stateInclusion hne (sumState a' b') ?_
  simp only [Category.assoc, h.circleSpaceSum_hom_stateInclusion, tensorHom_comp_tensorHom_assoc,
    h.wallMap_stateInclusion hne V W hW a a', h.wallMap_stateInclusion hne V' W' hW' b b']
  rw [h.wallMap_stateInclusion hne (X := X.sum Y) (Y := X'.sum Y') (V.sum V') (sumPattern W W')
    (hW.sum hW') (sumState a b) (sumState a' b'), h.circleSpaceSum_hom_stateInclusion_assoc,
    ← key, tensorHom_comp_tensorHom_assoc]

end IsWallValue

end FieldTheoryResults.RTDefect

end
