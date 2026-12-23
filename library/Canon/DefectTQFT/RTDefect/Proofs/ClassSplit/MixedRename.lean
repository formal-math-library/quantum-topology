/-
The action of isomorphisms of surfaces with several classes.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedValue
import Canon.DefectTQFT.RTDefect.Proofs.Value.RenameComp
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.Manifold.CollarTwist

/-!
# Isomorphisms of mixed surfaces

A diffeomorphism of mixed surfaces which keeps classes and carries circles to circles gives a
cylinder between them, hence a map of their spaces.  Followed or preceded by the map of a mixed
bordism it gives the map of the relabelled bordism, so these maps compose and are invertible, and
they commute with the maps of bordisms which correspond under them.  The Lagrangian subspaces of
the parts of the two surfaces need not correspond.

## Main definitions and results

* `FieldTheoryResults.RTDefect.exists_isCarried_reread`: the front sides near an end can be read through a
  carried pattern.
* `FieldTheoryResults.RTDefect.MixedIso`, `FieldTheoryResults.RTDefect.mixedRename`: isomorphisms and their maps.
* `FieldTheoryResults.RTDefect.mixedRename_comp_mixedMap`, `FieldTheoryResults.RTDefect.mixedMap_comp_mixedRename`,
  `FieldTheoryResults.RTDefect.mixedRename_square`: composites with bordisms.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Reread

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Walls which are a product near an end can be changed, away from the walls only, to the product
of a pattern carried by the identity, without change outside that collar. -/
theorem exists_isCarried_reread {Y V : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace V] [T2Space V] {c : EuclideanHalfSpace 1 × Y → V} (hc : IsOpenEmbedding c)
    {W : WallPattern θ V} {Wy Wx : WallPattern θ Y} (hp : WallPattern.IsProductNearEnd c W Wy)
    (hx : Wy.IsCarried id Wx) :
    ∃ W' : WallPattern θ V, W'.support = W.support ∧
      (∀ z (h : z ∈ W'.support) (h' : z ∈ W.support), W'.colour ⟨z, h⟩ = W.colour ⟨z, h'⟩) ∧
      W.IsCarried id W' ∧ WallPattern.IsProductNearEnd c W' Wx ∧
      ∀ z ∉ range c, z ∈ W'.front ↔ z ∈ W.front := by
  obtain ⟨ε, hε, h⟩ := hp.exists_depth
  let A : Set V := c '' {p | Manifold.halfLineCoord p.1 ≤ ε / 2}
  let W' : WallPattern θ V :=
    ⟨W.support, (W.front \ A) ∪ c '' {p | Manifold.halfLineCoord p.1 ≤ ε / 2 ∧ p.2 ∈ Wx.front},
      W.colour⟩
  have hA : IsClosed A :=
    (((Manifold.isCompact_halfLineCoord_le (ε / 2)).prod isCompact_univ).of_isClosed_subset
      ((isClosed_le (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const))
      (fun p hp => ⟨hp, mem_univ _⟩) |>.image hc.continuous).isClosed
  have hin : ∀ p, Manifold.halfLineCoord p.1 ≤ ε / 2 → (c p ∈ W'.front ↔ p.2 ∈ Wx.front) :=
    fun p hp => by
      have : c p ∈ A := ⟨p, hp, rfl⟩
      show c p ∈ (W.front \ A) ∪ _ ↔ _
      simp [this, hc.injective.mem_set_image, hp]
  have hout : ∀ z ∉ A, z ∈ W'.front ↔ z ∈ W.front := fun z hz => by
    have h' : z ∉ c '' {p | Manifold.halfLineCoord p.1 ≤ ε / 2 ∧ p.2 ∈ Wx.front} :=
      fun ⟨p, hp, e⟩ => hz ⟨p, hp.1, e⟩
    show z ∈ (W.front \ A) ∪ _ ↔ _
    simp [hz, h']
  refine ⟨W', rfl, fun _ _ _ => rfl, ⟨fun _ => Iff.rfl, fun z hz => ?_, fun _ => rfl⟩,
    ⟨ε / 2, half_pos hε, fun t ht y => ?_⟩, fun z hz => hout z fun ⟨p, _, e⟩ => hz ⟨p, e⟩⟩
  · by_cases hzA : z ∈ A
    · obtain ⟨p, hp, rfl⟩ := hzA
      have hlt : Manifold.halfLineCoord p.1 < ε := lt_of_le_of_lt hp (half_lt_self hε)
      have hy : p.2 ∈ Wy.support := (h p.1 hlt p.2).1.1 hz
      rw [← hc.map_nhds_eq p]
      refine eventually_map.2 ?_
      filter_upwards [((Manifold.continuous_halfLineCoord.comp continuous_fst).tendsto p).eventually
        (Iio_mem_nhds hlt), (continuous_snd.tendsto p).eventually (hx.mem_front_iff _ hy)]
        with q hq hf
      change Manifold.halfLineCoord q.1 < ε at hq
      change c q ∈ W'.front ↔ c q ∈ W.front
      by_cases hq' : Manifold.halfLineCoord q.1 ≤ ε / 2
      · rw [hin q hq', (h q.1 hq q.2).2.1]
        exact hf
      · exact hout _ fun ⟨q', hq'', e⟩ => hq' (hc.injective e ▸ hq'')
    · exact ((hA.isOpen_compl.eventually_mem hzA)).mono fun q hq => hout q hq
  · have hlt : t.1 0 < ε := ht.trans (half_lt_self hε)
    refine ⟨(h t hlt y).1.trans (hx.mem_support_iff y).symm, hin (t, y) ht.le, fun h₁ h₂ => ?_⟩
    exact ((h t hlt y).2.2 h₁ ((hx.mem_support_iff y).1 h₂)).trans
      (hx.colour_eq ⟨y, (hx.mem_support_iff y).1 h₂⟩).symm

variable {X Y U : CircleSurface θ}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The circles of the source read in the target. -/
theorem CircleIso.isCarried_comap (g : CircleIso X Y) :
    Y.pattern.IsCarried id (patternComap g.toDiffeomorph.symm X.pattern) :=
  isCarried_patternComap_of_comm (f := id)
    (g.isCarried.symm (h := g.toDiffeomorph.toHomeomorph)) continuous_id fun _ => rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Walls into a surface can be read through an isomorphism onto it. -/
theorem CircleIso.exists_pattern_relabelIn (g : CircleIso X Y)
    {V : BordismB Y.surface.surface U.surface.surface} {W : WallPattern θ V.carrier}
    (hW : IsWallBordism V W Y.pattern U.pattern) :
    ∃ W' : WallPattern θ V.carrier, W.IsCarried id W' ∧
      IsWallBordism (S := X.surface) (S' := U.surface) (V.relabelIn g.toDiffeomorph g.preserves)
        W' X.pattern U.pattern := by
  obtain ⟨W', hs, hcol, hid, ⟨ε, hε, hp⟩, hout⟩ := exists_isCarried_reread
    (V.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      V.injective_inCollar) hW.inEnd g.isCarried_comap
  obtain ⟨ε', hε', hp'⟩ := hW.outEnd.exists_depth
  refine ⟨W', hid, isTameOn_of_eventually hW.isTameOn hs (fun x hx => hid.mem_front_iff x hx.1)
    fun x hx => hcol x.1 x.2 hx, ⟨ε, hε, fun t ht x => ?_⟩, ⟨ε', hε', fun t ht y => ?_⟩⟩
  · obtain ⟨a, b, c⟩ := hp t ht (g.toDiffeomorph x)
    have e := g.toDiffeomorph.symm_apply_apply x
    refine ⟨a.trans (iff_of_eq (congrArg (· ∈ X.pattern.support) e)),
      b.trans (iff_of_eq (congrArg (· ∈ X.pattern.front) e)), fun h₁ h₂ => ?_⟩
    exact (c h₁ (a.1 h₁)).trans (congrArg X.pattern.colour (Subtype.ext e))
  · obtain ⟨a, b, c⟩ := hp' t ht y
    have hy : V.outCollar (t, y) ∉ range V.inCollar :=
      Set.disjoint_right.1 V.disjoint_range ⟨_, rfl⟩
    exact ⟨(iff_of_eq (congrArg (V.outCollar (t, y) ∈ ·) hs)).trans a, (hout _ hy).trans b,
      fun h₁ h₂ => (hcol _ h₁ (hs ▸ h₁)).trans (c _ h₂)⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Walls out of a surface can be read through an isomorphism from it. -/
theorem CircleIso.exists_pattern_relabelOut (g : CircleIso Y U)
    {V : BordismB X.surface.surface Y.surface.surface} {W : WallPattern θ V.carrier}
    (hW : IsWallBordism V W X.pattern Y.pattern) :
    ∃ W' : WallPattern θ V.carrier, W.IsCarried id W' ∧
      IsWallBordism (S := X.surface) (S' := U.surface) (V.relabelOut g.toDiffeomorph g.preserves)
        W' X.pattern U.pattern := by
  obtain ⟨W', hs, hcol, hid, ⟨ε, hε, hp⟩, hout⟩ := exists_isCarried_reread
    (V.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      V.injective_outCollar) hW.outEnd
    (show Y.pattern.IsCarried id (patternComap g.toDiffeomorph U.pattern) from
      isCarried_patternComap_of_comm (f := id) g.isCarried continuous_id fun _ => rfl)
  obtain ⟨ε', hε', hp'⟩ := hW.inEnd.exists_depth
  refine ⟨W', hid, isTameOn_of_eventually hW.isTameOn hs (fun x hx => hid.mem_front_iff x hx.1)
    fun x hx => hcol x.1 x.2 hx, ⟨ε', hε', fun t ht x => ?_⟩, ⟨ε, hε, fun t ht y => ?_⟩⟩
  · obtain ⟨a, b, c⟩ := hp' t ht x
    have hx : V.inCollar (t, x) ∉ range V.outCollar :=
      Set.disjoint_left.1 V.disjoint_range ⟨_, rfl⟩
    exact ⟨(iff_of_eq (congrArg (V.inCollar (t, x) ∈ ·) hs)).trans a, (hout _ hx).trans b,
      fun h₁ h₂ => (hcol _ h₁ (hs ▸ h₁)).trans (c _ h₂)⟩
  · obtain ⟨a, b, c⟩ := hp t ht (g.toDiffeomorph.symm y)
    have e := g.toDiffeomorph.apply_symm_apply y
    refine ⟨a.trans (iff_of_eq (congrArg (· ∈ U.pattern.support) e)),
      b.trans (iff_of_eq (congrArg (· ∈ U.pattern.front) e)), fun h₁ h₂ => ?_⟩
    exact (c h₁ (a.1 h₁)).trans (congrArg U.pattern.colour (Subtype.ext e))

variable {X' Y' : CircleSurface θ} {D : k} {Z : RTTheory k θ D} {val : WallValues Z}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Walls which correspond under isomorphisms of their ends have maps which correspond. -/
theorem IsWallValue.renameMap_square (h : IsWallValue Z val) (hne : HasStates θ)
    (g : CircleIso X X') (g' : CircleIso Y Y') (V : ExtendedBordismB X.surface Y.surface)
    (V' : ExtendedBordismB X'.surface Y'.surface) (W : WallPattern θ V.toBordismB.carrier)
    (W' : WallPattern θ V'.toBordismB.carrier)
    (hW : IsWallBordism V.toBordismB W X.pattern Y.pattern)
    (hW' : IsWallBordism V'.toBordismB W' X'.pattern Y'.pattern)
    (e : V.toBordismB.carrier ≃ₜ V'.toBordismB.carrier)
    (he : IsOrientedRelEnds (V := V.toBordismB.relabelOut g'.toDiffeomorph g'.preserves)
      (V' := V'.toBordismB.relabelIn g.toDiffeomorph g.preserves) e)
    (hc : W.IsCarried e W') (hn : V.weight = V'.weight) :
    wallMap val hne V W ≫ renameMap val hne g' = renameMap val hne g ≫ wallMap val hne V' W' := by
  obtain ⟨W₀, h₀, hW₀⟩ := g'.exists_pattern_relabelOut hW
  obtain ⟨W₁, h₁, hW₁⟩ := g.exists_pattern_relabelIn hW'
  rw [h.wallMap_comp_renameMap hne g' V W W₀ hW hW₀ h₀,
    h.renameMap_comp_wallMap hne g V' W' W₁ hW' hW₁ h₁]
  exact h.wallMap_congr hne (X := X) (Y := Y')
    ⟨V.toBordismB.relabelOut g'.toDiffeomorph g'.preserves, V.weight⟩
    ⟨V'.toBordismB.relabelIn g.toDiffeomorph g.preserves, V'.weight⟩ W₀ W₁ e hW₀ hW₁ he
    (((h₀.symm (h := Homeomorph.refl _)).trans hc continuous_id).trans h₁ e.continuous) hn

end Reread

/-- A locally constant function is kept by a motion along a collar. -/
theorem apply_collarTwist {Y V K : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    {c : EuclideanHalfSpace 1 × Y → V} (hc : Continuous c) (hinj : Injective c)
    (cls : LocallyConstant V K) (φ : ℝ → ℝ) (x : V) :
    cls (Manifold.collarTwist c φ x) = cls x := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [Manifold.collarTwist_apply hinj]
    exact (apply_collar_eq hc cls _ p.2).trans (apply_collar_eq hc cls _ p.2).symm
  · rw [Manifold.collarTwist_of_notMem_range hx]

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)}

/-- A diffeomorphism of mixed surfaces which keeps the classes and the subspace of the surface
and carries the circles of every class. -/
structure MixedIso (X Y : MixedSurface θ) where
  /-- The diffeomorphism. -/
  toDiffeomorph : X.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.surface.carrier
  preserves : X.surface.surface.orientation.Preserves Y.surface.surface.orientation toDiffeomorph
  comap_lagrangian : X.surface.lagrangian.comap
    (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨toDiffeomorph, toDiffeomorph.continuous⟩) =
      Y.surface.lagrangian
  cls_apply : ∀ x, Y.cls (toDiffeomorph x) = X.cls x
  isCarried : ∀ r, (X.pattern r).IsCarried toDiffeomorph (Y.pattern r)

variable {X Y U X' Y' : MixedSurface θ}

/-- The circles of one class on the whole of a mixed surface. -/
abbrev MixedSurface.circles (X : MixedSurface θ) (r : K) : CircleSurface (θ r) :=
  ⟨X.surface, X.pattern r, X.isTameOn r⟩

namespace MixedIso

/-- The isomorphism of the circles of one class. -/
abbrev circles (g : MixedIso X Y) (r : K) : CircleIso (X.circles r) (Y.circles r) :=
  ⟨g.toDiffeomorph, g.preserves, g.comap_lagrangian, g.isCarried r⟩

/-- The identity of a mixed surface. -/
def refl (X : MixedSurface θ) : MixedIso X X where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := Manifold.Orientation.Preserves.id _
  comap_lagrangian := by
    rw [show (⟨Diffeomorph.refl (𝓡 2) X.surface.surface.carrier ∞, _⟩ :
      C(X.surface.surface.carrier, X.surface.surface.carrier)) = ContinuousMap.id _ from rfl,
      AlgebraicTopology.singularCohomologyB.map_id, Submodule.comap_id]
  cls_apply _ := rfl
  isCarried _ := WallPattern.isCarried_refl _

/-- One isomorphism of mixed surfaces after another. -/
def trans (g : MixedIso X Y) (g' : MixedIso Y U) : MixedIso X U where
  toDiffeomorph := g.toDiffeomorph.trans g'.toDiffeomorph
  preserves := Manifold.Orientation.Preserves.diffeomorph_trans g.preserves g'.preserves
  comap_lagrangian := by
    rw [show (⟨g.toDiffeomorph.trans g'.toDiffeomorph, _⟩ :
        C(X.surface.surface.carrier, U.surface.surface.carrier)) =
      (⟨g'.toDiffeomorph, g'.toDiffeomorph.continuous⟩ : C(_, _)).comp
        ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ from rfl,
      AlgebraicTopology.singularCohomologyB.map_comp, Submodule.comap_comp, g.comap_lagrangian,
      g'.comap_lagrangian]
  cls_apply x := (g'.cls_apply _).trans (g.cls_apply x)
  isCarried r := (g.isCarried r).trans (g'.isCarried r) g.toDiffeomorph.continuous

/-- The cylinder of an isomorphism. -/
def cylinder (g : MixedIso X Y) : MixedBordism X Y where
  bordism := ⟨(BordismB.cylinder Y.surface.surface).relabelIn g.toDiffeomorph g.preserves, 0⟩
  cls := (mixedProduct Y).cls
  apply_inEnd x := ((mixedProduct Y).apply_inEnd (g.toDiffeomorph x)).trans (g.cls_apply x)
  apply_outEnd := (mixedProduct Y).apply_outEnd
  pattern r := (g.circles r).pattern
  isWallBordism r := (g.circles r).isWallBordism_pattern

end MixedIso

variable {D : K → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)}

/-- The map of an isomorphism of mixed surfaces. -/
def mixedRename (κ : k) (u : EmptyUnits val hne) (g : MixedIso X Y) :
    mixedSpace val hne X ⟶ mixedSpace val hne Y :=
  mixedMap κ u g.cylinder

variable (h : ∀ r, IsWallValue (Z r) (val r)) {κ : k} (hκ : κ ≠ 0)
  (hw : IsWeightFactor val hne κ) (u : EmptyUnits val hne)
include h hκ hw

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **An isomorphism followed by a bordism** gives any bordism which is the relabelled one up to a
homeomorphism relative to the ends. -/
theorem mixedRename_comp_mixedMap (g : MixedIso X Y) (M : MixedBordism Y U) (N : MixedBordism X U)
    (e : M.bordism.toBordismB.carrier ≃ₜ N.bordism.toBordismB.carrier)
    (he : IsOrientedRelEnds (V := M.bordism.toBordismB.relabelIn g.toDiffeomorph g.preserves)
      (V' := N.bordism.toBordismB) e)
    (hc : ∀ x, N.cls (e x) = M.cls x)
    (hW : ∀ r ∈ M.classes, (M.pattern r).IsCarried e (N.pattern r))
    (hn : M.bordism.weight = N.bordism.weight) :
    mixedRename κ u g ≫ mixedMap κ u M = mixedMap κ u N := by
  choose W' hW' hW'' using fun r => (g.circles r).exists_pattern_relabelIn (U := U.circles r)
    (M.isWallBordism r)
  let R : MixedBordism X U :=
    { bordism := ⟨M.bordism.toBordismB.relabelIn g.toDiffeomorph g.preserves, M.bordism.weight⟩
      cls := M.cls
      apply_inEnd := fun x => (M.apply_inEnd (g.toDiffeomorph x)).trans (g.cls_apply x)
      apply_outEnd := M.apply_outEnd
      pattern := W'
      isWallBordism := hW'' }
  have hdepth : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ M.classes, ∀ (t : EuclideanHalfSpace 1),
      t.1 0 < ε → ∀ y, (M.bordism.toBordismB.inCollar (t, y) ∈ (M.pattern r).support ↔
          y ∈ (Y.pattern r).support) ∧
        (M.bordism.toBordismB.inCollar (t, y) ∈ (M.pattern r).front ↔ y ∈ (Y.pattern r).front) ∧
        ∀ (h₁ : M.bordism.toBordismB.inCollar (t, y) ∈ (M.pattern r).support)
          (h₂ : y ∈ (Y.pattern r).support),
            (M.pattern r).colour ⟨_, h₁⟩ = (Y.pattern r).colour ⟨y, h₂⟩ := by
    refine (M.classes.eventually_all).2 fun r _ => ?_
    obtain ⟨ε, hε, hp⟩ := (M.isWallBordism r).inEnd.exists_depth
    exact eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hε).mono fun δ hδ t ht =>
      hp t (ht.trans hδ))
  obtain ⟨ε, hall, hε⟩ := (hdepth.and self_mem_nhdsWithin).exists
  obtain ⟨Φ, β, hg⟩ := exists_isGluing_relabelIn_cylinder g.toDiffeomorph g.preserves
    g.comap_lagrangian M.bordism (hε : (0 : ℝ) < ε)
  have hsh := (Manifold.injective_shrunkCollar M.bordism.toBordismB.injective_inCollar
    (hε : (0 : ℝ) < ε))
  have hshc : Continuous (Manifold.shrunkCollar M.bordism.toBordismB.inCollar ε) :=
    (IsLocalDiffeomorph.contMDiff
      (M.bordism.toBordismB.shrinkInCollar
        (hε : (0 : ℝ) < ε)).isLocalDiffeomorph_inCollar).continuous
  rw [← mixedMap_congr h κ u R N e he hc (fun r hr => ?_) hn]
  · refine (mixedMap_comp h hκ hw u g.cylinder M R hg (fun w => ?_)
      (fun x => apply_collarTwist hshc hsh M.cls Φ x) (fun r hr => ?_) fun r hr => ?_).symm
    · exact (apply_collar_eq (IsLocalDiffeomorph.contMDiff
        M.bordism.toBordismB.isLocalDiffeomorph_inCollar).continuous M.cls _ _).trans
          (M.apply_inEnd _)
    · exact ((g.circles r).isCarried_pattern.trans (isCarried_into_collar (hall r hr) (fun w =>
        (Manifold.halfLineMap (SmoothReparam.shrink ε)
          (Manifold.halfLineMk (β (cylinderDiffeomorph Y.surface.surface w).1)),
            (cylinderDiffeomorph Y.surface.surface w).2))
        (fun _ => Manifold.halfLineCoord_halfLineMap_shrink_lt hε _) _ rfl rfl fun _ _ => rfl)
        continuous_id).trans (hW' r) hg.1.continuous_left
    · exact (isCarried_collarTwist hε M.bordism.toBordismB.injective_inCollar (hall r hr) Φ).trans
        (hW' r) hg.1.continuous_right
  · exact ((hW' r).symm (h := Homeomorph.refl _)).trans (hW r hr) continuous_id

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **A bordism followed by an isomorphism** gives any bordism which is the relabelled one up to a
homeomorphism relative to the ends. -/
theorem mixedMap_comp_mixedRename (M : MixedBordism X Y) (g : MixedIso Y U) (N : MixedBordism X U)
    (e : M.bordism.toBordismB.carrier ≃ₜ N.bordism.toBordismB.carrier)
    (he : IsOrientedRelEnds (V := M.bordism.toBordismB.relabelOut g.toDiffeomorph g.preserves)
      (V' := N.bordism.toBordismB) e)
    (hc : ∀ x, N.cls (e x) = M.cls x)
    (hW : ∀ r ∈ M.classes, (M.pattern r).IsCarried e (N.pattern r))
    (hn : M.bordism.weight = N.bordism.weight) :
    mixedMap κ u M ≫ mixedRename κ u g = mixedMap κ u N := by
  choose W' hW' hW'' using fun r => (g.circles r).exists_pattern_relabelOut (X := X.circles r)
    (M.isWallBordism r)
  let V' := M.bordism.toBordismB.relabelOut g.toDiffeomorph g.preserves
  have hcls : ∀ y, M.cls (V'.outEnd y) = U.cls y := fun y => by
    refine (M.apply_outEnd (g.toDiffeomorph.symm y)).trans ?_
    rw [← g.cls_apply]
    exact congrArg U.cls (g.toDiffeomorph.apply_symm_apply y)
  let R : MixedBordism X U :=
    { bordism := ⟨V', M.bordism.weight⟩
      cls := M.cls
      apply_inEnd := M.apply_inEnd
      apply_outEnd := hcls
      pattern := W'
      isWallBordism := hW'' }
  have hdepth : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ M.classes, ∀ (t : EuclideanHalfSpace 1),
      t.1 0 < ε → ∀ y, (V'.outCollar (t, y) ∈ (W' r).support ↔ y ∈ (U.pattern r).support) ∧
        (V'.outCollar (t, y) ∈ (W' r).front ↔ y ∈ (U.pattern r).front) ∧
        ∀ (h₁ : V'.outCollar (t, y) ∈ (W' r).support) (h₂ : y ∈ (U.pattern r).support),
            (W' r).colour ⟨_, h₁⟩ = (U.pattern r).colour ⟨y, h₂⟩ := by
    refine (M.classes.eventually_all).2 fun r _ => ?_
    obtain ⟨ε, hε, hp⟩ := (hW'' r).outEnd.exists_depth
    exact eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hε).mono fun δ hδ t ht =>
      hp t (ht.trans hδ))
  obtain ⟨ε, hall, hε⟩ := (hdepth.and self_mem_nhdsWithin).exists
  obtain ⟨σ, β, hg⟩ := exists_isGluing_relabelOut_cylinder g.toDiffeomorph g.preserves
    g.comap_lagrangian M.bordism (hε : (0 : ℝ) < ε)
  have hsh := Manifold.injective_shrunkCollar V'.injective_outCollar (hε : (0 : ℝ) < ε)
  have hshc : Continuous (Manifold.shrunkCollar V'.outCollar ε) :=
    (IsLocalDiffeomorph.contMDiff
      (V'.shrinkOutCollar (hε : (0 : ℝ) < ε)).isLocalDiffeomorph_outCollar).continuous
  rw [← mixedMap_congr h κ u R N e he hc (fun r hr => ?_) hn]
  · refine (mixedMap_comp h hκ hw u M g.cylinder R hg
      (fun x => apply_collarTwist hshc hsh M.cls σ x) (fun w => ?_) (fun r hr => ?_)
      fun r hr => ?_).symm
    · exact (apply_collar_eq
        (IsLocalDiffeomorph.contMDiff V'.isLocalDiffeomorph_outCollar).continuous
        M.cls _ _).trans (hcls _)
    · exact (hW' r).trans (isCarried_collarTwist hε V'.injective_outCollar (hall r hr) σ)
        continuous_id
    · exact (g.circles r).isCarried_pattern.trans (isCarried_into_collar (hall r hr) (fun w =>
        (Manifold.halfLineMap (SmoothReparam.shrink ε)
          (Manifold.halfLineMk (1 - β (cylinderDiffeomorph U.surface.surface w).1)),
            (cylinderDiffeomorph U.surface.surface w).2))
        (fun _ => Manifold.halfLineCoord_halfLineMap_shrink_lt hε _) _ rfl rfl fun _ _ => rfl)
        continuous_id
  · exact ((hW' r).symm (h := Homeomorph.refl _)).trans (hW r hr) continuous_id

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The maps of isomorphisms compose. -/
theorem mixedRename_trans (g : MixedIso X Y) (g' : MixedIso Y U) :
    mixedRename κ u g ≫ mixedRename κ u g' = mixedRename κ u (g.trans g') :=
  mixedRename_comp_mixedMap h hκ hw u g g'.cylinder (g.trans g').cylinder (Homeomorph.refl _)
    ⟨fun _ => rfl, fun _ => rfl, (isOrientedRelEnds_diffeomorph
      (V := (g.trans g').cylinder.bordism.toBordismB) (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun _ => rfl).preservesAt⟩
    (fun _ => rfl)
    (fun r _ => (g'.circles r).isCarried_pattern.trans
      (((g.trans g').circles r).isCarried_pattern.symm (h := Homeomorph.refl _)) continuous_id) rfl

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] hκ hw in
/-- The identity isomorphism has the identity map. -/
theorem mixedRename_refl (X : MixedSurface θ) : mixedRename κ u (MixedIso.refl X) = 𝟙 _ :=
  (mixedMap_congr h κ u (MixedIso.refl X).cylinder (mixedProduct X) (Homeomorph.refl _)
    ⟨fun _ => rfl, fun _ => rfl, (isOrientedRelEnds_diffeomorph
      (V := BordismB.cylinder X.surface.surface) (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun _ => rfl).preservesAt⟩
    (fun _ => rfl) (fun r _ => ((MixedIso.refl X).circles r).isCarried_pattern) rfl).trans
    (mixedMap_product h κ u X)

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **Bordisms which correspond under isomorphisms of their ends** have maps which correspond. -/
theorem mixedRename_square (g : MixedIso X X') (g' : MixedIso Y Y') (M : MixedBordism X Y)
    (M' : MixedBordism X' Y')
    (e : M.bordism.toBordismB.carrier ≃ₜ M'.bordism.toBordismB.carrier)
    (hin : ∀ x, e (M.bordism.toBordismB.inEnd x) = M'.bordism.toBordismB.inEnd (g.toDiffeomorph x))
    (hout : ∀ y,
      e (M.bordism.toBordismB.outEnd y) = M'.bordism.toBordismB.outEnd (g'.toDiffeomorph y))
    (hpres : ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) e y ∧
        M.bordism.toBordismB.orientation.PreservesAt M'.bordism.toBordismB.orientation e y)
    (hc : ∀ x, M'.cls (e x) = M.cls x)
    (hW : ∀ r ∈ M.classes, (M.pattern r).IsCarried e (M'.pattern r))
    (hn : M.bordism.weight = M'.bordism.weight) :
    mixedMap κ u M ≫ mixedRename κ u g' = mixedRename κ u g ≫ mixedMap κ u M' := by
  choose W' hW' hW'' using fun r => (g.circles r).exists_pattern_relabelIn (U := Y'.circles r)
    (M'.isWallBordism r)
  let N : MixedBordism X Y' :=
    { bordism := ⟨M'.bordism.toBordismB.relabelIn g.toDiffeomorph g.preserves, M'.bordism.weight⟩
      cls := M'.cls
      apply_inEnd := fun x => (M'.apply_inEnd (g.toDiffeomorph x)).trans (g.cls_apply x)
      apply_outEnd := M'.apply_outEnd
      pattern := W'
      isWallBordism := hW'' }
  rw [mixedRename_comp_mixedMap h hκ hw u g M' N (Homeomorph.refl _)
      (isOrientedRelEnds_diffeomorph (V := N.bordism.toBordismB) (Diffeomorph.refl _ _ _)
        (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun _ => rfl)
      (fun _ => rfl) (fun r _ => hW' r) rfl,
    mixedMap_comp_mixedRename h hκ hw u M g' N e
      ⟨hin, fun y => ?_, hpres⟩ hc
      (fun r hr => (hW r hr).trans (hW' r) e.continuous) hn]
  exact (hout (g'.toDiffeomorph.symm y)).trans
    (congrArg M'.bordism.toBordismB.outEnd (g'.toDiffeomorph.apply_symm_apply y))

end FieldTheoryResults.RTDefect

end
