/-
Diffeomorphisms of surfaces with circles act on their spaces.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.Sum
import Canon.DefectTQFT.RTDefect.Proofs.Value.Transport
import Canon.DGGPR.Proofs.Universal.SurfaceIso

/-!
# The action of diffeomorphisms of surfaces with circles

A diffeomorphism of extended surfaces which carries circles to circles gives a cylinder between
them; its map is read on states as the operator of the diffeomorphism followed by the cylinder
between the carried state and the state of the target.

## Main definitions and results

* `FieldTheoryResults.RTDefect.CircleIso`: the diffeomorphisms in question.
* `FieldTheoryResults.RTDefect.renameMap`: their maps.
* `FieldTheoryResults.RTDefect.IsWallValue.renameMap_stateInclusion`: the maps on renumbered states.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- A diffeomorphism of extended surfaces which carries circles to circles. -/
structure CircleIso (X Y : CircleSurface θ) where
  /-- The diffeomorphism. -/
  toDiffeomorph : X.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.surface.carrier
  preserves : X.surface.surface.orientation.Preserves Y.surface.surface.orientation toDiffeomorph
  comap_lagrangian : X.surface.lagrangian.comap
    (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨toDiffeomorph, toDiffeomorph.continuous⟩) =
      Y.surface.lagrangian
  isCarried : X.pattern.IsCarried toDiffeomorph Y.pattern

variable {X Y : CircleSurface θ}

/-- The cylinder whose incoming end is read through the diffeomorphism. -/
abbrev CircleIso.cylinder (g : CircleIso X Y) : ExtendedBordismB X.surface Y.surface :=
  ⟨(BordismB.cylinder Y.surface.surface).relabelIn g.toDiffeomorph g.preserves, 0⟩

/-- The state carried by the diffeomorphism. -/
abbrev CircleIso.mapState (g : CircleIso X Y) (a : CircleMarks X.pattern) :
    CircleMarks Y.pattern :=
  circleMarksMap g.toDiffeomorph g.preserves g.isCarried a

/-- The walls on the cylinder of an isomorphism: the product of the circles of the target, with
the front side of the source below the height one third. -/
def CircleIso.pattern (g : CircleIso X Y) : WallPattern θ g.cylinder.toBordismB.carrier where
  support := (productPattern Y.pattern).support
  front := {w | if ((cylinderDiffeomorph Y.surface.surface w).1 : ℝ) < 1 / 3 then
    g.toDiffeomorph.symm (cylinderProjection Y.surface.surface w) ∈ X.pattern.front
    else cylinderProjection Y.surface.surface w ∈ Y.pattern.front}
  colour := (productPattern Y.pattern).colour

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Walls with the support and colours of tame walls whose front sides agree near them are tame. -/
theorem isTameOn_of_eventually {Z : Type*} [TopologicalSpace Z] {n : ℕ} [NeZero n]
    {W W' : WallPattern θ Z} {U : Set Z} (h : W.IsTameOn n U) (hs : W'.support = W.support)
    (hf : ∀ x ∈ W.support ∩ U, ∀ᶠ y in 𝓝 x, y ∈ W'.front ↔ y ∈ W.front)
    (hc : ∀ (x : W'.support) (hx : x.1 ∈ W.support), W'.colour x = W.colour ⟨x, hx⟩) :
    W'.IsTameOn n U := by
  refine ⟨hs ▸ h.isClosed, fun x hx => ?_, fun x => ?_⟩
  · rw [hs] at hx
    obtain ⟨φ, hxφ, hφ⟩ := h.exists_chart x hx
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 (hf x hx)
    refine ⟨φ.restrOpen N hNo, ⟨hxφ, hxN⟩, ?_⟩
    rintro y ⟨hy, hyN⟩
    obtain ⟨h₁, h₂, h₃⟩ := hφ y hy
    exact ⟨(Set.ext_iff.1 hs y).trans h₁, fun hp => (hN y hyN).2 (h₂ hp),
      fun hn hm => h₃ hn ((hN y hyN).1 hm)⟩
  · have hx : x.1 ∈ W.support := (Set.ext_iff.1 hs x.1).1 x.2
    have hcont : Continuous fun y : W'.support =>
        (⟨y.1, (Set.ext_iff.1 hs y.1).1 y.2⟩ : W.support) :=
      continuous_subtype_val.subtype_mk _
    exact ((hcont.tendsto x).eventually (h.eventually_colour_eq ⟨x.1, hx⟩)).mono fun y e =>
      (hc y _).trans (e.trans (hc x hx).symm)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Near the walls the front side is that of the product of the target. -/
theorem CircleIso.eventually_front_iff (g : CircleIso X Y)
    {w : g.cylinder.toBordismB.carrier} (hw : w ∈ g.pattern.support) :
    ∀ᶠ z in 𝓝 w, z ∈ g.pattern.front ↔ z ∈ (productPattern Y.pattern).front := by
  have hx : g.toDiffeomorph.symm (cylinderProjection Y.surface.surface w) ∈ X.pattern.support := by
    rw [← g.isCarried.mem_support_iff, g.toDiffeomorph.apply_symm_apply]
    exact hw
  have hcont : Continuous fun z : g.cylinder.toBordismB.carrier =>
      g.toDiffeomorph.symm (cylinderProjection Y.surface.surface z) :=
    g.toDiffeomorph.symm.continuous.comp
      (continuous_snd.comp (cylinderDiffeomorph Y.surface.surface).continuous)
  refine ((hcont.tendsto w).eventually (g.isCarried.mem_front_iff _ hx)).mono fun z hz => ?_
  rw [g.toDiffeomorph.apply_symm_apply] at hz
  simp only [CircleIso.pattern, mem_ofPred_eq]
  split_ifs
  exacts [hz.symm, Iff.rfl]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- These walls are those of a bordism from the source to the target. -/
theorem CircleIso.isWallBordism_pattern (g : CircleIso X Y) :
    IsWallBordism (S := X.surface) (S' := Y.surface) g.cylinder.toBordismB g.pattern X.pattern
      Y.pattern := by
  have h := isWallBordism_productPattern (S := Y.surface) Y.isTameOn
  refine ⟨isTameOn_of_eventually h.isTameOn rfl (fun x hx => g.eventually_front_iff hx.1)
      fun _ _ => rfl,
    ⟨1 / 2, by norm_num, fun t ht y => ⟨g.isCarried.mem_support_iff y, ?_,
      fun _ hy => g.isCarried.colour_eq ⟨y, hy⟩⟩⟩,
    ⟨1 / 2, by norm_num, fun t ht y => ⟨Iff.rfl, ?_, fun _ _ => rfl⟩⟩⟩
  · change (if ((cylinderInCollar Y.surface.surface.carrier (t, g.toDiffeomorph y)).1 : ℝ) < 1 / 3
      then g.toDiffeomorph.symm (g.toDiffeomorph y) ∈ X.pattern.front
      else g.toDiffeomorph y ∈ Y.pattern.front) ↔ y ∈ X.pattern.front
    rw [if_pos, g.toDiffeomorph.symm_apply_apply]
    rw [cylinderInCollar_fst]
    have h0 : (0 : ℝ) ≤ Manifold.halfLineCoord t := Manifold.halfLineCoord_nonneg t
    have h1 : Manifold.halfLineCoord t < 1 / 2 := ht
    simp only [collarProfile]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · change (if ((cylinderOutCollar Y.surface.surface.carrier (t, y)).1 : ℝ) < 1 / 3
      then g.toDiffeomorph.symm y ∈ X.pattern.front else y ∈ Y.pattern.front) ↔
        y ∈ Y.pattern.front
    rw [if_neg]
    rw [cylinderOutCollar_fst, not_lt]
    have h0 : (0 : ℝ) ≤ Manifold.halfLineCoord t := Manifold.halfLineCoord_nonneg t
    simp only [collarProfile]
    have h2 : Manifold.halfLineCoord t / (1 + 2 * Manifold.halfLineCoord t) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

variable {Z : RTTheory k θ D} {val : WallValues Z}

variable (val) in
/-- The map of an isomorphism of surfaces with circles. -/
def renameMap (hne : HasStates θ) (g : CircleIso X Y) :
    circleSpace val hne X ⟶ circleSpace val hne Y :=
  wallMap val hne g.cylinder g.pattern

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The map of an isomorphism, on any state of the source and a state of the target which
renumbers its image, is the operator of the diffeomorphism followed by the projection. -/
theorem IsWallValue.renameMap_stateInclusion (h : IsWallValue Z val) (hne : HasStates θ)
    (g : CircleIso X Y) (a : CircleMarks X.pattern) (b : CircleMarks Y.pattern)
    (hr : IsRenumbering (g.mapState a) b)
    (φ : Z.obj (a.model.marked true) ⟶ Z.obj ((g.mapState a).model.marked true))
    (hφ : IsCylinderOperator Z.map (S := a.model.marked true)
      (T := (g.mapState a).model.marked true) g.toDiffeomorph φ) :
    renameMap val hne g ≫ stateInclusion val hne b =
      stateInclusion val hne a ≫ φ ≫ eqToHom (congrArg Z.obj (hr.marked_eq true)) ≫
        stateProj val b := by
  rw [renameMap, h.wallMap_stateInclusion hne g.cylinder g.pattern g.isWallBordism_pattern a b]
  refine congrArg (stateInclusion val hne a ≫ ·) ?_
  refine (h.map_relabelIn g.toDiffeomorph g.preserves g.comap_lagrangian g.isCarried
    (idCylinder Y.surface) g.pattern (productPattern Y.pattern) g.isWallBordism_pattern
    (isWallBordism_productPattern Y.isTameOn)
    ⟨fun _ => Iff.rfl, fun w hw => (g.eventually_front_iff hw).mono fun _ e => e.symm,
      fun _ => rfl⟩ a b φ hφ).trans (congrArg (φ ≫ ·) ?_)
  exact h.map_renumber_in (idCylinder Y.surface) (productPattern Y.pattern)
    (isWallBordism_productPattern Y.isTameOn) (g.mapState a) b b hr

end FieldTheoryResults.RTDefect

end
