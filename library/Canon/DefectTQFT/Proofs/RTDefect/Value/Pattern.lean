/-
Topological walls on surfaces and in bordisms, and their smooth models.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Model

/-!
# Topological walls and their models

Walls of one category are recorded topologically: a set with a front side and a colour at every
point.  A motion of the manifold carries them to a smooth model; on the ends of a bordism it is
the motion of the surfaces, so models of two bordisms glue along a common end.

## Main definitions

* `DefectTQFT.RTDefect.Motion X`: isotopies of a space starting at the identity.
* `DefectTQFT.RTDefect.WallPattern θ X`: topological coloured walls with a front side.
* `DefectTQFT.RTDefect.CircleMarks W`: a smooth model of circles on a surface.
* `DefectTQFT.RTDefect.WallFilling W a b`: a smooth model of the walls of a bordism.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff unitInterval

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- An isotopy of a space which starts at the identity. -/
structure Motion (X : Type*) [TopologicalSpace X] where
  /-- The homeomorphism at each time. -/
  toHomeomorph : I → X ≃ₜ X
  continuous_uncurry : Continuous fun p : I × X => toHomeomorph p.1 p.2
  zero_apply : ∀ x, toHomeomorph 0 x = x

namespace Motion

variable {X : Type*} [TopologicalSpace X]

/-- The motion that rests. -/
def refl (X : Type*) [TopologicalSpace X] : Motion X where
  toHomeomorph _ := Homeomorph.refl X
  continuous_uncurry := continuous_snd
  zero_apply _ := rfl

/-- Two motions performed at the same time, the second afterwards. -/
def trans (m m' : Motion X) : Motion X where
  toHomeomorph s := (m.toHomeomorph s).trans (m'.toHomeomorph s)
  continuous_uncurry :=
    m'.continuous_uncurry.comp (continuous_fst.prodMk m.continuous_uncurry)
  zero_apply x := (congrArg (m'.toHomeomorph 0) (m.zero_apply x)).trans (m'.zero_apply x)

/-- The end of a motion. -/
def last (m : Motion X) : X ≃ₜ X :=
  m.toHomeomorph 1

@[simp]
theorem last_refl : (refl X).last = Homeomorph.refl X := rfl

@[simp]
theorem last_trans (m m' : Motion X) : (m.trans m').last = m.last.trans m'.last := rfl

end Motion

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Topological walls: their points, a set which near them is their front side, and the colours. -/
structure WallPattern (X : Type*) [TopologicalSpace X] where
  /-- The points of the walls. -/
  support : Set X
  /-- A set which near the walls is their front side. -/
  front : Set X
  /-- The colour at each point of the walls. -/
  colour : support → WallAlgebra θ

variable {θ}

namespace WallPattern

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `h` carries the walls `W` to the walls `W'` in its image, with their front sides and
colours: `W` is `W'` seen through `h`. -/
structure IsCarried (h : X → Y) (W : WallPattern θ X) (W' : WallPattern θ Y) : Prop where
  mem_support_iff : ∀ x, h x ∈ W'.support ↔ x ∈ W.support
  mem_front_iff : ∀ x ∈ W.support, ∀ᶠ y in 𝓝 x, h y ∈ W'.front ↔ y ∈ W.front
  colour_eq : ∀ (x : W.support),
    W'.colour ⟨h x, (mem_support_iff x.1).2 x.2⟩ = W.colour x

omit [Preadditive C] [MonoidalPreadditive C] in
theorem isCarried_refl (W : WallPattern θ X) : W.IsCarried id W :=
  ⟨fun _ => Iff.rfl, fun _ _ => Eventually.of_forall fun _ => Iff.rfl, fun _ => rfl⟩

variable {Z : Type*} [TopologicalSpace Z] {W : WallPattern θ X} {W' : WallPattern θ Y}
  {W'' : WallPattern θ Z}

omit [Preadditive C] [MonoidalPreadditive C] in
theorem IsCarried.symm {h : X ≃ₜ Y} (hh : W.IsCarried h W') : W'.IsCarried h.symm W := by
  refine ⟨fun y => ?_, fun y hy => ?_, fun y => ?_⟩
  · rw [← hh.mem_support_iff, h.apply_symm_apply]
  · have hx : h.symm y ∈ W.support := by rwa [← hh.mem_support_iff, h.apply_symm_apply]
    refine ((h.symm.continuous.tendsto y).eventually (hh.mem_front_iff _ hx)).mono fun z hz => ?_
    rwa [h.apply_symm_apply, iff_comm] at hz
  · have hx : h.symm y.1 ∈ W.support := by rw [← hh.mem_support_iff, h.apply_symm_apply]; exact y.2
    refine (hh.colour_eq ⟨_, hx⟩).symm.trans (congrArg W'.colour (Subtype.ext ?_))
    exact h.apply_symm_apply y.1

omit [Preadditive C] [MonoidalPreadditive C] in
theorem IsCarried.trans {h : X → Y} {h' : Y → Z} (hh : W.IsCarried h W')
    (hh' : W'.IsCarried h' W'') (hc : Continuous h) : W.IsCarried (h' ∘ h) W'' :=
  ⟨fun x => (hh'.mem_support_iff (h x)).trans (hh.mem_support_iff x),
    fun x hx => ((hh.mem_front_iff x hx).and ((hc.tendsto x).eventually
      (hh'.mem_front_iff (h x) ((hh.mem_support_iff x).2 hx)))).mono fun _ hz =>
        hz.2.trans hz.1,
    fun x => (hh'.colour_eq ⟨h x, (hh.mem_support_iff x.1).2 x.2⟩).trans (hh.colour_eq x)⟩

/-- Near the points of `U` the walls are closed topological submanifolds of codimension one in
charts which show the front side as the positive one, and the colours are locally constant. -/
structure IsTameOn (n : ℕ) [NeZero n] (W : WallPattern θ X) (U : Set X) : Prop where
  isClosed : IsClosed W.support
  exists_chart : ∀ x ∈ W.support ∩ U, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
    x ∈ φ.source ∧ ∀ y ∈ φ.source, (y ∈ W.support ↔ φ y 0 = 0) ∧
      (0 < φ y 0 → y ∈ W.front) ∧ (φ y 0 < 0 → y ∉ W.front)
  eventually_colour_eq : ∀ x : W.support, ∀ᶠ y in 𝓝 x, W.colour y = W.colour x

/-- Along the collar `c` the walls are for small depths the product of the walls `W'` with the
depth, with front sides and colours. -/
structure IsProductNearEnd (c : EuclideanHalfSpace 1 × Y → X) (W : WallPattern θ X)
    (W' : WallPattern θ Y) : Prop where
  exists_depth : ∃ ε > (0 : ℝ), ∀ (t : EuclideanHalfSpace 1), t.1 0 < ε → ∀ y,
    (c (t, y) ∈ W.support ↔ y ∈ W'.support) ∧ (c (t, y) ∈ W.front ↔ y ∈ W'.front) ∧
      ∀ (h : c (t, y) ∈ W.support) (h' : y ∈ W'.support), W.colour ⟨_, h⟩ = W'.colour ⟨y, h'⟩

end WallPattern

variable {S S' : BordismB.ExtendedSurface}

/-- A smooth model of topological circles on a surface: a motion carries them, with their front
sides and colours, to the middles of the annuli. -/
structure CircleMarks (W : WallPattern θ S.surface.carrier) where
  /-- The motion. -/
  motion : Motion S.surface.carrier
  /-- The annuli, with their colours. -/
  model : CircleModel θ S
  image_support : motion.last '' W.support = range fun p : Fin model.count × Circle =>
    model.annulus p.1 (p.2, 0)
  front : ∀ a z, (∀ᶠ r in 𝓝[>] (0 : ℝ), motion.last.symm (model.annulus a (z, r)) ∈ W.front) ∧
    ∀ᶠ r in 𝓝[<] (0 : ℝ), motion.last.symm (model.annulus a (z, r)) ∉ W.front
  colour_eq : ∀ (a : Fin model.count) z (h : motion.last.symm (model.annulus a (z, 0)) ∈ W.support),
    W.colour ⟨_, h⟩ = model.algebra a

variable (k) in
/-- A smooth model of topological walls in a bordism between marked surfaces: a motion, on the
ends the motions of the marks, carries them to the middles of the sheets of a wall model. -/
structure WallFilling {V : BordismB S.surface S'.surface} (W : WallPattern θ V.carrier)
    {Wᵢ : WallPattern θ S.surface.carrier} {Wₒ : WallPattern θ S'.surface.carrier}
    (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ) where
  /-- The motion. -/
  motion : Motion V.carrier
  motion_inEnd : ∀ s x, motion.toHomeomorph s (V.inEnd x) = V.inEnd (a.motion.toHomeomorph s x)
  motion_outEnd : ∀ s x, motion.toHomeomorph s (V.outEnd x) = V.outEnd (b.motion.toHomeomorph s x)
  /-- The sheets. -/
  model : WallModel k a.model b.model V
  image_support : motion.last '' W.support =
    ⋃ a, range fun x => model.band a (x, 0)
  front : ∀ a x, (∀ᶠ r in 𝓝[>] (0 : ℝ), motion.last.symm (model.band a (x, r)) ∈ W.front) ∧
    ∀ᶠ r in 𝓝[<] (0 : ℝ), motion.last.symm (model.band a (x, r)) ∉ W.front
  colour_eq : ∀ (a : Fin model.count) x (h : motion.last.symm (model.band a (x, 0)) ∈ W.support),
    W.colour ⟨_, h⟩ = model.algebra a

end DefectTQFT.RTDefect

end
