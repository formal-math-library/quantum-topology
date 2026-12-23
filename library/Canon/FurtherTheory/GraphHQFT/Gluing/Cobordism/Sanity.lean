import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Colours
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Cylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedTorus
import Canon.Lemmas.FurtherTheory.GraphHQFT.PinnedCylinder
import Canon.Lemmas.HQFT.CobordismEnds

/-!
# Tests for coloured `G`-cobordisms

* The two surfaces are the boundary, the outgoing one with its orientation.  They are not exchanged.
* Their marked points are the ends of arcs that are on no coupon.  Without coupons, both surfaces
  have the same number of marked points, counted with signs.
* A track of a marked point determines one track of the adjacent arc, with the same degree.  Loops
  have the elements of their images.
* An isomorphism is determined by its map and one isomorphism of colours for every marked point.
* The coloured surface at an end is unique up to isomorphism.
* Every coloured surface has a cobordism to itself, with a vertical arc over each marked point.  An
  example is a torus with one marked point, any map and any colour.  The marked point has the
  direction in which the arc is framed.  A single marked point needs a coupon.
-/

namespace FurtherTheory.GraphHQFT.CobordismSanity

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open MarkedSurface (MapsTrack MapsLoop)
open RibbonGraphB (level)
open DefectTQFT.SurfaceModel (torusX)
open scoped Manifold ContDiff

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool}

/-- The boundary of a coloured cobordism consists of the two surfaces. -/
theorem isBoundary (P : ColouredCobordism M N) :
    range P.source.toFun ∪ range P.target.toFun = (𝓡∂ (2 + 1)).boundary P.space.W ∧
      Disjoint (range P.source.toFun) (range P.target.toFun) :=
  ⟨P.range_union, P.disjoint_range⟩

/-- The first surface is the incoming end and the second one the outgoing end. -/
theorem nonempty_diffeomorph (P : ColouredCobordism M N) :
    Nonempty (M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ P.space.base₀.M) ∧ Nonempty (N.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ P.space.base₁.M) :=
  ⟨⟨P.source.toDiffeomorph⟩, ⟨P.target.toDiffeomorph⟩⟩

/-- The outgoing surface has the orientation of the boundary, given by the outward normal first, and
the incoming one has the opposite orientation. -/
theorem orientation_eq (r : M.EndIso P o) (m : M.M) : 0 < cond o 1 (-1) *
    ((((P.space.orientation.sign (r.toFun m) * M.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun m)) :=
  r.orientation_pos m

/-- **The incoming surface has the orientation opposite to that of the boundary**, and the outgoing one
has the orientation of the boundary. -/
theorem orientation_ends (P : ColouredCobordism M N) :
    (∀ m : M.M, (((P.space.orientation.sign (P.source.toFun m) * M.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) P.source.toFun m) < 0) ∧
    ∀ m : N.M, 0 < (((P.space.orientation.sign (P.target.toFun m) * N.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) P.target.toFun m) :=
  ⟨fun m => by simpa using P.source.orientation_pos m,
    fun m => by simpa using P.target.orientation_pos m⟩

/-- The marked points are the ends of arcs that are on no coupon. -/
theorem exists_equiv_tip (P : ColouredCobordism M N) :
    ∃ E : M.marks ⊕ N.marks ≃ {a : Fin P.graph.arcs × Bool // ∀ c top, a ∉ P.graph.legs c top},
      ∀ a, (E a : Fin P.graph.arcs × Bool) = Sum.elim P.source.tip P.target.tip a :=
  P.exists_equiv_tip

/-- Without coupons both surfaces have the same number of marked points, counted with signs. -/
theorem card_sign (P : ColouredCobordism M N) (h : P.graph.coupons = 0) :
    (Nat.card {a // M.sign a} : ℤ) - Nat.card {a // ¬M.sign a} =
      Nat.card {b // N.sign b} - Nat.card {b // ¬N.sign b} := by
  have h₁ := P.card_tip h false
  have h₂ := P.card_tip h true
  simp only [Bool.not_false, Bool.not_true, Bool.not_eq_true] at h₁ h₂ ⊢
  lia

/-- A track of a marked point determines exactly one track of the arc that ends there. -/
theorem existsUnique_mapsTrack (r : M.EndIso P o) {p : M.Point} {a : M.marks} (γ : M.Track p a) :
    ∃! z : Σ q : P.Point, P.Track q (.inl (r.tip a).1), MapsTrack r.toFun γ z.2 := by
  refine ⟨⟨r.point p, r.track γ⟩, r.mapsTrack_iff.2 rfl, ?_⟩
  rintro ⟨q, τ⟩ h
  obtain rfl := r.eq_point h
  rw [r.mapsTrack_iff.1 h]

/-- Both have the same degree. -/
theorem degree_eq (r : M.EndIso P o) {p : M.Point} {a : M.marks} {γ : M.Arrival p a} {μ : M.Loop p}
    (h : γ.IsMeridian μ) {q : P.Point} {τ : P.Track q (.inl (r.tip a).1)}
    (hτ : MapsTrack r.toFun γ.track τ) : GGraph.degree φ τ = MarkedSurface.elem φ μ := by
  obtain rfl := r.eq_point hτ
  rw [← r.mapsTrack_iff.1 hτ]
  exact r.elem_eq_degree h

/-- A loop on the surface has the same element as its image. -/
theorem elem_eq (r : M.EndIso P o) {p : M.Point} {q : P.Point} {β : M.Loop p} {β' : P.Detour q q}
    (h : MapsLoop r.toFun β β') : GGraph.elem φ β' = MarkedSurface.elem φ β := by
  obtain rfl : q = r.point p := by
    obtain ⟨δ, δ', -, -, h⟩ := h
    have h₀ := h 0
    rw [δ.source, δ'.source] at h₀
    exact Subtype.ext (Subtype.ext h₀)
  rw [← r.mapsLoop_iff.1 h, r.elem_loop]

/-- An isomorphism onto an end is determined by its map and by the isomorphism of the colours for
one track of every marked point. -/
theorem eq_of_colourIso {r s : M.EndIso P o} (h : r.toDiffeomorph = s.toDiffeomorph)
    (h' : ∀ a, ∃ (p : M.Point) (γ : M.Track p a) (q : P.Point) (τ : P.Track q (.inl (r.tip a).1))
      (q' : P.Point) (τ' : P.Track q' (.inl (s.tip a).1)) (hτ : MapsTrack r.toFun γ τ)
      (hτ' : MapsTrack s.toFun γ τ'), HEq (r.colourIso γ τ hτ) (s.colourIso γ τ' hτ')) : r = s :=
  ColouredSurface.EndIso.eq_of_colourIso h h'

/-- The coloured surface at an end is unique up to isomorphism. -/
theorem exists_isoOnto (r : M.EndIso P o) (s : N.EndIso P o) :
    ∃ f : M.IsoOnto N univ, ∀ m, s.toFun (f.toFun m) = r.toFun m :=
  r.exists_isoOnto s

/-- Every coloured surface has a cobordism to itself without coupons, in which one arc joins both
copies of a marked point.  It begins at the outgoing one if the sign is `+`. -/
theorem exists_cylinder (M : ColouredSurface S φ) :
    ∃ (P : ColouredCobordism M M) (e : M.marks ≃ Fin P.graph.arcs), P.graph.coupons = 0 ∧
      ∀ a, P.source.tip a = (e a, !M.sign a) ∧ P.target.tip a = (e a, M.sign a) := by
  obtain ⟨r, hr⟩ := M.exists_areSizes
  have := M.finite_marks.to_subtype
  have h : ∀ b, (b == false) = !b ∧ (b == true) = b := by decide
  exact ⟨M.cylinder hr (Finite.equivFin M.marks), Finite.equivFin M.marks, rfl,
    fun a => ⟨congrArg (Prod.mk _) (h _).1, congrArg (Prod.mk _) (h _).2⟩⟩

/-- A vertical arc in the cylinder over the torus, with any map `f` of the torus to the target and
any colour `a`, is a coloured cobordism between surfaces with one marked point. -/
theorem exists_strand {G A : Type} [CommGroup G] [CommGroup A]
    (φ : FundamentalGroup.Concat X x ≃* G) (f : C((torusX PUnit.unit.{1}).M, X))
    (hf : ∀ m ∈ (torusX PUnit.unit.{1}).basepoints, f m = x) (a : A) :
    ∃ (M : ColouredSurface (lines (1 : A →* G)) φ) (P : ColouredCobordism M M)
      (e : M.M ≃ₜ (torusX PUnit.unit.{1}).M) (g : M.mapClass.Rep), (∀ m, g.1.1 m = f (e m)) ∧
        M.marks.ncard = 1 ∧ P.graph.arcs = 1 ∧ P.graph.coupons = 0 ∧
          ∀ {p : M.Point} {m : M.marks} (γ : M.Track p m), M.colour γ = ⟨a⟩ := by
  obtain ⟨i, -, -, hi, h⟩ := exists_upright_torus PUnit.unit.{1}
  exact ⟨_, strand hi h φ a f hf 1, .refl _, ⟨_, rfl⟩, fun _ => rfl, ncard_singleton _, rfl, rfl,
    fun _ => rfl⟩

/-- A surface with one marked point of sign `+` is the top of the cylinder with a vertical arc over
this point exactly when the direction of the point is that in which the arc is framed. -/
theorem exists_endIso_iff_sameRay {G A : Type} [CommGroup G] [CommGroup A]
    (φ : FundamentalGroup.Concat X x ≃* G) {M : XManifold.{0} PUnit.{1} PUnit.unit 2}
    {i : ℝ × ℝ → M.M}
    (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
    (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
    (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) :
    (∃ r : (pinned h φ a f hf hv true).EndIso (strandLine φ a hi h f hf) true,
      ∀ m, r.toFun m = M.slice ⊤ m) ↔ SameRay ℝ v (framing i) := by
  constructor
  · rintro ⟨r, hr⟩
    have h₁ := r.direction_eq ⟨i (1 / 2, 0), rfl⟩
    have h₂ : true = ((r.tip ⟨i (1 / 2, 0), rfl⟩).2 == true) := r.sign_eq ⟨i (1 / 2, 0), rfl⟩
    have h₃ : r.tip ⟨i (1 / 2, 0), rfl⟩ = ((0 : Fin 1), true) :=
      Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (by simpa using h₂.symm)
    have h₄ : (fun m => endIncl (strandLine φ a hi h f hf).space true (r.toDiffeomorph m)) =
      M.slice ⊤ := funext hr
    rw [h₃, h₄] at h₁
    have h₅ : (strandLine φ a hi h f hf).graph.rise (.inl (0 : Fin 1)) (1 / 2, level true) =
        fun z => M.slice ⊤ (i (1 / 2, z)) :=
      funext fun z => congrArg₂ M.slice (projIcc_right _) (third_half z)
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (M.slice ⊤) (i (1 / 2, 0))
    have hD : Function.Injective D :=
      Bordism.HQFTBridge.injective_mfderiv_incl₁ M.cylinderCobordism.toCobordism (i (1 / 2, 0))
    have h₆ : SameRay ℝ (D (rayOfNeZero ℝ v hv).someVector) (D (framing i)) := by
      have h := velocity_slice hi ⊤
      rw [← h₅] at h
      exact h ▸ h₁
    refine ((ray_eq_iff hv (rayOfNeZero ℝ v hv).someVector_ne_zero).1
      (rayOfNeZero ℝ v hv).someVector_ray.symm).trans ?_ ?_
    · exact (Function.Injective.sameRay_map_iff (f := D.toLinearMap) hD).1 h₆
    · exact fun h₀ => absurd h₀ (rayOfNeZero ℝ v hv).someVector_ne_zero
  · intro hs
    have key : ∀ u : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)),
        u = rayOfNeZero ℝ (framing i) (framing_ne_zero hi) →
        SameRay ℝ (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (M.slice ⊤) (i (1 / 2, 0)) u.someVector)
          (velocity
            ((strandLine φ a hi h f hf).graph.rise (.inl (0 : Fin 1)) (1 / 2, level true))) := by
      rintro _ rfl
      exact sameRay_framing hi ⊤ fun z => congrArg₂ M.slice (projIcc_right _) (third_half z)
    exact ⟨{ toDiffeomorph := .refl (𝓡 2) M.M ∞
             isPreserving := M.orientation.isPreserving_id
             image_basepoints := image_id _
             mem_marks := fun _ => slice_mem_column hi h
             tip := fun _ => ((0 : Fin 1), true)
             apply_mark := by
               rintro ⟨_, rfl⟩
               exact congrArg₂ M.slice (projIcc_right _).symm (third_half 0).symm
             direction_eq := by
               rintro ⟨_, rfl⟩
               exact key _ ((ray_eq_iff _ _).2 hs)
             sign_eq := fun _ => rfl
             mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ _ hw =>
               congrArg (fun w => f (pair (M := M) w).2) hw.symm⟩
             colourIso := fun _ _ _ => PointedSkel.scalarIso rfl 1
             colourIso_comp := by
               intros
               ext
               exact PointedSkel.hom_ext (mul_comm _ _) }, fun _ => rfl⟩

/-- Graphs without coupons do not lead from a surface with one marked point to one without marked
points. -/
theorem coupons_ne_zero (P : ColouredCobordism M N) (hM : M.marks.ncard = 1) (hN : N.marks = ∅) :
    P.graph.coupons ≠ 0 := fun h => by
  have := M.finite_marks.to_subtype
  have : IsEmpty N.marks := isEmpty_coe_sort.2 hN
  have h₁ := Nat.card_congr (Equiv.sumCompl fun a : M.marks => (M.sign a : Prop))
  have h₂ := card_sign P h
  rw [Nat.card_sum, Nat.card_coe_set_eq, hM] at h₁
  simp only [Nat.card_of_isEmpty] at h₂
  lia

end FurtherTheory.GraphHQFT.CobordismSanity
