import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# Tests for fillings with coloured graphs

* The sphere is a filling of the empty surface, with the empty graph or with a coloured loop.
* A cobordism out of the empty surface is a filling with the empty graph, and fills its outgoing
  end; a filling keeps the base points at `x`.
* Every filling is the image of itself; the image determines the map, the colours and the number
  of coupons.
-/

namespace FieldTheoryResults.SurgeryHQFT.FillingSanity

universe w w' v' v u

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- **Example.**  The sphere without graph fills the empty surface. -/
theorem isEmpty_surface_emptyFilling : IsEmpty (emptyFilling S φ).surface.M :=
  inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)

/-- **Example.**  There is a filling with one coupon and one arc. -/
theorem exists_filling_loop (V : C) (hV : S.grading.component 1 V)
    (f : loopObj S V ⟶ loopObj S V) :
    ∃ P : Filling S φ, IsEmpty P.surface.M ∧ P.graph.coupons = 1 ∧
      ∀ a, P.colouring.colour a = V :=
  ⟨loopFilling S φ hV f, inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M), rfl,
    fun _ => rfl⟩

/-- **The notion back.**  A cobordism out of the empty surface fills its outgoing end, with the
map of the cobordism. -/
theorem exists_filling_of_cobordism (W : XCobordism.{0} X x 2) (h : IsEmpty W.base₀.M) :
    ∃ P : Filling S φ, P.graph.coupons = 0 ∧ Nonempty (P.surface.XHomeomorph W.xBase₁) :=
  ⟨ofCobordism S φ W h, rfl,
    ⟨{ toDiffeomorph := Diffeomorph.refl (𝓡 2) W.xBase₁.M ∞
       isPreserving := ManifoldOrientation.isPreserving_id _
       image_basepoints := Set.image_id _
       charMap_comp := fun _ => rfl }⟩⟩

variable {S φ} (P : Filling S φ)

/-- The map of a filling sends the base points of its surface to `x`. -/
theorem surface_basepoint (p : P.surface.M) (hp : p ∈ P.surface.basepoints) :
    P.surface.charMap p = x :=
  P.surface.charMap_basepoint p hp

/-- The surface of a filling is the whole boundary of the manifold. -/
theorem range_incl_eq_boundary :
    range P.bare.incl₁ = (𝓡∂ (2 + 1)).boundary P.bare.W := by
  rw [← P.bare.range_union, @range_eq_empty _ _ P.isEmpty₀ P.bare.incl₀, empty_union]

/-- The boundary of a filling is off its graph. -/
theorem boundary_notMem (m : P.bare.base₁.M) : P.bare.incl₁ m ∉ P.graph.support :=
  P.incl₁_mem m

/-- The surface of a filling carries the map of the filling on the boundary. -/
theorem surface_charMap (m : P.bare.base₁.M) :
    P.surface.charMap m = P.map ⟨P.bare.incl₁ m, P.incl₁_mem m⟩ :=
  rfl

/-- Every filling is the image of itself under the identity. -/
theorem nonempty_graphImage_id : Nonempty (P.GraphImage P id) :=
  ⟨{ index := id
     index_injective := Function.injective_id
     size_eq := fun _ => rfl
     perm_eq := fun _ => rfl
     coupon_eq := fun _ _ _ => rfl
     arc_eq := fun _ _ _ => rfl
     map_eq := fun _ _ _ => rfl
     arcTrack_eq := fun _ _ => rfl
     couponTrack_eq := fun _ _ => rfl
     colour_eq := fun _ => rfl
     hom_eq := fun _ => ⟨rfl, rfl, by simp⟩ }⟩

/-- An image cannot lose coupons. -/
theorem coupons_le {Q : Filling S φ} {j : P.bare.W → Q.bare.W} (F : P.GraphImage Q j) :
    P.graph.coupons ≤ Q.graph.coupons := by
  simpa using Fintype.card_le_of_injective F.index F.index_injective

/-- Under an image the map of the target is that of the source. -/
theorem map_image {Q : Filling S φ} {j : P.bare.W → Q.bare.W} (F : P.GraphImage Q j)
    (w : P.bare.W) (h : w ∈ P.graph.supportᶜ) (h' : j w ∈ Q.graph.supportᶜ) :
    Q.map ⟨j w, h'⟩ = P.map ⟨w, h⟩ :=
  F.map_eq w h h'

variable (S φ)

/-- **Non-example.**  A loop is not the image of the sphere without graph under a map that hits
every coupon: the coupons differ in number. -/
theorem not_bijective_index (V : C) (hV : S.grading.component 1 V)
    (f : loopObj S V ⟶ loopObj S V)
    {j : (emptyFilling S φ).bare.W → (loopFilling S φ hV f).bare.W}
    (F : (emptyFilling S φ).GraphImage (loopFilling S φ hV f) j) :
    ¬ Function.Bijective F.index := fun h => (h.2 (0 : Fin 1)).elim fun c _ => c.elim0

end FieldTheoryResults.SurgeryHQFT.FillingSanity
