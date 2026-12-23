import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The category of an object with a retract

The category has two objects, `0` and `X`, and `0 ⟶ X ⟶ 0` is the identity, so `0` is a zero object.
Its isomorphisms are identities. A functor to it, or a map to its nerve, is determined by what it
sends to the identity of `X`.

## Main definitions and results

* `ComplementaryLemmas.Retract.Obj`: the category.
* `ComplementaryLemmas.Retract.hom_ext_value`: maps to its nerve.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace ComplementaryLemmas.Retract

open SSet

/-- The objects `0` and `X` of the category in which `0 ⟶ X ⟶ 0` is the identity. -/
structure Obj where
  /-- Whether the object is `X`. -/
  nonzero : Bool

/-- A morphism is the identity of `X` or a zero morphism. -/
instance : Category Obj where
  Hom a b := {k : Bool // k = true → a.nonzero = true ∧ b.nonzero = true}
  id a := ⟨a.nonzero, fun h => ⟨h, h⟩⟩
  comp f g := ⟨f.1 && g.1, fun h => by
    simp only [Bool.and_eq_true] at h; exact ⟨(f.2 h.1).1, (g.2 h.2).2⟩⟩
  id_comp := by
    rintro _ _ ⟨_ | _, h⟩
    · exact Subtype.ext (Bool.and_false _)
    · exact Subtype.ext ((Bool.and_true _).trans (h rfl).1)
  comp_id := by
    rintro _ _ ⟨_ | _, h⟩
    · rfl
    · exact Subtype.ext ((Bool.true_and _).trans (h rfl).2)
  assoc f g h := Subtype.ext (Bool.and_assoc _ _ _)

/-- A functor to the category is determined by the morphisms it sends to the identity of `X`. -/
theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ Obj}
    (h : ∀ {i j : J} (f : i ⟶ j), (F.map f).1 = (G.map f).1) : F = G := by
  have ho (i : J) : F.obj i = G.obj i := by
    have hF : (F.map (𝟙 i)).1 = (F.obj i).nonzero := congrArg Subtype.val (F.map_id i)
    have hG : (G.map (𝟙 i)).1 = (G.obj i).nonzero := congrArg Subtype.val (G.map_id i)
    exact congrArg Obj.mk (hF.symm.trans ((h _).trans hG))
  refine CategoryTheory.Functor.hext ho fun i j f => ?_
  have key : ∀ {a b a' b' : Obj} (k : a ⟶ b) (k' : a' ⟶ b'), a = a' → b = b' → k.1 = k'.1 →
      HEq k k' := by
    rintro a b _ _ k k' rfl rfl hk
    exact heq_of_eq (Subtype.ext hk)
  exact key _ _ (ho i) (ho j) (h f)

/-- Sets of morphisms that contain a composite exactly when they contain both parts are functors
to the category. -/
def functorOf {J : Type*} [Category J] (S : ∀ {i j : J}, (i ⟶ j) → Bool)
    (hS : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), S (f ≫ g) = (S f && S g)) : J ⥤ Obj where
  obj i := ⟨S (𝟙 i)⟩
  map {i j} f := ⟨S f, fun h => by
    have h₁ := hS (𝟙 i) f
    have h₂ := hS f (𝟙 j)
    rw [Category.id_comp, h] at h₁
    rw [Category.comp_id, h] at h₂
    simp only [Bool.and_true, Bool.true_and] at h₁ h₂
    exact ⟨h₁.symm, h₂.symm⟩⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext (hS f g)

/-- Whether an edge is the identity of `X`. -/
def value (e : (nerve Obj) _⦋1⦌) : Bool := e.hom.1

/-- The long edge of a triangle is the identity of `X` exactly when both short edges are. -/
theorem value_δ_one (t : (nerve Obj) _⦋2⦌) :
    value ((nerve Obj).δ 1 t) = (value ((nerve Obj).δ 2 t) && value ((nerve Obj).δ 0 t)) := by
  obtain ⟨X₀, X₁, X₂, s₀, s₁, rfl⟩ := ComposableArrows.mk₂_surjective t
  rfl

/-- The value of the edge of a simplex between two of its vertices. -/
theorem value_map {n : ℕ} (s : (nerve Obj) _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    value ((nerve Obj).map (SimplexCategory.mkOfLe i j h).op s) = (s.map (homOfLE h)).1 := rfl

/-- A map to the nerve is determined by the edges it sends to the identity of `X`. -/
theorem hom_ext_value {X : SSet.{0}} {f g : X ⟶ nerve Obj}
    (h : ∀ e : X _⦋1⦌, value (f.app _ e) = value (g.app _ e)) : f = g := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => functor_ext fun {i j} φ => ?_
  have hij : i ≤ j := leOfHom φ
  have hx := h (X.map (SimplexCategory.mkOfLe i j hij).op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hx
  exact hx

end ComplementaryLemmas.Retract
