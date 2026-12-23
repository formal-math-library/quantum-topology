import Canon.CategoryTheory.PathCategory.FreeCategory
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Combinatorics.Quiver.SingleObj

namespace CategoryTheory.Quiv

universe w v u

section Universal

/-- The free category on a quiver `V` is its category of paths. -/
theorem freeCategory_of (V : Type u) [Quiver.{v + 1} V] :
    freeCategory (Quiv.of V) = Cat.of (Paths V) :=
  rfl

/-- The universal property of the adjunction `F ⊣ U`: a morphism of graphs `φ` from `G` to the
underlying graph `U(C)` of a category factors through the unit `G ⟶ U(F(G))` by a unique
functor `F(G) ⟶ C`. -/
theorem existsUnique_freeCategory_hom (G : Quiv.{max u v, u}) (C : Cat.{max u v, u})
    (φ : G ⟶ Quiv.forget.obj C) :
    ∃! F : freeCategory G ⟶ C, Quiv.adj.unit.app G ≫ Quiv.forget.map F = φ := by
  have h := (Quiv.adj.homEquiv G C).bijective.existsUnique φ
  simpa only [Adjunction.homEquiv_unit] using h

/-- The value at `G` of any left adjoint of the forgetful functor is isomorphic to the free
category on `G`. -/
theorem nonempty_iso_freeCategory (F' : Quiv.{max u v, u} ⥤ Cat.{max u v, u})
    (adj' : F' ⊣ Quiv.forget) (G : Quiv.{max u v, u}) :
    Nonempty (F'.obj G ≅ freeCategory G) :=
  ⟨(adj'.leftAdjointUniq Quiv.adj).app G⟩

end Universal

section Isomorphisms

/-- In a free category the only isomorphisms are the identities: the length of paths is additive
under composition. -/
theorem freeCategory_isIso_iff {G : Quiv.{v, u}} {a b : freeCategory G} (f : a ⟶ b) :
    IsIso f ↔ ∃ h : a = b, f = eqToHom h := by
  have key : ∀ {x y : G} (p : Quiver.Path x y) (q : Quiver.Path y x),
      p.comp q = Quiver.Path.nil → ∃ h : x = y, p = h ▸ Quiver.Path.nil := by
    intro x y p q hpq
    have hlen : (p.comp q).length = 0 := by rw [hpq, Quiver.Path.length_nil]
    rw [Quiver.Path.length_comp] at hlen
    have hp : p.length = 0 := by omega
    obtain rfl : x = y := Quiver.Path.eq_of_length_zero p hp
    exact ⟨rfl, Quiver.Path.eq_nil_of_length_zero p hp⟩
  constructor
  · intro hf
    obtain ⟨g, hfg, -⟩ := hf.out
    obtain ⟨rfl, hp⟩ := key f g hfg
    exact ⟨rfl, hp⟩
  · rintro ⟨rfl, rfl⟩
    infer_instance

/-- A non-trivial group, as a category with one object, is not equivalent to the free category
on any graph: it has an automorphism other than the identity. -/
theorem isEmpty_freeCategory_equivalence_singleObj (G : Quiv.{v, u}) (M : Type w) [Group M]
    [Nontrivial M] : IsEmpty (freeCategory G ≌ SingleObj M) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨m, hm⟩ := exists_ne (1 : M)
  let f : SingleObj.star M ⟶ SingleObj.star M := m
  obtain ⟨h₀, h⟩ := (freeCategory_isIso_iff (e.inverse.map f)).mp inferInstance
  have h' : e.inverse.map f = e.inverse.map (𝟙 (SingleObj.star M)) := by
    rw [h, e.inverse.map_id]
    rfl
  exact hm (e.inverse.map_injective h')

end Isomorphisms

section Examples

/-- In the free category on a graph without arrows every morphism is an identity. -/
theorem freeCategory_empty (V : Type u) {a b : freeCategory (Quiv.of (Quiver.Empty V))}
    (f : a ⟶ b) : ∃ h : a = b, f = eqToHom h := by
  cases f with
  | nil => exact ⟨rfl, rfl⟩
  | cons p e => exact e.elim

/-- The free category on the graph with one vertex and a loop for each element of `α` is the
free monoid on `α`: the endomorphisms of the vertex correspond to the lists in `α`, the identity
to the empty list and composition to concatenation. -/
theorem freeCategory_singleObj (α : Type v) :
    ∃ e : @End (freeCategory (Quiv.of (Quiver.SingleObj α))) _ (Quiver.SingleObj.star α) ≃ List α,
      e (𝟙 _) = [] ∧
        ∀ f g : @End (freeCategory (Quiv.of (Quiver.SingleObj α))) _ (Quiver.SingleObj.star α),
          e (f ≫ g) = e g ++ e f := by
  refine ⟨Quiver.SingleObj.pathEquivList, rfl, fun f g => ?_⟩
  have key : ∀ (p : Quiver.Path (Quiver.SingleObj.star α) (Quiver.SingleObj.star α))
      {x : Quiver.SingleObj α} (q : Quiver.Path (Quiver.SingleObj.star α) x),
      Quiver.SingleObj.pathToList (p.comp q) =
        Quiver.SingleObj.pathToList q ++ Quiver.SingleObj.pathToList p := by
    intro p x q
    induction q with
    | nil => rfl
    | cons q a ih =>
      rw [Quiver.Path.comp_cons, Quiver.SingleObj.pathToList, Quiver.SingleObj.pathToList, ih,
        List.cons_append]
  exact key f g

/-- The free category on the graph with one vertex and one loop has the natural numbers as the
endomorphisms of its vertex, with composition as addition. -/
theorem freeCategory_singleObj_unit :
    ∃ e : @End (freeCategory (Quiv.of (Quiver.SingleObj Unit))) _ (Quiver.SingleObj.star Unit) ≃ ℕ,
      e (𝟙 _) = 0 ∧
        ∀ f g : @End (freeCategory (Quiv.of (Quiver.SingleObj Unit))) _ (Quiver.SingleObj.star Unit),
          e (f ≫ g) = e f + e g := by
  obtain ⟨e, he₁, he₂⟩ := freeCategory_singleObj Unit
  refine ⟨e.trans ⟨List.length, fun n => List.replicate n (), fun l => ?_, fun n => ?_⟩, ?_, ?_⟩
  · exact List.ext_get (by simp) (fun _ _ _ => rfl)
  · simp
  · simp [he₁]
  · intro f g
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, he₂, List.length_append]
    exact Nat.add_comm _ _

end Examples

end CategoryTheory.Quiv
