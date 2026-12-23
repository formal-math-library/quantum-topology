/-
The invariant endomorphism of a boundary, with its uniqueness.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.InvariantEndomorphism
import Canon.Lemmas.FusionFieldTheory.Boundary.BoundaryInvariants

/-!
# The selected invariant

Let the loops act on an endofunctor `N` of a boundary with a generator `o`, permuting simply
transitively simple components of `N o`, the first of which is the translate of `o` by an
invertible object. Then some invertible endofunctor of the boundary has a non-zero transformation
into `N` which the loops fix, and every transformation into `N` which they fix factors through it.

* `FusionFieldTheory.Boundary.eq_zero_of_app`: transformations vanish when they do at a generator.
* `FusionFieldTheory.Boundary.exists_selected_invariant`: **the selection.**
-/

noncomputable section

open CategoryTheory Limits TensorCat TensorCat.FinBimodCat MonoidalCategory
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction
open Functor.OplaxRightLinear

namespace FusionFieldTheory.Boundary

universe w v' u₀

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {c : FinBimodCat k A B}

/-- A transformation vanishes at every object when it does at a generator. -/
theorem eq_zero_of_app {M : FinBimodCat k A B} {o : c.carrier}
    (hgen : ∀ X : c.carrier, ∃ e : B.carrier, Nonempty (X ≅ o ⊙ᵣ e)) {K N : c ⟶ M} (θ : K ⟶ N)
    (h : θ.1.app o = 0) (X : c.carrier) : θ.1.app X = 0 := by
  obtain ⟨e, ⟨i⟩⟩ := hgen X
  have h1 : θ.1.app (o ⊙ᵣ e) = 0 := by
    rw [← cancel_mono (δᵣ N.toFunctor o e), ← θ.2.2, h]
    simp
    exact (MonoidalRightAction.actionRight M.carrier e).map_zero _ _
  have h2 := θ.1.naturality i.inv
  rw [h1, zero_comp] at h2
  rw [← cancel_epi (K.toFunctor.map i.inv), h2, comp_zero]

/-- An invertible endofunctor takes simple objects to simple objects. -/
theorem simple_obj_of_inverse (j j' : c ⟶ c) (h : Nonempty (j ≫ j' ≅ 𝟙 c))
    (h' : Nonempty (j' ≫ j ≅ 𝟙 c)) (o : c.carrier) [Simple o] :
    Simple (j.toFunctor.obj o) := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  let η : j.toFunctor ⋙ j'.toFunctor ≅ 𝟭 c.carrier :=
    { hom := e.hom.1
      inv := e.inv.1
      hom_inv_id := congrArg Subtype.val e.hom_inv_id
      inv_hom_id := congrArg Subtype.val e.inv_hom_id }
  let ε : j'.toFunctor ⋙ j.toFunctor ≅ 𝟭 c.carrier :=
    { hom := e'.hom.1
      inv := e'.inv.1
      hom_inv_id := congrArg Subtype.val e'.hom_inv_id
      inv_hom_id := congrArg Subtype.val e'.inv_hom_id }
  have : j.toFunctor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk j.toFunctor j'.toFunctor η.symm ε).isEquivalence_functor
  exact simple_obj j.toFunctor o

variable {G : Type*} [Group G] [Fintype G] {N : c ⟶ c} (a : G → (N ⟶ N)) [∀ g, IsIso (a g)]
  {o : c.carrier} [Simple o] (S : G → c.carrier) (p : ∀ g, N.toFunctor.obj o ⟶ S g)
  (q : ∀ g, S g ⟶ N.toFunctor.obj o) (hsum : ∑ g, p g ≫ q g = 𝟙 (N.toFunctor.obj o))
  (hid : ∀ g, q g ≫ p g = 𝟙 (S g)) (horth : ∀ g h, g ≠ h → q g ≫ p h = 0)
  (hzero : ∀ g h, h ≠ 1 → q h ≫ (a g).1.app o ≫ p g = 0)
  (hmul : ∀ g h, a h ≫ a g = a (g * h))
  [IsSemisimple c.carrier] (hG : (Fintype.card G : k) ≠ 0) [∀ g, Simple (S g)]

include hsum hid horth hzero hmul hG in
/-- **The selection.** An invertible endofunctor has a non-zero transformation into `N` fixed by
all the loops, and all transformations fixed by them factor through it. -/
theorem exists_selected_invariant
    (hgen : ∀ X : c.carrier, ∃ e : B.carrier, Nonempty (X ≅ o ⊙ᵣ e))
    {V : Type u₀} [Category.{v'} V] [MonoidalCategory V]
    (F : V ⥤ B.carrier) [F.Monoidal]
    [(F ⋙ MonoidalRightAction.actionLeft B.carrier o).IsEquivalence] (L : V)
    [(tensorLeft L).IsEquivalence] (eL : S 1 ≅ o ⊙ᵣ F.obj L) :
    ∃ (j j' : c ⟶ c) (θ : j ⟶ N), Nonempty (j ≫ j' ≅ 𝟙 c) ∧ Nonempty (j' ≫ j ≅ 𝟙 c) ∧
      θ ≠ 0 ∧ (∀ g, θ ≫ a g = θ) ∧
      ∀ (i : c ⟶ c) (σ : i ⟶ N), (∀ g, σ ≫ a g = σ) → ∃ φ : i ⟶ j, φ ≫ θ = σ := by
  obtain ⟨j, j', θ, h, h', hne, hθ, -⟩ :=
    exists_invertible_invariant a S p q hsum hid horth hzero hmul hG F L eL
  refine ⟨j, j', θ, h, h', fun h0 => hne (congrArg (fun t => t.1.app o) h0), hθ,
    fun i σ hσ => ?_⟩
  have := simple_obj_of_inverse j j' h h' o
  exact exists_factor_of_invariant a S q p hsum 1 hzero hgen σ θ hne hσ hθ

end FusionFieldTheory.Boundary
