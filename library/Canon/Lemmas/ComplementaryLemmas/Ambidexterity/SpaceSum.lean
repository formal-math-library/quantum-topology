import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.DiscreteSpaces
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.IntegralSum

/-!
# Integrals over discrete spaces are sums

Let `q` be a Beck–Chevalley fibration over the ∞-category of spaces, with base-change data, and let
`f : S ⟶ *` be the projection of a discrete space.  Suppose that maps in the fibre over `S` are
determined by their pullbacks to the points of `S`, and that there is at most one map between two
objects of a fibre over the empty space, as is the case for local systems.  Then the integral along
`f` of a family `u : f^* c ⟶ f^* d` is the sum of its values at the points of `S`, for every
preadditive structure on the maps.  In particular the integral of the identity is the number of
elements of `S` times the identity.

## Main results

* `ComplementaryLemmas.spaceIntegral_eq_sum`: the integral is the sum of the values.
* `ComplementaryLemmas.spaceIntegral_id`: the integral of the identity.
-/

universe u

open CategoryTheory Bicategory Limits SSet Simplicial
open InfinityCat.SpacesProduct (exists_edgeOfHom_eq exists_vertexOf_eq)

namespace ComplementaryLemmas

attribute [local instance] quasicategory_infinityCategoryOfSpaces

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatSpaceSum (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q] (D : BaseChange q)
  {s t : kanComplexNerve.{u} _⦋0⦌} {S : Type u}
  (e : (InfinityCat.vertexKan s).obj ≅ HigherCat.discrete.obj S)
  (ht : IsTerminal (InfinityCat.vertexKan t).obj) {f : SSet.Edge s t} {T : QCat.{u + 1}}
  [Preadditive (T ⟶ fiberQCat q t)]
  (hs : ∀ (c d : T ⟶ fiberQCat q s) (α β : c ⟶ d),
    (∀ i : SSet.Edge t s, α ▷ (D.adj i).pull = β ▷ (D.adj i).pull) → α = β)
  (ho : ∀ o : kanComplexNerve.{u} _⦋0⦌, IsEmpty ((InfinityCat.vertexKan o).obj _⦋0⦌) →
    ∀ c d : T ⟶ fiberQCat q o, Subsingleton (c ⟶ d))
  {h : D.IsWeaklyAmbidextrous f} {A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push}
  (hA : A.counit = D.nu f h)

include e ht hs ho hA

/-- **The integral over a discrete space is the sum of the values at its points.** -/
theorem spaceIntegral_eq_sum {ι : Type*} [Fintype ι] (i : ι ≃ SSet.Edge t s)
    (σ : ∀ x, SSet.Edge.CompStruct (i x) f (.id t)) {c d : T ⟶ fiberQCat q t}
    (u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    (D.adj f).integral A.unit u = ∑ x, valueAt D.toBaseChangeData (σ x) u := by
  refine integral_eq_sum D.toBaseChangeData σ (fun c d α β H => hs c d α β fun j => ?_)
    (fun x y hxy => ?_) ?_ u
  · exact i.apply_symm_apply j ▸ H (i.symm j)
  · obtain ⟨o, b, a, k, τ₁, τ₂, hp⟩ := D.exists_isPullbackSquare (i x) (i y)
    exact ⟨o, a, b, k, τ₁, τ₂, hp,
      ho o (DiscreteSpaces.isEmpty_of_points e ht (i.injective.ne hxy) τ₂ τ₁)⟩
  · have hf : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct := by
      obtain ⟨X, rfl⟩ := exists_vertexOf_eq s
      obtain ⟨Y, rfl⟩ := exists_vertexOf_eq t
      obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq f
      exact DiscreteSpaces.nonempty_invStruct_diag_diag e ht f _ _
    exact (congrArg _ hA).trans (unit_comp_nu D.toBaseChangeData f hf h)

/-- **The integral of the identity over a discrete space is the number of its points.** -/
theorem spaceIntegral_id [Fintype S] (c : T ⟶ fiberQCat q t) :
    (D.adj f).integral A.unit (𝟙 (c ≫ (D.adj f).pull)) = Fintype.card S • 𝟙 c := by
  obtain ⟨i⟩ := DiscreteSpaces.nonempty_equiv_points e ht
  let σ (x : S) := (DiscreteSpaces.nonempty_section ht (i x) f).some
  rw [spaceIntegral_eq_sum D e ht hs ho hA i σ,
    Finset.sum_congr rfl fun x _ => valueAt_id _ (σ x) c, Finset.sum_const, Finset.card_univ]

end ComplementaryLemmas
