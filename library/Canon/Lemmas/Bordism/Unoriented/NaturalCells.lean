/-
Naturality of the cells of squares of diffeomorphisms in the classes of bordisms between bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.CompanionCell
import Canon.Lemmas.Bordism.Unoriented.SumCores

/-!
# Naturality of cells in 2-morphisms

A diffeomorphism of bordisms which lies over diffeomorphisms `φ` and `ψ` of the ends is a square,
and gives a 2-isomorphism `Unoriented.CobBicat.cell`.  If two bordisms between bordisms correspond
by a diffeomorphism which lies over two such squares, their classes commute with the two cells.
So the associativity, symmetry and unit squares of disjoint unions are natural in classes.

## Main definitions

* `Unoriented.CobBicat.squareOfIsOver`: the square of a diffeomorphism over two diffeomorphisms.

## Main results

* `Unoriented.CobBicat.cell_natural_mk`: classes of corresponding bordisms commute with the cells.
* `Unoriented.CobBicat.exists_related_sumAssoc`, `exists_related_sumComm`,
  `exists_related_emptySum`, `exists_related_sumEmpty`: classes of disjoint unions correspond over
  the four squares, so that these squares are natural.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' X'' Y Y' Y'' : CobBicat m}

theorem squareOfIsOver_inCollar {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X Y}
    {g : BordismB X' Y'} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    (h : BordismB.IsOver φ ψ p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × ClosedManifold.carrier X, q.1.1 0 < ε →
      p ((BordismB.relabelOut f ψ).inCollar q) = (BordismB.relabelIn g φ).inCollar q := by
  obtain ⟨ε, hε, hi, -⟩ := h
  exact ⟨ε, hε, hi⟩

theorem squareOfIsOver_outCollar {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X Y}
    {g : BordismB X' Y'} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    (h : BordismB.IsOver φ ψ p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × ClosedManifold.carrier Y', q.1.1 0 < ε →
      p ((BordismB.relabelOut f ψ).outCollar q) = (BordismB.relabelIn g φ).outCollar q := by
  obtain ⟨ε, hε, -, ho⟩ := h
  exact ⟨ε, hε, fun q hq => (ho (q.1, ψ.symm q.2) hq).trans
    (congrArg (fun y => g.outCollar (q.1, y)) (ψ.apply_symm_apply q.2))⟩

/-- A diffeomorphism of bordisms which lies over `φ` and `ψ`, as an isomorphism from the bordism
relabelled through `ψ` onto the bordism relabelled through `φ`. -/
def squareOfIsOver {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X Y} {g : BordismB X' Y'}
    {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier} (h : BordismB.IsOver φ ψ p) :
    CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ) :=
  ⟨p, squareOfIsOver_inCollar h, squareOfIsOver_outCollar h⟩

/-- The square of a diffeomorphism has the same values. -/
theorem squareOfIsOver_apply {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X Y}
    {g : BordismB X' Y'} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    (h : BordismB.IsOver φ ψ p) (x : f.carrier) : squareOfIsOver h x = p x :=
  rfl

/-- Bordisms between bordisms which correspond by a diffeomorphism over two squares give classes
which, with the sides relabelled, commute with the mapping cylinders of the squares. -/
theorem relOut_mk_comp_mapCyl {φ : Tight X X'} {ψ : Tight Y Y'} {f f₂ : BordismB X Y}
    {g g₂ : BordismB X' Y'} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    {q : f₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g₂.carrier} (hp : BordismB.IsOver φ ψ p)
    (hq : BordismB.IsOver φ ψ q) {W : TwoBordism f f₂} {W' : TwoBordism g g₂}
    {e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier}
    (he : TwoBordism.IsOver φ ψ p q e) :
    Class.vcomp ((Class.mk W).relabelOut ψ) (Class.ofDiffeo (squareOfIsOver hq)) =
      Class.vcomp (Class.ofDiffeo (squareOfIsOver hp)) ((Class.mk W').relabelIn φ) := by
  obtain ⟨ε, hε, hs, ht, hi, ho⟩ := he
  rw [Class.relabelOut_mk, Class.relabelIn_mk]
  refine mk_vcomp_ofDiffeo (squareOfIsOver hp) (squareOfIsOver hq) (W.relabelOut ψ)
    (W'.relabelIn φ) e hε hs ht hi fun z hz => ?_
  refine (ho (z.1, cylinderCongrDiffeomorph ψ.symm z.2) hz).trans
    (congrArg (fun c => W'.outCollar (z.1, c)) ?_)
  obtain ⟨t, c⟩ := z
  obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph Y').symm.surjective c
  exact congrArg (fun x => (cylinderDiffeomorph Y').symm (u, x)) (ψ.apply_symm_apply y)

/-- **Naturality in classes.**  Classes of bordisms between bordisms which correspond over two
squares commute with the cells of the squares. -/
theorem cell_natural_mk {φ : Tight X X'} {ψ : Tight Y Y'} {f f₂ : X ⟶ Y} {g g₂ : X' ⟶ Y'}
    {p : BordismB.carrier f ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g}
    {q : BordismB.carrier f₂ ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g₂}
    (hp : BordismB.IsOver φ ψ p) (hq : BordismB.IsOver φ ψ q) {η : f ⟶ f₂} {θ : g ⟶ g₂}
    (he : ∃ (W : TwoBordism f f₂) (W' : TwoBordism g g₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = η ∧ Class.mk W' = θ ∧ TwoBordism.IsOver φ ψ p q e) :
    CategoryStruct.comp (η ▷ companion ψ) (cell φ ψ (squareOfIsOver hq)).hom =
      CategoryStruct.comp (cell φ ψ (squareOfIsOver hp)).hom (companion φ ◁ θ) := by
  obtain ⟨W, W', e, rfl, rfl, he⟩ := he
  exact cell_natural φ ψ (squareOfIsOver hp) (squareOfIsOver hq) (Class.mk W) (Class.mk W')
    (relOut_mk_comp_mapCyl hp hq he)

/-- The disjoint unions of three classes in the two bracketings correspond over the associativity
squares. -/
theorem exists_related_sumAssoc {f f₂ : BordismB X Y} {f' f₂' : BordismB X' Y'}
    {f'' f₂'' : BordismB X'' Y''} (η : Class f f₂) (η' : Class f' f₂') (η'' : Class f'' f₂'') :
    ∃ (W : TwoBordism ((f.sum f').sum f'') ((f₂.sum f₂').sum f₂''))
      (W' : TwoBordism (f.sum (f'.sum f'')) (f₂.sum (f₂'.sum f₂'')))
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum (Class.sum η η') η'' ∧
        Class.mk W' = Class.sum η (Class.sum η' η'') ∧
        TwoBordism.IsOver (ClosedManifold.sumAssoc X X' X'') (ClosedManifold.sumAssoc Y Y' Y'')
          (sumAssocBordism f f' f'') (sumAssocBordism f₂ f₂' f₂'') e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨W', rfl⟩ := η'.exists_rep
  obtain ⟨W'', rfl⟩ := η''.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_sumAssoc W W' W''
  exact ⟨_, _, e, rfl, rfl, he⟩

/-- The disjoint unions of two classes in the two orders correspond over the symmetry squares. -/
theorem exists_related_sumComm {f f₂ : BordismB X Y} {f' f₂' : BordismB X' Y'} (η : Class f f₂)
    (η' : Class f' f₂') :
    ∃ (W : TwoBordism (f.sum f') (f₂.sum f₂')) (W' : TwoBordism (f'.sum f) (f₂'.sum f₂))
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum η η' ∧ Class.mk W' = Class.sum η' η ∧
        TwoBordism.IsOver (ClosedManifold.sumComm X X') (ClosedManifold.sumComm Y Y')
          (sumCommBordism f f') (sumCommBordism f₂ f₂') e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨W', rfl⟩ := η'.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_sumComm W W'
  exact ⟨_, _, e, rfl, rfl, he⟩

/-- The disjoint union of the identity of the empty cylinder and a class corresponds to the class
over the left unit squares. -/
theorem exists_related_emptySum {f f₂ : BordismB X Y} (η : Class f f₂) :
    ∃ (W : TwoBordism ((BordismB.cylinder (ClosedManifold.empty m)).sum f)
        ((BordismB.cylinder (ClosedManifold.empty m)).sum f₂))
      (W' : TwoBordism f f₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum (Class.id (BordismB.cylinder (ClosedManifold.empty m))) η ∧
        Class.mk W' = η ∧
        TwoBordism.IsOver (ClosedManifold.emptySum X) (ClosedManifold.emptySum Y)
          (emptySumBordism f) (emptySumBordism f₂) e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_emptySum W
  exact ⟨_, _, e, rfl, rfl, he⟩

/-- The disjoint union of a class and the identity of the empty cylinder corresponds to the class
over the right unit squares. -/
theorem exists_related_sumEmpty {f f₂ : BordismB X Y} (η : Class f f₂) :
    ∃ (W : TwoBordism (f.sum (BordismB.cylinder (ClosedManifold.empty m)))
        (f₂.sum (BordismB.cylinder (ClosedManifold.empty m))))
      (W' : TwoBordism f f₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum η (Class.id (BordismB.cylinder (ClosedManifold.empty m))) ∧
        Class.mk W' = η ∧
        TwoBordism.IsOver (ClosedManifold.sumEmpty X) (ClosedManifold.sumEmpty Y)
          (sumEmptyBordism f) (sumEmptyBordism f₂) e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_sumEmpty W
  exact ⟨_, _, e, rfl, rfl, he⟩

end CobBicat

end

end Unoriented
