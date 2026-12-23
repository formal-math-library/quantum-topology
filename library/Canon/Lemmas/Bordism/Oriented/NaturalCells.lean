/-
Naturality of the cells of squares of diffeomorphisms in the classes of oriented bordisms between
bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Lemmas.Bordism.Oriented.SumCores

/-!
# Naturality of cells in 2-morphisms

A diffeomorphism of bordisms which lies over diffeomorphisms `φ` and `ψ` of the ends is a square,
and gives a 2-isomorphism `Oriented.CobBicat.cell`.  If two bordisms between bordisms correspond
by a diffeomorphism which lies over two such squares, their classes commute with the two cells.
So the associativity, symmetry and unit squares of disjoint unions are natural in classes.

## Main definitions

* `Oriented.CobBicat.squareOfIsOver`: the square of a diffeomorphism over two diffeomorphisms.

## Main results

* `Oriented.CobBicat.cell_natural_mk`: classes of corresponding bordisms commute with the cells.
* `Oriented.CobBicat.exists_related_sumAssoc`, `exists_related_sumComm`,
  `exists_related_emptySum`, `exists_related_sumEmpty`: classes of disjoint unions correspond over
  the four squares, so that these squares are natural.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' X'' Y Y' Y'' : CobBicat m}

theorem squareOfIsOver_inCollar {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X.as Y.as}
    {g : BordismB X'.as Y'.as} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    (h : BordismB.IsOver φ.1 ψ.1 p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × X.as.carrier, q.1.1 0 < ε →
      p ((BordismB.readOut f ψ).inCollar q) = (BordismB.readIn g φ).inCollar q := by
  obtain ⟨-, ε, hε, hi, -⟩ := h
  exact ⟨ε, hε, hi⟩

theorem squareOfIsOver_outCollar {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X.as Y.as}
    {g : BordismB X'.as Y'.as} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    (h : BordismB.IsOver φ.1 ψ.1 p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × Y'.as.carrier, q.1.1 0 < ε →
      p ((BordismB.readOut f ψ).outCollar q) = (BordismB.readIn g φ).outCollar q := by
  obtain ⟨-, ε, hε, -, ho⟩ := h
  exact ⟨ε, hε, fun q hq => (ho (q.1, ψ.symm.1 q.2) hq).trans
    (congrArg (fun y => g.outCollar (q.1, y)) (ψ.apply_symm_apply q.2))⟩

/-- A diffeomorphism of bordisms which lies over `φ` and `ψ`, as an isomorphism from the bordism
relabelled through `ψ` onto the bordism relabelled through `φ`. -/
def squareOfIsOver {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X.as Y.as}
    {g : BordismB X'.as Y'.as}
    {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier} (h : BordismB.IsOver φ.1 ψ.1 p) :
    CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ) :=
  ⟨p, h.1, squareOfIsOver_inCollar h, squareOfIsOver_outCollar h⟩

/-- The square of a diffeomorphism has the same values. -/
theorem squareOfIsOver_apply {φ : Tight X X'} {ψ : Tight Y Y'} {f : BordismB X.as Y.as}
    {g : BordismB X'.as Y'.as} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    (h : BordismB.IsOver φ.1 ψ.1 p) (x : f.carrier) : squareOfIsOver h x = p x :=
  rfl

/-- Bordisms between bordisms which correspond by a diffeomorphism over two squares give classes
which, with the sides relabelled, commute with the mapping cylinders of the squares. -/
theorem relOut_mk_comp_mapCyl {φ : Tight X X'} {ψ : Tight Y Y'} {f f₂ : BordismB X.as Y.as}
    {g g₂ : BordismB X'.as Y'.as} {p : f.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g.carrier}
    {q : f₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ g₂.carrier} (hp : BordismB.IsOver φ.1 ψ.1 p)
    (hq : BordismB.IsOver φ.1 ψ.1 q) {W : TwoBordism f f₂} {W' : TwoBordism g g₂}
    {e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier}
    (he : TwoBordism.IsOver φ.1 ψ.1 p q e) :
    Class.vcomp ((Class.mk W).relabelOut ψ) (Class.ofDiffeo (squareOfIsOver hq)) =
      Class.vcomp (Class.ofDiffeo (squareOfIsOver hp)) ((Class.mk W').relabelIn φ) := by
  obtain ⟨hpres, ε, hε, hs, ht, hi, ho⟩ := he
  rw [Class.relabelOut_mk, Class.relabelIn_mk]
  refine mk_vcomp_ofDiffeo (squareOfIsOver hp) (squareOfIsOver hq) (W.relabelOut ψ)
    (W'.relabelIn φ) e hpres hε hs ht hi fun z hz => ?_
  refine (ho (z.1, cylinderCongrDiffeomorph ψ.symm.1 z.2) hz).trans
    (congrArg (fun c => W'.outCollar (z.1, c)) ?_)
  obtain ⟨t, c⟩ := z
  obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph Y'.as).symm.surjective c
  exact congrArg (fun x => (cylinderDiffeomorph Y'.as).symm (u, x)) (ψ.apply_symm_apply y)

/-- **Naturality in classes.**  Classes of bordisms between bordisms which correspond over two
squares commute with the cells of the squares. -/
theorem cell_natural_mk {φ : Tight X X'} {ψ : Tight Y Y'} {f f₂ : X ⟶ Y} {g g₂ : X' ⟶ Y'}
    {p : BordismB.carrier f ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g}
    {q : BordismB.carrier f₂ ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g₂}
    (hp : BordismB.IsOver φ.1 ψ.1 p) (hq : BordismB.IsOver φ.1 ψ.1 q) {η : f ⟶ f₂} {θ : g ⟶ g₂}
    (he : ∃ (W : TwoBordism f f₂) (W' : TwoBordism g g₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = η ∧ Class.mk W' = θ ∧ TwoBordism.IsOver φ.1 ψ.1 p q e) :
    CategoryStruct.comp (η ▷ companion ψ) (cell φ ψ (squareOfIsOver hq)).hom =
      CategoryStruct.comp (cell φ ψ (squareOfIsOver hp)).hom (companion φ ◁ θ) := by
  obtain ⟨W, W', e, rfl, rfl, he⟩ := he
  exact cell_natural φ ψ (squareOfIsOver hp) (squareOfIsOver hq) (Class.mk W) (Class.mk W')
    (relOut_mk_comp_mapCyl hp hq he)

/-- The disjoint unions of three classes in the two bracketings correspond over the associativity
squares. -/
theorem exists_related_sumAssoc {f f₂ : BordismB X.as Y.as} {f' f₂' : BordismB X'.as Y'.as}
    {f'' f₂'' : BordismB X''.as Y''.as} (η : Class f f₂) (η' : Class f' f₂') (η'' : Class f'' f₂'')
        :
    ∃ (W : TwoBordism ((f.sum f').sum f'') ((f₂.sum f₂').sum f₂''))
      (W' : TwoBordism (f.sum (f'.sum f'')) (f₂.sum (f₂'.sum f₂'')))
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum (Class.sum η η') η'' ∧
        Class.mk W' = Class.sum η (Class.sum η' η'') ∧
        TwoBordism.IsOver (ClosedOrientedManifold.sumAssoc X.as X'.as X''.as)
            (ClosedOrientedManifold.sumAssoc Y.as Y'.as Y''.as)
          (sumAssocBordism f f' f'') (sumAssocBordism f₂ f₂' f₂'') e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨W', rfl⟩ := η'.exists_rep
  obtain ⟨W'', rfl⟩ := η''.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_sumAssoc W W' W''
  exact ⟨_, _, e, rfl, rfl, he⟩

/-- The disjoint unions of two classes in the two orders correspond over the symmetry squares. -/
theorem exists_related_sumComm {f f₂ : BordismB X.as Y.as} {f' f₂' : BordismB X'.as Y'.as}
    (η : Class f f₂)
    (η' : Class f' f₂') :
    ∃ (W : TwoBordism (f.sum f') (f₂.sum f₂')) (W' : TwoBordism (f'.sum f) (f₂'.sum f₂))
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum η η' ∧ Class.mk W' = Class.sum η' η ∧
        TwoBordism.IsOver (ClosedOrientedManifold.sumComm X.as X'.as)
            (ClosedOrientedManifold.sumComm Y.as Y'.as)
          (sumCommBordism f f') (sumCommBordism f₂ f₂') e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨W', rfl⟩ := η'.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_sumComm W W'
  exact ⟨_, _, e, rfl, rfl, he⟩

/-- The disjoint union of the identity of the empty cylinder and a class corresponds to the class
over the left unit squares. -/
theorem exists_related_emptySum {f f₂ : BordismB X.as Y.as} (η : Class f f₂) :
    ∃ (W : TwoBordism ((BordismB.cylinder (ClosedOrientedManifold.empty m)).sum f)
        ((BordismB.cylinder (ClosedOrientedManifold.empty m)).sum f₂))
      (W' : TwoBordism f f₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum (Class.id (BordismB.cylinder (ClosedOrientedManifold.empty m))) η ∧
        Class.mk W' = η ∧
        TwoBordism.IsOver (ClosedOrientedManifold.emptySum X.as)
            (ClosedOrientedManifold.emptySum Y.as)
          (emptySumBordism f) (emptySumBordism f₂) e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_emptySum W
  exact ⟨_, _, e, rfl, rfl, he⟩

/-- The disjoint union of a class and the identity of the empty cylinder corresponds to the class
over the right unit squares. -/
theorem exists_related_sumEmpty {f f₂ : BordismB X.as Y.as} (η : Class f f₂) :
    ∃ (W : TwoBordism (f.sum (BordismB.cylinder (ClosedOrientedManifold.empty m)))
        (f₂.sum (BordismB.cylinder (ClosedOrientedManifold.empty m))))
      (W' : TwoBordism f f₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = Class.sum η (Class.id (BordismB.cylinder (ClosedOrientedManifold.empty m))) ∧
        Class.mk W' = η ∧
        TwoBordism.IsOver (ClosedOrientedManifold.sumEmpty X.as)
            (ClosedOrientedManifold.sumEmpty Y.as)
          (sumEmptyBordism f) (sumEmptyBordism f₂) e := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  obtain ⟨e, he⟩ := TwoBordism.exists_isOver_sumEmpty W
  exact ⟨_, _, e, rfl, rfl, he⟩

end CobBicat

end

end Oriented
