/-
Mates of squares whose horizontal sides move to the other side, and their traces.
-/
import Canon.Lemmas.Bicategory.Semistrict.InterchangeLoop
import Canon.Lemmas.Bicategory.PlanarTraceCyclic

/-!
# Mates in a planar pivotal 2-category

For 1-morphisms `z ≫ u` and `n ≫ p` between the same objects a 2-morphism from the first to the
second has a mate from `n* ≫ z` to `p ≫ u*`, and one in the opposite direction a mate in the
opposite direction, as each of `n`, `u` is also right adjoint to its chosen adjoint.  A trace
that sees neither the order of a composite nor the replacement of a 2-endomorphism by one of its
two planar traces takes the same value on the two composites.

## Main definitions

* `DouglasReutter.Reorder.coAdj`: the adjunction `f* ⊣ f`.
* `DouglasReutter.Reorder.mate`, `comate`: the mates of 2-morphisms in the two directions.

## Main results

* `DouglasReutter.Reorder.trace_mate_comp_comate`: the invariance of traces.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- An adjunction with the right adjoint replaced by an equal 1-morphism. -/
def congrRight {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (h : g = g') : f ⊣ g' where
  unit := adj.unit ≫ eqToHom (congrArg (f ≫ ·) h)
  counit := eqToHom (congrArg (· ≫ f) h).symm ≫ adj.counit
  left_triangle := by subst h; simp
  right_triangle := by subst h; simp

variable (P : Bicategory.PlanarPivotal B)

/-- The adjunction `f* ⊣ f`. -/
def coAdj (f : a ⟶ b) : P.dual f ⊣ f :=
  congrRight (P.adj (P.dual f)) (P.dual_dual f)

/-- The unit of `f* ⊣ f`. -/
theorem coAdj_unit (f : a ⟶ b) : (coAdj P f).unit = P.unitL f :=
  rfl

/-- The left planar trace is the loop of `f ⊣ f*` and `f* ⊣ f`. -/
theorem leftTrace_eq (f : a ⟶ b) (α : f ⟶ f) :
    P.leftTrace α = (P.adj f).unit ≫ α ▷ P.dual f ≫ (coAdj P f).counit :=
  rfl

section Loops

variable {z : a ⟶ c} {w : c ⟶ d}

/-- The loop of a 2-endomorphism of `z ≫ w` around its second factor. -/
def tailLoop {w' : d ⟶ c} (η : 𝟙 c ⟶ w ≫ w') (ε : w ≫ w' ⟶ 𝟙 c) (γ : z ≫ w ⟶ z ≫ w) : z ⟶ z :=
  𝟙 z ⊗≫ z ◁ η ⊗≫ γ ▷ w' ⊗≫ z ◁ ε ⊗≫ 𝟙 z

/-- The loop of `w* ≫ z*` is the loop of `z*` of the loop of the tail. -/
theorem leftTrace_eq_leftTrace_tailLoop (γ : z ≫ w ⟶ z ≫ w) :
    P.leftTrace γ = P.leftTrace (tailLoop (P.adj w).unit (coAdj P w).counit γ) := by
  have hu : (P.adj (z ≫ w)).unit = ((P.adj z).comp (P.adj w)).unit ≫
      eqToHom (congrArg ((z ≫ w) ≫ ·) (P.dual_comp z w)).symm := by
    rw [← P.unit_comp]
    simp
  have hc : (coAdj P (z ≫ w)).counit =
      eqToHom (congrArg ((z ≫ w) ≫ ·) (P.dual_comp z w)) ≫
        ((coAdj P w).comp (coAdj P z)).counit := by
    have h1 := P.counit_comp' (P.dual w) (P.dual z)
    have h2 := P.adj_counit_congr (P.dual_comp z w)
    have conv : ∀ {f : d ⟶ c} {g : c ⟶ a} {f₁ : c ⟶ d} {g₁ : a ⟶ c} (hf : P.dual f = f₁)
        (hg : P.dual g = g₁),
        𝟙 ((P.dual g ≫ P.dual f) ≫ f ≫ g) ⊗≫ P.dual g ◁ (P.adj f).counit ▷ g ⊗≫
            (P.adj g).counit =
          eqToHom (show (P.dual g ≫ P.dual f) ≫ f ≫ g = (g₁ ≫ f₁) ≫ f ≫ g by rw [hf, hg]) ≫
            ((congrRight (P.adj f) hf).comp (congrRight (P.adj g) hg)).counit := by
      intro f g f₁ g₁ hf hg
      subst hf hg
      simp [congrRight, Bicategory.Adjunction.comp]
    have h3 := conv (P.dual_dual w) (P.dual_dual z)
    change eqToHom _ ≫ (P.adj (P.dual (z ≫ w))).counit = eqToHom _ ≫ _
    rw [h2, h1, h3]
    simp [coAdj]
  rw [leftTrace_eq, leftTrace_eq, hu, hc, whiskerRight_congr (P.dual_comp z w)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  dsimp [Bicategory.Adjunction.comp, tailLoop]
  bicategory

end Loops

variable {n : a ⟶ b} {p : b ⟶ d} {z : a ⟶ c} {t : c ⟶ d}

/-- The mate of a 2-morphism from `z ≫ t` to `n ≫ p`. -/
def mate (α : z ≫ t ⟶ n ≫ p) : P.dual n ≫ z ⟶ p ≫ P.dual t :=
  mateEquiv (P.adj n) (P.adj t) α

/-- The mate of a 2-morphism from `n ≫ p` to `z ≫ t`. -/
def comate (β : n ≫ p ⟶ z ≫ t) : p ≫ P.dual t ⟶ P.dual n ≫ z :=
  (mateEquiv (coAdj P n) (coAdj P t)).symm β

/-- **Traces of mates**: the composites of two opposite 2-morphisms and of their mates have the
same value under every trace that is cyclic and blind to planar traces. -/
theorem trace_mate_comp_comate {R : Sort*} (τ : ∀ {x y : B} {f : x ⟶ y}, (f ⟶ f) → R)
    (hcomm : ∀ {x y : B} {f g : x ⟶ y} (α : f ⟶ g) (β : g ⟶ f), τ (α ≫ β) = τ (β ≫ α))
    (hright : ∀ {x y : B} {f : x ⟶ y} (α : f ⟶ f), τ (P.rightTrace α) = τ α)
    (hleft : ∀ {x y : B} {f : x ⟶ y} (α : f ⟶ f), τ (P.leftTrace α) = τ α)
    (α : z ≫ t ⟶ n ≫ p) (β : n ≫ p ⟶ z ≫ t) :
    τ (mate P α ≫ comate P β) = τ (α ≫ β) := by
  let α' : z ⟶ n ≫ p ≫ P.dual t := (P.adj t).homEquiv₂ α ≫ (α_ _ _ _).hom
  let β' : n ≫ p ≫ P.dual t ⟶ z := (α_ _ _ _).inv ≫ (coAdj P t).homEquiv₂.symm β
  have htail : α' ≫ β' = tailLoop (P.adj t).unit (coAdj P t).counit (α ≫ β) := by
    simp only [α', β', Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_symm_apply, tailLoop]
    bicategory
  have hhead : comate P β ≫ mate P α =
      partialLoop (P.unitL n) (P.adj n).counit (β' ≫ α') := by
    have ha : mate P α = (P.adj n).homEquiv₁ α' := by
      simp [mate, α', Bicategory.mateEquiv_apply]
    have hb : comate P β = (coAdj P n).homEquiv₁.symm β' := by
      simp only [comate, β', Bicategory.mateEquiv_symm_apply, Adjunction.homEquiv₁_symm_apply,
        Adjunction.homEquiv₂_symm_apply]
      bicategory
    rw [ha, hb, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₁_symm_apply, coAdj_unit,
      partialLoop]
    bicategory
  rw [hcomm, hhead, ← hright, ← P.rightTrace_eq_rightTrace_partialLoop, hright, hcomm β' α',
    htail, ← hleft, ← leftTrace_eq_leftTrace_tailLoop, hleft]

end DouglasReutter.Reorder
