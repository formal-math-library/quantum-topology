/-
The biadjoint pairs of a planar pivotal structure.
-/
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.Lemmas.Bicategory.Biadjunction.Loop

/-!
# The biadjoint pairs of a planar pivotal structure

A planar pivotal structure makes every 1-morphism `f` biadjoint to its dual.  These pairs and
their composites are compatible with the structure, and the rotation by a full turn between two
such pairs is the identity: this is the axiom that the two mates of a 2-morphism agree.

## Main results

* `CategoryTheory.Bicategory.PlanarPivotal.biadjunction`: the biadjoint pair of a 1-morphism.
* `CategoryTheory.Bicategory.Biadjunction.IsPivotal.rotate_eq`: rotations are trivial.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- An adjunction along an equality of right adjoints. -/
def Adjunction.ofEqRight {f : a ⟶ b} {g g' : b ⟶ a} (h : g = g') (adj : f ⊣ g) : f ⊣ g' :=
  h ▸ adj

/-- Mates for adjunctions along equalities of right adjoints. -/
theorem conjugateEquiv_ofEqRight {l₁ l₂ : a ⟶ b} {r₁ r₁' r₂ r₂' : b ⟶ a} (h₁ : r₁ = r₁')
    (h₂ : r₂ = r₂') (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (x : l₂ ⟶ l₁) :
    conjugateEquiv (adj₁.ofEqRight h₁) (adj₂.ofEqRight h₂) x =
      eqToHom h₁.symm ≫ conjugateEquiv adj₁ adj₂ x ≫ eqToHom h₂ := by
  subst h₁ h₂
  simp [Adjunction.ofEqRight]

/-- The biadjoint pair of a 1-morphism and its dual. -/
def PlanarPivotal.biadjunction (P : PlanarPivotal B) (f : a ⟶ b) :
    Biadjunction f (P.dual f) :=
  ⟨(P.adj (P.dual f)).ofEqRight (P.dual_dual f), P.adj f⟩

/-- A biadjoint pair is compatible with a planar pivotal structure when both of its adjunctions
are those of the structure. -/
def Biadjunction.IsPivotal (P : PlanarPivotal B) {f : a ⟶ b} {g : b ⟶ a}
    (β : Biadjunction f g) : Prop :=
  ∃ (h₁ : P.dual f = g) (h₂ : P.dual g = f),
    (P.adj f).ofEqRight h₁ = β.rightAdj ∧ (P.adj g).ofEqRight h₂ = β.leftAdj

variable (P : PlanarPivotal B)

/-- The pair of a 1-morphism and its dual is compatible. -/
theorem PlanarPivotal.isPivotal_biadjunction (f : a ⟶ b) : (P.biadjunction f).IsPivotal P :=
  ⟨rfl, P.dual_dual f, rfl, rfl⟩

/-- The adjunction of a composite is the composite of the adjunctions. -/
theorem PlanarPivotal.ofEqRight_adj_comp {f : a ⟶ b} {g : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (h : P.dual f = g) (h₂ : P.dual f₂ = g₂) (h₁₂ : P.dual (f ≫ f₂) = g₂ ≫ g) :
    (P.adj (f ≫ f₂)).ofEqRight h₁₂ =
      ((P.adj f).ofEqRight h).comp ((P.adj f₂).ofEqRight h₂) := by
  subst h h₂
  have key : ∀ {r r' : c ⟶ a} (e : r = r') (A : (f ≫ f₂) ⊣ r),
      (A.ofEqRight e).unit = A.unit ≫ eqToHom (congrArg ((f ≫ f₂) ≫ ·) e) ∧
        (A.ofEqRight e).counit = eqToHom (congrArg (· ≫ (f ≫ f₂)) e).symm ≫ A.counit := by
    intro r r' e A
    subst e
    simp [Adjunction.ofEqRight]
  ext
  · exact (key h₁₂ _).1.trans (P.unit_comp f f₂)
  · exact (key h₁₂ _).2.trans (P.counit_comp f f₂)

namespace Biadjunction.IsPivotal

variable {P} {f f' : a ⟶ b} {g g' : b ⟶ a} {β : Biadjunction f g} {β' : Biadjunction f' g'}

/-- The opposite of a compatible pair is compatible. -/
theorem symm (h : β.IsPivotal P) : β.symm.IsPivotal P := by
  obtain ⟨h₁, h₂, hr, hl⟩ := h
  exact ⟨h₂, h₁, hl, hr⟩

/-- Compatible pairs compose. -/
theorem comp {f₂ : b ⟶ c} {g₂ : c ⟶ b} {γ : Biadjunction f₂ g₂} (h : β.IsPivotal P)
    (h' : γ.IsPivotal P) : (β.comp γ).IsPivotal P := by
  obtain ⟨h₁, h₂, hr, hl⟩ := h
  obtain ⟨h₁', h₂', hr', hl'⟩ := h'
  refine ⟨by rw [P.dual_comp, h₁, h₁'], by rw [P.dual_comp, h₂, h₂'], ?_, ?_⟩
  · rw [P.ofEqRight_adj_comp h₁ h₁', hr, hr']
    rfl
  · rw [P.ofEqRight_adj_comp h₂' h₂, hl, hl']
    rfl

/-- **The rotation between compatible pairs is the identity.** -/
theorem rotate_eq (h : β.IsPivotal P) (h' : β'.IsPivotal P) (φ : f ⟶ f') :
    rotate β β' φ = φ := by
  obtain ⟨h₁, h₂, hr, hl⟩ := h
  obtain ⟨h₁', h₂', hr', hl'⟩ := h'
  subst h₁ h₁'
  rw [rotate_apply, ← hr, ← hr', ← hl, ← hl', conjugateEquiv_ofEqRight]
  show _ ≫ conjugateEquiv _ _ (conjugateEquiv (P.adj f') (P.adj f) φ) ≫ _ = _
  rw [P.mate_eq φ, Equiv.apply_symm_apply]
  simp

end Biadjunction.IsPivotal

end CategoryTheory.Bicategory
