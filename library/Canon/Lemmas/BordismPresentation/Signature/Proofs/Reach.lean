/-
The values of a model reach the objects and the 1-cells of the signature bordism bicategory.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Signature.HomExists
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Reach.Classes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.TwoHomExists
import Canon.Lemmas.BordismPresentation.Surfaces.Generated
import Canon.Lemmas.BordismPresentation.Surfaces.Transport
import Canon.BordismPresentation.Carries

/-!
# Reaching objects and 1-cells

Assume that in a componentwise-signature bordism bicategory every 2-cell over the class of a
cylinder is invertible.  Then every lift of an invertible class is invertible, so surfaces with
one class are isomorphic 1-cells, and sentences in the circle, the two pairs of pants, the disc
and the cap reach every object up to equivalence and every 1-cell up to isomorphism.

## Main results

* `BordismPresentation.Signature.isIso_of_vcomp_bordismClass`: lifts of invertible classes.
* `BordismPresentation.Signature.nonempty_iso_of_equiv`: equivalent surfaces are isomorphic.
* `BordismPresentation.Signature.exists_equivalence_evalWord`, `exists_iso_evalSentence`.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

noncomputable section

namespace BordismPresentation.Signature

open Surfaces (circles)

variable (B : Bordism.ComponentwiseSignatureBordismBicategory)

/-- Every 2-cell over the class of the cylinder over a surface is invertible. -/
abbrev InvertibleOverCylinders : Prop :=
  ∀ ⦃a b : B.toSymMonBicat.carrier⦄ ⦃f : a ⟶ b⦄ (γ : f ⟶ f),
    (B.hom₂ γ).bordismClass = TwoBordism.Class.id (B.hom f).bordism → IsIso γ

/-- The class of bordisms under a composite 2-cell is the composite class. -/
theorem bordismClass_comp {a b : B.toSymMonBicat.carrier} {f g h : a ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ h) : (B.hom₂ (η ≫ θ)).bordismClass =
      TwoBordism.Class.vcomp (B.hom₂ η).bordismClass (B.hom₂ θ).bordismClass :=
  TwoBordism.Class.IsVComp.eq_vcomp (B.cells.isVComp η θ)

/-- Over every class of bordisms between the surfaces of two 1-cells there is a 2-cell. -/
theorem exists_bordismClass_eq {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    (c : TwoBordism.Class (B.hom f).bordism (B.hom g).bordism) :
    ∃ γ : f ⟶ g, (B.hom₂ γ).bordismClass = c := by
  obtain ⟨X, rfl⟩ := c.exists_rep
  obtain ⟨x, rfl⟩ := CSig.exists_twoHom X
  exact ⟨B.hom₂.symm (CSig.TwoClass.mk x), by rw [Equiv.apply_symm_apply]; rfl⟩

variable {B}

/-- A lift of an invertible class of bordisms is invertible. -/
theorem isIso_of_vcomp_bordismClass (hinv : InvertibleOverCylinders B)
    {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (γ : f ⟶ g)
    (d : TwoBordism.Class (B.hom g).bordism (B.hom f).bordism)
    (h₁ : TwoBordism.Class.vcomp (B.hom₂ γ).bordismClass d = TwoBordism.Class.id _)
    (h₂ : TwoBordism.Class.vcomp d (B.hom₂ γ).bordismClass = TwoBordism.Class.id _) :
    IsIso γ := by
  obtain ⟨δ, rfl⟩ := exists_bordismClass_eq B d
  have := hinv (γ ≫ δ) ((bordismClass_comp B γ δ).trans h₁)
  have := hinv (δ ≫ γ) ((bordismClass_comp B δ γ).trans h₂)
  have hl : (inv (δ ≫ γ) ≫ δ) ≫ γ = 𝟙 g := by simp
  have hr : γ ≫ δ ≫ inv (γ ≫ δ) = 𝟙 f := by rw [← Category.assoc]; simp
  refine ⟨δ ≫ inv (γ ≫ δ), hr, ?_⟩
  calc (δ ≫ inv (γ ≫ δ)) ≫ γ
      = ((inv (δ ≫ γ) ≫ δ) ≫ γ ≫ δ ≫ inv (γ ≫ δ)) ≫ γ := by
        rw [← Category.assoc (inv (δ ≫ γ) ≫ δ) γ, hl, Category.id_comp]
    _ = 𝟙 g := by rw [hr, Category.comp_id, hl]

/-- 1-cells with equivalent surfaces are isomorphic. -/
theorem nonempty_iso_of_equiv (hinv : InvertibleOverCylinders B) {a b : B.toSymMonBicat.carrier}
    {f g : a ⟶ b} (h : (B.hom f).bordism.Equiv (B.hom g).bordism) : Nonempty (f ≅ g) := by
  obtain ⟨p⟩ := CollarDiffeo.nonempty_iff_equiv.2 h
  obtain ⟨γ, hγ⟩ := exists_bordismClass_eq B (TwoBordism.Class.ofDiffeo p)
  have := isIso_of_vcomp_bordismClass hinv γ (TwoBordism.Class.ofDiffeo p.symm)
    (hγ ▸ TwoBordism.Class.vcomp_ofDiffeo_symm p) (hγ ▸ TwoBordism.Class.vcomp_ofDiffeo_symm' p)
  exact ⟨asIso γ⟩

/-- Over every class of surfaces between the manifolds of two objects there is a 1-cell. -/
theorem exists_readClass_eq {a b : B.toSymMonBicat.carrier} {M N : ClosedOrientedManifold 1}
    (hM : (B.obj a).manifold = M) (hN : (B.obj b).manifold = N) (w : M ⟶ N) :
    ∃ f : a ⟶ b, readClass B.cells hM hN f = w := by
  subst hM hN
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep w
  obtain ⟨f, rfl⟩ := CSig.exists_hom (B.obj a) (B.obj b) W
  exact ⟨B.hom.symm f, readClass_eq_of_heq B.cells rfl rfl
    (by rw [Equiv.apply_symm_apply])⟩

/-- Objects with isomorphic manifolds in the category of classes of surfaces are equivalent. -/
theorem nonempty_equivalence_of_iso (hinv : InvertibleOverCylinders B)
    {a b : B.toSymMonBicat.carrier} {M N : ClosedOrientedManifold 1}
    (hM : (B.obj a).manifold = M) (hN : (B.obj b).manifold = N) (φ : M ≅ N) :
    Nonempty (Bicategory.Equivalence a b) := by
  obtain ⟨f, hf⟩ := exists_readClass_eq hM hN φ.hom
  obtain ⟨g, hg⟩ := exists_readClass_eq hN hM φ.inv
  obtain ⟨e₁⟩ := nonempty_iso_of_equiv hinv (equiv_of_readClass_eq B.cells hM hM
    (f := 𝟙 a) (g := f ≫ g) (by
      rw [readClass_id, readClass_comp B.cells hM hN hM, hf, hg, φ.hom_inv_id]))
  obtain ⟨e₂⟩ := nonempty_iso_of_equiv hinv (equiv_of_readClass_eq B.cells hN hN
    (f := g ≫ f) (g := 𝟙 b) (by
      rw [readClass_id, readClass_comp B.cells hN hM hN, hf, hg, φ.inv_hom_id]))
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e₁ e₂⟩

variable {o : PUnit.{1} → B.toSymMonBicat.carrier}

/-- The manifold of the value of a word is the union of circles which it names. -/
theorem obj_evalWord (ho : (B.obj (o PUnit.unit)).manifold = circle) :
    ∀ w, (B.obj (B.toSymMonBicat.evalWord o w)).manifold = circles w
  | .of _ => ho
  | .unit => B.cells.obj_unit
  | .tensor a b => obj_tensor_eq B.cells (obj_evalWord ho a) (obj_evalWord ho b)

/-- **Words reach every object.** -/
theorem exists_equivalence_evalWord (hinv : InvertibleOverCylinders B)
    (ho : (B.obj (o PUnit.unit)).manifold = circle) (c : B.toSymMonBicat.carrier) :
    ∃ w, Nonempty (Bicategory.Equivalence (B.toSymMonBicat.evalWord o w) c) :=
  have ⟨k, φ, _⟩ := Surfaces.exists_isGeometric_circlesWord (B.obj c).manifold
  ⟨Surfaces.circlesWord k, nonempty_equivalence_of_iso hinv (obj_evalWord ho _) rfl φ⟩

variable (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, RibbonGen₁.{0} a b →
  (B.toSymMonBicat.evalWord o a ⟶ B.toSymMonBicat.evalWord o b))

/-- Classes of the surfaces of the values of sentences form a closed family. -/
theorem isClosedFamily_readClass_evalSentence
    (ho : (B.obj (o PUnit.unit)).manifold = circle)
    (hpants : BordismB.Hom.mk (B.hom (m .pants)).bordism ≍
      BordismB.Hom.mk BordismB.pants)
    (hcopants : BordismB.Hom.mk (B.hom (m .copants)).bordism ≍
      BordismB.Hom.mk BordismB.copants)
    (hcup : BordismB.Hom.mk (B.hom (m .cup)).bordism ≍
      BordismB.Hom.mk BordismB.disc)
    (hcap : BordismB.Hom.mk (B.hom (m .cap)).bordism ≍
      BordismB.Hom.mk BordismB.cap) :
    Surfaces.IsClosedFamily fun a b w => ∃ s : BinarySentence RibbonGen₁.{0} a b,
      readClass B.cells (obj_evalWord ho a) (obj_evalWord ho b)
        (B.toSymMonBicat.evalSentence o m s) = w where
  id a := ⟨.word (.sym (.id a)), readClass_id B.cells (obj_evalWord ho a)⟩
  comp := by
    rintro a b c f g ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.comp t s,
      readClass_comp B.cells (obj_evalWord ho a) (obj_evalWord ho b) (obj_evalWord ho c) _ _⟩
  tensor := by
    rintro a b a' b' f g ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.tensor s t, readClass_tensorHom B.cells (obj_evalWord ho a) (obj_evalWord ho b)
      (obj_evalWord ho a') (obj_evalWord ho b') _ _⟩
  assoc a b c := ⟨.word (.sym (.assoc a b c)),
    readClass_assocApp B.cells (obj_evalWord ho a) (obj_evalWord ho b) (obj_evalWord ho c)⟩
  assocInv a b c := ⟨.word (.symInv (.assoc a b c)),
    readClass_assocInvApp B.cells (obj_evalWord ho a) (obj_evalWord ho b) (obj_evalWord ho c)⟩
  leftUnitor a := ⟨.word (.sym (.leftUnitor a)), readClass_lApp B.cells (obj_evalWord ho a)⟩
  leftUnitorInv a := ⟨.word (.symInv (.leftUnitor a)),
    readClass_lInvApp B.cells (obj_evalWord ho a)⟩
  rightUnitor a := ⟨.word (.symInv (.rightUnitor a)), readClass_rApp B.cells (obj_evalWord ho a)⟩
  rightUnitorInv a := ⟨.word (.sym (.rightUnitor a)),
    readClass_rightUnitorInvApp B.cells (obj_evalWord ho a)⟩
  braiding a b := ⟨.word (.sym (.braid a b)),
    readClass_bApp B.cells (obj_evalWord ho a) (obj_evalWord ho b)⟩
  pants := ⟨.word (.gen .pants), readClass_eq_of_heq B.cells _ _ hpants⟩
  copants := ⟨.word (.gen .copants), readClass_eq_of_heq B.cells _ _ hcopants⟩
  disc := ⟨.word (.gen .cup), readClass_eq_of_heq B.cells _ _ hcup⟩
  cap := ⟨.word (.gen .cap), readClass_eq_of_heq B.cells _ _ hcap⟩

/-- **Sentences reach every 1-cell between values of words.** -/
theorem exists_iso_evalSentence (hinv : InvertibleOverCylinders B)
    (ho : (B.obj (o PUnit.unit)).manifold = circle)
    (hpants : BordismB.Hom.mk (B.hom (m .pants)).bordism ≍
      BordismB.Hom.mk BordismB.pants)
    (hcopants : BordismB.Hom.mk (B.hom (m .copants)).bordism ≍
      BordismB.Hom.mk BordismB.copants)
    (hcup : BordismB.Hom.mk (B.hom (m .cup)).bordism ≍
      BordismB.Hom.mk BordismB.disc)
    (hcap : BordismB.Hom.mk (B.hom (m .cap)).bordism ≍
      BordismB.Hom.mk BordismB.cap)
    {a b : FreeMonoidalCategory PUnit.{1}}
    (g : B.toSymMonBicat.evalWord o a ⟶ B.toSymMonBicat.evalWord o b) :
    ∃ s : BinarySentence RibbonGen₁.{0} a b,
      Nonempty (B.toSymMonBicat.evalSentence o m s ≅ g) := by
  obtain ⟨W, hW⟩ := BordismB.Hom.exists_rep
    (readClass B.cells (obj_evalWord ho a) (obj_evalWord ho b) g)
  obtain ⟨s, hs⟩ :=
    (isClosedFamily_readClass_evalSentence m ho hpants hcopants hcup hcap).mk_mem W
  exact ⟨s, nonempty_iso_of_equiv hinv (equiv_of_readClass_eq B.cells (obj_evalWord ho a)
    (obj_evalWord ho b) (hs.trans hW))⟩

end BordismPresentation.Signature

end
