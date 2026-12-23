/-
Morphisms between smoothings and between their relabellings, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Linear
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MiddleRelabelling

/-!
# Morphisms in both forms, along relabellings

Relabellings of two smoothings of this form onto two of the other identify the morphisms between
them linearly, keeping composites and degrees and sending surfaces to relabelled surfaces.

## Main results

* `ClarkMorrisonWalker.homEquivOfRelabellings`;
* `ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface`, `homEquivOfRelabellings_comp`,
  `map_ofDegree_homEquivOfRelabellings`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

/-- Relabelling keeps the degree. -/
theorem degree_relabel {S T S' T' : DisorientedSmoothing} (Y : DisorientedSurface S T)
    (α : Relabelling S S') (β : Relabelling T T') : (Y.relabel α β).degree = Y.degree := by
  simp [degree, eulerChar, relabel, Multiset.map_map, Function.comp_def]

end Canon.ClarkMorrisonWalker.DisorientedSurface

namespace ClarkMorrisonWalker

open CategoryTheory
open Canon.ClarkMorrisonWalker (Relabelling DisorientedLocalCob dottedDisorientedRelations
  DottedDisorientedCobordism)
open Canon.ClarkMorrisonWalker.DisorientedSurface (lowerCylinder upperCylinder mk_relabel
  isHomeomorphic_refl_relabel isHomeomorphic_relabel_symm)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The class of a cobordism of the other form. -/
def otherClass {S T : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (f : DottedDisorientedCobordism S T) :
    (DisorientedLocalCob.of S : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
      DisorientedLocalCob.of T :=
  DisorientedLocalCob.ofCombination (Finsupp.single f 1)

theorem otherClass_comp {S T U : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (f : DottedDisorientedCobordism S T) (g : DottedDisorientedCobordism T U) :
    (otherClass f : (DisorientedLocalCob.of S : DisorientedLocalCob
      (dottedDisorientedRelations R ω)) ⟶ _) ≫ otherClass g = otherClass (f.comp g) := by
  obtain ⟨Y, rfl⟩ := f.exists_mk_eq
  obtain ⟨Z, rfl⟩ := g.exists_mk_eq
  rw [DottedDisorientedCobordism.comp_mk]
  exact DisorientedLocalCob.ofSurface_comp Y Z

/-- A relabelled surface is its class between the classes of cylinders. -/
theorem ofSurface_relabel {S T S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (Y : Canon.ClarkMorrisonWalker.DisorientedSurface S T) (α : Relabelling S S')
    (β : Relabelling T T') :
    (DisorientedLocalCob.ofSurface (Y.relabel α β) :
        (DisorientedLocalCob.of S' : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶ _) =
      otherClass (lowerCylinder α) ≫ DisorientedLocalCob.ofSurface Y ≫
        otherClass (upperCylinder β) :=
  (congrArg otherClass (mk_relabel Y α β)).trans (((otherClass_comp _ _).symm.trans
    (congrArg (· ≫ otherClass (upperCylinder β)) (otherClass_comp _ _).symm)).trans
      (Category.assoc _ _ _))

open Canon.ClarkMorrisonWalker.DisorientedSurface in
/-- The cylinders of a relabelling are inverse to each other. -/
theorem otherClass_lower_upper {S S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Relabelling S S') :
    (otherClass (lowerCylinder α) : (DisorientedLocalCob.of S' : DisorientedLocalCob
      (dottedDisorientedRelations R ω)) ⟶ _) ≫ otherClass (upperCylinder α) = 𝟙 _ := by
  refine (otherClass_comp _ _).trans (Eq.trans ?_
    ((CategoryTheory.Quotient.functor _).map_id (Free.of R S')))
  refine congrArg otherClass ((DottedDisorientedCobordism.comp_mk _ _).trans (Quotient.sound ?_))
  exact (isHomeomorphic_relabel_stack_relabel _ _ α (Relabelling.refl S) α).trans
    (((isHomeomorphic_refl_stack _).relabel α α).trans (isHomeomorphic_refl_relabel α))

open Canon.ClarkMorrisonWalker.DisorientedSurface in
/-- The cylinders of a relabelling are inverse to each other the other way round. -/
theorem otherClass_upper_lower {S S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Relabelling S S') :
    (otherClass (upperCylinder α) : (DisorientedLocalCob.of S : DisorientedLocalCob
      (dottedDisorientedRelations R ω)) ⟶ _) ≫ otherClass (lowerCylinder α) = 𝟙 _ := by
  refine (otherClass_comp _ _).trans (Eq.trans ?_
    ((CategoryTheory.Quotient.functor _).map_id (Free.of R S)))
  refine congrArg otherClass ((DottedDisorientedCobordism.comp_mk _ _).trans (Quotient.sound ?_))
  exact (isHomeomorphic_relabel_stack_relabel _ _ (Relabelling.refl S) α (Relabelling.refl S)).trans
    ((isHomeomorphic_relabel_of_eq _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl).trans (isHomeomorphic_refl_stack _))

/-- Composing with isomorphisms at both ends is bijective. -/
theorem bijective_comp_comp {C : Type*} [Category C] {A A' B B' : C} {u : A' ⟶ A} {u' : A ⟶ A'}
    {v : B ⟶ B'} {v' : B' ⟶ B} (h₁ : u ≫ u' = 𝟙 _) (h₂ : u' ≫ u = 𝟙 _) (h₃ : v ≫ v' = 𝟙 _)
    (h₄ : v' ≫ v = 𝟙 _) : Function.Bijective fun z : A ⟶ B => u ≫ z ≫ v :=
  Function.bijective_iff_has_inverse.2 ⟨fun z => u' ≫ z ≫ v',
    fun z => by
      show u' ≫ (u ≫ z ≫ v) ≫ v' = z
      simp only [Category.assoc, h₃, Category.comp_id]
      rw [← Category.assoc, h₂, Category.id_comp],
    fun z => by
      show u ≫ (u' ≫ z ≫ v') ≫ v = z
      simp only [Category.assoc, h₄, Category.comp_id]
      rw [← Category.assoc, h₁, Category.id_comp]⟩

/-- Composites with an isomorphism in the middle. -/
theorem comp_comp_middle {C : Type*} [Category C] {A' A B B' D D' : C} (u : A' ⟶ A) (f : A ⟶ B)
    {v : B ⟶ B'} {v' : B' ⟶ B} (h : v ≫ v' = 𝟙 _) (g : B ⟶ D) (w : D ⟶ D') :
    u ≫ (f ≫ g) ≫ w = (u ≫ f ≫ v) ≫ v' ≫ g ≫ w := by
  simp only [Category.assoc]
  rw [← Category.assoc v v', h, Category.id_comp]

variable {S T U : DisorientedSmoothing}
  {S' T' U' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}

variable (R ω) in
/-- Morphisms of this form as morphisms between relabelled smoothings of the other. -/
def homOfRelabellings (α : Relabelling S.toOther S') (β : Relabelling T.toOther T') :
    ((DisCob.of S : DisCob R ω) ⟶ DisCob.of T) →ₗ[R]
      ((DisorientedLocalCob.of S' : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
        DisorientedLocalCob.of T') :=
  (Linear.leftComp R _ (otherClass (lowerCylinder α))) ∘ₗ
    (Linear.rightComp R _ (otherClass (upperCylinder β))) ∘ₗ
      (toOtherDisCob R ω).mapLinearMap R

theorem homOfRelabellings_bijective (α : Relabelling S.toOther S') (β : Relabelling T.toOther T') :
    Function.Bijective (homOfRelabellings R ω α β) :=
  (bijective_comp_comp (otherClass_lower_upper α) (otherClass_upper_lower α)
    (otherClass_upper_lower β) (otherClass_lower_upper β)).comp
      ⟨(toOtherDisCob R ω).map_injective, (toOtherDisCob R ω).map_surjective⟩

variable (R ω) in
/-- Morphisms between smoothings as morphisms between their relabellings in the other form. -/
def homEquivOfRelabellings (α : Relabelling S.toOther S') (β : Relabelling T.toOther T') :
    ((DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ≃ₗ[R]
      ((DisorientedLocalCob.of S' : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
        DisorientedLocalCob.of T') :=
  LinearEquiv.ofBijective _ (homOfRelabellings_bijective α β)

theorem homEquivOfRelabellings_apply (α : Relabelling S.toOther S') (β : Relabelling T.toOther T')
    (x : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) :
    homEquivOfRelabellings R ω α β x = otherClass (lowerCylinder α) ≫
      (toOtherDisCob R ω).map x ≫ otherClass (upperCylinder β) :=
  rfl

/-- A surface goes to the relabelled surface. -/
theorem homEquivOfRelabellings_ofSurface (α : Relabelling S.toOther S')
    (β : Relabelling T.toOther T') (Y : DisorientedSurface S T) :
    homEquivOfRelabellings R ω α β (DisCob.ofSurface Y) =
      DisorientedLocalCob.ofSurface (Y.toOther.relabel α β) :=
  (congrArg (fun z => otherClass (lowerCylinder α) ≫ z ≫ otherClass (upperCylinder β))
    (toOtherDisCob_map_ofSurface Y)).trans (ofSurface_relabel _ α β).symm

/-- Composites go to composites. -/
theorem homEquivOfRelabellings_comp (α : Relabelling S.toOther S') (β : Relabelling T.toOther T')
    (γ : Relabelling U.toOther U') (x : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T)
    (y : (DisCob.of T : DisCob R ω) ⟶ DisCob.of U) :
    homEquivOfRelabellings R ω α γ (x ≫ y) =
      homEquivOfRelabellings R ω α β x ≫ homEquivOfRelabellings R ω β γ y :=
  (congrArg (fun z => otherClass (lowerCylinder α) ≫ z ≫ otherClass (upperCylinder γ))
    ((toOtherDisCob R ω).map_comp x y)).trans
      (comp_comp_middle _ _ (otherClass_upper_lower β) _ _)

/-- The morphisms of a degree go onto those of that degree. -/
theorem map_ofDegree_homEquivOfRelabellings (α : Relabelling S.toOther S')
    (β : Relabelling T.toOther T') (n : ℤ) :
    (DisCob.ofDegree R ω n S T).map (homEquivOfRelabellings R ω α β).toLinearMap =
      Submodule.span R {z | ∃ f : Canon.ClarkMorrisonWalker.DisorientedSurface S' T',
        f.degree = n ∧ z = DisorientedLocalCob.ofSurface f} := by
  rw [DisCob.ofDegree, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨Y, rfl⟩ := f.exists_mk_eq
    refine ⟨Y.toOther.relabel α β, ?_, homEquivOfRelabellings_ofSurface α β Y⟩
    rw [Canon.ClarkMorrisonWalker.DisorientedSurface.degree_relabel, degree_toOtherCob]
    exact hf
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨c, hc⟩ := toOtherCob_surjective (DottedDisorientedCobordism.mk
      (f.relabel α.symm β.symm))
    obtain ⟨Y, rfl⟩ := c.exists_mk_eq
    rw [toOtherCob_mk] at hc
    refine ⟨_, ⟨DisorientedCobordism.mk Y, ?_, rfl⟩, ?_⟩
    · show Y.degree = n
      rw [← degree_toOtherCob, (Quotient.exact hc).degree_eq,
        Canon.ClarkMorrisonWalker.DisorientedSurface.degree_relabel, hf]
    · refine (homEquivOfRelabellings_ofSurface α β Y).trans ?_
      refine congrArg otherClass (Quotient.sound (((Quotient.exact hc).relabel α β).trans ?_))
      exact (Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_relabel f
        α.symm β.symm α β).trans
        (Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_of_eq f _ _
          (fun c => α.circle.apply_symm_apply c) (fun m => α.mark.apply_symm_apply m)
          (fun c => β.circle.apply_symm_apply c) fun m => β.mark.apply_symm_apply m)

end ClarkMorrisonWalker

end
