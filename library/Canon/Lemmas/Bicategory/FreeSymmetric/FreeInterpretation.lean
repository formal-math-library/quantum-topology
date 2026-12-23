/-
The free symmetric monoidal bicategory on a 2-computad has a universal interpretation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Cofibrancy
import Canon.Lemmas.Bicategory.FreeSymmetric.RelationAgreement

/-!
# The universal interpretation of a 2-computad

`SymmetricMonoidalBicat.Interpretation.IsFree` says of an interpretation `κ` of a 2-computad `G`
that it presents a symmetric monoidal bicategory as the free one on `G`. Every symmetric monoidal
bicategory that is free on `G` in the sense of `SymmetricMonoidalPresentation.IsFree` has such an
interpretation, and hence every 2-computad has one.

* `AdditionalLemmas.exists_interpretation_isFree`: the interpretation in a free symmetric monoidal
  bicategory.
* `AdditionalLemmas.exists_isFree_interpretation`: every 2-computad has a free interpretation.
-/

universe u

open CategoryTheory Bicategory CategoryTheory.Bicategory

namespace AdditionalLemmas

/-- The triangle identity of an adjoint equivalence still holds when its inverse is replaced by an
isomorphic 1-cell. -/
theorem leftZigzag_comp_iso {B : Type*} [Bicategory B] {a b : B} (e : a ≌ b) {g : b ⟶ a}
    (t : e.inv ≅ g) :
    leftZigzagIso (e.unit ≪≫ whiskerLeftIso e.hom t) (whiskerRightIso t.symm e.hom ≪≫ e.counit) =
      λ_ e.hom ≪≫ (ρ_ e.hom).symm := by
  rw [← e.left_triangle]
  ext
  calc
    _ = e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ (t.hom ≫ t.inv) ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom := by
      simp only [leftZigzagIso_hom, leftZigzag, Iso.trans_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Iso.symm_hom]
      bicategory
    _ = _ := by
      rw [t.hom_inv_id]
      simp only [leftZigzagIso_hom, leftZigzag]
      bicategory

/-- Two parallel morphisms `u`, `v` are equal if their conjugates by `X` and `Y` have the same
conjugate by `Z` and `W`. -/
theorem eq_of_conj_eq {C : Type*} [Category C] {f g f' g' f'' g'' : C} (X : f ≅ f') (Y : g ≅ g')
    (Z : f'' ≅ f') (W : g'' ≅ g') {u v : f ⟶ g} {w : f' ⟶ g'} (h : u ≫ Y.hom = X.hom ≫ w)
    (hw : Z.hom ≫ w ≫ W.inv = Z.hom ≫ (X.inv ≫ v ≫ Y.hom) ≫ W.inv) : u = v := by
  rwa [(cancel_mono _).1 ((cancel_epi _).1 hw), X.hom_inv_id_assoc, cancel_mono] at h

variable (N : SymmetricMonoidalBicat.{u, u, u}) {G₀ : Type u} (o : G₀ → N.carrier)
  (j : ∀ a : FreeMonoidalCategory G₀, N.evalObj o a ⟶ N.evalObj o a)
  (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalObj o a) ≅ j a)

/- The values `N.evalObj o a` and `(toSymMonBicat N).evalWord o a` of a variable word `a` agree by
definition once both are unfolded to the recursor. -/
set_option smartUnfolding false

/-- The adjoint inverses that `N` carries, except at the identity symbols, where the inverse is the
given 1-cell `j a`. -/
noncomputable def idInverses : N.InverseChoice o where
  inv x := (toSymMonBicat N).evalSymbolInv o j x
  unit x := (N.evalSymbol₁ o x).unit ≪≫
    whiskerLeftIso _ (symbolInvIso N o x ≪≫ ((toSymMonBicat N).symInvComparison o j θ x).symm)
  counit x := whiskerRightIso
    (symbolInvIso N o x ≪≫ ((toSymMonBicat N).symInvComparison o j θ x).symm).symm _ ≪≫
      (N.evalSymbol₁ o x).counit
  left_triangle x := leftZigzag_comp_iso (N.evalSymbol₁ o x) _

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalObj o a ⟶ N.evalObj o b))

/-- The value of a binary sentence with the adjoint inverses `idInverses` is its value with the
given values of the formal inverses of the identity symbols. -/
theorem evalSentence_idInverses : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    N.evalSentence o (idInverses N o j θ) m f = (toSymMonBicat N).evalSentenceWith o j m f
  | _, _, .word (.gen _) => rfl
  | _, _, .word (.sym x) => by cases x <;> rfl
  | _, _, .word (.symInv _) => rfl
  | _, _, .comp f g =>
    congrArg₂ (fun x y => y ≫ x) (evalSentence_idInverses f) (evalSentence_idInverses g)
  | _, _, .tensor f g =>
    congrArg₂ (fun x y => N.tensor.tensorHom x y) (evalSentence_idInverses f)
      (evalSentence_idInverses g)

variable {G : SymmetricMonoidalComputad.{u}} {F : SymMonBicat.{u, u, u}}

/-- A symmetric monoidal bicategory that is free on a 2-computad has an interpretation that presents
it as the free one. -/
theorem exists_interpretation_isFree
    (h : SymmetricMonoidalPresentation.IsFree ⟨G, fun _ _ => False⟩ F) :
    ∃ κ : F.toSymmetricMonoidalBicat.Interpretation G.gen₂, κ.IsFree := by
  obtain ⟨φ, j, θ, h₀, h₁, h₂, h₃⟩ := h.exists_values_model
  let N := F.toSymmetricMonoidalBicat
  let ι := idInverses N φ.obj j θ
  refine ⟨withInverses N φ.obj ι φ.hom φ.hom₂, h₀, fun a b => ?_,
    fun {a b} f g => ⟨fun η => ?_, ?_⟩⟩
  · exact (congrArg Function.Bijective
      (funext fun f => evalSentence_idInverses N φ.obj j θ φ.hom f)).mpr (h₁ a b)
  · let X (f : BinarySentence G.gen₁ a b) := sentenceIso N φ.obj ι φ.hom f
    obtain ⟨p, hp⟩ := h₂ f g ((F.idInvComparison φ.obj j θ φ.hom f).hom ≫
      ((X f).inv ≫ η ≫ (X g).hom) ≫ (F.idInvComparison φ.obj j θ φ.hom g).inv)
    exact ⟨p, eq_of_conj_eq (X f) (X g) _ _
      (withInverses_comp_sentenceIso N φ.obj ι φ.hom φ.hom₂ p) hp⟩
  · intro p q
    exact (withInverses_eq_iff N φ.obj ι φ.hom φ.hom₂ p q).trans <| (h₃ p q).trans <|
      (G.freeRel_iff_forall_model p q).symm.trans (computad_freeRel_iff G p q).symm

/-- Every 2-computad has an interpretation that presents a symmetric monoidal bicategory as the free
one on it. -/
theorem exists_isFree_interpretation (G : SymmetricMonoidalComputad.{u}) :
    ∃ (N : SymmetricMonoidalBicat.{u, u, u}) (κ : N.Interpretation G.gen₂), κ.IsFree :=
  ⟨_, exists_interpretation_isFree G.isFree_freeQuotient⟩

end AdditionalLemmas
