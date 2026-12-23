/-
Values of generators and relations in the skeletal symmetric monoidal 2-category on `ℤ/2`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad
import Canon.Lemmas.ComplementaryLemmas.ModularObject.Interchange
import Canon.Lemmas.Bicategory.SkeletalZTwoTwist

/-!
# Parities of 1-morphisms and labels of 2-morphisms

The skeletal symmetric monoidal 2-category on `ℤ/2` (Schommer-Pries, Example 2.30) has one object,
the elements of `ℤ/2` as 1-morphisms and labels in `ℤ/2` as 2-morphisms, and its interchanger of `f`
and `g` has the label `f g`.  Given a parity for each generating 1-morphism and a label for each
generating 2-morphism of a presentation, every 1-morphism gets a parity and every composite of
2-morphisms a label.  The lemmas say that these respect all operations; together they make up a
structure of the presentation in this 2-category.

The interchangers of the presentation get the labels `c f g` for a fixed `c` in `ℤ/2`.  They go to
the interchangers of the 2-category for `c = 1`; with `c = 0` all other operations are respected.

## Main definitions

* `ComplementaryLemmas.ParityModel.target`: the 2-category.
* `ComplementaryLemmas.ParityModel.parity`, `ComplementaryLemmas.ParityModel.label`: the parity of a 1-morphism
  and the label of a composite of 2-morphisms.
* `ComplementaryLemmas.ParityModel.cell`: that composite as a 2-morphism of the 2-category.
* `ComplementaryLemmas.ParityModel.loop`: the presentation with one generating 1-morphism, a loop.
-/

universe u

namespace ComplementaryLemmas.ParityModel

open CategoryTheory CategoryTheory.Bicategory SkeletalZTwo QuasistrictComputad₁
open QuasistrictComputad₂
open scoped CategoryTheory.Prod

/-- The skeletal quasistrict symmetric monoidal 2-category on `ℤ/2`. -/
def target : QuasistrictSymmetricMonoidalBicat.{0, 0, 0} where
  carrier := Pt
  tensor := tensorAssociator
  pentagonator := pentagonator
  associahedron := pentagonator_associahedron
  unit := tensorUnit
  coherentUnitors := ⟨twoUnitors, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  str := symmetricMonoidal
  isQuasistrict :=
    { toIsCransSemistrict := isCransSemistrict
      hexR_eq := hexR_eq
      hexS_eq := hexS_eq
      fullTwist_eq := fullTwist_eq
      bNat_id_left := bNat_id_left
      bNat_id_right := bNat_id_right
      mapComp_bApp_fst := mapComp_bApp_fst
      mapComp_bApp_snd := mapComp_bApp_snd }

variable {P : QuasistrictComputad₂.{u}} (d : ∀ {a b : List P.gen₀}, P.gen₁ a b → ZMod 2)

/-- The parity of a decomposition: the sum of the parities of its generators. -/
def pathParity : {a b : List P.gen₀} → P.Path a b → ZMod 2
  | _, _, .nil _ => 0
  | _, _, .cons _ f p => d f + pathParity p

/-- A permutation before a decomposition keeps the parity. -/
theorem pathParity_precomp {a a' b : List P.gen₀} (σ : WordPerm a' a) (p : P.Path a b) :
    pathParity d (p.precomp σ) = pathParity d p := by
  cases p <;> rfl

/-- Parities add up under composition. -/
theorem pathParity_append {a b c : List P.gen₀} (p : P.Path a b) (q : P.Path b c) :
    pathParity d (p.append q) = pathParity d p + pathParity d q := by
  induction p with
  | nil α => simp [Path.append, pathParity, pathParity_precomp]
  | cons α f p ih => simp [Path.append, pathParity, ih, add_assoc]

/-- The tensor product with an object keeps the parity. -/
theorem pathParity_tensorLeft (w : List P.gen₀) {a b : List P.gen₀} (p : P.Path a b) :
    pathParity d (p.tensorLeft w) = pathParity d p := by
  induction p with
  | nil α => rfl
  | cons α f p ih => simp [Path.tensorLeft, pathParity, pathParity_precomp, ih]

/-- The parity of a 1-morphism. -/
def parity {a b : List P.gen₀} : P.Hom₁ a b → ZMod 2 :=
  Quot.lift (pathParity d) fun _ _ h => by
    induction h with
    | slide α f φ p => simp [pathParity, pathParity_precomp]
    | cons α f _ ih => simp [pathParity, ih]

/-- Parities add up under composition of 1-morphisms. -/
theorem parity_comp {a b c : List P.gen₀} (f : P.Hom₁ a b) (g : P.Hom₁ b c) :
    parity d (f.comp g) = parity d f + parity d g := by
  induction f using Quot.ind with | _ p
  induction g using Quot.ind with | _ q
  exact pathParity_append d p q

variable (c : ZMod 2) (e : ∀ {a b : List P.gen₀} {p q : P.Path a b}, P.gen₂ p q → ZMod 2)

/-- The label of a composite of generating 2-morphisms: the sum of the labels of its generators and,
for each interchanger, of `c` times the product of the parities of the two generators. -/
def label : {a b : List P.gen₀} → {f g : P.Hom₁ a b} → Cell₂ P f g → ZMod 2
  | _, _, _, _, .id _ => 0
  | _, _, _, _, .vcomp η θ => label η + label θ
  | _, _, _, _, .whiskerLeft _ η => label η
  | _, _, _, _, .whiskerRight η _ => label η
  | _, _, _, _, .interchanger _ f g => c * (d f * d g)
  | _, _, _, _, .gen _ α => e α

variable (h : ∀ {a b : List P.gen₀} {p q : P.Path a b}, P.gen₂ p q →
  pathParity d p = pathParity d q)

include h in
/-- Source and target of a 2-morphism have the same parity if this is so for the generators. -/
theorem parity_eq {a b : List P.gen₀} {f g : P.Hom₁ a b} (η : Cell₂ P f g) :
    parity d f = parity d g := by
  induction η with
  | id => rfl
  | vcomp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | whiskerLeft _ _ ih => rw [parity_comp, parity_comp, ih]
  | whiskerRight _ _ ih => rw [parity_comp, parity_comp, ih]
  | interchanger u f g => simp [parity, interchangerSrc, interchangerTgt, pathParity, add_comm]
  | gen u α =>
    exact (pathParity_tensorLeft d u _).trans ((h α).trans (pathParity_tensorLeft d u _).symm)

/-- A composite of generating 2-morphisms as a 2-morphism of the skeletal 2-category. -/
def cell {a b : List P.gen₀} {f g : P.Hom₁ a b} (η : Cell₂ P f g) :
    @Quiver.Hom (Pt.pt ⟶ Pt.pt) _ (parity d f) (parity d g) :=
  ⟨label d c e η, parity_eq d h η⟩

/-- 2-morphisms of the skeletal 2-category between equal 1-morphisms are equal when their labels
are. -/
theorem cell_heq {a b : Pt} {f g f' g' : a ⟶ b} {x : f ⟶ g} {y : f' ⟶ g'} (hf : f = f')
    (hg : g = g') (hl : x.lbl = y.lbl) : x ≍ y := by
  subst hf hg
  exact heq_of_eq (cell_ext hl)

/-- The inverse of a 2-morphism has the same label. -/
theorem lbl_inv {a b : Pt} {f g : a ⟶ b} (x : f ⟶ g) [IsIso x] : (inv x).lbl = x.lbl := by
  have hx : x.lbl + (inv x).lbl = 0 := by
    rw [← lbl_comp', IsIso.hom_inv_id, lbl_id']
  revert hx
  generalize x.lbl = l, (inv x).lbl = m
  revert l m
  decide

/-- The interchanger of two 1-morphisms has the product of their parities as its label. -/
theorem lbl_interchangor (f g : Pt.pt ⟶ Pt.pt) :
    (interchangor tensorAssociator f g).lbl = val f * val g := by
  rw [interchangor, lbl_comp', lbl_comp', lbl_eqToHom']
  revert f g
  show ∀ f g : ZMod 2, g * f + (0 + 0 * 0) = f * g
  decide

/-- Interchangers go to interchangers: the label of the interchanger of `f` and `g` is that of the
inverse of the interchanger of their parities. -/
theorem cell_interchanger (w : List P.gen₀) {a a' b b' : List P.gen₀} (f : P.gen₁ a a')
    (g : P.gen₁ b b') :
    cell d 1 e h (Cell₂.interchanger w f g) ≍
      tensorAssociator.tensor.map₂ (f := 𝟙 Pt.pt ×ₘ _) (g := 𝟙 Pt.pt ×ₘ _) (𝟙 (𝟙 Pt.pt) ×ₘ
        inv (interchangor tensorAssociator (A := Pt.pt) (A' := Pt.pt) (B := Pt.pt) (B' := Pt.pt)
          (pathParity d (.cons (u := []) (.id b) g (.nil (.id b'))))
          (pathParity d (.cons (u := []) (.id a) f (.nil (.id a')))))) := by
  refine cell_heq ?_ ?_ ?_
  · show d g + (d f + 0) = 0 + (((d g + 0) + 0) + (0 + (d f + 0)))
    ring
  · show d f + (d g + 0) = 0 + ((0 + (d f + 0)) + ((d g + 0) + 0))
    ring
  · show 1 * (d f * d g) = 0 + (inv (interchangor tensorAssociator _ _)).lbl
    rw [lbl_inv, lbl_interchangor]
    show 1 * (d f * d g) = 0 + (d g + 0) * (d f + 0)
    ring

/-- One generating 1-morphism from the unit object to itself and no other generator. -/
def loop : QuasistrictComputad₃.{0} where
  toComputad₂ := {
    gen₀ := PEmpty
    gen₁ _ _ := PUnit
    gen₂ _ _ := PEmpty }
  rel _ _ := False

/-- The generating 1-morphism of `loop`. -/
def loopGen : loop.toComputad₂.gen₁ [] [] := ⟨⟩

end ComplementaryLemmas.ParityModel
