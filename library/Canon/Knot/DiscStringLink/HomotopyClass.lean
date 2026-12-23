/-
The link-homotopy classes of string links over the disc, after Habegger and Lin.
-/
import Canon.Knot.DiscStringLink
import Canon.Lemmas.FurtherTheory.StringLinkInsertion
import Canon.Lemmas.Knot.DiscStringLink.LinkHomotopy

/-!
# The monoid of link-homotopy classes of string links

## Main definitions

* `DiscStringLink.HomotopyClass p`: the classes, Habegger and Lin's `H(n)`, with the product
  induced by stacking.
* `DiscStringLink.eraseHom f`: keeping the strings picked out by `f`, on the monoids `L_n` of
  isotopy classes.
* `DiscStringLink.HomotopyClass.sublinkHom f`: the homomorphism that it induces on `H(n)`.

## Main results

* `DiscStringLink.exists_eraseHom_section`: erasing one strand has a section.
-/

noncomputable section

namespace DiscStringLink

variable {n m : ℕ} {p : Fin n ↪ openDisc}

/-- Link homotopy as an equivalence relation on the string links over `p`. -/
def setoid (p : Fin n ↪ openDisc) : Setoid (DiscStringLink p) where
  r γ γ' := LinkHomotopic (centres p) γ.curve γ'.curve
  iseqv := ⟨linkHomotopic_refl, LinkHomotopic.symm, LinkHomotopic.trans⟩

/-- Isotopic string links are related. -/
theorem setoid_of_isotopic {γ γ' : DiscStringLink p}
    (h : Clasper.VerticalStringLink.Isotopic γ γ') : setoid p γ γ' :=
  linkHomotopic_of_isotopic h

/-- Stacking respects the relation. -/
theorem setoid_stack {γ γ' δ δ' : DiscStringLink p} (h : setoid p γ γ') (h' : setoid p δ δ') :
    setoid p (γ.stack δ) (γ'.stack δ') :=
  linkHomotopic_stack h h'

/-- Deleting strings respects the relation. -/
theorem setoid_sublink (f : Fin m ↪ Fin n) {γ γ' : DiscStringLink p} (h : setoid p γ γ') :
    setoid (f.trans p) (γ.sublink f) (γ'.sublink f) :=
  linkHomotopic_sublink f h

/-- The set `H(n)` of the link-homotopy classes of the string links over the points `p`.  With
the product induced by stacking, the first factor below, it is a monoid whose unit is the class
of the trivial string link; that it is a group is Habegger and Lin's theorem.

See more: Habegger–Lin 1990, Definition 1.2
See more: cdm-vassiliev-book p.378
Convention: representatives are vertical near both ends, so that stacking needs no smoothing; every string link is isotopic to such a one. In the product `a * b` the factor `a` lies below `b`. -/
def HomotopyClass (p : Fin n ↪ openDisc) : Type := Quotient (setoid p)

namespace HomotopyClass

/-- The link-homotopy class of a string link.

See more: Habegger–Lin 1990, Definition 1.2
-/
def mk (γ : DiscStringLink p) : HomotopyClass p := Quotient.mk _ γ

theorem mk_eq_mk_iff {γ γ' : DiscStringLink p} :
    mk γ = mk γ' ↔ LinkHomotopic (centres p) γ.curve γ'.curve :=
  Quotient.eq (r := setoid p)

theorem exists_mk_eq (a : HomotopyClass p) : ∃ γ, mk γ = a := Quotient.exists_rep a

/-- Stacking induces a product on the classes, with the class of the trivial string link as
unit. -/
instance : Monoid (HomotopyClass p) where
  mul := Quotient.map₂ stack fun _ _ h _ _ h' => setoid_stack h h'
  one := mk (trivial p)
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with | h γ => ?_
    induction b using Quotient.inductionOn with | h γ' => ?_
    induction c using Quotient.inductionOn with | h γ'' => ?_
    exact Quotient.sound (setoid_of_isotopic
      (((Clasper.StringLinkClass.mk_eq_mk_iff).1 (mul_assoc
        (Clasper.StringLinkClass.mk γ) (Clasper.StringLinkClass.mk γ')
        (Clasper.StringLinkClass.mk γ'')))))
  one_mul a := by
    induction a using Quotient.inductionOn with | h γ => ?_
    exact Quotient.sound (setoid_of_isotopic
      ((Clasper.StringLinkClass.mk_eq_mk_iff).1 (one_mul (Clasper.StringLinkClass.mk γ))))
  mul_one a := by
    induction a using Quotient.inductionOn with | h γ => ?_
    exact Quotient.sound (setoid_of_isotopic
      ((Clasper.StringLinkClass.mk_eq_mk_iff).1 (mul_one (Clasper.StringLinkClass.mk γ))))

theorem mk_mul_mk (γ γ' : DiscStringLink p) : mk γ * mk γ' = mk (γ.stack γ') := rfl

theorem one_def : (1 : HomotopyClass p) = mk (trivial p) := rfl

end HomotopyClass

/-- Deleting strings commutes with stacking. -/
theorem sublink_stack (f : Fin m ↪ Fin n) (γ δ : DiscStringLink p) :
    (γ.stack δ).sublink f = (γ.sublink f).stack (δ.sublink f) :=
  Clasper.VerticalStringLink.ext (fun _ _ => rfl) fun _ _ => rfl

open Clasper.VerticalStringLink (Isotopic) in
/-- Deleting strings respects isotopy. -/
theorem isotopic_sublink (f : Fin m ↪ Fin n) {γ γ' : DiscStringLink p} (h : Isotopic γ γ') :
    Isotopic (γ.sublink f) (γ'.sublink f) := by
  obtain ⟨Γ, ⟨⟨ε, hε, hc⟩, hs, hh⟩, rfl, rfl⟩ := h
  exact ⟨fun s => sublink f (Γ s),
    ⟨⟨ε, hε, fun s i => hc s (f i)⟩, fun i => hs (f i), fun i => hh (f i)⟩, rfl, rfl⟩

/-- The points of the strands that stay when those picked out by `f` are kept: the `k`-th is
`p (f k)`. -/
abbrev keptPoints (f : Fin m ↪ Fin n) (p : Fin n ↪ openDisc) : Fin m ↪ openDisc := f.trans p

open Clasper (StringLinkClass) in
open scoped Manifold in
/-- The homomorphism `L_n → L_m` of the monoids of isotopy classes of string links over the disc
that erases strands: it keeps the strands picked out by the injection `f`, numbered by it.  For
`f = Fin.succAboveEmb i` it erases the `i`-th strand, `L_n → L_{n-1}`.

See more: cdm-vassiliev-book p.378
Convention: the strands that stay are numbered by the injection `f`, and their points are `f.trans p`. -/
def eraseHom (f : Fin m ↪ Fin n) :
    StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →*
      StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (keptPoints f p)) where
  toFun := Quot.lift
    (fun γ => StringLinkClass.mk (show DiscStringLink (keptPoints f p) from sublink _ γ))
    fun _ _ h => StringLinkClass.mk_eq_mk (isotopic_sublink _ h)
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨γ, rfl⟩ := StringLinkClass.exists_mk_eq a
    obtain ⟨δ, rfl⟩ := StringLinkClass.exists_mk_eq b
    exact congrArg StringLinkClass.mk (sublink_stack _ γ δ)

theorem eraseHom_mk (f : Fin m ↪ Fin n) (γ : DiscStringLink p) :
    eraseHom f (Clasper.StringLinkClass.mk γ) = Clasper.StringLinkClass.mk (γ.sublink f) := rfl

open Clasper (StringLinkClass) in
open scoped Manifold in
/-- Erasing one strand has a section `L_n → L_{n+1}`, a homomorphism of monoids whose values have
representatives with the inserted strand straight. -/
theorem exists_eraseHom_section (p : Fin (n + 1) ↪ openDisc) (i : Fin (n + 1)) :
    ∃ σ : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (i.succAboveEmb.trans p)) →*
        StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p),
      ∀ a, eraseHom i.succAboveEmb (σ a) = a ∧
        ∃ γ : DiscStringLink p, γ.IsStraight i ∧ StringLinkClass.mk γ = σ a := by
  obtain ⟨σ, hσ⟩ := FurtherTheory.exists_insertion p i
  refine ⟨σ, fun a => ?_⟩
  obtain ⟨γ, hγ, h, h'⟩ := hσ a
  exact ⟨(congrArg (eraseHom i.succAboveEmb) h.symm).trans h', γ, hγ, h⟩

open Clasper (StringLinkClass) in
open scoped Manifold in
/-- The quotient map from the monoid of isotopy classes onto the classes up to link homotopy. -/
def toHomotopyClass : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →* HomotopyClass p where
  toFun := Quot.lift HomotopyClass.mk fun _ _ h => Quotient.sound (setoid_of_isotopic h)
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨γ, rfl⟩ := StringLinkClass.exists_mk_eq a
    obtain ⟨δ, rfl⟩ := StringLinkClass.exists_mk_eq b
    rfl

namespace HomotopyClass

/-- The homomorphism `H(n) → H(m)` of the quotients by link homotopy that the strand erasing
`DiscStringLink.eraseHom f : L_n → L_m` induces: the class of a string link goes to the
link-homotopy class of its image in `L_m`.  For `f = Fin.succAboveEmb i` it is the deletion `δ_i`
of the `i`-th string.

See more: cdm-vassiliev-book p.378
See more: kotorii-mizusawa-implementation-habegger-lin p.2
Convention: on classes up to link homotopy, the quotient of the monoids `L_n` to which the strand erasing descends; the strings that stay are numbered by the injection `f`, and their points are `f.trans p`. -/
def sublinkHom (f : Fin m ↪ Fin n) : HomotopyClass p →* HomotopyClass (f.trans p) where
  toFun := Quotient.lift
    (fun γ => toHomotopyClass (eraseHom f (Clasper.StringLinkClass.mk γ)))
    fun _ _ h => Quotient.sound (setoid_sublink f h)
  map_one' := rfl
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h γ => ?_
    induction b using Quotient.inductionOn with | h γ' => ?_
    exact Quotient.sound ((setoid (f.trans p)).refl _)

theorem sublinkHom_mk (f : Fin m ↪ Fin n) (γ : DiscStringLink p) :
    sublinkHom f (mk γ) = mk (γ.sublink f) := rfl

end HomotopyClass

end DiscStringLink

end
