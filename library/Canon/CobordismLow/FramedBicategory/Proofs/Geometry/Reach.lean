import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcsIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Decomposition
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Structural
import Canon.CobordismLow.Framed.TensorFunctor
import Canon.Lemmas.CobordismLow.Companions.Relabel

/-!
# Framed bordisms out of nothing are values of sentences

A class of framed bordisms between the sums of standard points named by words which is closed
under isomorphism, composition and disjoint union and holds the identities, the arcs over the
structural bijections and their inverses, the turned coevaluations and the evaluation holds every
framed bordism out of the empty object. The values of the sentences of a model of the free fully
dual pair form such a class.

## Main definitions

* `CobordismLow.FramedBordism.IsReachClass`: the closure conditions.

## Main results

* `CobordismLow.FramedBordism.IsReachClass.all_out_of_empty`: every bordism out of nothing.
-/

open CategoryTheory Bicategory Canon SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow

namespace FramedBordism

open FramedPoints

/-- Conditions on a class of framed bordisms between the sums of standard points named by words.
The structural bijections are given by their values on tagged points. -/
structure IsReachClass
    (R : ∀ {a b : Word Point}, FramedBordism (wordPoints a) (wordPoints b) → Prop) : Prop where
  iso : ∀ {a b} {M N : FramedBordism (wordPoints a) (wordPoints b)},
    Nonempty (M ≅ N) → R M → R N
  comp : ∀ {a b c} {M : FramedBordism (wordPoints a) (wordPoints b)}
    {N : FramedBordism (wordPoints b) (wordPoints c)}, R M → R N → R (M.comp N)
  disjUnion : ∀ {a b a' b'} {M : FramedBordism (wordPoints a) (wordPoints a')}
    {N : FramedBordism (wordPoints b) (wordPoints b')}, R M → R N →
      R (a := .tensor a b) (b := .tensor a' b') (M.disjUnion N)
  id : ∀ a, R (FramedBordism.id (wordPoints a))
  associator : ∀ a b c (e : (wordPoints (.tensor (.tensor a b) c)).Bijection
      (wordPoints (.tensor a (.tensor b c)))),
    (∀ u ∈ (wordPoints a).carrier, e.toFun (pointTag 0 (pointTag 0 u)) = pointTag 0 u) →
    (∀ u ∈ (wordPoints b).carrier,
      e.toFun (pointTag 0 (pointTag 1 u)) = pointTag 1 (pointTag 0 u)) →
    (∀ u ∈ (wordPoints c).carrier, e.toFun (pointTag 1 u) = pointTag 1 (pointTag 1 u)) →
      R (arcs e) ∧ R (arcs e.symm)
  leftUnitor : ∀ a (e : (wordPoints (.tensor .unit a)).Bijection (wordPoints a)),
    (∀ u ∈ (wordPoints a).carrier, e.toFun (pointTag 1 u) = u) → R (arcs e) ∧ R (arcs e.symm)
  rightUnitor : ∀ a (e : (wordPoints a).Bijection (wordPoints (.tensor a .unit))),
    (∀ u ∈ (wordPoints a).carrier, e.toFun u = pointTag 0 u) → R (arcs e) ∧ R (arcs e.symm)
  braiding : ∀ a b (e : (wordPoints (.tensor a b)).Bijection (wordPoints (.tensor b a))),
    (∀ u ∈ (wordPoints a).carrier, e.toFun (pointTag 0 u) = pointTag 1 u) →
    (∀ u ∈ (wordPoints b).carrier, e.toFun (pointTag 1 u) = pointTag 0 u) →
      R (arcs e) ∧ R (arcs e.symm)
  state : ∀ n : ℤ, R (a := .unit) (b := .tensor (.of .plus) (.of .minus)) (FramedModel.stateTurn n)
  evaluation : R (a := .tensor (.of .plus) (.of .minus)) (b := .unit) FramedModel.ev

/-- The sum of standard points named by a word has standard bases. -/
theorem isStandard_wordPoints : ∀ w : Word Point, (wordPoints w).IsStandard
  | .unit => fun x hx ↦ absurd hx (Finset.notMem_empty x)
  | .of p => fun x hx ↦ ⟨p, by
    obtain ⟨hc, hf⟩ := standardPoint_spec p
    have hx' : x ∈ ({0} : Finset Ambient) := hc ▸ hx
    rw [Finset.mem_singleton.1 hx']
    exact hf⟩
  | .tensor a b => fun x hx ↦ by
    rcases mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨p, hp⟩ := isStandard_wordPoints a u hu
      exact ⟨p, (frame_disjUnion_pointTag_zero u).trans hp⟩
    · obtain ⟨p, hp⟩ := isStandard_wordPoints b u hu
      exact ⟨p, (frame_disjUnion_pointTag_one u).trans hp⟩

namespace IsReachClass

variable {R : ∀ {a b : Word Point}, FramedBordism (wordPoints a) (wordPoints b) → Prop}
  (hR : IsReachClass @R)

include hR in
/-- The bijections over which the arcs, in both senses, are in the class form a structural
class. -/
theorem isStructuralClass :
    IsStructuralClass fun {_ _} e ↦ R (arcs e) ∧ R (arcs e.symm) where
  refl a :=
    ⟨hR.iso ((nonempty_arcs_refl_iso_id _).map Iso.symm) (hR.id a),
      hR.iso ((nonempty_arcs_refl_iso_id _).map Iso.symm) (hR.id a)⟩
  trans := fun {a b c e e'} h h' ↦ ⟨hR.iso (nonempty_arcs_comp_arcs_iso e e') (hR.comp h.1 h'.1),
    by
      rw [show (e.trans e').symm = e'.symm.trans e.symm from Bijection.ext fun _ ↦ rfl]
      exact hR.iso (nonempty_arcs_comp_arcs_iso _ _) (hR.comp h'.2 h.2)⟩
  symm := fun {a b e} h ↦ ⟨h.2, by
    rw [show e.symm.symm = e from Bijection.ext fun _ ↦ rfl]
    exact h.1⟩
  disjUnion := fun {a b a' b' e e'} h h' ↦
    ⟨hR.iso (nonempty_arcs_disjUnion_arcs_iso e e') (hR.disjUnion h.1 h'.1), by
      erw [Bijection.disjUnion_symm]
      exact hR.iso (nonempty_arcs_disjUnion_arcs_iso e.symm e'.symm) (hR.disjUnion h.2 h'.2)⟩
  associator := hR.associator
  leftUnitor := hR.leftUnitor
  rightUnitor := hR.rightUnitor
  braiding := hR.braiding

include hR in
/-- The arcs over any bijection between sums of standard points are in the class. -/
theorem arcs_mem {a b : Word Point} (e : (wordPoints a).Bijection (wordPoints b)) : R (arcs e) :=
  (hR.isStructuralClass.all e).1

include hR in
/-- Every framed bordism from the empty object to a sum of standard points is in the class. -/
theorem all_out_of_empty {w : Word Point}
    (M : FramedBordism (wordPoints .unit) (wordPoints w)) : R M := by
  have hirefl : ∀ {Y : FramedPoints} (N : FramedPoints.empty ⟶ Y),
      Nonempty (N ≫ (arcs (Bijection.refl Y) : Y ⟶ Y) ≅ N) := fun N ↦ by
    obtain ⟨i⟩ := nonempty_arcs_refl_iso_id _
    exact ⟨whiskerLeftIso N i ≪≫ ρ_ N⟩
  let P : ∀ {Y : FramedPoints}, FramedBordism FramedPoints.empty Y → Prop := fun {Y} N ↦
    ∀ (v : Word Point) (e : Y.Bijection (wordPoints v)), R (a := .unit) (N.comp (arcs e))
  suffices P M from hR.iso (hirefl M) (this w (.refl _))
  refine induction_out_of_empty P ?_ ?_ ?_ ?_ ?_ ?_ (isStandard_wordPoints w) M
  · rintro Y N N' ⟨i⟩ hN v e
    exact hR.iso ⟨whiskerRightIso (B := FramedPoints) i (arcs e : Y ⟶ wordPoints v)⟩ (hN v e)
  · intro Y Z N e₀ hN v e
    obtain ⟨i⟩ := nonempty_arcs_comp_arcs_iso e₀ e
    let f : FramedPoints.empty ⟶ Y := N
    let a₀ : Y ⟶ Z := arcs e₀
    let a₁ : Z ⟶ wordPoints v := arcs e
    let a₂ : Y ⟶ wordPoints v := arcs (e₀.trans e)
    let k : f ≫ a₂ ≅ (f ≫ a₀) ≫ a₁ :=
      whiskerLeftIso f (i.symm : a₂ ≅ a₀ ≫ a₁) ≪≫ (α_ f a₀ a₁).symm
    exact hR.iso ⟨k⟩ (hN v (e₀.trans e))
  · exact fun n v e ↦ hR.comp (hR.state n) (hR.arcs_mem (a := .tensor (.of .plus) (.of .minus)) e)
  · exact fun n v e ↦ hR.comp (hR.comp (hR.state n) hR.evaluation) (hR.arcs_mem (a := .unit) e)
  · exact fun v e ↦ hR.comp (hR.id .unit) (hR.arcs_mem (a := .unit) e)
  · intro Y₁ Y₂ M₁ M₂ e₀ hY₁ hY₂ h₁ h₂ v e
    obtain ⟨w₁, ⟨d₁⟩⟩ := exists_word_bijection Y₁ hY₁
    obtain ⟨w₂, ⟨d₂⟩⟩ := exists_word_bijection Y₂ hY₂
    let f₁ : FramedPoints.empty ⟶ Y₁ := M₁
    let f₂ : FramedPoints.empty ⟶ Y₂ := M₂
    let a₁ : Y₁ ⟶ wordPoints w₁ := arcs d₁.symm
    let a₂ : Y₂ ⟶ wordPoints w₂ := arcs d₂.symm
    let f₀ : FramedPoints.empty ⟶ FramedPoints.empty.disjUnion FramedPoints.empty := arcs e₀
    let g : (wordPoints w₁).disjUnion (wordPoints w₂) ⟶ wordPoints v :=
      arcs ((d₁.disjUnion d₂).trans e)
    have hmem : R (a := .unit) (b := v)
        (f₀ ≫ FramedPoints.sumHom (f₁ ≫ a₁) (f₂ ≫ a₂) ≫ g : FramedPoints.empty ⟶ wordPoints v) :=
      hR.comp (b := .tensor .unit .unit)
        (hR.arcs_mem (a := .unit) (b := .tensor .unit .unit) e₀)
        (hR.comp (b := .tensor w₁ w₂) (hR.disjUnion (h₁ w₁ d₁.symm) (h₂ w₂ d₂.symm))
          (hR.arcs_mem (a := .tensor w₁ w₂) ((d₁.disjUnion d₂).trans e)))
    obtain ⟨i⟩ := nonempty_arcs_disjUnion_arcs_iso d₁.symm d₂.symm
    obtain ⟨j⟩ := nonempty_arcs_comp_arcs_iso (d₁.symm.disjUnion d₂.symm)
      ((d₁.disjUnion d₂).trans e)
    have he : (d₁.symm.disjUnion d₂.symm).trans ((d₁.disjUnion d₂).trans e) = e := by
      rw [← Bijection.trans_assoc, Bijection.disjUnion_trans,
        show d₁.symm.trans d₁ = Bijection.refl Y₁ from
          Bijection.ext fun x ↦ d₁.toEquiv.apply_symm_apply x,
        show d₂.symm.trans d₂ = Bijection.refl Y₂ from
          Bijection.ext fun x ↦ d₂.toEquiv.apply_symm_apply x,
        Bijection.disjUnion_refl, Bijection.refl_trans]
    let a : Y₁.disjUnion Y₂ ⟶ wordPoints v := arcs e
    let a₁₂ : Y₁.disjUnion Y₂ ⟶ (wordPoints w₁).disjUnion (wordPoints w₂) :=
      arcs (d₁.symm.disjUnion d₂.symm)
    let i' : FramedPoints.sumHom a₁ a₂ ≅ a₁₂ := i
    let j' : a₁₂ ≫ g ≅ a := j ≪≫ eqToIso (congrArg arcs he)
    let k : f₀ ≫ FramedPoints.sumHom (f₁ ≫ a₁) (f₂ ≫ a₂) ≫ g ≅
        (f₀ ≫ FramedPoints.sumHom f₁ f₂) ≫ a :=
      whiskerLeftIso f₀ (whiskerRightIso (FramedPoints.compDisjUnionIso f₁ f₂ a₁ a₂ ≪≫
          whiskerLeftIso (FramedPoints.sumHom f₁ f₂) i') g ≪≫
        α_ _ a₁₂ g ≪≫ whiskerLeftIso (FramedPoints.sumHom f₁ f₂) j') ≪≫ (α_ _ _ a).symm
    exact hR.iso ⟨k⟩ hmem

end IsReachClass

end FramedBordism

end CobordismLow
