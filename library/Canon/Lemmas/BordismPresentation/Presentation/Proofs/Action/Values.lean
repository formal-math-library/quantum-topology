/-
The value of an action on the twists which are words in the twists of Humphries' curves.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Standard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.LiftedValue
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Homotopy
import Canon.Lyubashenko.Proofs.MappingClass.ClosedRelations
import Canon.Surface.Wajnryb.Proofs.Push.Complete

/-!
# Values of a lifting action

The twists about the sides of every handle and round the first handles are words in Humphries'
twists along the handles.  An action of the mapping class group of a closed connected value which
lifts every mapping cylinder takes one value only on each class of cylinders, so it takes a lift
of a mapping cylinder in its image to that lift.  Hence an action which has the values of the row
of tori on Humphries' curves has them on every twist of the row.

## Main results

* `BordismPresentation.mem_of_chainTwist_mem`: the members of a row are words in the chain.
* `BordismPresentation.mk_eq_of_class_eq`: one class of cylinders, one mapping class.
* `BordismPresentation.eq_of_isLift_of_mem_range`: the value on a lifted cylinder.
-/

open CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass

noncomputable section

universe w v u₁

namespace BordismPresentation

open Generation
open TwoBordism (Class)

section Words

variable {G : Type*} [Group G]

/-- The words for the curves round the first holes lie in a subgroup with the family. -/
theorem holesWord_mem {x : ℕ → G} {H : Subgroup G} {g : ℕ} (hx : ∀ i ≤ 2 * g, x i ∈ H) {j : ℕ}
    (hj : j ≤ g) : Surface.Wajnryb.holesWord x j ∈ H := by
  classical
  let y : ℕ → H := fun i => if h : x i ∈ H then ⟨x i, h⟩ else 1
  have e : Surface.Wajnryb.holesWord x j = H.subtype (Surface.Wajnryb.holesWord y j) := by
    rw [Surface.Wajnryb.map_holesWord]
    refine Surface.Wajnryb.holesWord_congr (g := g) (fun i hi => ?_) hj
    simp [y, hx i hi]
  rw [e]
  exact (Surface.Wajnryb.holesWord y j).2

/-- **The twists along the handles are words in the chain.** -/
theorem mem_of_chainTwist_mem {T : HandleData G} {g : ℕ} (h : T.IsHandleTwists g)
    {H : Subgroup G} (hH : ∀ i ≤ 2 * g, T.chainTwist i ∈ H) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ g) :
    T.b k ∈ H ∧ T.e k ∈ H ∧ T.d k ∈ H ∧ T.z k ∈ H := by
  have hb : ∀ {i}, 1 ≤ i → i ≤ g → T.b i ∈ H := fun {i} hi hi' => by
    rw [← HandleData.chainTwist_even (T := T) hi]
    exact hH _ (by omega)
  have ha : ∀ {i}, 1 ≤ i → i < g → T.a i ∈ H := fun {i} hi hi' => by
    rw [← HandleData.chainTwist_odd (T := T) hi]
    exact hH _ (by omega)
  have hd : T.d 1 ∈ H := hH 1 (by omega)
  have htb : ∀ m, m ≤ g → T.thereBack m ∈ H := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases m with _ | _ | m
      · exact one_mem H
      · exact mul_mem (mul_mem (hb le_rfl hm) (mul_mem hd hd)) (hb le_rfl hm)
      · exact mul_mem (mul_mem (hb (by omega) hm) (mul_mem (mul_mem (ha (by omega) (by omega))
          (ih (m + 1) (by omega) (by omega))) (ha (by omega) (by omega)))) (hb (by omega) hm)
  have he : T.e k ∈ H := h.holesWord_eq hk hk' ▸ holesWord_mem hH hk'
  obtain ⟨hswap, -, hsq, -⟩ := h.swap hk hk'
  have hdk : T.d k ∈ H := by
    rw [show T.d k = (T.thereBack k)⁻¹ * (T.thereBack k * T.d k)
      from (inv_mul_cancel_left _ _).symm, hswap]
    exact mul_mem (inv_mem (htb k hk')) (mul_mem he (htb k hk'))
  refine ⟨hb hk hk', he, hdk, hsq ▸ ?_⟩
  exact mul_mem (mul_mem (htb k hk') (mul_mem he hdk)) (mul_mem (htb k hk') (mul_mem he hdk))

end Words

section Lifts

/-- **One class of cylinders, one mapping class**, on a closed connected surface. -/
theorem mk_eq_of_class_eq {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
    {S : BordismB M N} {g : ℕ} (hS : Surface.IsOfType S.carrier g 0 0) {q q' : CollarDiffeo S S}
    (h : Class.ofDiffeo q = Class.ofDiffeo q') :
    (QuotientGroup.mk (toMember q) : Surface.Mod S.orientation (∅ : Set S.carrier)) =
      QuotientGroup.mk (toMember q') := by
  have e : Class.ofDiffeo (q.trans q'.symm) = Class.ofDiffeo (CollarDiffeo.refl S) := by
    rw [← Class.vcomp_ofDiffeo, h, Class.vcomp_ofDiffeo, q'.trans_symm]
  have h1 : (QuotientGroup.mk (toMember (q.trans q'.symm)) :
      Surface.Mod S.orientation (∅ : Set S.carrier)) = 1 := by
    refine mk_toMember_eq_one_of_homotopic hS ?_
    convert homotopic_of_class_eq e using 1
    rfl
  rw [toMember_trans, QuotientGroup.mk_mul, mk_toMember_symm] at h1
  exact (inv_mul_eq_one.1 h1).symm

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit}

/-- **The value on a lifted cylinder.**  A lift of a cylinder in the image of a lifting action is
its value there. -/
theorem eq_of_isLift_of_mem_range [IsEmpty (φ₀.word .unit).as.carrier]
    (hle : ∀ p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k,
      φ.paragraph p = φ.paragraph p' → φ₀.paragraph p = φ₀.paragraph p')
    (hsurj : Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
    {g : ℕ} (hS : Surface.IsOfType (valueBordism φ₀.obj φ₀.hom k).carrier g 0 0)
    {ρ : Surface.Mod (valueBordism φ₀.obj φ₀.hom k).orientation
      (∅ : Set (valueBordism φ₀.obj φ₀.hom k).carrier) →* Aut (φ.sentence k)}
    (hρ : ∀ q, IsLift φ₀ φ (ρ (QuotientGroup.mk (toMember q))) q) {z : Aut (φ.sentence k)}
    (hz : z ∈ ρ.range) {q} (hq : IsLift φ₀ φ z q) : ρ (QuotientGroup.mk (toMember q)) = z := by
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← toMember_ofMember f] at hq ⊢
  exact congrArg ρ (mk_eq_of_class_eq hS
    (((hρ (ofMember f)).isLifted hsurj).class_eq hle (hq.isLifted hsurj)).symm)

end Lifts

end BordismPresentation
