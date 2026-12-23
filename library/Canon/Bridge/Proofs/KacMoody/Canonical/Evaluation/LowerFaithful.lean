/-
Faithfulness of the values between words of lowering letters, up to bubbles.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Divisible
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowerFull
import Canon.Bridge.Proofs.KacMoody.Canonical.Injective.HalfInjective

/-!
# Faithfulness on words of lowering letters

Along a family of lowest weight modules whose last labels tend to infinity, only the 2-morphisms
divisible by bubbles of positive degree eventually have value zero between two words in the
letters `F`.

* `Canon.Stendhal.Components.appendBlack_eq_zero_of_evalHom_downLift`: bent arrows with value zero.
* `Canon.Stendhal.Components.eventually_mem_divisible_of_evalHom_eq_zero`: the statement along
  the family.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Filter
open scoped ModuleCat.Algebra TensorProduct

namespace Canon.Stendhal.Components

open TensorProductAlgebra (appendBlack appendRed)
open KacMoody (HalfHom halfDegree halfOther coreRel extendedRel)
open KacMoody.ActionBridge (Kills weightLift evalHom)
open KacMoody.Spanning (Fword downHom)
open Canon.TwoKacMoody.Tower.Grading (IsHomogeneous)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : _root_.KLR.IsParameterPolynomials C Q)
  {c : X → I → kˣ} [Fact (KacMoody.IsBubbleCompatible α h Q c)]

section Value

variable {μ : Fin 2 → I → ℕ} {ν₀ : I →₀ ℕ} {Λ : X} {hw : IsHighestWeight C μ α h Λ}
  (hkill : Kills (gradedLift (P := hQ.toOther) hw) Q c)
  (hkill' : Kills (weightLift (D := C)
    (isRepresentationOn_action (P := hQ.toOther) (lam := μ) hw).isWeighted) Q c)
  (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

include hkill' in
/-- A bent arrow of value zero appends zero to the images of the module in the component of its
weight. -/
theorem appendBlack_eq_zero_of_evalHom_downLift {a b : KacMoody.U k α h Q c}
    (M : (gradedLift (P := hQ.toOther) hw).Modules a.as)
    (ha : generalWeight α Λ (contentBlock ν₀) = a.as) (f g : a ⟶ b) {u v : List I}
    (hf : f.1 = Fword u) (hg : g.1 = Fword v) {ν : Multiset I} {β : I →₀ ℕ}
    (hν : Finsupp.toMultiset β = ν) (hv : (v.reverse : Multiset I) = ν)
    (φ : M.module →+ TensorProductAlgebra hQ.toOther μ ν₀)
    (hφ : ∀ (b : Components hQ.toOther μ) (m : M.module), φ (b • m) = b ν₀ * φ m) (m : M.module)
    {t : HalfHom Q v.reverse u.reverse}
    (h0 : evalHom hkill M f.1 g.1 (KacMoody.U.downLift hQ0 hQs f g hf hg t) = 0) :
    appendBlack hQ.toOther μ ν₀ β
      (φ m ⊗ₜ halfOther hν hQ v.reverse u.reverse t) = 0 := by
  refine appendBlack_halfOther_eq_zero hν hQ hw hkill' hQ0 hQs M.isGraded.inWeight ha hv t ?_ φ hφ m
  refine (evalHom_toWeightObj (P := hQ.toOther) hkill hkill' M _ _ _).trans ?_
  suffices key : ∀ (p q : List (KacMoody.Letter I))
      (hp : [] ++ (Fword u.reverse).reverse ++ [] = p)
      (hq : [] ++ (Fword v.reverse).reverse ++ [] = q),
      evalHom hkill M p q (Hom₂.whisker [] [] (wordAct_nil a.as) hp hq
        (downHom (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
          hQ0 hQs a.as v.reverse u.reverse t)) = 0 →
      evalHom hkill M _ _
        (downHom (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
          hQ0 hQs a.as v.reverse u.reverse t) = 0 from
    key f.1 g.1 (KacMoody.U.downLift_word hf) (KacMoody.U.downLift_word hg) h0
  intro p q hp hq he
  obtain rfl : (Fword u.reverse).reverse = p := by simpa using hp
  obtain rfl : (Fword v.reverse).reverse = q := by simpa using hq
  exact (evalHom_whisker_nil hQ hkill _ hp hq _).symm.trans he

end Value

variable {κ : Type*} {l : Filter κ} {μ : κ → Fin 2 → I → ℕ} {ν₀ : κ → I →₀ ℕ} {Λ : κ → X}
  {hw : ∀ m, IsHighestWeight C (μ m) α h (Λ m)}
  (hkill : ∀ m, Kills (gradedLift (P := hQ.toOther) (hw m)) Q c)
  (hkill' : ∀ m, Kills (weightLift (D := C)
    (isRepresentationOn_action (P := hQ.toOther) (lam := μ m) (hw m)).isWeighted) Q c)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQh : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

include hkill' hQs in
/-- **Faithfulness on words of lowering letters.** Along modules free on the images of
idempotents behind a red strand, without endomorphisms of a degree other than zero and with
labels of the red strand tending to infinity, eventually only the 2-morphisms divisible by
bubbles of positive degree have value zero between two words in the letters `F`. -/
theorem eventually_mem_divisible_of_evalHom_eq_zero
    (hμ : ∀ N, ∀ᶠ m in l, ∀ i, N ≤ μ m 1 i) {a : X}
    (ha : ∀ m, generalWeight α (Λ m) (contentBlock (ν₀ m)) = a)
    (ε : ∀ m, TensorProductAlgebra hQ.toOther (Fin.init (μ m)) (ν₀ m))
    (hε : ∀ m, IsIdempotentElem (ε m))
    (hne : ∀ m, appendRed hQ.toOther (ν₀ m) (μ m) (ε m) ≠ 0)
    (M : ∀ m, (gradedLift (P := hQ.toOther) (hw m)).Modules a) (m₀ : ∀ m, (M m).module)
    (hfree : ∀ m, IsFreeOn (toWeightObj (M m))
      (Pi.single (ν₀ m) (appendRed hQ.toOther (ν₀ m) (μ m) (ε m))) (m₀ m))
    (hend : ∀ m, ∀ n : ℤ, n ≠ 0 → ∀ φ : (M m).module ⟶ (M m).module,
      IsHomogeneous (M m).grade (M m).grade n φ → φ = 0)
    {b : X} (f g : KacMoody.U.obj k α h Q c a ⟶ KacMoody.U.obj k α h Q c b) (n : ℤ)
    (hf : ∀ x ∈ f.1, x.1 = -1) (hg : ∀ x ∈ g.1, x.1 = -1) :
    letI := KacMoody.U.grading k α h Q c C hα hQ0 hQh
    ∀ᶠ m in l, ∀ x ∈ KacMoody.U.degreeSubmodule C hα hQ0 hQh f g n,
      evalHom (hkill m) (M m) f.1 g.1 x = 0 → x ∈ Grading.divisible f g 1 n := by
  let _ := KacMoody.U.grading k α h Q c C hα hQ0 hQh
  have : Fact (KacMoody.IsBubbleCompatible α h hQ.toOther.Q c) :=
    ⟨(Fact.out : KacMoody.IsBubbleCompatible α h Q c)⟩
  obtain ⟨u, hu⟩ := KacMoody.Spanning.exists_eq_Fword hf
  obtain ⟨v, hv⟩ := KacMoody.Spanning.exists_eq_Fword hg
  obtain ⟨N, hN⟩ := KacMoody.exists_appendBlack_halfOther_injective
    (Multiset.toFinsupp_toMultiset (v.reverse : Multiset I)) hQ n
  refine (hμ N).mono fun m hm x hx h0 => ?_
  obtain ⟨t, ht, hdiv⟩ := KacMoody.U.exists_sub_downLift_mem_divisible C hα hQ0 hQh hQs
    (fun i j hij => hQ.isUnit_coeff i j hij) f g hu hv n x hx
  have h1 := evalHom_eq_zero_of_mem_divisible (P := hQ.toOther) (hkill m) hQ0 hQh (M m) (hend m)
    f g hdiv
  replace h1 : evalHom (hkill m) (M m) f.1 g.1
      (KacMoody.U.downLift hQ0 hQs f g hu hv t) = 0 :=
    (sub_eq_zero.1 ((map_sub (evalHom (hkill m) (M m) f.1 g.1) _ _).symm.trans h1)).symm.trans h0
  obtain ⟨φ, hφg, hφ⟩ := (hfree m).exists_addMonoidHom (ha m)
    (z := appendRed hQ.toOther (ν₀ m) (μ m) (ε m))
    (by rw [Pi.single_eq_same]; exact ((hε m).map _).eq)
  have ht0 : t = 0 := by
    refine hN (μ m) (fun i _ => hm i) (ε m) (hne m) rfl t ht ?_
    rw [← hφg]
    exact appendBlack_eq_zero_of_evalHom_downLift hQ (a := KacMoody.U.obj k α h Q c a)
      (b := KacMoody.U.obj k α h Q c b) (hkill m) (hkill' m) hQ0 hQs (M m) (ha m) f g
      hu hv (Multiset.toFinsupp_toMultiset _) rfl φ hφ (m₀ m) h1
  simpa [ht0] using hdiv

end Canon.Stendhal.Components

end
