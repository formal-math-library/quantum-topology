/-
Fullness and faithfulness of the values at graded modules, reduced to words in the letters `F`.
-/
import Canon.Bridge.Proofs.KacMoody.GradedLinearRepresentation
import Canon.Lemmas.KacMoody.Canonical.HomCategory
import Canon.Lemmas.KacMoody.Canonical.SortEvaluation

/-!
# Values at graded modules, reduced to words in the letters `F`

Let the 2-morphisms of `U` act on graded modules. If at a module of weight `a` every homogeneous
map between the images of two words in the letters `F` is the value of a 2-morphism of the same
degree, this holds for all words. If along a filter of modules of weight `a` only the
2-morphisms divisible by bubbles of positive degree have value zero between such words, this
holds for all words.

* `KacMoody.ActionBridge.exists_evalHom_eq_of_lowering`: fullness.
* `KacMoody.ActionBridge.eventually_mem_divisible_evalHom_of_lowering`: faithfulness up to
  bubbles.
-/

noncomputable section

open CategoryTheory Bicategory Filter
open scoped ModuleCat.Algebra

namespace KacMoody.ActionBridge

open PresentedBicategory RouquierBridge
open Canon.TwoKacMoody (Action)
open Canon.TwoKacMoody.Tower.Grading (IsHomogeneous)

universe u v w v'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

section Full

variable {B : Type v'} [Ring B] [Algebra k B] {A : Action k (ModuleCat.{v'} B) I}
  {S : (model A h).GradedLift (act α) (Gen.reg (invReg h)) (Gen.deg C h (invDeg C h))}
  (hkill : Kills S Q c) (hnat : IsNaturalOn S) {a : X} (M : S.Modules a)

include hnat in
/-- If every homogeneous map between the images of two words in the letters `F` is a value of
the same degree, this holds for all words. -/
theorem exists_evalHom_eq_of_lowering
    (hF : ∀ {b : X} (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ),
      (∀ x ∈ f.1, x.1 = -1) → (∀ x ∈ g.1, x.1 = -1) →
      ∀ φ : wordObj (model A h).map f.1 M.module ⟶ wordObj (model A h).map g.1 M.module,
        IsHomogeneous (S.pieces f.1 a M.grade) (S.pieces g.1 a M.grade) n φ →
          ∃ x ∈ U.degreeSubmodule C hα hQ0 hQ f g n, evalHom hkill M f.1 g.1 x = φ)
    {b : X} (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ)
    (φ : wordObj (model A h).map f.1 M.module ⟶ wordObj (model A h).map g.1 M.module)
    (hφ : IsHomogeneous (S.pieces f.1 a M.grade) (S.pieces g.1 a M.grade) n φ) :
    ∃ x ∈ U.degreeSubmodule C hα hQ0 hQ f g n, evalHom hkill M f.1 g.1 x = φ := by
  let := U.grading k α h Q c C hα hQ0 hQ
  have key := U.surjective_app_of_lowering C hα hQ0 hQ (gradedRepresentation hkill hnat hα hQ0 hQ)
    M (fun {b'} f' g' hf' hg' => by
      intro z
      obtain ⟨x, hx, he⟩ := hF (b := b'.as.as) f'.1 g'.1 (f'.2 - g'.2) hf' hg' z.hom
        (fun d m hm => by
          have h1 := z.isHomogeneous (d + f'.2) m (by
            show m ∈ S.pieces f'.1.1 a M.grade (d + f'.2 - f'.2)
            rwa [add_sub_cancel_right])
          change _ ∈ S.pieces g'.1.1 a M.grade (d + f'.2 + 0 - g'.2) at h1
          rwa [show d + f'.2 + 0 - g'.2 = d + (f'.2 - g'.2) by ring] at h1)
      exact ⟨⟨x, hx⟩, FunctorModel.GradedLift.Modules.hom_ext he⟩)
    (Shifted.Hom.mk f n : (Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b))
    (Shifted.Hom.mk g 0)
  let z : (S.wordFunctor f.1 f.2 n).obj M ⟶ (S.wordFunctor g.1 g.2 0).obj M :=
    ⟨φ, fun d m hm => by
      have h1 := hφ (d - n) m hm
      show _ ∈ S.pieces g.1 a M.grade (d + 0 - 0)
      rwa [show d + 0 - 0 = d - n + n by ring]⟩
  obtain ⟨η, hη⟩ := key z
  refine ⟨η.1, Grading.mem_of_eq (sub_zero n) η.2, ?_⟩
  exact congrArg FunctorModel.GradedLift.Modules.Hom.hom hη

end Full

section Faithful

variable {κ : Type*} {l : Filter κ} {B : κ → Type v'} [∀ m, Ring (B m)] [∀ m, Algebra k (B m)]
  {A : ∀ m, Action k (ModuleCat.{v'} (B m)) I}
  {S : ∀ m, (model (A m) h).GradedLift (act α) (Gen.reg (invReg h))
    (Gen.deg C h (invDeg C h))}
  (hkill : ∀ m, Kills (S m) Q c) (hnat : ∀ m, IsNaturalOn (S m)) {a : X}
  (M : ∀ m, (S m).Modules a)

include hnat in
/-- If, eventually, only the 2-morphisms divisible by bubbles of positive degree vanish between
words in the letters `F`, this holds for all words. -/
theorem eventually_mem_divisible_evalHom_of_lowering
    (hF : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ {b : X} (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ),
      (∀ x ∈ f.1, x.1 = -1) → (∀ x ∈ g.1, x.1 = -1) →
      ∀ᶠ m in l, ∀ x ∈ U.degreeSubmodule C hα hQ0 hQ f g n,
        evalHom (hkill m) (M m) f.1 g.1 x = 0 → x ∈ Grading.divisible f g 1 n)
    {b : X} (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ᶠ m in l, ∀ x ∈ U.degreeSubmodule C hα hQ0 hQ f g n,
      evalHom (hkill m) (M m) f.1 g.1 x = 0 → x ∈ Grading.divisible f g 1 n := by
  let := U.grading k α h Q c C hα hQ0 hQ
  have key := U.eventually_mem_divisible_of_lowering C hα hQ0 hQ l
    (fun m => gradedRepresentation (hkill m) (hnat m) hα hQ0 hQ) M
    (fun {b'} f' g' hf' hg' => (hF (b := b'.as.as) f'.1 g'.1 (f'.2 - g'.2) hf' hg').mono
      fun m hm η hη => hm η.1 η.2 (congrArg FunctorModel.GradedLift.Modules.Hom.hom hη))
    (Shifted.Hom.mk f n : (Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b))
    (Shifted.Hom.mk g 0)
  refine key.mono fun m hm x hx hx0 => ?_
  have h1 := hm ⟨x, Grading.mem_of_eq (sub_zero n).symm hx⟩
    (FunctorModel.GradedLift.Modules.hom_ext hx0)
  simpa using h1

end Faithful

end KacMoody.ActionBridge

end
