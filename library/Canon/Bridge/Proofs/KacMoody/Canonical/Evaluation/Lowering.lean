/-
Generators of the images of a module under words of lowering letters.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.WeightLift
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Words
import Canon.Bridge.Proofs.KacMoody.GradedAdjunction
import Canon.Lemmas.KacMoody.Spanning.Defs

/-!
# Words of lowering letters

If a module with a weight is free on an element fixed by an idempotent, its image under a word of
lowering letters is free on the element that the units of the second duality give, fixed by the
idempotent with the strands of the reversed word added.

* `Canon.Stendhal.Components.IsFreeOn`: free on an element fixed by an idempotent.
* `Canon.Stendhal.Components.lowerGen`: the element in the image.
* `Canon.Stendhal.Components.IsFreeOn.lowerGen`: it is free.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody (Letter Gen act upWord invReg invDeg leftReg leftDom leftCod coreRel extendedRel)
open KacMoody.ActionBridge (model weightLift isNaturalOn_weightLift evalHom weightHom)
open KacMoody.Spanning (Fword)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X} {hw : IsHighestWeight C lam α h Λ}
  {c : X → I → kˣ}

/-- The modules of a weight, with a single piece. -/
abbrev WeightModules (hw : IsHighestWeight C lam α h Λ) (P : KLRParameters C.toOther k) (x : X) :=
  (weightLift (D := C) (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted).Modules x

/-- The module is free on `g` among the modules of its weight, the idempotent `e` fixing it. -/
structure IsFreeOn {x : X} (N : WeightModules hw P x) (e : Components P lam) (g : N.module) :
    Prop where
  fixed : e • g = g
  ext : ∀ {L : WeightModules hw P x} (f f' : N.module ⟶ L.module), f.hom g = f'.hom g → f = f'
  exists_hom : ∀ {L : WeightModules hw P x} (n : L.module), e • n = n →
    ∃ f : N.module ⟶ L.module, f.hom g = n

variable (hkill : KacMoody.ActionBridge.Kills
  (weightLift (D := C) (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted) P.Q c)

/-- The image of a module under a word. -/
abbrev wordModule {x : X} (w : List (Letter I)) (N : WeightModules hw P x) :
    WeightModules hw P (wordAct (act α) w x) :=
  ((weightLift (D := C) (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted).wordFunctor
    w rfl 0).obj N

/-- The element that the unit of the second duality gives. -/
def lowerStep (i : I) {x : X} (N : WeightModules hw P x) (g : N.module) :
    (wordObj (model (action P lam) h).map [((-1 : ℤˣ), i)] N.module : ModuleCat _) :=
  upVal P lam h _ [i] ((evalHom hkill N [] [((1 : ℤˣ), i), (-1, i)]
    (KacMoody.ActionBridge.lowerUnitClass i x)).hom g)

/-- A module at a word and one at two words that concatenate to it. -/
theorem wordObj_reverse_cons (j : I) (x : List I) (M : ModuleCat.{max u v} (Components P lam)) :
    wordObj (model (action P lam) h).map (Fword x).reverse
        (wordObj (model (action P lam) h).map [((-1 : ℤˣ), j)] M) =
      wordObj (model (action P lam) h).map (Fword (j :: x)).reverse M := by
  rw [KacMoody.Spanning.Fword_cons, List.reverse_cons, FunctorModel.wordObj_append]

/-- The element in the image under the reversed word of lowering letters. -/
def lowerGen : ∀ (w : List I) {x : X} (N : WeightModules hw P x), N.module →
    (wordObj (model (action P lam) h).map (Fword w).reverse N.module : ModuleCat _)
  | [], _, _, g => g
  | j :: w, _, N, g =>
    (eqToHom (wordObj_reverse_cons j w N.module)).hom
      (lowerGen w (wordModule [((-1 : ℤˣ), j)] N) (lowerStep hkill j N g))

/-- The element keeps the idempotent with the strands of the reversed word added. -/
theorem lowerStep_smul (i : I) {x : X} (N : WeightModules hw P x) (b : Components P lam)
    (g : N.module) :
    lowerStep hkill i N (b • g) = shift P lam i b • lowerStep hkill i N g := by
  exact (congrArg (upVal P lam h _ [i]) (map_smul _ b g)).trans (upVal_smul [i] b _)

/-- The element is natural in the module. -/
theorem lowerStep_map (i : I) {x : X} {N L : WeightModules hw P x} (f : N.module ⟶ L.module)
    (g : N.module) :
    ((model (action P lam) h).wordMap [((-1 : ℤˣ), i)] f).hom (lowerStep hkill i N g) =
      lowerStep hkill i L (f.hom g) := by
  have e := congrArg (fun φ => φ.hom g) (KacMoody.ActionBridge.evalHom_natural hkill
    (isNaturalOn_weightLift _) (weightHom _ f : N ⟶ L) (a := []) (b := [((1 : ℤˣ), i), (-1, i)])
    (KacMoody.ActionBridge.lowerUnitClass i x))
  exact (upVal_wordMap [i] _ _).symm.trans (congrArg _ e.symm)

/-- Freeness passes along a lowering letter. -/
theorem IsFreeOn.lowerStep {i : I} {x : X} {N : WeightModules hw P x} {e : Components P lam}
    {g : N.module} (hN : IsFreeOn N e g) :
    IsFreeOn (wordModule [((-1 : ℤˣ), i)] N) (shift P lam i e)
      (Components.lowerStep hkill i N g) := by
  have hE : wordAct (act α) [((1 : ℤˣ), i)] (wordAct (act α) [((-1 : ℤˣ), i)] x) = x := by
    simp [act]
  let adj := KacMoody.ActionBridge.lowerAdjunction hkill
    (isNaturalOn_weightLift (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted)
    (i := i) (x := x) rfl hE hw.coroot_root (s := (C.d i : ℤ) * (h i x - 1)) (t := 0)
    (add_zero _)
  refine ⟨(lowerStep_smul hkill i N e g).symm.trans
    (congrArg (Components.lowerStep hkill i N) hN.fixed), fun {L} f f' hff => ?_,
      fun {L} n hn => ?_⟩
  · have key : adj.homEquiv N L (weightHom _ f) = adj.homEquiv N L (weightHom _ f') := by
      rw [adj.homEquiv_unit, adj.homEquiv_unit]
      refine FunctorModel.GradedLift.Modules.hom_ext (hN.ext _ _ (upVal_injective (h := h) [i] ?_))
      exact (upVal_wordMap [i] f _).trans (hff.trans (upVal_wordMap [i] f' _).symm)
    exact congrArg FunctorModel.GradedLift.Modules.Hom.hom ((adj.homEquiv N L).injective key)
  · have hn' : shift P lam i 1 • n = n := by
      conv_lhs => rw [← hn, smul_smul, ← map_mul, one_mul]
      exact hn
    obtain ⟨n', hn''⟩ := exists_upVal_eq (h := h) (M := L.module) [i] (n := n) hn'
    obtain ⟨f₀, hf₀⟩ := hN.exists_hom (L := (((weightLift (D := C)
      (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted).wordFunctor
        [((1 : ℤˣ), i)] hE 0).obj L)) n' (upVal_injective (h := h) [i]
          ((upVal_smul [i] e n').trans ((congrArg (_ • ·) hn'').trans (hn.trans hn''.symm))))
    let f := (adj.homEquiv N L).symm (weightHom _ f₀)
    refine ⟨f.hom, ?_⟩
    have hf : adj.homEquiv N L f = weightHom _ f₀ := Equiv.apply_symm_apply _ _
    rw [adj.homEquiv_unit] at hf
    have h1 := congrArg (fun φ => upVal P lam h L.module [i] (φ.hom.hom g)) hf
    exact (upVal_wordMap [i] f.hom _).symm.trans
      (h1.trans ((congrArg _ hf₀).trans hn''))

/-- Freeness depends on the module alone. -/
theorem IsFreeOn.cast {x x' : X} {N : WeightModules hw P x} {e : Components P lam} {g : N.module}
    (hN : IsFreeOn N e g) (hx : x = x') (L : WeightModules hw P x') (hL : N.module = L.module) :
    IsFreeOn L e ((eqToHom hL).hom g) := by
  subst hx
  obtain ⟨M, Pc, hM⟩ := L
  change N.module = M at hL
  cases hL
  exact ⟨hN.fixed, hN.ext, hN.exists_hom⟩

/-- The image of a free module under a word of lowering letters is free. -/
theorem IsFreeOn.lowerGen (w : List I) {x : X} {N : WeightModules hw P x} {e : Components P lam}
    {g : N.module} (hN : IsFreeOn N e g) :
    IsFreeOn (wordModule (Fword w).reverse N) (shiftWord P lam w e)
      (Components.lowerGen hkill w N g) := by
  induction w generalizing x N e with
  | nil => exact ⟨hN.fixed, hN.ext, hN.exists_hom⟩
  | cons j w ih =>
    exact (ih (hN.lowerStep hkill)).cast
      (by rw [KacMoody.Spanning.Fword_cons, List.reverse_cons, wordAct_append])
      (wordModule (Fword (j :: w)).reverse N) (wordObj_reverse_cons j w N.module)

/-- The element of a word is natural in the module. -/
theorem lowerGen_map (w : List I) {x : X} {N L : WeightModules hw P x} (f : N.module ⟶ L.module)
    (g : N.module) :
    ((model (action P lam) h).wordMap (Fword w).reverse f).hom (lowerGen hkill w N g) =
      lowerGen hkill w L (f.hom g) := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    have e := ih (x := wordAct (act α) [((-1 : ℤˣ), j)] x) (N := wordModule [((-1 : ℤˣ), j)] N)
      (L := wordModule [((-1 : ℤˣ), j)] L)
      (by exact (model (action P lam) h).wordMap [((-1 : ℤˣ), j)] f) (lowerStep hkill j N g)
    have key : eqToHom (wordObj_reverse_cons j w N.module) ≫
          (model (action P lam) h).wordMap (Fword (j :: w)).reverse f =
        (model (action P lam) h).wordMap (Fword w).reverse
            ((model (action P lam) h).wordMap [((-1 : ℤˣ), j)] f) ≫
          eqToHom (wordObj_reverse_cons j w L.module) :=
      eq_of_heq ((eqToHom_comp_heq_iff _ _ _).2 (HEq.trans
        (by rw [KacMoody.Spanning.Fword_cons, List.reverse_cons]
            exact (model (action P lam) h).wordMap_append _ _ f)
        ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl).symm))
    exact (congrArg (fun φ => φ.hom (lowerGen hkill w (wordModule [((-1 : ℤˣ), j)] N)
      (lowerStep hkill j N g))) key).trans
        (congrArg (eqToHom (wordObj_reverse_cons j w L.module)).hom
          (e.trans (congrArg _ (lowerStep_map hkill j f g))))

end Canon.Stendhal.Components

end
