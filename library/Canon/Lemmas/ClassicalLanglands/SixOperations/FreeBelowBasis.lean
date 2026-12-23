/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeTensor
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Freeness from the right on a basis

Let `T` be an `(S, R)`-bimodule whose sections, like those of `R`, form a sheaf, and `e` a family
of sections over `W`. If the combinations `∑ e a · c a` are bijective over the members of a family
of opens inside `W` closed under intersection, finitely many of which cover each open inside `W`,
then they are bijective over every open inside `W`.

## Main results

* `ClassicalLanglands.RelativeBimodule.isFreeBelow_of_basis`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {Y : TopCat.{u}} {S : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T : RelativeBimodule (𝟙 Y) S R.obj}
  {W : Opens Y} {ι : Type u} {e : ι → T.carrier.obj (op W)}

/-- Restriction of a combination is the combination of the restricted coefficients. -/
lemma res_combination {U U' : Opens Y} (i : U ⟶ W) (j : U' ⟶ U) (c : ι →₀ R.obj.obj (op U)) :
    T.res j (T.combination e i c) =
      T.combination e (j ≫ i) (c.mapRange (R.obj.map j.op).hom (map_zero _)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapRange_zero, map_zero]
  | add c d hc hd =>
    rw [map_add, map_add, hc, hd, ← map_add, ← Finsupp.mapRange_add (map_add _)]
  | single a r =>
    rw [Finsupp.mapRange_single, combination_single, combination_single, T.res_comp]
    exact (T.act_map_left j (selfNhds U).2 r _).trans
      (T.act_map_right j (selfNhds U').2 r _).symm

/-- **Freeness on a basis gives freeness.** -/
theorem isFreeBelow_of_basis (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    (P : Opens Y → Prop)
    (hinter : ∀ ⦃U U' : Opens Y⦄, U ≤ W → U' ≤ W → P U → P U' → P (U ⊓ U'))
    (hcover : ∀ U ≤ W, ∃ (s : Finset (Opens Y)), (∀ V ∈ s, V ≤ U ∧ P V) ∧ U ≤ s.sup id)
    (h : ∀ (U : Opens Y) (i : U ⟶ W), P U → Function.Bijective (T.combination e i)) :
    T.IsFreeBelow e := by
  classical
  intro U i
  obtain ⟨s, hs, hUs⟩ := hcover U i.le
  have hcov : U ≤ iSup fun V : s => V.1 :=
    hUs.trans (Finset.sup_le fun V hV => le_iSup (fun V : s => V.1) ⟨V, hV⟩)
  let F : TopCat.Sheaf AddCommGrpCat Y := ⟨T.carrier.presheaf, hT⟩
  let G : TopCat.Sheaf RingCat Y := R
  let j (V : s) : V.1 ⟶ U := homOfLE (hs V.1 V.2).1
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun t => ?_⟩
  · have h0 : ∀ V : s, c.mapRange (R.obj.map (j V).op).hom (map_zero _) = 0 := fun V => by
      refine (h V.1 (j V ≫ i) (hs V.1 V.2).2).1 ?_
      rw [← res_combination, hc, map_zero, map_zero]
    refine Finsupp.ext fun a => G.eq_of_locally_eq' (fun V : s => V.1) U j hcov _ _ fun V => ?_
    exact (DFunLike.congr_fun (h0 V) a).trans (map_zero (R.obj.map (j V).op).hom).symm
  · choose c hc using fun V : s => (h V.1 (j V ≫ i) (hs V.1 V.2).2).2 (T.res (j V) t)
    have hagree : ∀ (a : ι) (V V' : s),
        R.obj.map (Opens.infLELeft V.1 V'.1).op (c V a) =
          R.obj.map (Opens.infLERight V.1 V'.1).op (c V' a) := fun a V V' => by
      have he := (h (V.1 ⊓ V'.1) (Opens.infLELeft V.1 V'.1 ≫ j V ≫ i)
        (hinter (((hs V.1 V.2).1).trans i.le) (((hs V'.1 V'.2).1).trans i.le)
          (hs V.1 V.2).2 (hs V'.1 V'.2).2)).1
        (a₁ := (c V).mapRange (R.obj.map (Opens.infLELeft V.1 V'.1).op).hom (map_zero _))
        (a₂ := (c V').mapRange (R.obj.map (Opens.infLERight V.1 V'.1).op).hom (map_zero _)) (by
          rw [← res_combination, hc]
          refine Eq.trans ?_ (res_combination (j V' ≫ i) (Opens.infLERight V.1 V'.1) (c V'))
          rw [hc, ← T.res_comp, ← T.res_comp]
          rfl)
      exact DFunLike.congr_fun he a
    choose m hm hm' using fun a : ι => G.existsUnique_gluing' (fun V : s => V.1) U j hcov
      (fun V => c V a) fun V V' => hagree a V V'
    let C : ι →₀ R.obj.obj (op U) :=
      Finsupp.onFinset (Finset.univ.biUnion fun V : s => (c V).support) m fun a ha => by
        by_contra hcon
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finsupp.mem_support_iff,
          not_exists, not_not] at hcon
        exact ha (hm' a 0 fun V =>
          (map_zero (R.obj.map (j V).op).hom).trans (hcon V).symm).symm
    refine ⟨C, F.eq_of_locally_eq' (fun V : s => V.1) U j hcov _ _ fun V => ?_⟩
    refine (res_combination i (j V) C).trans ?_
    refine (congrArg _ (Finsupp.ext fun a => ?_)).trans (hc V)
    exact hm a V

end ClassicalLanglands.RelativeBimodule
