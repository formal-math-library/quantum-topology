import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.LinkValue
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# Splitting families and coloured closed braids in a modular category

A splitting family of this library is one of the older part of the library, and with it all simple
objects have only scalar endomorphisms. The scalar of a coloured closed braid is the closed trace
of its word, read backwards, on the line of the colours of its strands, for any family of objects.

## Main results

* `Export.isSplittingFamily_toOther`: the family in the older part of the library.
* `Export.hasScalarEnd_rep_of_isSplittingFamily`: simple objects have scalar endomorphisms.
* `Export.endScalar_colouredTrace_eq_lineTrace`: the coloured closed braid as a closed trace.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace Export

section Family

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type*} {J : ι → C}

/-- A splitting family is a splitting family in the sense of the older part of the library. -/
theorem isSplittingFamily_toOther (h : CategoryTheory.IsSplittingFamily k J) :
    Canon.IsSplittingFamily k J where
  eq_zero _ _ hij f := h.eq_zero_of_ne hij f
  exists_smul i f := (h.exists_smul_id_eq i f).imp fun _ hc => hc.symm
  id_ne_zero := h.id_ne_zero
  id_mem_span X := by
    obtain ⟨n, a, ha⟩ := h.exists_sum_comp_eq_id X
    rw [← ha]
    exact Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨_, _, _, rfl⟩

/-- In a category with a splitting family every simple object has scalar endomorphisms. -/
theorem hasScalarEnd_rep_of_isSplittingFamily {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] {J : ι → C} (h : CategoryTheory.IsSplittingFamily k J)
    (s : Canon.SimpleClass C) : Canon.HasScalarEnd_o k s.rep := by
  have hJ := isSplittingFamily_toOther h
  have := fun i => hJ.simple i
  obtain ⟨i, hi⟩ := hJ.bijective_simpleClass_mk.2 s
  have hmk : Canon.SimpleClass.mk (J i) = s := hi
  subst hmk
  exact TensorCat.hasScalarEnd_other k
    ((h.isSimpleObject i).of_iso (Canon.SimpleClass.rep_mk (J i)).some.symm)

end Family

open Canon Canon.BraidLine Canon.BraidWord Canon.CableFormula ReshetikhinTuraev in
/-- The scalar of a coloured closed braid is the closed trace of the word read backwards on the
line of the colours of its strands. -/
theorem endScalar_colouredTrace_eq_lineTrace {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
    [IsFiniteSemisimpleSpherical k C] {ι : Type*} (J : ι → C) [HasBiproduct J] {n : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) (col : Component w → ι) (c : Fin (n + 1) → ι)
    (hc : ∀ p, col (Component.mk w p) = c p)
    (htop : top (List.ofFn c) (natLetters w.reverse) = List.ofFn c) :
    TensorCat.endScalar k (braidClosureValue.colouredTrace (TensorCat.otherTwist C) J w col) =
      lineTrace k J (List.ofFn c) (natLetters w.reverse) := by
  have htr : ∀ {X : C} (f : X ⟶ X),
      catTrace f = TensorCat.ribbonTrace (TensorCat.otherTwist C) f := fun f => rfl
  have hmap : top (upEnds c) (natLetters w.reverse) = upEnds c := by
    rw [upEnds_eq_map, top_map, htop]
  have hmap' : top ((List.ofFn c).map fun a => (a, true)) (natLetters w.reverse) =
      (List.ofFn c).map fun a => (a, true) := by rw [top_map, htop]
  rw [lineTrace_eq htop, ReshetikhinTuraev.endScalar_eq_other]
  refine Eq.trans ?_ (closedTrace_map (endObject J) (fun a => (a, true)) htop hmap')
  refine Eq.trans ?_ (closedTrace_congr rfl (upEnds_eq_map c) rfl hmap hmap')
  rw [closedTrace, StateSum.traceScalar_apply, htr,
    ribbonTrace_act_upEnds _ _ _ (fun a => biproduct.ι J a)
      (fun a => biproduct.π J a) (fun a => biproduct.ι_π_self _ a) c w.reverse hmap,
    List.reverse_reverse, braidClosureValue.colouredTrace]
  refine congrArg (fun f => Canon.endScalar k (TensorCat.ribbonTrace _ (f ≫ _))) ?_
  exact congrArg (braidClosureValue.tensorPowMap (n + 1)) (funext fun a => by rw [hc])

end Export

end
