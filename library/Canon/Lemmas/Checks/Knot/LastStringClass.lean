/-
The class of the last string of a string link as a loop in the complement of the other strings.
-/
import Canon.Lemmas.LinkHomotopy.LastString
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# The last string in the complement of the others

Chmutov, Duzhin and Mostovoy take the homotopy class of the last strand of a string link, whose
other strands are vertical, in the complement of these strands.  The library takes the class of its
projection to the punctured disc.

* `Checks.LastStringClass.complement_eq`: the complement of the vertical strings is the punctured
  disc times the interval.
* `Checks.LastStringClass.bijective_map_fst`: a class in this product is determined by its
  projection to the punctured disc.
* `Checks.LastStringClass.exists_lastString`: the last string is a path in this product.
* `Checks.LastStringClass.isLastStringClass_iff`: the projection of the loop that runs up the last
  string and back down the vertical segment is the class of the library.
-/

open Set unitInterval
open DiscStringLink (openDisc puncturedDisc IsLastStringClass cylinder)

noncomputable section

namespace Checks.LastStringClass

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- The heights of a string over `[0, 1]` are the points of `[0, 1]`. -/
theorem image_height (γ : DiscStringLink p) (i : Fin (n + 1)) :
    γ.height i '' Icc 0 1 = Icc 0 1 := by
  have h0 : γ.height i 0 = 0 := congrArg Prod.snd (γ.curve_zero i)
  have h1 : γ.height i 1 = 1 := congrArg Prod.snd (γ.curve_one i)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp [h0]
    rcases hs.2.eq_or_lt with rfl | hs1
    · simp [h1]
    exact Ioo_subset_Icc_self (γ.height_mem_Ioo i hs0 hs1)
  · have := intermediate_value_Icc zero_le_one (γ.contDiff_height i).continuous.continuousOn
    rwa [h0, h1] at this

/-- The complement of the vertical strings in the cylinder is the punctured disc times the
interval. -/
theorem complement_eq {γ : DiscStringLink p} (h : ∀ j : Fin n, γ.IsStraight j.castSucc) :
    cylinder \ ⋃ j : Fin n, γ.curve j.castSucc '' Icc 0 1 =
      puncturedDisc (fun j : Fin n => (p j.castSucc : ℂ)) ×ˢ Icc 0 1 := by
  have hstring : ∀ j : Fin n, γ.curve j.castSucc '' Icc 0 1 = {(p j.castSucc : ℂ)} ×ˢ Icc 0 1 := by
    intro j
    ext ⟨z, t⟩
    constructor
    · rintro ⟨s, hs, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨h j s, (image_height γ j.castSucc).subset ⟨s, hs, rfl⟩⟩
    · rintro ⟨hz, ht⟩
      obtain ⟨s, hs, rfl⟩ := (image_height γ j.castSucc).superset ht
      exact ⟨s, hs, Prod.ext ((h j s).trans hz.symm) rfl⟩
  ext ⟨z, t⟩
  simp only [hstring, cylinder, puncturedDisc, mem_sdiff, mem_prod, mem_iUnion, mem_singleton_iff,
    mem_range]
  constructor
  · rintro ⟨⟨hz, ht⟩, hn⟩
    exact ⟨⟨hz, fun ⟨j, hj⟩ => hn ⟨j, hj.symm, ht⟩⟩, ht⟩
  · rintro ⟨⟨hz, hn⟩, ht⟩
    exact ⟨⟨hz, ht⟩, fun ⟨j, hj, _⟩ => hn ⟨j, hj.symm⟩⟩

/-- A loop class in `X × [0, 1]` is determined by its projection to `X`, and every class of `X` is
a projection. -/
theorem bijective_map_fst {X : Type*} [TopologicalSpace X] (x : X) (t : I) :
    Function.Bijective (FundamentalGroup.map (ContinuousMap.fst : C(X × I, X)) (x, t)) := by
  constructor
  · intro c c' h
    have h2 : Path.Homotopic.projRight (FundamentalGroup.toPath c) =
        Path.Homotopic.projRight (FundamentalGroup.toPath c') := by
      have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
      exact Subsingleton.elim _ _
    have h1 : Path.Homotopic.projLeft (FundamentalGroup.toPath c) =
        Path.Homotopic.projLeft (FundamentalGroup.toPath c') := h
    exact (Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath c)).symm.trans
      ((congrArg₂ Path.Homotopic.prod h1 h2).trans
        (Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath c')))
  · intro c
    exact ⟨Path.Homotopic.prod (FundamentalGroup.toPath c) (.refl t),
      Path.Homotopic.projLeft_prod _ _⟩

/-- The last string is a path in the complement of the vertical strings. -/
theorem exists_lastString {γ : DiscStringLink p} (h : ∀ j : Fin n, γ.IsStraight j.castSucc)
    {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)} (hb : (b : ℂ) = p (Fin.last n)) :
    ∃ u : Path (b, (0 : I)) (b, 1),
      ∀ t : I, (((u t).1 : ℂ), ((u t).2 : ℝ)) = γ.curve (Fin.last n) t :=
  ⟨{  toFun := fun t => (⟨γ.strand (Fin.last n) t, LinkHomotopy.lastString_mem h t⟩,
        ⟨γ.height (Fin.last n) t, (image_height γ _).subset ⟨t, t.2, rfl⟩⟩)
      continuous_toFun := ((continuous_subtype_val.comp
        ((γ.contMDiff_strand _).continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
          (((γ.contDiff_height _).continuous.comp continuous_subtype_val).subtype_mk _)
      source' := Prod.ext (Subtype.ext ((congrArg Prod.fst (γ.curve_zero _)).trans hb.symm))
        (Subtype.ext (congrArg Prod.snd (γ.curve_zero _)))
      target' := Prod.ext (Subtype.ext ((congrArg Prod.fst (γ.curve_one _)).trans hb.symm))
        (Subtype.ext (congrArg Prod.snd (γ.curve_one _))) }, fun _ => rfl⟩

/-- The vertical segment over a point. -/
def vertical {X : Type*} [TopologicalSpace X] (x : X) : Path ((x, 0) : X × I) (x, 1) where
  toFun t := (x, t)
  source' := rfl
  target' := rfl

/-- **The class of the source.**  Let the strings of `γ` but the last be vertical, and let `u` be
the last string in their complement, the punctured disc times the interval.  The loop that runs up
`u` and back down the vertical segment projects to the class of the last string. -/
theorem isLastStringClass_iff {γ : DiscStringLink p} (h : ∀ j : Fin n, γ.IsStraight j.castSucc)
    {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)}
    (u : Path (b, (0 : I)) (b, 1))
    (hu : ∀ t : I, (((u t).1 : ℂ), ((u t).2 : ℝ)) = γ.curve (Fin.last n) t)
    (c : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ) :
    IsLastStringClass γ c ↔ c = MulOpposite.op (FundamentalGroup.map ContinuousMap.fst (b, (0 : I))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.trans (vertical b).symm)))) := by
  have hc : FundamentalGroup.map ContinuousMap.fst (b, (0 : I))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.trans (vertical b).symm))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.map continuous_fst)) := by
    have e : (u.trans (vertical b).symm).map continuous_fst =
        (u.map continuous_fst).trans (Path.refl b) := Path.map_trans _ _ _
    exact (congrArg Path.Homotopic.Quotient.mk e).trans
      (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transRefl _⟩)
  rw [hc]
  constructor
  · rintro ⟨-, l, hl, rfl⟩
    have : l = u.map continuous_fst := Path.ext (funext fun t => Subtype.ext
      ((hl t).trans (congrArg Prod.fst (hu t)).symm))
    rw [this]
    rfl
  · rintro rfl
    exact ⟨h, u.map continuous_fst, fun t => congrArg Prod.fst (hu t), rfl⟩

end Checks.LastStringClass
