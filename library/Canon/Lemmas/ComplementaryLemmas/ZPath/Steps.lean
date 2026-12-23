/-
The pieces of positive length of a Z-path determine it up to constant pieces.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.Reduced

/-!
# The steps of a Z-path

The steps of a Z-path are its pieces of positive length. Two Z-paths are the same up to constant
pieces exactly if their steps correspond to each other in order, up to reparametrisation.

## Main statements

* `ComplementaryLemmas.ZPath.steps_iff_samePath`: the comparison of the steps;
* `ComplementaryLemmas.ZPath.delay`, `samePath_delay`, `delay_n`: a Z-path that begins horizontally is the
  same up to constant pieces as one with one piece more.
-/

open Bundle

noncomputable section

namespace ComplementaryLemmas.ZPath

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {J : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {h : B → ℝ} {η : (b : B) → TangentSpace J b}
  {x y : TotalSpace F E}

/-- A step of a Z-path comes after the constant pieces at the beginning. -/
theorem head_le_of_lt (γ : Bundle.ZPath J f ξ h η x y) (i : Fin γ.n)
    (hi : (γ.seg i).lo < (γ.seg i).hi) : head γ ≤ i.1 := by
  by_contra hlt
  have h1 := head_le_one γ
  obtain rfl : i = ⟨0, γ.pos⟩ := Fin.ext (by simp; omega)
  exact hlt (by rw [head, if_pos hi])

/-- A step of a Z-path comes before the constant pieces at the end. -/
theorem add_tail_lt_of_lt (γ : Bundle.ZPath J f ξ h η x y) (i : Fin γ.n)
    (hi : (γ.seg i).lo < (γ.seg i).hi) : i.1 + tail γ < γ.n := by
  by_contra hlt
  have h1 := tail_le_one γ
  have h2 := i.2
  obtain rfl : i = ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ := Fin.ext (by simp; omega)
  exact hlt (by rw [tail, if_pos hi]; exact h2)

/-- The pieces of the reduced path are the steps, in their order. -/
def steps (γ : Bundle.ZPath J f ξ h η x y) :
    Fin (reduce γ).n ≃o {i // (γ.seg i).lo < (γ.seg i).hi} where
  toFun i := ⟨_, isReduced_reduce γ i⟩
  invFun i := ⟨i.1.1 - head γ, by
    have h1 := head_le_of_lt γ i.1 i.2
    have h2 := add_tail_lt_of_lt γ i.1 i.2
    change _ < γ.n - head γ - tail γ
    omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel i.1 (head γ))
  right_inv i := Subtype.ext (Fin.ext (Nat.sub_add_cancel (head_le_of_lt γ i.1 i.2)))
  map_rel_iff' := Nat.add_le_add_iff_right

/-- Two Z-paths are the same up to constant pieces exactly if their pieces of positive length
correspond to each other in order, up to reparametrisation. -/
theorem steps_iff_samePath {γ γ' : Bundle.ZPath J f ξ h η x y} :
    (∃ e : {i // (γ.seg i).lo < (γ.seg i).hi} ≃o {i // (γ'.seg i).lo < (γ'.seg i).hi},
      ∀ i : {i // (γ.seg i).lo < (γ.seg i).hi}, (γ.seg i).Reparam (γ'.seg (e i))) ↔
        SamePath γ γ' := by
  rw [samePath_iff]
  constructor
  · rintro ⟨e, he⟩
    let e' := ((steps γ).trans e).trans (steps γ').symm
    have hn : (reduce γ).n = (reduce γ').n := by
      simpa using Fintype.card_congr e'.toEquiv
    refine ⟨hn, fun i => ?_⟩
    have h1 : Fin.cast hn i = e' i :=
      DFunLike.congr_fun (Subsingleton.elim (Fin.castOrderIso hn) e') i
    have h2 := he (steps γ i)
    rw [← (steps γ').apply_symm_apply (e (steps γ i))] at h2
    rw [h1]
    exact h2
  · rintro ⟨hn, he⟩
    refine ⟨((steps γ).symm.trans (Fin.castOrderIso hn)).trans (steps γ'), fun i => ?_⟩
    have h1 := he ((steps γ).symm i)
    have h2 : steps γ ((steps γ).symm i) = i := (steps γ).apply_symm_apply i
    exact (congrArg (fun j : {i // (γ.seg i).lo < (γ.seg i).hi} => (γ.seg j).Reparam _) h2).mp h1

/-- A Z-path that begins horizontally, with a constant vertical piece in front. -/
def delay (γ : Bundle.ZPath J f ξ h η x y) (hv : γ.vertical ⟨0, γ.pos⟩ = false) :
    Bundle.ZPath J f ξ h η x y :=
  (exists_dropsFirst γ hv).choose

/-- The constant piece in front changes the path only up to constant pieces. -/
theorem samePath_delay (γ : Bundle.ZPath J f ξ h η x y) (hv : γ.vertical ⟨0, γ.pos⟩ = false) :
    SamePath (delay γ hv) γ :=
  .dropsFirst (exists_dropsFirst γ hv).choose_spec

/-- The constant piece in front is one piece more. -/
theorem delay_n (γ : Bundle.ZPath J f ξ h η x y) (hv : γ.vertical ⟨0, γ.pos⟩ = false) :
    (delay γ hv).n = γ.n + 1 :=
  (exists_dropsFirst γ hv).choose_spec.choose

end ComplementaryLemmas.ZPath
