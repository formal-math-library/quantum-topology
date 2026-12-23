import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.GradedAlgebra.Basic

noncomputable section

open DirectSum

namespace WordGrading

variable {R : Type*} [CommRing R] {X : Type*} {M : Type*} [AddMonoid M] (w : X → M)

/-- The `d`-part of an `R`-algebra `B` for the generators `f : X → B` weighted by `w`: the `R`-span
of the words `f g₁ ⋯ f gₙ` of total weight `d`. -/
def wordPart {B : Type*} [Semiring B] [Algebra R B] (f : X → B) (d : M) : Submodule R B :=
  Submodule.span R {x | ∃ l : List X, (l.map w).sum = d ∧ x = (l.map f).prod}

variable {w}

section Algebra

variable {B : Type*} [Semiring B] [Algebra R B] {f : X → B}

/-- A word lies in the part of its weight. -/
theorem prod_mem_wordPart (l : List X) : (l.map f).prod ∈ wordPart (R := R) w f (l.map w).sum :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

/-- A generator lies in the part of its weight. -/
theorem mem_wordPart_gen (g : X) : f g ∈ wordPart (R := R) w f (w g) := by
  have h := prod_mem_wordPart (R := R) (w := w) (f := f) [g]
  rwa [List.map_singleton, List.map_singleton, List.prod_singleton, List.sum_singleton] at h

/-- `1` lies in the part `0`. -/
theorem one_mem_wordPart : (1 : B) ∈ wordPart (R := R) w f 0 :=
  prod_mem_wordPart (R := R) (w := w) (f := f) []

/-- Transport along an equality of weights. -/
theorem mem_wordPart_of_eq {x : B} {d e : M} (hx : x ∈ wordPart (R := R) w f d) (h : d = e) :
    x ∈ wordPart (R := R) w f e :=
  h ▸ hx

/-- The parts multiply: `B_d · B_e ⊆ B_{d+e}`. -/
theorem mul_mem_wordPart {x y : B} {d e : M} (hx : x ∈ wordPart (R := R) w f d)
    (hy : y ∈ wordPart (R := R) w f e) : x * y ∈ wordPart (R := R) w f (d + e) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [wordPart, wordPart, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ⟨l₁, h₁, rfl⟩, b, ⟨l₂, h₂, rfl⟩, rfl⟩
  exact ⟨l₁ ++ l₂, by rw [List.map_append, List.sum_append, h₁, h₂], by
    rw [List.map_append, List.prod_append]⟩

/-- Powers: `x ∈ B_d ⇒ x ^ n ∈ B_{n • d}`. -/
theorem pow_mem_wordPart {x : B} {d : M} (hx : x ∈ wordPart (R := R) w f d) (n : ℕ) :
    x ^ n ∈ wordPart (R := R) w f (n • d) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one_mem_wordPart
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_wordPart ih hx

/-- A product `y₀ ⋯ y_{n-1}` of homogeneous elements lies in the part of the summed weights. -/
theorem prod_ofFn_mem_wordPart {n : ℕ} (y : Fin n → B) (e : Fin n → M)
    (h : ∀ j, y j ∈ wordPart (R := R) w f (e j)) :
    (List.ofFn y).prod ∈ wordPart (R := R) w f (List.ofFn e).sum := by
  induction n with
  | zero => rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, List.sum_nil]; exact one_mem_wordPart
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.sum_cons]
    exact mul_mem_wordPart (h 0) (ih _ _ fun j => h j.succ)

end Algebra

/-- A product of monomials is the monomial of the sums. -/
theorem prod_map_single {A : Type*} [Semiring A] (l : List X) (y : X → A) :
    (l.map fun g => AddMonoidAlgebra.single (w g) (y g)).prod =
      AddMonoidAlgebra.single (l.map w).sum (l.map y).prod := by
  induction l with
  | nil => exact AddMonoidAlgebra.one_def
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, ih, AddMonoidAlgebra.single_mul_single, List.map_cons,
      List.sum_cons, List.map_cons, List.prod_cons]

section Descent

variable (r : FreeAlgebra R X → FreeAlgebra R X → Prop)

/-- The span of all words of `RingQuot r` is everything: every element is a sum of homogeneous
ones (no hypothesis on `r`). -/
theorem iSup_wordPart_eq_top :
    ⨆ d, wordPart (R := R) w (fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) d = ⊤ := by
  set P := wordPart (R := R) w fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)
  have hmul : ∀ a b : RingQuot r, a ∈ ⨆ d, P d → b ∈ ⨆ d, P d → a * b ∈ ⨆ d, P d := by
    intro a b ha hb
    refine Submodule.iSup_induction P (motive := fun a => a * b ∈ ⨆ d, P d) ha
      (fun d a ha => ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun a a' ha ha' => by rw [add_mul]; exact Submodule.add_mem _ ha ha')
    refine Submodule.iSup_induction P (motive := fun b => a * b ∈ ⨆ d, P d) hb
      (fun e b hb => Submodule.mem_iSup_of_mem (d + e) (mul_mem_wordPart ha hb))
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun b b' hb hb' => by rw [mul_add]; exact Submodule.add_mem _ hb hb')
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R r y
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem 0 one_mem_wordPart)
  | grade1 g => exact Submodule.mem_iSup_of_mem (w g) (mem_wordPart_gen (f := fun g =>
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) g)
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

variable (w)

/-- The weight map of the free algebra into `(RingQuot r)[M]`: `g ↦ single (w g) g`. -/
def weightFree : FreeAlgebra R X →ₐ[R] AddMonoidAlgebra (RingQuot r) M :=
  FreeAlgebra.lift R fun g =>
    AddMonoidAlgebra.single (w g) (RingQuot.mkAlgHom R r (FreeAlgebra.ι R g))

variable {w}

/-- On the part `d` of the free algebra, the weight map is `x ↦ single d x`. -/
theorem weightFree_of_mem {x : FreeAlgebra R X} {d : M}
    (hx : x ∈ wordPart (R := R) w (FreeAlgebra.ι R) d) :
    weightFree w r x = AddMonoidAlgebra.single d (RingQuot.mkAlgHom R r x) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l, rfl, rfl⟩ := h
    have hg : (weightFree w r ∘ FreeAlgebra.ι R) = fun g =>
        AddMonoidAlgebra.single (w g) (RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) :=
      funext fun g => FreeAlgebra.lift_ι_apply _ _
    rw [map_list_prod, List.map_map, hg, prod_map_single, map_list_prod, List.map_map]
    rfl
  | zero => rw [map_zero, map_zero, AddMonoidAlgebra.single_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, AddMonoidAlgebra.single_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, AddMonoidAlgebra.smul_single]

variable {r}

/-- The weight map descended to `RingQuot r`, when the relations are homogeneous. -/
def weightQuot (hr : ∀ ⦃a b⦄, r a b → ∃ d, a ∈ wordPart (R := R) w (FreeAlgebra.ι R) d ∧
    b ∈ wordPart (R := R) w (FreeAlgebra.ι R) d) :
    RingQuot r →ₐ[R] AddMonoidAlgebra (RingQuot r) M :=
  RingQuot.liftAlgHom R ⟨weightFree w r, fun a b h => by
    obtain ⟨d, ha, hb⟩ := hr h
    rw [weightFree_of_mem r ha, weightFree_of_mem r hb, RingQuot.mkAlgHom_rel R h]⟩

variable (hr : ∀ ⦃a b⦄, r a b → ∃ d, a ∈ wordPart (R := R) w (FreeAlgebra.ι R) d ∧
    b ∈ wordPart (R := R) w (FreeAlgebra.ι R) d)
include hr

/-- On the part `d` of `RingQuot r`, the descended weight map is `y ↦ single d y`. -/
theorem weightQuot_of_mem {y : RingQuot r} {d : M}
    (hy : y ∈ wordPart (R := R) w (fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) d) :
    weightQuot hr y = AddMonoidAlgebra.single d y := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨l, rfl, rfl⟩ := h
    have hl : (l.map fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)).prod =
        RingQuot.mkAlgHom R r (l.map (FreeAlgebra.ι R)).prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [hl, weightQuot, RingQuot.liftAlgHom_mkAlgHom_apply]
    exact weightFree_of_mem r (prod_mem_wordPart l)
  | zero => rw [map_zero, AddMonoidAlgebra.single_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, AddMonoidAlgebra.single_add]
  | smul c x _ hx => rw [map_smul, hx, AddMonoidAlgebra.smul_single]

variable [DecidableEq M]

/-- The parts of `RingQuot r` are independent. -/
theorem iSupIndep_wordPart :
    iSupIndep (wordPart (R := R) w fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) := by
  set P := wordPart (R := R) w fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)
  have key : ∀ (x : Π₀ d, P d) (e : M),
      (weightQuot hr (DFinsupp.lsum ℕ (fun d => (P d).subtype) x)).coeff e =
        (x e : RingQuot r) := by
    intro x e
    induction x using DFinsupp.induction with
    | h0 => rw [map_zero, map_zero, AddMonoidAlgebra.coeff_zero, DFinsupp.zero_apply,
        Finsupp.zero_apply, Submodule.coe_zero]
    | ha i y x _ _ ih =>
      rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        DFinsupp.add_apply, Submodule.coe_add, DFinsupp.lsum_single, Submodule.subtype_apply,
        weightQuot_of_mem hr y.2, AddMonoidAlgebra.coeff_single]
      by_cases h : i = e
      · subst h; rw [Finsupp.single_eq_same, DFinsupp.single_eq_same]
      · rw [Finsupp.single_apply, if_neg h, DFinsupp.single_apply, dif_neg h, Submodule.coe_zero]
  refine iSupIndep_of_dfinsupp_lsum_injective P fun x x' hxx' => DFinsupp.ext fun e => ?_
  apply Subtype.ext
  rw [← key x e, ← key x' e, hxx']

/-- **Descent of a weight grading.** If every relation of `r` has both sides in one part of the free
algebra, the word parts of `RingQuot r` form an internal direct sum. -/
theorem isInternal_wordPart :
    DirectSum.IsInternal (wordPart (R := R) w fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_wordPart hr)
    (iSup_wordPart_eq_top r)

/-- The coefficients of the weight map are homogeneous: `(weightQuot y)_e ∈ A_e`. -/
theorem coeff_weightQuot_mem (y : RingQuot r) (e : M) :
    (weightQuot hr y).coeff e ∈
      wordPart (R := R) w (fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) e := by
  set P := wordPart (R := R) w fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)
  have hy : y ∈ ⨆ d, P d := by rw [iSup_wordPart_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction P (motive := fun y => (weightQuot hr y).coeff e ∈ P e) hy
    (fun d y hy => ?_) ?_ (fun y y' h h' => ?_)
  · rw [weightQuot_of_mem hr hy, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy
    · exact Submodule.zero_mem _
  · rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact Submodule.zero_mem _
  · rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ h h'

omit [DecidableEq M] in
/-- The coefficients of the weight map sum back to the element. -/
theorem sum_coeff_weightQuot (y : RingQuot r) :
    (weightQuot hr y).coeff.sum (fun _ a => a) = y := by
  set P := wordPart (R := R) w fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)
  have hy : y ∈ ⨆ d, P d := by rw [iSup_wordPart_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction P
    (motive := fun y => (weightQuot hr y).coeff.sum (fun _ a => a) = y) hy
    (fun d y hy => ?_) ?_ (fun y y' h h' => ?_)
  · rw [weightQuot_of_mem hr hy, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  · rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
  · rw [map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), h, h']

/-- The decomposition map, built from the weight map: `y ↦ Σ_e of e (weightQuot y)_e`. -/
def decomposeFun (y : RingQuot r) :
    ⨁ e, wordPart (R := R) w (fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) e :=
  ∑ e ∈ (weightQuot hr y).coeff.support,
    DirectSum.of (fun e => wordPart (R := R) w
      (fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) e) e ⟨_, coeff_weightQuot_mem hr y e⟩

/-- `decomposeFun` is a right inverse of the inclusion of the sum. -/
theorem coe_decomposeFun (y : RingQuot r) :
    DirectSum.coeAddMonoidHom _ (decomposeFun hr y) = y := by
  rw [decomposeFun, map_sum]
  refine (Finset.sum_congr rfl fun e _ => ?_).trans (sum_coeff_weightQuot hr y)
  exact DirectSum.coeAddMonoidHom_of _ e _

/-- The word parts of `RingQuot r` as a `DirectSum.Decomposition`, with `decomposeFun` (no choice
of an inverse). -/
abbrev decomposition :
    DirectSum.Decomposition (wordPart (R := R) w fun g =>
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) where
  decompose' := decomposeFun hr
  left_inv := coe_decomposeFun hr
  right_inv x := (isInternal_wordPart hr).injective
    (coe_decomposeFun hr (DirectSum.coeAddMonoidHom _ x))

end Descent

/-- The word parts of any `R`-algebra form a graded monoid. -/
instance gradedMonoid {B : Type*} [Semiring B] [Algebra R B] (f : X → B) :
    SetLike.GradedMonoid (wordPart (R := R) w f) where
  one_mem := one_mem_wordPart
  mul_mem _ _ _ _ := mul_mem_wordPart

/-- **The graded algebra** `RingQuot r = ⊕_d A_d`, for relations homogeneous for `w`. -/
abbrev gradedAlgebra [DecidableEq M] {r : FreeAlgebra R X → FreeAlgebra R X → Prop}
    (hr : ∀ ⦃a b⦄, r a b → ∃ d, a ∈ wordPart (R := R) w (FreeAlgebra.ι R) d ∧
      b ∈ wordPart (R := R) w (FreeAlgebra.ι R) d) :
    GradedAlgebra (wordPart (R := R) w fun g => RingQuot.mkAlgHom R r (FreeAlgebra.ι R g)) :=
  { gradedMonoid _, decomposition hr with }

end WordGrading
