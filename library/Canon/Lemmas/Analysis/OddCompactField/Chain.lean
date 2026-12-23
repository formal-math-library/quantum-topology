/-
Linear chains modulo two and their barycentric subdivision.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear chains modulo two

A chain is a formal sum modulo two of finite lists of points; a list stands for the affine simplex
on its entries.  This file gives the augmented boundary, cones and barycentric subdivision, which
commutes with the boundary and with linear maps and shrinks the diameter of simplices.
-/

open Finsupp

noncomputable section

namespace OddCompactField

/-- Formal sums modulo two of lists of points. -/
abbrev Chain (V : Type*) := List V →₀ ZMod 2

variable {V W : Type*}

/-- The cone with apex `a`. -/
def cone (a : V) : Chain V →ₗ[ZMod 2] Chain V := lmapDomain _ _ (List.cons a)

/-- The image of a chain under a map of points. -/
def pushChain (g : V → W) : Chain V →ₗ[ZMod 2] Chain W := lmapDomain _ _ (List.map g)

/-- The augmented boundary of one list. -/
def bdryList : List V → Chain V
  | [] => 0
  | a :: l => single l 1 + cone a (bdryList l)

/-- The augmented boundary of a chain. -/
def bdry : Chain V →ₗ[ZMod 2] Chain V := linearCombination (ZMod 2) bdryList

/-- The cone of a single list. -/
@[simp] theorem cone_single (a : V) (l : List V) (c : ZMod 2) :
    cone a (single l c) = single (a :: l) c :=
  mapDomain_single

/-- The image of a single list. -/
@[simp] theorem pushChain_single (g : V → W) (l : List V) (c : ZMod 2) :
    pushChain g (single l c) = single (l.map g) c :=
  mapDomain_single

/-- The boundary of a single list. -/
@[simp] theorem bdry_single (l : List V) : bdry (single l (1 : ZMod 2)) = bdryList l := by
  simp [bdry]

/-- A chain modulo two added to itself vanishes. -/
theorem chain_add_self (X : Chain V) : X + X = 0 := by
  ext l
  rw [Finsupp.add_apply, Finsupp.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- The boundary of a cone. -/
theorem bdry_cone (a : V) (X : Chain V) : bdry (cone a X) = X + cone a (bdry X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]; abel
  | single l c =>
    rw [cone_single, bdry, linearCombination_single, linearCombination_single, bdryList,
      smul_add, smul_single, smul_eq_mul, mul_one, map_smul]

/-- The boundary of a boundary vanishes. -/
theorem bdry_bdryList (l : List V) : bdry (bdryList l) = 0 := by
  induction l with
  | nil => simp [bdryList]
  | cons a l ih =>
    rw [bdryList, map_add, bdry_single, bdry_cone, ih, map_zero, add_zero, chain_add_self]

/-- The boundary commutes with maps of points. -/
theorem pushChain_bdryList (g : V → W) (l : List V) :
    pushChain g (bdryList l) = bdryList (l.map g) := by
  induction l with
  | nil => simp [bdryList]
  | cons a l ih =>
    have hcone : ∀ X : Chain V, pushChain g (cone a X) = cone (g a) (pushChain g X) := fun X => by
      induction X using Finsupp.induction_linear with
      | zero => simp
      | add X Y hX hY => simp only [map_add, hX, hY]
      | single l c => simp
    rw [List.map_cons, bdryList, bdryList, map_add, pushChain_single, hcone, ih]

/-- Pushing forward commutes with the boundary. -/
theorem bdry_pushChain (g : V → W) (X : Chain V) :
    bdry (pushChain g X) = pushChain g (bdry X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single l c =>
    simp only [bdry, linearCombination_single, pushChain_single, map_smul, pushChain_bdryList]

/-- A list in the boundary of a list `l` has one entry less and only entries of `l`. -/
theorem mem_support_bdryList {l l' : List V} (h : l' ∈ (bdryList l).support) :
    l'.length + 1 = l.length ∧ ∀ x ∈ l', x ∈ l := by
  classical
  induction l generalizing l' with
  | nil => simp [bdryList] at h
  | cons a l ih =>
    rw [bdryList] at h
    rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
    · obtain rfl := Finset.mem_singleton.1 (support_single_subset h)
      exact ⟨rfl, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨l'', h'', rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      obtain ⟨hl, hm⟩ := ih h''
      refine ⟨by simp [← hl], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm x hx)

section Subdivision

variable [AddCommGroup V] [Module ℝ V]

/-- The barycentre of a list of points. -/
def barycentre (l : List V) : V := (l.length : ℝ)⁻¹ • l.sum

/-- The barycentre is in the convex hull of the entries. -/
theorem barycentre_mem_convexHull {l : List V} (hl : l ≠ []) :
    barycentre l ∈ convexHull ℝ {x | x ∈ l} := by
  have hsum : l.sum = ∑ i : Fin l.length, l[(i : ℕ)] := (Fin.sum_univ_getElem l).symm
  rw [barycentre, hsum, Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => by positivity) ?_
    fun i _ => subset_convexHull ℝ _ (List.getElem_mem i.2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast fun h => hl (List.length_eq_zero_iff.1 h))]

/-- Barycentric subdivision of lists with at most `n` entries. -/
def sdList : ℕ → List V → Chain V
  | 0, l => single l 1
  | _ + 1, [] => single [] 1
  | n + 1, a :: l =>
      cone (barycentre (a :: l)) (linearCombination (ZMod 2) (sdList n) (bdryList (a :: l)))

/-- Barycentric subdivision of a chain. -/
def sd : Chain V →ₗ[ZMod 2] Chain V :=
  linearCombination (ZMod 2) fun l => sdList l.length l

omit [AddCommGroup V] [Module ℝ V] in
/-- A linear combination over chains only sees the support. -/
theorem linearCombination_congr_support {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : List V → M} {X : Chain V} (h : ∀ l ∈ X.support, f l = g l) :
    linearCombination (ZMod 2) f X = linearCombination (ZMod 2) g X := by
  rw [linearCombination_apply, linearCombination_apply]
  exact Finsupp.sum_congr fun l hl => by rw [h l hl]

/-- Subdivision of a nonempty list is the cone on the subdivided boundary. -/
theorem sdList_cons (a : V) (l : List V) :
    sdList (a :: l).length (a :: l) =
      cone (barycentre (a :: l)) (sd (bdryList (a :: l))) := by
  rw [List.length_cons, sdList, sd]
  congr 1
  refine linearCombination_congr_support fun l' hl' => ?_
  have := (mem_support_bdryList hl').1
  rw [List.length_cons] at this
  rw [Nat.add_right_cancel this]

/-- Subdivision commutes with the boundary, on single lists. -/
theorem bdry_sdList (n : ℕ) : ∀ l : List V, l.length ≤ n →
    bdry (sdList l.length l) = sd (bdryList l) := by
  induction n with
  | zero =>
    intro l hl
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simp [sdList, bdryList]
  | succ n ih =>
    rintro (_ | ⟨a, l⟩) hl
    · simp [sdList, bdryList]
    have key : ∀ X : Chain V, (∀ l' ∈ X.support, l'.length ≤ n) → bdry (sd X) = sd (bdry X) := by
      intro X hX
      have h₁ : ∀ Y : Chain V, bdry (sd Y) =
          linearCombination (ZMod 2) (fun l => bdry (sdList l.length l)) Y := fun Y => by
        induction Y using Finsupp.induction_linear with
        | zero => simp
        | add Y Z hY hZ => simp only [map_add, hY, hZ]
        | single l c => simp [sd]
      have h₂ : ∀ Y : Chain V, sd (bdry Y) =
          linearCombination (ZMod 2) (fun l => sd (bdryList l)) Y := fun Y => by
        induction Y using Finsupp.induction_linear with
        | zero => simp
        | add Y Z hY hZ => simp only [map_add, hY, hZ]
        | single l c => simp [bdry]
      rw [h₁, h₂]
      exact linearCombination_congr_support fun l' hl' => ih l' (hX l' hl')
    rw [sdList_cons, bdry_cone, key _ fun l' hl' => by
      have := (mem_support_bdryList hl').1
      omega, bdry_bdryList, map_zero, map_zero, add_zero]

/-- Subdivision commutes with the boundary. -/
theorem bdry_sd (X : Chain V) : bdry (sd X) = sd (bdry X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single l c =>
    rw [sd, linearCombination_single, map_smul, bdry_sdList l.length l le_rfl, bdry,
      linearCombination_single, ← sd, map_smul]

variable [AddCommGroup W] [Module ℝ W]

/-- Subdivision commutes with linear maps, on single lists. -/
theorem pushChain_sdList (g : V →ₗ[ℝ] W) (n : ℕ) : ∀ l : List V,
    pushChain g (sdList n l) = sdList n (l.map g) := by
  induction n with
  | zero => intro l; simp [sdList]
  | succ n ih =>
    rintro (_ | ⟨a, l⟩)
    · simp [sdList]
    have hcone : ∀ (b : V) (X : Chain V), pushChain g (cone b X) = cone (g b) (pushChain g X) :=
      fun b X => by
        induction X using Finsupp.induction_linear with
        | zero => simp
        | add X Y hX hY => simp only [map_add, hX, hY]
        | single l c => simp
    have hlin : ∀ X : Chain V, pushChain g (linearCombination (ZMod 2) (sdList n) X) =
        linearCombination (ZMod 2) (sdList n) (pushChain g X) := fun X => by
      induction X using Finsupp.induction_linear with
      | zero => simp
      | add X Y hX hY => simp only [map_add, hX, hY]
      | single l c => simp [ih]
    have hbary : g (barycentre (a :: l)) = barycentre ((a :: l).map g) := by
      simp [barycentre, map_smul, map_list_sum]
    rw [List.map_cons, sdList, sdList, hcone, hlin, pushChain_bdryList, hbary, List.map_cons]

/-- Subdivision commutes with linear maps. -/
theorem pushChain_sd (g : V →ₗ[ℝ] W) (X : Chain V) :
    pushChain g (sd X) = sd (pushChain g X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single l c => simp [sd, pushChain_sdList]

end Subdivision

section Diameter

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The barycentre of a list of diameter at most `r` is within `(1 - 1/M) r` of each entry, if the
list has at most `M` entries. -/
theorem norm_barycentre_sub_le {l : List V} {r : ℝ} {M : ℕ} (hM : l.length ≤ M) (hr : 0 ≤ r)
    (h : ∀ x ∈ l, ∀ y ∈ l, ‖x - y‖ ≤ r) {y : V} (hy : y ∈ l) :
    ‖barycentre l - y‖ ≤ (1 - (M : ℝ)⁻¹) * r := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  set n := l.length
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hsub : barycentre l - l[j] = (n : ℝ)⁻¹ • ∑ i : Fin n, (l[(i : ℕ)] - l[j]) := by
    rw [barycentre, Finset.sum_sub_distrib, smul_sub, Fin.sum_univ_getElem, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn.ne']
  have hsum : ∑ i : Fin n, ‖l[(i : ℕ)] - l[j]‖ ≤ ((n : ℝ) - 1) * r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin n))]
    simp only [sub_self, norm_zero, zero_add]
    refine (Finset.sum_le_sum fun i _ => h _ (List.getElem_mem i.2) _ (List.getElem_mem hj)).trans
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred (Nat.zero_lt_of_lt hj)]
  calc ‖barycentre l - l[j]‖ ≤ (n : ℝ)⁻¹ * (((n : ℝ) - 1) * r) := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le)]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) (inv_nonneg.2 hn.le)
    _ = (1 - (n : ℝ)⁻¹) * r := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (sub_le_sub_left (inv_anti₀ hn (by exact_mod_cast hM)) 1) hr

/-- The lists of the subdivision of a list `l` have the length of `l`, entries in its convex hull,
and diameter smaller by the factor `1 - 1/M`. -/
theorem mem_support_sdList {M : ℕ} (n : ℕ) : ∀ {l : List V} {r : ℝ}, l.length ≤ n → l.length ≤ M →
    0 ≤ r → (∀ x ∈ l, ∀ y ∈ l, ‖x - y‖ ≤ r) → ∀ l' ∈ (sdList l.length l).support,
      l'.length = l.length ∧ (∀ x ∈ l', x ∈ convexHull ℝ {x | x ∈ l}) ∧
        ∀ x ∈ l', ∀ y ∈ l', ‖x - y‖ ≤ (1 - (M : ℝ)⁻¹) * r := by
  induction n with
  | zero =>
    intro l r hl _ _ _ l' hl'
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    rw [List.length_nil, sdList] at hl'
    obtain rfl := Finset.mem_singleton.1 (support_single_subset hl')
    simp
  | succ n ih =>
    intro l r hl hM hr hdiam l' hl'
    obtain _ | ⟨a, l⟩ := l
    · rw [List.length_nil, sdList] at hl'
      obtain rfl := Finset.mem_singleton.1 (support_single_subset hl')
      simp
    classical
    rw [sdList_cons] at hl'
    obtain ⟨l₂, h₂, rfl⟩ := Finset.mem_image.1 (mapDomain_support hl')
    rw [sd, linearCombination_apply] at h₂
    obtain ⟨l₁, h₁, h₁₂⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h₂)
    obtain ⟨hlen, hsub⟩ := mem_support_bdryList h₁
    obtain ⟨hlen₂, hhull, hdiam₂⟩ := ih (l := l₁) (r := r) (by omega) (by omega) hr
      (fun x hx y hy => hdiam x (hsub x hx) y (hsub y hy)) l₂ (Finsupp.support_smul h₁₂)
    have hhull' : ∀ x ∈ l₂, x ∈ convexHull ℝ {x | x ∈ a :: l} := fun x hx =>
      convexHull_mono (fun y hy => hsub y hy) (hhull x hx)
    set b := barycentre (a :: l)
    have hb : ∀ x ∈ convexHull ℝ {x | x ∈ a :: l}, ‖b - x‖ ≤ (1 - (M : ℝ)⁻¹) * r := by
      intro x hx
      have := convexHull_min (s := {x | x ∈ a :: l})
        (t := Metric.closedBall b ((1 - (M : ℝ)⁻¹) * r)) (fun y hy => by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          exact norm_barycentre_sub_le hM hr hdiam hy) (convex_closedBall _ _) hx
      rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at this
    have hb0 : 0 ≤ (1 - (M : ℝ)⁻¹) * r :=
      (norm_nonneg _).trans (hb a (subset_convexHull ℝ _ List.mem_cons_self))
    refine ⟨by rw [List.length_cons, hlen₂, hlen], fun x hx => ?_, fun x hx y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact barycentre_mem_convexHull (List.cons_ne_nil _ _)
      · exact hhull' x hx
    · rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
      · simpa using hb0
      · exact hb y (hhull' y hy)
      · rw [norm_sub_rev]; exact hb x (hhull' x hx)
      · exact hdiam₂ x hx y hy

/-- Iterated subdivision keeps each list in the convex hull of a list of the original chain and
shrinks the diameter geometrically. -/
theorem mem_support_iterate_sd {M : ℕ} {r : ℝ} {X : Chain V}
    (hX : ∀ l ∈ X.support, l.length ≤ M ∧ ∀ x ∈ l, ∀ y ∈ l, ‖x - y‖ ≤ r) (N : ℕ) :
    ∀ l' ∈ ((sd : Chain V →ₗ[ZMod 2] Chain V)^[N] X).support, ∃ l ∈ X.support,
      l'.length = l.length ∧ (∀ x ∈ l', x ∈ convexHull ℝ {x | x ∈ l}) ∧
        ∀ x ∈ l', ∀ y ∈ l', ‖x - y‖ ≤ (1 - (M : ℝ)⁻¹) ^ N * r := by
  classical
  induction N with
  | zero =>
    intro l' hl'
    refine ⟨l', hl', rfl, fun x hx => subset_convexHull ℝ _ hx, ?_⟩
    simpa using (hX l' hl').2
  | succ N ih =>
    intro l' hl'
    rw [Function.iterate_succ_apply', sd, linearCombination_apply] at hl'
    obtain ⟨l₁, h₁, h₁'⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hl')
    obtain ⟨l, hl, hlen, hhull, hdiam⟩ := ih l₁ (by rw [sd]; exact h₁)
    rcases l₁ with _ | ⟨a, t⟩
    · simp only [List.length_nil, sdList] at h₁'
      obtain rfl := Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul h₁'))
      exact ⟨l, hl, hlen, by simp, by simp⟩
    · have hr' : 0 ≤ (1 - (M : ℝ)⁻¹) ^ N * r := by
        simpa using hdiam a List.mem_cons_self a List.mem_cons_self
      obtain ⟨hlen', hhull', hdiam'⟩ := mem_support_sdList (M := M) _ le_rfl
        (hlen ▸ (hX l hl).1) hr' hdiam l' (Finsupp.support_smul h₁')
      refine ⟨l, hl, hlen'.trans hlen, fun x hx => ?_, ?_⟩
      · exact convexHull_min (fun y hy => hhull y hy) (convex_convexHull ℝ _) (hhull' x hx)
      · rw [pow_succ', mul_assoc]
        exact hdiam'

end Diameter

end OddCompactField
