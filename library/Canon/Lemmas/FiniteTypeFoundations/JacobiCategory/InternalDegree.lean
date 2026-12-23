import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId

/-!
# The internal degree under the operations

Disjoint union and gluing add the numbers of trivalent vertices, so the i-filtration is
compatible with the product of series, with the composition and with the tensor product of
top-substantial series. Since a diagram of degree `d` has at most `2 d` vertices, the filtration
is separated, and so the identity is the only idempotent that differs from it by vertices alone.

## Main results

* `JacobiSeries.mem_iFilter_iff`, `JacobiSeries.eq_zero_of_forall_mem_iFilter`.
* `JacobiSeries.iFilter_mul`, `TsA.iFilter_comp`, `TsA.iFilter_tensor`.
* `TsA.eq_id_of_comp_self`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' S : Type}

namespace DiagramSpace

/-- Having at least `n` trivalent vertices is preserved by the relations. -/
theorem vertexGe_stable (n : ℕ) :
    Condition.Stable (C := C) (fun V _ _ _ => n ≤ Nat.card V) :=
  ⟨fun _ _ _ _ f _ _ _ => by show n ≤ Nat.card _ ↔ n ≤ Nat.card _; rw [Nat.card_congr f],
    fun _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

variable (k C) in
/-- The projection to the diagrams with at least `n` trivalent vertices. -/
def keepGe (n : ℕ) : DiagramSpace k C →ₗ[k] DiagramSpace k C :=
  keep k (vertexGe_stable n)

/-- A combination is the sum of its parts with at least `n` and with fewer vertices. -/
theorem keepGe_add_sum (n : ℕ) (x : DiagramSpace k C) :
    keepGe k C n x + ∑ m ∈ Finset.range n, keep k (vertexCount_stable m) x = x := by
  refine LinearMap.congr_fun
    (f := keepGe k C n + ∑ m ∈ Finset.range n, keep k (vertexCount_stable m))
    (g := LinearMap.id) (hom_ext fun p L _ _ G col => ?_) x |> fun h => by simpa using h
  simp only [LinearMap.add_apply, LinearMap.sum_apply, keepGe, keep_of, LinearMap.id_apply]
  by_cases h : n ≤ Nat.card (Fin p)
  · rw [if_pos h, add_eq_left]
    refine Finset.sum_eq_zero fun m hm => if_neg ?_
    rw [Finset.mem_range] at hm
    omega
  · rw [if_neg h, zero_add]
    exact (Finset.sum_eq_single (Nat.card (Fin p)) (fun m _ hm => if_neg hm.symm)
      fun hm => absurd (Finset.mem_range.mpr (not_le.mp h)) hm).trans (if_pos rfl)

/-- A diagram with at least `n` vertices has no part with fewer. -/
theorem keep_keepGe {n m : ℕ} (h : m < n) (x : DiagramSpace k C) :
    keep k (vertexCount_stable m) (keepGe k C n x) = 0 := by
  refine LinearMap.congr_fun (f := (keep k (vertexCount_stable m)).comp (keepGe k C n)) (g := 0)
    (hom_ext fun p L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, keepGe, keep_of, LinearMap.zero_apply]
  split_ifs with h'
  · rw [keep_of, if_neg (by omega)]
  · exact map_zero _

/-- The projection commutes with that to a degree. -/
theorem keepGe_degreeProj (n d : ℕ) (x : DiagramSpace k C) :
    keepGe k C n (degreeProj d x) = degreeProj d (keepGe k C n x) := by
  refine LinearMap.congr_fun (f := (keepGe k C n).comp (degreeProj d))
    (g := (degreeProj d).comp (keepGe k C n)) (hom_ext fun p L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, keepGe, degreeProj_of, keep_of]
  by_cases h : n ≤ Nat.card (Fin p) <;>
    by_cases h' : Fintype.card (Fin p) + Fintype.card L = 2 * d
  · rw [if_pos h', if_pos h, keep_of, if_pos h, degreeProj_of, if_pos h']
  · rw [if_neg h', if_pos h, map_zero, degreeProj_of, if_neg h']
  · rw [if_pos h', if_neg h, keep_of, if_neg h, map_zero]
  · rw [if_neg h', if_neg h, map_zero, map_zero]

/-- Recolouring keeps the vertices. -/
theorem keepGe_recolour (n : ℕ) (u : C → C') (x : DiagramSpace k C) :
    keepGe k C' n (recolour k u x) = recolour k u (keepGe k C n x) := by
  refine LinearMap.congr_fun (f := (keepGe k C' n).comp (recolour k u).toLinearMap)
    (g := (recolour k u).toLinearMap.comp (keepGe k C n)) (hom_ext fun p L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, keepGe, recolour_of, keep_of]
  split_ifs
  · rw [recolour_of]
  · rw [map_zero]

/-- A disjoint union adds the vertices. -/
theorem keepGe_mul {a b : ℕ} (x y : DiagramSpace k C) :
    keepGe k C (a + b) (keepGe k C a x * keepGe k C b y) = keepGe k C a x * keepGe k C b y := by
  refine LinearMap.congr_fun₂
    (f := ((LinearMap.mul k (DiagramSpace k C)).compl₁₂ (keepGe k C a) (keepGe k C b)).compr₂
      (keepGe k C (a + b)))
    (g := (LinearMap.mul k (DiagramSpace k C)).compl₁₂ (keepGe k C a) (keepGe k C b))
    (hom_ext fun p L _ _ G col => hom_ext fun q M _ _ H d => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', keepGe,
    keep_of]
  split_ifs with ha hb
  · rw [of_mul_of, keep_of, if_pos (by rw [Nat.card_sum]; exact Nat.add_le_add ha hb)]
  all_goals simp

/-- A gluing of two diagrams has the vertices of both. -/
theorem keepGe_pairing {a b : ℕ} (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (C' ⊕ S)) :
    keepGe k _ (a + b) (pairing k C C' S (keepGe k _ a x) (keepGe k _ b y)) =
      pairing k C C' S (keepGe k _ a x) (keepGe k _ b y) := by
  classical
  refine LinearMap.congr_fun₂
    (f := ((pairing k C C' S).compl₁₂ (keepGe k _ a) (keepGe k _ b)).compr₂
      (keepGe k _ (a + b)))
    (g := (pairing k C C' S).compl₁₂ (keepGe k _ a) (keepGe k _ b))
    (hom_ext fun p L _ _ G col => hom_ext fun q M _ _ H d => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, keepGe, keep_of]
  split_ifs with ha hb
  · rw [pairing_of_of, map_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [map_smul, keep_of, if_pos (by rw [Nat.card_sum]; exact Nat.add_le_add ha hb)]
  all_goals simp

/-- A diagram of degree `d` has at most `2 d` vertices. -/
theorem keepGe_eq_zero {n d : ℕ} (h : 2 * d < n) {x : DiagramSpace k C}
    (hx : x ∈ degreePart k C d) : keepGe k C n x = 0 := by
  refine degreePart_induction (P := fun x => keepGe k C n x = 0) hx (map_zero _)
    (fun p L _ _ G col hp => ?_) (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
    (fun r u hu => by rw [map_smul, hu, smul_zero])
  rw [keepGe, keep_of, if_neg (by rw [Nat.card_fin]; omega)]

end DiagramSpace

namespace JacobiSeries

open DiagramSpace (keepGe)

variable {n a b : ℕ}

/-- Membership in the i-filtration, term by term. -/
theorem mem_iFilter_iff {x : JacobiSeries k C} :
    x ∈ iFilter k C n ↔
      ∀ d, keepGe k C n (GradedCompletion.component _ d x) = GradedCompletion.component _ d x := by
  simp only [iFilter, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h d => ?_, fun h m hm => GradedCompletion.ext fun d => ?_⟩
  · conv_rhs => rw [← DiagramSpace.keepGe_add_sum n (GradedCompletion.component _ d x)]
    rw [Finset.sum_eq_zero fun m hm => ?_, add_zero]
    have := congrArg (GradedCompletion.component _ d) (h m hm)
    rwa [iDegreePart, GradedCompletion.component_mapL, map_zero] at this
  · rw [iDegreePart, GradedCompletion.component_mapL, map_zero, ← h d,
      DiagramSpace.keep_keepGe (Finset.mem_range.mp hm)]

/-- **The i-filtration is separated.** -/
theorem eq_zero_of_forall_mem_iFilter {x : JacobiSeries k C} (h : ∀ n, x ∈ iFilter k C n) :
    x = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_zero, ← mem_iFilter_iff.mp (h (2 * d + 1)) d,
    DiagramSpace.keepGe_eq_zero (Nat.lt_succ_self _) (GradedCompletion.component_mem d x)]

/-- Recolouring respects the i-filtration. -/
theorem recolour_mem_iFilter (u : C → C') {x : JacobiSeries k C} (hx : x ∈ iFilter k C n) :
    recolour k u x ∈ iFilter k C' n := by
  refine mem_iFilter_iff.mpr fun d => ?_
  rw [recolour, GradedCompletion.component_map, DiagramSpace.keepGe_recolour,
    mem_iFilter_iff.mp hx d]

/-- **The product adds the filtrations.** -/
theorem iFilter_mul {x y : JacobiSeries k C} (hx : x ∈ iFilter k C a) (hy : y ∈ iFilter k C b) :
    x * y ∈ iFilter k C (a + b) := by
  refine mem_iFilter_iff.mpr fun d => ?_
  rw [GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mem_iFilter_iff.mp hx p.1, ← mem_iFilter_iff.mp hy p.2, DiagramSpace.keepGe_mul]

/-- The pairing adds the filtrations. -/
theorem iFilter_pairing {x : JacobiSeries k (C ⊕ S)} {y : JacobiSeries k (C' ⊕ S)}
    (hx : x ∈ iFilter k _ a) (hy : y ∈ iFilter k _ b) :
    pairing k C C' S x y ∈ iFilter k _ (a + b) := by
  refine mem_iFilter_iff.mpr fun d => ?_
  rw [component_pairing, DiagramSpace.keepGe_degreeProj]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mem_iFilter_iff.mp hx i, ← mem_iFilter_iff.mp hy j, DiagramSpace.keepGe_pairing]

end JacobiSeries

namespace TsA

variable {g f h g' f' a b : ℕ}

/-- **The composition adds the filtrations.** -/
theorem iFilter_comp {x : TsA k g f} {y : TsA k h g} (hx : x.1 ∈ JacobiSeries.iFilter k _ a)
    (hy : y.1 ∈ JacobiSeries.iFilter k _ b) :
    (comp x y).1 ∈ JacobiSeries.iFilter k _ (a + b) :=
  JacobiSeries.recolour_mem_iFilter _
    (JacobiSeries.iFilter_pairing (JacobiSeries.recolour_mem_iFilter _ hx) hy)

/-- **The tensor product adds the filtrations.** -/
theorem iFilter_tensor {x : TsA k g f} {y : TsA k g' f'}
    (hx : x.1 ∈ JacobiSeries.iFilter k _ a) (hy : y.1 ∈ JacobiSeries.iFilter k _ b) :
    (tensor x y).1 ∈ JacobiSeries.iFilter k _ (a + b) :=
  JacobiSeries.iFilter_mul (JacobiSeries.recolour_mem_iFilter _ hx)
    (JacobiSeries.recolour_mem_iFilter _ hy)

/-- The composition is additive on the left. -/
theorem add_comp (x x' : TsA k g f) (y : TsA k h g) :
    comp (x + x') y = comp x y + comp x' y :=
  Subtype.ext (by simp [comp])

/-- The composition is additive on the right. -/
theorem comp_add (x : TsA k g f) (y y' : TsA k h g) :
    comp x (y + y') = comp x y + comp x y' :=
  Subtype.ext (by simp [comp])

/-- **An idempotent that differs from the identity only by diagrams with vertices is the
identity.** -/
theorem eq_id_of_comp_self [Algebra ℚ k] {x : TsA k g g} (hx : comp x x = x)
    (h1 : x.1 - (TsA.id k g).1 ∈ JacobiSeries.iFilter k _ 1) : x = TsA.id k g := by
  obtain ⟨p, rfl⟩ : ∃ p, x = TsA.id k g + p := ⟨x - TsA.id k g, by abel⟩
  rw [Submodule.coe_add, add_sub_cancel_left] at h1
  have hp : p = -comp p p := by
    rw [add_comp, comp_add, comp_add, id_comp, id_comp, comp_id] at hx
    refine (eq_neg_of_add_eq_zero_left (a := p) (b := comp p p) ?_ :)
    rw [← sub_eq_zero.mpr hx]
    abel
  have hn : ∀ n, p.1 ∈ JacobiSeries.iFilter k _ (n + 1) := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih =>
      rw [hp, Submodule.coe_neg]
      exact neg_mem (iFilter_comp ih h1)
  have hp0 : p.1 = 0 := JacobiSeries.eq_zero_of_forall_mem_iFilter fun n => by
    rcases n with - | n
    · simp [JacobiSeries.iFilter]
    · exact hn n
  rw [show p = 0 from Subtype.ext hp0, add_zero]

end TsA

end FiniteTypeFoundations

end
