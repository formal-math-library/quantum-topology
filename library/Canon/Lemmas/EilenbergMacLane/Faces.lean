/-
Gluing maps given on the faces of a simplex or of a prism.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.WellFounded

/-!
# Gluing along the faces of a simplex

Maps given on the faces of the standard simplex that agree where two faces meet glue to a map of
its boundary, and likewise for the prism over the simplex together with its two ends.  A family
indexed by faces in this way agrees as soon as it comes from a family one dimension lower.

## Main definitions

* `stdSimplex.faceInclusion i`: the inclusion of the `i`-th face.

## Main results

* `stdSimplex.exists_common_face`: two faces meet in a common face.
* `stdSimplex.exists_glue_faces`, `stdSimplex.exists_glue_prism_faces`: the gluing.
-/

open Set Topology unitInterval
open SingularKan (map_succAbove_apply_self map_faceProj)

namespace stdSimplex

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The inclusion of the face opposite to the vertex `i`. -/
noncomputable def faceInclusion (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

/-- Along an injective map of vertices a point keeps its barycentric coordinates. -/
theorem map_apply_of_injective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) (y : stdSimplex ℝ (Fin (m + 1))) (k : Fin (m + 1)) :
    stdSimplex.map f y (f k) = y k := by
  rw [AlgebraicTopology.stdSimplex_map_apply,
    show (Finset.univ.filter fun j => f j = f k) = {k} by ext j; simp [hf.eq_iff],
    Finset.sum_singleton]

/-- An injective map of vertices gives an injective map of simplices. -/
theorem map_injective_of_injective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) :
    Function.Injective (stdSimplex.map f : stdSimplex ℝ (Fin (m + 1)) → _) := by
  intro y y' h
  refine Subtype.ext (funext fun k => ?_)
  calc y k = stdSimplex.map f y (f k) := (map_apply_of_injective hf y k).symm
    _ = stdSimplex.map f y' (f k) := by rw [h]
    _ = y' k := map_apply_of_injective hf y' k

/-- The two faces of a segment are disjoint. -/
theorem eq_of_map_succAbove_eq_zero {i j : Fin 2} {y y' : stdSimplex ℝ (Fin 1)}
    (h : stdSimplex.map i.succAbove y = stdSimplex.map j.succAbove y') : i = j := by
  by_contra hij
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  have h1 := map_succAbove_apply_self i y
  have h2 := map_apply_of_injective (Fin.succAbove_right_injective (p := j)) y' k
  rw [hk, ← h, h1, Subsingleton.elim k 0] at h2
  have := stdSimplex.sum_eq_one y'
  rw [Fin.sum_univ_one, ← h2] at this
  exact zero_ne_one this

/-- Two points on different faces with the same image come from a point of a common face. -/
theorem exists_common_face {i j : Fin (n + 3)} (hij : i ≠ j)
    {y y' : stdSimplex ℝ (Fin (n + 2))}
    (h : stdSimplex.map i.succAbove y = stdSimplex.map j.succAbove y') :
    ∃ (a b : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 1))),
      i.succAbove ∘ a.succAbove = j.succAbove ∘ b.succAbove ∧
        stdSimplex.map a.succAbove z = y ∧ stdSimplex.map b.succAbove z = y' := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hij
  have hfun : i.succAbove ∘ a.succAbove = j.succAbove ∘ b.succAbove := by
    refine (((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove a)).range_inj
      ((Fin.strictMono_succAbove j).comp (Fin.strictMono_succAbove b))).1 ?_
    rw [Set.range_comp, Fin.range_succAbove, Set.range_comp, Fin.range_succAbove,
      Set.image_compl_eq_range_sdiff_image Fin.succAbove_right_injective,
      Set.image_compl_eq_range_sdiff_image Fin.succAbove_right_injective,
      Fin.range_succAbove, Fin.range_succAbove, Set.image_singleton, Set.image_singleton, ha, hb]
    ext x
    simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff]
    exact and_comm
  have hy : y a = 0 := by
    rw [← map_apply_of_injective (Fin.succAbove_right_injective (p := i)) y a, ha, h]
    exact map_succAbove_apply_self _ _
  have hy' : y' b = 0 := by
    rw [← map_apply_of_injective (Fin.succAbove_right_injective (p := j)) y' b, hb, ← h]
    exact map_succAbove_apply_self _ _
  obtain ⟨z, rfl⟩ : ∃ z, stdSimplex.map a.succAbove z = y := ⟨_, map_faceProj a y hy⟩
  obtain ⟨z', rfl⟩ : ∃ z, stdSimplex.map b.succAbove z = y' := ⟨_, map_faceProj b y' hy'⟩
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, ← hfun] at h
  have hz : z = z' := map_injective_of_injective
    (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective) h
  exact ⟨a, b, z, hfun, rfl, by rw [hz]⟩

/-- A family indexed by the faces that comes from a family one dimension lower agrees where two
faces meet. -/
theorem agree_of_lower {α : Type*}
    {ψ : (Fin (n + 1) → Fin (n + 3)) → stdSimplex ℝ (Fin (n + 1)) → α}
    {φ : Fin (n + 3) → stdSimplex ℝ (Fin (n + 2)) → α}
    (hφ : ∀ i a z, φ i (stdSimplex.map (a : Fin (n + 2)).succAbove z) =
      ψ (i.succAbove ∘ a.succAbove) z)
    {i j : Fin (n + 3)} {y y' : stdSimplex ℝ (Fin (n + 2))}
    (h : stdSimplex.map i.succAbove y = stdSimplex.map j.succAbove y') : φ i y = φ j y' := by
  rcases eq_or_ne i j with rfl | hij
  · rw [map_injective_of_injective Fin.succAbove_right_injective h]
  · obtain ⟨a, b, z, hfun, rfl, rfl⟩ := exists_common_face hij h
    rw [hφ, hφ, hfun]

/-- Maps on the faces that agree where two faces meet glue to a map of the boundary. -/
theorem exists_glue_faces (φ : Fin (n + 2) → C(stdSimplex ℝ (Fin (n + 1)), X))
    (hφ : ∀ i j y y', stdSimplex.map (i : Fin (n + 2)).succAbove y =
      stdSimplex.map (j : Fin (n + 2)).succAbove y' → φ i y = φ j y') :
    ∃ f : C({x : stdSimplex ℝ (Fin (n + 2)) | ∃ a, x.1 a = 0}, X),
      ∀ i y, f ⟨faceInclusion i y, i, map_succAbove_apply_self i y⟩ = φ i y := by
  let q : C(Fin (n + 2) × stdSimplex ℝ (Fin (n + 1)),
      {x : stdSimplex ℝ (Fin (n + 2)) | ∃ a, x.1 a = 0}) :=
    ⟨fun p => ⟨faceInclusion p.1 p.2, p.1, map_succAbove_apply_self p.1 p.2⟩,
      continuous_prod_of_discrete_left.2 fun i => (faceInclusion i).continuous.subtype_mk _⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨x, a, ha⟩
    exact ⟨(a, _), Subtype.ext (map_faceProj a x ha)⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  let F : C(Fin (n + 2) × stdSimplex ℝ (Fin (n + 1)), X) :=
    ⟨fun p => φ p.1 p.2, continuous_prod_of_discrete_left.2 fun i => (φ i).continuous⟩
  have hF : Function.FactorsThrough F q := fun p p' h =>
    hφ _ _ _ _ (congrArg Subtype.val h)
  exact ⟨hq.lift F hF, fun i y => DFunLike.congr_fun (hq.lift_comp F hF) (i, y)⟩

/-- Maps on the prisms over the faces that agree where they meet, and with given maps on the two
ends, glue to a map of the boundary of the prism. -/
theorem exists_glue_prism_faces (φ : Fin (n + 2) → C(stdSimplex ℝ (Fin (n + 1)) × I, X))
    (b t : C(stdSimplex ℝ (Fin (n + 2)), X))
    (hφ : ∀ i j y y' s, stdSimplex.map (i : Fin (n + 2)).succAbove y =
      stdSimplex.map (j : Fin (n + 2)).succAbove y' → φ i (y, s) = φ j (y', s))
    (hb : ∀ i y, φ i (y, 0) = b (faceInclusion i y))
    (ht : ∀ i y, φ i (y, 1) = t (faceInclusion i y)) :
    ∃ f : C({p : stdSimplex ℝ (Fin (n + 2)) × I | (∃ a, p.1.1 a = 0) ∨ p.2 = 0 ∨ p.2 = 1}, X),
      (∀ i y s, f ⟨(faceInclusion i y, s), .inl ⟨i, map_succAbove_apply_self i y⟩⟩ = φ i (y, s)) ∧
        (∀ x, f ⟨(x, 0), .inr (.inl rfl)⟩ = b x) ∧ ∀ x, f ⟨(x, 1), .inr (.inr rfl)⟩ = t x := by
  let B := {p : stdSimplex ℝ (Fin (n + 2)) × I | (∃ a, p.1.1 a = 0) ∨ p.2 = 0 ∨ p.2 = 1}
  let q₁ : C(Fin (n + 2) × (stdSimplex ℝ (Fin (n + 1)) × I), B) :=
    ⟨fun p => ⟨(faceInclusion p.1 p.2.1, p.2.2), .inl ⟨p.1, map_succAbove_apply_self p.1 p.2.1⟩⟩,
      continuous_prod_of_discrete_left.2 fun i => Continuous.subtype_mk
        (((faceInclusion i).continuous.comp continuous_fst).prodMk continuous_snd) _⟩
  let q₂ : C(stdSimplex ℝ (Fin (n + 2)), B) :=
    ⟨fun x => ⟨(x, 0), .inr (.inl rfl)⟩, by fun_prop⟩
  let q₃ : C(stdSimplex ℝ (Fin (n + 2)), B) :=
    ⟨fun x => ⟨(x, 1), .inr (.inr rfl)⟩, by fun_prop⟩
  let q : C((Fin (n + 2) × (stdSimplex ℝ (Fin (n + 1)) × I)) ⊕
      (stdSimplex ℝ (Fin (n + 2)) ⊕ stdSimplex ℝ (Fin (n + 2))), B) :=
    ⟨Sum.elim q₁ (Sum.elim q₂ q₃),
      q₁.continuous.sumElim (q₂.continuous.sumElim q₃.continuous)⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨⟨x, s⟩, ⟨a, ha⟩ | hs | hs⟩
    · exact ⟨.inl (a, _, s), Subtype.ext (Prod.ext (map_faceProj a x ha) rfl)⟩
    · exact ⟨.inr (.inl x), Subtype.ext (Prod.ext rfl hs.symm)⟩
    · exact ⟨.inr (.inr x), Subtype.ext (Prod.ext rfl hs.symm)⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  let F : C((Fin (n + 2) × (stdSimplex ℝ (Fin (n + 1)) × I)) ⊕
      (stdSimplex ℝ (Fin (n + 2)) ⊕ stdSimplex ℝ (Fin (n + 2))), X) :=
    ⟨Sum.elim (fun p => φ p.1 p.2) (Sum.elim b t),
      (continuous_prod_of_discrete_left.2 fun i => (φ i).continuous).sumElim
        (b.continuous.sumElim t.continuous)⟩
  have hF : Function.FactorsThrough F q := by
    intro p p' h
    have h1 : (q p).1.1 = (q p').1.1 := by rw [h]
    have h2 : (q p).1.2 = (q p').1.2 := by rw [h]
    rcases p with ⟨i, y, s⟩ | x | x <;> rcases p' with ⟨i', y', s'⟩ | x' | x'
    · obtain rfl : s = s' := h2
      exact hφ _ _ _ _ _ h1
    · obtain rfl : s = 0 := h2
      exact (hb i y).trans (congrArg b h1)
    · obtain rfl : s = 1 := h2
      exact (ht i y).trans (congrArg t h1)
    · obtain rfl : s' = 0 := h2.symm
      exact (congrArg b h1).trans (hb i' y').symm
    · exact congrArg b h1
    · exact absurd h2 zero_ne_one
    · obtain rfl : s' = 1 := h2.symm
      exact (congrArg t h1).trans (ht i' y').symm
    · exact absurd h2 one_ne_zero
    · exact congrArg t h1
  have hl : ∀ p, hq.lift F hF (q p) = F p := DFunLike.congr_fun (hq.lift_comp F hF)
  exact ⟨hq.lift F hF, fun i y s => hl (.inl (i, y, s)), fun x => hl (.inr (.inl x)),
    fun x => hl (.inr (.inr x))⟩

end stdSimplex
