import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Annulus
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.BraneAnnulus
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Identity
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.TwoDiscs
import Canon.AlgebraicTopology.TQFT.OpenClosed.DecoratedSurface.Sanity
import Canon.Bordism.OpenClosed.RestrictedTQFT
import Canon.Lemmas.ComplementaryLemmas.OpenClosedTFT.DiscUnit
import Canon.Lemmas.OpenClosedTFT.ScalarTheory

/-!
Tests for open-closed topological field theories: the graded tensor products and the graded
permutations, the directions and sectors of string boundaries, enumerations, equivalence and
sewing of enumerated surfaces, examples on the closed annulus and on the closed disc, the
trivial theory, the permutations to which the symmetry axiom applies, the degree axiom and the
sewing axiom at work on the annulus between two boundary circles, and a theory with an odd metric,
whose products obey the laws only up to their signs.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory.Sanity

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
open scoped Manifold ContDiff

/-- A degree is `0` or `1`. -/
theorem zmod_two_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  revert e
  decide

section Graded

variable {V : Type} [AddCommGroup V] [Module ℂ V] (G : SuperVectorSpace ℂ V)

/-- The projection onto the part of degree `e` fixes the vectors of degree `e`. -/
theorem parityProj_of_mem {e : ZMod 2} {x : V} (hx : x ∈ G.part e) : parityProj G e x = x := by
  rcases zmod_two_cases e with rfl | rfl
  · simp only [parityProj, if_true]
    exact Submodule.projection_apply_of_mem_left G.isCompl hx
  · simp only [parityProj, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact Submodule.projection_apply_of_mem_left G.isCompl.symm hx

/-- The projection onto the part of degree `e` kills the vectors of the other degree. -/
theorem parityProj_of_mem_of_ne {e e' : ZMod 2} (h : e' ≠ e) {x : V} (hx : x ∈ G.part e) :
    parityProj G e' x = 0 := by
  rcases zmod_two_cases e with rfl | rfl <;> rcases zmod_two_cases e' with rfl | rfl
  · exact absurd rfl h
  · simp only [parityProj, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact Submodule.projection_apply_of_mem_right G.isCompl.symm hx
  · simp only [parityProj, if_true]
    exact Submodule.projection_apply_of_mem_right G.isCompl hx
  · exact absurd rfl h

/-- The projection onto the part of degree `e` takes its values in this part. -/
theorem parityProj_mem (e : ZMod 2) (x : V) : parityProj G e x ∈ G.part e := by
  rcases zmod_two_cases e with rfl | rfl
  · simp only [parityProj, if_true]
    exact Submodule.projection_apply_mem _ _
  · simp only [parityProj, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact Submodule.projection_apply_mem _ _

/-- Each vector is the sum of its even and its odd component. -/
theorem parityProj_zero_add_parityProj_one (x : V) :
    parityProj G 0 x + parityProj G 1 x = x := by
  simp only [parityProj, if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false]
  exact Submodule.projection_add_projection_eq_self G.isCompl x

end Graded

section Tensor

variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i))

/-- A tensor of homogeneous vectors is homogeneous, and its degree is the sum of their
degrees. -/
theorem tprod_mem_tensorPart {d : ι → ZMod 2} {x : ∀ i, V i}
    (hx : ∀ i, x i ∈ (G i).part (d i)) : (⨂ₜ[ℂ] i, x i) ∈ tensorPart G (∑ i, d i) :=
  Submodule.subset_span ⟨d, x, hx, rfl, rfl⟩

/-- Each tensor is the sum of an even and an odd tensor. -/
theorem tensorPart_sup : tensorPart G 0 ⊔ tensorPart G 1 = ⊤ := by
  classical
  rw [eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x = fun i => ∑ a : ZMod 2, parityProj (G i) a (x i) := by
    funext i
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    exact (parityProj_zero_add_parityProj_one (G i) (x i)).symm
  rw [hx, (PiTensorProduct.tprod ℂ).map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hd := tprod_mem_tensorPart G (d := d) (x := fun i => parityProj (G i) (d i) (x i))
    fun i => parityProj_mem (G i) (d i) (x i)
  rcases zmod_two_cases (∑ i, d i) with h | h
  · rw [h] at hd
    exact Submodule.mem_sup_left hd
  · rw [h] at hd
    exact Submodule.mem_sup_right hd

/-- The product of the signs `(-1)^{d i}` is the sign `(-1)^e` of the sum `e` of the degrees
`d i`. -/
theorem prod_sign (d : ι → ZMod 2) :
    (∏ i, if d i = 0 then (1 : ℂ) else -1) = if ∑ i, d i = 0 then 1 else -1 := by
  classical
  have key : ∀ a b : ZMod 2, (if a = 0 then (1 : ℂ) else -1) * (if b = 0 then (1 : ℂ) else -1) =
      if a + b = 0 then 1 else -1 := by
    intro a b
    rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide]
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun i s hi ih => ?_
  rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, key]

/-- The parity operator, which is `1` on even vectors and `-1` on odd ones in each factor,
multiplies a tensor of degree `e` by the sign `(-1)^e`. -/
theorem map_parity_of_mem {e : ZMod 2} {t : ⨂[ℂ] i, V i} (ht : t ∈ tensorPart G e) :
    PiTensorProduct.map (fun i => parityProj (G i) 0 - parityProj (G i) 1) t =
      (if e = 0 then (1 : ℂ) else -1) • t := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => ?_)
    (fun c a _ ha => ?_) ht
  · rintro _ ⟨d, x, hx, rfl, rfl⟩
    rw [PiTensorProduct.map_tprod]
    have h : (fun i => (parityProj (G i) 0 - parityProj (G i) 1) (x i)) =
        fun i => (if d i = 0 then (1 : ℂ) else -1) • x i := by
      funext i
      have hxi := hx i
      rcases zmod_two_cases (d i) with h | h
      · rw [h] at hxi
        rw [h, LinearMap.sub_apply, parityProj_of_mem (G i) hxi,
          parityProj_of_mem_of_ne (G i) (by decide) hxi]
        simp
      · rw [h] at hxi
        rw [h, LinearMap.sub_apply, parityProj_of_mem (G i) hxi,
          parityProj_of_mem_of_ne (G i) (by decide) hxi]
        simp
    rw [h, MultilinearMap.map_smul_univ, prod_sign]
  · rw [map_add, ha, hb, smul_add]
  · rw [map_smul, ha, smul_comm]

/-- No tensor other than zero is both even and odd. -/
theorem tensorPart_inf : tensorPart G 0 ⊓ tensorPart G 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro t ⟨h0, h1⟩
  have e0 := map_parity_of_mem G h0
  have e1 := map_parity_of_mem G h1
  rw [e0] at e1
  simp only [if_true, one_smul, show (1 : ZMod 2) ≠ 0 by decide, if_false, neg_smul] at e1
  have h2 : (2 : ℂ) • t = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 e1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The even and the odd part make the tensor product of graded spaces a graded space. -/
theorem isCompl_tensorPart : IsCompl (tensorPart G 0) (tensorPart G 1) :=
  ⟨disjoint_iff.2 (tensorPart_inf G), codisjoint_iff.2 (tensorPart_sup G)⟩

/-- Two linear maps on a tensor product of graded spaces which agree on the tensors of
homogeneous vectors are equal. -/
theorem ext_of_homogeneous {M : Type} [AddCommGroup M] [Module ℂ M]
    {f g : (⨂[ℂ] i, V i) →ₗ[ℂ] M}
    (h : ∀ (d : ι → ZMod 2) (x : ∀ i, V i), (∀ i, x i ∈ (G i).part (d i)) →
      f (⨂ₜ[ℂ] i, x i) = g (⨂ₜ[ℂ] i, x i)) : f = g := by
  have key : ∀ e, tensorPart G e ≤ LinearMap.eqLocus f g := by
    intro e
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, x, hx, -, rfl⟩
    exact h d x hx
  have htop : LinearMap.eqLocus f g = ⊤ := by
    rw [eq_top_iff, ← tensorPart_sup G]
    exact sup_le (key 0) (key 1)
  exact LinearMap.eqLocus_eq_top.1 htop

end Tensor

section Degree

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {V : ι → Type}
  {V' : κ → Type} {V'' : μ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ j, AddCommGroup (V' j)] [∀ j, Module ℂ (V' j)] [∀ k, AddCommGroup (V'' k)]
  [∀ k, Module ℂ (V'' k)] (G : ∀ i, SuperVectorSpace ℂ (V i))
  (G' : ∀ j, SuperVectorSpace ℂ (V' j)) (G'' : ∀ k, SuperVectorSpace ℂ (V'' k))

/-- The identity has degree zero. -/
theorem hasDegree_id : HasDegree G G LinearMap.id 0 := fun e t ht => by
  rw [add_zero]
  exact ht

/-- The degrees of composable maps add up. -/
theorem hasDegree_comp {f : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] j, V' j}
    {g : (⨂[ℂ] j, V' j) →ₗ[ℂ] ⨂[ℂ] k, V'' k} {δ δ' : ZMod 2} (hf : HasDegree G G' f δ)
    (hg : HasDegree G' G'' g δ') : HasDegree G G'' (g ∘ₗ f) (δ + δ') := fun e t ht => by
  have h := hg _ _ (hf e t ht)
  rwa [add_assoc] at h

/-- A map of degree zero which also has degree one is zero: the degree of a map other than
zero is determined. -/
theorem eq_zero_of_hasDegree {f : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] j, V' j}
    (h0 : HasDegree G G' f 0) (h1 : HasDegree G G' f 1) : f = 0 := by
  have key : ∀ e, tensorPart G e ≤ LinearMap.ker f := by
    intro e t ht
    have a := h0 e t ht
    have b := h1 e t ht
    rw [add_zero] at a
    have hm : f t ∈ tensorPart G' 0 ⊓ tensorPart G' 1 := by
      rcases zmod_two_cases e with rfl | rfl
      · exact ⟨a, by simpa using b⟩
      · exact ⟨by rwa [show (1 : ZMod 2) + 1 = 0 by decide] at b, a⟩
    rw [tensorPart_inf] at hm
    exact hm
  have htop : LinearMap.ker f = ⊤ := by
    rw [eq_top_iff, ← tensorPart_sup G]
    exact sup_le (key 0) (key 1)
  exact LinearMap.ker_eq_top.1 htop

/-- The identity of a tensor product other than zero does not have degree one. -/
theorem not_hasDegree_id_one [Nontrivial (⨂[ℂ] i, V i)] : ¬ HasDegree G G LinearMap.id 1 :=
  fun h => by
    have h0 : (LinearMap.id : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] i, V i) = 0 :=
      eq_zero_of_hasDegree G G (hasDegree_id G) h
    obtain ⟨t, ht⟩ := exists_ne (0 : ⨂[ℂ] i, V i)
    exact ht (by simpa using LinearMap.congr_fun h0 t)

end Degree

section Reindex

variable {n : ℕ} {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (G : ∀ i, SuperVectorSpace ℂ (V i))

/-- The graded permutation on homogeneous vectors: the new factor `i` is the old factor `σ i`,
and the sign is the Koszul sign of the degrees. -/
theorem gradedReindex_tprod (σ : Equiv.Perm (Fin n)) {d : Fin n → ZMod 2} {x : ∀ i, V i}
    (hx : ∀ i, x i ∈ (G i).part (d i)) :
    gradedReindex G σ (⨂ₜ[ℂ] i, x i) = OpenClosedTFT.koszulSign σ d • ⨂ₜ[ℂ] i, x (σ i) := by
  unfold gradedReindex
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, PiTensorProduct.map_tprod]
  rw [Finset.sum_eq_single d]
  · have h : (fun i => parityProj (G i) (d i) (x i)) = x :=
      funext fun i => parityProj_of_mem (G i) (hx i)
    rw [h, PiTensorProduct.reindex_tprod]
    rfl
  · intro d' _ hd
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
    rw [(PiTensorProduct.tprod ℂ).map_coord_zero j
      (parityProj_of_mem_of_ne (G j) hj (hx j)), map_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ d) h

/-- The graded permutation of the identity permutation is the identity. -/
theorem gradedReindex_one :
    gradedReindex G 1 = (LinearMap.id : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] i, V i) := by
  refine ext_of_homogeneous G fun d x hx => ?_
  rw [gradedReindex_tprod G 1 hx]
  have h1 : OpenClosedTFT.koszulSign (1 : Equiv.Perm (Fin n)) d = 1 := by
    unfold OpenClosedTFT.koszulSign
    refine Finset.prod_eq_one fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact absurd hp.2 (not_lt.2 hp.1.le)
  rw [h1, one_smul]
  rfl

/-- The Koszul sign of the exchange of two vectors is `-1` when both are odd and `1`
otherwise. -/
theorem koszulSign_swap (d : Fin 2 → ZMod 2) :
    OpenClosedTFT.koszulSign (Equiv.swap (0 : Fin 2) 1) d = (-1) ^ (d 0 * d 1).val := by
  have h : (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
      p.1 < p.2 ∧ (Equiv.swap (0 : Fin 2) 1).symm p.2 < (Equiv.swap (0 : Fin 2) 1).symm p.1)
        = {(0, 1)} := by
    decide
  rw [OpenClosedTFT.koszulSign, h, Finset.prod_singleton]

/-- Exchanging two odd vectors gives the sign `-1`. -/
theorem gradedReindex_swap_odd {V : Fin 2 → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i)) {x : ∀ i, V i}
    (hx : ∀ i, x i ∈ (G i).part 1) :
    gradedReindex G (Equiv.swap 0 1) (⨂ₜ[ℂ] i, x i) = -⨂ₜ[ℂ] i, x (Equiv.swap 0 1 i) := by
  rw [gradedReindex_tprod G _ (d := fun _ => 1) hx, koszulSign_swap]
  have h1 : ((1 : ZMod 2) * 1).val = 1 := rfl
  rw [h1, pow_one, neg_one_smul]

/-- Exchanging two homogeneous vectors one of which is even gives no sign. -/
theorem gradedReindex_swap_even {V : Fin 2 → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i)) {d : Fin 2 → ZMod 2}
    {x : ∀ i, V i} (hx : ∀ i, x i ∈ (G i).part (d i)) (h : d 0 = 0 ∨ d 1 = 0) :
    gradedReindex G (Equiv.swap 0 1) (⨂ₜ[ℂ] i, x i) = ⨂ₜ[ℂ] i, x (Equiv.swap 0 1 i) := by
  rw [gradedReindex_tprod G _ hx, koszulSign_swap]
  have h1 : (d 0 * d 1).val = 0 := by
    rcases h with h | h <;> simp [h]
  rw [h1, pow_zero, one_smul]

/-- A cyclic permutation of three vectors, two odd ones followed by an even one: the first
vector moves to the last place past an odd and an even vector, which gives the sign `-1`. -/
theorem gradedReindex_finRotate_three {V : Fin 3 → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i)) {x : ∀ i, V i}
    (h0 : x 0 ∈ (G 0).part 1) (h1 : x 1 ∈ (G 1).part 1) (h2 : x 2 ∈ (G 2).part 0) :
    gradedReindex G (finRotate 3) (⨂ₜ[ℂ] i, x i) = -⨂ₜ[ℂ] i, x (finRotate 3 i) := by
  have hx : ∀ i, x i ∈ (G i).part ((![1, 1, 0] : Fin 3 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      p.1 < p.2 ∧ (finRotate 3).symm p.2 < (finRotate 3).symm p.1) = {(0, 1), (0, 2)} := by
    decide
  rw [gradedReindex_tprod G _ hx, OpenClosedTFT.koszulSign, hs, Finset.prod_pair (by decide)]
  have e1 : ((![1, 1, 0] : Fin 3 → ZMod 2) 0 * (![1, 1, 0] : Fin 3 → ZMod 2) 1).val = 1 := rfl
  have e2 : ((![1, 1, 0] : Fin 3 → ZMod 2) 0 * (![1, 1, 0] : Fin 3 → ZMod 2) 2).val = 0 := rfl
  rw [e1, e2, pow_one, pow_zero, mul_one, neg_one_smul]

end Reindex

section Strings

open Skein Skein.HalfPlaneBoundary

variable {L : Type}

/-- No piece runs along the boundary both in the direction of the boundary orientation and
against it: the direction of a piece does not depend on the chart that shows it. -/
theorem not_hasDirection_true_and_false {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 2) W) (p : Piece W) (h : HasDirection o true p)
    (h' : HasDirection o false p) : False :=
  HasDirection.false_of_true_of_false h h'

variable (S : OpenClosedBorderedSurface.{0} L)

/-- A string boundary is not both incoming and outgoing. -/
theorem not_isString_true_and_false {s s' : Option (L × L)} {k : Fin S.n}
    (h : IsString S true s k) (h' : IsString S false s' k) : False :=
  not_hasDirection_true_and_false S.orientation (S.piece k) h.2.1 h'.2.1

/-- A string boundary bears no label. -/
theorem label_eq_none_of_isString {ε : Bool} {s : Option (L × L)} {k : Fin S.n}
    (h : IsString S ε s k) : S.label k = none :=
  h.1

/-- A circle without a label is a closed string boundary: an incoming one when its mark is
`true`, an outgoing one when its mark is `false`; it has the sector `none` only. -/
theorem isString_circle_iff {k : Fin S.n} {C : Set S.W} {δ : Bool}
    (hk : S.piece k = (C, Sum.inl δ)) (ε : Bool) (s : Option (L × L)) :
    IsString S ε s k ↔ S.label k = none ∧ δ = ε ∧ s = none := by
  unfold IsString
  rw [hk]
  constructor
  · rintro ⟨hl, hd, hs⟩
    refine ⟨hl, hd, ?_⟩
    cases s with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      exact absurd hs (Sanity.not_isOpenStringBoundary_of_circle S hk a b)
  · rintro ⟨hl, hd, rfl⟩
    exact ⟨hl, hd, rfl⟩

/-- A string boundary with a sector `(a, b)` is a segment which runs from a curve labelled `a`
to a curve labelled `b`; one with the sector `none` is a circle. -/
theorem piece_of_isString {ε : Bool} {k : Fin S.n} :
    (∀ a b, IsString S ε (some (a, b)) k → S.IsOpenStringBoundary k a b) ∧
      (IsString S ε none k → ∃ C, S.piece k = (C, Sum.inl ε)) := by
  refine ⟨fun a b h => h.2.2, fun h => ?_⟩
  obtain ⟨-, hd, he⟩ := h
  rcases hp : S.piece k with ⟨P, δ | ⟨x, y⟩⟩
  · rw [hp] at hd
    have e : δ = ε := hd
    exact ⟨P, by rw [e]⟩
  · rw [hp] at he
    have hx : x ∈ (∅ : Set S.W) := by
      rw [← show Piece.ends (P, Sum.inr (x, y)) = ∅ from he]
      exact Or.inl rfl
    exact absurd hx (Set.notMem_empty x)

/-- The sector of a string boundary is determined by the boundary. -/
theorem sector_unique_of_isString {ε ε' : Bool} {s s' : Option (L × L)} {k : Fin S.n}
    (h : IsString S ε s k) (h' : IsString S ε' s' k) : s = s' := by
  have key : ∀ (ε₁ ε₂ : Bool) (a b : L), IsString S ε₁ (some (a, b)) k →
      IsString S ε₂ none k → False := by
    intro ε₁ ε₂ a b h1 h2
    obtain ⟨C, hC⟩ := (piece_of_isString S).2 h2
    exact Sanity.not_isOpenStringBoundary_of_circle S hC a b h1.2.2
  cases s with
  | none =>
    cases s' with
    | none => rfl
    | some ab => exact (key ε' ε ab.1 ab.2 h' h).elim
  | some ab =>
    cases s' with
    | none => exact (key ε ε' ab.1 ab.2 h h').elim
    | some ab' =>
      obtain ⟨e1, e2⟩ := Sanity.isOpenStringBoundary_unique S h.2.2 h'.2.2
      rw [Prod.ext e1 e2]

end Strings

section Enumerations

variable {L : Type} (S : OpenClosedBorderedSurface.{0} L)

/-- Listing the incoming string boundaries in another order gives an enumeration again, with
the sectors listed in the new order. -/
theorem isEnumeration_comp_inc {m n : ℕ} {a : Fin m → Option (L × L)}
    {b : Fin n → Option (L × L)} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out) (σ : Equiv.Perm (Fin m)) :
    IsEnumeration S (fun i => a (σ i)) b (fun i => inc (σ i)) out := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.comp σ.injective, h2, fun i => h3 (σ i), h4, fun k s hk => ?_, h6⟩
  obtain ⟨i, rfl⟩ := h5 k s hk
  exact ⟨σ.symm i, by simp⟩

/-- Listing the outgoing string boundaries in another order gives an enumeration again. -/
theorem isEnumeration_comp_out {m n : ℕ} {a : Fin m → Option (L × L)}
    {b : Fin n → Option (L × L)} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out) (τ : Equiv.Perm (Fin n)) :
    IsEnumeration S a (fun j => b (τ j)) inc fun j => out (τ j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2.comp τ.injective, h3, fun j => h4 (τ j), h5, fun k s hk => ?_⟩
  obtain ⟨j, rfl⟩ := h6 k s hk
  exact ⟨τ.symm j, by simp⟩

/-- The incoming string boundaries are exactly the listed ones. -/
theorem mem_range_inc_iff {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n} (h : IsEnumeration S a b inc out)
    (k : Fin S.n) : k ∈ range inc ↔ ∃ s, IsString S true s k := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨a i, h.2.2.1 i⟩
  · rintro ⟨s, hs⟩
    exact h.2.2.2.2.1 k s hs

/-- The numbers of incoming and of outgoing string boundaries are determined by the surface. -/
theorem card_eq_of_isEnumeration {m n m' n' : ℕ} {a : Fin m → Option (L × L)}
    {b : Fin n → Option (L × L)} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    {a' : Fin m' → Option (L × L)} {b' : Fin n' → Option (L × L)} {inc' : Fin m' → Fin S.n}
    {out' : Fin n' → Fin S.n} (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S a' b' inc' out') : m = m' ∧ n = n' := by
  constructor
  · have e : Finset.univ.image inc = Finset.univ.image inc' := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ((mem_range_inc_iff S h k).trans (mem_range_inc_iff S h' k).symm)
    have c := congrArg Finset.card e
    rwa [Finset.card_image_of_injective _ h.1, Finset.card_image_of_injective _ h'.1,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at c
  · have e : Finset.univ.image out = Finset.univ.image out' := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact h'.2.2.2.2.2 _ (b j) (h.2.2.2.1 j)
      · rintro ⟨j, rfl⟩
        exact h.2.2.2.2.2 _ (b' j) (h'.2.2.2.1 j)
    have c := congrArg Finset.card e
    rwa [Finset.card_image_of_injective _ h.2.1, Finset.card_image_of_injective _ h'.2.1,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at c

/-- Two enumerations of the incoming string boundaries of a surface differ by a permutation,
which also carries the sectors of the one to those of the other. -/
theorem exists_perm_of_isEnumeration {m n : ℕ} {a a' : Fin m → Option (L × L)}
    {b b' : Fin n → Option (L × L)} {inc inc' : Fin m → Fin S.n} {out out' : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out) (h' : IsEnumeration S a' b' inc' out') :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, inc' i = inc (σ i)) ∧ ∀ i, a' i = a (σ i) := by
  have hex : ∀ i, ∃ j, inc j = inc' i := fun i =>
    (mem_range_inc_iff S h (inc' i)).2 ⟨a' i, h'.2.2.1 i⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    apply h'.1
    rw [← hf i, ← hf j, hij]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i => (hf i).symm,
    fun i => ?_⟩
  have h1 := h.2.2.1 (f i)
  rw [hf i] at h1
  exact sector_unique_of_isString S (h'.2.2.1 i) h1

end Enumerations

section Equivalence

open Skein

variable {L : Type}

/-- Every enumerated surface is equivalent to itself. -/
theorem isEquivalent_refl (S : OpenClosedBorderedSurface.{0} L) {m n : ℕ}
    (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n) : IsEquivalent S S inc out inc out :=
  ⟨Diffeomorph.refl (𝓡∂ 2) S.W ∞, Manifold.Orientation.preserves_diffeomorph_refl _,
    Equiv.refl _, fun i => ⟨Sanity.map_id (S.piece i), rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- The inverse of a diffeomorphism which matches the pieces and the labels of two surfaces
matches them as well. -/
theorem map_symm_piece {S S' : OpenClosedBorderedSurface.{0} L} (f : S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.W)
    (σ : Fin S.n ≃ Fin S'.n)
    (hσ : ∀ i, (S.piece i).map f = S'.piece (σ i) ∧ S.label i = S'.label (σ i)) (i : Fin S'.n) :
    (S'.piece i).map f.symm = S.piece (σ.symm i) ∧ S'.label i = S.label (σ.symm i) := by
  have h1 := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  refine ⟨?_, h1.2.symm⟩
  rw [← h1.1, Sanity.map_map]
  have h2 : (⇑f.symm ∘ ⇑f : S.W → S.W) = id := funext fun x => f.symm_apply_apply x
  rw [h2, Sanity.map_id]

/-- Equivalence of enumerated surfaces is symmetric. -/
theorem isEquivalent_symm {S S' : OpenClosedBorderedSurface.{0} L} {m n : ℕ}
    {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n} {inc' : Fin m → Fin S'.n}
    {out' : Fin n → Fin S'.n} (h : IsEquivalent S S' inc out inc' out') :
    IsEquivalent S' S inc' out' inc out := by
  obtain ⟨f, hf, σ, hσ, hi, ho⟩ := h
  refine ⟨f.symm, hf.diffeomorph_symm, σ.symm, map_symm_piece f σ hσ, fun i => ?_, fun j => ?_⟩
  · rw [← hi i, Equiv.symm_apply_apply]
  · rw [← ho j, Equiv.symm_apply_apply]

/-- Equivalence of enumerated surfaces is transitive. -/
theorem isEquivalent_trans {S S' S'' : OpenClosedBorderedSurface.{0} L} {m n : ℕ}
    {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n} {inc' : Fin m → Fin S'.n}
    {out' : Fin n → Fin S'.n} {inc'' : Fin m → Fin S''.n} {out'' : Fin n → Fin S''.n}
    (h : IsEquivalent S S' inc out inc' out') (h' : IsEquivalent S' S'' inc' out' inc'' out'') :
    IsEquivalent S S'' inc out inc'' out'' := by
  obtain ⟨f, hf, σ, hσ, hi, ho⟩ := h
  obtain ⟨g, hg, τ, hτ, hi', ho'⟩ := h'
  refine ⟨f.trans g, hf.diffeomorph_trans hg, σ.trans τ, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · refine ⟨?_, (hσ i).2.trans (hτ (σ i)).2⟩
    have h1 : (S.piece i).map (f.trans g) = ((S.piece i).map f).map g :=
      (Sanity.map_map g f _).symm
    rw [h1, (hσ i).1, (hτ (σ i)).1]
    rfl
  · change τ (σ (inc i)) = inc'' i
    rw [hi i, hi' i]
  · change τ (σ (out j)) = out'' j
    rw [ho j, ho' j]

/-- Equivalent enumerated surfaces are the same open-closed surface: forgetting the
enumerations leaves an equivalence of the surfaces. -/
theorem isDiffeomorphic_of_isEquivalent {S S' : OpenClosedBorderedSurface.{0} L} {m n : ℕ}
    {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n} {inc' : Fin m → Fin S'.n}
    {out' : Fin n → Fin S'.n} (h : IsEquivalent S S' inc out inc' out') :
    S.IsDiffeomorphic S' := by
  obtain ⟨f, hf, σ, hσ, -, -⟩ := h
  exact ⟨f, hf, σ, hσ⟩

/-- Conversely, an equivalence of open-closed surfaces carries each pair of lists of pieces of
the first surface to a pair of lists of pieces of the second, and is then an equivalence of
the surfaces with these lists. -/
theorem exists_isEquivalent_of_isDiffeomorphic {S S' : OpenClosedBorderedSurface.{0} L}
    (h : S.IsDiffeomorphic S') {m n : ℕ} (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n) :
    ∃ (inc' : Fin m → Fin S'.n) (out' : Fin n → Fin S'.n),
      IsEquivalent S S' inc out inc' out' := by
  obtain ⟨f, hf, σ, hσ⟩ := h
  exact ⟨fun i => σ (inc i), fun j => σ (out j), f, hf, σ, hσ, fun _ => rfl, fun _ => rfl⟩

/-- An orientation-preserving diffeomorphism keeps the direction of a piece. -/
theorem hasDirection_map {W W' : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 2) W'] [IsManifold (𝓡∂ 2) ∞ W']
    {o : Manifold.Orientation (𝓡∂ 2) W} {o' : Manifold.Orientation (𝓡∂ 2) W'}
    (f : W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ W') (hf : o.Preserves o' f) {ε : Bool} {p : Piece W}
    (h : HasDirection o ε p) : HasDirection o' ε (p.map f) := by
  rcases p with ⟨P, δ | ⟨x, y⟩⟩
  · exact h
  · obtain ⟨ψ, hψ, hr, h0, h1⟩ := h
    have hb : f ⁻¹' (𝓡∂ 2).boundary W' = (𝓡∂ 2).boundary W :=
      IsLocalDiffeomorph.preimage_boundary (by simp) f.isLocalDiffeomorph
    refine ⟨f ∘ ψ, ⟨f.contMDiff.comp hψ.1, fun z => ?_, f.injective.comp_injOn hψ.2.2.1,
      fun z => ?_⟩, ?_, ?_, ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (hf (ψ z)) (hψ.2.1 z)
        (f.mdifferentiable (by simp) _) (hψ.1.mdifferentiable (by simp) z)
    · rw [← hψ.2.2.2 z, ← hb]
      rfl
    · rw [← hr]
      exact range_comp f _
    · change f (ψ _) = if ε then f x else f y
      rw [h0, apply_ite f]
    · change f (ψ _) = if ε then f y else f x
      rw [h1, apply_ite f]

/-- A diffeomorphism which preserves the orientation and matches the pieces and the labels of
two surfaces carries a string boundary to a string boundary with the same direction, incoming
or outgoing, and the same sector. -/
theorem isString_map {S S' : OpenClosedBorderedSurface.{0} L} (f : S.W ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.W)
    (hf : S.orientation.Preserves S'.orientation f) (σ : Fin S.n ≃ Fin S'.n)
    (hσ : ∀ i, (S.piece i).map f = S'.piece (σ i) ∧ S.label i = S'.label (σ i)) {ε : Bool}
    {s : Option (L × L)} {k : Fin S.n} (h : IsString S ε s k) : IsString S' ε s (σ k) := by
  obtain ⟨hl, hd, hs⟩ := h
  refine ⟨(hσ k).2.symm.trans hl, ?_, ?_⟩
  · rw [← (hσ k).1]
    exact hasDirection_map f hf hd
  · cases s with
    | none =>
      change (S'.piece (σ k)).ends = ∅
      rw [← (hσ k).1, Sanity.ends_map, show (S.piece k).ends = ∅ from hs, image_empty]
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨-, I, x, y, hp, ⟨j, hxj, hj⟩, j', hyj, hj'⟩ := hs
      refine ⟨(hσ k).2.symm.trans hl, f '' I, f x, f y, ?_, ⟨σ j, ?_, ?_⟩, σ j', ?_, ?_⟩
      · rw [← (hσ k).1, hp]
        rfl
      · rw [← (hσ j).1, Sanity.carrier_map]
        exact mem_image_of_mem f hxj
      · exact (hσ j).2.symm.trans hj
      · rw [← (hσ j').1, Sanity.carrier_map]
        exact mem_image_of_mem f hyj
      · exact (hσ j').2.symm.trans hj'

/-- An equivalence carries an enumeration of the string boundaries of the first surface to an
enumeration of the string boundaries of the second one, with the same sectors: whether a
string boundary is incoming or outgoing, and its sector, are kept by equivalences. -/
theorem isEnumeration_of_isEquivalent {S S' : OpenClosedBorderedSurface.{0} L} {m n : ℕ}
    {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)} {inc : Fin m → Fin S.n}
    {out : Fin n → Fin S.n} {inc' : Fin m → Fin S'.n} {out' : Fin n → Fin S'.n}
    (h : IsEnumeration S a b inc out) (he : IsEquivalent S S' inc out inc' out') :
    IsEnumeration S' a b inc' out' := by
  obtain ⟨f, hf, σ, hσ, hi, ho⟩ := he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hσ' := map_symm_piece f σ hσ
  refine ⟨fun i j e => ?_, fun i j e => ?_, fun i => ?_, fun j => ?_, fun k s hk => ?_,
    fun k s hk => ?_⟩
  · apply h1
    apply σ.injective
    rw [hi, hi, e]
  · apply h2
    apply σ.injective
    rw [ho, ho, e]
  · rw [← hi i]
    exact isString_map f hf σ hσ (h3 i)
  · rw [← ho j]
    exact isString_map f hf σ hσ (h4 j)
  · obtain ⟨i, hik⟩ := h5 _ s (isString_map f.symm hf.diffeomorph_symm σ.symm hσ' hk)
    exact ⟨i, by rw [← hi i, hik, Equiv.apply_symm_apply]⟩
  · obtain ⟨j, hjk⟩ := h6 _ s (isString_map f.symm hf.diffeomorph_symm σ.symm hσ' hk)
    exact ⟨j, by rw [← ho j, hjk, Equiv.apply_symm_apply]⟩

end Equivalence

section Trivial

variable {L : Type}

/-- The grading of a space all of whose vectors are even. -/
def evenGrading (V : Type) [AddCommGroup V] [Module ℂ V] : SuperVectorSpace ℂ V where
  part e := if e = 0 then ⊤ else ⊥
  isCompl := by
    simp only [if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact isCompl_top_bot

/-- A linear map between tensor products of spaces all of whose vectors are even has degree
zero. -/
theorem hasDegree_zero_of_even {ι κ : Type} [Fintype ι] [Fintype κ] {V : ι → Type}
    {V' : κ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ j, AddCommGroup (V' j)] [∀ j, Module ℂ (V' j)] (G : ∀ i, SuperVectorSpace ℂ (V i))
    (G' : ∀ j, SuperVectorSpace ℂ (V' j)) (hG : ∀ i, (G i).part 1 = ⊥)
    (hG' : ∀ j, (G' j).part 0 = ⊤) (f : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] j, V' j) :
    HasDegree G G' f 0 := by
  have htop : tensorPart G' 0 = ⊤ := by
    rw [eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have h := tprod_mem_tensorPart G' (d := fun _ => 0) (x := x) fun j => by
      rw [hG' j]
      exact Submodule.mem_top
    rwa [Finset.sum_const_zero] at h
  have hbot : ∀ t ∈ tensorPart G 1, t = 0 := by
    intro t ht
    refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht
    · rintro _ ⟨d, x, hx, hd, rfl⟩
      have hex : ∃ i, d i = 1 := by
        by_contra hne
        have h0 : ∀ i, d i = 0 := fun i =>
          (zmod_two_cases (d i)).resolve_right fun h1 => hne ⟨i, h1⟩
        rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_const_zero] at hd
        exact absurd hd (by decide)
      obtain ⟨i, hi⟩ := hex
      have hxi := hx i
      rw [hi, hG i] at hxi
      exact (PiTensorProduct.tprod ℂ).map_coord_zero i ((Submodule.mem_bot ℂ).1 hxi)
    · rw [ha, hb, add_zero]
    · rw [ha, smul_zero]
  intro e t ht
  rw [add_zero]
  rcases zmod_two_cases e with rfl | rfl
  · rw [htop]
    exact Submodule.mem_top
  · rw [hbot t ht, map_zero]
    exact Submodule.zero_mem _

/-- The product of the entries: `x₁ ⊗ ⋯ ⊗ x_m ↦ (x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`. -/
def scalarProduct (m n : ℕ) : (⨂[ℂ] _ : Fin m, ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ :=
  (LinearMap.toSpanSingleton ℂ _ (⨂ₜ[ℂ] _ : Fin n, (1 : ℂ))) ∘ₗ
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ)

/-- The product of the entries on a tensor of numbers. -/
theorem scalarProduct_tprod (m n : ℕ) (x : Fin m → ℂ) :
    scalarProduct m n (⨂ₜ[ℂ] i, x i) = (∏ i, x i) • ⨂ₜ[ℂ] _ : Fin n, (1 : ℂ) := by
  simp [scalarProduct]

/-- The products of the entries compose. -/
theorem scalarProduct_comp (m n p : ℕ) :
    scalarProduct m p = scalarProduct n p ∘ₗ scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m p (⨂ₜ[ℂ] i, x i) = scalarProduct n p (scalarProduct m n (⨂ₜ[ℂ] i, x i))
  rw [scalarProduct_tprod, scalarProduct_tprod, map_smul, scalarProduct_tprod]
  simp

/-- With as many outputs as inputs the product of the entries is the identity. -/
theorem scalarProduct_self (m : ℕ) : scalarProduct m m = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m m (⨂ₜ[ℂ] i, x i) = ⨂ₜ[ℂ] i, x i
  rw [scalarProduct_tprod, ← MultilinearMap.map_smul_univ]
  simp

/-- The Koszul sign of a permutation of even vectors is `1`. -/
theorem koszulSign_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OpenClosedTFT.koszulSign σ (fun _ => 0) = 1 := by
  unfold OpenClosedTFT.koszulSign
  exact Finset.prod_eq_one fun p _ => by simp

/-- The product of the entries does not see a permutation of even inputs. -/
theorem scalarProduct_comp_gradedReindex (m n : ℕ) (σ : Equiv.Perm (Fin m)) :
    scalarProduct m n ∘ₗ gradedReindex (fun _ : Fin m => evenGrading ℂ) σ =
      scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m n (gradedReindex (fun _ : Fin m => evenGrading ℂ) σ (⨂ₜ[ℂ] i, x i)) =
    scalarProduct m n (⨂ₜ[ℂ] i, x i)
  rw [gradedReindex_tprod (fun _ : Fin m => evenGrading ℂ) σ (d := fun _ => 0)
    (fun i => Submodule.mem_top), koszulSign_zero, one_smul, scalarProduct_tprod,
    scalarProduct_tprod, Equiv.prod_comp σ x]

/-- The tensor `1 ⊗ ⋯ ⊗ 1` of even vectors is fixed by every permutation of its factors. -/
theorem gradedReindex_comp_scalarProduct (m n : ℕ) (τ : Equiv.Perm (Fin n)) :
    scalarProduct m n =
      gradedReindex (fun _ : Fin n => evenGrading ℂ) τ ∘ₗ scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m n (⨂ₜ[ℂ] i, x i) =
    gradedReindex (fun _ : Fin n => evenGrading ℂ) τ (scalarProduct m n (⨂ₜ[ℂ] i, x i))
  rw [scalarProduct_tprod, map_smul, gradedReindex_tprod (fun _ : Fin n => evenGrading ℂ) τ
    (d := fun _ => 0) (fun i => Submodule.mem_top), koszulSign_zero, one_smul]

/-- The trivial theory: every state space is the line `ℂ`, all of whose vectors are even, and
the product of every surface multiplies its entries: all the amplitudes are `1`. -/
def trivial (L : Type) : OpenClosedTopologicalFieldTheory.{0} L where
  H _ := ℂ
  grading _ := evenGrading ℂ
  Φ {m n _ _} _ {_ _} _ := scalarProduct m n
  Φ_congr _ _ _ := rfl
  union {_ _ _ _ a₁ b₁ a₂ b₂ _ _ _ _ _ _ _ _ _} _ _ _ _ :=
    ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _,
      .inl (scalarProduct_comp_joinTensors a₁ b₁ a₂ b₂)⟩
  degree_one _ _ _ := hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _
  degree_metric _ := ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _⟩
  sewing _ _ _ _ := .inl (scalarProduct_comp _ _ _)
  perm_in σ _ _ _ := .inl (scalarProduct_comp_gradedReindex _ _ σ)
  perm_out τ _ _ _ := .inl (gradedReindex_comp_scalarProduct _ _ τ)
  normalization _ _ := scalarProduct_self _

/-- **Example.**  In the trivial theory the bulk state space and every boundary state space is
the line `ℂ`, and all its vectors are even. -/
theorem trivial_H (s : Option (L × L)) :
    (trivial L).H s = ℂ ∧ ((trivial L).grading s).part 0 = ⊤ ∧
      ((trivial L).grading s).part 1 = ⊥ :=
  ⟨rfl, rfl, rfl⟩

/-- **Example.**  For any labels there is a theory with even metrics none of whose state spaces is
zero: the four axioms contradict neither each other nor the states. -/
theorem exists_nontrivial (L : Type) : ∃ T : OpenClosedTopologicalFieldTheory.{0} L,
    ¬ ComplementaryLemmas.OpenClosedTFT.HasOddMetric T.grading T.Φ ∧ ∀ s, Nontrivial (T.H s) :=
  ⟨trivial L, fun ⟨_, _, _, _, _, _, h⟩ =>
    h (hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _),
    fun _ => (inferInstance : Nontrivial ℂ)⟩

/-- **Example.**  The products of the trivial theory multiply the entries, whatever the
surface. -/
theorem trivial_Φ_tprod {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out) (x : Fin m → ℂ) :
    (trivial L).Φ S h (⨂ₜ[ℂ] i, x i) = (∏ i, x i) • ⨂ₜ[ℂ] _ : Fin n, (1 : ℂ) :=
  scalarProduct_tprod m n x

/-- **Example.**  All the amplitudes of the trivial theory are `1`: the correlator of a
surface all of whose string boundaries are incoming takes the value `1` on the states `1`. -/
theorem trivial_amplitude {m : ℕ} {a : Fin m → Option (L × L)} {b : Fin 0 → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin 0 → Fin S.n}
    (h : IsEnumeration S a b inc out) :
    PiTensorProduct.isEmptyEquiv (Fin 0)
      ((trivial L).Φ S h (⨂ₜ[ℂ] _ : Fin m, (1 : ℂ))) = 1 := by
  rw [trivial_Φ_tprod S h fun _ => 1, Finset.prod_const_one, one_smul]
  exact PiTensorProduct.isEmptyEquiv_apply_tprod _ _

end Trivial

section Sewing

variable {L : Type}

/-- Two boundary-sector curves through one point bear the same label. -/
theorem label_eq_of_mem (S : OpenClosedBorderedSurface.{0} L) {z : S.W} {k₁ k₂ : Fin S.n}
    {a a' : L} (h₁ : z ∈ (S.piece k₁).carrier) (h₂ : z ∈ (S.piece k₂).carrier)
    (hk₁ : S.label k₁ = some a) (hk₂ : S.label k₂ = some a') : a = a' := by
  by_cases e : k₁ = k₂
  · subst e
    exact Option.some.inj (hk₁.symm.trans hk₂)
  · exact (Set.disjoint_left.1 (Sanity.disjoint_of_label_eq_some S e hk₁ hk₂) h₁ h₂).elim

/-- **Sewing joins open string boundaries with the same labels.**  When the `k`-th outgoing
string boundary of the first surface, an open string boundary from `a` to `b`, is sewn to the
`k`-th incoming string boundary of the second, an open string boundary from `a'` to `b'`, then
`a = a'` and `b = b'`. -/
theorem sector_eq_of_isSewing {S₁ S₂ S : OpenClosedBorderedSurface.{0} L} {m n p : ℕ}
    {inc₁ : Fin m → Fin S₁.n} {out₁ : Fin n → Fin S₁.n} {inc₂ : Fin n → Fin S₂.n}
    {out₂ : Fin p → Fin S₂.n} {inc : Fin m → Fin S.n} {out : Fin p → Fin S.n}
    (h : IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) (k : Fin n) {a b a' b' : L}
    (h₁ : S₁.IsOpenStringBoundary (out₁ k) a b) (h₂ : S₂.IsOpenStringBoundary (inc₂ k) a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨j₁, j₂, -, -, -, -, -, -, -, -, hseam, -, -, hl₁, hl₂⟩ := h
  obtain ⟨-, I₁, x₁, y₁, hp₁, ⟨i₁, hx₁, hi₁⟩, i₁', hy₁, hi₁'⟩ := h₁
  obtain ⟨-, I₂, x₂, y₂, hp₂, ⟨i₂, hx₂, hi₂⟩, i₂', hy₂, hi₂'⟩ := h₂
  obtain ⟨ex, ey⟩ := (hseam k).2 I₁ x₁ y₁ I₂ x₂ y₂ hp₁ hp₂
  constructor
  · obtain ⟨k₁, hk₁, hsub₁⟩ := hl₁ i₁ a hi₁
    obtain ⟨k₂, hk₂, hsub₂⟩ := hl₂ i₂ a' hi₂
    have z2 : j₁ x₁ ∈ (S.piece k₂).carrier := by
      rw [ex]
      exact hsub₂ (mem_image_of_mem j₂ hx₂)
    exact label_eq_of_mem S (hsub₁ (mem_image_of_mem j₁ hx₁)) z2 hk₁ hk₂
  · obtain ⟨k₁, hk₁, hsub₁⟩ := hl₁ i₁' b hi₁'
    obtain ⟨k₂, hk₂, hsub₂⟩ := hl₂ i₂' b' hi₂'
    have z2 : j₁ y₁ ∈ (S.piece k₂).carrier := by
      rw [ey]
      exact hsub₂ (mem_image_of_mem j₂ hy₂)
    exact label_eq_of_mem S (hsub₁ (mem_image_of_mem j₁ hy₁)) z2 hk₁ hk₂

/-- The incoming closed string boundaries of a sewn surface are those of the first surface,
with their orientations. -/
theorem piece_inc_of_isSewing {S₁ S₂ S : OpenClosedBorderedSurface.{0} L} {m n p : ℕ}
    {inc₁ : Fin m → Fin S₁.n} {out₁ : Fin n → Fin S₁.n} {inc₂ : Fin n → Fin S₂.n}
    {out₂ : Fin p → Fin S₂.n} {inc : Fin m → Fin S.n} {out : Fin p → Fin S.n}
    (h : IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) (i : Fin m) {C : Set S₁.W} {δ : Bool}
    (hC : S₁.piece (inc₁ i) = (C, Sum.inl δ)) : ∃ C', S.piece (inc i) = (C', Sum.inl δ) := by
  obtain ⟨j₁, j₂, -, -, -, -, -, -, -, -, -, hin, -⟩ := h
  exact ⟨j₁ '' C, by rw [hin i, hC]; rfl⟩

end Sewing

section Examples

open Surface.CutExamples OpenClosedAnnulus

/-- **The cylinder.**  A surface homeomorphic to `circle × [0, 1]` with one incoming closed
string boundary, a circle which bears the orientation of the boundary, and one outgoing closed
string boundary, a circle which bears the opposite orientation. -/
theorem exists_isEnumeration_cylinder (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n) (C₀ C₁ : Set S.W),
      Nonempty (S.W ≃ₜ Circle × unitInterval) ∧ S.piece (inc 0) = (C₀, Sum.inl true) ∧
      S.piece (out 0) = (C₁, Sum.inl false) ∧
      IsEnumeration S (fun _ => none) (fun _ => none) inc out :=
  ⟨twoCircles ![true, false] ![none, none], (![0] : Fin 1 → Fin 2), (![1] : Fin 1 → Fin 2),
    range annulusPt, range annulusTopPt, ⟨annulusHomeomorph⟩, rfl, rfl, isEnumeration_cylinder⟩

/-- **The surface of a topological metric.**  A surface homeomorphic to `circle × [0, 1]`
with two incoming closed string boundaries and no outgoing string boundary. -/
theorem exists_isEnumeration_two_incoming (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n),
      Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
      IsEnumeration S (fun _ => none) (fun _ => none) inc out :=
  ⟨twoCircles ![true, true] ![none, none], (![0, 1] : Fin 2 → Fin 2),
    (Fin.elim0 : Fin 0 → Fin 2), ⟨annulusHomeomorph⟩, isEnumeration_twoIncoming⟩

/-- **A closed boundary-sector curve is not a string boundary.**  A surface with one incoming
closed string boundary and no outgoing one, whose other boundary circle bears a label and the
orientation opposite to that of the boundary. -/
theorem exists_isEnumeration_closed_sector (L : Type) (c : L) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 1 → Fin S.n) (out : Fin 0 → Fin S.n)
      (k : Fin S.n) (C : Set S.W),
      IsEnumeration S (fun _ => none) (fun _ => none) inc out ∧ S.label k = some c ∧
      S.piece k = (C, Sum.inl false) := by
  refine ⟨twoCircles ![true, false] ![none, some c], (![0] : Fin 1 → Fin 2),
    (Fin.elim0 : Fin 0 → Fin 2), (1 : Fin 2), range annulusTopPt, ?_, rfl, rfl⟩
  refine isEnumeration_twoCircles _ _ _ _ (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    exact ⟨rfl, rfl⟩
  · intro j
    exact j.elim0
  · intro k hk _
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd hk (by simp)
  · intro k hk hk'
    fin_cases k
    · exact absurd hk' (by simp)
    · exact absurd hk (by simp)

/-- **Open strings.**  A surface with one incoming and one outgoing open string boundary, both
with the sector `(false, true)`: the incoming one runs from a curve labelled `false` to a curve
labelled `true`, and from no curve labelled `true` to a curve labelled `false`. -/
theorem exists_isEnumeration_open :
    ∃ (S : OpenClosedBorderedSurface.{0} Bool) (inc out : Fin 1 → Fin S.n),
      IsEnumeration S (fun _ => some (false, true)) (fun _ => some (false, true)) inc out ∧
      (∀ a b, S.IsOpenStringBoundary (inc 0) a b → a = false ∧ b = true) ∧
      inc 0 ≠ out 0 := by
  have h0 := isString_openStrings_zero true false (some true) true
  have h2 := isString_openStrings_two true false (some true) true
  refine ⟨openStrings true false (some true) true, (![0] : Fin 1 → Fin 5),
    (![2] : Fin 1 → Fin 5), ⟨Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, ?_, ?_, ?_, ?_⟩, fun a b hab => ?_,
    show (0 : Fin 5) ≠ 2 by decide⟩
  · intro i
    fin_cases i
    exact h0
  · intro j
    fin_cases j
    exact h2
  · intro k s hk
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact (not_isString_true_and_false _ hk h2).elim
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
  · intro k s hk
    fin_cases k
    · exact (not_isString_true_and_false _ h0 hk).elim
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact ⟨0, rfl⟩
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
  · obtain ⟨e1, e2⟩ := Sanity.isOpenStringBoundary_unique _ hab h0.2.2
    exact ⟨e1, e2⟩

/-- **Direction of a segment.**  On the closed annulus the segment of the circle `circle × {0}`
from the angle `0` to the angle `1` runs along the boundary orientation, which on this circle
is the direction of increasing angle, and not against it. -/
theorem hasDirection_annulusEdge_zero_one :
    HasDirection annulusOrientation true
        (annulusEdge 0 1, Sum.inr (annulusPt 0, annulusPt 1)) ∧
      ¬ HasDirection annulusOrientation false
        (annulusEdge 0 1, Sum.inr (annulusPt 0, annulusPt 1)) := by
  have h := hasDirection_annulusEdge (t₀ := 0) (t₁ := 1) (by norm_num) (by norm_num)
  exact ⟨h, fun h' => not_hasDirection_true_and_false _ _ h h'⟩

/-- **Sewing.**  Two cylinders sewn along a closed string boundary give a cylinder: a surface
`S` homeomorphic to `circle × [0, 1]`, with one incoming and one outgoing closed string
boundary, which is the surface `S` sewn onto the surface `S`. -/
theorem exists_isSewing_cylinder (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n) (C₀ C₁ : Set S.W),
      Nonempty (S.W ≃ₜ Circle × unitInterval) ∧ S.piece (inc 0) = (C₀, Sum.inl true) ∧
      S.piece (out 0) = (C₁, Sum.inl false) ∧
      IsEnumeration S (fun _ => none) (fun _ => none) inc out ∧
      IsSewing S S S inc out inc out inc out :=
  ⟨twoCircles ![true, false] ![none, none], (![0] : Fin 1 → Fin 2), (![1] : Fin 1 → Fin 2),
    range annulusPt, range annulusTopPt, ⟨annulusHomeomorph⟩, rfl, rfl, isEnumeration_cylinder,
    isSewing_cylinder⟩

/-- **Incoming and outgoing are not exchangeable.**  The cylinder with its incoming and its
outgoing string boundary exchanged is not equivalent to the cylinder. -/
theorem exists_not_isEquivalent_exchange (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n),
      IsEnumeration S (fun _ => none) (fun _ => none) inc out ∧
      ¬ IsEquivalent S S inc out out inc := by
  refine ⟨twoCircles ![true, false] ![none, none], (![0] : Fin 1 → Fin 2),
    (![1] : Fin 1 → Fin 2), isEnumeration_cylinder, ?_⟩
  rintro ⟨f, -, σ, hσ, hi, -⟩
  have h1 := (hσ (0 : Fin 2)).1
  have h2 : σ (0 : Fin 2) = (1 : Fin 2) := hi 0
  rw [h2] at h1
  have h3 := congrArg Prod.snd h1
  exact absurd h3 (by simp [twoCircles, circlePiece, Piece.map])

/-- **The order of an enumeration matters.**  A surface with an incoming open string boundary
and an incoming closed string boundary, which is not equivalent to itself with these two listed
in the other order. -/
theorem exists_not_isEquivalent_order :
    ∃ (S : OpenClosedBorderedSurface.{0} Bool) (inc : Fin 2 → Fin S.n) (out : Fin 1 → Fin S.n),
      IsEnumeration S ![some (false, true), none] (fun _ => some (false, true)) inc out ∧
      ¬ IsEquivalent S S inc out (fun i => inc (Equiv.swap 0 1 i)) out := by
  have h0 := isString_openStrings_zero true false none true
  have h2 := isString_openStrings_two true false none true
  have h4 : ∀ (ε : Bool) (s : Option (Bool × Bool)),
      IsString (openStrings true false none true) ε s (4 : Fin 5) ↔
        (none : Option Bool) = none ∧ true = ε ∧ s = none :=
    isString_circle_iff (openStrings true false none true) (k := (4 : Fin 5)) rfl
  have hinj : Function.Injective (![0, 4] : Fin 2 → Fin 5) := by decide
  refine ⟨openStrings true false none true, (![0, 4] : Fin 2 → Fin 5), (![2] : Fin 1 → Fin 5),
    ⟨hinj, Function.injective_of_subsingleton _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact h0
    · exact (h4 true none).2 ⟨rfl, rfl, rfl⟩
  · intro j
    fin_cases j
    exact h2
  · intro k s hk
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact (not_isString_true_and_false _ hk h2).elim
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact ⟨1, rfl⟩
  · intro k s hk
    fin_cases k
    · exact (not_isString_true_and_false _ h0 hk).elim
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact ⟨0, rfl⟩
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact absurd ((h4 false s).1 hk).2.1 (by decide)
  · rintro ⟨f, -, σ, hσ, hi, -⟩
    have h1 := (hσ (0 : Fin 5)).1
    have e : σ (0 : Fin 5) = (4 : Fin 5) := hi 0
    rw [e] at h1
    have h3 := congrArg Prod.snd h1
    exact absurd h3 (by simp [openStrings, stringPiece, Piece.map])

end Examples

section Identity

open Surface.CutExamples OpenClosedAnnulus

variable {L : Type} (S : OpenClosedBorderedSurface.{0} L)

/-- **The cylinder is an identity.**  With one incoming and one outgoing closed string
boundary, the surface is an identity of the sewing category exactly when it is homeomorphic to
`circle × [0, 1]`. -/
theorem isIdentity_closed_iff (inc out : Fin 1 → Fin S.n) :
    IsIdentity S (fun _ => none) inc out ↔ Nonempty (S.W ≃ₜ Circle × unitInterval) := by
  constructor
  · rintro ⟨U, -, -, hcov, hU⟩
    have h3 : Nonempty (U 0 ≃ₜ Circle × unitInterval) := (hU 0).2.2
    obtain ⟨e⟩ := h3
    have hU0 : U 0 = univ := eq_univ_of_forall fun x => by
      have hx : x ∈ ⋃ i, U i := hcov ▸ mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rwa [Subsingleton.elim i 0] at hi
    exact ⟨((Homeomorph.Set.univ S.W).symm.trans (Homeomorph.setCongr hU0.symm)).trans e⟩
  · rintro ⟨e⟩
    exact ⟨fun _ => univ, fun _ => isClopen_univ,
      fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _,
      fun i => ⟨subset_univ _, subset_univ _, ⟨(Homeomorph.Set.univ S.W).trans e⟩⟩⟩

/-- **The half-strip is an identity.**  With one incoming and one outgoing open string
boundary, the surface is an identity of the sewing category exactly when it is homeomorphic to
the disc `[0, 1] × [0, 1]`. -/
theorem isIdentity_open_iff (ab : L × L) (inc out : Fin 1 → Fin S.n) :
    IsIdentity S (fun _ => some ab) inc out ↔ Nonempty (S.W ≃ₜ unitInterval × unitInterval) := by
  constructor
  · rintro ⟨U, -, -, hcov, hU⟩
    have h3 : Nonempty (U 0 ≃ₜ unitInterval × unitInterval) := (hU 0).2.2
    obtain ⟨e⟩ := h3
    have hU0 : U 0 = univ := eq_univ_of_forall fun x => by
      have hx : x ∈ ⋃ i, U i := hcov ▸ mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rwa [Subsingleton.elim i 0] at hi
    exact ⟨((Homeomorph.Set.univ S.W).symm.trans (Homeomorph.setCongr hU0.symm)).trans e⟩
  · rintro ⟨e⟩
    exact ⟨fun _ => univ, fun _ => isClopen_univ,
      fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _,
      fun i => ⟨subset_univ _, subset_univ _, ⟨(Homeomorph.Set.univ S.W).trans e⟩⟩⟩

/-- **The identity of the empty product.**  A surface without string boundaries is an identity
of the sewing category exactly when it is empty. -/
theorem isIdentity_zero_iff (a : Fin 0 → Option (L × L)) (inc out : Fin 0 → Fin S.n) :
    IsIdentity S a inc out ↔ IsEmpty S.W := by
  constructor
  · rintro ⟨U, -, -, hcov, -⟩
    refine ⟨fun x => ?_⟩
    have hx : x ∈ ⋃ i, U i := hcov ▸ mem_univ x
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  · intro h
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      eq_univ_of_forall fun x => isEmptyElim x, fun i => i.elim0⟩

/-- Each part of an identity is connected and not empty. -/
theorem isConnected_of_isIdentity {m : ℕ} {a : Fin m → Option (L × L)} {inc out : Fin m → Fin S.n}
    {U : Fin m → Set S.W}
    (hU : ∀ i, (S.piece (inc i)).carrier ⊆ U i ∧ (S.piece (out i)).carrier ⊆ U i ∧
      match a i with
      | none => Nonempty (U i ≃ₜ Circle × unitInterval)
      | some _ => Nonempty (U i ≃ₜ unitInterval × unitInterval)) (i : Fin m) :
    IsConnected (U i) := by
  have h3 := (hU i).2.2
  split at h3
  · obtain ⟨e⟩ := h3
    have : ConnectedSpace (U i) := e.symm.surjective.connectedSpace e.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  · obtain ⟨e⟩ := h3
    have : ConnectedSpace (U i) := e.symm.surjective.connectedSpace e.symm.continuous
    exact isConnected_iff_connectedSpace.2 this

/-- **An identity has one component for each place.**  A connected surface is not an identity
for two or more places. -/
theorem not_isIdentity_of_preconnectedSpace [PreconnectedSpace S.W] {m : ℕ} (hm : 2 ≤ m)
    (a : Fin m → Option (L × L)) (inc out : Fin m → Fin S.n) : ¬ IsIdentity S a inc out := by
  rintro ⟨U, hclopen, hdisj, -, hU⟩
  have h0 := (hclopen ⟨0, by omega⟩).eq_univ (isConnected_of_isIdentity S hU ⟨0, by omega⟩).nonempty
  have h1 := (hclopen ⟨1, by omega⟩).eq_univ (isConnected_of_isIdentity S hU ⟨1, by omega⟩).nonempty
  have hd := hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  rw [h0, h1] at hd
  obtain ⟨x, -⟩ := (isConnected_of_isIdentity S hU ⟨0, by omega⟩).nonempty
  exact Set.disjoint_left.1 hd (mem_univ x) (mem_univ x)

/-- **The empty surface** has no string boundaries, and it is the identity of the empty
product. -/
theorem exists_isIdentity_empty (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 0 → Fin S.n),
      IsEnumeration S (fun i => i.elim0) (fun i => i.elim0) inc out ∧
      IsIdentity S (fun i => i.elim0) inc out :=
  ⟨emptySurface L, Fin.elim0, Fin.elim0, isEnumeration_emptySurface L _ _ _ _,
    (isIdentity_zero_iff _ _ _ _).2 inferInstance⟩

/-- **Two disjoint cylinders.**  Listed so that the two outgoing closed string boundaries lie
on the cylinders of the incoming ones with the other places, the surface is no identity of the
sewing category; with the outgoing string boundaries listed in the other order it is one. -/
theorem exists_not_isIdentity_exchange (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 2 → Fin S.n),
      IsEnumeration S (fun _ => none) (fun _ => none) inc out ∧
      ¬ IsIdentity S (fun _ => none) inc out ∧
      IsIdentity S (fun _ => none) inc fun j => out (Equiv.swap 0 1 j) := by
  refine ⟨twoCylinders L, (![0, 2] : Fin 2 → Fin 4), (![3, 1] : Fin 2 → Fin 4),
    isEnumeration_twoCylinders _ (Or.inr rfl), not_isIdentity_twoCylinders_exchange, ?_⟩
  have h : (fun j => (![3, 1] : Fin 2 → Fin 4) (Equiv.swap 0 1 j)) = ![1, 3] := by decide
  rw [h]
  exact isIdentity_twoCylinders

end Identity

section Theory

open ComplementaryLemmas.OpenClosedTFT

variable {L : Type} (T : OpenClosedTopologicalFieldTheory.{0} L)

/-- **The axioms forbid rescaling.**  There is no theory with a bulk state space other than
zero whose cylinders all give `c` times the identity, for a scalar `c` other than `1`; for `c = 0`,
no such theory has vanishing products. -/
theorem not_exists_cylinder_smul (L : Type) (c : ℂ) (hc : c ≠ 1) :
    ¬ ∃ T : OpenClosedTopologicalFieldTheory.{0} L, Nontrivial (T.H none) ∧
      ∀ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
        (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
        Nonempty (S.W ≃ₜ Circle × unitInterval) → T.Φ S h = c • LinearMap.id := by
  rintro ⟨T, hnt, hall⟩
  obtain ⟨S, inc, out, -, -, hS, -, -, h⟩ := exists_isEnumeration_cylinder L
  have e1 := T.normalization h ((isIdentity_closed_iff S inc out).2 hS)
  have hN : Nontrivial (⨂[ℂ] _ : Fin 1, T.H none) :=
    (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => T.H none)
      (0 : Fin 1)).toEquiv.nontrivial
  obtain ⟨t, ht⟩ := exists_ne (0 : ⨂[ℂ] _ : Fin 1, T.H none)
  have e2 : T.Φ S h t = c • t := LinearMap.congr_fun (hall S inc out h hS) t
  have e3 : c • t = t := e2.symm.trans (LinearMap.congr_fun e1 t)
  rcases smul_eq_zero.1 ((sub_smul _ _ t).trans (sub_eq_zero.2 (e3.trans (one_smul ℂ t).symm)))
    with h0 | h0
  · exact hc (sub_eq_zero.1 h0)
  · exact ht h0

/-- **The cylinder gives the identity** of the bulk state space. -/
theorem Φ_cylinder {S : OpenClosedBorderedSurface.{0} L} {inc out : Fin 1 → Fin S.n}
    (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out)
    (hS : Nonempty (S.W ≃ₜ Circle × unitInterval)) : T.Φ S h = LinearMap.id :=
  T.normalization h ((isIdentity_closed_iff S inc out).2 hS)

/-- **The half-strip gives the identity** of the state space of the open string from `a` to
`b`. -/
theorem Φ_halfStrip (a b : L) {S : OpenClosedBorderedSurface.{0} L} {inc out : Fin 1 → Fin S.n}
    (h : IsEnumeration S (fun _ => some (a, b)) (fun _ => some (a, b)) inc out)
    (hS : Nonempty (S.W ≃ₜ unitInterval × unitInterval)) : T.Φ S h = LinearMap.id :=
  T.normalization h ((isIdentity_open_iff S (a, b) inc out).2 hS)

/-- **The empty surface gives the identity** of the empty tensor product, the number `1`. -/
theorem Φ_empty {S : OpenClosedBorderedSurface.{0} L} [IsEmpty S.W]
    {a : Fin 0 → Option (L × L)} {inc out : Fin 0 → Fin S.n}
    (h : IsEnumeration S a a inc out) : T.Φ S h = LinearMap.id :=
  T.normalization h ((isIdentity_zero_iff S a inc out).2 inferInstance)

/-- **Two disjoint cylinders give the identity** of the tensor square of the bulk state
space. -/
theorem Φ_twoCylinders (x : Fin 2 → T.H none) :
    T.Φ (OpenClosedAnnulus.twoCylinders L)
      (OpenClosedAnnulus.isEnumeration_twoCylinders ![1, 3] (Or.inl rfl)) (⨂ₜ[ℂ] i, x i) =
      ⨂ₜ[ℂ] i, x i := by
  rw [T.normalization _ OpenClosedAnnulus.isIdentity_twoCylinders]
  rfl

/-- Equivalent enumerated surfaces have the same product; the enumeration of the second
surface is the one carried along. -/
theorem Φ_eq_of_isEquivalent {S S' : OpenClosedBorderedSurface.{0} L} {m n : ℕ}
    {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)} {inc : Fin m → Fin S.n}
    {out : Fin n → Fin S.n} {inc' : Fin m → Fin S'.n} {out' : Fin n → Fin S'.n}
    (h : IsEnumeration S a b inc out) (he : IsEquivalent S S' inc out inc' out') :
    T.Φ S h = T.Φ S' (isEnumeration_of_isEquivalent h he) :=
  T.Φ_congr h _ he

/-! The other laws hold exactly if all metrics are even. -/

variable (hT : ¬ HasOddMetric T.grading T.Φ)

include hT

/-- **Two cylinders which exchange the places give the graded exchange.**  On two disjoint
cylinders whose outgoing closed string boundaries are listed in the other order, the product of
two homogeneous states is the product of the two states in the other order, with the sign `-1`
when both are odd. -/
theorem Φ_twoCylinders_exchange {d : Fin 2 → ZMod 2} {x : Fin 2 → T.H none}
    (hx : ∀ i, x i ∈ (T.grading none).part (d i)) :
    T.Φ (OpenClosedAnnulus.twoCylinders L)
      (OpenClosedAnnulus.isEnumeration_twoCylinders ![3, 1] (Or.inr rfl)) (⨂ₜ[ℂ] i, x i) =
      (-1 : ℂ) ^ (d 0 * d 1).val • ⨂ₜ[ℂ] i, x (Equiv.swap 0 1 i) := by
  have key : ∀ (out' : Fin 2 → Fin 4)
      (h' : IsEnumeration (OpenClosedAnnulus.twoCylinders L) (fun _ : Fin 2 => none)
        (fun _ : Fin 2 => none) (![0, 2] : Fin 2 → Fin 4) out'),
      out' = (fun j => (![1, 3] : Fin 2 → Fin 4) (Equiv.swap 0 1 j)) →
      T.Φ (OpenClosedAnnulus.twoCylinders L) h' =
        gradedReindex (fun _ : Fin 2 => T.grading none) (Equiv.swap 0 1) ∘ₗ
          T.Φ (OpenClosedAnnulus.twoCylinders L)
            (OpenClosedAnnulus.isEnumeration_twoCylinders ![1, 3] (Or.inl rfl)) := by
    intro out' h' e
    subst e
    exact (T.perm_out (b := fun _ : Fin 2 => none) (Equiv.swap 0 1) _ h'
      (Or.inl fun j hj => Bool.noConfusion hj)).eq hT
  rw [key _ _ (by decide), LinearMap.comp_apply, Φ_twoCylinders T,
    gradedReindex_tprod (fun _ : Fin 2 => T.grading none) (Equiv.swap 0 1) hx, koszulSign_swap]

/-- **Exchange of two incoming closed strings.**  Listing two incoming closed string
boundaries in the other order changes the product by the exchange of the two states, with the
sign `-1` when both are odd. -/
theorem Φ_swap_inc {S : OpenClosedBorderedSurface.{0} L} {n : ℕ} {b : Fin n → Option (L × L)}
    {inc : Fin 2 → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S (fun _ => none) b inc out) {d : Fin 2 → ZMod 2}
    {x : Fin 2 → T.H none} (hx : ∀ i, x i ∈ (T.grading none).part (d i)) :
    T.Φ S h (⨂ₜ[ℂ] i, x i) = (-1 : ℂ) ^ (d 0 * d 1).val •
      T.Φ S (isEnumeration_comp_inc S h (Equiv.swap 0 1)) (⨂ₜ[ℂ] i, x (Equiv.swap 0 1 i)) := by
  have hp := (T.perm_in (Equiv.swap 0 1) h (isEnumeration_comp_inc S h (Equiv.swap 0 1))
    (Or.inl fun i hi => Bool.noConfusion hi)).eq hT
  have hp' := LinearMap.congr_fun hp (⨂ₜ[ℂ] i, x i)
  rw [← hp', LinearMap.comp_apply,
    gradedReindex_tprod (fun _ : Fin 2 => T.grading none) (Equiv.swap 0 1) hx, koszulSign_swap,
    map_smul]

/-- **The topological metric is graded symmetric.**  When the surface has a symmetry which
exchanges its two incoming closed string boundaries, the product of two homogeneous states is
the product of the two states in the other order, up to the sign `-1` when both are odd. -/
theorem Φ_graded_symm {S : OpenClosedBorderedSurface.{0} L} {n : ℕ} {b : Fin n → Option (L × L)}
    {inc : Fin 2 → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S (fun _ => none) b inc out)
    (he : IsEquivalent S S inc out (fun i => inc (Equiv.swap 0 1 i)) out) {d : Fin 2 → ZMod 2}
    {x : Fin 2 → T.H none} (hx : ∀ i, x i ∈ (T.grading none).part (d i)) :
    T.Φ S h (⨂ₜ[ℂ] i, x i) =
      (-1 : ℂ) ^ (d 0 * d 1).val • T.Φ S h (⨂ₜ[ℂ] i, x (Equiv.swap 0 1 i)) := by
  rw [Φ_swap_inc T hT h hx,
    ← T.Φ_congr h (isEnumeration_comp_inc S h (Equiv.swap 0 1)) he]

/-- **Graded-cyclic symmetry.**  On a surface with three incoming open string boundaries, and
no open one among the outgoing string boundaries, listing the three in cyclically shifted order
changes the product by the graded cyclic permutation of the three states. -/
theorem Φ_cyclic {S : OpenClosedBorderedSurface.{0} L} {n : ℕ} {a : Fin 3 → Option (L × L)}
    {b : Fin n → Option (L × L)} {inc : Fin 3 → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out) (ha : ∀ i, (a i).isSome = true) (hb : ∀ j, b j = none) :
    T.Φ S (isEnumeration_comp_inc S h (finRotate 3)) ∘ₗ
      gradedReindex (fun i => T.grading (a i)) (finRotate 3) = T.Φ S h := by
  refine (T.perm_in (finRotate 3) h _ (Or.inr ⟨hb, fun i hi => ?_, 1, fun i _ => ?_⟩)).eq hT
  · have hi' : (a i).isSome = false := hi
    rw [ha i] at hi'
    exact Bool.noConfusion hi'
  · simp only [ha, true_and]
    fin_cases i <;> decide

end Theory

section Strip

open OpenClosedHalfStrip Manifold

variable {L : Type}

/-- **Direction on the disc.**  On the closed unit disc, oriented as the plane, the arc of the
unit circle from the point `(cos s, sin s)` counterclockwise to the point `(cos t, sin t)`, for
`s < t ≤ s + 1`, runs along the boundary orientation and not against it; with its two ends in
the other order it runs against the boundary orientation. -/
theorem hasDirection_disc_arc {s t : ℝ} (h : s < t) (h1 : t ≤ s + 1) :
    ∃ (x y : ClosedBall 2) (I : Set (ClosedBall 2)),
      x.val = !₂[Real.cos s, Real.sin s] ∧ y.val = !₂[Real.cos t, Real.sin t] ∧
      I = {p | ∃ u ∈ Icc s t, p.val = !₂[Real.cos u, Real.sin u]} ∧
      HasDirection (ClosedBall.orientation 2) true (I, Sum.inr (x, y)) ∧
      ¬ HasDirection (ClosedBall.orientation 2) false (I, Sum.inr (x, y)) ∧
      HasDirection (ClosedBall.orientation 2) false (I, Sum.inr (y, x)) := by
  have hv : ∀ u, (discPt u).val = !₂[Real.cos u, Real.sin u] := fun u => by
    ext i
    fin_cases i
    · exact discPt_val_zero u
    · exact discPt_val_one u
  have hd := hasDirection_discEdge h h1
  refine ⟨discPt s, discPt t, discEdge s t, hv s, hv t, ?_, hd,
    fun h' => not_hasDirection_true_and_false _ _ hd h', hasDirection_discEdge_rev h h1⟩
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, hv u⟩
  · rintro ⟨u, hu, hp⟩
    exact ⟨u, hu, ClosedBall.ext ((hv u).trans hp.symm)⟩

/-- **The half-strip.**  A surface homeomorphic to the disc `[0, 1] × [0, 1]` with one incoming
and one outgoing open string boundary, both from a curve labelled `b` to a curve labelled `a`.
Every theory gives it the identity of the space of states of this open string. -/
theorem exists_isEnumeration_halfStrip (a b : L) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => some (b, a)) (fun _ => some (b, a)) inc out),
      Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧ inc 0 ≠ out 0 ∧
      ∀ T : OpenClosedTopologicalFieldTheory.{0} L, T.Φ S h = LinearMap.id :=
  ⟨strip a b ![true, false], (![0] : Fin 1 → Fin 4), (![2] : Fin 1 → Fin 4),
    isEnumeration_strip_identity a b, nonempty_homeomorph_square,
    show (0 : Fin 4) ≠ 2 by decide,
    fun T => Φ_halfStrip T b a (isEnumeration_strip_identity a b) nonempty_homeomorph_square⟩

/-- **The strip of the boundary metric.**  A surface homeomorphic to the disc `[0, 1] × [0, 1]`
with two incoming open string boundaries and no outgoing one: the first runs from a curve
labelled `b` to a curve labelled `a`, the second from a curve labelled `a` to a curve labelled
`b`.  In every theory its product, a pairing of the two spaces of states, has a degree. -/
theorem exists_isEnumeration_strip_incoming (a b : L) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
      (h : IsEnumeration S ![some (b, a), some (a, b)] (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧
      ∀ T : OpenClosedTopologicalFieldTheory.{0} L, ∃ δ,
        HasDegree (fun i => T.grading (![some (b, a), some (a, b)] i))
          (fun _ : Fin 0 => T.grading none) (T.Φ S h) δ :=
  ⟨strip a b ![true, true], (![0, 2] : Fin 2 → Fin 4), (Fin.elim0 : Fin 0 → Fin 4),
    isEnumeration_strip_incoming a b _, nonempty_homeomorph_square,
    fun T => T.degree_metric _⟩

end Strip

section Admissible

variable {L : Type} {S : OpenClosedBorderedSurface.{0} L} {n : ℕ} {a : Fin 3 → Option (L × L)}
  {b : Fin n → Option (L × L)} {inc : Fin 3 → Fin S.n} {out : Fin n → Fin S.n}

/-- **Cyclic shifts of open strings are admissible.**  On a surface with three incoming open
string boundaries and no outgoing open one, the cyclic shift of the three is a permutation to
which the symmetry axiom applies. -/
theorem isStringAdmissible_finRotate (_h : IsEnumeration S a b inc out)
    (ha : ∀ i, (a i).isSome = true) (hb : ∀ j, b j = none) :
    (finRotate 3).IsStringAdmissible (fun i => (a i).isSome) (∀ j, b j = none) := by
  refine Or.inr ⟨hb, fun i hi => ?_, 1, fun i _ => ?_⟩
  · have hi' : (a i).isSome = false := hi
    rw [ha i] at hi'
    exact Bool.noConfusion hi'
  · simp only [ha, true_and]
    fin_cases i <;> decide

/-- **Only cyclic shifts of open strings are admissible.**  On a surface with three incoming
open string boundaries, the exchange of the first two is not a permutation to which the
symmetry axiom applies, even when no outgoing string boundary is open. -/
theorem not_isStringAdmissible_swap (_h : IsEnumeration S a b inc out)
    (ha : ∀ i, (a i).isSome = true) :
    ¬ (Equiv.swap (0 : Fin 3) 1).IsStringAdmissible (fun i => (a i).isSome)
      (∀ j, b j = none) := by
  rintro (h | ⟨-, -, k, hk⟩)
  · exact absurd (h 0 (ha 0)) (by decide)
  · have h0 := hk 0 (ha 0)
    have h1 := hk 1 (ha 1)
    simp only [ha, true_and] at h0 h1
    have c0 : (Finset.univ.filter fun j : Fin 3 => j < Equiv.swap (0 : Fin 3) 1 0).card = 1 := by
      decide
    have c1 : (Finset.univ.filter fun j : Fin 3 => j < Equiv.swap (0 : Fin 3) 1 1).card = 0 := by
      decide
    have d0 : (Finset.univ.filter fun j : Fin 3 => j < (0 : Fin 3)).card = 0 := by decide
    have d1 : (Finset.univ.filter fun j : Fin 3 => j < (1 : Fin 3)).card = 1 := by decide
    have e : (Finset.univ.filter fun _ : Fin 3 => True).card = 3 := by decide
    rw [c0, d0, e] at h0
    rw [c1, d1, e] at h1
    omega

/-- **No cyclic shift when open strings sit at both ends.**  On a surface with three incoming
open string boundaries and an open outgoing one, the cyclic shift of the three incoming ones
is not a permutation to which the symmetry axiom applies. -/
theorem not_isStringAdmissible_finRotate (_h : IsEnumeration S a b inc out)
    (ha : ∀ i, (a i).isSome = true) {j : Fin n} (hb : b j ≠ none) :
    ¬ (finRotate 3).IsStringAdmissible (fun i => (a i).isSome) (∀ j, b j = none) := by
  rintro (h | ⟨hc, -⟩)
  · exact absurd (h 0 (ha 0)) (by decide)
  · exact hb (hc j)

/-- **Closed strings may be exchanged.**  On a surface whose first two incoming string
boundaries are closed and whose third one is open, the exchange of the first two is a
permutation to which the symmetry axiom applies, whatever the outgoing string boundaries. -/
theorem isStringAdmissible_swap_closed (_h : IsEnumeration S a b inc out)
    (h0 : a 0 = none) (h1 : a 1 = none) :
    (Equiv.swap (0 : Fin 3) 1).IsStringAdmissible (fun i => (a i).isSome) (∀ j, b j = none) := by
  refine Or.inl fun i => ?_
  fin_cases i
  · intro hi
    have hi' : (a 0).isSome = true := hi
    rw [h0] at hi'
    exact Bool.noConfusion hi'
  · intro hi
    have hi' : (a 1).isSome = true := hi
    rw [h1] at hi'
    exact Bool.noConfusion hi'
  · intro _
    decide

end Admissible

section Laws

open Surface.CutExamples OpenClosedAnnulus ComplementaryLemmas.OpenClosedTFT

variable {L : Type} (T : OpenClosedTopologicalFieldTheory.{0} L)

/-- A tensor with a single factor which lies in the part of degree `e` is a vector of degree
`e`. -/
theorem subsingletonEquiv_mem_part {V : Fin 1 → Type} [∀ j, AddCommGroup (V j)]
    [∀ j, Module ℂ (V j)] (G : ∀ j, SuperVectorSpace ℂ (V j)) {e : ZMod 2}
    {t : ⨂[ℂ] j, V j} (ht : t ∈ tensorPart G e) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) t ∈ (G 0).part e := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht
  · rintro _ ⟨d, x, hx, rfl, rfl⟩
    rw [PiTensorProduct.subsingletonEquiv_apply_tprod, Fin.sum_univ_one]
    exact hx 0
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ c ha

/-- **The degree axiom on states.**  On a connected surface with one outgoing string boundary, of
the sector `s`, the product of a theory carries a tensor of homogeneous states of the degrees `d i`
to a state of the sector `s` whose degree is the sum of the `d i`; if some metric is odd, this holds
for spheres and discs. -/
theorem Φ_mem_part {m : ℕ} {a : Fin m → Option (L × L)} {s : Option (L × L)}
    {S : OpenClosedBorderedSurface.{0} L} {inc : Fin m → Fin S.n} {out : Fin 1 → Fin S.n}
    [ConnectedSpace S.W] (hT : HasOddMetric T.grading T.Φ → IsTreeLevel S (out 0))
    (h : IsEnumeration S a (fun _ => s) inc out) {d : Fin m → ZMod 2} {x : ∀ i, T.H (a i)}
    (hx : ∀ i, x i ∈ (T.grading (a i)).part (d i)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (T.Φ S h (⨂ₜ[ℂ] i, x i)) ∈
      (T.grading s).part (∑ i, d i) := by
  have h1 := T.degree_one h inferInstance hT _ _
    (tprod_mem_tensorPart (fun i => T.grading (a i)) hx)
  rw [add_zero] at h1
  exact subsingletonEquiv_mem_part (fun _ : Fin 1 => T.grading s) h1

/-- **The degree axiom at work: a boundary state is even.**  There is a surface with no
incoming string boundary, one outgoing closed string boundary and a boundary circle labelled
`c`; in every theory with even metrics its product carries the empty tensor to an even bulk state,
the boundary state of `c`. -/
theorem exists_boundary_state_even (c : L) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 0 → Fin S.n) (out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
      (∃ k, S.label k = some c) ∧
        ∀ T : OpenClosedTopologicalFieldTheory.{0} L, ¬ HasOddMetric T.grading T.Φ →
          ∀ x : Fin 0 → T.H none,
          PiTensorProduct.subsingletonEquiv (0 : Fin 1) (T.Φ S h (⨂ₜ[ℂ] i, x i)) ∈
            (T.grading none).part 0 := by
  refine ⟨twoCircles ![true, false] ![some c, none], (Fin.elim0 : Fin 0 → Fin 2),
    (![1] : Fin 1 → Fin 2), isEnumeration_braneOut c true, ⟨(0 : Fin 2), rfl⟩, fun T hT x => ?_⟩
  have : ConnectedSpace (twoCircles ![true, false] ![some c, none]).W :=
    annulusHomeomorph.symm.surjective.connectedSpace annulusHomeomorph.symm.continuous
  have h := Φ_mem_part T (absurd · hT) (isEnumeration_braneOut c true) (d := fun _ => 0) (x := x)
    fun i => i.elim0
  rwa [Finset.sum_const_zero] at h

/-- **The sewing axiom at work: the annulus between two boundary circles.**  There are a
surface `S₁` with no incoming string boundary, one outgoing closed string boundary and a
boundary circle labelled `c`, a surface `S₂` with one incoming closed string boundary, no
outgoing string boundary and a boundary circle labelled `d`, and a surface `S` without string
boundaries which is `S₂` sewn onto `S₁`; in every theory with even metrics the product of `S` is the
product of `S₂` composed with the product of `S₁`. -/
theorem exists_Φ_eq_comp_of_isSewing (c d : L) :
    ∃ (S₁ S₂ S : OpenClosedBorderedSurface.{0} L) (e₁ : Fin 0 → Fin S₁.n)
      (out₁ : Fin 1 → Fin S₁.n) (inc₂ : Fin 1 → Fin S₂.n) (e₂ : Fin 0 → Fin S₂.n)
      (e e' : Fin 0 → Fin S.n)
      (h₁ : IsEnumeration S₁ (fun _ => none) (fun _ => none) e₁ out₁)
      (h₂ : IsEnumeration S₂ (fun _ => none) (fun _ => none) inc₂ e₂)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) e e'),
      IsSewing S₁ S₂ S e₁ out₁ inc₂ e₂ e e' ∧ (∃ k, S₁.label k = some c) ∧
        (∃ k, S₂.label k = some d) ∧
        ∀ T : OpenClosedTopologicalFieldTheory.{0} L, ¬ HasOddMetric T.grading T.Φ →
          T.Φ S h = T.Φ S₂ h₂ ∘ₗ T.Φ S₁ h₁ :=
  ⟨twoCircles ![true, false] ![some c, none], twoCircles ![true, true] ![none, some d],
    twoCircles ![true, true] ![some c, some d], (Fin.elim0 : Fin 0 → Fin 2),
    (![1] : Fin 1 → Fin 2), (![0] : Fin 1 → Fin 2), (Fin.elim0 : Fin 0 → Fin 2),
    (Fin.elim0 : Fin 0 → Fin 2), (Fin.elim0 : Fin 0 → Fin 2), isEnumeration_braneOut c true,
    isEnumeration_braneIn d true, isEnumeration_twoBranes c d true true,
    isSewing_twoBranes c d true true, ⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩,
    fun T hT => (T.sewing _ _ _ (isSewing_twoBranes c d true true)).eq hT⟩

/-- **Two cuts of one surface give the same composite.**  When a surface is cut into two
surfaces in two ways, in every theory with even metrics the two composites of the products of the
parts agree: both are the product of the whole surface. -/
theorem Φ_comp_eq_of_isSewing {m n n' p : ℕ} {a : Fin m → Option (L × L)}
    {b : Fin n → Option (L × L)} {b' : Fin n' → Option (L × L)} {c : Fin p → Option (L × L)}
    {S₁ S₂ S₁' S₂' S S' : OpenClosedBorderedSurface.{0} L}
    {inc₁ : Fin m → Fin S₁.n} {out₁ : Fin n → Fin S₁.n} {inc₂ : Fin n → Fin S₂.n}
    {out₂ : Fin p → Fin S₂.n} {inc₁' : Fin m → Fin S₁'.n} {out₁' : Fin n' → Fin S₁'.n}
    {inc₂' : Fin n' → Fin S₂'.n} {out₂' : Fin p → Fin S₂'.n} {inc : Fin m → Fin S.n}
    {out : Fin p → Fin S.n} {inc' : Fin m → Fin S'.n} {out' : Fin p → Fin S'.n}
    (hT : ¬ HasOddMetric T.grading T.Φ) (h₁ : IsEnumeration S₁ a b inc₁ out₁)
    (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (h₁' : IsEnumeration S₁' a b' inc₁' out₁') (h₂' : IsEnumeration S₂' b' c inc₂' out₂')
    (h : IsEnumeration S a c inc out) (h' : IsEnumeration S' a c inc' out')
    (hs : IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out)
    (hs' : IsSewing S₁' S₂' S' inc₁' out₁' inc₂' out₂' inc' out')
    (he : IsEquivalent S S' inc out inc' out') :
    T.Φ S₂ h₂ ∘ₗ T.Φ S₁ h₁ = T.Φ S₂' h₂' ∘ₗ T.Φ S₁' h₁' := by
  rw [← (T.sewing h₁ h₂ h hs).eq hT, ← (T.sewing h₁' h₂' h' hs').eq hT, T.Φ_congr h h' he]

/-- The disjoint union of two surfaces with enumerated string boundaries is their free union. -/
theorem isDisjointUnion_iff {S₁ S₂ S : OpenClosedBorderedSurface.{0} L} {m₁ n₁ m₂ n₂ : ℕ}
    {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n}
    {out₂ : Fin n₂ → Fin S₂.n} {inc : Fin (m₁ + m₂) → Fin S.n} {out : Fin (n₁ + n₂) → Fin S.n} :
    IsDisjointUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out ↔
      IsFreeUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out :=
  Iff.rfl

/-- **The unit.**  There are a disc with an outgoing closed string boundary and a disc with two
incoming ones about its holes and an outgoing one; in every theory the state which the first one
makes is a unit of the product of the second one, up to sign if some metric is odd. -/
theorem exists_disc_unit (L : Type) :
    ∃ (E D : OpenClosedBorderedSurface.{0} L) (e₀ : Fin 0 → Fin E.n) (e₁ : Fin 1 → Fin E.n)
      (inc : Fin 2 → Fin D.n) (out : Fin 1 → Fin D.n)
      (hE : IsEnumeration E (fun _ => none) (fun _ => none) e₀ e₁)
      (hD : IsEnumeration D (fun _ => none) (fun _ => none) inc out),
      Nonempty (E.W ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      Nonempty (D.W ≃ₜ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z - 1 / 2‖ ∧ 1 / 4 ≤ ‖z + 1 / 2‖}) ∧
      ∀ (T : OpenClosedTopologicalFieldTheory.{0} L) (e x : T.H none),
        T.Φ E hE (⨂ₜ[ℂ] i : Fin 0, i.elim0) = (⨂ₜ[ℂ] _, e) →
          T.Φ D hD (⨂ₜ[ℂ] i, ![e, x] i) = (⨂ₜ[ℂ] _, x) ∨ HasOddMetric T.grading T.Φ ∧
            T.Φ D hD (⨂ₜ[ℂ] i, ![e, x] i) = -⨂ₜ[ℂ] _, x := by
  let E : ComplementaryLemmas.DiscHoles 0 :=
    { centre := fun i => i.elim0
      radius := fun i => i.elim0
      radius_pos := fun i => i.elim0
      norm_add_lt := fun i => i.elim0
      add_lt_norm_sub := fun i => i.elim0 }
  let D : ComplementaryLemmas.DiscHoles 2 :=
    { centre := ![1 / 2, -(1 / 2)]
      radius := fun _ => 1 / 4
      radius_pos := fun _ => by norm_num
      norm_add_lt := fun i => by fin_cases i <;> norm_num
      add_lt_norm_sub := fun i j h => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num }
  refine ⟨E.surface L, D.surface L, E.inc L, E.out L, D.inc L, D.out L, E.isEnumeration_surface L,
    D.isEnumeration_surface L, ⟨Homeomorph.setCongr ?_⟩, ⟨Homeomorph.setCongr ?_⟩,
    fun T e x he => Φ_disc_mul T D E he x⟩
  · ext z
    simp [ComplementaryLemmas.DiscHoles.region, PlanarDomain.region]
  · ext z
    simp [D, ComplementaryLemmas.DiscHoles.region, PlanarDomain.region]

/-- **An odd boundary metric.**  There is a theory in which the boundary metric of any two sectors
`a` and `b`, the product of the half-strip whose two strings both come in, is odd and not zero. -/
theorem exists_odd_boundary_metric (L : Type) [Nonempty L] :
    ∃ T : OpenClosedTopologicalFieldTheory.{0} L, ∀ a b : L,
      ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
        (h : IsEnumeration S ![some (b, a), some (a, b)] (fun _ => none) inc out),
        Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧ T.Φ S h ≠ 0 ∧
        HasDegree (fun i => T.grading (![some (b, a), some (a, b)] i))
          (fun _ : Fin 0 => T.grading none) (T.Φ S h) 1 := by
  refine ⟨ComplementaryLemmas.Clifford.cliffordTheory L, fun a b => ?_⟩
  have h := OpenClosedHalfStrip.isEnumeration_strip_incoming a b fun _ => none
  refine ⟨OpenClosedHalfStrip.strip a b ![true, true], (![0, 2] : Fin 2 → Fin 4),
    (Fin.elim0 : Fin 0 → Fin 4), h, OpenClosedHalfStrip.nonempty_homeomorph_square,
    ComplementaryLemmas.Clifford.product_ne_zero h fun k hk => ?_, ?_⟩
  · change Fin 4 at k
    fin_cases k
    exacts [absurd rfl hk, (insert_nonempty _ _).ne_empty, absurd rfl hk,
      (insert_nonempty _ _).ne_empty]
  · refine ComplementaryLemmas.Clifford.hasDegree_product h (.inl ⟨0, rfl⟩) fun t => ⟨_, subset_rfl, ?_,
      ComplementaryLemmas.Clifford.carrier_subset_boundary _ _,
      ComplementaryLemmas.Clifford.carrier_subset_boundary _ _⟩
    change IsPreconnected ((𝓡∂ 2).boundary (Manifold.ClosedBall 2))
    rw [← OpenClosedHalfStrip.range_discPt]
    exact isPreconnected_range OpenClosedHalfStrip.continuous_discPt

/-- **The symmetry holds up to sign.**  There are a theory, a surface with two incoming open strings
which a symmetry of the surface exchanges, and an odd state of these strings whose product with
itself is not zero, although the exchange of two odd states has the sign `-1`. -/
theorem exists_exchange_of_odd_states :
    ∃ (T : OpenClosedTopologicalFieldTheory.{0} Unit) (S : OpenClosedBorderedSurface.{0} Unit)
      (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
      (h : IsEnumeration S (fun _ => some ((), ())) (fun _ => none) inc out),
      IsEquivalent S S inc out (fun i => inc (Equiv.swap 0 1 i)) out ∧
        ∃ x ∈ (T.grading (some ((), ()))).part 1, T.Φ S h (⨂ₜ[ℂ] _, x) ≠ 0 :=
  ⟨ComplementaryLemmas.Clifford.cliffordTheory Unit, ComplementaryLemmas.Clifford.twoDiscs, _, _,
    ComplementaryLemmas.Clifford.isEnumeration_twoDiscs 1, ComplementaryLemmas.Clifford.isEquivalent_twoDiscs, _,
    ComplementaryLemmas.Clifford.single_mem (some ((), ())) ⟨1, Or.inr rfl⟩,
    ComplementaryLemmas.Clifford.product_twoDiscs_ne_zero⟩

end Laws

end OpenClosedTopologicalFieldTheory.Sanity

end
