/-
The blob complex of the circle with coefficients in a linear category.
-/
import Canon.Lemmas.BlobComplex.CircleEvaluation
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The blob complex of the circle

For a `k`-linear category `C` the blob complex of the oriented circle has, in degree `m`, the
configurations of `m` arcs, any two nested or with disjoint interiors, with a field whose part
in each innermost arc evaluates to zero, two orders of the arcs differing by the sign of the
permutation.  The boundary is the alternating sum of forgetting one arc.

## Main definitions

* `BlobComplex.Circle.IsConfiguration B`: the arcs of `B` form a blob configuration.
* `BlobComplex.Circle.blobLabels k B`: the fields allowed on a configuration.
* `BlobComplex.Circle.blobComplex k C`: the blob complex.

The chains and the boundary are the helpers `Chains`, `gen` and `boundary`.
-/

open CategoryTheory Function DirectSum

universe u v w

noncomputable section

namespace BlobComplex.Circle

open Classical

/-- A **blob configuration** on the circle: distinct arcs, any two of which have disjoint
interiors or are nested.  Two arcs may therefore meet at one or at both of their ends.  Cutting
the circle at all their ends gives a compatible decomposition, so the condition the source
derives from one is here the whole condition.

See more: morrison-walker-blob-complex p.23
See more: morrison-walker-blob-complex p.21
See more: morrison-walker-blob-complex p.20
Convention: hypotheses without which our reading of p.27 would be false or of p.23 would have no meaning: no blob is the whole circle, whose subset does not fix the interval M_l' of its label (as a blob it kills positive homology: proved); blobs are balls in S¹ (p.20); the k subsets are distinct: a repeat, equal to its negative, is out. -/
def IsConfiguration {m : ℕ} (B : Fin m → Arc) : Prop :=
  Injective B ∧ ∀ i j, i ≠ j → Disjoint (interior (B i).toSet) (interior (B j).toSet) ∨
    (B i).toSet ⊆ (B j).toSet ∨ (B j).toSet ⊆ (B i).toSet

/-- The arc `B i` is a twig: it contains no other arc of the configuration. -/
def IsTwig {m : ℕ} (B : Fin m → Arc) (i : Fin m) : Prop :=
  ∀ j, (B j).toSet ⊆ (B i).toSet → j = i

theorem IsConfiguration.comp {m n : ℕ} {B : Fin m → Arc} (h : IsConfiguration B)
    {f : Fin n → Fin m} (hf : Injective f) : IsConfiguration (B ∘ f) :=
  ⟨h.1.comp hf, fun i j hij => h.2 (f i) (f j) (hf.ne hij)⟩

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- The fields supported on markings without a point at an end of an arc of `B`. -/
def avoiding {m : ℕ} (B : Fin m → Arc) : Submodule k (Fields k C) :=
  ⨅ M : Marking C, ⨅ (_ : ∃ i, ¬M.Avoids (B i)), LinearMap.ker (DirectSum.component k _ _ M)

variable (C) in
/-- The fields allowed on a configuration `B`, the blob diagrams with these blobs: supported on
markings without a point at an end of an arc, so splittable there, and on every twig a local
relation, that is of evaluation zero along it.

See more: morrison-walker-blob-complex p.23
See more: morrison-walker-blob-complex p.26
Convention: blobs are proper arcs, distinct, a hypothesis without which p.27, as we formalise it, fails in Lean (proved), so a twig has no other arc inside; `U(I; a, b)` is the kernel of `evaluate` (p.26), over any commutative ring; for a tuple that is no configuration, a default outside the domain, the same conditions apply. -/
def blobLabels {m : ℕ} (B : Fin m → Arc) : Submodule k (Fields k C) :=
  avoiding k B ⊓ ⨅ i, ⨅ (_ : IsTwig B i), LinearMap.ker (evaluateWithin k (B i))

theorem mem_avoiding {m : ℕ} {B : Fin m → Arc} {x : Fields k C} :
    x ∈ avoiding k B ↔ ∀ M : Marking C, x M ≠ 0 → ∀ i, M.Avoids (B i) := by
  simp only [avoiding, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun M => ⟨fun h hx i => ?_, fun h ⟨i, hi⟩ => ?_⟩
  · by_contra hi
    exact hx (h ⟨i, hi⟩)
  · by_contra hx
    exact hi (h hx i)

theorem mem_blobLabels {m : ℕ} {B : Fin m → Arc} {x : Fields k C} :
    x ∈ blobLabels k C B ↔
      (∀ M : Marking C, x M ≠ 0 → ∀ i, M.Avoids (B i)) ∧
        ∀ i, IsTwig B i → evaluateWithin k (B i) x = 0 := by
  simp only [blobLabels, Submodule.mem_inf, mem_avoiding, Submodule.mem_iInf, LinearMap.mem_ker]

/-- On fields avoiding both, evaluating along a smaller arc first changes nothing. -/
theorem evaluateWithin_evaluateWithin {S T : Arc} (hST : S.toSet ⊆ T.toSet) {x : Fields k C}
    (hx : ∀ M : Marking C, x M ≠ 0 → M.Avoids S ∧ M.Avoids T) :
    evaluateWithin k T (evaluateWithin k S x) = evaluateWithin k T x := by
  rw [← DirectSum.sum_support_of x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  obtain ⟨hS, hT⟩ := hx M (DFinsupp.mem_support_iff.1 hM)
  have key : (evaluateWithin k T ∘ₗ evaluateWithin k S) ∘ₗ DirectSum.lof k _ _ M =
      evaluateWithin k T ∘ₗ DirectSum.lof k _ _ M :=
    PiTensorProduct.ext (MultilinearMap.ext fun f => evaluateWithin_evaluateWithin_field k hST hS hT f)
  exact LinearMap.congr_fun key _

/-- Forgetting an arc keeps a field allowed: a new twig inherits the relation of the forgotten
one. -/
theorem blobLabels_le {m : ℕ} {B : Fin (m + 1) → Arc} (hB : Injective B) (i : Fin (m + 1)) :
    blobLabels k C B ≤ blobLabels k C (B ∘ i.succAbove) := by
  intro x hx
  rw [mem_blobLabels] at hx ⊢
  refine ⟨fun M hM j => hx.1 M hM _, fun j hj => ?_⟩
  have others : ∀ l, (B l).toSet ⊆ (B (i.succAbove j)).toSet → l = i.succAbove j ∨ l = i :=
    fun l hl => by
      by_cases hli : l = i
      · exact Or.inr hli
      · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hli
        exact Or.inl (congrArg i.succAbove (hj l' hl))
  by_cases ht : IsTwig B (i.succAbove j)
  · exact hx.2 _ ht
  · obtain ⟨l, hl, hlne⟩ : ∃ l, (B l).toSet ⊆ (B (i.succAbove j)).toSet ∧ l ≠ i.succAbove j := by
      simpa [IsTwig] using ht
    obtain rfl : l = i := (others l hl).resolve_left hlne
    have htw : IsTwig B l := fun p hp =>
      (others p (hp.trans hl)).resolve_left fun e => by
        subst e
        exact hlne (hB (Arc.eq_of_toSet_eq (hl.antisymm hp)))
    rw [Function.comp_apply, ← evaluateWithin_evaluateWithin k hl fun M hM => ⟨hx.1 M hM _, hx.1 M hM _⟩,
      hx.2 l htw, map_zero]

/-! ### The complex -/

/-- The configurations of `m` arcs. -/
abbrev Config (m : ℕ) : Type := {B : Fin m → Arc // IsConfiguration B}

variable (C) in
/-- The sum, over the configurations, of their allowed fields. -/
abbrev Diagrams (m : ℕ) : Type (max u v w) :=
  ⨁ B : Config m, ↥(blobLabels k C B.1)

instance (m : ℕ) : AddCommGroup (Diagrams k C m) :=
  @DirectSum.instAddCommGroup (Config m) (fun B => ↥(blobLabels k C B.1))
    fun B => (blobLabels k C B.1).addCommGroup

/-- Reordering the arcs does not change the allowed fields. -/
theorem blobLabels_comp_perm {m : ℕ} (B : Fin m → Arc) (σ : Equiv.Perm (Fin m)) :
    blobLabels k C (B ∘ σ) = blobLabels k C B := by
  have ht : ∀ i, IsTwig (B ∘ σ) i ↔ IsTwig B (σ i) := fun i => by
    simp only [IsTwig, Function.comp_apply]
    exact ⟨fun h j hj => by
        have := h (σ.symm j) (by rwa [Equiv.apply_symm_apply])
        rw [← this, Equiv.apply_symm_apply],
      fun h j hj => σ.injective (h (σ j) hj)⟩
  ext x
  simp only [mem_blobLabels, Function.comp_apply, ht]
  constructor
  · exact fun h => ⟨fun M hM i => by simpa using h.1 M hM (σ.symm i),
      fun i hi => by simpa using h.2 (σ.symm i) (by simpa using hi)⟩
  · exact fun h => ⟨fun M hM i => h.1 M hM _, fun i hi => h.2 _ hi⟩

variable (C) in
/-- The relations making two orders of the arcs differ by the sign of the permutation. -/
def orderRelations (m : ℕ) : Submodule k (Diagrams k C m) :=
  Submodule.span k {r | ∃ (B : Config m) (σ : Equiv.Perm (Fin m)) (x : ↥(blobLabels k C B.1)),
    r = DirectSum.lof k _ (fun B : Config m => ↥(blobLabels k C B.1))
          ⟨B.1 ∘ σ, B.2.comp σ.injective⟩
          ⟨x.1, by rw [blobLabels_comp_perm]; exact x.2⟩ -
      (Equiv.Perm.sign σ : ℤ) • DirectSum.lof k _ (fun B : Config m => ↥(blobLabels k C B.1)) B x}

variable (C) in
/-- The chains of degree `m`. -/
abbrev Chains (m : ℕ) : Type (max u v w) :=
  Diagrams k C m ⧸ orderRelations k C m

/-- The class of the arcs `B` with the field `x`; zero if they are not a blob diagram. -/
def gen {m : ℕ} (B : Fin m → Arc) (x : Fields k C) : Chains k C m :=
  if h : IsConfiguration B ∧ x ∈ blobLabels k C B then
    Submodule.Quotient.mk (DirectSum.lof k _ (fun B : Config m => ↥(blobLabels k C B.1))
      ⟨B, h.1⟩ ⟨x, h.2⟩)
  else 0

theorem gen_eq {m : ℕ} (B : Config m) (x : ↥(blobLabels k C B.1)) :
    gen k B.1 x.1 =
      Submodule.Quotient.mk (DirectSum.lof k _ (fun B : Config m => ↥(blobLabels k C B.1)) B x) := by
  rw [gen, dif_pos ⟨B.2, x.2⟩]

/-- Reordering the arcs multiplies by the sign. -/
theorem gen_comp_perm {m : ℕ} (B : Fin m → Arc) (σ : Equiv.Perm (Fin m)) (x : Fields k C) :
    gen k (B ∘ σ) x = (Equiv.Perm.sign σ : ℤ) • gen k B x := by
  by_cases h : IsConfiguration B ∧ x ∈ blobLabels k C B
  · rw [gen_eq k ⟨B, h.1⟩ ⟨x, h.2⟩,
      show gen k (B ∘ σ) x = _ from gen_eq k ⟨B ∘ σ, h.1.comp σ.injective⟩
        ⟨x, by rw [blobLabels_comp_perm]; exact h.2⟩, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨⟨B, h.1⟩, σ, ⟨x, h.2⟩, rfl⟩
  · have h' : ¬(IsConfiguration (B ∘ σ) ∧ x ∈ blobLabels k C (B ∘ σ)) := by
      rintro ⟨h₁, h₂⟩
      refine h ⟨?_, by rwa [blobLabels_comp_perm] at h₂⟩
      simpa [Function.comp_assoc] using h₁.comp σ.symm.injective
    rw [gen, gen, dif_neg h, dif_neg h', smul_zero]

variable (C) in
/-- The alternating sum of forgetting one arc, on diagrams. -/
def boundaryPre (m : ℕ) : Diagrams k C (m + 1) →ₗ[k] Chains k C m :=
  DirectSum.toModule k _ _ fun B => ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
    ((orderRelations k C m).mkQ ∘ₗ
      DirectSum.lof k _ (fun B : Config m => ↥(blobLabels k C B.1))
        ⟨B.1 ∘ i.succAbove, B.2.comp Fin.succAbove_right_injective⟩ ∘ₗ
      Submodule.inclusion (blobLabels_le k B.2.1 i))

theorem boundaryPre_lof {m : ℕ} (B : Config (m + 1)) (x : ↥(blobLabels k C B.1)) :
    boundaryPre k C m (DirectSum.lof k _ (fun B : Config (m + 1) => ↥(blobLabels k C B.1)) B x) =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • gen k (B.1 ∘ i.succAbove) x.1 := by
  rw [boundaryPre, DirectSum.toModule_lof, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show gen k (B.1 ∘ i.succAbove) x.1 = _ from
    gen_eq k ⟨_, B.2.comp Fin.succAbove_right_injective⟩ ⟨x.1, blobLabels_le k B.2.1 i x.2⟩]
  rfl

/-- The alternating sum respects the relations. -/
theorem orderRelations_le_ker (m : ℕ) :
    orderRelations k C (m + 1) ≤ LinearMap.ker (boundaryPre k C m) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨B, σ, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, boundaryPre_lof, boundaryPre_lof,
    sub_eq_zero, Finset.smul_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  -- the permutation induced between the complements of `i` and of `σ i`
  let ρ : Equiv.Perm (Fin (m + 1)) := i.cycleRange.symm.trans (σ.trans (σ i).cycleRange)
  obtain ⟨⟨p, τ⟩, hρ⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
  have hp : p = 0 := by
    have := Equiv.Perm.decomposeFin_symm_apply_zero p τ
    rw [hρ] at this
    simpa [ρ, Fin.cycleRange_symm_zero, Fin.cycleRange_self] using this.symm
  subst hp
  have hcomm : ∀ l, σ (i.succAbove l) = (σ i).succAbove (τ l) := fun l => by
    have h1 := Equiv.Perm.decomposeFin_symm_apply_succ τ 0 l
    rw [hρ, Equiv.swap_self, Equiv.refl_apply] at h1
    apply (σ i).cycleRange.injective
    rw [Fin.cycleRange_succAbove]
    simpa [ρ, Fin.cycleRange_symm_succ] using h1
  have hsign : Equiv.Perm.sign τ = (-1) ^ (i : ℕ) * ((-1) ^ (σ i : ℕ) * Equiv.Perm.sign σ) := by
    have h1 := Equiv.Perm.decomposeFin.symm_sign 0 τ
    rw [hρ, if_pos rfl, one_mul] at h1
    rw [← h1]
    simp [ρ, mul_comm]
  have hfun : (B.1 ∘ σ) ∘ i.succAbove = (B.1 ∘ (σ i).succAbove) ∘ τ :=
    funext fun l => by simp [hcomm l]
  rw [hfun, gen_comp_perm, hsign]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  simp only [← Int.cast_smul_eq_zsmul k, smul_smul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, mul_comm]

variable (C) in
/-- The boundary: the alternating sum of forgetting one arc. -/
def boundary (m : ℕ) : Chains k C (m + 1) →ₗ[k] Chains k C m :=
  (orderRelations k C (m + 1)).liftQ (boundaryPre k C m) (orderRelations_le_ker k m)

theorem boundary_gen {m : ℕ} {B : Fin (m + 1) → Arc} {x : Fields k C} (hB : IsConfiguration B)
    (hx : x ∈ blobLabels k C B) :
    boundary k C m (gen k B x) =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • gen k (B ∘ i.succAbove) x := by
  rw [gen_eq k ⟨B, hB⟩ ⟨x, hx⟩, boundary, Submodule.liftQ_apply, boundaryPre_lof]

variable (C) in
/-- The boundary squares to zero. -/
theorem boundary_comp (m : ℕ) : boundary k C m ∘ₗ boundary k C (m + 1) = 0 := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show boundary k C m (boundary k C (m + 1) (Submodule.Quotient.mk _)) = 0
  rw [← gen_eq, boundary_gen k B.2 x.2, map_sum]
  simp only [map_smul]
  rw [Finset.sum_congr rfl fun (i : Fin (m + 1 + 1)) _ => congrArg ((-1 : k) ^ (i : ℕ) • ·) (boundary_gen k
    (B.2.comp (Fin.succAbove_right_injective (p := i))) (blobLabels_le k B.2.1 i x.2))]
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_product']
  let S : Finset (Fin (m + 2) × Fin (m + 1)) := {p | (p.1 : ℕ) ≤ (p.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, ⟨p.1, by have := p.2.isLt; simp [S] at hp; omega⟩))
    (fun p hp => (p.2.castSucc, ⟨p.1 - 1, by have := p.1.isLt; simp [S] at hp; omega⟩))
    (fun p hp => by simp [S] at hp ⊢; omega) (fun p hp => by simp [S] at hp ⊢; omega)
    (fun p hp => by simp) (fun p hp => by simp [S] at hp; ext <;> simp; omega) fun p hp => ?_
  simp [S] at hp
  have hfun : (B.1 ∘ p.1.succAbove) ∘ p.2.succAbove =
      (B.1 ∘ p.2.succ.succAbove) ∘ Fin.succAbove ⟨p.1, by have := p.2.isLt; omega⟩ := by
    funext l
    simp only [Function.comp_apply]
    have := l.isLt; have := p.1.isLt; have := p.2.isLt
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
    grind
  rw [hfun, ← neg_smul]
  congr 1
  simp only [Fin.val_succ, pow_succ]
  ring

variable (C) in
/-- The **blob complex of the circle** with coefficients in a `k`-linear category `C`.  Degree
`m` is the sum, over the configurations `(B₁, …, Bₘ)` of `m` arcs, of the fields allowed on them,
with `(B_σ(1), …, B_σ(m); x)` identified with `sign σ • (B₁, …, Bₘ; x)`; degree `0` is the space
of fields.  The differential sends `(B₁, …, Bₘ; x)` to
`Σᵢ (-1)^(i+1) (B₁, …, B̂ᵢ, …, Bₘ; x)`.  A field is a finite set of points with an object
on each component between them, tensored with the morphisms at the points, each from the object
before to the object after in the orientation; two arcs have disjoint interiors or are nested.

See more: morrison-walker-blob-complex p.27
See more: morrison-walker-blob-complex p.23
Convention: a hypothesis without which p.27 fails as we read it: blobs are proper arcs (as a blob the whole circle kills positive homology, proved); the k subsets of p.23 are distinct; fields are formal sums linear in each label (p.17); without an involution labels follow the orientation; `k` is a commutative ring. -/
def blobComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  ChainComplex.of (fun m => ModuleCat.of k (Chains k C m))
    (fun m => ModuleCat.ofHom (boundary k C m)) fun m => ModuleCat.hom_ext (boundary_comp k C m)

end BlobComplex.Circle
