import Canon.AlgebraicTopology.TQFT.ModularFunctor.Vacua
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.Algebra.Lie.Matrix

open Finset YoungDiagram Homfly Homfly.LabelledFramedPoints HeckeAlgebra
  LieAlgebra.SpecialLinear TensorProduct
open scoped DirectSum

namespace VacuaSanity

theorem rowLen_eq_of_mem_iff (μ : YoungDiagram) (i r : ℕ) (h : ∀ j, (i, j) ∈ μ ↔ j < r) :
    μ.rowLen i = r :=
  eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; exact h j

theorem mem_box (i j : ℕ) : (i, j) ∈ box ↔ i = 0 ∧ j = 0 := by
  rw [← mem_cells]; simp [box]

theorem box_rowLen (i : ℕ) : box.rowLen i = if i = 0 then 1 else 0 :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_box]; split_ifs <;> omega

/-- The one-column diagram `(1, 1)`. -/
def col2 : YoungDiagram := ⟨{(0, 0), (1, 0)}, by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
  dsimp only at h1 h2
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at ha ⊢
  omega⟩

theorem mem_col2 (i j : ℕ) : (i, j) ∈ col2 ↔ i < 2 ∧ j = 0 := by
  rw [← mem_cells]; simp [col2]; omega

theorem col2_rowLen (i : ℕ) : col2.rowLen i = if i < 2 then 1 else 0 :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by rw [mem_col2]; split_ifs <;> omega

section Roots

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- Non-instance: for `i ≠ j` the matrix unit `E_ij` is not in `𝔥` (so `𝔥` is neither all of
`sl(N)` nor a Borel subalgebra).
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
theorem single_not_mem_cartan [Nontrivial R] (i j : n) (h : i ≠ j) :
    LieAlgebra.SpecialLinear.single i j h (1 : R) ∉ cartan n R := fun hc => by
  have := (show ((LieAlgebra.SpecialLinear.single i j h (1 : R) : sl n R) :
    Matrix n n R).IsDiag from hc) h
  simp at this

/-- `E_ij` spans a root space of weight `α_ij = ε_i − ε_j`: `[H, E_ij] = α_ij(H) E_ij` on `𝔥`.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
theorem lie_single_eq_root_smul (i j : n) (h : i ≠ j) (H : cartan n R) :
    ⁅(H : sl n R), LieAlgebra.SpecialLinear.single i j h (1 : R)⁆ =
      root i j H • LieAlgebra.SpecialLinear.single i j h (1 : R) := by
  have hH : ((H : sl n R) : Matrix n n R).IsDiag := H.2
  have hr : root i j H =
      ((H : sl n R) : Matrix n n R) i i - ((H : sl n R) : Matrix n n R) j j := rfl
  rw [hr]
  apply Subtype.ext
  change ((H : sl n R) : Matrix n n R) * Matrix.single i j 1 -
      Matrix.single i j 1 * ((H : sl n R) : Matrix n n R) =
    (((H : sl n R) : Matrix n n R) i i - ((H : sl n R) : Matrix n n R) j j) •
      Matrix.single i j (1 : R)
  ext a b
  conv_lhs => rw [← hH.diagonal_diag]
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, Matrix.diag_apply]
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hab
    rw [Matrix.single_apply_same]; ring
  · rw [Matrix.single_apply, if_neg hab]; ring

/-- Non-instance: `0` is not a root (roots are `α_ij` with `i ≠ j` only).
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
theorem zero_not_mem_roots : (0 : cartan n ℤ →ₗ[ℤ] ℤ) ∉ roots n ℤ := by
  rintro ⟨i, j, hij, h⟩
  have hm : singleSubSingle i j (1 : ℤ) ∈ cartan n ℤ := fun a b hab => by
    have key : ∀ c : n, ¬(c = a ∧ c = b) := fun c h => hab (h.1.symm.trans h.2)
    simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, key, if_false,
      sub_zero]
  have := LinearMap.congr_fun h ⟨_, hm⟩
  change (0 : ℤ) = (singleSubSingle i j (1 : ℤ)).val i i - (singleSubSingle i j (1 : ℤ)).val j j
    at this
  simp [hij, Ne.symm hij] at this

/-- Test (Cartan matrix of `A_2`): `⟨α_1, H_1⟩ = 2`, `⟨α_1, H_2⟩ = −1` in `sl(3)`.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
theorem simpleRoot_coroot :
    simpleRoot (R := ℤ) (N := 3) ⟨0, by norm_num⟩ (coroot ⟨0, by norm_num⟩) = 2 ∧
      simpleRoot (R := ℤ) (N := 3) ⟨0, by norm_num⟩ (coroot ⟨1, by norm_num⟩) = -1 := by
  decide

end Roots

/-- Rows, not columns: `(1, 1)` has Dynkin labels `(λ_1 − λ_2, λ_2 − λ_3) = (0, 1)` in `sl(3)`
(it is `Λ_2`, the dual of the defining representation), not `(2, 0)`.
Catalogue: qt-def-defining-standard-vector-representation-of-su-n. -/
theorem diagWeight_col2 :
    diagWeight ℤ 3 col2 (coroot ⟨0, by norm_num⟩) = 0 ∧
      diagWeight ℤ 3 col2 (coroot ⟨1, by norm_num⟩) = 1 := by
  simp only [diagWeight, Fin.sum_univ_three, col2_rowLen]
  decide

/-- Degenerate: the empty diagram `⊥` (the trivial representation) has weight `0`.
Catalogue: qt-def-defining-standard-vector-representation-of-su-n. -/
theorem diagWeight_bot (R : Type*) [CommRing R] (N : ℕ) : diagWeight R N ⊥ = 0 := by
  have h0 : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i =>
    rowLen_eq_of_mem_iff _ _ _ fun j => by simp [notMem_bot]
  simp [diagWeight, h0]

/-- The one-column diagram `(1, …, 1)` with `m` boxes. -/
def column (m : ℕ) : YoungDiagram := ⟨range m ×ˢ {0}, by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩ ha
  dsimp only at h1 h2
  simp only [coe_product, coe_range, coe_singleton, Set.mem_prod, Set.mem_Iio,
    Set.mem_singleton_iff] at ha ⊢
  omega⟩

theorem column_rowLen (m i : ℕ) : (column m).rowLen i = if i < m then 1 else 0 :=
  rowLen_eq_of_mem_iff _ _ _ fun j => by
    rw [← mem_cells]; simp only [column, mem_product, mem_range, mem_singleton]
    split_ifs <;> omega

/-- Degenerate: a full column of `N` boxes has weight `0` on `𝔥` (`ε_1 + ⋯ + ε_N = 0` on
traceless diagonal matrices), so full columns drop out, as for `SU(N)`.
Catalogue: qt-def-defining-standard-vector-representation-of-su-n. -/
theorem diagWeight_column (R : Type*) [CommRing R] (N : ℕ) : diagWeight R N (column N) = 0 := by
  ext H
  have htr : Matrix.trace ((H : sl (Fin N) R) : Matrix (Fin N) (Fin N) R) = 0 :=
    (H : sl (Fin N) R).2
  simp only [diagWeight, LinearMap.sum_apply, column_rowLen, Fin.is_lt,
    if_true, Nat.cast_one, one_smul, LinearMap.zero_apply]
  exact htr

/-- `□` is the defining representation `Fin (N + 1) → R`: `e_1` is a weight vector of weight
`diagWeight □ = ε_1` and is killed by every `E_ij`, `i < j` (a highest weight vector).
Catalogue: qt-def-defining-standard-vector-representation-of-su-n. -/
theorem box_highestWeightVector {R : Type*} [CommRing R] (N : ℕ) :
    (∀ H : cartan (Fin (N + 1)) R, ⁅H, (Pi.single 0 1 : Fin (N + 1) → R)⁆ =
      diagWeight R (N + 1) box H • (Pi.single 0 1 : Fin (N + 1) → R)) ∧
    ∀ (i j : Fin (N + 1)) (h : i < j),
      ⁅LieAlgebra.SpecialLinear.single i j h.ne (1 : R), (Pi.single 0 1 : Fin (N + 1) → R)⁆ =
        0 := by
  refine ⟨fun H => ?_, fun i j h => ?_⟩
  · have hH : ((H : sl (Fin (N + 1)) R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R).IsDiag := H.2
    have hw : diagWeight R (N + 1) box H =
        ((H : sl (Fin (N + 1)) R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R) 0 0 := by
      rw [diagWeight, LinearMap.sum_apply, Finset.sum_eq_single (0 : Fin (N + 1))]
      · change ((box.rowLen ((0 : Fin (N + 1)) : ℕ) : R)) •
          ((H : sl (Fin (N + 1)) R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R) 0 0 = _
        rw [box_rowLen]; simp
      · intro b _ hb
        change ((box.rowLen (b : ℕ) : R)) •
          ((H : sl (Fin (N + 1)) R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R) b b = 0
        rw [box_rowLen, if_neg fun h0 => hb (Fin.ext (by simp [h0]))]; simp
      · simp
    change Matrix.mulVec ((H : sl (Fin (N + 1)) R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
      (Pi.single 0 1) = diagWeight R (N + 1) box H • (Pi.single 0 1 : Fin (N + 1) → R)
    rw [hw, ← hH.diagonal_diag, Matrix.diagonal_mulVec_single]
    ext a
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  · have hj : j ≠ 0 := fun hj => by simp [hj] at h
    change Matrix.mulVec (Matrix.single i j (1 : R)) (Pi.single 0 1 : Fin (N + 1) → R) = 0
    rw [Matrix.mulVec_single_one]
    ext a
    simp [hj]

section Vacua

variable {k : Type*} [Field k] {x : kˣ} {N K : ℕ} (C : CompletedHeckeCategory x N K)

/-- The empty object (the same term as in `vacua`). -/
noncomputable def emptyObj : LabelledFramedPoints N K :=
  ⟨FramedPoints.empty, fun p => absurd p.2 (Finset.notMem_empty _),
    fun p => absurd p.2 (Finset.notMem_empty _)⟩

/-- Degenerate: when the trace on `E(λ)` vanishes, the vacua of `λ` are zero (every morphism
`λ → 0` is negligible; purification is by the trace on the source `E(λ)`).
Catalogue: qt-def-h-k-su-n-0-via-the-expansion. -/
theorem subsingleton_vacua_of_trace_zero (T : ∀ ℓ, MarkovTrace x N ℓ)
    (α : LabelledFramedPoints N K) (hT : (T α.expand).toFun = 0) :
    Subsingleton (C.vacua T α) :=
  Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun f _ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun g => by simp [CompletedHeckeCategory.pairing, hT]))

/-- A class `[f] ∈ H_K^{SU(N)}(λ, 0)`, `f ∈ π_λ H(λ̃, 0)`, vanishes iff `tr(f g) = 0` for every
`g ∈ H^{Γ_{N,K}}(0, λ)`.
Catalogue: qt-def-h-k-su-n-0-via-the-expansion. -/
theorem vacua_mk_eq_zero_iff (T : ∀ ℓ, MarkovTrace x N ℓ) (α : LabelledFramedPoints N K)
    (f : C.hom α emptyObj) :
    (Submodule.Quotient.mk f : C.vacua T α) = 0 ↔
      ∀ g : C.hom emptyObj α, (T α.expand).toFun (C.comp _ _ _ f.1 g.1) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun hf g => LinearMap.congr_fun (LinearMap.mem_ker.1 hf) g,
      fun hf => LinearMap.mem_ker.2 (LinearMap.ext hf)⟩

instance : IsEmpty (emptyObj : LabelledFramedPoints N K).expand.points :=
  ⟨fun p => by
    obtain ⟨z, -, -⟩ := mem_image.1 (mem_filter.1 p.2).1
    exact absurd z.1.2 (Finset.notMem_empty _)⟩

instance : IsEmpty FramedPoints.empty.points :=
  ⟨fun p => absurd p.2 (Finset.notMem_empty _)⟩

/-- The empty special ribbon graph between framed sets without points. -/
noncomputable def emptyGraph (N : ℕ) (ℓ₀ ℓ₁ : FramedPoints) [IsEmpty ℓ₀.points]
    [IsEmpty ℓ₁.points] : SpecialRibbonGraph N ℓ₀ ℓ₁ where
  bands := 0
  annuli := 0
  coupons := 0
  toFun := ⟨fun _ => 0, continuous_const⟩
  attach := Equiv.equivOfIsEmpty _ _
  attach_spec b := b.elim0
  coupon_uniform b := b.elim0
  injOn z := isEmptyElim z
  mem z := isEmptyElim z
  tame := ⟨⟨⟨fun _ => 0, continuous_const⟩, fun z => isEmptyElim z,
      fun y => isEmptyElim y.1⟩,
    fun b => b.elim0, fun a => a.elim0, fun c => c.elim0⟩

theorem flags_emptyGraph (N : ℕ) (ℓ₀ ℓ₁ : FramedPoints) [IsEmpty ℓ₀.points]
    [IsEmpty ℓ₁.points] : (emptyGraph N ℓ₀ ℓ₁).flags = ∅ := by
  simp [SpecialRibbonGraph.flags, emptyGraph]

/-- Non-degenerate: `H_K^{SU(N)}(0, 0) ≠ 0`. The empty graph `∅` lies in `π_0 H(0, 0) π_0`
(`π_0 = 1`) and pairs with itself to `tr(∅ ∅) = eval(∅) = 1`, so its class is not zero (the lower
half of `H_K^{SU(N)}(0, 0) = k`).
Catalogue: qt-def-h-k-su-n-0-via-the-expansion. -/
theorem nontrivial_vacua_emptyObj (T : ∀ ℓ, MarkovTrace x N ℓ) :
    Nontrivial (C.vacua T emptyObj) := by
  obtain ⟨E, hfl, hb, ha, hc⟩ : ∃ E : SpecialRibbonGraph N
      (emptyObj : LabelledFramedPoints N K).expand (emptyObj : LabelledFramedPoints N K).expand,
      E.flags = ∅ ∧ E.bands = 0 ∧ E.annuli = 0 ∧ E.coupons = 0 :=
    ⟨emptyGraph N _ _, flags_emptyGraph N _ _, rfl, rfl, rfl⟩
  have hE : C.comp _ _ _ (skeinClass x E) (skeinClass x E) = skeinClass x E :=
    C.comp_skeinClass _ _ _ _ _ _ (by simp [SpecialRibbonGraph.IsStacking, hfl])
  have hπ : C.youngIdem (emptyObj : LabelledFramedPoints N K) = HeckeCategory.id x N _ := by
    rw [C.youngIdem_eq]
    have : (emptyObj : LabelledFramedPoints N K).points.attach.toList = [] := by
      simp [Finset.toList_eq_nil, Finset.attach_eq_empty_iff]
      rfl
    rw [this, List.foldr_nil]
  have hmem : skeinClass x E ∈ C.hom emptyObj emptyObj :=
    ⟨skeinClass x E, by simp [hπ, C.id_comp, C.comp_id]⟩
  have htr : (T (emptyObj : LabelledFramedPoints N K).expand).toFun (skeinClass x E) = 1 := by
    have : IsEmpty ((Fin E.bands × unitInterval × unitInterval) ⊕
        (Fin E.annuli × Circle × unitInterval) ⊕
        (Fin E.coupons × unitInterval × unitInterval)) := by
      simp only [hb, ha, hc]; infer_instance
    rw [(T _).map_closure E (emptyGraph N .empty .empty) ⟨by simp [hfl],
      by simp [emptyGraph, Set.range_eq_empty]⟩]
    exact (T _).eval_empty _ rfl rfl rfl
  refine ⟨Submodule.Quotient.mk ⟨_, hmem⟩, 0, fun h => ?_⟩
  have h1 : (⟨_, hmem⟩ : C.hom emptyObj emptyObj) ∈ C.negligible T emptyObj emptyObj :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  have h0 := LinearMap.congr_fun (LinearMap.mem_ker.1 h1) ⟨_, hmem⟩
  change (T _).toFun (C.comp _ _ _ (skeinClass x E) (skeinClass x E)) = 0 at h0
  rw [hE, htr] at h0
  exact one_ne_zero h0

end Vacua

/-- The splitting `ℂ ≅ ⊕_{ν ∈ Unit} ℂ ⊗ ℂ` of the one-label tower with all spaces `ℂ`. -/
noncomputable def unitSplit : ℂ ≃ₗ[ℂ] ⨁ _ : Unit, ℂ ⊗[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).symm.trans (DirectSum.lid ℂ (ℂ ⊗[ℂ] ℂ) Unit).symm

/-- In the one-label tower `H(µ ⊗ n, λ) = ℂ`, `w̃ = c`, `base = b`, the preferred vector
of the path of length `n` is `c^n b` (each step tensors with `w̃` exactly once).
Catalogue: qt-con-inductive-construction-of-preferred-bases-of-h-k-su-n-n. -/
theorem preferredVector_unit (b c : ℂ) (n : ℕ) (p : Fin (n + 1) → Unit) :
    preferredVector (fun _ _ => ℂ) (fun _ _ => ℂ) (fun _ => b) (fun _ _ => c)
      (fun _ _ => unitSplit) n p = c ^ n * b := by
  induction n with
  | zero => simp [preferredVector]
  | succ n ih =>
    rw [preferredVector, ih]
    change TensorProduct.lid ℂ ℂ (DirectSum.lid ℂ (ℂ ⊗[ℂ] ℂ) Unit
      (DirectSum.of (fun _ : Unit => ℂ ⊗[ℂ] ℂ) (p (Fin.last n).castSucc) ((c ^ n * b) ⊗ₜ c))) =
        c ^ (n + 1) * b
    rw [DirectSum.lid_apply, show (default : Unit) = p (Fin.last n).castSucc from rfl,
      DirectSum.of_eq_same, TensorProduct.lid_tmul, smul_eq_mul, pow_succ]
    ring

/-- The preferred vector of a longer path lies, under the splitting, in the summand of its
penultimate label and is `v_{path'} ⊗ w̃`.
Catalogue: qt-con-inductive-construction-of-preferred-bases-of-h-k-su-n-n. -/
theorem split_preferredVector {Λ : Type*} [DecidableEq Λ] (H : ℕ → Λ → Type*)
    [∀ n l, AddCommGroup (H n l)] [∀ n l, Module ℂ (H n l)] (E : Λ → Λ → Type*)
    [∀ a b, AddCommGroup (E a b)] [∀ a b, Module ℂ (E a b)] (base : ∀ l, H 0 l)
    (w : ∀ ν l, E ν l) (split : ∀ n l, H (n + 1) l ≃ₗ[ℂ] ⨁ ν, H n ν ⊗[ℂ] E ν l) (n : ℕ)
    (p : Fin (n + 2) → Λ) :
    split n _ (preferredVector H E base w split (n + 1) p) =
      DirectSum.of _ (p (Fin.last n).castSucc)
        (preferredVector H E base w split n (Fin.init p) ⊗ₜ w _ (p (Fin.last (n + 1)))) := by
  rw [preferredVector]
  exact LinearEquiv.apply_symm_apply _ _

/-- Degenerate: with every one-step vector `w̃ = 0`, every path of positive length has preferred
vector `0` (each step tensors with `w̃` once).
Catalogue: qt-con-inductive-construction-of-preferred-bases-of-h-k-su-n-n. -/
theorem preferredVector_succ_of_w_zero {Λ : Type*} [DecidableEq Λ] (H : ℕ → Λ → Type*)
    [∀ n l, AddCommGroup (H n l)] [∀ n l, Module ℂ (H n l)] (E : Λ → Λ → Type*)
    [∀ a b, AddCommGroup (E a b)] [∀ a b, Module ℂ (E a b)] (base : ∀ l, H 0 l)
    (split : ∀ n l, H (n + 1) l ≃ₗ[ℂ] ⨁ ν, H n ν ⊗[ℂ] E ν l) (n : ℕ)
    (p : Fin (n + 2) → Λ) :
    preferredVector H E base (fun _ _ => 0) split (n + 1) p = 0 := by
  rw [preferredVector]
  erw [TensorProduct.tmul_zero, map_zero, map_zero]

section Summand

variable {Λ : Type*} [DecidableEq Λ] (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
  [∀ n, Module ℂ (V n)] (base : Λ → V 0) (w : Λ → Λ → ℂ)
  (split : ∀ n (_ : Λ), V (n + 1) ≃ₗ[ℂ] ⨁ _ : Λ, V n ⊗[ℂ] ℂ)

/-- In a tower with one-dimensional steps `E ν λ = ℂ`, nonzero `base` and nonzero `w̃` give
nonzero preferred vectors. -/
theorem preferredVector_ne_zero (hbase : ∀ l, base l ≠ 0) (hw : ∀ ν l, w ν l ≠ 0) :
    ∀ n (p : Fin (n + 1) → Λ),
      preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split n p ≠ 0
  | 0, p => hbase _
  | n + 1, p => by
    rw [preferredVector, Ne, LinearEquiv.map_eq_zero_iff]
    intro h
    have h1 := DirectSum.of_injective (β := fun ν : Λ => V n ⊗[ℂ] ℂ) _
      (h.trans (map_zero _).symm)
    have h2 := congrArg (TensorProduct.rid ℂ (V n)) h1
    rw [TensorProduct.rid_tmul, map_zero, smul_eq_zero] at h2
    exact h2.elim (hw _ _) (preferredVector_ne_zero hbase hw n _)

/-- Two paths with the same endpoint and different penultimate labels have linearly independent
preferred vectors: the summand of the splitting is chosen by the penultimate label.
Catalogue: qt-con-inductive-construction-of-preferred-bases-of-h-k-su-n-n. -/
theorem linearIndependent_preferredVector_of_penultimate_ne (hbase : ∀ l, base l ≠ 0)
    (hw : ∀ ν l, w ν l ≠ 0) (n : ℕ) (p q : Fin (n + 2) → Λ)
    (hl : p (Fin.last (n + 1)) = q (Fin.last (n + 1)))
    (hpq : p (Fin.last n).castSucc ≠ q (Fin.last n).castSucc) :
    LinearIndependent ℂ ![preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split (n + 1) p,
      preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split (n + 1) q] := by
  have hp := split_preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split n p
  have hq := split_preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split n q
  rw [← hl] at hq
  set X := preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split n (Fin.init p) ⊗ₜ[ℂ]
    w (p (Fin.last n).castSucc) (p (Fin.last (n + 1)))
  set Y := preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split n (Fin.init q) ⊗ₜ[ℂ]
    w (q (Fin.last n).castSucc) (p (Fin.last (n + 1)))
  have hne : ∀ (m : ℕ) (r : Fin (m + 1) → Λ) (c : ℂ), c ≠ 0 →
      preferredVector (fun n _ => V n) (fun _ _ => ℂ) base w split m r ⊗ₜ[ℂ] c ≠ 0 :=
    fun m r c hc h => by
      have h2 := congrArg (TensorProduct.rid ℂ (V m)) h
      rw [TensorProduct.rid_tmul, map_zero, smul_eq_zero] at h2
      exact h2.elim hc (preferredVector_ne_zero V base w split hbase hw m r)
  have hX : X ≠ 0 := hne _ _ _ (hw _ _)
  have hY : Y ≠ 0 := hne _ _ _ (hw _ _)
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h := congrArg (split n (p (Fin.last (n + 1)))) hst
  rw [map_add, map_smul, map_smul, hp, hq, map_zero] at h
  have ha := congrArg (fun v : ⨁ _ : Λ, V n ⊗[ℂ] ℂ => v (p (Fin.last n).castSucc)) h
  have hb := congrArg (fun v : ⨁ _ : Λ, V n ⊗[ℂ] ℂ => v (q (Fin.last n).castSucc)) h
  simp only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.zero_apply,
    DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hpq, DirectSum.of_eq_of_ne _ _ _ hpq.symm,
    smul_zero, add_zero, zero_add, smul_eq_zero] at ha hb
  exact ⟨ha.resolve_right hX, hb.resolve_right hY⟩

end Summand

section Preferred

variable {N K : ℕ} (C : CompletedHeckeCategory (andersenUenoParameter N K) N K)
  (T : ∀ ℓ, MarkovTrace (andersenUenoParameter N K) N ℓ)
  {μ : YoungDiagram} (hμ : μ ∈ admissible N K) (h : box ∈ admissible N K) {n : ℕ}
  (Ψ : C.purifiedHom T (boxes n h) (single μ hμ) ≃ₗ[ℂ]
    wenzlSpace N K (attachedDiagram N n μ hμ.2.le) n)
  (hΨ : ∀ i (f g : C.hom (boxes n h) (single μ hμ)),
    g.1 = C.comp _ _ _ (C.heckeRep n h (idempotent (andersenUenoParameter N K) N n i)) f.1 →
      Ψ (Submodule.Quotient.mk g) =
        wenzlGenerator N K _ n i (Ψ (Submodule.Quotient.mk f)))

/-- `w_t = Ψ(w̃_t)`.
Catalogue: qt-def-preferred-basis-vectors-w-t. -/
theorem apply_preferredBasis (t) :
    Ψ (C.preferredBasis T hμ h Ψ hΨ t) = wenzlBasis N K _ n t := by
  simp [CompletedHeckeCategory.preferredBasis]

/-- The coordinate of `f` along `w̃_t` is the `w_t`-coefficient of `Ψ f`.
Catalogue: qt-def-preferred-basis-vectors-w-t. -/
theorem preferredBasis_repr (f) (t) : (C.preferredBasis T hμ h Ψ hΨ).repr f t = Ψ f t := by
  simp [CompletedHeckeCategory.preferredBasis, wenzlBasis]

/-- Wenzl's formula (2.9) in the basis `w̃`: if `[f] = w̃_t` then the coordinates of
`[e_i f]` in the basis `w̃` are those of `π(e_i) w_t` in the basis `w` (uses that `Ψ`
intertwines the `H_n`-actions).
Catalogue: qt-def-preferred-basis-vectors-w-t. -/
theorem preferredBasis_repr_idempotent (i : Fin (n - 1)) (t)
    (f g : C.hom (boxes n h) (single μ hμ))
    (hf : Submodule.Quotient.mk f = C.preferredBasis T hμ h Ψ hΨ t)
    (hg : g.1 = C.comp _ _ _
      (C.heckeRep n h (idempotent (andersenUenoParameter N K) N n i)) f.1) :
    (C.preferredBasis T hμ h Ψ hΨ).repr (Submodule.Quotient.mk g) =
      (wenzlBasis N K _ n).repr (wenzlGenerator N K _ n i (wenzlBasis N K _ n t)) := by
  ext s
  rw [preferredBasis_repr, hΨ i f g hg, hf, apply_preferredBasis]
  rfl

/-- Rescaling: if `Ψ' = c • Ψ` for a unit `c`, then `w̃'_t = c⁻¹ • w̃_t` for every `t`, so `w̃` is
determined by `Ψ` up to one common scalar.
Catalogue: qt-def-preferred-basis-vectors-w-t. -/
theorem preferredBasis_of_smul
    (Ψ' : C.purifiedHom T (boxes n h) (single μ hμ) ≃ₗ[ℂ]
      wenzlSpace N K (attachedDiagram N n μ hμ.2.le) n)
    (hΨ' : ∀ i (f g : C.hom (boxes n h) (single μ hμ)),
      g.1 = C.comp _ _ _ (C.heckeRep n h (idempotent (andersenUenoParameter N K) N n i)) f.1 →
        Ψ' (Submodule.Quotient.mk g) =
          wenzlGenerator N K _ n i (Ψ' (Submodule.Quotient.mk f)))
    (c : ℂˣ) (hc : ∀ v, Ψ' v = (c : ℂ) • Ψ v) (t) :
    C.preferredBasis T hμ h Ψ' hΨ' t = ((c⁻¹ : ℂˣ) : ℂ) • C.preferredBasis T hμ h Ψ hΨ t := by
  apply Ψ'.injective
  rw [apply_preferredBasis, hc, map_smul, apply_preferredBasis, smul_smul]
  simp

/-- The header of `preferredBasis` carries no parameter of its own: with every argument written
out, what follows `N K` is a completed Hecke category at the source's parameter
`andersenUenoParameter N K`, then Markov traces at that parameter. A completed Hecke category at
another unit `x` is not an argument of it.
Catalogue: qt-def-preferred-basis-vectors-w-t. -/
theorem preferredBasis_header :
    @CompletedHeckeCategory.preferredBasis N K C T μ hμ h n Ψ hΨ =
      C.preferredBasis T hμ h Ψ hΨ :=
  rfl

end Preferred

section FundamentalWeights

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base) [P.IsRootSystem] [DecidableEq ι]

/-- Agreement with the source's definition: `Λ_i` is THE weight with `⟨Λ_i, H_j⟩ = δ_ij` for
every simple coroot `H_j`; the library's `RootPairing.Base.fundamentalWeight` is exactly the
element satisfying that defining condition.
Catalogue: qt-def-fundamental-weights. -/
theorem eq_fundamentalWeight_iff_coroot (i : b.support) (x : M) :
    x = b.fundamentalWeight i ↔
      ∀ j : b.support, P.toLinearMap x (P.coroot j) = if i = j then 1 else 0 := by
  have key : ∀ y : M,
      (∀ j : b.support, P.toLinearMap y (P.coroot j) = if i = j then 1 else 0) ↔
        P.toPerfPair y = b.toCoweightBasis.coord i := by
    intro y
    constructor
    · intro h
      refine b.toCoweightBasis.ext fun j => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        RootPairing.Base.toCoweightBasis_apply]
      change P.toLinearMap y (P.coroot j) = _
      rw [h j]
      exact if_congr eq_comm rfl rfl
    · intro h j
      have hj := LinearMap.congr_fun h (b.toCoweightBasis j)
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        RootPairing.Base.toCoweightBasis_apply] at hj
      change P.toLinearMap y (P.coroot j) = _ at hj
      rw [hj]
      exact if_congr eq_comm rfl rfl
  rw [key, RootPairing.Base.fundamentalWeight, LinearEquiv.eq_symm_apply]

/-- `⟨Λ_i, H_j⟩ = δ_ij`: the defining condition holds for `RootPairing.Base.fundamentalWeight`.
Catalogue: qt-def-fundamental-weights. -/
theorem fundamentalWeight_apply_coroot (i j : b.support) :
    P.toLinearMap (b.fundamentalWeight i) (P.coroot j) = if i = j then 1 else 0 :=
  (eq_fundamentalWeight_iff_coroot b i _).1 rfl j

end FundamentalWeights

end VacuaSanity
