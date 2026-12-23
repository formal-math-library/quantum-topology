import Canon.Lemmas.AGS.GraphPresentation.Basic
import Canon.Lemmas.AGS.GraphPresentation.Exchange
import Canon.Lemmas.Hopf.FDRepSemisimple

/-!
# The ordered products span the presented graph algebra

By the relations of the graph algebra the products of the entries of two loops can be reordered, and
the products of two entries of one loop are linear combinations of its entries.  So the ordered
products with one entry for every loop span the algebra.

## Main results

* `AGS.GraphPresentation.relation_generator`: the matrices of the loops obey the relations.
* `AGS.GraphPresentation.span_products_eq_top`: the ordered products span the graph algebra.
* `AGS.GraphPresentation.finrank_presented_le`: a bound for its dimension.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory
open scoped Kronecker Matrix

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n} {g m : ℕ}

section Map

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)

/-- A homomorphism of algebras keeps the matrix of a two-tensor. -/
theorem pair_map (I J : ι) (u : H ⊗[ℂ] H) : (pair D A I J u).map f = pair D B I J u := by
  ext a b
  simp [pair]

/-- The relations for the images of matrices under a homomorphism of algebras are the images of the
relations for the matrices. -/
theorem relation_iff_exists_map {X : Loop g m → ∀ I, Matrix (n I) (n I) A}
    {Y : Loop g m → ∀ I, Matrix (n I) (n I) B} (hf : ∀ p I, (X p I).map f = Y p I) {I J : ι}
    {S T : Matrix (n I × n J) (n I × n J) B} : Relation D Y I J S T ↔
      ∃ S' T', Relation D X I J S' T' ∧ S'.map f = S ∧ T'.map f = T := by
  have hl : ∀ p, (X p I ⊗ₖ (1 : Matrix (n J) (n J) A)).map f = Y p I ⊗ₖ 1 := fun p => by
    ext a b
    simp [← hf, Matrix.one_apply, apply_ite f]
  have hr : ∀ p, ((1 : Matrix (n I) (n I) A) ⊗ₖ X p J).map f = 1 ⊗ₖ Y p J := fun p => by
    ext a b
    simp [← hf, Matrix.one_apply, apply_ite f]
  have hs : ∀ p, (∑ K ∈ (D.mult I J).support, ∑ a, (D.cg () I J K a)ᴴ.map (algebraMap ℂ A) *
      X p K * (D.cg () I J K a).map (algebraMap ℂ A)).map f =
        ∑ K ∈ (D.mult I J).support, ∑ a, (D.cg () I J K a)ᴴ.map (algebraMap ℂ B) *
          Y p K * (D.cg () I J K a).map (algebraMap ℂ B) := fun p => by
    have hc : ∀ {α β : Type} (N : Matrix α β ℂ),
        (N.map (algebraMap ℂ A)).map f = N.map (algebraMap ℂ B) := fun N => by
      ext a b
      simp
    ext a b
    simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← Matrix.map_apply (f := f), Matrix.map_mul, Matrix.map_mul, hf, hc, hc]
  refine ⟨fun h => ?_, ?_⟩
  · cases h with
    | fusion p => exact ⟨_, _, .fusion p, by simp [Matrix.map_mul, hl, hr, pair_map], hs p⟩
    | handle i => exact ⟨_, _, .handle i, by simp [Matrix.map_mul, hl, hr, pair_map],
        by simp [Matrix.map_mul, hl, hr, pair_map]⟩
    | exchange h => exact ⟨_, _, .exchange h, by simp [Matrix.map_mul, hl, hr, pair_map],
        by simp [Matrix.map_mul, hl, hr, pair_map]⟩
  · rintro ⟨S, T, h, rfl, rfl⟩
    cases h with
    | fusion p =>
      rw [hs]
      simp only [Matrix.map_mul, hl, hr, pair_map]
      exact .fusion p
    | handle i =>
      simp only [Matrix.map_mul, hl, hr, pair_map]
      exact .handle i
    | exchange h =>
      simp only [Matrix.map_mul, hl, hr, pair_map]
      exact .exchange h

end Map

/-- The matrices of the loops obey the relations. -/
theorem relation_generator {I J : ι} {S T : Matrix (n I × n J) (n I × n J) (Presented D g m)}
    (h : Relation D (generator D) I J S T) : S = T := by
  obtain ⟨S', T', h', rfl, rfl⟩ := (relation_iff_exists_map (X := freeMatrix)
    (RingQuot.mkAlgHom ℂ (Rel D)) fun _ _ => rfl).1 h
  ext a b
  exact RingQuot.mkAlgHom_rel ℂ (Rel.entry h' a b)

/-- The matrix of the trivial representation is the unit. -/
theorem generator_eq_one (p : Loop g m) {I : ι}
    (hI : ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) :
    generator D p I = 1 := by
  ext a b
  refine (RingQuot.mkAlgHom_rel ℂ (Rel.unit p hI a b)).trans ?_
  rw [Matrix.one_apply, Matrix.one_apply, apply_ite (RingQuot.mkAlgHom ℂ (Rel D)), map_one,
    map_zero]

/-- One of the labels is the trivial representation. -/
theorem IsSymmetry.exists_trivial {v κ : H} (h : IsSymmetry D v κ) : ∃ I, Nonempty (n I) ∧
    ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ) := by
  obtain ⟨I, ⟨e⟩⟩ := h.exhaustive (𝟙_ (FDRep ℂ H)) FDRep.simple_unit
  let f : ℂ →ₗ[ℂ] (n I → ℂ) := e.hom.1
  let f' : (n I → ℂ) →ₗ[ℂ] ℂ := e.inv.1
  have h1 : f' ∘ₗ f = LinearMap.id := congrArg Subtype.val e.hom_inv_id
  have h2 : f ∘ₗ f' = LinearMap.id := congrArg Subtype.val e.inv_hom_id
  refine ⟨I, ?_, fun ξ => Matrix.toLinAlgEquiv'.injective (LinearMap.ext fun w => ?_)⟩
  · by_contra hn
    rw [not_nonempty_iff] at hn
    refine one_ne_zero (α := ℂ) ((LinearMap.congr_fun h1 1).symm.trans ?_)
    rw [LinearMap.comp_apply, Subsingleton.elim (f 1) 0, map_zero]
  · obtain ⟨z, rfl⟩ : ∃ z, f z = w := ⟨f' w, LinearMap.congr_fun h2 w⟩
    rw [AlgEquiv.commutes]
    exact (LinearMap.congr_fun (e.hom.2 ξ) z).symm.trans (f.map_smul (Coalgebra.counit ξ) z)

/-! ### The entries of one loop -/

variable (D) in
/-- The span of the entries of the matrices of a loop. -/
def entrySpan (p : Loop g m) : Submodule ℂ (Presented D g m) :=
  Submodule.span ℂ (Set.range fun q : Σ I, n I × n I => generator D p q.1 q.2.1 q.2.2)

/-- The entries of the matrices of a loop lie in their span. -/
theorem generator_mem_entrySpan (p : Loop g m) (I : ι) (a b : n I) :
    generator D p I a b ∈ entrySpan D p :=
  Submodule.subset_span ⟨⟨I, a, b⟩, rfl⟩

/-- The entries generate the graph algebra. -/
theorem adjoin_entrySpan :
    Algebra.adjoin ℂ (⋃ p : Loop g m, (entrySpan D p : Set (Presented D g m))) = ⊤ := by
  rw [eq_top_iff, ← (AlgHom.range_eq_top (RingQuot.mkAlgHom ℂ (Rel D))).2
    (RingQuot.mkAlgHom_surjective ℂ _), ← Algebra.map_top, ← FreeAlgebra.adjoin_range_ι,
    AlgHom.map_adjoin]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨_, ⟨⟨p, I, a, b⟩, rfl⟩, rfl⟩
  exact Set.mem_iUnion.2 ⟨p, generator_mem_entrySpan p I a b⟩

/-- The unit is an entry of every loop, if the trivial representation is among the labels. -/
theorem one_le_entrySpan (h0 : ∃ I, Nonempty (n I) ∧
    ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) (p : Loop g m) :
    1 ≤ entrySpan D p := by
  obtain ⟨I, ⟨a⟩, hI⟩ := h0
  rw [Submodule.one_le]
  have := generator_mem_entrySpan (D := D) p I a a
  rwa [generator_eq_one p hI, Matrix.one_apply_eq] at this

/-- The products of the entries of two loops generate the product of their spans. -/
theorem entrySpan_mul_le {p q : Loop g m} {E : Submodule ℂ (Presented D g m)}
    (h : ∀ I J a b c d, generator D p I a b * generator D q J c d ∈ E) :
    entrySpan D p * entrySpan D q ≤ E := by
  rw [entrySpan, entrySpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  exact h _ _ _ _ _ _

/-- The entries of one loop span a subalgebra, by fusion. -/
theorem entrySpan_mul_self_le (p : Loop g m) : entrySpan D p * entrySpan D p ≤ entrySpan D p := by
  refine entrySpan_mul_le fun I J => mul_mem_of_forall_mem (σ := D.rep () I) (ρ := D.rep () J)
    (D.isUniversal ()) fun a b => ?_
  refine (congrArg (· ∈ entrySpan D p)
    (congrFun (congrFun (relation_generator (.fusion p)) a) b)).mpr ?_
  rw [Matrix.sum_apply]
  refine Submodule.sum_mem _ fun K _ => ?_
  rw [Matrix.sum_apply]
  exact Submodule.sum_mem _ fun c _ =>
    map_mul_mul_map_mem (generator_mem_entrySpan p K) _ _ a b

/-! ### The order of the loops -/

/-- The value of the place of a loop in the gluing pattern. -/
theorem Loop.val_position : ∀ p : Loop g m, (p.position : ℕ) = match p with
    | .M ν => 2 * g + (m - (ν + 1))
    | .A i => 2 * (g - (i + 1)) + 1
    | .B i => 2 * (g - (i + 1))
  | .M ν => by simp [Loop.position, Fin.val_rev]
  | .A i => by simp [Loop.position, Fin.val_rev]
  | .B i => by simp [Loop.position, Fin.val_rev]

/-- The relations exchange a loop with every loop at an earlier place in the gluing pattern. -/
theorem Loop.before_of_position_lt {p q : Loop g m} (h : q.position < p.position) :
    p.Before q ∨ ∃ i, p = .A i ∧ q = .B i := by
  rw [Fin.lt_def, Loop.val_position, Loop.val_position] at h
  match p, q, h with
  | .M ν, .M μ, h => exact .inl (Fin.lt_def.2 (by simp only at h; omega))
  | .M ν, .A i, h => exact .inl trivial
  | .M ν, .B i, h => exact .inl trivial
  | .A i, .M ν, h => simp only at h; omega
  | .A i, .A j, h => exact .inl (Fin.lt_def.2 (by simp only at h; omega))
  | .A i, .B j, h =>
    rcases eq_or_ne i j with rfl | hij
    · exact .inr ⟨i, rfl, rfl⟩
    · exact .inl (Fin.lt_def.2 (by simp only at h; omega))
  | .B i, .M ν, h => simp only at h; omega
  | .B i, .A j, h => exact .inl (Fin.lt_def.2 (by simp only at h; omega))
  | .B i, .B j, h => exact .inl (Fin.lt_def.2 (by simp only at h; omega))

/-- Every place of the gluing pattern belongs to exactly one loop. -/
theorem Loop.bijective_position : Function.Bijective (Loop.position (g := g) (m := m)) := by
  refine ⟨fun p q h => ?_, fun i => ?_⟩
  · have h := congrArg Fin.val h
    rw [Loop.val_position, Loop.val_position] at h
    match p, q, h with
    | .M ν, .M μ, h => exact congrArg _ (Fin.ext (by simp only at h; omega))
    | .M ν, .A i, h => simp only at h; omega
    | .M ν, .B i, h => simp only at h; omega
    | .A i, .M ν, h => simp only at h; omega
    | .A i, .A j, h => exact congrArg _ (Fin.ext (by simp only at h; omega))
    | .A i, .B j, h => simp only at h; omega
    | .B i, .M ν, h => simp only at h; omega
    | .B i, .A j, h => simp only at h; omega
    | .B i, .B j, h => exact congrArg _ (Fin.ext (by simp only at h; omega))
  · by_cases hi : (i : ℕ) < 2 * g
    · rcases Nat.even_or_odd' i with ⟨j, hj | hj⟩
      · exact ⟨.B ⟨g - (j + 1), by omega⟩, Fin.ext (by rw [Loop.val_position]; simp only; omega)⟩
      · exact ⟨.A ⟨g - (j + 1), by omega⟩, Fin.ext (by rw [Loop.val_position]; simp only; omega)⟩
    · exact ⟨.M ⟨m - (i - 2 * g + 1), by omega⟩, Fin.ext (by
        rw [Loop.val_position]; simp only; omega)⟩

/-- The loops in the order of their places in the gluing pattern. -/
noncomputable def Loop.equiv : Loop g m ≃ Fin (2 * g + m) :=
  Equiv.ofBijective _ Loop.bijective_position

/-- The products of the entries of two loops can be put in the order of the places. -/
theorem entrySpan_mul_le_of_position_lt {p q : Loop g m} (h : q.position < p.position) :
    entrySpan D p * entrySpan D q ≤ entrySpan D q * entrySpan D p := by
  have key : ∀ {I J : ι} {Q : Matrix (n I × n J) (n I × n J) ℂ},
      pair D _ I J (Ring.inverse (D.rMatrix ())) * (generator D p I ⊗ₖ 1) *
        pair D _ I J (D.rMatrix ()) * (1 ⊗ₖ generator D q J) =
      (1 ⊗ₖ generator D q J) * Q.map (algebraMap ℂ _) * (generator D p I ⊗ₖ 1) *
        pair D _ I J (D.rMatrix ()) → ∀ a b c d,
      generator D p I a b * generator D q J c d ∈ entrySpan D q * entrySpan D p := by
    intro I J Q hQ
    have h1 : pair D (Presented D g m) I J (D.rMatrix ()) *
        pair D _ I J (Ring.inverse (D.rMatrix ())) = 1 := by
      rw [pair, pair, ← Matrix.map_mul, ← map_mul,
        Ring.mul_inverse_cancel _ (D.isUniversal ()).isUnit, map_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have h2 : (generator D p I ⊗ₖ 1) * pair D _ I J (D.rMatrix ()) * (1 ⊗ₖ generator D q J) =
        pair D _ I J (D.rMatrix ()) * ((1 ⊗ₖ generator D q J) * Q.map (algebraMap ℂ _) *
          (generator D p I ⊗ₖ 1)) * pair D _ I J (D.rMatrix ()) := by
      rw [mul_assoc (pair D _ I J _), ← hQ]
      simp only [← mul_assoc, h1, one_mul]
    refine mul_mem_of_forall_mem (σ := D.rep () I) (ρ := D.rep () J) (D.isUniversal ())
      fun a b => ?_
    refine (congrArg (· ∈ entrySpan D q * entrySpan D p) (congrFun (congrFun h2 a) b)).mpr ?_
    exact map_mul_mul_map_mem (right_mul_map_mul_left_mem (fun a b c d => Submodule.mul_mem_mul
      (generator_mem_entrySpan q _ c d) (generator_mem_entrySpan p _ a b)) Q) _ _ a b
  refine entrySpan_mul_le fun I J => ?_
  rcases Loop.before_of_position_lt h with h | ⟨i, rfl, rfl⟩
  · exact key (relation_generator (.exchange h))
  · exact key (relation_generator (.handle i))

/-! ### The ordered products -/

variable (h0 : ∃ I, Nonempty (n I) ∧
  ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ))

include h0

/-- **The ordered products span the graph algebra**: one entry for every loop, in the order of the
places in the gluing pattern. -/
theorem span_products_eq_top : Submodule.span ℂ (Set.range
    fun q : Fin (2 * g + m) → Σ I, n I × n I => (List.ofFn fun i =>
      generator D (Loop.equiv.symm i) (q i).1 (q i).2.1 (q i).2.2).prod) = ⊤ := by
  rw [← prod_ofFn_span_range (k := ℂ) fun i (q : Σ I, n I × n I) =>
    generator D (Loop.equiv.symm i) q.1 q.2.1 q.2.2]
  refine prod_ofFn_eq_top (E := fun i => entrySpan D (Loop.equiv.symm i))
    (fun i => one_le_entrySpan h0 _) (fun i => entrySpan_mul_self_le _) (fun i j h => ?_) ?_
  · refine entrySpan_mul_le_of_position_lt ?_
    change Loop.equiv (Loop.equiv.symm i) < Loop.equiv (Loop.equiv.symm j)
    simpa using h
  · rw [← adjoin_entrySpan (D := D)]
    congr 1
    exact Loop.equiv.symm.surjective.iUnion_comp
      fun p : Loop g m => (entrySpan D p : Set (Presented D g m))

/-- The graph algebra is finite-dimensional, and its dimension is at most the number of ordered
products. -/
theorem finrank_presented_le [Fintype ι] : Module.Finite ℂ (Presented D g m) ∧
    Module.finrank ℂ (Presented D g m) ≤ (∑ I, Fintype.card (n I) ^ 2) ^ (2 * g + m) := by
  have h := span_products_eq_top (g := g) (m := m) h0
  refine ⟨⟨h ▸ Submodule.fg_span (Set.finite_range _)⟩, ?_⟩
  rw [← finrank_top, ← h]
  refine (finrank_range_le_card _).trans_eq ?_
  simp [Fintype.card_sigma, sq]

end AGS.GraphPresentation
