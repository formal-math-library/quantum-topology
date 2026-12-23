import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Limit

/-!
# Compatible systems of elements of finite order and the finite adeles

Let `G` be a commutative group whose elements of order dividing `n` are the elements of `Λ/nΛ`, with
`Λ` a free abelian group of finite rank. Then the group `T` of the compatible systems of elements of
finite order of `G` is the lattice `Ẑ ⊗ Λ` in `𝔸_f ⊗ Λ`.

## Main definitions and results

* `ComplementaryLemmas.RationalHomology.IsTorsionMap`: the elements of order dividing `n` are those of
  `Λ/nΛ`.
* `ComplementaryLemmas.RationalHomology.torsionEquiv`: the isomorphism of `ℚ ⊗ T` with `𝔸_f ⊗ Λ`.
-/

open IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

variable {Λ : Type} {G : Type*} [AddCommGroup Λ] [CommGroup G] {T : Subgroup (ℕ+ → G)}

/-- The group `T` consists of the compatible systems of elements of finite order of `G`, and the
homomorphism `f : Λ → T` identifies the elements of order dividing `n` with those of `Λ/nΛ`. -/
structure IsTorsionMap (f : Λ →+ Additive T) : Prop where
  mem_iff (x : ℕ+ → G) : x ∈ T ↔ x 1 = 1 ∧ ∀ m n : ℕ+, x (m * n) ^ (n : ℕ) = x m
  exists_eq_smul (n : ℕ+) (l : Λ) : (f l).toMul.1 n = 1 → ∃ l', l = (n : ℤ) • l'
  exists_apply_eq (n : ℕ+) (x : G) : x ^ (n : ℕ) = 1 → ∃ l, (f l).toMul.1 n = x

/-- An element of `Λ` in the class modulo `n` of an element of `T`. -/
def representative (f : Λ →+ Additive T) (n : ℕ+) (t : Additive T) : Λ :=
  Function.invFun (fun l => (f l).toMul.1 n) (t.toMul.1 n)

namespace IsTorsionMap

variable {f : Λ →+ Additive T} (hf : IsTorsionMap f)

include hf

theorem apply_pow (n : ℕ+) (t : Additive T) : t.toMul.1 n ^ (n : ℕ) = 1 := by
  have h := ((hf.mem_iff _).1 t.toMul.2).2 1 n
  rw [one_mul] at h
  exact h.trans ((hf.mem_iff _).1 t.toMul.2).1

theorem apply_representative (n : ℕ+) (t : Additive T) :
    (f (representative f n t)).toMul.1 n = t.toMul.1 n :=
  Function.invFun_eq (f := fun l => (f l).toMul.1 n) (hf.exists_apply_eq n _ (hf.apply_pow n t))

omit hf in
theorem apply_add (n : ℕ+) (l l' : Λ) :
    (f (l + l')).toMul.1 n = (f l).toMul.1 n * (f l').toMul.1 n := by
  rw [map_add]
  rfl

theorem apply_smul (n : ℕ+) (l : Λ) : (f ((n : ℤ) • l)).toMul.1 n = 1 := by
  rw [map_zsmul, natCast_zsmul]
  exact hf.apply_pow n (f l)

theorem apply_eq_apply_iff {n : ℕ+} {l l' : Λ} :
    (f l).toMul.1 n = (f l').toMul.1 n ↔ ∃ l'', l = l' + (n : ℤ) • l'' := by
  constructor
  · intro h
    obtain ⟨l'', hl''⟩ := hf.exists_eq_smul n (l - l') (by
      have h' := apply_add n (l - l') l' (f := f)
      rwa [sub_add_cancel, h, right_eq_mul] at h')
    exact ⟨l'', by rw [← hl'', add_sub_cancel]⟩
  · rintro ⟨l'', rfl⟩
    rw [apply_add, hf.apply_smul, mul_one]

theorem exists_representative_eq_iff {n : ℕ+} {t : Additive T} {l : Λ} :
    (∃ l', representative f n t = l + (n : ℤ) • l') ↔ t.toMul.1 n = (f l).toMul.1 n := by
  rw [← hf.apply_eq_apply_iff, hf.apply_representative]

/-- The group `T` is the limit of the groups `Λ/nΛ`. -/
theorem isLimit : IsLimit (representative f) where
  map_add n t t' := hf.exists_representative_eq_iff.2 (by
    rw [apply_add, hf.apply_representative, hf.apply_representative]
    rfl)
  map_mul n k t := hf.apply_eq_apply_iff.1 (by
    rw [← ((hf.mem_iff _).1 (f _).toMul.2).2 n k, hf.apply_representative, hf.apply_representative,
      ((hf.mem_iff _).1 t.toMul.2).2])
  eq_zero t ht := by
    refine Additive.toMul.injective (Subtype.ext (funext fun n => ?_))
    obtain ⟨l, hl⟩ := ht n
    rw [← hf.apply_representative, hl]
    exact hf.apply_smul n l
  exists_eq s hs := by
    refine ⟨.ofMul ⟨fun n => (f (s n)).toMul.1 n, (hf.mem_iff _).2 ⟨?_, fun n k => ?_⟩⟩, fun n =>
      hf.exists_representative_eq_iff.2 rfl⟩
    · have h := hf.apply_smul 1 (s 1)
      rwa [PNat.one_coe, Nat.cast_one, one_smul] at h
    · rw [((hf.mem_iff _).1 (f _).toMul.2).2 n k, hf.apply_eq_apply_iff]
      exact hs n k

end IsTorsionMap

variable {ι : Type*} (b : Module.Basis ι ℤ Λ) {f : Λ →+ Additive T} (hf : IsTorsionMap f)

/-- The residue classes of the coordinates of an element of `T`. -/
theorem coord_sub_repr_mem {t : Additive T} {n : ℕ+} {l : Λ} (h : t.toMul.1 n = (f l).toMul.1 n)
    (i : ι) : coord b hf.isLimit t i - b.repr l i ∈ multiples n := by
  obtain ⟨l', hl'⟩ := hf.exists_representative_eq_iff.2 h
  refine (congrArg (· ∈ multiples n) ?_).mp
    (add_mem (coord_sub_mem b hf.isLimit t i n) (intCast_mem_multiples n (b.repr l' i)))
  rw [hl']
  simp
  ring

variable [Finite ι]

/-- **The compatible systems of elements of finite order are `Ẑ ⊗ Λ`.** -/
def torsionEquiv : ℚ ⊗[ℤ] Additive T ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ) :=
  adelicEquiv b hf.isLimit

/-- The isomorphism does not depend on the basis. -/
theorem torsionEquiv_eq {ι' : Type*} [Finite ι'] (b' : Module.Basis ι' ℤ Λ) :
    torsionEquiv b hf = torsionEquiv b' hf :=
  adelicEquiv_eq b hf.isLimit b'

/-- The isomorphism extends the map `Λ → T`. -/
theorem torsionEquiv_baseChange (x : ℚ ⊗[ℤ] Λ) :
    torsionEquiv b hf (f.toIntLinearMap.baseChange ℚ x) = 1 ⊗ₜ x := by
  obtain ⟨q, l, rfl⟩ := WeilPairing.exists_eq_smul_tmul x
  rw [map_smul, map_smul, LinearMap.baseChange_tmul, TensorProduct.tmul_smul]
  exact congrArg (q • ·) (adelicEquiv_of_forall b hf.isLimit fun n =>
    hf.exists_representative_eq_iff.2 rfl)

/-- The isomorphism maps `T` onto `Ẑ ⊗ Λ`. -/
theorem torsionEquiv_mem_iff (x : ℚ ⊗[ℤ] Additive T) :
    (∃ t, 1 ⊗ₜ t = x) ↔ torsionEquiv b hf x ∈ profiniteLattice Λ :=
  exists_tmul_eq_iff b hf.isLimit

/-- The isomorphism is compatible with the residue classes modulo `n`. -/
theorem exists_torsionEquiv_eq_iff (t : T) (n : ℕ+) (l : Λ) :
    (∃ s ∈ profiniteLattice Λ, torsionEquiv b hf (1 ⊗ₜ .ofMul t) = 1 ⊗ₜ (1 ⊗ₜ l) + (n : ℕ) • s) ↔
      t.1 n = (f l).toMul.1 n :=
  (exists_adelicEquiv_eq_iff b hf.isLimit).trans hf.exists_representative_eq_iff

section Naturality

variable {ι' : Type*} [Finite ι'] {Λ' : Type} {G' : Type*} [AddCommGroup Λ'] [CommGroup G']
  {T' : Subgroup (ℕ+ → G')} (b' : Module.Basis ι' ℤ Λ') {f' : Λ' →+ Additive T'}
  (hf' : IsTorsionMap f')

theorem baseChange_mem_profiniteLattice (g : Λ →+ Λ') {s : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)}
    (hs : s ∈ profiniteLattice Λ) :
    (g.toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ] s ∈ profiniteLattice Λ' := by
  have h : profiniteLattice Λ ≤ (profiniteLattice Λ').comap
      ((g.toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ]).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, l, rfl⟩
    exact AddSubgroup.subset_closure ⟨a, ha, g l, rfl⟩
  exact h hs

/-- The isomorphisms are natural. -/
theorem torsionEquiv_baseChange_map {g : Λ →+ Λ'} {F : T →* T'}
    (h : ∀ l, F (f l).toMul = (f' (g l)).toMul)
    (hF : ∀ (n : ℕ+) (x y : T), x.1 n = y.1 n → (F x).1 n = (F y).1 n) (x : ℚ ⊗[ℤ] Additive T) :
    torsionEquiv b' hf' ((MonoidHom.toAdditive F).toIntLinearMap.baseChange ℚ x) =
      (g.toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ] (torsionEquiv b hf x) := by
  obtain ⟨q, t, rfl⟩ := WeilPairing.exists_eq_smul_tmul x
  have hM (z : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)) :
      (g.toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ] (q • z) =
        q • (g.toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ] z :=
    LinearMap.map_smul_of_tower _ q z
  rw [map_smul, map_smul, map_smul, hM]
  refine congrArg (q • ·) (eq_of_forall_exists_eq_add b' fun n => ?_)
  let l := representative f n t
  obtain ⟨s, hs, h₁⟩ := (exists_torsionEquiv_eq_iff b hf t.toMul n l).2
    (hf.apply_representative n t).symm
  obtain ⟨s', hs', h₂⟩ := (exists_torsionEquiv_eq_iff b' hf' (F t.toMul) n (g l)).2 (by
    rw [← h]
    exact hF _ _ _ (hf.apply_representative n t).symm)
  refine ⟨s' - (g.toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ] s,
    sub_mem hs' (baseChange_mem_profiniteLattice g hs), ?_⟩
  have h₃ := congrArg ((g.toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ]) h₁
  rw [map_add, map_nsmul] at h₃
  refine h₂.trans (Eq.trans ?_ (congrArg (· + (n : ℕ) • (s' - _)) h₃.symm))
  rw [smul_sub, add_add_sub_cancel]
  rfl

end Naturality

/-- The isomorphism is continuous on `T`. -/
theorem continuous_torsionEquiv [TopologicalSpace T]
    (hT : ∀ (n : ℕ+) t, {t' : T | t'.1 n = t.1 n} ∈ nhds t) :
    @Continuous _ _ _ (moduleTopology 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)))
      fun t : T => torsionEquiv b hf (1 ⊗ₜ .ofMul t) := by
  let : TopologicalSpace (Additive T) := inferInstanceAs (TopologicalSpace T)
  exact continuous_adelicEquiv b hf.isLimit fun n t =>
    Filter.mem_of_superset (hT n t) fun t' ht' => congrArg
      (Function.invFun fun l => (f l).toMul.1 n) ht'

end ComplementaryLemmas.RationalHomology
