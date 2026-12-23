import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.FormBaseChange

/-!
# Extension of a chart duality to a larger base

A chart duality whose charts have adapted Laurent frames extends along every map of rings: on
any base changes of the six modules the extended form is again a chart duality. In particular
the residue duality of a curve over a field gives the duality over every affine base.

## Main statements

* `ClassicalLanglands.DetCohomology.Lattice.ChartDuality.exists_extension`.
-/

open scoped LaurentPolynomial

universe u v

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R] {M M' M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁] {t : M ≃ₗ[R] M}
  {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M} {j : N₀ →ₗ[R] M'} {j' : N₁ →ₗ[R] M'} {k : ℕ}
  {S : Type u} [CommRing S] [Algebra R S] {L L' L₀ L₁ K₀ K₁ : Type v} [AddCommGroup L]
  [Module R L] [Module S L] [IsScalarTower R S L] [AddCommGroup L'] [Module R L'] [Module S L']
  [IsScalarTower R S L'] [AddCommGroup L₀] [Module R L₀] [Module S L₀] [IsScalarTower R S L₀]
  [AddCommGroup L₁] [Module R L₁] [Module S L₁] [IsScalarTower R S L₁]
  [AddCommGroup K₀] [Module R K₀] [Module S K₀] [IsScalarTower R S K₀]
  [AddCommGroup K₁] [Module R K₁] [Module S K₁] [IsScalarTower R S K₁]
  {t' : L ≃ₗ[S] L} {κ : L₀ →ₗ[S] L} {κ' : L₁ →ₗ[S] L} {i : K₀ →ₗ[S] L'} {i' : K₁ →ₗ[S] L'}
  {f : M →ₗ[R] L} {f₀ : M₀ →ₗ[R] L₀} {f₁ : M₁ →ₗ[R] L₁}
  {g : M' →ₗ[R] L'} {g₀ : N₀ →ₗ[R] K₀} {g₁ : N₁ →ₗ[R] K₁}

namespace ChartDuality

omit [IsScalarTower R S L] in
/-- The extended coordinates of a dual module are the values of the extended form on the frame,
and they determine the element. -/
theorem exists_extend_coeffs (P : ChartDuality t ι ι' j j') (F : LaurentFrame t k)
    {B : L →ₗ[S] L' →ₗ[S] S} (hB : ∀ m n, B (f m) (g n) = algebraMap R S (P.B m n))
    (hg : IsBaseChange S g) (ht : ∀ m, f (t m) = t' (f m)) (n : L') :
    ∃ C : Fin k × ℤ →₀ S, (∀ p : Fin k × ℤ, C p = B ((t' ^ p.2) (f (F.v p.1))) n) ∧
      Finsupp.linearCombination S (fun p => g (P.dualVec F p)) C = n := by
  let C := hg.lift ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp (P.coeffs F))
  refine ⟨C n, fun p => ?_, ?_⟩
  · refine LinearMap.congr_fun (hg.algHom_ext ((Finsupp.lapply p).comp C)
      (B ((t' ^ p.2) (f (F.v p.1)))) fun q => ?_) n
    rw [LinearMap.comp_apply, hg.lift_eq, ← map_zpow_eq ht, hB]
    simp [coeffs_apply]
  · refine LinearMap.congr_fun (hg.algHom_ext
      ((Finsupp.linearCombination S fun p => g (P.dualVec F p)).comp C) LinearMap.id fun q => ?_) n
    conv_rhs => rw [LinearMap.id_apply, ← P.sum_coeffs F q]
    rw [LinearMap.comp_apply, hg.lift_eq, LinearMap.comp_apply]
    simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum,
      algebraMap_smul]

/-- The orthogonal of an extended chart is the extended dual chart. -/
theorem extension_perp_iff (P : ChartDuality t ι ι' j j') {F : LaurentFrame t k}
    (hF : F.IsAdapted ι) {B : L →ₗ[S] L' →ₗ[S] S}
    (hB : ∀ m n, B (f m) (g n) = algebraMap R S (P.B m n))
    (hf : IsBaseChange S f) (hg : IsBaseChange S g) (hf₀ : IsBaseChange S f₀)
    (hg₀ : IsBaseChange S g₀) (ht : ∀ m, f (t m) = t' (f m))
    (hκ : ∀ p, f (ι p) = κ (f₀ p)) (hi : ∀ p, g (j p) = i (g₀ p)) (n : L') :
    (∀ p, B (κ p) n = 0) ↔ n ∈ LinearMap.range i := by
  constructor
  · intro hn
    obtain ⟨C, hC, hsum⟩ := P.exists_extend_coeffs F hB hg ht n
    rw [← hsum, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    have hneg : p.2 < 0 := by
      by_contra hle
      obtain ⟨q, hq⟩ := (hF.baseChange hf ht hf₀ hκ).zpow_mem p.1 p.2 (not_lt.1 hle)
      refine Finsupp.mem_support_iff.1 hp ?_
      rw [hC, show f (F.v p.1) = (F.baseChange hf ht).v p.1 from rfl, ← hq, hn]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, p.2 = -((l : ℤ) + 1) := ⟨(-p.2 - 1).toNat, by omega⟩
    obtain ⟨q, hq⟩ := P.exists_dualVec₀ hF (p.1, l)
    refine ⟨g₀ q, ?_⟩
    rw [← hi, hq, ← hl]
  · rintro ⟨n₀, rfl⟩ p
    have h : ∀ q : M₀, (B.comp κ).flip (i n₀) (f₀ q) = 0 := fun q => by
      refine LinearMap.congr_fun (hg₀.algHom_ext ((B (κ (f₀ q))).comp i) 0 fun l => ?_) n₀
      rw [LinearMap.comp_apply, ← hκ, ← hi, hB, (P.perp₀ _).2 ⟨l, rfl⟩ q, map_zero,
        LinearMap.zero_apply]
    exact LinearMap.congr_fun (hf₀.algHom_ext ((B.comp κ).flip (i n₀)) 0 h) p

omit [IsScalarTower R S L] [IsScalarTower R S L'] in
/-- An extended dual chart maps injectively. -/
theorem injective_extension (P : ChartDuality t ι ι' j j') {F : LaurentFrame t k}
    (hF : F.IsAdapted ι) {B : L →ₗ[S] L' →ₗ[S] S}
    (hB : ∀ m n, B (f m) (g n) = algebraMap R S (P.B m n))
    (hg₀ : IsBaseChange S g₀) (ht : ∀ m, f (t m) = t' (f m))
    (hi : ∀ p, g (j p) = i (g₀ p)) : Function.Injective i := by
  let C := hg₀.lift ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp (P.coeffs₀ F))
  have hsum := LinearMap.congr_fun (hg₀.algHom_ext
    ((Finsupp.linearCombination S fun p => g₀ (P.dualVec₀ hF p)).comp C) LinearMap.id fun q => by
      conv_rhs => rw [LinearMap.id_apply, ← P.sum_coeffs₀ hF q]
      rw [LinearMap.comp_apply, hg₀.lift_eq, LinearMap.comp_apply]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum,
        algebraMap_smul])
  refine (injective_iff_map_eq_zero i).2 fun n hn => ?_
  rw [← LinearMap.id_apply (R := S) n, ← hsum, LinearMap.comp_apply]
  suffices hC : C n = 0 by rw [hC, map_zero]
  ext p
  have := LinearMap.congr_fun (hg₀.algHom_ext ((Finsupp.lapply p).comp C)
    ((B ((t' ^ (-((p.2 : ℤ) + 1))) (f (F.v p.1)))).comp i) fun q => by
      rw [LinearMap.comp_apply, hg₀.lift_eq, LinearMap.comp_apply _ i, ← hi, ← map_zpow_eq ht, hB]
      simp [coeffs₀_apply]) n
  simpa [hn] using this

/-- **Extension of the base.**  A chart duality with adapted frames extends to every base change
of its modules. -/
theorem exists_extension {k₁ : ℕ} (P : ChartDuality t ι ι' j j') {F : LaurentFrame t k}
    (hF : F.IsAdapted ι) {F₁ : LaurentFrame t.symm k₁} (hF₁ : F₁.IsAdapted ι')
    (hf : IsBaseChange S f) (hg : IsBaseChange S g) (hf₀ : IsBaseChange S f₀)
    (hg₀ : IsBaseChange S g₀) (hf₁ : IsBaseChange S f₁) (hg₁ : IsBaseChange S g₁)
    (ht : ∀ m, f (t m) = t' (f m)) (hκ : ∀ p, f (ι p) = κ (f₀ p))
    (hκ' : ∀ p, f (ι' p) = κ' (f₁ p)) (hi : ∀ p, g (j p) = i (g₀ p))
    (hi' : ∀ p, g (j' p) = i' (g₁ p)) :
    ∃ Q : ChartDuality t' κ κ' i i', ∀ m n, Q.B (f m) (g n) = algebraMap R S (P.B m n) := by
  let B : L →ₗ[S] L' →ₗ[S] S := hf.lift
    { toFun := fun m => hg.lift ((Algebra.linearMap R S).comp (P.B m))
      map_add' := fun a b => hg.algHom_ext _ _ fun n => by simp [hg.lift_eq]
      map_smul' := fun c a => hg.algHom_ext _ _ fun n => by
        simp [hg.lift_eq, Algebra.smul_def] }
  have hB : ∀ m n, B (f m) (g n) = algebraMap R S (P.B m n) := fun m n => by
    simp [B, hf.lift_eq, hg.lift_eq]
  have htsymm : ∀ m, f (t.symm m) = t'.symm (f m) := fun m =>
    t'.injective (by rw [← ht, t.apply_symm_apply, t'.apply_symm_apply])
  refine ⟨⟨B, fun n m => ?_, fun n hn => ?_, fun φ hφ => ?_,
    P.extension_perp_iff hF hB hf hg hf₀ hg₀ ht hκ hi,
    P.symm.extension_perp_iff hF₁ hB hf hg hf₁ hg₁ htsymm hκ' hi',
    P.injective_extension hF hB hg₀ ht hi,
    P.symm.injective_extension hF₁ hB hg₁ htsymm hi'⟩, hB⟩
  · induction n using hg.inductionOn with
    | zero => exact ⟨0, fun _ _ => by simp⟩
    | add a b ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨N', hN'⟩ := hb
      refine ⟨max N N', fun z hz => ?_⟩
      have h1 := hN z (le_trans (by simp) hz)
      have h2 := hN' z (le_trans (by simp) hz)
      rw [LinearMap.flip_apply] at h1 h2 ⊢
      rw [map_add, h1, h2, add_zero]
    | smul c a ha =>
      obtain ⟨N, hN⟩ := ha
      refine ⟨N, fun z hz => ?_⟩
      have h1 := hN z hz
      rw [LinearMap.flip_apply] at h1 ⊢
      rw [map_smul, h1, smul_zero]
    | tmul n =>
      induction m using hf.inductionOn with
      | zero => exact ⟨0, fun _ _ => by simp⟩
      | add a b ha hb =>
        obtain ⟨N, hN⟩ := ha
        obtain ⟨N', hN'⟩ := hb
        refine ⟨max N N', fun z hz => ?_⟩
        rw [map_add, map_add, hN z (le_trans (by simp) hz), hN' z (le_trans (by simp) hz),
          add_zero]
      | smul c a ha =>
        obtain ⟨N, hN⟩ := ha
        exact ⟨N, fun z hz => by rw [map_smul, map_smul, hN z hz, smul_zero]⟩
      | tmul m =>
        obtain ⟨N, hN⟩ := P.bounded n m
        refine ⟨N, fun z hz => ?_⟩
        rw [LinearMap.flip_apply, ← map_zpow_eq ht, hB, show P.B ((t ^ z) m) n = 0 from hN z hz,
          map_zero]
  · obtain ⟨C, hC, hsum⟩ := P.exists_extend_coeffs F hB hg ht n
    rw [← hsum, show C = 0 from Finsupp.ext fun p => by rw [hC, hn]; rfl, map_zero]
  · let F' := F.baseChange hf ht
    refine ⟨Finsupp.linearCombination S (fun p => g (P.dualVec F p))
      (Finsupp.ofSupportFinite _ (F'.finite_values hφ)), fun m => ?_⟩
    have hdual : ∀ p, B m (g (P.dualVec F p)) = F'.c m p := fun p =>
      LinearMap.congr_fun (hf.algHom_ext (B.flip (g (P.dualVec F p)))
        ((Finsupp.lapply p).comp F'.c) fun q => by
          simp [hB, P.form_dualVec, F', F.baseChange_c_map hf ht]) m
    conv_lhs => rw [← F'.sum_eq m]
    rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
    classical
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum]
    simp only [Function.comp_apply, smul_eq_mul, hdual]
    have hval : ∀ p, Finsupp.ofSupportFinite _ (F'.finite_values hφ) p =
        φ ((t' ^ p.2) (F'.v p.1)) := fun _ => rfl
    rw [Finset.sum_subset (s₂ := (F'.c m).support ∪
        (Finsupp.ofSupportFinite _ (F'.finite_values hφ)).support) Finset.subset_union_left
        fun p _ hp => by simp [Finsupp.notMem_support_iff.1 hp],
      Finset.sum_subset (s₂ := (F'.c m).support ∪
        (Finsupp.ofSupportFinite _ (F'.finite_values hφ)).support) Finset.subset_union_right
        fun p _ hp => by simp [Finsupp.notMem_support_iff.1 hp]]
    exact Finset.sum_congr rfl fun p _ => by rw [hval, mul_comm]

end ChartDuality

end ClassicalLanglands.DetCohomology.Lattice
