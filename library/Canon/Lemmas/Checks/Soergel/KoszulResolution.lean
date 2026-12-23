/-
The Koszul resolution of a polynomial ring by free bimodules.
-/
import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.Singular.Hochschild.KoszulExact
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The Koszul resolution of a polynomial ring

A bimodule over the polynomial ring `R` in `n` variables is a module over the enveloping algebra
`R ⊗ R`.  The Koszul complex of the differences `x i ⊗ 1 - 1 ⊗ x i` is a resolution of the bimodule
`R` by free bimodules of finite rank.

## Main definitions

* `Checks.Hochschild.koszulResolution k n`: the Koszul resolution of `R` over `R ⊗ R`.
-/

open CategoryTheory Limits TensorProduct Soergel

noncomputable section

namespace Checks.Hochschild

section Koszul

variable {A : Type} [CommRing A] {n : ℕ} {V : Type} [AddCommGroup V] [Module A V]

/-- The sets of `j` variables. -/
abbrev Sets (n j : ℕ) : Type :=
  {I : Finset (Fin n) // I.card = j}

/-- A family indexed by the sets of `j` variables, extended by zero to all sets. -/
def extend (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] (n j : ℕ) :
    (Sets n j → V) →ₗ[A] (Finset (Fin n) → V) where
  toFun f I := if h : I.card = j then f ⟨I, h⟩ else 0
  map_add' f g := by
    funext I
    by_cases h : I.card = j <;> simp [h]
  map_smul' c f := by
    funext I
    by_cases h : I.card = j <;> simp [h]

/-- The extension of a family agrees with it on the sets of `j` variables. -/
theorem extend_apply {j : ℕ} (f : Sets n j → V) (I : Sets n j) : extend A V n j f I.1 = f I :=
  dif_pos I.2

/-- The extension of a family is zero on the sets that do not have `j` variables. -/
theorem extend_of_ne {j : ℕ} (f : Sets n j → V) {I : Finset (Fin n)} (h : I.card ≠ j) :
    extend A V n j f I = 0 :=
  dif_neg h

/-- The restriction of a family indexed by all sets of variables to the sets of `j` variables. -/
def restrict (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] (n j : ℕ) :
    (Finset (Fin n) → V) →ₗ[A] (Sets n j → V) :=
  LinearMap.funLeft A V Subtype.val

variable (θ : Fin n → V →ₗ[A] V)

/-- The differential of the Koszul complex of a family of endomorphisms. -/
def diff (j : ℕ) : (Sets n (j + 1) → V) →ₗ[A] (Sets n j → V) :=
  restrict A V n j ∘ₗ koszulDiff θ ∘ₗ extend A V n (j + 1)

/-- The Koszul differential of the extension of a family is the extension of its differential. -/
theorem koszulDiff_extend (j : ℕ) (f : Sets n (j + 1) → V) :
    koszulDiff θ (extend A V n (j + 1) f) = extend A V n j (diff θ j f) := by
  funext J
  by_cases hJ : J.card = j
  · exact (extend_apply (A := A) (diff θ j f) ⟨J, hJ⟩).symm
  · rw [extend_of_ne _ hJ]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [extend_of_ne _ fun h => hJ (Nat.succ_injective
      ((Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)).symm.trans h)), map_zero, smul_zero]

/-- The Koszul differential vanishes on the families that live on the empty set of variables. -/
theorem koszulDiff_extend_zero (f : Sets n 0 → V) : koszulDiff θ (extend A V n 0 f) = 0 := by
  funext J
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [extend_of_ne _ (by simp), map_zero, smul_zero]

/-- The restriction of a Koszul differential is the differential of the restriction. -/
theorem restrict_koszulDiff (j : ℕ) (g : Finset (Fin n) → V) :
    restrict A V n j (koszulDiff θ g) = diff θ j (restrict A V n (j + 1) g) := by
  funext J
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : (insert i J.1).card = j + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi), J.2]
  exact congrArg (fun v => _ • θ i v)
    (extend_apply (A := A) (restrict A V n (j + 1) g) ⟨insert i J.1, h⟩).symm

/-- For endomorphisms that commute, the square of the Koszul differential is zero. -/
theorem diff_diff (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i) (j : ℕ) :
    diff θ j ∘ₗ diff θ (j + 1) = 0 := by
  refine LinearMap.ext fun f => ?_
  have h := koszulDiff_koszulDiff θ hθ (extend A V n (j + 2) f)
  rw [koszulDiff_extend, koszulDiff_extend] at h
  funext J
  rw [← extend_apply (A := A) ((diff θ j ∘ₗ diff θ (j + 1)) f) J]
  exact congrFun h J.1

end Koszul

section Resolution

open MvPolynomial

variable (k : Type) [CommRing k] (n : ℕ)

/-- The enveloping algebra `R ⊗ R` of the polynomial ring `R` in `n` variables. -/
abbrev Env : Type := MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k

/-- The multiplication `R ⊗ R → R`. -/
abbrev mulHom : Env k n →ₐ[k] MvPolynomial (Fin n) k := Algebra.TensorProduct.lmul' k

/-- The polynomial ring as a bimodule over itself. -/
abbrev ringModule : ModuleCat.{0} (Env k n) :=
  (ModuleCat.restrictScalars (mulHom k n).toRingHom).obj (ModuleCat.of _ (MvPolynomial (Fin n) k))

/-- Multiplication by the difference `x i ⊗ 1 - 1 ⊗ x i`. -/
def difference (i : Fin n) : Env k n →ₗ[Env k n] Env k n :=
  LinearMap.mulLeft (Env k n) (X i ⊗ₜ 1 - 1 ⊗ₜ X i)

/-- The Koszul complex of the differences is exact: a cycle whose value at the empty set has
product zero is a boundary. -/
theorem exists_koszulDiff_difference_eq {f : Finset (Fin n) → Env k n}
    (hf : koszulDiff (difference k n) f = 0) (h0 : mulHom k n (f ∅) = 0) :
    ∃ g, koszulDiff (difference k n) g = f := by
  let τ : Env k n ≃ₐ[k] MvPolynomial (Fin n ⊕ Fin n) k := tensorEquivSum k (Fin n) (Fin n) k
  let r (i : Fin n) : MvPolynomial (Fin n ⊕ Fin n) k := X (Sum.inl i) - X (Sum.inr i)
  have hτ (i : Fin n) (a : Env k n) : τ (difference k n i a) = r i * τ a := by
    simp [difference, τ, r]
  have hdiff (g : Finset (Fin n) → Env k n) (J : Finset (Fin n)) :
      τ (koszulDiff (difference k n) g J) =
        koszulDiff (fun i => LinearMap.mulLeft k (r i)) (fun I => τ (g I)) J := by
    simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul, hτ,
      LinearMap.mulLeft_apply]
  let φ : MvPolynomial (Fin n ⊕ Fin n) k ≃ₐ[k] MvPolynomial (Fin n ⊕ Fin n) k :=
    AlgEquiv.ofAlgHom
      (aeval (Sum.elim (fun i => X (Sum.inl i) - X (Sum.inr i)) fun i => X (Sum.inr i)))
      (aeval (Sum.elim (fun i => X (Sum.inl i) + X (Sum.inr i)) fun i => X (Sum.inr i)))
      (algHom_ext fun s => by rcases s with i | i <;> simp)
      (algHom_ext fun s => by rcases s with i | i <;> simp)
  have hmul : (mulHom k n).comp τ.symm.toAlgHom = aeval (Sum.elim X X) := by
    refine algHom_ext fun s => ?_
    rcases s with i | i
    · have h : τ.symm (X (Sum.inl i)) = X i ⊗ₜ 1 := τ.symm_apply_eq.2 (by simp [τ])
      simp [h]
    · have h : τ.symm (X (Sum.inr i)) = 1 ⊗ₜ X i := τ.symm_apply_eq.2 (by simp [τ])
      simp [h]
  have h1 := sub_mem_of_X_sub_mem ((rename Sum.inl).comp (aeval (Sum.elim X X)))
    (Ideal.span (Set.range r)) (fun s => by
      rcases s with i | i
      · simp
      · have : X (Sum.inr i) - ((rename Sum.inl).comp (aeval (Sum.elim X X))) (X (Sum.inr i)) =
            -r i := by simp [r]
        exact this ▸ neg_mem (Ideal.subset_span ⟨i, rfl⟩)) (τ (f ∅))
  have h2 : aeval (Sum.elim X X) (τ (f ∅)) = (0 : MvPolynomial (Fin n) k) := by
    rw [← hmul]
    simpa using h0
  rw [AlgHom.comp_apply, h2, map_zero, sub_zero] at h1
  obtain ⟨g, hg⟩ := exists_koszulDiff_mulLeft_eq (f := fun I => τ (f I)) Sum.inl_injective φ
    (fun i => by simp [φ, r]) (funext fun J => by
      rw [← hdiff, hf]
      exact map_zero τ) h1
  refine ⟨fun I => τ.symm (g I), funext fun J => τ.injective ?_⟩
  rw [hdiff]
  simpa using congrFun hg J

/-- The multiplications by two differences `x i ⊗ 1 - 1 ⊗ x i` commute. -/
theorem difference_comm (i j : Fin n) :
    difference k n i ∘ₗ difference k n j = difference k n j ∘ₗ difference k n i :=
  LinearMap.ext fun _ => mul_left_comm _ _ _

/-- The Koszul complex of the differences `x i ⊗ 1 - 1 ⊗ x i`: in degree `j` it is the free bimodule
on the sets of `j` variables. -/
def koszulComplex : ChainComplex (ModuleCat.{0} (Env k n)) ℕ :=
  ChainComplex.of (fun j => ModuleCat.of (Env k n) (Sets n j → Env k n))
    (fun j => ModuleCat.ofHom (diff (difference k n) j))
    fun j => ModuleCat.hom_ext (diff_diff _ (difference_comm k n) j)

/-- The differential of the Koszul complex is the one of the differences `x i ⊗ 1 - 1 ⊗ x i`. -/
theorem koszulComplex_d (j : ℕ) :
    (koszulComplex k n).d (j + 1) j = ModuleCat.ofHom (diff (difference k n) j) :=
  ChainComplex.of_d (fun j => ModuleCat.of (Env k n) (Sets n j → Env k n))
    (fun j => ModuleCat.ofHom (diff (difference k n) j)) j

/-- The multiplication as a map from the Koszul complex to the polynomial ring. -/
def augmentation : (koszulComplex k n).X 0 ⟶ ringModule k n :=
  ModuleCat.ofHom (X := Sets n 0 → Env k n) (Y := ringModule k n)
    { toFun f := mulHom k n (f ⟨∅, rfl⟩)
      map_add' _ _ := map_add _ _ _
      map_smul' c _ := map_mul (mulHom k n) c _ }

/-- The multiplication `R ⊗ R → R` takes the multiples of the differences `x i ⊗ 1 - 1 ⊗ x i` to
zero. -/
theorem mulHom_difference (i : Fin n) (a : Env k n) : mulHom k n (difference k n i a) = 0 := by
  simp [difference]

/-- The first differential of the Koszul complex followed by the augmentation is zero. -/
theorem d_augmentation : (koszulComplex k n).d 1 0 ≫ augmentation k n = 0 := by
  rw [koszulComplex_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  change mulHom k n (∑ i ∈ ∅ᶜ, _ • difference k n i (extend (Env k n) (Env k n) n 1 f _)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zsmul, mulHom_difference, smul_zero]

/-- The Koszul complex is exact in positive degrees. -/
theorem exactAt_koszulComplex (j : ℕ) : (koszulComplex k n).ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (j + 1 + 1) (j + 1) j (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro (f : Sets n (j + 1) → Env k n) hf
  replace hf : (koszulComplex k n).d (j + 1) j f = 0 := hf
  change ∃ g, (koszulComplex k n).d (j + 1 + 1) (j + 1) g = f
  rw [koszulComplex_d] at hf ⊢
  obtain ⟨g, hg⟩ := exists_koszulDiff_difference_eq k n
    (f := extend (Env k n) (Env k n) n (j + 1) f)
    ((koszulDiff_extend _ j f).trans ((congrArg _ hf).trans (map_zero _)))
    (by rw [extend_of_ne f (by simp), map_zero])
  refine ⟨restrict (Env k n) (Env k n) n (j + 2) g, ?_⟩
  refine (restrict_koszulDiff _ (j + 1) g).symm.trans ?_
  rw [hg]
  exact funext (extend_apply (A := Env k n) f)

/-- The Koszul complex in degree zero: the kernel of the multiplication is generated by the
differences. -/
theorem exact_augmentation :
    (ShortComplex.mk _ _ (d_augmentation k n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro (f : Sets n 0 → Env k n) (hf : mulHom k n (f ⟨∅, rfl⟩) = 0)
  change ∃ g, (koszulComplex k n).d 1 0 g = f
  rw [koszulComplex_d]
  obtain ⟨g, hg⟩ := exists_koszulDiff_difference_eq k n (f := extend (Env k n) (Env k n) n 0 f)
    (koszulDiff_extend_zero _ f) ((congrArg _ (extend_apply f ⟨∅, rfl⟩)).trans hf)
  refine ⟨restrict (Env k n) (Env k n) n 1 g, ?_⟩
  refine (restrict_koszulDiff _ 0 g).symm.trans ?_
  rw [hg]
  exact funext (extend_apply (A := Env k n) f)

instance epi_augmentation : Epi (augmentation k n) := by
  rw [ModuleCat.epi_iff_surjective]
  exact fun (f : MvPolynomial (Fin n) k) =>
    ⟨fun _ => f ⊗ₜ 1, (Algebra.TensorProduct.lmul'_apply_tmul f 1).trans (mul_one f)⟩

instance projective_koszulComplex (j : ℕ) : Projective ((koszulComplex k n).X j) :=
  ModuleCat.projective_of_free (Pi.basisFun (Env k n) (Sets n j))

/-- The Koszul resolution of the polynomial ring by free bimodules. -/
def koszulResolution : ProjectiveResolution (ringModule k n) where
  complex := koszulComplex k n
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨augmentation k n, d_augmentation k n⟩
  quasiIso := ⟨fun j => by
    cases j
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exact_augmentation k n, epi_augmentation k n⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · exact exactAt_koszulComplex k n _
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

variable {k n} in
/-- The operator `m ↦ x i m - m x i` on a bimodule. -/
def commutator (N : ModuleCat.{0} (Env k n)) (i : Fin n) : N →ₗ[Env k n] N :=
  LinearMap.lsmul (Env k n) N (X i ⊗ₜ 1 - 1 ⊗ₜ X i)

end Resolution

end Checks.Hochschild
