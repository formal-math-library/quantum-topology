import Canon.Hopf.Irreducible
import Canon.Hopf.Representation
import Canon.Hopf.RibbonHopfAlgebra.Sanity
import Canon.Hopf.Quasitriangular.Sanity
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tests for `Hopf.IsIrreducibleRep`

The notion says that the module is simple over the algebra, and for the representations of a
monoid algebra it is Mathlib's `Representation.IsIrreducible`; it also says that the module is
not zero and each non-zero vector is cyclic. Properties: Schur's lemma, invariance under
pull-back along a surjection, irreducibility in dimension one.
Examples: the sign character of Sweedler's ribbon Hopf algebra; the quarter turn of the rational
plane, for the group algebra of `ℤ`; the full algebra of endomorphisms of a vector space.
Non-examples: the zero space; scalar representations in dimension at least two; the
two-dimensional indecomposable representation of Sweedler's algebra; the quarter turn of the
complex plane.
-/

namespace Hopf

open TensorProduct

section General

variable {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-! ### The forms of the definition -/

/-- For an `A`-module `V` whose scalars are compatible with those of `k`, the representation
`a ↦ (v ↦ a • v)` is irreducible exactly when `V` is a simple `A`-module. -/
theorem isIrreducibleRep_lsmul_iff [Module A V] [IsScalarTower k A V] :
    IsIrreducibleRep (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) ↔ IsSimpleModule A V := by
  rw [isSimpleModule_iff, isSimpleOrder_iff]
  constructor
  · rintro ⟨hV, h⟩
    refine ⟨(Submodule.nontrivial_iff A).mpr hV, fun N => ?_⟩
    rcases h (N.restrictScalars k) (fun a w hw => N.smul_mem a hw) with h0 | h1
    · left
      exact Submodule.restrictScalars_injective k A V (by rw [h0, Submodule.restrictScalars_bot])
    · right
      exact Submodule.restrictScalars_injective k A V (by rw [h1, Submodule.restrictScalars_top])
  · rintro ⟨hV, h⟩
    refine ⟨(Submodule.nontrivial_iff A).mp hV, fun N hN => ?_⟩
    let N' : Submodule A V := { N with smul_mem' := fun a w hw => hN a w hw }
    have hN' : N'.restrictScalars k = N := rfl
    rcases h N' with h0 | h1
    · left
      rw [← hN', h0, Submodule.restrictScalars_bot]
    · right
      rw [← hN', h1, Submodule.restrictScalars_top]

/-- A representation is irreducible exactly when the module is not zero and every non-zero
vector is cyclic: its images under the operators `ρ a` fill the module. -/
theorem isIrreducibleRep_iff_forall_exists (ρ : A →ₐ[k] Module.End k V) :
    IsIrreducibleRep ρ ↔ Nontrivial V ∧ ∀ v : V, v ≠ 0 → ∀ w : V, ∃ a : A, ρ a v = w := by
  constructor
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun v hv w => ?_⟩
    let N : Submodule k V := LinearMap.range ((LinearMap.applyₗ v).comp ρ.toLinearMap)
    have hN : ∀ a : A, ∀ u ∈ N, ρ a u ∈ N := by
      rintro a _ ⟨b, rfl⟩
      exact ⟨a * b, by simp⟩
    have hv' : v ∈ N := ⟨1, by simp⟩
    rcases h N hN with h0 | h1
    · rw [h0, Submodule.mem_bot] at hv'
      exact absurd hv' hv
    · have hw : w ∈ N := h1 ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := hw
      exact ⟨a, by simpa using ha⟩
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun N hN => ?_⟩
    by_cases h0 : N = ⊥
    · exact Or.inl h0
    · right
      obtain ⟨v, hvN, hv⟩ := (Submodule.ne_bot_iff N).mp h0
      refine (Submodule.eq_top_iff').mpr fun w => ?_
      obtain ⟨a, rfl⟩ := h v hv w
      exact hN a v hvN

/-! ### Properties -/

/-- The zero module carries no irreducible representation. -/
theorem not_isIrreducibleRep_of_subsingleton [Subsingleton V] (ρ : A →ₐ[k] Module.End k V) :
    ¬ IsIrreducibleRep ρ := fun h => not_nontrivial V h.1

/-- Schur's lemma: a homomorphism between irreducible representations is zero or bijective. -/
theorem isRepHom_eq_zero_or_bijective {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} (hρ : IsIrreducibleRep ρ) (hσ : IsIrreducibleRep σ)
    {f : V →ₗ[k] W} (hf : IsRepHom ρ σ f) : f = 0 ∨ Function.Bijective f := by
  have hf' : ∀ a v, f (ρ a v) = σ a (f v) := fun a v => LinearMap.congr_fun (hf a) v
  have hker : ∀ a : A, ∀ w ∈ LinearMap.ker f, ρ a w ∈ LinearMap.ker f := by
    intro a w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hf', hw, map_zero]
  have hrange : ∀ a : A, ∀ w ∈ LinearMap.range f, σ a w ∈ LinearMap.range f := by
    rintro a _ ⟨v, rfl⟩
    exact ⟨ρ a v, hf' a v⟩
  rcases hρ.2 _ hker with h0 | h1
  · rcases hσ.2 _ hrange with h0' | h1'
    · exact Or.inl (LinearMap.range_eq_bot.mp h0')
    · exact Or.inr ⟨LinearMap.ker_eq_bot.mp h0, LinearMap.range_eq_top.mp h1'⟩
  · exact Or.inl (LinearMap.ker_eq_top.mp h1)

/-- Irreducibility is not changed when the representation is pulled back along a surjective
homomorphism of algebras. -/
theorem isIrreducibleRep_comp_iff {B : Type*} [Ring B] [Algebra k B]
    (ρ : A →ₐ[k] Module.End k V) {φ : B →ₐ[k] A} (hφ : Function.Surjective φ) :
    IsIrreducibleRep (ρ.comp φ) ↔ IsIrreducibleRep ρ := by
  refine and_congr Iff.rfl (forall_congr' fun N => imp_congr ?_ Iff.rfl)
  constructor
  · intro h a w hw
    obtain ⟨b, rfl⟩ := hφ a
    exact h b w hw
  · intro h b w hw
    exact h (φ b) w hw

end General

section Field

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- Over a field every representation on a vector space of dimension one is irreducible. -/
theorem isIrreducibleRep_of_finrank_eq_one (h : Module.finrank k V = 1)
    (ρ : A →ₐ[k] Module.End k V) : IsIrreducibleRep ρ := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h
  refine ⟨Module.nontrivial_of_finrank_eq_succ h, fun N _ => ?_⟩
  have hN : Module.finrank k N ≤ 1 := h ▸ Submodule.finrank_le N
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with h0 | h1
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h1.trans h.symm))

/-- The representation on `kⁿ` in which every element acts by a scalar is irreducible only for
`n = 1`: for `n = 0` the space is zero, and for `n ≥ 2` every line is invariant. -/
theorem isIrreducibleRep_scalarRep_iff (n : ℕ) (χ : A →ₐ[k] k) :
    IsIrreducibleRep (scalarRep n χ) ↔ n = 1 := by
  constructor
  · rintro ⟨hV, h⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact absurd hV (not_nontrivial _)
      · exact hn
    let e : Fin n → k := Pi.single ⟨0, hn⟩ 1
    have he : e ≠ 0 := fun h0 => one_ne_zero (α := k) (by simpa [e] using congrFun h0 ⟨0, hn⟩)
    rcases h (k ∙ e) (fun a w hw => by
      rw [scalarRep_apply]
      exact Submodule.smul_mem _ _ hw) with h0 | h1
    · exact absurd (Submodule.span_singleton_eq_bot.mp h0) he
    · by_contra hn1
      have h2 : 1 < n := by omega
      have hmem : (Pi.single ⟨1, h2⟩ 1 : Fin n → k) ∈ k ∙ e := h1 ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have := congrFun hc ⟨1, h2⟩
      simp [e] at this
  · rintro rfl
    exact isIrreducibleRep_of_finrank_eq_one (by simp) _

/-- For a representation of a monoid over a field, the induced representation of the monoid
algebra is irreducible exactly when the representation of the monoid is irreducible in Mathlib's
sense: the lattice of its subrepresentations is simple. -/
theorem isIrreducibleRep_asAlgebraHom_iff {G : Type*} [Monoid G] (ρ : Representation k G V) :
    IsIrreducibleRep ρ.asAlgebraHom ↔ ρ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    ← isIrreducibleRep_lsmul_iff (k := k)]
  exact Iff.rfl

/-- The algebra of all endomorphisms of a non-zero vector space acts irreducibly on it. -/
theorem isIrreducibleRep_id_end [Nontrivial V] :
    IsIrreducibleRep (AlgHom.id k (Module.End k V)) := by
  refine (isIrreducibleRep_iff_forall_exists _).mpr ⟨inferInstance, fun v hv w => ?_⟩
  have hker : LinearMap.ker (LinearMap.toSpanSingleton k V v) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun c hc => by simpa [hv] using hc
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨(LinearMap.toSpanSingleton k V w).comp g, ?_⟩
  have h1 : g v = 1 := by simpa using LinearMap.congr_fun hg 1
  simp [h1]

end Field

section Examples

/-! ### Examples and non-examples -/

/-- The zero space is not an irreducible representation of the rational numbers. -/
theorem not_isIrreducibleRep_zero_space : ¬ IsIrreducibleRep (scalarRep 0 (AlgHom.id ℚ ℚ)) :=
  not_isIrreducibleRep_of_subsingleton _

/-- The algebra of all endomorphisms of the rational plane acts irreducibly on the plane. -/
theorem isIrreducibleRep_id_end_plane :
    IsIrreducibleRep (AlgHom.id ℚ (Module.End ℚ (Fin 2 → ℚ))) :=
  isIrreducibleRep_id_end

/-- Sweedler's Hopf algebra over the rationals with its triangular structure is a ribbon Hopf
algebra, and its sign character `g ↦ -1`, `x ↦ 0` is an irreducible representation of it on a
line. -/
theorem isIrreducibleRep_sweedler_signChar :
    IsRibbonHopfAlgebra ℚ (Sweedler.rMatrix (1 / 2 : ℚ) 0) (1 : Sweedler ℚ) ∧
      IsIrreducibleRep (scalarRep 1 (Sweedler.signChar (R := ℚ))) :=
  ⟨isRibbonHopfAlgebra_sweedler_one (by norm_num) 0, (isIrreducibleRep_scalarRep_iff 1 _).mpr rfl⟩

/-- The two-dimensional representation `g ↦ diag(1, -1)`, `x ↦ E₁₂` of Sweedler's Hopf algebra
is not irreducible, as the first coordinate line is invariant. Yet it is not the sum of two
non-zero invariant subspaces: an indecomposable representation need not be irreducible. -/
theorem not_isIrreducibleRep_sweedler_rep :
    ¬ IsIrreducibleRep (Sweedler.rep (R := ℚ)) ∧
      ∀ W W' : Submodule ℚ (Fin 2 → ℚ), (∀ a, ∀ w ∈ W, Sweedler.rep a w ∈ W) →
        (∀ a, ∀ w ∈ W', Sweedler.rep a w ∈ W') → IsCompl W W' → W = ⊥ ∨ W = ⊤ := by
  have he : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h => by simpa using congrFun h 0
  constructor
  · rintro ⟨-, h⟩
    rcases h (ℚ ∙ ![1, 0]) (fun a w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      refine Submodule.mem_span_singleton.mpr ⟨(a.coeffOne + a.coeffG) * c, ?_⟩
      rw [Sweedler.rep_apply, Sweedler.repMatrix_apply]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]) with h0 | h1
    · exact he (Submodule.span_singleton_eq_bot.mp h0)
    · have hmem : (![0, 1] : Fin 2 → ℚ) ∈ ℚ ∙ (![1, 0] : Fin 2 → ℚ) := h1 ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      simpa using congrFun hc 1
  · intro W W' hW hW' hc
    have key : ∀ N : Submodule ℚ (Fin 2 → ℚ), (∀ a, ∀ w ∈ N, Sweedler.rep a w ∈ N) → N ≠ ⊥ →
        (![1, 0] : Fin 2 → ℚ) ∈ N := by
      intro N hN h0
      obtain ⟨w, hwN, hw⟩ := (Submodule.ne_bot_iff N).mp h0
      by_cases h1 : w 1 = 0
      · have hw0 : w 0 ≠ 0 := fun h0' => hw (by ext i; fin_cases i <;> simp [h0', h1])
        have : (![1, 0] : Fin 2 → ℚ) = (w 0)⁻¹ • w := by
          ext i
          fin_cases i <;> simp [hw0, h1]
        rw [this]
        exact N.smul_mem _ hwN
      · have hx := hN Sweedler.x w hwN
        have : (![1, 0] : Fin 2 → ℚ) = (w 1)⁻¹ • Sweedler.rep Sweedler.x w := by
          rw [Sweedler.rep_apply, Sweedler.repMatrix_x]
          ext i
          fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, h1]
        rw [this]
        exact N.smul_mem _ hx
    by_cases h0 : W = ⊥
    · exact Or.inl h0
    · right
      by_contra h1
      have h0' : W' ≠ ⊥ := fun h => h1 (by simpa [h] using hc.sup_eq_top)
      have hmem : (![1, 0] : Fin 2 → ℚ) ∈ W ⊓ W' := ⟨key W hW h0, key W' hW' h0'⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot] at hmem
      exact he hmem

/-- The quarter turn `(a, b) ↦ (-b, a)` of the plane over a commutative ring. -/
def quarterTurn (k : Type*) [CommRing k] : (Module.End k (Fin 2 → k))ˣ :=
  Units.map (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.toMonoidHom
    ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by simp [Matrix.one_fin_two],
      by simp [Matrix.one_fin_two]⟩

/-- The representation of the group algebra of `ℤ`, the Hopf algebra of Laurent polynomials, on
the plane in which the generator acts by the quarter turn. -/
noncomputable def quarterTurnRep (k : Type*) [CommRing k] :
    MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] Module.End k (Fin 2 → k) :=
  MonoidAlgebra.lift k (Module.End k (Fin 2 → k)) (Multiplicative ℤ)
    ((Units.coeHom _).comp (zpowersHom _ (quarterTurn k)))

/-- In the quarter turn representation the generator sends `(a, b)` to `(-b, a)`. -/
theorem quarterTurnRep_of (k : Type*) [CommRing k] (v : Fin 2 → k) :
    quarterTurnRep k (MonoidAlgebra.of k _ (Multiplicative.ofAdd 1)) v = ![-v 1, v 0] := by
  rw [quarterTurnRep, MonoidAlgebra.lift_of]
  simp only [MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    Units.coeHom_apply, quarterTurn, Units.coe_map]
  ext i
  fin_cases i <;> simp [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The group algebra of `ℤ` over the rationals is a ribbon Hopf algebra with the trivial
R-matrix and ribbon element, and its quarter turn representation on the rational plane is
irreducible: there is no invariant line, as `a² + b² = 0` forces `a = b = 0`. -/
theorem isIrreducibleRep_quarterTurnRep_rat :
    IsRibbonHopfAlgebra ℚ (1 : MonoidAlgebra ℚ (Multiplicative ℤ) ⊗[ℚ] _) 1 ∧
      IsIrreducibleRep (quarterTurnRep ℚ) := by
  refine ⟨isRibbonHopfAlgebra_one_iff_isTriangular.mpr isTriangular_one,
    (isIrreducibleRep_iff_forall_exists _).mpr ⟨inferInstance, fun v hv w => ?_⟩⟩
  have hD : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (by ext i; fin_cases i <;> simp [h0, h1])
  refine ⟨((w 0 * v 0 + w 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2)) • 1 +
    ((w 1 * v 0 - w 0 * v 1) / (v 0 ^ 2 + v 1 ^ 2)) •
      MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1), ?_⟩
  rw [map_add, map_smul, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, quarterTurnRep_of]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- Over the complex numbers the quarter turn representation is not irreducible: the
eigenvectors of the quarter turn for the eigenvalue `i` form an invariant line. -/
theorem not_isIrreducibleRep_quarterTurnRep_complex : ¬ IsIrreducibleRep (quarterTurnRep ℂ) := by
  rintro ⟨-, h⟩
  set T : MonoidAlgebra ℂ (Multiplicative ℤ) := MonoidAlgebra.of ℂ _ (Multiplicative.ofAdd 1)
  let N : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (quarterTurnRep ℂ T - Complex.I • 1)
  have hN : ∀ a, ∀ w ∈ N, quarterTurnRep ℂ a w ∈ N := by
    intro a w hw
    have hw' : quarterTurnRep ℂ T w = Complex.I • w := by
      have := LinearMap.mem_ker.mp hw
      simpa [sub_eq_zero] using this
    have hcomm : quarterTurnRep ℂ T (quarterTurnRep ℂ a w) =
        quarterTurnRep ℂ a (quarterTurnRep ℂ T w) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
    refine LinearMap.mem_ker.mpr ?_
    simp [hcomm, hw']
  rcases h N hN with h0 | h1
  · have hmem : (![1, -Complex.I] : Fin 2 → ℂ) ∈ N := by
      refine LinearMap.mem_ker.mpr ?_
      rw [LinearMap.sub_apply, quarterTurnRep_of]
      ext i
      fin_cases i <;> simp
    rw [h0, Submodule.mem_bot] at hmem
    simpa using congrFun hmem 0
  · have hmem : (![1, 0] : Fin 2 → ℂ) ∈ N := h1 ▸ Submodule.mem_top
    have := LinearMap.mem_ker.mp hmem
    rw [LinearMap.sub_apply, quarterTurnRep_of] at this
    simpa using congrFun this 1

end Examples

end Hopf
