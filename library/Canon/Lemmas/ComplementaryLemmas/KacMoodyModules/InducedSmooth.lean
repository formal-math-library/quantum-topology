/-
Modules over affine Kac-Moody algebras that smooth vectors generate are smooth.
-/
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Currents
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Induction

/-!
# Induced modules over affine Kac–Moody algebras are smooth

A vector of a module over the affine algebra `ĝ_κ` is smooth if `t ^ n g[[t]]` kills it for some
`n`.  The smooth vectors form a submodule: for every loop `v` there is a `p` such that, if
`t ^ n g[[t]]` kills `m`, then `t ^ (n + p) g[[t]]` kills `v m`.  So a module that smooth vectors
generate is smooth; in particular the module induced from a representation of `g` is smooth.

## Main definitions

* `ComplementaryLemmas.KacMoodyModules.smoothVectors`: the submodule of smooth vectors.

## Main results

* `ComplementaryLemmas.KacMoodyModules.isSmooth_of_span_eq_top`: a module that smooth vectors generate is
  smooth.
* `ComplementaryLemmas.KacMoodyModules.isSmooth_induced`: induced modules are smooth.
* `ComplementaryLemmas.KacMoodyModules.isSmooth_vacuumModule`: the vacuum module is smooth.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

/-- The order of a product of two Laurent series is at least the sum of bounds for the orders. -/
theorem coeff_mul_eq_zero {R : Type*} [CommRing R] {f h : LaurentSeries R} {a b m : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hh : ∀ i < b, h.coeff i = 0) (hm : m < a + b) :
    (f * h).coeff m = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rcases lt_or_ge ij.1 a with h1 | h1
  · rw [hf _ h1, zero_mul]
  · have := (Finset.mem_antidiagonal.1 hij).2.2
    rw [hh _ (by omega), mul_zero]

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- A property of loops that is additive holds on `t ^ N g[[t]]` if it holds on the elements
`f ⊗ x` with `f` of order `N` at least. -/
theorem congruence_induction {N : ℕ} {P : formalLoopAlgebra k g → Prop} (zero : P 0)
    (add : ∀ u u', P u → P u' → P (u + u'))
    (tmul : ∀ (f : LaurentSeries k) (x : g), (∀ m < (N : ℤ), f.coeff m = 0) → P (f ⊗ₜ[k] x))
    {u : formalLoopAlgebra k g} (hu : u ∈ FormalLoopAlgebra.congruence k g N) : P u := by
  obtain ⟨w, rfl⟩ := hu
  induction w using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add w w' hw hw' => rw [map_add]; exact add _ _ hw hw'
  | tmul p x =>
    refine tmul _ _ fun m hm => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', LaurentSeries.coe_algebraMap]
    rw [show m = (m - N) + N by ring, HahnSeries.coeff_single_mul_add, one_mul,
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    have : (0 : ℤ) ≤ m - N := hi ▸ Int.natCast_nonneg i
    omega

/-- The subspaces `t ^ N g[[t]]` decrease with `N`. -/
theorem congruence_anti {M N : ℕ} (h : M ≤ N) :
    FormalLoopAlgebra.congruence k g N ≤ FormalLoopAlgebra.congruence k g M := fun _ hu =>
  congruence_induction (P := (· ∈ FormalLoopAlgebra.congruence k g M)) (zero_mem _)
    (fun _ _ => add_mem) (fun f x hf => tmul_mem_congruence f x fun m hm => hf m (by omega)) hu

/-- A loop in `t g[[t]]` vanishes at `t = 0`. -/
theorem evalZero_eq_zero {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 1) : FormalLoopAlgebra.evalZero k g u = 0 := by
  refine congruence_induction (P := fun u => FormalLoopAlgebra.evalZero k g u = 0) (map_zero _)
    (fun u u' h h' => by rw [map_add, h, h', add_zero]) (fun f x hf => ?_) hu
  simp [FormalLoopAlgebra.evalZero, hf 0 (by norm_num)]

variable [CharZero k] {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

variable (κ hκ hκs) in
/-- For every loop `v` there is a `p` such that the bracket of `t ^ (N + p) g[[t]]` with `v` lies in
`t ^ N g[[t]]` for all `N`, and the cocycle vanishes there. -/
theorem exists_lie_mem_congruence (v : formalLoopAlgebra k g) :
    ∃ p : ℕ, ∀ N : ℕ, ∀ u ∈ FormalLoopAlgebra.congruence k g (N + p),
      ⁅u, v⁆ ∈ FormalLoopAlgebra.congruence k g N ∧ cocycleMap k g κ hκ hκs u v = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, fun N u _ => ⟨by rw [loop_lie_zero]; exact zero_mem _, map_zero _⟩⟩
  | add v v' hv hv' =>
    obtain ⟨p, hp⟩ := hv
    obtain ⟨p', hp'⟩ := hv'
    refine ⟨max p p', fun N u hu => ?_⟩
    have h := hp N u (congruence_anti (by gcongr; exact le_max_left _ _) hu)
    have h' := hp' N u (congruence_anti (by gcongr; exact le_max_right _ _) hu)
    exact ⟨by rw [loop_lie_add]; exact add_mem h.1 h'.1, by rw [map_add, h.2, h'.2, add_zero]⟩
  | tmul h y =>
    have hh : ∀ i < h.order, h.coeff i = 0 := fun i => HahnSeries.coeff_eq_zero_of_lt_order
    refine ⟨(1 - h.order).toNat, fun N u hu => congruence_induction
      (P := fun u => ⁅u, h ⊗ₜ[k] y⁆ ∈ FormalLoopAlgebra.congruence k g N ∧
        cocycleMap k g κ hκ hκs u (h ⊗ₜ[k] y) = 0)
      ⟨by rw [loop_zero_lie]; exact zero_mem _, by rw [map_zero, LinearMap.zero_apply]⟩
      (fun u u' h h' => ⟨by rw [loop_add_lie]; exact add_mem h.1 h'.1,
        by rw [map_add, LinearMap.add_apply, h.2, h'.2, add_zero]⟩)
      (fun f x hf => ⟨?_, ?_⟩) hu⟩
    · rw [ExtendScalars.bracket_tmul]
      exact tmul_mem_congruence _ _ fun m hm => coeff_mul_eq_zero hf hh (by omega)
    · have hE : ∀ m < ((N + (1 - h.order).toNat : ℕ) : ℤ),
          (LaurentSeries.eulerDerivation k f).coeff m = 0 := fun m hm => by
        change (m : k) * f.coeff m = 0
        rw [hf m hm, mul_zero]
      have h0 : (LaurentSeries.eulerDerivation k f * h).coeff 0 = 0 :=
        coeff_mul_eq_zero hE hh (by omega)
      simp [cocycleMap, kacMoodyCocycle, LaurentSeries.residuePairing,
        LaurentSeries.constantPairing, h0]

variable {M : Type w} [AddCommGroup M] [Module (Enveloping k g κ hκ hκs) M]

/-- A loop maps smooth vectors to smooth vectors. -/
theorem exists_loop_smul_loop_smul (v : formalLoopAlgebra k g) {m : M} {n : ℕ}
    (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g n, loop k g κ hκ hκs u • m = 0) :
    ∃ n' : ℕ, ∀ u ∈ FormalLoopAlgebra.congruence k g n',
      loop k g κ hκ hκs u • loop k g κ hκ hκs v • m = 0 := by
  obtain ⟨p, hp⟩ := exists_lie_mem_congruence κ hκ hκs v
  refine ⟨n + p, fun u hu => ?_⟩
  have h := congrArg (· • m) (loop_mul_loop_sub κ hκ hκs u v)
  simp only [sub_smul, mul_smul, hm u (congruence_anti (Nat.le_add_right n p) hu),
    hm _ (hp n u hu).1, (hp n u hu).2, smul_zero, sub_zero, map_zero, add_zero] at h
  exact h

variable (κ hκ hκs M) in
/-- The submodule of smooth vectors: those that `t ^ n g[[t]]` kills for some `n`. -/
def smoothVectors : Submodule (Enveloping k g κ hκ hκs) M where
  carrier := {m | ∃ n : ℕ, ∀ u ∈ FormalLoopAlgebra.congruence k g n, loop k g κ hκ hκs u • m = 0}
  zero_mem' := ⟨0, fun u _ => smul_zero _⟩
  add_mem' := by
    rintro m m' ⟨n, hn⟩ ⟨n', hn'⟩
    exact ⟨max n n', fun u hu => by
      rw [smul_add, hn u (congruence_anti (le_max_left _ _) hu),
        hn' u (congruence_anti (le_max_right _ _) hu), add_zero]⟩
  smul_mem' a m hm := by
    let P (m : M) : Prop :=
      ∃ n : ℕ, ∀ u ∈ FormalLoopAlgebra.congruence k g n, loop k g κ hκ hκs u • m = 0
    let S : Subalgebra k (Enveloping k g κ hκ hκs) :=
      { carrier := {a | ∀ m, P m → P (a • m)}
        mul_mem' := fun {a b} ha hb m hm => by rw [mul_smul]; exact ha _ (hb _ hm)
        add_mem' := fun {a b} ha hb m hm => by
          obtain ⟨n, hn⟩ := ha m hm
          obtain ⟨n', hn'⟩ := hb m hm
          exact ⟨max n n', fun u hu => by
            rw [add_smul, smul_add, hn u (congruence_anti (le_max_left _ _) hu),
              hn' u (congruence_anti (le_max_right _ _) hu), add_zero]⟩
        algebraMap_mem' := fun c m ⟨n, hn⟩ => ⟨n, fun u hu => by
          rw [← mul_smul, ← Algebra.commutes, mul_smul, hn u hu, smul_zero]⟩ }
    have ha : a ∈ S := eq_top_of_loop_mem κ hκ hκs S
      (fun v m ⟨_, hn⟩ => exists_loop_smul_loop_smul v hn) ▸ Algebra.mem_top
    exact ha m hm

/-- A vector is smooth if `t ^ n g[[t]]` kills it for some `n`. -/
theorem mem_smoothVectors {m : M} : m ∈ smoothVectors κ hκ hκs M ↔
    ∃ n : ℕ, ∀ u ∈ FormalLoopAlgebra.congruence k g n, loop k g κ hκ hκs u • m = 0 :=
  Iff.rfl

/-- A module is smooth if smooth vectors generate it. -/
theorem isSmooth_of_span_eq_top {s : Set M}
    (hs : Submodule.span (Enveloping k g κ hκ hκs) s = ⊤) (h : s ⊆ smoothVectors κ hκ hκs M) :
    IsSmooth k g κ hκ hκs M := fun _ =>
  Submodule.span_le.2 h (hs ▸ Submodule.mem_top)

/-- The vacuum module is smooth. -/
theorem isSmooth_vacuumModule : IsSmooth k g κ hκ hκs (VacuumModule k g κ hκ hκs) := by
  refine isSmooth_of_span_eq_top (s := {vacuum k g κ hκ hκs}) (eq_top_iff.2 fun v _ => ?_)
    (Set.singleton_subset_iff.2 ⟨0, fun u hu => ?_⟩)
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact Submodule.mem_span_singleton.2 ⟨a, by
      rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  · rw [vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨u, hu, rfl⟩

section Induced

variable (V : Type w) [AddCommGroup V] [Module (UniversalEnvelopingAlgebra k g) V]

variable (κ hκ hκs) in
/-- The map from a representation of `g` to the induced module: the class of `1 ⊗ v`. -/
def toInduced : V →+ Induced k g κ hκ hκs V :=
  (Submodule.mkQ (Submodule.span (Enveloping k g κ hκ hκs)
    (inductionRelations k g κ hκ hκs V))).toAddMonoidHom.comp
    (TensorProduct.mk ℤ (Enveloping k g κ hκ hκs) V 1).toAddMonoidHom

variable {V}

/-- The class of `a ⊗ v` is `a` times the image of `v`. -/
theorem smul_toInduced (a : Enveloping k g κ hκ hκs) (v : V) :
    a • toInduced κ hκ hκs V v = Submodule.Quotient.mk (a ⊗ₜ[ℤ] v) := by
  have h : a ⊗ₜ[ℤ] v = a • ((1 : Enveloping k g κ hκ hκs) ⊗ₜ[ℤ] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h]
  rfl

/-- The loops without a pole act on the image of a representation of `g` by their values at
`t = 0`. -/
theorem loop_smul_toInduced {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (v : V) :
    loop k g κ hκ hκs u • toInduced κ hκ hκs V v =
      toInduced κ hκ hκs V
        (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) • v) := by
  rw [smul_toInduced]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨u, hu, v, rfl⟩))

variable (κ hκ hκs V) in
/-- The image of a representation of `g` generates the induced module. -/
theorem span_range_toInduced :
    Submodule.span (Enveloping k g κ hκ hκs) (Set.range (toInduced κ hκ hκs V)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul a v =>
    rw [← smul_toInduced]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

variable (V) in
/-- The module induced from a representation of `g` is smooth. -/
theorem isSmooth_induced : IsSmooth k g κ hκ hκs (Induced k g κ hκ hκs V) := by
  refine isSmooth_of_span_eq_top (span_range_toInduced κ hκ hκs V) ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨1, fun u hu => by
    rw [loop_smul_toInduced (congruence_anti zero_le_one hu), evalZero_eq_zero hu, map_zero,
      zero_smul, map_zero]⟩

end Induced

end ComplementaryLemmas.KacMoodyModules
