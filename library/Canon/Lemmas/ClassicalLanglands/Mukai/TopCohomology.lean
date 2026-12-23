import Canon.Lemmas.ClassicalLanglands.Mukai.Acyclicity
import Canon.Lemmas.ClassicalLanglands.Mukai.NullHomotopy
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The top cohomology of a complex with torsion cohomology

Let `R` be a Noetherian local ring with maximal ideal `m` and `C` a complex of finite projective
modules in degrees `0` to `g` whose cohomology is killed by powers of every element of `m`.
Suppose that `C ⊗ R/m` has one-dimensional `H⁰`, and that an ideal `J` modulo which `C` has a
cocycle of degree zero outside `m C⁰` contains `m`. Then `m` contains no regular sequence longer
than `g`; if it contains one of length `g`, the only cohomology of `C` is in degree `g`, and there
it is the residue field. For the derived push-forward of the Poincaré bundle near the origin of the
dual abelian variety the last hypothesis is the universal property of the bundle. The proof
applies the acyclicity lemma to `C` and to its dual, so uses neither `Ext` nor Koszul complexes.

## Main results

* `CochainFamily.length_le_of_exists_cocycle`: the bound on regular sequences.
* `CochainFamily.quotient_top_equiv_residueField`: the top cohomology.
-/

universe u v

namespace CochainFamily

open IsLocalRing RingTheory.Sequence Module

variable {R : Type u} [CommRing R]

/-- A linear functional sends `J • M` into `J`. -/
theorem dual_apply_mem {M : Type*} [AddCommGroup M] [Module R M] {J : Ideal R} {x : M}
    (hx : x ∈ J • (⊤ : Submodule R M)) (f : Dual R M) : f x ∈ J :=
  Submodule.smul_induction_on hx (fun r hr y _ => by simpa using J.mul_mem_right _ hr)
    (fun y z hy hz => by simpa using J.add_mem hy hz)

/-- An element of a finite free module lies in `J • M` if all its functional values lie in `J`. -/
theorem mem_smul_top_of_forall_dual {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] {J : Ideal R} {x : M} (h : ∀ f : Dual R M, f x ∈ J) :
    x ∈ J • (⊤ : Submodule R M) := by
  rw [← (Free.chooseBasis R M).sum_repr x]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (h ((Free.chooseBasis R M).coord i)) trivial

/-- A sequence weakly regular on the ring is weakly regular on every flat module. -/
theorem isWeaklyRegular_of_flat {M : Type*} [AddCommGroup M] [Module R M] [Module.Flat R M]
    {rs : List R} (h : IsWeaklyRegular R rs) : IsWeaklyRegular M rs :=
  ((TensorProduct.rid R M).isWeaklyRegular_congr rs).1 (h.isWeaklyRegular_lTensor (M₂ := M))

variable [IsLocalRing R]

/-- A proper submodule of a finitely generated module is killed by a surjection onto the residue
field. -/
theorem exists_surjective_to_residue {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {N : Submodule R M} (hN : N ≠ ⊤) :
    ∃ f : M →ₗ[R] R ⧸ maximalIdeal R, Function.Surjective f ∧ ∀ x ∈ N, f x = 0 := by
  obtain ⟨N', hN', hle⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN
  have : IsSimpleModule R (M ⧸ N') := isSimpleModule_iff_isCoatom.2 hN'
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  obtain rfl := eq_maximalIdeal hI
  refine ⟨e.toLinearMap ∘ₗ N'.mkQ, e.surjective.comp N'.mkQ_surjective, fun x hx => ?_⟩
  simp [(Submodule.Quotient.mk_eq_zero N').2 (hle hx)]

variable [IsNoetherianRing R] {C : ℤ → Type v} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
  [∀ i, Module.Finite R (C i)] [∀ i, Module.Projective R (C i)]
  (d : ∀ i j, C i →ₗ[R] C j) (hd : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d j k (d i j x) = 0)
  {g : ℕ} (hneg : ∀ i, i < 0 → Subsingleton (C i)) (hpos : ∀ i, (g : ℤ) < i → Subsingleton (C i))

omit [IsNoetherianRing R] [∀ i, Module.Finite R (C i)] in
include hd hneg hpos in
/-- A complex with a cocycle of degree zero modulo `m`, outside `m C⁰`, is not exact. -/
theorem not_exact_of_exists_cocycle {x₀ : C 0} (hx₀ : x₀ ∉ maximalIdeal R • (⊤ : Submodule R _))
    (hdx₀ : d 0 1 x₀ ∈ maximalIdeal R • (⊤ : Submodule R _)) :
    ¬∀ i j k, i + 1 = j → j + 1 = k → ∀ z, d j k z = 0 → z ∈ LinearMap.range (d i j) := by
  intro hex
  obtain ⟨h, hh⟩ := exists_homotopy d d hpos hd 1 (fun _ => LinearMap.id) (by simp)
    (fun i j k hij hjk _ z hz => by simpa using hex i j k hij hjk z hz)
    (fun i hi x => by
      have := hpos ((g : ℤ) + 1) (by omega)
      simpa using hex i g (g + 1) hi rfl x (Subsingleton.elim _ _)) (g + 1)
  refine hx₀ ?_
  have := hh (-1) 0 1 (by omega) (by omega) (by omega) x₀
  have := hneg (-1) (by omega)
  rw [Subsingleton.elim (h 0 (-1) x₀) 0, map_zero, zero_add, one_pow, one_smul,
    LinearMap.id_apply] at *
  rw [‹x₀ = _›]
  exact (Submodule.smul_top_le_comap_smul_top _ (h 1 0)) hdx₀

variable (htors : ∀ r ∈ maximalIdeal R, ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, d j k z = 0 →
  ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (d i j))

omit [∀ i, Module.Projective R (C i)] in
include hneg hpos htors in
/-- A single power of an element of `m` kills all cohomology. -/
theorem exists_pow_smul_mem_range {r : R} (hr : r ∈ maximalIdeal R) :
    ∃ n : ℕ, ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, d j k z = 0 →
      r ^ n • z ∈ LinearMap.range (d i j) := by
  have huniform : ∀ j : ℤ, ∃ n : ℕ, ∀ z, d j (j + 1) z = 0 →
      r ^ n • z ∈ LinearMap.range (d (j - 1) j) := fun j => by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker (d j (j + 1)))
    choose n hn using fun z : s => htors r hr (j - 1) j (j + 1) (by omega) rfl z.1
      (LinearMap.mem_ker.1 (hs.le (Submodule.subset_span z.2)))
    refine ⟨Finset.univ.sup n, fun z hz => ?_⟩
    have hle : Submodule.span R (s : Set (C j)) ≤
        (LinearMap.range (d (j - 1) j)).comap (r ^ Finset.univ.sup n • LinearMap.id) :=
      Submodule.span_le.2 fun y hy => by
        obtain ⟨c, hc⟩ := pow_dvd_pow r (Finset.le_sup (f := n) (Finset.mem_univ ⟨y, hy⟩))
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, hc,
          mul_comm, mul_smul]
        exact Submodule.smul_mem _ c (hn ⟨y, hy⟩)
    simpa using hle (hs.symm ▸ hz : z ∈ Submodule.span R (s : Set (C j)))
  choose n hn using huniform
  refine ⟨(Finset.Icc (0 : ℤ) g).sup n, fun i j k hij hjk z hz => ?_⟩
  obtain rfl : i = j - 1 := by omega
  obtain rfl : k = j + 1 := hjk.symm
  by_cases hj : j ∈ Finset.Icc (0 : ℤ) g
  · obtain ⟨c, hc⟩ := pow_dvd_pow r (Finset.le_sup (f := n) hj)
    simpa [hc, mul_comm _ c, mul_smul] using Submodule.smul_mem _ c (hn j z hz)
  · have : Subsingleton (C j) := by
      rcases not_and_or.1 (fun h => hj (Finset.mem_Icc.2 h)) with h | h
      · exact hneg j (by omega)
      · exact hpos j (by omega)
    exact ⟨0, Subsingleton.elim _ _⟩

include hd hneg hpos htors in
/-- The dual complex, reindexed into degrees `0` to `g`, again has torsion cohomology. -/
theorem exists_pow_smul_mem_range_dual {r : R} (hr : r ∈ maximalIdeal R) (i j k : ℤ)
    (hij : i + 1 = j) (hjk : j + 1 = k) (ψ : Dual R (C (g - j)))
    (hψ : (d (g - k) (g - j)).dualMap ψ = 0) :
    ∃ n : ℕ, r ^ n • ψ ∈ LinearMap.range (d (g - j) (g - i)).dualMap := by
  by_cases hj : (g : ℤ) < j
  · have := hneg (g - j) (by omega)
    exact ⟨0, 0, LinearMap.ext fun x => by simp [Subsingleton.elim x 0]⟩
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_range d hneg hpos htors hr
  obtain ⟨h, hh⟩ := exists_homotopy d d hpos hd (r ^ N) (fun _ => LinearMap.id) (by simp)
    (fun i j k hij hjk _ z hz => hN i j k hij hjk z hz)
    (fun i hi x => hN i g (g + 1) hi rfl x
      (by have := hpos ((g : ℤ) + 1) (by omega); exact Subsingleton.elim _ _)) (g + 1)
  refine ⟨N * (g + 1), ψ ∘ₗ h (g - i) (g - j), LinearMap.ext fun x => ?_⟩
  have hψ0 : ψ (d (g - k) (g - j) (h (g - j) (g - k) x)) = 0 := LinearMap.congr_fun hψ _
  have := congrArg ψ (hh (g - k) (g - j) (g - i) (by omega) (by omega) (by omega) x)
  simpa [map_add, hψ0, pow_mul] using this.symm

variable {rs : List R} (hrs : IsWeaklyRegular R rs) (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R)

omit [IsNoetherianRing R] [∀ i, Module.Finite R (C i)] in
include hd hneg htors hrs hmem in
/-- The complex is exact in degrees less than the length of a regular sequence in `m`. -/
theorem exact_of_lt_length (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (hj : j < rs.length)
    (z : C j) (hz : d j k z = 0) : z ∈ LinearMap.range (d i j) :=
  exact_of_isWeaklyRegular rs C d hd (fun _ => isWeaklyRegular_of_flat hrs)
    (fun r hr => htors r (hmem r hr)) 0 hneg i j k hij hjk (by simpa using hj) z hz

variable {x₀ : C 0} (hx₀ : x₀ ∉ maximalIdeal R • (⊤ : Submodule R (C 0)))
  (hdx₀ : d 0 1 x₀ ∈ maximalIdeal R • (⊤ : Submodule R (C 1)))

omit [IsNoetherianRing R] [∀ i, Module.Finite R (C i)] in
include hd hneg hpos htors hrs hmem hx₀ hdx₀ in
/-- A regular sequence in `m` has length at most the amplitude of the complex. -/
theorem length_le_of_exists_cocycle : rs.length ≤ g := by
  by_contra hlt
  refine not_exact_of_exists_cocycle d hd hneg hpos hx₀ hdx₀ fun i j k hij hjk z hz => ?_
  by_cases hj : j ≤ g
  · exact exact_of_lt_length d hd hneg htors hrs hmem i j k hij hjk (by omega) z hz
  · have := hpos j (by omega)
    exact ⟨0, Subsingleton.elim _ _⟩

variable (hline : ∀ x : C 0, d 0 1 x ∈ maximalIdeal R • (⊤ : Submodule R (C 1)) →
    ∃ a : R, x - a • x₀ ∈ maximalIdeal R • (⊤ : Submodule R (C 0)))

omit [IsNoetherianRing R] in
include hx₀ hdx₀ hline in
/-- The last cohomology of the dual complex is cyclic, spanned by one class `q` with annihilator a
proper ideal `I` and with a linear coefficient map `L`, and modulo `I` the complex has a cocycle
of degree zero outside `m C⁰`. -/
theorem exists_dual_cyclic {o p : ℤ} (ho : o = 0) (hp : p = 1) :
    ∃ (q : Dual R (C o)) (L : Dual R (C o) →ₗ[R] R) (I : Ideal R) (x : C o),
      q ∉ LinearMap.range (d o p).dualMap ∧ I ≤ maximalIdeal R ∧
      x ∉ maximalIdeal R • (⊤ : Submodule R (C o)) ∧ d o p x ∈ I • (⊤ : Submodule R (C p)) ∧
      (∀ r, r ∈ I ↔ r • q ∈ LinearMap.range (d o p).dualMap) ∧
      (∀ ψ, ψ - L ψ • q ∈ LinearMap.range (d o p).dualMap) ∧
      (∀ η, L ((d o p).dualMap η) ∈ I) := by
  subst ho hp
  have : ∀ i, Module.Free R (C i) := fun i => Module.free_of_flat_of_isLocalRing
  set B := LinearMap.range (d 0 1).dualMap with hB
  obtain ⟨f, hf⟩ : ∃ f : Dual R (C 0), f x₀ ∉ maximalIdeal R := by
    by_contra! h
    exact hx₀ (mem_smul_top_of_forall_dual h)
  obtain ⟨c, hc⟩ := (notMem_maximalIdeal.1 hf).exists_left_inv
  obtain ⟨q, hq⟩ : ∃ q : Dual R (C 0), q x₀ = 1 := ⟨c • f, by simpa using hc⟩
  have hqB : q ∉ B := by
    rintro ⟨η, hη⟩
    have : q x₀ ∈ maximalIdeal R := hη ▸ dual_apply_mem hdx₀ η
    exact (maximalIdeal.isMaximal R).isPrime.one_notMem (hq ▸ this)
  have hspan : B ⊔ Submodule.span R {q} = ⊤ := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hℓ0⟩ := exists_surjective_to_residue hne
    obtain ⟨L, hL⟩ := Module.projective_lifting_property (maximalIdeal R).mkQ ℓ
      (maximalIdeal R).mkQ_surjective
    have hL' : ∀ ψ, Ideal.Quotient.mk (maximalIdeal R) (L ψ) = ℓ ψ := LinearMap.congr_fun hL
    obtain ⟨x, hx⟩ := (Module.evalEquiv R (C 0)).surjective L
    have hev : ∀ ψ : Dual R (C 0), ψ x = L ψ := fun ψ => LinearMap.congr_fun hx ψ
    obtain ⟨a, ha⟩ := hline x (mem_smul_top_of_forall_dual fun η => by
      rw [← LinearMap.dualMap_apply, hev, ← Ideal.Quotient.eq_zero_iff_mem, hL']
      exact hℓ0 _ (Submodule.mem_sup_left ⟨η, rfl⟩))
    have hqx : q x ∈ maximalIdeal R := by
      rw [hev, ← Ideal.Quotient.eq_zero_iff_mem, hL']
      exact hℓ0 _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))
    have hq' := dual_apply_mem ha q
    rw [map_sub, map_smul, hq, smul_eq_mul, mul_one] at hq'
    obtain ⟨ψ, hψ⟩ := hℓ (Ideal.Quotient.mk _ 1)
    have hψ' := dual_apply_mem ha ψ
    rw [map_sub, map_smul, hev, smul_eq_mul] at hψ'
    have hψ1 : L ψ ∈ maximalIdeal R := by
      rw [← sub_add_cancel (L ψ) (a * ψ x₀)]
      exact (maximalIdeal R).add_mem hψ'
        ((maximalIdeal R).mul_mem_right (ψ x₀) (by simpa using (maximalIdeal R).sub_mem hqx hq'))
    rw [← Ideal.Quotient.eq_zero_iff_mem, hL', hψ, map_one] at hψ1
    exact one_ne_zero hψ1
  let ev : R →ₗ[R] Dual R (C 0) ⧸ B := LinearMap.toSpanSingleton R _ (B.mkQ q)
  have hev_apply : ∀ c, ev c = B.mkQ (c • q) := fun c => by simp [ev]
  have hsurj : Function.Surjective ev := fun y => by
    obtain ⟨ψ, rfl⟩ := B.mkQ_surjective y
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top (x := ψ))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine ⟨c, ?_⟩
    rw [hev_apply, map_add, (Submodule.Quotient.mk_eq_zero B).2 hb |> (show B.mkQ b = 0 from ·),
      zero_add]
  let e := ev.quotKerEquivOfSurjective hsurj
  obtain ⟨L, hL⟩ := Module.projective_lifting_property (LinearMap.ker ev).mkQ
    (e.symm.toLinearMap ∘ₗ B.mkQ) (LinearMap.ker ev).mkQ_surjective
  have hLe : ∀ ψ, ev (L ψ) = B.mkQ ψ := fun ψ => by
    have h := congrArg e (LinearMap.congr_fun hL ψ)
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
      at h
    simpa using h
  have hJ : ∀ η, L ((d 0 1).dualMap η) ∈ LinearMap.ker ev := fun η => by
    rw [LinearMap.mem_ker, hLe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨η, rfl⟩
  have hJm : LinearMap.ker ev ≤ maximalIdeal R := le_maximalIdeal fun htop => hqB <| by
    have : (1 : R) ∈ LinearMap.ker ev := htop ▸ Submodule.mem_top
    simpa [hev_apply] using this
  obtain ⟨x, hx⟩ := (Module.evalEquiv R (C 0)).surjective L
  have hev : ∀ ψ : Dual R (C 0), ψ x = L ψ := fun ψ => LinearMap.congr_fun hx ψ
  refine ⟨q, L, LinearMap.ker ev, x, hqB, hJm, fun hxm => ?_,
    mem_smul_top_of_forall_dual fun η => ?_, fun r => ?_, fun ψ => ?_, hJ⟩
  · have h1 : (1 : R) - L q ∈ LinearMap.ker ev := by
      rw [LinearMap.mem_ker, map_sub, hLe, hev_apply, one_smul, sub_self]
    exact (maximalIdeal.isMaximal R).isPrime.one_notMem (by
      simpa [hev] using (maximalIdeal R).add_mem (hJm h1) (dual_apply_mem hxm q))
  · rw [← LinearMap.dualMap_apply, hev]
    exact hJ η
  · rw [LinearMap.mem_ker, hev_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← hLe, hev_apply, Submodule.mkQ_apply]

variable (huniv : ∀ (J : Ideal R) (x : C 0), x ∉ maximalIdeal R • (⊤ : Submodule R (C 0)) →
    d 0 1 x ∈ J • (⊤ : Submodule R (C 1)) → maximalIdeal R ≤ J)

omit [IsNoetherianRing R] in
include hx₀ hdx₀ hline huniv in
/-- The last cohomology of the dual complex is the residue field: it is spanned by one class `q`,
with a linear coefficient map `L`, and is killed by `m`. -/
theorem exists_dual_generator {o p : ℤ} (ho : o = 0) (hp : p = 1) :
    ∃ (q : Dual R (C o)) (L : Dual R (C o) →ₗ[R] R),
      q ∉ LinearMap.range (d o p).dualMap ∧
      (∀ r ∈ maximalIdeal R, r • q ∈ LinearMap.range (d o p).dualMap) ∧
      (∀ ψ, ψ - L ψ • q ∈ LinearMap.range (d o p).dualMap) ∧
      (∀ η, L ((d o p).dualMap η) ∈ maximalIdeal R) := by
  obtain ⟨q, L, I, x, hq, hIm, hx, hdx, hI, hL, hLI⟩ := exists_dual_cyclic d hx₀ hdx₀ hline ho hp
  subst ho hp
  exact ⟨q, L, hq, fun r hr => (hI r).1 (huniv I x hx hdx hr), hL, fun η => hIm (hLI η)⟩

include hd hneg hpos htors hrs hmem hx₀ hdx₀ hline huniv in
/-- If `m` contains a regular sequence of length `g` then the cohomology in degree `g` is the
residue field. -/
theorem quotient_top_equiv_residueField (hlen : rs.length = g) {i j : ℤ} (hij : i + 1 = j)
    (hj : j = g) : Nonempty ((C j ⧸ LinearMap.range (d i j)) ≃ₗ[R] R ⧸ maximalIdeal R) := by
  subst hj
  have : ∀ i, Module.Free R (C i) := fun i => Module.free_of_flat_of_isLocalRing
  let D : ℤ → Type _ := fun i => Dual R (C (g - i))
  let dD : ∀ i j, D i →ₗ[R] D j := fun i j => (d (g - j) (g - i)).dualMap
  have hdD : ∀ i j k, i + 1 = j → j + 1 = k → ∀ ψ, dD j k (dD i j ψ) = 0 :=
    fun i j k h₁ h₂ ψ => LinearMap.ext fun x => by
      change ψ (d (g - j) (g - i) (d (g - k) (g - j) x)) = 0
      rw [hd (g - k) (g - j) (g - i) (by omega) (by omega) x, map_zero]
  have hDpos : ∀ i, (g : ℤ) < i → Subsingleton (D i) := fun i hi => by
    have := hneg (g - i) (by omega)
    exact ⟨fun f f' => LinearMap.ext fun x => by simp [Subsingleton.elim x 0]⟩
  have hDneg : ∀ i, i < 0 → Subsingleton (D i) := fun i hi => by
    have := hpos (g - i) (by omega)
    exact ⟨fun f f' => LinearMap.ext fun x => by simp [Subsingleton.elim x 0]⟩
  have hCex := exact_of_lt_length d hd hneg htors hrs hmem
  have hDex : ∀ i j k, i + 1 = j → j + 1 = k → j < (g : ℤ) → ∀ ψ, dD j k ψ = 0 →
      ψ ∈ LinearMap.range (dD i j) := fun i j k h₁ h₂ h₃ =>
    exact_of_isWeaklyRegular rs D dD hdD (fun _ => isWeaklyRegular_of_flat hrs)
      (fun r hr i j k h₁ h₂ ψ hψ =>
        exists_pow_smul_mem_range_dual d hd hneg hpos htors (hmem r hr) i j k h₁ h₂ ψ hψ)
      0 hDneg i j k h₁ h₂ (by omega)
  -- `m` kills the top cohomology, as it kills that of the dual complex
  have hkill : ∀ r ∈ maximalIdeal R, ∀ i j : ℤ, i + 1 = j → j = g → ∀ z : C j,
      r • z ∈ LinearMap.range (d i j) := by
    intro r hr i j hij hj z
    obtain rfl : j = (g : ℤ) - 0 := by omega
    obtain rfl : i = (g : ℤ) - 1 := by omega
    obtain ⟨h, hh⟩ := exists_homotopy dD dD hDpos hdD 1 (fun i => r • LinearMap.id)
      (fun _ _ _ _ => by simp)
      (fun i j k h₁ h₂ h₃ ψ hψ => by simpa using hDex i j k h₁ h₂ h₃ ψ hψ)
      (fun a ha ψ => by
        obtain ⟨q, L, -, hrq, hL, -⟩ := exists_dual_generator d hx₀ hdx₀ hline huniv
          (o := (g : ℤ) - g) (p := (g : ℤ) - a) (by omega) (by omega)
        have := Submodule.add_mem _ (Submodule.smul_mem _ r (hL ψ))
          (Submodule.smul_mem _ (L ψ) (hrq r hr))
        rwa [smul_sub, smul_comm r (L ψ), sub_add_cancel, ← one_smul R (r • ψ)] at this)
      (g + 1)
    let η : Dual R (Dual R (C (g - 1))) := Dual.eval R _ z ∘ₗ h 1 0
    refine ⟨(Module.evalEquiv R _).symm η, (Module.evalEquiv R _).injective
      (LinearMap.ext fun ξ => ?_)⟩
    have h0 := hh (-1) 0 1 (by omega) (by omega) (by omega) ξ
    have := hDneg (-1) (by omega)
    rw [Subsingleton.elim (h 0 (-1) ξ) 0, map_zero, zero_add, one_pow, one_smul] at h0
    have h1 := LinearMap.congr_fun h0 z
    have h2 : Module.evalEquiv R _ ((Module.evalEquiv R _).symm η) = η :=
      LinearEquiv.apply_symm_apply _ _
    have h3 := LinearMap.congr_fun h2 ((d ((g : ℤ) - 1) (g - 0)).dualMap ξ)
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.dualMap_apply] at h3 ⊢
    rw [h3, map_smul]
    exact h1.symm
  -- the top cohomology is non-zero, and maps onto the residue field
  have hne : LinearMap.range (d i g) ≠ ⊤ := fun htop => by
    refine not_exact_of_exists_cocycle d hd hneg hpos hx₀ hdx₀ fun a b c hab hbc z hz => ?_
    rcases lt_trichotomy b (g : ℤ) with hlt | rfl | hgt
    · exact hCex a b c hab hbc (by omega) z hz
    · obtain rfl : a = i := by omega
      rw [htop]; trivial
    · have := hpos b hgt
      exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨ℓ, hℓ, hℓ0⟩ := exists_surjective_to_residue hne
  obtain ⟨e, he⟩ := hℓ (Ideal.Quotient.mk _ 1)
  obtain ⟨Λ, hΛ⟩ := Module.projective_lifting_property (maximalIdeal R).mkQ ℓ
    (maximalIdeal R).mkQ_surjective
  have hΛ' : ∀ z, Ideal.Quotient.mk (maximalIdeal R) (Λ z) = ℓ z := LinearMap.congr_fun hΛ
  have heB : e ∉ LinearMap.range (d i g) := fun h => by
    have := hℓ0 e h
    rw [he, map_one] at this
    exact one_ne_zero this
  -- chain maps lifting the two maps between the top cohomologies
  obtain ⟨q, L, -, hrq, hL, hLB⟩ := exists_dual_generator d hx₀ hdx₀ hline huniv
    (o := (g : ℤ) - g) (p := (g : ℤ) - i) (by omega) (by omega)
  have hsrc : ∀ (a : ℤ), a < 0 → ∀ ψ : D a, ψ = 0 := fun a ha ψ =>
    (hDneg a ha).elim ψ 0
  obtain ⟨F, hFt, hF⟩ := exists_lift dD d hDpos hdD
    (fun a b c hab hbc hb z hz => hCex a b c hab hbc (by omega) z hz) (L.smulRight e)
    (fun _ => by have := hpos ((g : ℤ) + 1) (by omega); exact Subsingleton.elim _ _)
    (fun a ha η => by
      obtain rfl : a = i := by omega
      exact hkill _ (hLB η) _ _ hij rfl e) (g + 1)
  obtain ⟨G, hGt, hG⟩ := exists_lift d dD hpos hd hDex (Λ.smulRight q)
    (fun _ => (hDpos ((g : ℤ) + 1) (by omega)).elim _ _)
    (fun a ha w => by
      obtain rfl : a = i := by omega
      refine hrq _ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem, hΛ']
      exact hℓ0 _ ⟨w, rfl⟩) (g + 1)
  have hFall : ∀ a b, a + 1 = b → ∀ ψ, d a b (F a ψ) = F b (dD a b ψ) := fun a b hab ψ => by
    by_cases ha : (g : ℤ) - (g + 1 : ℕ) ≤ a
    · exact hF a b hab ha ψ
    · simp [hsrc a (by omega) ψ]
  have hGall : ∀ a b, a + 1 = b → ∀ w, dD a b (G a w) = G b (d a b w) := fun a b hab w => by
    by_cases ha : (g : ℤ) - (g + 1 : ℕ) ≤ a
    · exact hG a b hab ha w
    · have := hneg a (by omega)
      simp [Subsingleton.elim w 0]
  obtain ⟨h, hh⟩ := exists_homotopy dD dD hDpos hdD 1 (fun a => G a ∘ₗ F a - LinearMap.id)
    (fun a b hab ψ => by simp [hGall a b hab, hFall a b hab])
    (fun a b c h₁ h₂ h₃ ψ hψ => by simpa using hDex a b c h₁ h₂ h₃ ψ hψ)
    (fun a ha ψ => by
      obtain rfl : a = i := by omega
      have h1 : L ψ • ((Λ e - 1) • q) ∈ LinearMap.range (dD a g) :=
        Submodule.smul_mem _ _ <| hrq _ <| by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hΛ', he, sub_self]
      have h2 := Submodule.sub_mem _ h1 (hL ψ)
      simp only [one_smul, LinearMap.sub_apply, LinearMap.comp_apply, hFt, hGt,
        LinearMap.smulRight_apply, LinearMap.id_apply, map_smul]
      convert h2 using 1
      module) (g + 1)
  -- the top cohomology embeds into the residue field
  obtain ⟨q₀, L₀, -, hrq₀, hL₀, -⟩ :=
    exists_dual_generator d hx₀ hdx₀ hline huniv (o := 0) (p := 1) rfl rfl
  obtain ⟨κ, hκ⟩ : ∃ κ : C g →ₗ[R] R, ∀ z, κ z ∈ maximalIdeal R →
      z ∈ LinearMap.range (d i g) := by
    suffices ∀ a b : ℤ, a + 1 = b → b = g → ∃ κ : C b →ₗ[R] R, ∀ z, κ z ∈ maximalIdeal R →
        z ∈ LinearMap.range (d a b) from this i g hij rfl
    intro a b hab hb
    obtain rfl : b = (g : ℤ) - 0 := by omega
    obtain rfl : a = (g : ℤ) - 1 := by omega
    refine ⟨L₀ ∘ₗ (G 0).dualMap ∘ₗ Dual.eval R _, fun z hz => ?_⟩
    obtain ⟨η, hη⟩ : (G 0).dualMap (Dual.eval R _ z) ∈ LinearMap.range (d 0 1).dualMap := by
      simpa using Submodule.add_mem _ (hL₀ ((G 0).dualMap (Dual.eval R _ z))) (hrq₀ _ hz)
    refine ⟨(Module.evalEquiv R _).symm (η ∘ₗ F 1 - Dual.eval R _ z ∘ₗ h 1 0),
      (Module.evalEquiv R _).injective (LinearMap.ext fun ξ => ?_)⟩
    have h0 := hh (-1) 0 1 (by omega) (by omega) (by omega) ξ
    rw [hsrc (-1) (by omega) (h 0 (-1) ξ), map_zero, zero_add, one_pow, one_smul] at h0
    have h1 := LinearMap.congr_fun h0 z
    have h2 := LinearMap.congr_fun hη (F 0 ξ)
    have h3 := LinearMap.congr_fun ((Module.evalEquiv R _).apply_symm_apply
      (η ∘ₗ F 1 - Dual.eval R _ z ∘ₗ h 1 0)) (dD 0 1 ξ)
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.dualMap_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, dD] at h1 h2 h3 ⊢
    refine h3.trans ?_
    change η (F 1 (dD 0 1 ξ)) - _ = _
    rw [← hFall 0 1 (by omega), h2, ← h1]
    exact sub_sub_cancel _ _
  obtain ⟨c, hc⟩ :=
    (notMem_maximalIdeal.1 fun h => heB (hκ e h)).exists_left_inv
  -- so it is generated by `e`, with annihilator `m`
  let π : R →ₗ[R] C g ⧸ LinearMap.range (d i g) :=
    LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk e)
  have hπ : Function.Surjective π := fun y => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨κ z * c, ?_⟩
    rw [LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul, eq_comm,
      Submodule.Quotient.eq]
    exact hκ _ (by simp [mul_assoc, hc])
  have hker : LinearMap.ker π = maximalIdeal R := by
    refine (le_maximalIdeal fun htop => heB ?_).antisymm fun r hr => ?_
    · have : (1 : R) ∈ LinearMap.ker π := htop ▸ Submodule.mem_top
      simpa [π] using this
    · simpa [π, ← Submodule.Quotient.mk_smul] using hkill r hr i g hij rfl e
  exact ⟨(π.quotKerEquivOfSurjective hπ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker⟩

end CochainFamily
