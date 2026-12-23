/-
Bundles on the projective line without first cohomology after one negative twist, as pencils.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Prod

/-!
# The pencil of a module on the projective line

A quasi-coherent sheaf `E` on the projective line over a ring `R`, cut along its two charts, is
an `R`-module `L` (the sections over the overlap) with an automorphism `t` (the coordinate) and
submodules `P` (stable under `t`) and `Q` (stable under `t⁻¹`), the sections over the charts.
Then `P ⊓ Q = H⁰(E)`, `P ⊓ t⁻¹ Q = H⁰(E(-1))` and `P ⊔ t⁻¹ Q = ⊤` says `H¹(E(-1)) = 0`.

Under this hypothesis `E` is the cokernel of the pencil `O(-1) ⊗ H⁰(E(-1)) → O ⊗ H⁰(E)`. On the
chart of `P` this says that

`0 → (ℕ →₀ P ⊓ t⁻¹ Q) → (ℕ →₀ P ⊓ Q) → P → 0`

is exact, the first map `(wᵢ) ↦ ∑ (tⁱ⁺¹ ⊗ wᵢ - tⁱ ⊗ t wᵢ)` and the second `(vᵢ) ↦ ∑ tⁱ vᵢ`
(`Pencil.injective_boundary`, `Pencil.exact_boundary_evaluation`,
`Pencil.surjective_evaluation`). If moreover `P`, `Q` and `L` are projective, so are both spaces
of sections (`Pencil.projective_inf`, `Pencil.projective_inf_comap`).
-/

noncomputable section

namespace ClassicalLanglands.Pencil

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (t : L ≃ₗ[R] L)
  (P Q : Submodule R L)

/-- The global sections of the sheaf. -/
abbrev sections : Submodule R L :=
  P ⊓ Q

/-- The global sections of the twist by `-1`. -/
abbrev twistSections : Submodule R L :=
  P ⊓ Q.comap t.toLinearMap

variable {t P Q}

/-- The twisted sections are sections, as `Q` is stable under `t⁻¹`. -/
theorem twistSections_le (hQ : ∀ x ∈ Q, t.symm x ∈ Q) : twistSections t P Q ≤ sections P Q :=
  fun x hx ↦ ⟨hx.1, by simpa using hQ _ hx.2⟩

/-- Multiplication by `t` takes twisted sections to sections, as `P` is stable under `t`. -/
theorem map_mem_sections (hP : ∀ x ∈ P, t x ∈ P) {x : L} (hx : x ∈ twistSections t P Q) :
    t x ∈ sections P Q :=
  ⟨hP _ hx.1, hx.2⟩

variable (hP : ∀ x ∈ P, t x ∈ P) (hQ : ∀ x ∈ Q, t.symm x ∈ Q)

/-- The evaluation `(vᵢ) ↦ ∑ tⁱ vᵢ` on the chart of `P`. -/
def evaluation : (ℕ →₀ sections P Q) →ₗ[R] L :=
  Finsupp.lsum R fun i ↦ (t ^ i).toLinearMap ∘ₗ (sections P Q).subtype

/-- The pencil `w ⊗ tⁱ ↦ w ⊗ tⁱ⁺¹ - t w ⊗ tⁱ`. -/
def boundary : (ℕ →₀ twistSections t P Q) →ₗ[R] (ℕ →₀ sections P Q) :=
  Finsupp.lsum R fun i ↦
    Finsupp.lsingle (i + 1) ∘ₗ Submodule.inclusion (twistSections_le hQ) -
      Finsupp.lsingle i ∘ₗ t.toLinearMap.restrict (fun _ ↦ map_mem_sections hP)

/-- The evaluation on a monomial. -/
@[simp]
theorem evaluation_single (i : ℕ) (v : sections P Q) :
    evaluation (t := t) (Finsupp.single i v) = (t ^ i) (v : L) := by
  simp [evaluation]

/-- The pencil on a monomial. -/
theorem boundary_single (i : ℕ) (w : twistSections t P Q) :
    boundary hP hQ (Finsupp.single i w) =
      Finsupp.single (i + 1) ⟨w, twistSections_le hQ w.2⟩ -
        Finsupp.single i ⟨t w, map_mem_sections hP w.2⟩ := by
  simp [boundary, LinearMap.restrict_apply]
  rfl

/-- The evaluation kills the pencil. -/
theorem evaluation_comp_boundary : evaluation (t := t) ∘ₗ boundary hP hQ = 0 :=
  Finsupp.lhom_ext fun i w ↦ by
    simp [boundary_single, pow_succ]

/-- The evaluation lands in the chart of `P`. -/
theorem evaluation_mem (v : ℕ →₀ sections P Q) (hP : ∀ x ∈ P, t x ∈ P) :
    evaluation (t := t) v ∈ P := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | single i v =>
    rw [evaluation_single]
    induction i with
    | zero => exact v.2.1
    | succ i ih => rw [pow_succ', LinearEquiv.mul_apply]; exact hP _ ih

include hP hQ in
/-- **Generation by sections.** If `P ⊔ t⁻¹ Q = ⊤` and every element of `P` has a twist in `Q`,
the evaluation is onto `P`. -/
theorem surjective_evaluation (hsup : P ⊔ Q.comap t.toLinearMap = ⊤)
    (hexh : ∀ x ∈ P, ∃ n : ℕ, (t.symm ^ n) x ∈ Q) {x : L} (hx : x ∈ P) :
    ∃ v, evaluation (t := t) (P := P) (Q := Q) v = x := by
  obtain ⟨n, hn⟩ := hexh x hx
  induction n generalizing x with
  | zero => exact ⟨Finsupp.single 0 ⟨x, hx, by simpa using hn⟩, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := t.symm x))
    have hx' : x - t a = t b := by
      rw [sub_eq_iff_eq_add', ← map_add, hab, LinearEquiv.apply_symm_apply]
    have hxm : x - t a ∈ sections P Q := ⟨sub_mem hx (hP a ha), hx' ▸ hb⟩
    have hpow : ∀ y ∈ Q, ∀ m : ℕ, (t.symm ^ m) y ∈ Q := fun y hy m ↦ by
      induction m with
      | zero => simpa using hy
      | succ m ih => rw [pow_succ', LinearEquiv.mul_apply]; exact hQ _ ih
    obtain ⟨v, hv⟩ := ih ha (by
      have : (t.symm ^ n) a = (t.symm ^ (n + 1)) x - (t.symm ^ (n + 1)) (t b) := by
        rw [← map_sub, ← hx', sub_sub_cancel, pow_succ, LinearEquiv.mul_apply,
          LinearEquiv.symm_apply_apply]
      rw [this]
      exact sub_mem hn (hpow _ hb _))
    refine ⟨Finsupp.mapDomain (· + 1) v + Finsupp.single 0 ⟨_, hxm⟩, ?_⟩
    have hshift : evaluation (t := t) (Finsupp.mapDomain (· + 1) v) = t (evaluation (t := t) v) := by
      clear hv
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [Finsupp.mapDomain_add, map_add, hu, hv]
      | single i v => simp [pow_succ']
    rw [map_add, hshift, hv, evaluation_single]
    simp

/-- **The pencil is injective.** -/
theorem injective_boundary : Function.Injective (boundary hP hQ) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  by_contra hne
  have hs : w.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  set m := w.support.max' hs
  have h := congrArg (fun v : ℕ →₀ sections P Q ↦ (v (m + 1) : L)) hw
  have hm : w (m + 1) = 0 := Finsupp.notMem_support_iff.1 fun h' ↦
    absurd (w.support.le_max' _ h') (by omega)
  have key : ∀ u : ℕ →₀ twistSections t P Q,
      (boundary hP hQ u (m + 1) : L) = u m - t (u (m + 1) : L) := fun u ↦ by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, Submodule.coe_add, hu, hv]; abel
    | single i u =>
      rw [boundary_single]
      by_cases hi : i = m <;> by_cases hi' : i = m + 1 <;> simp_all
  simp only [key, hm, ZeroMemClass.coe_zero, map_zero, sub_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h
  exact Finsupp.mem_support_iff.1 (w.support.max'_mem hs) (Subtype.ext h)

/-- **The relations are the pencil.** -/
theorem exact_boundary_evaluation :
    Function.Exact (boundary hP hQ) (evaluation (t := t) (P := P) (Q := Q)) := by
  intro v
  refine ⟨fun hv ↦ ?_, fun ⟨w, hw⟩ ↦ by
    rw [← hw]; exact LinearMap.congr_fun (evaluation_comp_boundary hP hQ) w⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ i, n ≤ i → v i = 0 :=
    ⟨v.support.sup id + 1, fun i hi ↦ Finsupp.notMem_support_iff.1 fun h ↦ by
      have := Finset.le_sup (f := id) h; simp at this; omega⟩
  induction n generalizing v with
  | zero => exact ⟨0, by rw [map_zero]; exact Finsupp.ext fun i ↦ (hn i (Nat.zero_le i)).symm⟩
  | succ n ih =>
    rcases n with _ | n
    · have hv0 : v = Finsupp.single 0 (v 0) := Finsupp.ext fun i ↦ by
        rcases i with _ | i
        · simp
        · rw [hn _ (by omega), Finsupp.single_eq_of_ne (by omega)]
      have : v 0 = 0 := Subtype.ext (by rw [hv0] at hv; simpa using hv)
      exact ⟨0, by rw [map_zero, hv0, this, Finsupp.single_zero]⟩
    · -- the top coefficient is a twisted section
      have hpow : ∀ y ∈ Q, ∀ m : ℕ, (t.symm ^ m) y ∈ Q := fun y hy m ↦ by
        clear hn ih
        induction m with
        | zero => simpa using hy
        | succ m hm => rw [pow_succ', LinearEquiv.mul_apply]; exact hQ _ hm
      have hlow : ∀ u : ℕ →₀ sections P Q, (∀ i, n + 1 ≤ i → u i = 0) →
          (t.symm ^ n) (evaluation (t := t) u) ∈ Q := by
        intro u hu
        have : u = ∑ i ∈ Finset.range (n + 1), Finsupp.single i (u i) := Finsupp.ext fun i ↦ by
          by_cases hi : i < n + 1 <;> simp_all [Finsupp.single_apply]
        rw [this, map_sum, map_sum]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        obtain ⟨j, rfl⟩ := Nat.le.dest hi'
        rw [evaluation_single, add_comm i j, pow_add, LinearEquiv.mul_apply,
          show (t.symm ^ i) ((t ^ i) (u i : L)) = (u i : L) by
            rw [show t.symm = t⁻¹ from rfl, inv_pow]; exact (t ^ i).symm_apply_apply _]
        exact hpow _ (u i).2.2 j
      set top := v (n + 1)
      let u := v - Finsupp.single (n + 1) top
      have hu : ∀ i, n + 1 ≤ i → u i = 0 := fun i hi ↦ by
        by_cases h : i = n + 1
        · simp [u, top, h]
        · simp [u, hn i (by omega), Finsupp.single_eq_of_ne h]
      have htop : (top : L) ∈ twistSections t P Q := by
        refine ⟨top.2.1, ?_⟩
        have := hlow u hu
        rw [map_sub, hv, zero_sub, map_neg, Submodule.neg_mem_iff, evaluation_single, pow_succ,
          LinearEquiv.mul_apply, show t.symm = t⁻¹ from rfl, inv_pow] at this
        simpa using this
      obtain ⟨w, hw⟩ := ih (v - boundary hP hQ (Finsupp.single n ⟨top, htop⟩))
        (by rw [map_sub, hv, ← LinearMap.comp_apply, evaluation_comp_boundary]; simp)
        fun i hi ↦ by
          rw [boundary_single]
          by_cases h : i = n + 1
          · subst h; simp [top]
          · simp [hn i (by omega), Finsupp.single_eq_of_ne h,
              Finsupp.single_eq_of_ne (show i ≠ n by omega)]
      exact ⟨w + Finsupp.single n ⟨top, htop⟩, by rw [map_add, hw, sub_add_cancel]⟩

/-- If the difference `P × Q → L` is onto and all three modules are projective, so is `P ⊓ Q`. -/
theorem projective_inf [Module.Projective R P] [Module.Projective R Q] [Module.Projective R L]
    (hsup : P ⊔ Q = ⊤) : Module.Projective R ↥(P ⊓ Q) := by
  let d : P × Q →ₗ[R] L := P.subtype.coprod (-Q.subtype)
  have hd : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_coprod, LinearMap.range_neg]
    simpa using hsup
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d LinearMap.id (LinearMap.range_eq_top.1 hd)
  let i : ↥(P ⊓ Q) →ₗ[R] P × Q :=
    (Submodule.inclusion inf_le_left).prod (Submodule.inclusion inf_le_right)
  have hr : ∀ z : P × Q, ((z - s (d z)).1 : L) ∈ P ⊓ Q := fun z ↦ by
    refine ⟨(z - s (d z)).1.2, ?_⟩
    have h0 : d (z - s (d z)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply d s, hs, LinearMap.id_apply, sub_self]
    have : ((z - s (d z)).1 : L) = (z - s (d z)).2 := by
      rw [← sub_eq_zero]
      simpa [d, sub_eq_add_neg] using h0
    rw [this]
    exact (z - s (d z)).2.2
  let r : P × Q →ₗ[R] ↥(P ⊓ Q) :=
    (P.subtype ∘ₗ LinearMap.fst R P Q ∘ₗ (LinearMap.id - s ∘ₗ d)).codRestrict _ fun z ↦ by
      simpa using hr z
  refine Module.Projective.of_split i r (LinearMap.ext fun x ↦ Subtype.ext ?_)
  have : d (i x) = 0 := by simp [d, i]
  simp only [r, LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.sub_apply,
    LinearMap.id_apply, this, map_zero, sub_zero]
  rfl

include hQ in
/-- If `P`, `Q`, `L` are projective and `H¹(E(-1)) = 0`, the sections form a projective module. -/
theorem projective_sections [Module.Projective R P] [Module.Projective R Q] [Module.Projective R L]
    (hsup : P ⊔ Q.comap t.toLinearMap = ⊤) : Module.Projective R (sections P Q) :=
  projective_inf (eq_top_iff.2 (hsup ▸ sup_le_sup_left
    (fun x hx ↦ by simpa using hQ _ hx) P))

/-- If `P`, `Q`, `L` are projective and `H¹(E(-1)) = 0`, the twisted sections form a projective
module. -/
theorem projective_inf_comap [Module.Projective R P] [Module.Projective R Q]
    [Module.Projective R L] (hsup : P ⊔ Q.comap t.toLinearMap = ⊤) :
    Module.Projective R (twistSections t P Q) := by
  have : Module.Projective R (Q.comap t.toLinearMap) :=
    Module.Projective.of_equiv (t.ofSubmodule' Q).symm
  exact projective_inf hsup

end ClassicalLanglands.Pencil
