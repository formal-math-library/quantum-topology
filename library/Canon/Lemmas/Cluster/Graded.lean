import Canon.Lemmas.Cluster.ToricFrame

/-!
# Degrees on the based quantum torus of a quantum seed

Lemmas on the spans `S.Mspan C` of monomials of a quantum seed that express that the based
quantum torus is a domain graded by the exponent lattice: uniqueness of the splitting of an
element along disjoint sets of exponents, cancellation of a factor that is homogeneous of degree
zero, and cancellation of a factor whose part of lowest degree does not vanish.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The product of two spans of monomials lies in the span attached to any set of exponents that
contains all sums. -/
theorem mul_mem_Mspan_of (S : QuantumSeed v F ex) {C D E : Set (ι → ℤ)} {x y : F}
    (hx : x ∈ S.Mspan C) (hy : y ∈ S.Mspan D) (h : ∀ α ∈ C, ∀ β ∈ D, α + β ∈ E) :
    x * y ∈ S.Mspan E :=
  S.Mspan_mono (Set.add_subset_iff.mpr h) (S.mul_mem_Mspan hx hy)

/-- An element of a span of monomials splits along any set `A` of exponents into a part with
exponents in `A` and a part with exponents outside `A`. -/
theorem exists_add_of_mem_Mspan (S : QuantumSeed v F ex) (A : Set (ι → ℤ)) {C : Set (ι → ℤ)}
    {x : F} (hx : x ∈ S.Mspan C) :
    ∃ y ∈ S.Mspan (C ∩ A), ∃ z ∈ S.Mspan (C \ A), y + z = x := by
  have hC : S.Mspan C = S.Mspan (C ∩ A ∪ C \ A) := by rw [Set.inter_union_sdiff]
  rw [hC] at hx
  exact S.exists_add_of_mem_Mspan_union hx

/-- The splitting of an element along two disjoint sets of exponents is unique. -/
theorem eq_of_add_eq_add (S : QuantumSeed v F ex) {C D : Set (ι → ℤ)} (h : Disjoint C D)
    {x₁ y₁ x₂ y₂ : F} (hx₁ : x₁ ∈ S.Mspan C) (hy₁ : y₁ ∈ S.Mspan C) (hx₂ : x₂ ∈ S.Mspan D)
    (hy₂ : y₂ ∈ S.Mspan D) (hxy : x₁ + x₂ = y₁ + y₂) : x₁ = y₁ ∧ x₂ = y₂ := by
  have h1 : x₁ - y₁ = y₂ - x₂ := by
    rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
  have h0 : x₁ - y₁ = 0 :=
    S.Mspan_disjoint h (Submodule.sub_mem _ hx₁ hy₁) (h1 ▸ Submodule.sub_mem _ hy₂ hx₂)
  refine ⟨sub_eq_zero.mp h0, ?_⟩
  rw [h0] at h1
  exact (sub_eq_zero.mp h1.symm).symm

/-- If a sum of two elements with disjoint sets of exponents has its exponents in a set `A`, then
so do both summands. -/
theorem mem_of_add_mem (S : QuantumSeed v F ex) {A C D : Set (ι → ℤ)} (h : Disjoint C D)
    {x y : F} (hx : x ∈ S.Mspan C) (hy : y ∈ S.Mspan D) (hxy : x + y ∈ S.Mspan A) :
    x ∈ S.Mspan A ∧ y ∈ S.Mspan A := by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := S.exists_add_of_mem_Mspan A hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := S.exists_add_of_mem_Mspan A hy
  have hx₁A : x₁ ∈ S.Mspan A := S.Mspan_mono Set.inter_subset_right hx₁
  have hy₁A : y₁ ∈ S.Mspan A := S.Mspan_mono Set.inter_subset_right hy₁
  have hx₂A : x₂ ∈ S.Mspan Aᶜ := S.Mspan_mono (fun α hα => hα.2) hx₂
  have hy₂A : y₂ ∈ S.Mspan Aᶜ := S.Mspan_mono (fun α hα => hα.2) hy₂
  have h2 : x₂ + y₂ = 0 := by
    refine S.Mspan_disjoint (disjoint_compl_right (a := A)) ?_ (Submodule.add_mem _ hx₂A hy₂A)
    have : x₂ + y₂ = x₁ + x₂ + (y₁ + y₂) - x₁ - y₁ := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hxy hx₁A) hy₁A
  have hx₂0 : x₂ = 0 := by
    refine S.Mspan_disjoint h (S.Mspan_mono Set.sdiff_subset hx₂) ?_
    rw [eq_neg_of_add_eq_zero_left h2]
    exact Submodule.neg_mem _ (S.Mspan_mono Set.sdiff_subset hy₂)
  have hy₂0 : y₂ = 0 := by rwa [hx₂0, zero_add] at h2
  rw [hx₂0, hy₂0, add_zero, add_zero]
  exact ⟨hx₁A, hy₁A⟩

/-- A right multiple of an element of a span of monomials lies in a submodule as soon as the
right multiples of the monomials do. -/
theorem mul_mem_of_forall_M (S : QuantumSeed v F ex) {C : Set (ι → ℤ)} {P : Submodule k F}
    {e : F} (h : ∀ α ∈ C, S.M α * e ∈ P) {x : F} (hx : x ∈ S.Mspan C) : x * e ∈ P := by
  have key : S.Mspan C ≤ P.comap (LinearMap.mulRight k e) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact h α hα
  exact key hx

/-- A non-zero factor on the right whose exponents preserve a set `A` of exponents and its
complement can be cancelled from a membership in the span attached to `A`. -/
theorem mem_Mspan_of_mul_mem (S : QuantumSeed v F ex) {A Z : Set (ι → ℤ)}
    (hA : ∀ α, ∀ ζ ∈ Z, (α + ζ ∈ A ↔ α ∈ A)) {w P : F} (hw : w ∈ S.Mspan Set.univ)
    (hP : P ∈ S.Mspan Z) (hP0 : P ≠ 0) (h : w * P ∈ S.Mspan A) : w ∈ S.Mspan A := by
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := S.exists_add_of_mem_Mspan A hw
  have hw₁A : w₁ ∈ S.Mspan A := S.Mspan_mono Set.inter_subset_right hw₁
  have hw₂A : w₂ ∈ S.Mspan Aᶜ := S.Mspan_mono (fun α hα => hα.2) hw₂
  have h1 : w₁ * P ∈ S.Mspan A := S.mul_mem_Mspan_of hw₁A hP fun α hα ζ hζ => (hA α ζ hζ).mpr hα
  have h2 : w₂ * P ∈ S.Mspan Aᶜ :=
    S.mul_mem_Mspan_of hw₂A hP fun α hα ζ hζ => fun hh => hα ((hA α ζ hζ).mp hh)
  have h3 : w₂ * P = 0 := by
    refine S.Mspan_disjoint (disjoint_compl_right (a := A)) ?_ h2
    have : w₂ * P = (w₁ + w₂) * P - w₁ * P := by rw [add_mul, add_sub_cancel_left]
    rw [this]
    exact Submodule.sub_mem _ h h1
  have hw₂0 : w₂ = 0 := (mul_eq_zero.mp h3).resolve_right hP0
  rw [hw₂0, add_zero]
  exact hw₁A

/-- Every element of a span of monomials lies in the span of finitely many of them. -/
theorem exists_finset_of_mem_Mspan (S : QuantumSeed v F ex) {C : Set (ι → ℤ)} {x : F}
    (hx : x ∈ S.Mspan C) : ∃ s : Finset (ι → ℤ), (s : Set (ι → ℤ)) ⊆ C ∧ x ∈ S.Mspan s := by
  rw [Mspan, Finsupp.mem_span_image_iff_linearCombination] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨l.support, hl, ?_⟩
  rw [Mspan, Finsupp.mem_span_image_iff_linearCombination]
  exact ⟨l, Finsupp.mem_supported k l |>.mpr subset_rfl, rfl⟩

/-- Every element of a span of monomials has its exponents bounded below and above in any
integer degree. -/
theorem exists_bounds_of_mem_Mspan (S : QuantumSeed v F ex) (d : (ι → ℤ) → ℤ)
    {C : Set (ι → ℤ)} {x : F} (hx : x ∈ S.Mspan C) :
    ∃ n₀ n₁ : ℤ, x ∈ S.Mspan (C ∩ {α | n₀ ≤ d α ∧ d α ≤ n₁}) := by
  obtain ⟨s, hs, hxs⟩ := S.exists_finset_of_mem_Mspan hx
  obtain ⟨n₀, hn₀⟩ := (s.image fun α => -d α).exists_le
  obtain ⟨n₁, hn₁⟩ := (s.image d).exists_le
  refine ⟨-n₀, n₁, S.Mspan_mono (fun α hα => ?_) hxs⟩
  have h0 := hn₀ _ (Finset.mem_image_of_mem (fun α => -d α) hα)
  have h1 := hn₁ _ (Finset.mem_image_of_mem d hα)
  refine ⟨hs hα, ?_, h1⟩
  omega

/-- Cancellation of a factor with a non-zero part of lowest degree: if `V` has exponents of
non-negative degree, not all of positive degree, and `c * V` has exponents of degree at least
`n`, then so has `c`. -/
theorem mem_Mspan_le_of_mul_mem (S : QuantumSeed v F ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) {c V : F} {n : ℤ} (hc : c ∈ S.Mspan Set.univ)
    (hV : V ∈ S.Mspan {α | 0 ≤ d α}) (hV' : V ∉ S.Mspan {α | 1 ≤ d α})
    (h : c * V ∈ S.Mspan {α | n ≤ d α}) : c ∈ S.Mspan {α | n ≤ d α} := by
  obtain ⟨V₀, hV₀, V₁, hV₁, hVV⟩ := S.exists_add_of_mem_Mspan {α | d α = 0} hV
  have hV₀' : V₀ ∈ S.Mspan {α | d α = 0} := S.Mspan_mono Set.inter_subset_right hV₀
  have hV₁' : V₁ ∈ S.Mspan {α | 1 ≤ d α} := by
    refine S.Mspan_mono (fun α hα => ?_) hV₁
    have h1 : 0 ≤ d α := hα.1
    have h2 : d α ≠ 0 := hα.2
    change 1 ≤ d α
    omega
  have hV₀0 : V₀ ≠ 0 := by
    rintro rfl
    rw [zero_add] at hVV
    exact hV' (hVV ▸ hV₁')
  have key : ∀ K : ℕ, ∀ c : F, c ∈ S.Mspan {α | n - K ≤ d α} →
      c * V ∈ S.Mspan {α | n ≤ d α} → c ∈ S.Mspan {α | n ≤ d α} := by
    intro K
    induction K with
    | zero =>
      intro c hc _
      simpa using hc
    | succ K ih =>
      intro c hc hcV
      obtain ⟨c₀, hc₀, c₁, hc₁, rfl⟩ := S.exists_add_of_mem_Mspan {α | d α = n - (K + 1)} hc
      have hc₀' : c₀ ∈ S.Mspan {α | d α = n - (K + 1)} :=
        S.Mspan_mono Set.inter_subset_right hc₀
      have hc₁' : c₁ ∈ S.Mspan {α | n - K ≤ d α} := by
        refine S.Mspan_mono (fun α hα => ?_) hc₁
        have h1 : n - ((K + 1 : ℕ) : ℤ) ≤ d α := hα.1
        have h2 : d α ≠ n - (K + 1) := hα.2
        change n - (K : ℤ) ≤ d α
        push_cast at h1
        omega
      have h00 : c₀ * V₀ ∈ S.Mspan {α | d α = n - (K + 1)} :=
        S.mul_mem_Mspan_of hc₀' hV₀' fun α hα β hβ => by
          change d (α + β) = _
          rw [hd, show d α = _ from hα, show d β = 0 from hβ, add_zero]
      have h01 : c₀ * V₁ ∈ S.Mspan {α | n - K ≤ d α} :=
        S.mul_mem_Mspan_of hc₀' hV₁' fun α hα β hβ => by
          change n - (K : ℤ) ≤ d (α + β)
          have h1 : d α = _ := hα
          have h2 : 1 ≤ d β := hβ
          rw [hd, h1]
          omega
      have h1V : c₁ * V ∈ S.Mspan {α | n - K ≤ d α} :=
        S.mul_mem_Mspan_of hc₁' hV fun α hα β hβ => by
          change n - (K : ℤ) ≤ d (α + β)
          have h1 : n - (K : ℤ) ≤ d α := hα
          have h2 : 0 ≤ d β := hβ
          rw [hd]
          omega
      have hcV' : (c₀ + c₁) * V ∈ S.Mspan {α | n - K ≤ d α} := by
        refine S.Mspan_mono (fun α hα => ?_) hcV
        have h1 : n ≤ d α := hα
        change n - (K : ℤ) ≤ d α
        omega
      have h0 : c₀ * V₀ = 0 := by
        refine S.Mspan_disjoint (C := {α | d α = n - (K + 1)}) (D := {α | n - K ≤ d α}) ?_ h00 ?_
        · rw [Set.disjoint_left]
          intro α h1 h2
          have h1' : d α = _ := h1
          have h2' : n - (K : ℤ) ≤ d α := h2
          omega
        · have : c₀ * V₀ = (c₀ + c₁) * V - c₀ * V₁ - c₁ * V := by
            rw [← hVV, add_mul, mul_add, mul_add]
            abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ hcV' h01) h1V
      have hc₀0 : c₀ = 0 := (mul_eq_zero.mp h0).resolve_right hV₀0
      rw [hc₀0, zero_add] at hcV ⊢
      exact ih c₁ hc₁' hcV
  obtain ⟨n₀, n₁, hc'⟩ := S.exists_bounds_of_mem_Mspan d hc
  refine key (n - n₀).toNat c (S.Mspan_mono (fun α hα => ?_) hc') h
  have h1 : n₀ ≤ d α := hα.2.1
  change n - ((n - n₀).toNat : ℤ) ≤ d α
  omega

/-- Powers of an element of a span of monomials lie in the spans attached to any family of sets
of exponents that contains zero and absorbs the exponents of the element. -/
theorem pow_mem_Mspan (S : QuantumSeed v F ex) {C : Set (ι → ℤ)} (P : ℕ → Set (ι → ℤ))
    (h0 : (0 : ι → ℤ) ∈ P 0) (hP : ∀ n, ∀ α ∈ P n, ∀ β ∈ C, α + β ∈ P (n + 1)) {x : F}
    (hx : x ∈ S.Mspan C) (n : ℕ) : x ^ n ∈ S.Mspan (P n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← S.M_zero]
    exact S.M_mem_Mspan h0
  | succ n ih =>
    rw [pow_succ]
    exact S.mul_mem_Mspan_of ih hx (hP n)

/-- Powers of an element whose exponents have degree at least `q` have exponents of degree at
least `n * q`. -/
theorem pow_mem_Mspan_le (S : QuantumSeed v F ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) (q : ℤ) {x : F} (hx : x ∈ S.Mspan {α | q ≤ d α})
    (n : ℕ) : x ^ n ∈ S.Mspan {α | n * q ≤ d α} := by
  have hd0 : d 0 = 0 := by
    have h := hd 0 0
    rw [add_zero] at h
    omega
  refine S.pow_mem_Mspan (fun n => {α | n * q ≤ d α}) ?_ ?_ hx n
  · change ((0 : ℕ) : ℤ) * q ≤ d 0
    rw [hd0]
    simp
  · intro n α hα β hβ
    have h1 : (n : ℤ) * q ≤ d α := hα
    have h2 : q ≤ d β := hβ
    change ((n + 1 : ℕ) : ℤ) * q ≤ d (α + β)
    rw [hd]
    push_cast
    linarith

/-- Powers of an element whose exponents have degree `q` have exponents of degree `n * q`. -/
theorem pow_mem_Mspan_eq (S : QuantumSeed v F ex) {A : Type*} [AddCommGroup A]
    (d : (ι → ℤ) → A) (hd : ∀ α β, d (α + β) = d α + d β) (q : A) {x : F}
    (hx : x ∈ S.Mspan {α | d α = q}) (n : ℕ) : x ^ n ∈ S.Mspan {α | d α = n • q} := by
  have hd0 : d 0 = 0 := by
    have h := hd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  refine S.pow_mem_Mspan (fun n => {α | d α = n • q}) ?_ ?_ hx n
  · change d 0 = (0 : ℕ) • q
    rw [hd0, zero_smul]
  · intro n α hα β hβ
    have h1 : d α = n • q := hα
    have h2 : d β = q := hβ
    change d (α + β) = (n + 1) • q
    rw [hd, h1, h2, succ_nsmul]

/-- The difference of the `n`-th powers of a binomial and of its term of lower degree has
exponents of degree more than `n` times the lower degree. -/
theorem add_pow_sub_pow_mem_Mspan (S : QuantumSeed v F ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) (q : ℤ) {x y : F} (hx : x ∈ S.Mspan {α | q + 1 ≤ d α})
    (hy : y ∈ S.Mspan {α | q ≤ d α}) (n : ℕ) :
    (x + y) ^ n - y ^ n ∈ S.Mspan {α | n * q + 1 ≤ d α} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (x + y) ^ (n + 1) - y ^ (n + 1) = ((x + y) ^ n - y ^ n) * (x + y) + y ^ n * x := by
      rw [pow_succ, pow_succ, sub_mul, mul_add, mul_add]
      abel
    have hxy : x + y ∈ S.Mspan {α | q ≤ d α} := by
      refine Submodule.add_mem _ (S.Mspan_mono (fun α hα => ?_) hx) hy
      have h2 : q + 1 ≤ d α := hα
      change q ≤ d α
      omega
    rw [h1]
    refine Submodule.add_mem _ (S.mul_mem_Mspan_of ih hxy fun α hα β hβ => ?_)
      (S.mul_mem_Mspan_of (S.pow_mem_Mspan_le d hd q hy n) hx fun α hα β hβ => ?_)
    · have h2 : (n : ℤ) * q + 1 ≤ d α := hα
      have h3 : q ≤ d β := hβ
      change ((n + 1 : ℕ) : ℤ) * q + 1 ≤ d (α + β)
      rw [hd]
      push_cast
      linarith
    · have h2 : (n : ℤ) * q ≤ d α := hα
      have h3 : q + 1 ≤ d β := hβ
      change ((n + 1 : ℕ) : ℤ) * q + 1 ≤ d (α + β)
      rw [hd]
      push_cast
      linarith

/-! ### Graded submodules -/

/-- A submodule is graded for a degree `d` on the exponents when it contains the part of each
degree of each of its elements. -/
def IsGraded (S : QuantumSeed v F ex) {A : Type*} (d : (ι → ℤ) → A) (N : Submodule k F) : Prop :=
  ∀ a, ∀ x ∈ S.Mspan (d ⁻¹' {a}), ∀ y ∈ S.Mspan (d ⁻¹' {a})ᶜ, x + y ∈ N → x ∈ N

/-- A submodule spanned by elements that are homogeneous for a degree is graded for it. -/
theorem isGraded_span (S : QuantumSeed v F ex) {A : Type*} (d : (ι → ℤ) → A) {G : Set F}
    (hG : ∀ g ∈ G, ∃ a, g ∈ S.Mspan (d ⁻¹' {a})) : S.IsGraded d (Submodule.span k G) := by
  intro a x hx y hy hxy
  have hsub : G ⊆ {g | g ∈ G ∧ g ∈ S.Mspan (d ⁻¹' {a})} ∪
      {g | g ∈ G ∧ g ∈ S.Mspan (d ⁻¹' {a})ᶜ} := by
    intro g hg
    obtain ⟨b, hb⟩ := hG g hg
    by_cases hab : b = a
    · exact Or.inl ⟨hg, hab ▸ hb⟩
    · refine Or.inr ⟨hg, S.Mspan_mono (fun α hα => ?_) hb⟩
      have h1 : d α = b := hα
      change ¬ d α = a
      rw [h1]
      exact hab
  have hxy' := Submodule.span_mono hsub hxy
  rw [Submodule.span_union] at hxy'
  obtain ⟨g₁, hg₁, g₂, hg₂, hg⟩ := Submodule.mem_sup.mp hxy'
  have h1 : g₁ ∈ S.Mspan (d ⁻¹' {a}) :=
    (Submodule.span_le.mpr fun g hg => hg.2 : Submodule.span k _ ≤ S.Mspan (d ⁻¹' {a})) hg₁
  have h2 : g₂ ∈ S.Mspan (d ⁻¹' {a})ᶜ :=
    (Submodule.span_le.mpr fun g hg => hg.2 : Submodule.span k _ ≤ S.Mspan (d ⁻¹' {a})ᶜ) hg₂
  have h3 := (S.eq_of_add_eq_add (disjoint_compl_right (a := d ⁻¹' {a})) hx h1 hy h2 hg.symm).1
  rw [h3]
  exact Submodule.span_mono (fun g hg => hg.1) hg₁

/-- The intersection of two graded submodules is graded. -/
theorem IsGraded.inf {S : QuantumSeed v F ex} {A : Type*} {d : (ι → ℤ) → A}
    {N₁ N₂ : Submodule k F} (h₁ : S.IsGraded d N₁) (h₂ : S.IsGraded d N₂) :
    S.IsGraded d (N₁ ⊓ N₂) :=
  fun a x hx y hy hxy => ⟨h₁ a x hx y hy hxy.1, h₂ a x hx y hy hxy.2⟩

/-- A graded submodule of the based quantum torus lies in a submodule `P` as soon as its
homogeneous elements do. -/
theorem IsGraded.le_of_forall {S : QuantumSeed v F ex} {A : Type*} {d : (ι → ℤ) → A}
    {N : Submodule k F} (h : S.IsGraded d N) (hN : N ≤ S.Mspan Set.univ) {P : Submodule k F}
    (hP : ∀ a, N ⊓ S.Mspan (d ⁻¹' {a}) ≤ P) : N ≤ P := by
  classical
  intro y hy
  obtain ⟨f, hf, hfy⟩ := S.exists_finsupp_of_mem_Mspan d (hN hy)
  have hf' : ∀ a, f a ∈ S.Mspan (d ⁻¹' {a}) := fun a =>
    S.Mspan_mono Set.inter_subset_right (hf a)
  have key : ∀ a ∈ f.support, f a ∈ N := by
    intro a ha
    refine h a (f a) (hf' a) (∑ b ∈ f.support.erase a, f b) ?_ ?_
    · refine Submodule.sum_mem _ fun b hb => S.Mspan_mono (fun α hα => ?_) (hf' b)
      have h1 : d α = b := hα
      change ¬ d α = a
      rw [h1]
      exact Finset.ne_of_mem_erase hb
    · rw [Finset.add_sum_erase _ _ ha]
      have h2 : ∑ b ∈ f.support, f b = y := hfy
      rw [h2]
      exact hy
  rw [← hfy]
  exact Submodule.sum_mem _ fun a ha => hP a ⟨key a ha, hf' a⟩

/-- Cancellation of a factor `1 + W` with `W` of positive degree modulo a submodule `J` that is
stable under truncation of the degree and under multiplication by `W` on the right. -/
theorem mem_of_add_mul_mem (S : QuantumSeed v F ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) {J : Submodule k F}
    (hJ : ∀ n : ℤ, ∀ x ∈ S.Mspan {α | d α ≤ n}, ∀ y ∈ S.Mspan {α | n < d α}, x + y ∈ J → x ∈ J)
    {W : F} (hW : W ∈ S.Mspan {α | 1 ≤ d α}) (hJW : ∀ x ∈ J, x * W ∈ J) {c : F}
    (hc : c ∈ S.Mspan Set.univ) (h : c + c * W ∈ J) : c ∈ J := by
  obtain ⟨n₀, n₁, hc'⟩ := S.exists_bounds_of_mem_Mspan d hc
  have hc₀ : c ∈ S.Mspan {α | n₀ ≤ d α} := S.Mspan_mono (fun α hα => hα.2.1) hc'
  have hc₁ : c ∈ S.Mspan {α | d α ≤ n₁} := S.Mspan_mono (fun α hα => hα.2.2) hc'
  have key : ∀ K : ℕ, ∃ j ∈ J, c - j ∈ S.Mspan {α | n₀ + K ≤ d α} := by
    intro K
    induction K with
    | zero => exact ⟨0, J.zero_mem, by simpa using hc₀⟩
    | succ K ih =>
      obtain ⟨j, hj, hcj⟩ := ih
      have h1 : (c - j) + (c - j) * W ∈ J := by
        have : (c - j) + (c - j) * W = (c + c * W) - (j + j * W) := by
          rw [sub_mul]
          abel
        rw [this]
        exact J.sub_mem h (J.add_mem hj (hJW j hj))
      obtain ⟨c₀, hc₀', c₁, hc₁', hcc⟩ := S.exists_add_of_mem_Mspan {α | d α = n₀ + K} hcj
      have hc₀'' : c₀ ∈ S.Mspan {α | d α ≤ n₀ + K} := by
        refine S.Mspan_mono (fun α hα => ?_) hc₀'
        have h2 : d α = n₀ + K := hα.2
        change d α ≤ n₀ + K
        omega
      have hc₁'' : c₁ ∈ S.Mspan {α | n₀ + K < d α} := by
        refine S.Mspan_mono (fun α hα => ?_) hc₁'
        have h2 : n₀ + (K : ℤ) ≤ d α := hα.1
        have h3 : d α ≠ n₀ + K := hα.2
        change n₀ + (K : ℤ) < d α
        omega
      have hcW : (c - j) * W ∈ S.Mspan {α | n₀ + K < d α} :=
        S.mul_mem_Mspan_of hcj hW fun α hα β hβ => by
          have h2 : n₀ + (K : ℤ) ≤ d α := hα
          have h3 : 1 ≤ d β := hβ
          change n₀ + (K : ℤ) < d (α + β)
          rw [hd]
          omega
      have h4 : c₀ ∈ J := by
        refine hJ (n₀ + K) c₀ hc₀'' (c₁ + (c - j) * W) (Submodule.add_mem _ hc₁'' hcW) ?_
        rw [← add_assoc, hcc]
        exact h1
      refine ⟨j + c₀, J.add_mem hj h4, ?_⟩
      have h5 : c - (j + c₀) = c₁ := by
        rw [← sub_sub, ← hcc, add_sub_cancel_left]
      rw [h5]
      refine S.Mspan_mono (fun α hα => ?_) hc₁''
      have h2 : n₀ + (K : ℤ) < d α := hα
      change n₀ + ((K + 1 : ℕ) : ℤ) ≤ d α
      push_cast
      omega
  obtain ⟨j, hj, hcj⟩ := key (n₁ - n₀ + 1).toNat
  refine hJ n₁ c hc₁ (-(c - j)) (Submodule.neg_mem _ (S.Mspan_mono (fun α hα => ?_) hcj)) ?_
  · have h2 : n₀ + ((n₁ - n₀ + 1).toNat : ℤ) ≤ d α := hα
    change n₁ < d α
    omega
  · have : c + -(c - j) = j := by abel
    rw [this]
    exact hj

end QuantumSeed

end Cluster
