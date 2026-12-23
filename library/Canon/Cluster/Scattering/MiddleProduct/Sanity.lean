import Canon.Cluster.Scattering.ClassicalConsistent.Sanity
import Canon.Cluster.Scattering.MiddleAlgebra.Sanity
import Canon.Cluster.Scattering.MiddleProduct
import Canon.Lemmas.Cluster.Scattering.MiddleProduct
import Canon.Lemmas.Cluster.Scattering.MiddleValues
import Canon.Lemmas.FurtherTheory.Cluster.MiddleLattices
import Canon.Lemmas.FurtherTheory.MiddleProduct.Sections
import Canon.Lemmas.FurtherTheory.MiddleProduct.Subalgebras

/-!
# Tests for the products of the middle cluster algebras

The products are unique, commutative and have the unit `ϑ_0`.  Each of the three exists on the whole
of its set `Θ`, associative, commutative and with unit, and this is the middle algebra of the
source; a product on any smaller index set is its restriction to a subalgebra, on a set that is
closed under addition, such as the part that is regular on a partial compactification.  The
constants of `A` are natural numbers, finitely many on `Θ`, and the same for every section of the
projection and every diagram of the seed.  `mid(A_prin)` is an algebra over `k[N]`; the values of
the characters of `N` at a point `t` map it onto `mid(A_t)`, for which the constants are those of
the source's formula, and `mid(X)` is its part of weight `0`.  On the exponents of the positive
chamber the product is that of monomials; without exchangeable indices, for which the diagram
without walls is built, these exponents are all of `Θ`.  In type `A₁`, where two translations have a
summand each, the constant of `A_t` at `-1`, `1`, `0` is `1 + t`, and that of `A` is `2`.  For the
seed with one exchangeable index `0`, one frozen index `1` and `ε 0 1 = 1`, whose diagram of one
wall is built, `ϑ_(-1, 0) * ϑ_(1, 0)` is the exchange relation `1 + A₁ t₀` in `A_prin`, `1 + A₁` in
`A`, and for `X` the product of the exponents `(0, -1)` and `(0, 1)` is `1` plus that of `(-1, 0)`.
-/

noncomputable section

open Filter Topology Matrix

namespace Cluster.MiddleProductSanity

open ScatteringDiagram FurtherTheory.MiddleProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}

section General

variable {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
  {h : 𝔇.IsClusterDiagram (Sum.elim d d)}

omit [CharZero k] [DecidableEq ι] in
/-- Two bilinear maps on a free module agree if they agree on pairs of basis vectors. -/
theorem bilinear_ext {L : Type*} {Θ : Set L}
    {mul mul' : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : ∀ p q r : Θ, mul (Finsupp.single p 1) (Finsupp.single q 1) r =
      mul' (Finsupp.single p 1) (Finsupp.single q 1) r) : mul = mul' :=
  Finsupp.lhom_ext fun p c => Finsupp.lhom_ext fun q c' => by
    rw [← Finsupp.smul_single_one p c, ← Finsupp.smul_single_one q c']
    simp only [map_smul, LinearMap.smul_apply]
    exact congrArg _ (congrArg _ (Finsupp.ext (hmul p q)))

/-- Property. There is at most one product of the middle algebra of `A_prin`. -/
theorem isMiddleProductPrin_unique {Θ : Set (ι ⊕ ι → ℤ)}
    {mul mul' : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : 𝔇.IsMiddleProductPrin h mul) (hmul' : 𝔇.IsMiddleProductPrin h mul') : mul = mul' :=
  bilinear_ext fun p q r => (hmul.2.2 p q r).unique (hmul'.2.2 p q r)

/-- Property. There is at most one structure constant of `A_t`. -/
theorem hasAStructureConstant_unique {t : Representation k (Multiplicative (ι → ℤ)) k}
    {σ : (ι → ℤ) → ι → ℤ} {p q r : ι → ℤ} {c c' : k}
    (hc : 𝔇.HasAStructureConstant h p q r c t σ) (hc' : 𝔇.HasAStructureConstant h p q r c' t σ) :
    c = c' := by
  obtain ⟨β, hβ, -, rfl⟩ := hc
  obtain ⟨β', hβ', -, rfl⟩ := hc'
  rw [show β = β' from Finsupp.ext fun n => (hβ n).unique (hβ' n)]

/-- Property. There is at most one product of the middle algebra of `A_t`. -/
theorem isMiddleProductA_unique {t : Representation k (Multiplicative (ι → ℤ)) k}
    {σ : (ι → ℤ) → ι → ℤ} {Θ : Set (ι → ℤ)} {mul mul' : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : 𝔇.IsMiddleProductA h mul t σ) (hmul' : 𝔇.IsMiddleProductA h mul' t σ) : mul = mul' :=
  bilinear_ext fun p q r => hasAStructureConstant_unique (hmul.2.2 p q r) (hmul'.2.2 p q r)

/-- Property. There is at most one product of the middle algebra of `X`. -/
theorem isMiddleProductX_unique {s : CoordinateSeed ι} {hd : ∀ i, s.d i = (d i : ℕ)}
    {hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen} {P : Matrix ι ι ℤ}
    {hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i}
    {𝔇' : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    {h' : 𝔇'.IsClusterDiagram (Sum.elim d d)} {Θ : Set (ι → ℤ)}
    {mul mul' : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : IsMiddleProductX s hd hex P hP 𝔇' h' mul)
    (hmul' : IsMiddleProductX s hd hex P hP 𝔇' h' mul') : mul = mul' :=
  bilinear_ext fun p q r => (hmul.2.2 p q r).unique (hmul'.2.2 p q r)

omit [CharZero k] in
/-- Property. A structure constant is symmetric in its two factors. -/
theorem hasStructureConstant_comm {κ : Type*} [Fintype κ] [DecidableEq κ] {s : Finset κ}
    {C : Matrix κ s ℤ} {𝔈 : ScatteringDiagram C k} {e : κ → ℕ+} {p q r : κ → ℤ} {c : k}
    (hc : 𝔈.HasStructureConstant e p q r c) : 𝔈.HasStructureConstant e q p r c := by
  filter_upwards [hc] with z hz hg
  obtain ⟨hfin, hsum⟩ := hz hg
  have hswap : 𝔈.brokenLinePairs e z q p r = Prod.swap '' 𝔈.brokenLinePairs e z p q r := by
    ext ⟨a, b⟩
    simp [brokenLinePairs, Set.image_swap_eq_preimage_swap, add_comm]
  refine ⟨hswap ▸ hfin.image _, ?_⟩
  rw [hswap, finsum_mem_image Prod.swap_injective.injOn, ← hsum]
  exact finsum_congr fun x => finsum_congr fun _ => mul_comm _ _

/-- Property. The products of `mid(A_prin)` and `mid(A_t)` are commutative. -/
theorem product_comm :
    (∀ {Θ : Set (ι ⊕ ι → ℤ)} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)},
      𝔇.IsMiddleProductPrin h mul → mul.flip = mul) ∧
    ∀ t σ {Θ : Set (ι → ℤ)} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)},
      𝔇.IsMiddleProductA h mul t σ → mul.flip = mul := by
  refine ⟨fun {Θ mul} hmul => isMiddleProductPrin_unique
    ⟨hmul.1, hmul.2.1, fun p q r => hasStructureConstant_comm (hmul.2.2 q p r)⟩ hmul,
    fun t σ Θ mul hmul =>
    isMiddleProductA_unique (t := t) (σ := σ) ⟨hmul.1, hmul.2.1, fun p q r => ?_⟩ hmul⟩
  obtain ⟨β, hβ, ⟨F, hF⟩, hsum⟩ := hmul.2.2 q p r
  refine ⟨β, fun n => hasStructureConstant_comm (hβ n), ⟨F, fun n hn => ?_⟩, hsum⟩
  filter_upwards [hF n hn] with z hz hg
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have : x.swap ∈ (∅ : Set _) := hz hg ▸ (by simpa [brokenLinePairs, add_comm] using hx)
  exact this

/-- Property. The unit: in every product of `mid(A_prin)` on a set with `0` the basis vector `ϑ_0`
is the identity. In particular the zero map is no such product. -/
theorem prin_unit {Θ : Set (ι ⊕ ι → ℤ)} (h₀ : 0 ∈ Θ)
    {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)} (hmul : 𝔇.IsMiddleProductPrin h mul) :
    mul (Finsupp.single ⟨0, h₀⟩ 1) = LinearMap.id ∧ mul ≠ 0 := by
  classical
  have hd0 : dualBasisPoint (Sum.elim d d) (0 : ι ⊕ ι → ℤ) = 0 := map_zero (dualBasisHom _)
  have hm := fun g : ι ⊕ ι → ℤ => isMultiplierExponent_dualBasisPoint (Sum.elim d d) g
  have hinj := wallExponent_principal_injective B d
  have hval : ∀ q r : Θ, mul (Finsupp.single ⟨0, h₀⟩ 1) (Finsupp.single q 1) r =
      Finsupp.single q (1 : k) r := by
    intro q r
    have hc := hmul.2.2 ⟨0, h₀⟩ q r
    simp only [hd0] at hc
    rw [Finsupp.single_apply]
    by_cases hr : ∃ ν, dualBasisPoint (Sum.elim d d) r.1 =
        0 + dualBasisPoint (Sum.elim d d) q.1 + wallExponent (principalCoefficientMatrix B d) ν
    · obtain ⟨ν, hν⟩ := hr
      rw [hν] at hc
      rw [hc.unique (h.hasStructureConstant_productCoeff hinj (hd0 ▸ hm 0) (hm _) ν),
        productCoeff_zero_left h.skew (h.isConsistentFamily_rescale h.skew)]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · subst e
        rw [wallExponent_zero, add_zero, zero_add] at hν
        exact (Subtype.ext (dualBasisHom_injective _ hν)).symm
      · rw [e] at hν
        exact hinj (by simpa [wallExponent_zero] using hν)
    · push Not at hr
      rw [hc.unique (h.hasStructureConstant_zero (hd0 ▸ hm 0) (hm _) hr), if_neg]
      intro e
      exact hr 0 (by rw [e, wallExponent_zero, add_zero, zero_add])
  have hid : mul (Finsupp.single ⟨0, h₀⟩ 1) = LinearMap.id :=
    Finsupp.lhom_ext fun q c => by
      rw [← Finsupp.smul_single_one q c, map_smul, map_smul]
      exact congrArg _ (Finsupp.ext (hval q))
  refine ⟨hid, fun e => ?_⟩
  have := LinearMap.congr_fun hid (Finsupp.single (⟨0, h₀⟩ : Θ) (1 : k))
  rw [e] at this
  simpa using this.symm

/-- Property. The translations that have a pair of broken lines are those with a non-zero
summand, so that summands with finite support give a structure constant of `A`. -/
theorem hasAStructureConstant_of_summands {p q r : ι → ℤ} (β : (ι → ℤ) →₀ k)
    (hβ : ∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
      (dualBasisPoint (Sum.elim d d) (Sum.elim p 0))
      (dualBasisPoint (Sum.elim d d) (Sum.elim q 0))
      (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) (β n)) :
    𝔇.HasAStructureConstant h p q r (β.sum fun _ b => b) := by
  refine ⟨β, hβ, ⟨β.support, fun n hn => ?_⟩, rfl⟩
  set P := dualBasisPoint (Sum.elim d d) (Sum.elim p (0 : ι → ℤ))
  set Q := dualBasisPoint (Sum.elim d d) (Sum.elim q (0 : ι → ℤ))
  set R := dualBasisPoint (Sum.elim d d) (Sum.elim r n)
  have hP : IsMultiplierExponent (Sum.elim d d) P := isMultiplierExponent_dualBasisPoint _ _
  have hQ : IsMultiplierExponent (Sum.elim d d) Q := isMultiplierExponent_dualBasisPoint _ _
  have hinj := wallExponent_principal_injective B d
  by_cases hr : ∃ ν, R = P + Q + wallExponent (principalCoefficientMatrix B d) ν
  · obtain ⟨ν, hν⟩ := hr
    have h0 : (𝔇.rescale (Sum.elim d d)).productCoeff P Q ν = 0 := by
      have hn' : 𝔇.HasStructureConstant (Sum.elim d d) P Q R (β n) := hβ n
      rw [hν] at hn'
      rw [← hn'.unique (h.hasStructureConstant_productCoeff hinj hP hQ ν)]
      exact Finsupp.notMem_support_iff.1 hn
    filter_upwards [h.eventually_brokenLinePairs hinj hP hQ hν] with z hz hg
    exact (hz (IsGenericOn.of_linearIndependent hg)).2 h0
  · push Not at hr
    exact Eventually.of_forall fun z _ => h.brokenLinePairs_eq_empty hP hQ hr z

/-- Property. The set `Θ` of `A`, the projection to `M°` of that of `A_prin`, consists of the
`g` whose lift `(g, 0)` is in `Θ`, for `Θ` is stable under the translations by `N`. -/
theorem thetaA_eq_image (g : ι → ℤ) :
    (∃ n : ι → ℤ, dualBasisPoint (Sum.elim d d) (Sum.elim g n) ∈ 𝔇.thetaIndexSet h) ↔
      dualBasisPoint (Sum.elim d d) (Sum.elim g 0) ∈ 𝔇.thetaIndexSet h :=
  ⟨fun ⟨n, hn⟩ => (FurtherTheory.MiddleProduct.mem_thetaIndexSet_translate_iff h g n).1 hn,
    fun hg => ⟨0, hg⟩⟩

/-- The points of `M° ⊕ N` in the positive chamber. -/
def chamberPoints (ex : Finset ι) : Set (ι ⊕ ι → ℤ) := {g | ∀ i ∈ ex, 0 ≤ g (Sum.inl i)}

/-- The product of monomials on the positive chamber. -/
def monomialProduct (ex : Finset ι) (k : Type*) [CommRing k] :
    (chamberPoints ex →₀ k) →ₗ[k] (chamberPoints ex →₀ k) →ₗ[k] (chamberPoints ex →₀ k) :=
  Finsupp.linearCombination k fun p => Finsupp.linearCombination k fun q =>
    Finsupp.single ⟨p.1 + q.1, fun i hi => add_nonneg (p.2 i hi) (q.2 i hi)⟩ 1

/-- The exponents of the positive chamber are in `Θ`. -/
theorem chamberPoints_subset :
    chamberPoints ex ⊆ {g | dualBasisPoint (Sum.elim d d) g ∈ 𝔇.thetaIndexSet h} := by
  classical
  intro g hg
  refine ⟨isMultiplierExponent_dualBasisPoint _ _, fun Q hQ hli => ?_⟩
  have hgen := IsGenericOn.of_linearIndependent hli
  rw [h.finite_iff_finite_support_lineSum (wallExponent_principal_injective B d) hgen
    (isMultiplierExponent_dualBasisPoint _ _)]
  refine (Set.finite_singleton 0).subset fun ν hν => by_contra fun h0 => hν ?_
  rw [h.lineSum_of_pos hgen (fun i hi => pos_of_mem_interior_positiveChamber hQ hli hi)
    (fun i hi => ?_), if_neg (show ν ≠ 0 from h0)]
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  exact mul_nonneg (Int.natCast_nonneg _) (hg j hj)

include h in
/-- Value. Two exponents of the positive chamber multiply as monomials. -/
theorem chamber_constant {p q : ι ⊕ ι → ℤ} (hp : p ∈ chamberPoints ex)
    (hq : q ∈ chamberPoints ex) (r : ι ⊕ ι → ℤ) :
    𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
      (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) r)
      (if r = p + q then 1 else 0) := by
  classical
  have hc : ∀ g ∈ chamberPoints ex, ∀ i ∈ ex.map Function.Embedding.inl,
      0 ≤ dualBasisPoint (Sum.elim d d) g i := fun g hg i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact mul_nonneg (Int.natCast_nonneg _) (hg j hj)
  convert h.hasStructureConstant_chamber (wallExponent_principal_injective B d)
    (isMultiplierExponent_dualBasisPoint _ p) (isMultiplierExponent_dualBasisPoint _ q)
    (hc _ hp) (hc _ hq) (dualBasisPoint (Sum.elim d d) r) using 1
  have hadd : dualBasisPoint (Sum.elim d d) (p + q) =
      dualBasisPoint (Sum.elim d d) p + dualBasisPoint (Sum.elim d d) q :=
    map_add (dualBasisHom _) _ _
  exact if_congr ⟨fun e => by rw [e, hadd],
    fun e => dualBasisHom_injective _ (e.trans hadd.symm)⟩ rfl rfl

/-- Example. On the exponents of the positive chamber, which are in `Θ` and out of which no
structure constant leads, the product of the middle algebra of `A_prin` is that of monomials:
cluster monomials of one seed multiply as monomials. -/
theorem prin_chamber : 𝔇.IsMiddleProductPrin h (monomialProduct ex k) := by
  classical
  refine ⟨chamberPoints_subset, fun p q r hr => ?_, fun p q r => ?_⟩
  · have hc := chamber_constant (h := h) p.2 q.2 r
    rwa [if_neg] at hc
    rintro rfl
    exact hr fun i hi => add_nonneg (p.2 i hi) (q.2 i hi)
  · convert chamber_constant (h := h) p.2 q.2 r.1 using 1
    simp only [monomialProduct, Finsupp.linearCombination_single, one_smul, Finsupp.single_apply,
      Subtype.ext_iff]
    exact if_congr eq_comm rfl rfl

/-- Value. The structure constants of `A` of two exponents of the positive chamber are those of
monomials. -/
theorem chamber_constantA {p q : ι → ℤ} (hp : ∀ i ∈ ex, 0 ≤ p i) (hq : ∀ i ∈ ex, 0 ≤ q i)
    (r : ι → ℤ) : 𝔇.HasAStructureConstant h p q r (if r = p + q then 1 else 0) := by
  classical
  convert hasAStructureConstant_of_summands (h := h)
    (Finsupp.single (0 : ι → ℤ) (if r = p + q then (1 : k) else 0)) (fun n => ?_) using 1
  · rw [Finsupp.sum_single_index rfl]
  convert chamber_constant (h := h) (p := Sum.elim p 0) (q := Sum.elim q 0) hp hq
    (Sum.elim r n) using 1
  rw [← Sum.elim_add_add, add_zero, Finsupp.single_apply]
  by_cases hn : (0 : ι → ℤ) = n
  · subst hn
    simp [Sum.elim_eq_iff]
  · rw [if_neg hn, if_neg fun e => hn (Sum.elim_eq_iff.1 e).2.symm]

/-- Non-example. A single exponent `g ≠ 0` of the positive chamber carries no product: `ϑ_g * ϑ_g`
is `ϑ_(g + g)`, which is not a multiple of `ϑ_g`. So a set out of which a structure constant leads
has no product. -/
theorem not_isMiddleProduct_singleton :
    (∀ g : ι ⊕ ι → ℤ, (∀ i ∈ ex, 0 ≤ g (Sum.inl i)) → g ≠ 0 →
      ∀ mul : (({g} : Set (ι ⊕ ι → ℤ)) →₀ k) →ₗ[k]
        (({g} : Set (ι ⊕ ι → ℤ)) →₀ k) →ₗ[k] (({g} : Set (ι ⊕ ι → ℤ)) →₀ k),
      ¬ 𝔇.IsMiddleProductPrin h mul) ∧
    ∀ g : ι → ℤ, (∀ i ∈ ex, 0 ≤ g i) → g ≠ 0 →
      ∀ mul : (({g} : Set (ι → ℤ)) →₀ k) →ₗ[k] (({g} : Set (ι → ℤ)) →₀ k) →ₗ[k]
        (({g} : Set (ι → ℤ)) →₀ k), ¬ 𝔇.IsMiddleProductA h mul := by
  classical
  refine ⟨fun g hg hne mul hmul => ?_, fun g hg hne mul hmul => ?_⟩
  · have h0 := hmul.2.1 ⟨g, rfl⟩ ⟨g, rfl⟩ (g + g)
      fun e => hne (by simpa using Set.mem_singleton_iff.1 e)
    have h1 := chamber_constant (h := h) hg hg (g + g)
    rw [if_pos rfl] at h1
    exact zero_ne_one (α := k) (h0.unique h1)
  · have h0 := hmul.2.1 ⟨g, rfl⟩ ⟨g, rfl⟩ (g + g)
      fun e => hne (by simpa using Set.mem_singleton_iff.1 e)
    have h1 := chamber_constantA (h := h) hg hg (g + g)
    rw [if_pos rfl] at h1
    exact zero_ne_one (α := k) (hasAStructureConstant_unique h0 h1)

/-- Example. The constants `k · ϑ_0`, the only functions that stay regular on a complete
compactification, are a subalgebra: `{0}` carries the product, with `ϑ_0 * ϑ_0 = ϑ_0`, although it
is far from all of `Θ`. -/
theorem zero_product :
    ∃ (mul : (({0} : Set (ι → ℤ)) →₀ k) →ₗ[k] (({0} : Set (ι → ℤ)) →₀ k) →ₗ[k]
        (({0} : Set (ι → ℤ)) →₀ k)) (o : ({0} : Set (ι → ℤ))),
      𝔇.IsMiddleProductA h mul ∧ mul (Finsupp.single o 1) (Finsupp.single o 1) =
        Finsupp.single o 1 := by
  classical
  refine ⟨Finsupp.linearCombination k fun _ => Finsupp.linearCombination k fun _ =>
    Finsupp.single ⟨0, rfl⟩ 1, ⟨0, rfl⟩, ⟨?_, fun p q r hr => ?_, fun p q r => ?_⟩, by simp⟩
  · intro g hg
    obtain rfl := Set.mem_singleton_iff.1 hg
    exact chamberPoints_subset (h := h) fun i hi => le_rfl
  · have hc := chamber_constantA (h := h) (p := p.1) (q := q.1)
      (by simp [Set.mem_singleton_iff.1 p.2]) (by simp [Set.mem_singleton_iff.1 q.2]) r
    rwa [if_neg] at hc
    rw [Set.mem_singleton_iff.1 p.2, Set.mem_singleton_iff.1 q.2, add_zero]
    exact fun e => hr (Set.mem_singleton_iff.2 e)
  · have hc := chamber_constantA (h := h) (p := p.1) (q := q.1)
      (by simp [Set.mem_singleton_iff.1 p.2]) (by simp [Set.mem_singleton_iff.1 q.2]) r.1
    convert hc using 1
    simp [Set.mem_singleton_iff.1 p.2, Set.mem_singleton_iff.1 q.2,
      Subsingleton.elim r ⟨0, rfl⟩]

/-- Link. The finitely many translations with a pair of broken lines are the same as finitely
many summands that are not `0`. -/
theorem hasAStructureConstant_iff_summands (p q r : ι → ℤ) (c : k) :
    𝔇.HasAStructureConstant h p q r c ↔
      ∃ β : (ι → ℤ) →₀ k, (∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
        (dualBasisPoint (Sum.elim d d) (Sum.elim p 0))
        (dualBasisPoint (Sum.elim d d) (Sum.elim q 0))
        (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) (β n)) ∧ (β.sum fun _ b => b) = c :=
  ⟨fun ⟨β, hβ, _, hc⟩ => ⟨β, hβ, hc⟩,
    fun ⟨β, hβ, hc⟩ => hc ▸ hasAStructureConstant_of_summands β hβ⟩

include h in
/-- A structure constant of `A_prin` exists at all points of `M° ⊕ N`. -/
theorem exists_constant (p q r : ι ⊕ ι → ℤ) :
    ∃ c : k, 𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
      (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) r) c := by
  have hm := fun g : ι ⊕ ι → ℤ => isMultiplierExponent_dualBasisPoint (Sum.elim d d) g
  by_cases hr : ∃ ν, dualBasisPoint (Sum.elim d d) r = dualBasisPoint (Sum.elim d d) p +
      dualBasisPoint (Sum.elim d d) q + wallExponent (principalCoefficientMatrix B d) ν
  · obtain ⟨ν, hν⟩ := hr
    exact ⟨_, hν.symm ▸ h.hasStructureConstant_productCoeff (wallExponent_principal_injective B d)
      (hm p) (hm q) ν⟩
  · push Not at hr
    exact ⟨0, h.hasStructureConstant_zero (hm p) (hm q) hr⟩

/-- Link. The structure constant of `A` does not depend on the section `Σ` of the projection:
for any lifts `(p, a)`, `(q, b)`, `(r, e)` it is the sum of `α((p, a), (q, b), (r, e) + n)` over
`n`, as `ϑ_(m + n) = z ^ n * ϑ_m` and `z ^ n` is `1` at `t = 1`. -/
theorem hasAStructureConstant_iff_section (p q r a b e : ι → ℤ) (c : k) :
    𝔇.HasAStructureConstant h p q r c ↔
      ∃ β : (ι → ℤ) →₀ k, (∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
        (dualBasisPoint (Sum.elim d d) (Sum.elim p a))
        (dualBasisPoint (Sum.elim d d) (Sum.elim q b))
        (dualBasisPoint (Sum.elim d d) (Sum.elim r (e + n))) (β n)) ∧
        (β.sum fun _ x => x) = c := by
  rw [hasAStructureConstant_iff_summands]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨Finsupp.equivMapDomain (Equiv.addRight (a + b - e)) β, fun n => ?_,
      Finsupp.sum_equivMapDomain _ _ _⟩
    rw [Finsupp.equivMapDomain_apply]
    have hm : e + n = (Equiv.addRight (a + b - e)).symm n + a + b := by
      simp only [Equiv.addRight_symm, Equiv.coe_addRight]
      abel
    rw [hm]
    rw [add_assoc]
    exact (FurtherTheory.MiddleProduct.hasStructureConstant_lift_iff h p q r a b _ _).2 (hβ _)
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨Finsupp.equivMapDomain (Equiv.addRight (e - a - b)) β, fun n => ?_,
      Finsupp.sum_equivMapDomain _ _ _⟩
    rw [Finsupp.equivMapDomain_apply]
    obtain ⟨x, hx⟩ := exists_constant (h := h) (Sum.elim p 0) (Sum.elim q 0) (Sum.elim r n)
    have hx' := (FurtherTheory.MiddleProduct.hasStructureConstant_lift_iff h p q r a b n x).2 hx
    rw [← add_assoc] at hx'
    have hm : e + (Equiv.addRight (e - a - b)).symm n = n + a + b := by
      simp only [Equiv.addRight_symm, Equiv.coe_addRight]
      abel
    have hn := hβ ((Equiv.addRight (e - a - b)).symm n)
    rw [hm] at hn
    rwa [hx'.unique hn] at hx

/-- Link. The structure constants of `A_t` and the products of `mid(A_prin)` and `mid(A_t)` are the
same for every diagram that represents the cluster diagram, whatever `t` and the section. -/
theorem independent_of_diagram {𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h' : 𝔇'.IsClusterDiagram (Sum.elim d d)) :
    (∀ t σ p q r c, 𝔇.HasAStructureConstant h p q r c t σ →
      𝔇'.HasAStructureConstant h' p q r c t σ) ∧
    (∀ {Θ : Set (ι ⊕ ι → ℤ)} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)},
      𝔇.IsMiddleProductPrin h mul → 𝔇'.IsMiddleProductPrin h' mul) ∧
    ∀ t σ {Θ : Set (ι → ℤ)} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)},
      𝔇.IsMiddleProductA h mul t σ → 𝔇'.IsMiddleProductA h' mul t σ := by
  have hSC : ∀ (p q : ι ⊕ ι → ℤ) (r : ι ⊕ ι → ℤ) (c : k),
      𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
        (dualBasisPoint (Sum.elim d d) q) r c →
      𝔇'.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
        (dualBasisPoint (Sum.elim d d) q) r c := fun p q r c =>
    (FurtherTheory.MiddleProduct.hasStructureConstant_iff_of_isClusterDiagram h h'
      (wallExponent_principal_injective B d) (isMultiplierExponent_dualBasisPoint _ _)
      (isMultiplierExponent_dualBasisPoint _ _)).1
  have hA : ∀ t σ p q r c, 𝔇.HasAStructureConstant h p q r c t σ →
      𝔇'.HasAStructureConstant h' p q r c t σ := fun t σ p q r c hc => by
    obtain ⟨β, hβ, e⟩ := (hasAStructureConstant_iff_sum_lifts h t σ p q r c).1 hc
    exact (hasAStructureConstant_iff_sum_lifts h' t σ p q r c).2
      ⟨β, fun n => hSC _ _ _ _ (hβ n), e⟩
  refine ⟨hA, fun hmul => ⟨fun g hg => ?_, fun p q r hr =>
    hSC _ _ _ _ (hmul.2.1 p q r hr), fun p q r => hSC _ _ _ _ (hmul.2.2 p q r)⟩,
    fun t σ _ _ hmul => ⟨fun g hg => ?_, fun p q r hr => hA _ _ _ _ _ _ (hmul.2.1 p q r hr),
      fun p q r => hA _ _ _ _ _ _ (hmul.2.2 p q r)⟩⟩
  · exact (FurtherTheory.thetaIndexSet_congr h h') ▸ hmul.1 hg
  · exact (FurtherTheory.thetaIndexSet_congr h h') ▸ hmul.1 hg

/-- Property. An index set that carries a product is intrinsically closed and so closed under
addition (Lemma 7.4 of the source): the straight lines give `α(p, q, p + q) = 1`. -/
theorem prin_add_mem {Θ : Set (ι ⊕ ι → ℤ)} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : 𝔇.IsMiddleProductPrin h mul) (p q : Θ) : p.1 + q.1 ∈ Θ := by
  by_contra hr
  obtain ⟨a, ha, h1⟩ := FurtherTheory.exists_natCast_hasStructureConstant h p.1 q.1 (p.1 + q.1)
  simpa [h1 rfl] using (hmul.2.1 p q _ hr).unique ha

/-- Property. An index set that carries a product of `mid(A)` is closed under addition: the
summand at `n = 0` is `1` and none is negative. -/
theorem a_add_mem {Θ : Set (ι → ℤ)} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : 𝔇.IsMiddleProductA h mul) (p q : Θ) : p.1 + q.1 ∈ Θ := by
  classical
  by_contra hr
  obtain ⟨β, hβ, -, hsum⟩ := hmul.2.1 p q _ hr
  have hnat : ∀ n, ∃ a : ℕ, β n = a ∧ (n = 0 → a = 1) := fun n => by
    obtain ⟨a, ha, h1⟩ := FurtherTheory.exists_natCast_hasStructureConstant h (Sum.elim p.1 0)
      (Sum.elim q.1 0) (Sum.elim (p.1 + q.1) n)
    refine ⟨a, (hβ n).unique ha, fun e => h1 ?_⟩
    rw [← Sum.elim_add_add, add_zero, e]
  choose a ha h1 using hnat
  have h0 : ∑ n ∈ insert 0 β.support, β n = 0 := by
    rw [← hsum, Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_insert _ _)
      fun n _ hn => Finsupp.notMem_support_iff.1 hn).symm
  simp only [ha, ← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h0
  simpa [h1 0 rfl] using h0 0 (Finset.mem_insert_self _ _)

end General

section MiddleAlgebras

/-- The set `Θ` of `A_prin` in the bases of `M° ⊕ N`. -/
def thetaPrin {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) : Set (ι ⊕ ι → ℤ) :=
  {g | dualBasisPoint (Sum.elim d d) g ∈ 𝔇.thetaIndexSet h}

/-- The set `Θ(A)`, the projection of that of `A_prin`. -/
def thetaA {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) : Set (ι → ℤ) :=
  {g | ∃ n : ι → ℤ, dualBasisPoint (Sum.elim d d) (Sum.elim g n) ∈ 𝔇.thetaIndexSet h}

omit [DecidableEq ι] [Fintype ι] [CharZero k] in
/-- A finitely supported function without translations is its value at `0`. -/
theorem sum_fin_zero (β : (Fin 0 → ℤ) →₀ k) : (β.sum fun _ c => c) = β 0 := by
  conv_lhs => rw [Finsupp.unique_single β]
  rw [Finsupp.sum_single_index rfl]
  exact congrArg β (Subsingleton.elim _ _)

variable {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
  (h : 𝔇.IsClusterDiagram (Sum.elim d d))

/-- Property. On the whole of its `Θ` the middle algebra of `A_prin` exists for every seed, and
is associative and commutative with unit `ϑ_0`. -/
theorem exists_prin :
    ∃ (h₀ : 0 ∈ thetaPrin h)
      (mul : (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k)),
      𝔇.IsMiddleProductPrin h mul ∧ (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧
        (∀ u v, mul u v = mul v u) ∧ ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  choose a ha using FurtherTheory.MiddleProduct.exists_eq_dualBasisPoint h
  obtain ⟨h₀, mul, hα, hrest⟩ := (identitySplit B d
    (fun i j => if hj : j ∈ ex then a i ⟨j, hj⟩ else 0) fun i j => by
      simpa [dualBasisPoint, j.2] using ha i j).exists_middleProduct h
    (wallExponent_principal_injective B d) _ (exists_mem_interior_positiveChamber _)
    (thetaPrin h) rfl
  refine ⟨h₀, mul, ⟨subset_rfl, fun p q r hr => ?_, fun p q r => ?_⟩, hrest⟩
  · obtain ⟨β, hβ, -, -, hout, -⟩ := hα p q r
    have h1 := hβ 0
    rw [map_zero, add_zero, ← sum_fin_zero β, hout hr] at h1
    exact h1
  · obtain ⟨β, hβ, -, hin, -⟩ := hα p q r.1
    have h1 := hβ 0
    rw [map_zero, add_zero, ← sum_fin_zero β, hin r.2] at h1
    exact h1

/-- Property. On `Θ(A)` the structure constants of `A` are finite, natural numbers and `0` for
all but finitely many exponents, and they make the middle algebra of `A`, which is associative and
commutative with unit `ϑ_0`. -/
theorem exists_a :
    ∃ (h₀ : 0 ∈ thetaA h) (mul : (thetaA h →₀ k) →ₗ[k] (thetaA h →₀ k) →ₗ[k] (thetaA h →₀ k)),
      𝔇.IsMiddleProductA h mul ∧
        (∀ p q : thetaA h, (∀ r : ι → ℤ, ∃ a : ℕ, 𝔇.HasAStructureConstant h p.1 q.1 r a) ∧
          {r : ι → ℤ | ¬ 𝔇.HasAStructureConstant h p.1 q.1 r 0}.Finite) ∧
        (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧
        (∀ u v, mul u v = mul v u) ∧ ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  obtain ⟨h₀, mul, hα, hrest⟩ := (translationSplit B d
      (FurtherTheory.MiddleProduct.exists_eq_dualBasisPoint h)).exists_middleProduct h
    (wallExponent_principal_injective B d) _
    (exists_mem_interior_positiveChamber _) (thetaA h) (Set.ext thetaA_eq_image)
  have key : ∀ (p q : thetaA h) (r : ι → ℤ), ∃ a : ℕ, 𝔇.HasAStructureConstant h p.1 q.1 r a ∧
      (∀ hr : r ∈ thetaA h, (a : k) = mul (Finsupp.single p 1) (Finsupp.single q 1) ⟨r, hr⟩) ∧
      (r ∉ thetaA h → (a : k) = 0) := fun p q r => by
    obtain ⟨β, hβ, -, hin, hout, a, ha⟩ := hα p q r
    refine ⟨a, ha ▸ hasAStructureConstant_of_summands β fun n => ?_, fun hr => ha ▸ hin hr,
      fun hr => ha ▸ hout hr⟩
    convert hβ n using 1
    all_goals
      funext x
      rcases x with i | i <;> simp [translationSplit, dualBasisHom, dualBasisPoint]
  refine ⟨h₀, mul, ⟨fun g hg => (thetaA_eq_image g).1 hg, fun p q r hr => ?_, fun p q r => ?_⟩,
    fun p q => ⟨fun r => ⟨_, (key p q r).choose_spec.1⟩, ?_⟩, hrest⟩
  · obtain ⟨a, ha, -, h0⟩ := key p q r
    exact h0 hr ▸ ha
  · obtain ⟨a, ha, h1, -⟩ := key p q r.1
    exact h1 r.2 ▸ ha
  · refine ((mul (Finsupp.single p 1) (Finsupp.single q 1)).support.finite_toSet.image
      Subtype.val).subset fun r hr => ?_
    obtain ⟨a, ha, h1, h0⟩ := key p q r
    by_cases hrm : r ∈ thetaA h
    · exact ⟨⟨r, hrm⟩, Finsupp.mem_support_iff.2 fun e => hr ((h1 hrm).trans e ▸ ha), rfl⟩
    · exact absurd (h0 hrm ▸ ha) hr

/-- Link. The formula of the source for `A_t`: over the translations `n` in `N` the constants
`α(Σ(p), Σ(q), Σ(r) + n)` are multiplied by `z ^ n (t) = ∏ i, τ i ^ n i`, where `τ` are the
coordinates of `t`, and added. -/
theorem hasAStructureConstant_iff_formula (τ : ι → kˣ) (σ : (ι → ℤ) → ι → ℤ) (p q r : ι → ℤ)
    (c : k) :
    𝔇.HasAStructureConstant h p q r c (FurtherTheory.torusPoint τ) σ ↔
      ∃ β : (ι → ℤ) →₀ k, (∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
        (dualBasisPoint (Sum.elim d d) (Sum.elim p (σ p)))
        (dualBasisPoint (Sum.elim d d) (Sum.elim q (σ q)))
        (dualBasisPoint (Sum.elim d d) (Sum.elim r (σ r + n))) (β n)) ∧
        ∑ n ∈ β.support, β n * ∏ i, (τ i : k) ^ n i = c := by
  rw [hasAStructureConstant_iff_sum_lifts]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β.equivMapDomain (Equiv.subRight (σ r)), fun n => ?_, ?_⟩
    · simpa [Finsupp.equivMapDomain_apply, add_comm] using hβ (n + σ r)
    · change ((β.equivMapDomain _).sum fun (n : ι → ℤ) b => b * ∏ i, (τ i : k) ^ n i) = _
      rw [Finsupp.sum_equivMapDomain]
      exact Finset.sum_congr rfl fun n _ => by
        simp [-ofAdd_sub, FurtherTheory.torusPoint_apply, mul_comm]
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β.equivMapDomain (Equiv.addRight (σ r)), fun n => ?_, ?_⟩
    · simpa [Finsupp.equivMapDomain_apply, sub_eq_add_neg] using hβ (n - σ r)
    · rw [Finsupp.sum_equivMapDomain]
      exact Finset.sum_congr rfl fun n _ => by simp [FurtherTheory.torusPoint_apply, mul_comm]

/-- Property. The change of the section multiplies each theta function of `A_t` by a character, and
the structure constants by the character with which it moves `p` and `q` against `r`; at `t = 1`
they stay. -/
theorem change_section {t : Representation k (Multiplicative (ι → ℤ)) k} {σ : (ι → ℤ) → ι → ℤ}
    {p q r : ι → ℤ} {c : k} (hc : 𝔇.HasAStructureConstant h p q r c t σ)
    (σ' : (ι → ℤ) → ι → ℤ) :
    𝔇.HasAStructureConstant h p q r
      (t (.ofAdd ((σ' p - σ p) + (σ' q - σ q) - (σ' r - σ r))) c) t σ' :=
  hasAStructureConstant_change_section hc σ'

/-- The map `mid(A_prin) → mid(A_t)` that puts `z ^ n (t)` for `z ^ n`: the theta function of
`(m, n) = Σ(m) + (n - σ m)` goes to `z ^ (n - σ m) (t)` times that of `m`. -/
def specialize (t : Representation k (Multiplicative (ι → ℤ)) k) (σ : (ι → ℤ) → ι → ℤ) :
    (thetaPrin h →₀ k) →ₗ[k] (thetaA h →₀ k) :=
  Finsupp.linearCombination k fun g => Finsupp.single ⟨g.1 ∘ Sum.inl, g.1 ∘ Sum.inr, by
    rw [Sum.elim_comp_inl_inr]; exact g.2⟩ (t (.ofAdd (g.1 ∘ Sum.inr - σ (g.1 ∘ Sum.inl))) 1)

/-- The lift `(r, n)` of a point of `Θ(A)`. -/
def lift (r : thetaA h) (n : ι → ℤ) : thetaPrin h :=
  ⟨Sum.elim r.1 n, (mem_thetaIndexSet_translate_iff h r.1 n).2 ((thetaA_eq_image r.1).1 r.2)⟩

theorem lift_injective (r : thetaA h) : Function.Injective (lift h r) := fun _ _ e =>
  funext fun i => congrFun (congrArg Subtype.val e) (Sum.inr i)

theorem specialize_single_lift (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) (r : thetaA h) (n : ι → ℤ) (c : k) :
    specialize h t σ (Finsupp.single (lift h r n) c) =
      Finsupp.single r (t (.ofAdd (n - σ r)) c) := by
  rw [specialize, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_comm,
    ← FurtherTheory.representation_apply]
  rfl

theorem eq_lift (g : thetaPrin h) :
    g = lift h ⟨g.1 ∘ Sum.inl, g.1 ∘ Sum.inr, by rw [Sum.elim_comp_inl_inr]; exact g.2⟩
      (g.1 ∘ Sum.inr) :=
  Subtype.ext (Sum.elim_comp_inl_inr g.1).symm

/-- The coefficient of the image at `r` is the weighted sum of those at the lifts of `r`. -/
theorem specialize_apply (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) (x : thetaPrin h →₀ k) (r : thetaA h) :
    specialize h t σ x r = (Finsupp.comapDomain (lift h r) x (lift_injective h r).injOn).sum
      fun n b => t (.ofAdd (n - σ r)) b := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, Finsupp.comapDomain_add_of_injective (lift_injective h r),
      Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _), hx, hy]
  | single g a =>
    obtain ⟨s, n, rfl⟩ : ∃ s n, g = lift h s n := ⟨_, _, eq_lift h g⟩
    rw [specialize_single_lift]
    by_cases hs : s = r
    · subst hs
      rw [Finsupp.single_eq_same, Finsupp.comapDomain_single]
      exact (Finsupp.sum_single_index (h := fun n b => t (.ofAdd (n - σ s.1)) b)
        (map_zero _)).symm
    · have e : Finsupp.comapDomain (lift h r) (Finsupp.single (lift h s n) a)
          (lift_injective h r).injOn = 0 := Finsupp.ext fun m => by
        rw [Finsupp.comapDomain_apply, Finsupp.zero_apply]
        exact Finsupp.single_eq_of_ne fun e => hs (Subtype.ext (funext fun i =>
          (congrFun (congrArg Subtype.val e) (Sum.inl i)).symm))
      rw [Finsupp.single_eq_of_ne (Ne.symm hs), e, Finsupp.sum_zero_index]

/-- The action of `z ^ n` on the span of the theta functions of `Θ`: it moves the index by `n`. -/
def translate (n : ι → ℤ) : (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k) :=
  Finsupp.lmapDomain k k fun g => lift h ⟨g.1 ∘ Sum.inl, g.1 ∘ Sum.inr, by
    rw [Sum.elim_comp_inl_inr]; exact g.2⟩ (g.1 ∘ Sum.inr + n)

theorem translate_single_lift (n : ι → ℤ) (r : thetaA h) (m : ι → ℤ) (c : k) :
    translate h n (Finsupp.single (lift h r m) c) = Finsupp.single (lift h r (m + n)) c := by
  rw [translate, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem translate_apply_lift (n : ι → ℤ) (x : thetaPrin h →₀ k) (r : thetaA h) (m : ι → ℤ) :
    translate h n x (lift h r (m + n)) = x (lift h r m) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single g a =>
    obtain ⟨s, l, rfl⟩ : ∃ s l, g = lift h s l := ⟨_, _, eq_lift h g⟩
    rw [translate_single_lift, Finsupp.single_apply, Finsupp.single_apply]
    refine if_congr ⟨fun e => Subtype.ext ?_, fun e => Subtype.ext ?_⟩ rfl rfl <;>
    · have e' := Sum.elim_eq_iff.1 (congrArg Subtype.val e)
      exact Sum.elim_eq_iff.2 ⟨e'.1, by simpa using e'.2⟩

/-- Property. The middle algebra of `A_prin` is a `k[N]`-algebra: `z ^ n` is the theta function of
`(0, n)`, it moves the index of every theta function by `n`, and the product is linear over it. -/
theorem prin_translate {mul : (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k)}
    (hmul : 𝔇.IsMiddleProductPrin h mul) (n : ι → ℤ) (u v : thetaPrin h →₀ k) :
    mul (translate h n u) v = translate h n (mul u v) := by
  suffices e : mul.comp (translate h n) = mul.compr₂ (translate h n) from
    LinearMap.congr_fun₂ e u v
  refine Finsupp.lhom_ext fun p c => Finsupp.lhom_ext fun q c' => ?_
  rw [← Finsupp.smul_single_one p c, ← Finsupp.smul_single_one q c']
  simp only [map_smul, LinearMap.smul_apply]
  congr 2
  refine Finsupp.ext fun r => ?_
  obtain ⟨p, a, rfl⟩ : ∃ s l, p = lift h s l := ⟨_, _, eq_lift h p⟩
  obtain ⟨q, b, rfl⟩ : ∃ s l, q = lift h s l := ⟨_, _, eq_lift h q⟩
  obtain ⟨r, l, rfl⟩ : ∃ s l, r = lift h s l := ⟨_, _, eq_lift h r⟩
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + n := ⟨l - n, (sub_add_cancel l n).symm⟩
  rw [LinearMap.comp_apply, LinearMap.compr₂_apply, translate_single_lift, translate_apply_lift]
  have h1 := hmul.2.2 (lift h p (a + n)) (lift h q b) (lift h r (l + n))
  have h2 := hmul.2.2 (lift h p a) (lift h q b) (lift h r l)
  refine h1.unique ?_
  simp only [lift] at h2 ⊢
  rw [show l = l - a - b + (a + b) by abel, hasStructureConstant_lift_iff h] at h2
  rw [show l + n = l - a - b + (a + n + b) by abel, hasStructureConstant_lift_iff h]
  convert h2 using 3
  abel_nf

/-- Property. The theta function of `(0, n)` is `z ^ n`. -/
theorem prin_single_translate
    {mul : (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k)}
    (hmul : 𝔇.IsMiddleProductPrin h mul) (h₀ : 0 ∈ thetaPrin h) (n : ι → ℤ)
    (u : thetaPrin h →₀ k) :
    mul (translate h n (Finsupp.single ⟨0, h₀⟩ 1)) u = translate h n u := by
  rw [prin_translate h hmul, (prin_unit h₀ hmul).1, LinearMap.id_apply]

theorem specialize_translate (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) (n : ι → ℤ) (u : thetaPrin h →₀ k) :
    specialize h t σ (translate h n u) = t (.ofAdd n) 1 • specialize h t σ u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy]
  | single g a =>
    obtain ⟨s, l, rfl⟩ : ∃ s l, g = lift h s l := ⟨_, _, eq_lift h g⟩
    rw [translate_single_lift, specialize_single_lift, specialize_single_lift,
      Finsupp.smul_single, smul_eq_mul, ← FurtherTheory.representation_apply,
      ← FurtherTheory.representation_add]
    congr 4
    abel

/-- Property. For every point `t` and every section the middle algebra of `A_t` exists on the whole
of `Θ(A_t)`, associative and commutative, and is `mid(A_prin) ⊗_{k[N]} k`: the map that puts the
value `z ^ n (t)` for `z ^ n` is onto, respects the products, and its kernel is spanned by the
elements `(z ^ n - z ^ n (t)) * u`. -/
theorem exists_a_torus (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) :
    ∃ mulA : (thetaA h →₀ k) →ₗ[k] (thetaA h →₀ k) →ₗ[k] (thetaA h →₀ k),
      𝔇.IsMiddleProductA h mulA t σ ∧ (∀ u v w, mulA (mulA u v) w = mulA u (mulA v w)) ∧
      (∀ u v, mulA u v = mulA v u) ∧
      (∀ {mul : (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k)},
        𝔇.IsMiddleProductPrin h mul → ∀ u v, specialize h t σ (mul u v) =
          mulA (specialize h t σ u) (specialize h t σ v)) ∧
      Function.Surjective (specialize h t σ) ∧
      LinearMap.ker (specialize h t σ) = Submodule.span k
        {x | ∃ n u, x = translate h n u - t (.ofAdd n) 1 • u} := by
  classical
  obtain ⟨h₀, M, hM, hassoc, hcomm, -⟩ := exists_prin h
  set s : (thetaA h →₀ k) →ₗ[k] (thetaPrin h →₀ k) :=
    Finsupp.lmapDomain k k fun p => lift h p (σ p)
  have hs1 : ∀ p c, s (Finsupp.single p c) = Finsupp.single (lift h p (σ p)) c := fun p c => by
    simp [s, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hs : ∀ u, specialize h t σ (s u) = u := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single p a => rw [hs1, specialize_single_lift, sub_self, ofAdd_zero, map_one]; rfl
  have hmod : ∀ u, ∃ x ∈ Submodule.span k {x | ∃ n u, x = translate h n u - t (.ofAdd n) 1 • u},
      u = s (specialize h t σ u) + x := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha, ea⟩ := hx
      obtain ⟨b, hb, eb⟩ := hy
      exact ⟨a + b, Submodule.add_mem _ ha hb, by
        conv_lhs => rw [ea, eb]
        rw [map_add, map_add]; abel⟩
    | single g a =>
      obtain ⟨p, l, rfl⟩ : ∃ s l, g = lift h s l := ⟨_, _, eq_lift h g⟩
      refine ⟨_, Submodule.subset_span
        ⟨l - σ p, Finsupp.single (lift h p (σ p)) a, rfl⟩, ?_⟩
      rw [specialize_single_lift, hs1, translate_single_lift, add_sub_cancel,
        Finsupp.smul_single, smul_eq_mul, ← FurtherTheory.representation_apply]
      abel
  have hker : ∀ n u, specialize h t σ (translate h n u - t (.ofAdd n) 1 • u) = 0 := fun n u => by
    rw [map_sub, specialize_translate, map_smul, sub_self]
  have hspan : Submodule.span k {x | ∃ n u, x = translate h n u - t (.ofAdd n) 1 • u} ≤
      LinearMap.ker (specialize h t σ) := Submodule.span_le.2 (by
    rintro _ ⟨n, u, rfl⟩
    exact hker n u)
  set mulA := (M.compl₁₂ s s).compr₂ (specialize h t σ)
  have hmulA : ∀ u v, mulA u v = specialize h t σ (M (s u) (s v)) := fun u v => rfl
  have hideal : ∀ x ∈ Submodule.span k {x | ∃ n u, x = translate h n u - t (.ofAdd n) 1 • u},
      ∀ v, specialize h t σ (M x v) = 0 := fun x hx v => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, u, rfl⟩ := hx
      rw [map_sub, LinearMap.sub_apply, prin_translate h hM, map_smul, LinearMap.smul_apply, hker]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, map_smul, hx, smul_zero]
  have hhom : ∀ u v, specialize h t σ (M u v) =
      mulA (specialize h t σ u) (specialize h t σ v) := fun u v => by
    obtain ⟨x, hx, eu⟩ := hmod u
    obtain ⟨y, hy, ev⟩ := hmod v
    have e1 : M u v = M (s (specialize h t σ u)) v + M x v := by
      conv_lhs => rw [eu, map_add, LinearMap.add_apply]
    have e2 : M v (s (specialize h t σ u)) = M (s (specialize h t σ v)) (s (specialize h t σ u)) +
        M y (s (specialize h t σ u)) := by
      conv_lhs => rw [ev, map_add, LinearMap.add_apply]
    rw [e1, map_add, hideal x hx, add_zero, hcomm, e2, map_add, hideal y hy, add_zero, hcomm,
      hmulA]
  have hsurj : Function.Surjective (specialize h t σ) := fun u => ⟨s u, hs u⟩
  refine ⟨mulA, ⟨fun g hg => (thetaA_eq_image g).1 hg, fun p q r hr => ?_, fun p q r => ?_⟩,
    fun u v w => ?_, fun u v => ?_, fun hmul u v => ?_, hsurj, le_antisymm (fun u hu => ?_) hspan⟩
  · refine (hasAStructureConstant_iff_sum_lifts h t σ p.1 q.1 r 0).2 ⟨0, fun n => ?_, by simp⟩
    refine hM.2.1 (lift h p (σ p)) (lift h q (σ q)) _ fun hn => hr ⟨n, hn⟩
  · refine (hasAStructureConstant_iff_sum_lifts h t σ p.1 q.1 r.1 _).2 ⟨_, fun n => ?_,
      (specialize_apply h t σ (M (s (Finsupp.single p 1)) (s (Finsupp.single q 1))) r).symm⟩
    rw [hs1, hs1, Finsupp.comapDomain_apply]
    exact hM.2.2 (lift h p (σ p)) (lift h q (σ q)) (lift h r n)
  · obtain ⟨u, rfl⟩ := hsurj u
    obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨w, rfl⟩ := hsurj w
    rw [← hhom, ← hhom, ← hhom, ← hhom, hassoc]
  · rw [hmulA, hmulA, hcomm]
  · rw [isMiddleProductPrin_unique hmul hM, hhom]
  · obtain ⟨x, hx, e⟩ := hmod u
    rw [LinearMap.mem_ker.1 hu, map_zero, zero_add] at e
    exact e ▸ hx

omit [CharZero k] in
/-- Link. If `M` is the product with the constants `C` on all of `Θ`, then the products with these
constants on the other index sets are its restrictions to subalgebras. -/
theorem isRestrictedProduct_iff {L : Type*} {C : L → L → L → k → Prop} {Θ T : Set L}
    {M : (T →₀ k) →ₗ[k] (T →₀ k) →ₗ[k] (T →₀ k)} (hM : IsRestrictedProduct Θ C M) (hT : T = Θ)
    (huniq : ∀ p q r c c', C p q r c → C p q r c' → c = c') {S : Set L}
    (mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k)) :
    IsRestrictedProduct Θ C mul ↔ ∃ hS : S ⊆ T, ∀ u v,
      Finsupp.mapDomain (Set.inclusion hS) (mul u v) =
        M (Finsupp.mapDomain (Set.inclusion hS) u) (Finsupp.mapDomain (Set.inclusion hS) v) := by
  subst hT
  obtain ⟨M', ⟨hval, hres⟩, -⟩ := existsUnique_isRestrictedProduct (Θ := T) (α := C)
    (fun h₁ h₂ => huniq _ _ _ _ _ h₁ h₂) ⟨M, hM⟩
  have e : M = M' :=
    bilinear_ext fun p q r => huniq _ _ _ _ _ (hM.2.2 p q r) (hval p q r)
  subst e
  exact hres mul

/-- Link. The source's `mid(A_prin)` given back: there is exactly one bilinear map `M` on the span
of all of `Θ` with the structure constants of the source as coefficients. At the index set `Θ` it is
the only product, and the products on any other index set are its restrictions to subalgebras. -/
theorem prin_source :
    ∃! M : (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k),
      (∀ p q r : thetaPrin h, 𝔇.HasStructureConstant (Sum.elim d d)
        (dualBasisPoint (Sum.elim d d) p.1) (dualBasisPoint (Sum.elim d d) q.1)
        (dualBasisPoint (Sum.elim d d) r.1) (M (Finsupp.single p 1) (Finsupp.single q 1) r)) ∧
      (∀ mul, 𝔇.IsMiddleProductPrin h (S := thetaPrin h) mul ↔ mul = M) ∧
      ∀ {S : Set (ι ⊕ ι → ℤ)} {mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k)},
        𝔇.IsMiddleProductPrin h mul ↔
          ∃ hS : S ⊆ thetaPrin h, ∀ u v, Finsupp.mapDomain (Set.inclusion hS) (mul u v) =
            M (Finsupp.mapDomain (Set.inclusion hS) u)
              (Finsupp.mapDomain (Set.inclusion hS) v) := by
  obtain ⟨-, M, hM, -⟩ := exists_prin h
  exact ⟨M, ⟨hM.2.2, fun mul => ⟨fun hmul => isMiddleProductPrin_unique hmul hM, fun e => e ▸ hM⟩,
    isRestrictedProduct_iff hM rfl (fun _ _ _ _ _ => HasStructureConstant.unique) _⟩,
    fun M' hM' => bilinear_ext fun p q r => (hM'.1 p q r).unique (hM.2.2 p q r)⟩

/-- Link. The source's `mid(A_t)` given back: there is exactly one bilinear map `M` on the span of
all of `Θ(A_t)`, the projection of `Θ`, with the structure constants of `A_t` as coefficients. At
the index set `Θ(A_t)` it is the only product, and the products on any other index set are its
restrictions to subalgebras. -/
theorem a_source (t : Representation k (Multiplicative (ι → ℤ)) k) (σ : (ι → ℤ) → ι → ℤ) :
    ∃! M : (thetaA h →₀ k) →ₗ[k] (thetaA h →₀ k) →ₗ[k] (thetaA h →₀ k),
      (∀ p q r : thetaA h, 𝔇.HasAStructureConstant h p.1 q.1 r.1
        (M (Finsupp.single p 1) (Finsupp.single q 1) r) t σ) ∧
      (∀ mul, 𝔇.IsMiddleProductA h (S := thetaA h) mul t σ ↔ mul = M) ∧
      ∀ {S : Set (ι → ℤ)} {mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k)},
        𝔇.IsMiddleProductA h mul t σ ↔
          ∃ hS : S ⊆ thetaA h, ∀ u v, Finsupp.mapDomain (Set.inclusion hS) (mul u v) =
            M (Finsupp.mapDomain (Set.inclusion hS) u)
              (Finsupp.mapDomain (Set.inclusion hS) v) := by
  obtain ⟨M, hM, -⟩ := exists_a_torus h t σ
  exact ⟨M, ⟨hM.2.2, fun mul => ⟨fun hmul => isMiddleProductA_unique hmul hM, fun e => e ▸ hM⟩,
    isRestrictedProduct_iff hM (Set.ext thetaA_eq_image)
      (fun _ _ _ _ _ => hasAStructureConstant_unique) _⟩, fun M' hM' => bilinear_ext fun p q r =>
      hasAStructureConstant_unique (hM'.1 p q r) (hM.2.2 p q r)⟩

omit [CharZero k] in
/-- A product with the constants `C` restricts to every subset out of which no constant leads. -/
theorem exists_restriction {L : Type*} {C : L → L → L → k → Prop} {S T : Set L} (hsub : S ⊆ T)
    {M : (T →₀ k) →ₗ[k] (T →₀ k) →ₗ[k] (T →₀ k)}
    (hM : ∀ p q r : T, C p q r (M (Finsupp.single p 1) (Finsupp.single q 1) r)) :
    ∃ mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k),
      ∀ p q r : S, C p q r (mul (Finsupp.single p 1) (Finsupp.single q 1) r) :=
  ⟨(M.compl₁₂ (Finsupp.lmapDomain k k (Set.inclusion hsub))
      (Finsupp.lmapDomain k k (Set.inclusion hsub))).compr₂
      (Finsupp.lcomapDomain (Set.inclusion hsub) (Set.inclusion_injective hsub)), fun p q r => by
    simpa [Finsupp.lcomapDomain] using
      hM (Set.inclusion hsub p) (Set.inclusion hsub q) (Set.inclusion hsub r)⟩

omit [DecidableEq ι] in
/-- The rows of the coefficients in the matrix of principal coefficients are not negative. -/
theorem principalCoefficientMatrix_inr_nonneg [DecidableEq ι] (B : Matrix ι ex ℤ) (d : ι → ℕ+)
    (i : ι) (j : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι))) :
    0 ≤ principalCoefficientMatrix B d (Sum.inr i) j := by
  simp only [principalCoefficientMatrix, Matrix.of_apply, Sum.elim_inr]
  split_ifs
  · exact Int.natCast_nonneg _
  · exact le_rfl

include h in
/-- If the functions of the initial walls are regular along the divisor of a coordinate, then no
structure constant leads from exponents that are regular there to one that is not. -/
theorem constant_eq_zero_of_neg {x : ι ⊕ ι} (hx : ∀ j, 0 ≤ principalCoefficientMatrix B d x j)
    {p q r : ι ⊕ ι → ℤ} (hp : 0 ≤ p x) (hq : 0 ≤ q x) (hr : r x < 0) :
    𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
      (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) r) 0 := by
  refine h.hasStructureConstant_zero (isMultiplierExponent_dualBasisPoint _ _)
    (isMultiplierExponent_dualBasisPoint _ _) fun ν e => ?_
  have e' := congrFun e x
  have hν : 0 ≤ wallExponent (principalCoefficientMatrix B d) ν x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (Int.natCast_nonneg _)
  have hpos : 0 < ((multiplierLcm (Sum.elim d d) / Sum.elim d d x : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (multiplierLcm_ne_zero _))
      (coe_dvd_multiplierLcm _ x)) (Sum.elim d d x).pos
  simp only [dualBasisPoint, Pi.add_apply] at e'
  nlinarith [mul_nonneg hpos.le hp, mul_nonneg hpos.le hq, mul_neg_of_pos_of_neg hpos hr]

/-- Example. The partial compactifications of `A_prin`, along which the functions of the initial
walls are regular: the theta functions of `Θ` that are regular on the new divisors, those whose
exponent is not negative there, span a subalgebra of the middle algebra. This covers the divisors
of the coefficients, at which `Θ` becomes the set of its `(m, n)` with `n ≥ 0`. -/
theorem prin_compactification (W : Set (ι ⊕ ι))
    (hW : ∀ i, Sum.inl i ∈ W → ∀ j, 0 ≤ B i j) :
    ∃ mul : ({g ∈ thetaPrin h | ∀ x ∈ W, 0 ≤ g x} →₀ k) →ₗ[k]
        ({g ∈ thetaPrin h | ∀ x ∈ W, 0 ≤ g x} →₀ k) →ₗ[k]
        ({g ∈ thetaPrin h | ∀ x ∈ W, 0 ≤ g x} →₀ k),
      𝔇.IsMiddleProductPrin h mul := by
  obtain ⟨-, M, hM, -⟩ := exists_prin h
  obtain ⟨mul, hmul⟩ := exists_restriction (S := {g ∈ thetaPrin h | ∀ x ∈ W, 0 ≤ g x})
    (C := fun p q r c => 𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
      (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) r) c)
    (fun _ hg => hg.1) hM.2.2
  refine ⟨mul, fun g hg => hg.1, fun p q r hr => ?_, hmul⟩
  by_cases hrΘ : r ∈ thetaPrin h
  · obtain ⟨x, hx, hneg⟩ : ∃ x ∈ W, r x < 0 := by
      by_contra! hcon
      exact hr ⟨hrΘ, hcon⟩
    refine constant_eq_zero_of_neg h (x := x) (fun j => ?_) (p.2.2 x hx) (q.2.2 x hx) hneg
    rcases x with i | i
    · exact hW i hx _
    · exact principalCoefficientMatrix_inr_nonneg B d i j
  · exact hM.2.1 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ r hrΘ

/-- Example. The same for `A_t`: exponents that are not negative at indices `i` with `0 ≤ B i j` for
all `j`, such as frozen variables that are not inverted in the cluster algebra, span a subalgebra
of the middle algebra. -/
theorem a_compactification (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) (W : Set ι) (hW : ∀ i ∈ W, ∀ j, 0 ≤ B i j) :
    ∃ mul : ({g ∈ thetaA h | ∀ i ∈ W, 0 ≤ g i} →₀ k) →ₗ[k]
        ({g ∈ thetaA h | ∀ i ∈ W, 0 ≤ g i} →₀ k) →ₗ[k] ({g ∈ thetaA h | ∀ i ∈ W, 0 ≤ g i} →₀ k),
      𝔇.IsMiddleProductA h mul t σ := by
  obtain ⟨M, hM, -⟩ := exists_a_torus h t σ
  obtain ⟨mul, hmul⟩ := exists_restriction (S := {g ∈ thetaA h | ∀ i ∈ W, 0 ≤ g i})
    (C := fun p q r c => 𝔇.HasAStructureConstant h p q r c t σ) (fun _ hg => hg.1) hM.2.2
  refine ⟨mul, fun g hg => (thetaA_eq_image g).1 hg.1, fun p q r hr => ?_, hmul⟩
  by_cases hrΘ : r ∈ thetaA h
  · obtain ⟨i, hi, hneg⟩ : ∃ i ∈ W, r i < 0 := by
      by_contra! hcon
      exact hr ⟨hrΘ, hcon⟩
    exact (hasAStructureConstant_iff_sum_lifts h t σ p.1 q.1 r 0).2 ⟨0, fun n =>
      constant_eq_zero_of_neg h (x := Sum.inl i) (fun j => hW i hi _) (p.2.2 i hi) (q.2.2 i hi)
        hneg, by simp⟩
  · exact hM.2.1 ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ r hrΘ

end MiddleAlgebras

section WeightZero

variable {s : CoordinateSeed ι} {hd : ∀ i, s.d i = (d i : ℕ)}
  {hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen} {P : Matrix ι ι ℤ}
  {hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix
    (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
  (h : 𝔇.IsClusterDiagram (Sum.elim d d))

/-- The set `Θ(X)`, the points of weight `0` of `Θ`, in `N`. -/
def thetaX (s : CoordinateSeed ι) (hd : ∀ i, s.d i = (d i : ℕ)) (P : Matrix ι ι ℤ)
    (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i)
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) : Set (ι → ℤ) :=
  {n | xTropicalPoint s d hd P hP n ∈ 𝔇.thetaIndexSet h}

/-- Property. On the whole of `Θ(X)` the middle algebra of `X` exists for every seed, and is
associative and commutative with unit `ϑ_0`. -/
theorem exists_x :
    ∃ (h₀ : 0 ∈ thetaX s hd P hP h)
      (mul : (thetaX s hd P hP h →₀ k) →ₗ[k]
        (thetaX s hd P hP h →₀ k) →ₗ[k] (thetaX s hd P hP h →₀ k)),
      IsMiddleProductX s hd hex P hP 𝔇 h mul ∧ (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧
        (∀ u v, mul u v = mul v u) ∧ ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  obtain ⟨h₀, mul, hα, hrest⟩ := (weightZeroSplit _ d P fun i j => rfl).exists_middleProduct h
    (wallExponent_principal_injective _ _) _ (exists_mem_interior_positiveChamber _)
    (thetaX s hd P hP h) rfl
  refine ⟨h₀, mul, ⟨subset_rfl, fun p q r hr => ?_, fun p q r => ?_⟩, hrest⟩
  · obtain ⟨β, hβ, -, -, hout, -⟩ := hα p q r
    have h1 := hβ 0
    rw [map_zero, add_zero, ← sum_fin_zero β, hout hr] at h1
    exact h1
  · obtain ⟨β, hβ, -, hin, -⟩ := hα p q r.1
    have h1 := hβ 0
    rw [map_zero, add_zero, ← sum_fin_zero β, hin r.2] at h1
    exact h1

/-- Link. The product of `mid(X)` is the same for every diagram that represents the cluster
diagram. -/
theorem x_independent_of_diagram {𝔇' : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    (h' : 𝔇'.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι → ℤ)}
    {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : IsMiddleProductX s hd hex P hP 𝔇 h mul) :
    IsMiddleProductX s hd hex P hP 𝔇' h' mul :=
  ⟨fun _ hg => (FurtherTheory.thetaIndexSet_congr h h') ▸ hmul.1 hg,
    fun p q r hr => (FurtherTheory.MiddleProduct.hasStructureConstant_iff_of_isClusterDiagram h h'
      (wallExponent_principal_injective _ d) (isMultiplierExponent_dualBasisPoint _ _)
      (isMultiplierExponent_dualBasisPoint _ _)).1 (hmul.2.1 p q r hr),
    fun p q r => (FurtherTheory.MiddleProduct.hasStructureConstant_iff_of_isClusterDiagram h h'
      (wallExponent_principal_injective _ d) (isMultiplierExponent_dualBasisPoint _ _)
      (isMultiplierExponent_dualBasisPoint _ _)).1 (hmul.2.2 p q r)⟩

/-- Link. `mid(X)` is the invariant part of `mid(A_prin)`: `ξ^T` maps `Θ(X)` onto the points
`(m, n)` of `Θ` of weight `m - p*(n) = 0`, and the map of theta functions along it respects the
products. -/
theorem inclusion_mul
    {mul : (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k) →ₗ[k] (thetaPrin h →₀ k)}
    (hmul : 𝔇.IsMiddleProductPrin h mul)
    {mulX : (thetaX s hd P hP h →₀ k) →ₗ[k]
      (thetaX s hd P hP h →₀ k) →ₗ[k] (thetaX s hd P hP h →₀ k)}
    (hmulX : IsMiddleProductX s hd hex P hP 𝔇 h mulX) :
    let ξ : thetaX s hd P hP h → thetaPrin h := fun n => ⟨Sum.elim (-(P *ᵥ n.1)) (-n.1), n.2⟩
    (Function.Injective ξ ∧
      Set.range ξ = {g | g.1 ∘ Sum.inl - P *ᵥ (g.1 ∘ Sum.inr) = 0}) ∧
    ∀ u v, Finsupp.mapDomain ξ (mulX u v) =
      mul (Finsupp.mapDomain ξ u) (Finsupp.mapDomain ξ v) := by
  classical
  intro ξ
  have hξ : Function.Injective ξ := fun a b e => Subtype.ext (funext fun i => neg_injective
    (congrFun (congrArg Subtype.val e) (Sum.inr i)))
  refine ⟨⟨hξ, Set.ext fun g => ⟨?_, fun hg => ?_⟩⟩, fun u v => ?_⟩
  · rintro ⟨n, rfl⟩
    simp [ξ, Matrix.mulVec_neg]
  · have e : Sum.elim (-(P *ᵥ (-(g.1 ∘ Sum.inr)))) (-(-(g.1 ∘ Sum.inr))) = g.1 := by
      rw [Matrix.mulVec_neg, neg_neg, neg_neg, ← sub_eq_zero.1 hg, Sum.elim_comp_inl_inr]
    refine ⟨⟨-(g.1 ∘ Sum.inr), ?_⟩, Subtype.ext e⟩
    show dualBasisPoint (Sum.elim d d) _ ∈ 𝔇.thetaIndexSet h
    rw [e]
    exact g.2
  set L : (thetaX s hd P hP h →₀ k) →ₗ[k] (thetaPrin h →₀ k) := Finsupp.lmapDomain k k ξ
  suffices e : mulX.compr₂ L = mul.compl₁₂ L L from LinearMap.congr_fun₂ e u v
  refine Finsupp.lhom_ext fun p c => Finsupp.lhom_ext fun q c' => ?_
  rw [← Finsupp.smul_single_one p c, ← Finsupp.smul_single_one q c']
  simp only [map_smul, LinearMap.smul_apply]
  congr 2
  refine Finsupp.ext fun r => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, L, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  have hc := hmul.2.2 (ξ p) (ξ q) r
  by_cases hr : r ∈ Set.range ξ
  · obtain ⟨r', rfl⟩ := hr
    rw [Finsupp.mapDomain_apply hξ]
    exact (hmulX.2.2 p q r').unique hc
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    refine (ScatteringDiagram.HasStructureConstant.unique ?_ hc)
    set S := weightZeroSplit (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d P
      fun i j => rfl
    refine h.hasStructureConstant_zero (isMultiplierExponent_dualBasisPoint _ _)
      (isMultiplierExponent_dualBasisPoint _ _) fun ν e => hr ?_
    have e' : dualBasisPoint (Sum.elim d d) r.1 = S.expo (p.1 + q.1 + S.degJ ν) := by
      have h1 : S.expo (S.degJ ν) = wallExponent (principalCoefficientMatrix
          (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) ν := by
        have h2 := S.expo_add_shift ν
        rwa [show S.shift (S.degT ν) = 0 from rfl, add_zero] at h2
      rw [map_add, map_add, h1]
      exact e
    refine ⟨⟨p.1 + q.1 + S.degJ ν, ?_⟩, ?_⟩
    · show S.expo _ ∈ 𝔇.thetaIndexSet h
      rw [← e']
      exact r.2
    · exact Subtype.ext (dualBasisHom_injective _ e'.symm)

/-- Link. The source's `mid(X)` given back: there is exactly one bilinear map `M` on the span of all
of `Θ(X)` with the structure constants of `A_prin` at the points of weight `0` as coefficients. At
the index set `Θ(X)` it is the only product, and the products on any other index set are its
restrictions to subalgebras. -/
theorem x_source :
    ∃! M : (thetaX s hd P hP h →₀ k) →ₗ[k]
        (thetaX s hd P hP h →₀ k) →ₗ[k] (thetaX s hd P hP h →₀ k),
      (∀ a b c : thetaX s hd P hP h, 𝔇.HasStructureConstant (Sum.elim d d)
        (xTropicalPoint s d hd P hP a.1) (xTropicalPoint s d hd P hP b.1)
        (xTropicalPoint s d hd P hP c.1) (M (Finsupp.single a 1) (Finsupp.single b 1) c)) ∧
      (∀ mul, IsMiddleProductX s hd hex P hP 𝔇 h (S := thetaX s hd P hP h) mul ↔ mul = M) ∧
      ∀ {S : Set (ι → ℤ)} {mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k)},
        IsMiddleProductX s hd hex P hP 𝔇 h mul ↔ ∃ hS : S ⊆ thetaX s hd P hP h,
          ∀ u v, Finsupp.mapDomain (Set.inclusion hS) (mul u v) =
            M (Finsupp.mapDomain (Set.inclusion hS) u)
              (Finsupp.mapDomain (Set.inclusion hS) v) := by
  obtain ⟨-, M, hM, -⟩ := exists_x (hex := hex) h
  exact ⟨M, ⟨hM.2.2, fun mul => ⟨fun hmul => isMiddleProductX_unique hmul hM, fun e => e ▸ hM⟩,
    isRestrictedProduct_iff hM rfl (fun _ _ _ _ _ => HasStructureConstant.unique) _⟩,
    fun M' hM' => bilinear_ext fun p q r => (hM'.1 p q r).unique (hM.2.2 p q r)⟩

/-- Example. The theta functions of `Θ(X)` that stay regular where coefficients of `A_prin` vanish,
the `n` with `n i ≤ 0` there, span a subalgebra of the middle algebra of `X`. -/
theorem x_compactification (W : Set ι) :
    ∃ mul : ({n ∈ thetaX s hd P hP h | ∀ i ∈ W, n i ≤ 0} →₀ k) →ₗ[k]
        ({n ∈ thetaX s hd P hP h | ∀ i ∈ W, n i ≤ 0} →₀ k) →ₗ[k]
        ({n ∈ thetaX s hd P hP h | ∀ i ∈ W, n i ≤ 0} →₀ k),
      IsMiddleProductX s hd hex P hP 𝔇 h mul := by
  obtain ⟨-, M, hM, -⟩ := exists_x (hex := hex) h
  obtain ⟨mul, hmul⟩ := exists_restriction (S := {n ∈ thetaX s hd P hP h | ∀ i ∈ W, n i ≤ 0})
    (C := fun p q r c => 𝔇.HasStructureConstant (Sum.elim d d) (xTropicalPoint s d hd P hP p)
      (xTropicalPoint s d hd P hP q) (xTropicalPoint s d hd P hP r) c) (fun _ hg => hg.1) hM.2.2
  refine ⟨mul, fun g hg => hg.1, fun a b c hc => ?_, hmul⟩
  by_cases hcΘ : c ∈ thetaX s hd P hP h
  · obtain ⟨i, hi, hpos⟩ : ∃ i ∈ W, 0 < c i := by
      by_contra! hcon
      exact hc ⟨hcΘ, hcon⟩
    exact constant_eq_zero_of_neg h (principalCoefficientMatrix_inr_nonneg _ d i)
      (Int.neg_nonneg.2 (a.2.2 i hi)) (Int.neg_nonneg.2 (b.2.2 i hi)) (Int.neg_neg_of_pos hpos)
  · exact hM.2.1 ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ c hcΘ

end WeightZero

section Built

/-- Example. A seed without exchangeable indices has the diagram without walls, and the middle
algebra of its `A_prin` is that of the Laurent monomials of `M° ⊕ N`. -/
theorem laurent_built (n : ℕ) (d : Fin n → ℕ+) :
    ∃ (𝔇 : ScatteringDiagram (principalCoefficientMatrix
        (0 : Matrix (Fin n) (∅ : Finset (Fin n)) ℤ) d) ℚ)
      (h : 𝔇.IsClusterDiagram (Sum.elim d d)),
      𝔇.walls = ∅ ∧ chamberPoints ∅ = thetaPrin h ∧
        𝔇.IsMiddleProductPrin h (monomialProduct ∅ ℚ) := by
  have hnone : ∀ j : ((∅ : Finset (Fin n)).map Function.Embedding.inl :
      Finset (Fin n ⊕ Fin n)), False := fun j => by simpa using j.2
  set 𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (0 : Matrix (Fin n) (∅ : Finset (Fin n)) ℤ) d) ℚ :=
    ⟨∅, fun N => Set.finite_empty.subset fun W hW => hW.1⟩
  have h : 𝔇.IsClusterDiagram (Sum.elim d d) :=
    ⟨fun i j => (hnone j).elim, ClassicalConsistentSanity.isConsistent_of_walls_eq_empty 𝔇 rfl _,
      fun j => (hnone j).elim, fun W hW => absurd hW (Set.notMem_empty W)⟩
  exact ⟨𝔇, h, rfl, Set.Subset.antisymm chamberPoints_subset fun _ _ i hi =>
    absurd hi (Finset.notMem_empty i), prin_chamber⟩

end Built

section RankOne

open MiddleAlgebraSanity in
/-- Value. In type `A₁` without frozen indices, over the built diagram of the initial wall, the
translations `0` and `1` have the summand `1` each and the others have `0`. -/
theorem rank_one_summand (n : Fin 1 → ℤ) :
    principalA1.HasStructureConstant (Sum.elim 1 1)
      (dualBasisPoint (Sum.elim 1 1) (Sum.elim (fun _ : Fin 1 => -1) (0 : Fin 1 → ℤ)))
      (dualBasisPoint (Sum.elim 1 1) (Sum.elim (fun _ : Fin 1 => 1) (0 : Fin 1 → ℤ)))
      (dualBasisPoint (Sum.elim 1 1) (Sum.elim (0 : Fin 1 → ℤ) n))
      ((Finsupp.single 0 1 + Finsupp.single (fun _ => 1) 1 : (Fin 1 → ℤ) →₀ ℚ) n) := by
  classical
  set B := principalCoefficientMatrix (0 : Matrix (Fin 1) (Finset.univ : Finset (Fin 1)) ℤ)
    (1 : Fin 1 → ℕ+) with hBdef
  set dd : Fin 1 ⊕ Fin 1 → ℕ+ := Sum.elim 1 1 with hdd
  have h := principalA1_isClusterDiagram
  have hD : multiplierLcm dd = 1 := by decide
  have hdual : ∀ g : Fin 1 ⊕ Fin 1 → ℤ, dualBasisPoint dd g = g := fun g => by
    funext x
    rcases x with x | x <;>
      simp [dd, dualBasisPoint, show multiplierLcm (1 : Fin 1 ⊕ Fin 1 → ℕ+) = 1 by decide]
  set i₀ : ((Finset.univ : Finset (Fin 1)).map Function.Embedding.inl :
      Finset (Fin 1 ⊕ Fin 1)) := ⟨Sum.inl 0, by simp⟩ with hi₀
  have hidx : ∀ i : ((Finset.univ : Finset (Fin 1)).map Function.Embedding.inl :
      Finset (Fin 1 ⊕ Fin 1)), i = i₀ := fun i => by
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 i.2
    exact Subtype.ext (by rw [← ha, Fin.fin_one_eq_zero a]; rfl)
  have hnormal : principalA1Wall.normal = Finsupp.single i₀ 1 := rfl
  have hexp : ∀ ν, wallExponent B ν =
      Sum.elim (0 : Fin 1 → ℤ) (fun _ => (ν i₀ : ℤ)) := fun ν => by
    funext x
    rw [wallExponent, Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀
      (fun j _ hj => absurd (hidx j) hj) fun hh => absurd (Finset.mem_univ _) hh]
    rcases x with x | x <;> obtain rfl := Fin.fin_one_eq_zero x <;>
      simp [B, hi₀, principalCoefficientMatrix,
        show multiplierLcm (1 : Fin 1 → ℕ+) = 1 by decide]
  have hsing : principalA1.singularLocus = ∅ := by
    have hdim := principalA1Wall.support_dim
    have hfr : intrinsicFrontier ℝ principalA1Wall.support = ∅ := by
      rw [show principalA1Wall.support = {x : Fin 1 ⊕ Fin 1 → ℝ |
          (Int.cast ∘ wallNormal principalA1Wall.normal : Fin 1 ⊕ Fin 1 → ℝ) ⬝ᵥ x = 0 ∧
            ∀ a ∈ (∅ : Finset (Fin 1 ⊕ Fin 1 → ℝ)), 0 ≤ a ⬝ᵥ x} by
          ext x
          simp [principalA1Wall, WallSanity.mkWall, wallHyperplane, intPairing],
        intrinsicFrontier_polyhedralCone _ ∅ (p := 0) (by simp) (by simp)]
      simp
    ext x
    simp only [ScatteringDiagram.singularLocus, principalA1, DiagramSanity.ofFinite, Set.mem_union,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, hfr,
      Set.mem_empty_iff_false, false_or, Set.inter_self, iff_false]
    rintro ⟨-, h'⟩
    rw [Set.inter_self] at h'
    omega
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber
    ((Finset.univ : Finset (Fin 1)).map Function.Embedding.inl : Finset (Fin 1 ⊕ Fin 1))
  have hg := IsGenericOn.of_linearIndependent hli
  have hpos : ∀ i ∈ ((Finset.univ : Finset (Fin 1)).map Function.Embedding.inl :
      Finset (Fin 1 ⊕ Fin 1)), 0 < Q i := fun i hi => pos_of_mem_interior_positiveChamber hQ hli hi
  have hinj : Function.Injective (wallExponent B) := wallExponent_principal_injective _ _
  have hm : ∀ g : Fin 1 ⊕ Fin 1 → ℤ, IsMultiplierExponent dd g := fun g i => by simp [hD]
  set P : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim (fun _ => -1) 0 with hPdef
  set R : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim (fun _ => 1) 0 with hRdef
  have hmem : ∀ i ∈ ((Finset.univ : Finset (Fin 1)).map Function.Embedding.inl :
      Finset (Fin 1 ⊕ Fin 1)), i = Sum.inl 0 := fun i hi => congrArg Subtype.val (hidx ⟨i, hi⟩)
  have hdeg : ∀ ν : ((Finset.univ : Finset (Fin 1)).map Function.Embedding.inl :
      Finset (Fin 1 ⊕ Fin 1)) →₀ ℕ, ν = Finsupp.single i₀ (ν i₀) := fun ν =>
    Finsupp.ext fun i => by rw [hidx i, Finsupp.single_eq_same]
  have hcoeff : ∀ ν, (principalA1.rescale dd).productCoeff P R ν =
      ((1).choose (ν i₀) : ℚ) := fun ν => by
    rw [h.productCoeff_eq_lineSum hg hpos (fun i hi => by simp [hmem i hi, R])
      (fun a i hi => by simp [hmem i hi, P, R, hBdef ▸ hexp a]),
      ← quantumTheta_eq_lineSum hinj hg (fun e => by simpa [P] using congrFun e (Sum.inl 0)),
      ← multiplierTheta_eq_quantumTheta_rescale h.1 (hm _)]
    have hν : wallExponent B ν = (ν i₀) • wallExponent B principalA1Wall.normal := by
      rw [hnormal, ← wallExponent_nsmul, Finsupp.smul_single_one, ← hdeg]
    have hheight : wallHeight principalA1Wall.normal P = -1 := by
      rw [hnormal]
      exact wallHeight_single i₀ P
    have hh : dualNormalPairing dd principalA1Wall.normal P = -1 := by
      have hc : normalMultiplier dd principalA1Wall.normal = 1 := by
        refine Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => ?_)
        rw [hidx i]
        simp [dd, hi₀]
      simp [dualNormalPairing, hD, hc, hheight]
    have hwall : 0 < intPairing (wallNormal principalA1Wall.normal) Q := by
      rw [hnormal, intPairing_wallNormal_single]
      exact hpos _ i₀.2
    rw [hν, multiplierTheta_singleWall (𝔇 := principalA1) (W := principalA1Wall) rfl rfl
      (by simp [principalA1Wall, WallSanity.mkWall]) hsing h.1 (hm _) (by rw [hheight]; norm_num)
      hwall, hh]
    rfl
  rw [hdual, hdual, hdual, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hn : 0 ≤ n 0
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hn
    have hr : (Sum.elim 0 n : Fin 1 ⊕ Fin 1 → ℤ) =
        P + R + wallExponent B (Finsupp.single i₀ j) := by
      rw [hexp, Finsupp.single_eq_same]
      funext x
      rcases x with x | x <;> obtain rfl := Fin.fin_one_eq_zero x <;> simp [P, R, hj]
    have hc := h.hasStructureConstant_productCoeff hinj (hm P) (hm R) (Finsupp.single i₀ j)
    rw [hcoeff, Finsupp.single_eq_same] at hc
    rw [hr]
    suffices e : ((if (0 : Fin 1 → ℤ) = n then 1 else 0) +
        if (fun _ => 1) = n then 1 else 0 : ℚ) = ((1).choose j : ℚ) by
      rw [e]
      exact hc
    have hn' : ∀ c : ℤ, ((fun _ => c : Fin 1 → ℤ) = n) ↔ (j : ℤ) = c := fun c =>
      ⟨fun e => by rw [← hj, ← e], fun e => funext fun x => by rw [Fin.fin_one_eq_zero x, hj, e]⟩
    simp only [show (0 : Fin 1 → ℤ) = fun _ => (0 : ℤ) from rfl, hn']
    match j with
    | 0 => simp
    | 1 => simp
    | j + 2 => rw [Nat.choose_eq_zero_of_lt (by omega), if_neg (by omega), if_neg (by omega)]; simp
  · rw [if_neg (fun e => hn (by simp [← e])), if_neg (fun e => hn (by simp [← e])), add_zero]
    refine h.hasStructureConstant_zero (hm P) (hm R) fun ν e => hn ?_
    have e' := congrFun e (Sum.inr 0)
    simp [P, R, hBdef ▸ hexp ν] at e'
    omega

open MiddleAlgebraSanity in
/-- Value. In type `A₁` the structure constant of `A_t` at `-1`, `1`, `0` is `1 + t`, the exchange
relation of the fibre over `t`, and that of `A` is `2`. -/
theorem rank_one_constant :
    (∀ τ : Fin 1 → ℚˣ, principalA1.HasAStructureConstant principalA1_isClusterDiagram
      (fun _ : Fin 1 => -1) (fun _ => 1) 0 (1 + τ 0) (FurtherTheory.torusPoint τ)) ∧
    principalA1.HasAStructureConstant principalA1_isClusterDiagram
      (fun _ : Fin 1 => -1) (fun _ => 1) 0 2 := by
  have key : ∀ t : Representation ℚ (Multiplicative (Fin 1 → ℤ)) ℚ,
      principalA1.HasAStructureConstant principalA1_isClusterDiagram
        (fun _ : Fin 1 => -1) (fun _ => 1) 0 (1 + t (.ofAdd fun _ => 1) 1) t := fun t => by
    refine (FurtherTheory.MiddleProduct.hasAStructureConstant_iff_sum_lifts _ t 0 _ _ _ _).2
      ⟨_, rank_one_summand, ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _),
      Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp
  refine ⟨fun τ => ?_, ?_⟩
  · simpa [FurtherTheory.torusPoint_apply] using key (FurtherTheory.torusPoint τ)
  · have h := key 1
    norm_num at h
    exact h

open MiddleAlgebraSanity in
/-- Value. In every product of `mid(A)` of type `A₁` the coefficient of `ϑ_0` in `ϑ_(-1) * ϑ_1` is
`2`, not the number of translations or the summand at one of them. -/
theorem rank_one_product {Θ : Set (Fin 1 → ℤ)} {mul : (Θ →₀ ℚ) →ₗ[ℚ] (Θ →₀ ℚ) →ₗ[ℚ] (Θ →₀ ℚ)}
    (hmul : principalA1.IsMiddleProductA principalA1_isClusterDiagram mul) (p q o : Θ)
    (hp : p.1 = fun _ => -1) (hq : q.1 = fun _ => 1) (ho : o.1 = 0) :
    mul (Finsupp.single p 1) (Finsupp.single q 1) o = 2 := by
  have h := hmul.2.2 p q o
  rw [hp, hq, ho] at h
  exact hasAStructureConstant_unique h rank_one_constant.2

end RankOne

section ExchangeRelation

/-- Example. The seed has a cluster diagram. -/
theorem exists_pairDiagram :
    ∃ 𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ,
      𝔇.IsClusterDiagram frozenPairMultipliers :=
  exists_frozenPairDataDiagram

variable {𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ}
  (h : 𝔇.IsClusterDiagram frozenPairMultipliers)

include h

omit h in
/-- The exponent of degree `0` of the exchange relation. -/
theorem frozenPair_sum_zero (s t : Fin 2 → ℤ) :
    (Sum.elim ![0, ((0 : ℕ) : ℤ)] (s + t + ![((0 : ℕ) : ℤ), 0]) : Fin 2 ⊕ Fin 2 → ℤ) =
      Sum.elim ![0, 0] (s + t) := by
  funext x
  rcases x with x | x <;> fin_cases x <;> simp [Matrix.vecHead, Matrix.vecTail]

/-- Exponents with non-negative exchangeable coordinate are in `Θ`. -/
theorem mem_thetaIndexSet_of_nonneg {g : Fin 2 ⊕ Fin 2 → ℤ} (hg : 0 ≤ g (Sum.inl 0)) :
    g ∈ 𝔇.thetaIndexSet h := by
  refine ⟨fun i => ?_, fun Q hQ hli => ?_⟩
  · rcases i with i | i <;>
      simp [show multiplierLcm (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) = 1 by decide]
  have hgen := IsGenericOn.of_linearIndependent hli
  rw [h.finite_iff_finite_support_lineSum (wallExponent_principal_injective _ _) hgen
    (dualBasisPoint_frozenPair g ▸ isMultiplierExponent_dualBasisPoint _ g)]
  refine (Set.finite_singleton 0).subset fun ν hν => by_contra fun h0 => hν ?_
  rw [h.lineSum_of_pos hgen (fun i hi => pos_of_mem_interior_positiveChamber hQ hli hi)
    (fun i hi => ?_), if_neg (show ν ≠ 0 from h0)]
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  obtain rfl := Finset.mem_singleton.1 hj
  exact hg

/-- Value. The constants of the exchange relation: `1` at the two exponents and `0` elsewhere. -/
theorem pair_constant (s t : Fin 2 → ℤ) :
    (∀ j : ℕ, j ≤ 1 → 𝔇.HasStructureConstant frozenPairMultipliers (Sum.elim ![-1, 0] s)
      (Sum.elim ![1, 0] t) (Sum.elim ![0, (j : ℤ)] (s + t + ![(j : ℤ), 0])) 1) ∧
    ∀ r : Fin 2 ⊕ Fin 2 → ℤ, r ≠ Sum.elim ![0, 0] (s + t) →
      r ≠ Sum.elim ![0, 1] (s + t + ![1, 0]) →
      𝔇.HasStructureConstant frozenPairMultipliers (Sum.elim ![-1, 0] s) (Sum.elim ![1,
          0] t) r 0 := by
  refine ⟨fun j hj => ?_, fun r h0 h1 => ?_⟩
  · have := h.frozenPair_exchange frozenPairForm_block s t j
    interval_cases j <;> simpa using this
  by_cases hr : ∃ j : ℕ, r = Sum.elim ![0, (j : ℤ)] (s + t + ![(j : ℤ), 0])
  · obtain ⟨_ | _ | j, rfl⟩ := hr
    · exact absurd (frozenPair_sum_zero s t) h0
    · exact absurd (by simp) h1
    · have hj := h.frozenPair_exchange frozenPairForm_block
        s t (j + 2)
      rwa [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at hj
  · push Not at hr
    exact h.frozenPair_exchange_zero frozenPairForm_block s t hr

/-- Value. In `mid(A_prin)` of the seed the product of `ϑ_(-1,0;0,0)` and `ϑ_(1,0;0,0)` is
`1 + ϑ_(0,1;1,0)`, the exchange relation, and such a product exists on the whole of `Θ`. -/
theorem prin_exchange :
    ∃ (mul : (frozenPairThetaPrin h →₀ ℚ) →ₗ[ℚ]
        (frozenPairThetaPrin h →₀ ℚ) →ₗ[ℚ] (frozenPairThetaPrin h →₀ ℚ))
      (p q o v : frozenPairThetaPrin h), 𝔇.IsMiddleProductPrin h mul ∧
      p.1 = Sum.elim ![-1, 0] 0 ∧ q.1 = Sum.elim ![1, 0] 0 ∧ o.1 = 0 ∧
      v.1 = Sum.elim ![0, 1] ![1, 0] ∧
      mul (Finsupp.single p 1) (Finsupp.single q 1) = Finsupp.single o 1 + Finsupp.single v 1 := by
  classical
  have hinj := wallExponent_principal_injective frozenPairDataMatrix fun _ => 1
  obtain ⟨h₀, mul, hα, -⟩ := (identitySplit frozenPairDataMatrix (fun _ => 1)
      (fun a j => frozenPairForm a j)
    fun i j => rfl).exists_middleProduct h hinj _
    (exists_mem_interior_positiveChamber _) (frozenPairThetaPrin h) rfl
  have hmem : ∀ g, g ∈ 𝔇.thetaIndexSet h → g ∈ frozenPairThetaPrin h := fun g hg => by
    rwa [frozenPairThetaPrin, Set.mem_ofPred_eq, dualBasisPoint_frozenPair]
  have hp : Sum.elim ![-1, 0] 0 ∈ frozenPairThetaPrin h := hmem _
    (h.frozenPair_mem_thetaIndexSet frozenPairForm_block 0)
  have hnn : ∀ g : Fin 2 ⊕ Fin 2 → ℤ, 0 ≤ g (Sum.inl 0) → g ∈ frozenPairThetaPrin h :=
    fun g hg => hmem g (mem_thetaIndexSet_of_nonneg h hg)
  have hmul : 𝔇.IsMiddleProductPrin h mul := by
    refine ⟨fun g hg => hg, fun p q r hr => ?_, fun p q r => ?_⟩
    · obtain ⟨β, hβ, -, -, hout, -⟩ := hα p q r
      have h1 := hβ 0
      rw [map_zero, add_zero, show β 0 = β.sum fun _ c => c by
        conv_rhs => rw [Finsupp.unique_single β]
        rw [Finsupp.sum_single_index rfl]
        exact congrArg β (Subsingleton.elim _ _), hout hr] at h1
      exact h1
    · obtain ⟨β, hβ, -, hin, -⟩ := hα p q r.1
      have h1 := hβ 0
      rw [map_zero, add_zero, show β 0 = β.sum fun _ c => c by
        conv_rhs => rw [Finsupp.unique_single β]
        rw [Finsupp.sum_single_index rfl]
        exact congrArg β (Subsingleton.elim _ _), hin r.2] at h1
      exact h1
  refine ⟨mul, ⟨_, hp⟩, ⟨Sum.elim ![1, 0] 0, hnn _ (by simp)⟩, ⟨0, hnn 0 le_rfl⟩,
    ⟨Sum.elim ![0, 1] ![1, 0], hnn _ (by simp)⟩, hmul, rfl, rfl, rfl, rfl,
    Finsupp.ext fun r => ?_⟩
  obtain ⟨hone, hzero⟩ := pair_constant h 0 0
  have hc := hmul.2.2 ⟨_, hp⟩ ⟨Sum.elim ![1, 0] 0, hnn _ (by simp)⟩ r
  simp only [dualBasisPoint_frozenPair] at hc
  have e0 : Sum.elim ![0, 0] ((0 : Fin 2 → ℤ) + 0) = 0 := by
    funext x
    rcases x with x | x <;> fin_cases x <;> simp
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]
  by_cases h0 : r.1 = 0
  · rw [h0] at hc ⊢
    rw [if_pos rfl, if_neg fun e => by simpa using congrFun e (Sum.inr 0), add_zero]
    refine hc.unique ?_
    have h00 := hone 0 zero_le_one
    rwa [frozenPair_sum_zero, e0] at h00
  by_cases h1 : r.1 = Sum.elim ![0, 1] ![1, 0]
  · rw [h1] at hc ⊢
    rw [if_pos rfl, if_neg fun e => by simpa using congrFun e (Sum.inr 0), zero_add]
    exact hc.unique (by simpa using hone 1 le_rfl)
  · rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1), add_zero]
    exact hc.unique (hzero _ (by rw [e0]; exact h0) (by simpa using h1))

/-- Value. The structure constants of `A` at `(-1, 0)`, `(1, 0)` are `1` at `0` and at `(0, 1)`,
where the one summand that is not `0` is at the translation `(1, 0)`, and `0` at `(0, 2)`. -/
theorem a_exchange_constants :
    𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] ![0, 0] 1 ∧
      𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] ![0, 1] 1 ∧
      ¬ 𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] ![0, 1] 0 ∧
      ∀ r : Fin 2 → ℤ, r ≠ ![0, 0] → r ≠ ![0, 1] →
        𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] r 0 := by
  classical
  obtain ⟨hone, hzero⟩ := pair_constant h 0 0
  have hsingle : ∀ (j : ℕ) (r : Fin 2 → ℤ), j ≤ 1 → r = ![0, (j : ℤ)] →
      𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] r 1 := by
    intro j r hj hr
    subst hr
    convert hasAStructureConstant_of_summands (h := h)
      (Finsupp.single ![(j : ℤ), 0] (1 : ℚ)) (fun n => ?_) using 1
    · rw [Finsupp.sum_single_index rfl]
    simp only [dualBasisPoint_frozenPair, Finsupp.single_apply]
    by_cases hn : ![(j : ℤ), 0] = n
    · subst hn
      simpa using hone j hj
    · rw [if_neg hn]
      refine hzero _ (fun e => hn ?_) fun e => hn ?_ <;>
        (obtain ⟨e1, e2⟩ := Sum.elim_eq_iff.1 e
         have := congrFun e1 1
         simp at this e2
         simp [this, e2])
  refine ⟨hsingle 0 _ zero_le_one rfl, hsingle 1 _ le_rfl rfl,
    fun h0 => zero_ne_one (α := ℚ) (hasAStructureConstant_unique h0 (hsingle 1 _ le_rfl rfl)),
    fun r h0 h1 => ?_⟩
  convert hasAStructureConstant_of_summands (h := h) (0 : (Fin 2 → ℤ) →₀ ℚ) (fun n => ?_) using 1
  · simp
  simp only [dualBasisPoint_frozenPair]
  exact hzero _ (fun e => h0 (Sum.elim_eq_iff.1 e).1) fun e => h1 (Sum.elim_eq_iff.1 e).1

/-- Value. In `mid(A)` of the seed `ϑ_(-1, 0) * ϑ_(1, 0) = 1 + ϑ_(0, 1)`, the exchange relation
with the coefficients set to `1`. -/
theorem a_exchange :
    ∃ (mul : (frozenPairThetaA h →₀ ℚ) →ₗ[ℚ]
        (frozenPairThetaA h →₀ ℚ) →ₗ[ℚ] (frozenPairThetaA h →₀ ℚ))
      (p q o v : frozenPairThetaA h), 𝔇.IsMiddleProductA h mul ∧
      p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ o.1 = ![0, 0] ∧ v.1 = ![0, 1] ∧
      mul (Finsupp.single p 1) (Finsupp.single q 1) = Finsupp.single o 1 + Finsupp.single v 1 := by
  classical
  have hinj := wallExponent_principal_injective frozenPairDataMatrix fun _ => 1
  obtain ⟨h₀, mul, hα, -⟩ := (translationSplit frozenPairDataMatrix (fun _ => 1)
    fun i j => ⟨frozenPairForm i j, rfl⟩).exists_middleProduct h hinj _
    (exists_mem_interior_positiveChamber _) (frozenPairThetaA h) rfl
  have hmem : ∀ g, Sum.elim g (0 : Fin 2 → ℤ) ∈ 𝔇.thetaIndexSet h → g ∈ frozenPairThetaA h :=
      fun g hg => by
    rwa [frozenPairThetaA, Set.mem_ofPred_eq, dualBasisPoint_frozenPair]
  have hp : ![-1, 0] ∈ frozenPairThetaA h := hmem _
    (h.frozenPair_mem_thetaIndexSet frozenPairForm_block 0)
  have hnn : ∀ g : Fin 2 → ℤ, 0 ≤ g 0 → g ∈ frozenPairThetaA h :=
    fun g hg => hmem g (mem_thetaIndexSet_of_nonneg h hg)
  have hmul : 𝔇.IsMiddleProductA h mul := by
    refine ⟨fun g hg => hg, fun p q r hr => ?_, fun p q r => ?_⟩
    · obtain ⟨β, hβ, -, -, hout, -⟩ := hα p q r
      have := hasAStructureConstant_of_summands (h := h) (p := p.1) (q := q.1) (r := r) β
        fun n => by
          convert hβ n using 1
          all_goals
            funext x
            rcases x with i | i <;> simp [translationSplit, dualBasisHom, dualBasisPoint]
      rwa [hout hr] at this
    · obtain ⟨β, hβ, -, hin, -⟩ := hα p q r.1
      have := hasAStructureConstant_of_summands (h := h) (p := p.1) (q := q.1) (r := r.1) β
        fun n => by
          convert hβ n using 1
          all_goals
            funext x
            rcases x with i | i <;> simp [translationSplit, dualBasisHom, dualBasisPoint]
      rwa [hin r.2] at this
  refine ⟨mul, ⟨_, hp⟩, ⟨![1, 0], hnn _ (by simp)⟩, ⟨![0, 0], hnn _ (by simp)⟩,
    ⟨![0, 1], hnn _ (by simp)⟩, hmul, rfl, rfl, rfl, rfl, Finsupp.ext fun r => ?_⟩
  obtain ⟨h00, h01, -, hzero⟩ := a_exchange_constants h
  have hc := hmul.2.2 ⟨_, hp⟩ ⟨![1, 0], hnn _ (by simp)⟩ r
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]
  by_cases h0 : r.1 = ![0, 0]
  · rw [h0] at hc ⊢
    rw [if_pos rfl, if_neg (by simp), add_zero]
    exact hasAStructureConstant_unique hc h00
  by_cases h1 : r.1 = ![0, 1]
  · rw [h1] at hc ⊢
    rw [if_pos rfl, if_neg (by simp), zero_add]
    exact hasAStructureConstant_unique hc h01
  · rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1), add_zero]
    exact hasAStructureConstant_unique hc (hzero _ h0 h1)

/-- Value. The structure constants of `A_t` at `(-1, 0)`, `(1, 0)` for any section: one summand at
`0` and one at `(0, 1)`, with the values at `t` of the characters by which the lifts differ. -/
theorem a_exchange_torus_constants (t : Representation ℚ (Multiplicative (Fin 2 → ℤ)) ℚ)
    (σ : (Fin 2 → ℤ) → Fin 2 → ℤ) :
    (∀ j : ℕ, j ≤ 1 → 𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] ![0, (j : ℤ)]
      (t (.ofAdd (σ ![-1, 0] + σ ![1, 0] + ![(j : ℤ), 0] - σ ![0, (j : ℤ)])) 1) t σ) ∧
      ∀ r : Fin 2 → ℤ, r ≠ ![0, 0] → r ≠ ![0, 1] →
        𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] r 0 t σ := by
  classical
  obtain ⟨hone, hzero⟩ := pair_constant h (σ ![-1, 0]) (σ ![1, 0])
  refine ⟨fun j hj => ?_, fun r h0 h1 => ?_⟩
  · refine (hasAStructureConstant_iff_sum_lifts h t σ _ _ _ _).2
      ⟨Finsupp.single (σ ![-1, 0] + σ ![1, 0] + ![(j : ℤ), 0]) 1, fun n => ?_,
        Finsupp.sum_single_index (map_zero _)⟩
    simp only [dualBasisPoint_frozenPair, Finsupp.single_apply]
    by_cases hn : σ ![-1, 0] + σ ![1, 0] + ![(j : ℤ), 0] = n
    · subst hn
      simpa using hone j hj
    · rw [if_neg hn]
      refine hzero _ (fun e => hn ?_) fun e => hn ?_
      all_goals
        obtain ⟨e1, e2⟩ := Sum.elim_eq_iff.1 e
        have e3 := congrFun e1 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at e3
        rw [e2, e3]
      funext i
      fin_cases i <;> simp
  · refine (hasAStructureConstant_iff_sum_lifts h t σ _ _ _ _).2 ⟨0, fun n => ?_, by simp⟩
    simp only [dualBasisPoint_frozenPair]
    exact hzero _ (fun e => h0 (Sum.elim_eq_iff.1 e).1) fun e => h1 (Sum.elim_eq_iff.1 e).1

/-- Value. In `mid(A_t)` of the seed, over the point `t = (τ₀, τ₁)` and with the lifts `(m, m)`, the
exchange relation is `ϑ_(-1, 0) * ϑ_(1, 0) = ϑ_(0, 0) + (τ₀ / τ₁) * ϑ_(0, 1)`. -/
theorem a_exchange_torus (τ : Fin 2 → ℚˣ) :
    ∃ (mul : (frozenPairThetaA h →₀ ℚ) →ₗ[ℚ]
        (frozenPairThetaA h →₀ ℚ) →ₗ[ℚ] (frozenPairThetaA h →₀ ℚ))
      (p q o v : frozenPairThetaA h),
      𝔇.IsMiddleProductA h mul (FurtherTheory.torusPoint τ) id ∧
      p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ o.1 = ![0, 0] ∧ v.1 = ![0, 1] ∧
      mul (Finsupp.single p 1) (Finsupp.single q 1) =
        Finsupp.single o 1 + Finsupp.single v ((τ 0 : ℚ) / τ 1) := by
  classical
  set t := FurtherTheory.torusPoint τ
  obtain ⟨M, hM, -⟩ := exists_a_torus h t id
  obtain ⟨mul, hmul⟩ := exists_restriction (S := frozenPairThetaA h) (T := thetaA h)
    (C := fun p q r c => 𝔇.HasAStructureConstant h p q r c t id)
    (fun g hg => (thetaA_eq_image g).2 hg) hM.2.2
  have hmem : ∀ g, Sum.elim g (0 : Fin 2 → ℤ) ∈ 𝔇.thetaIndexSet h → g ∈ frozenPairThetaA h :=
      fun g hg => by
    rwa [frozenPairThetaA, Set.mem_ofPred_eq, dualBasisPoint_frozenPair]
  have hp : ![-1, 0] ∈ frozenPairThetaA h := hmem _
    (h.frozenPair_mem_thetaIndexSet frozenPairForm_block 0)
  have hnn : ∀ g : Fin 2 → ℤ, 0 ≤ g 0 → g ∈ frozenPairThetaA h :=
    fun g hg => hmem g (mem_thetaIndexSet_of_nonneg h hg)
  refine ⟨mul, ⟨_, hp⟩, ⟨![1, 0], hnn _ (by simp)⟩, ⟨![0, 0], hnn _ (by simp)⟩,
    ⟨![0, 1], hnn _ (by simp)⟩, ⟨fun g hg => hg, fun p q r hr => ?_, hmul⟩, rfl, rfl, rfl, rfl,
    Finsupp.ext fun r => ?_⟩
  · exact hM.2.1 ⟨p.1, (thetaA_eq_image p.1).2 p.2⟩ ⟨q.1, (thetaA_eq_image q.1).2 q.2⟩ r
      fun hr' => hr ((thetaA_eq_image r).1 hr')
  obtain ⟨hone, hzero⟩ := a_exchange_torus_constants h t id
  have hc := hmul ⟨_, hp⟩ ⟨![1, 0], hnn _ (by simp)⟩ r
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]
  by_cases h0 : r.1 = ![0, 0]
  · rw [h0] at hc ⊢
    rw [if_pos rfl, if_neg (by simp), add_zero]
    refine hasAStructureConstant_unique hc ?_
    simpa [t, FurtherTheory.torusPoint_apply] using hone 0 zero_le_one
  by_cases h1 : r.1 = ![0, 1]
  · rw [h1] at hc ⊢
    rw [if_pos rfl, if_neg (by simp), zero_add]
    refine hasAStructureConstant_unique hc ?_
    simpa [t, -ofAdd_sub, FurtherTheory.torusPoint_apply, div_eq_mul_inv] using hone 1 le_rfl
  · rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1), add_zero]
    exact hasAStructureConstant_unique hc (hzero _ h0 h1)

/-- Value. In `mid(X)` of the seed `ϑ_(0, -1) * ϑ_(0, 1) = 1 + ϑ_(-1, 0)`: the exchange relation
of the exponents `(-1, 0; 0, 1)` and `(1, 0; 0, -1)` of weight `0`. -/
theorem x_exchange :
    ∃ (mul : (frozenPairThetaX h →₀ ℚ) →ₗ[ℚ]
        (frozenPairThetaX h →₀ ℚ) →ₗ[ℚ] (frozenPairThetaX h →₀ ℚ))
      (a b o v : frozenPairThetaX h),
      IsMiddleProductX frozenPairSeed frozenPairSeed_d frozenPairSeed_ex frozenPairForm
        frozenPairSeed_form 𝔇 h mul ∧
      a.1 = ![0, -1] ∧ b.1 = ![0, 1] ∧ o.1 = ![0, 0] ∧ v.1 = ![-1, 0] ∧
      mul (Finsupp.single a 1) (Finsupp.single b 1) = Finsupp.single o 1 + Finsupp.single v 1 := by
  classical
  have hinj := wallExponent_principal_injective frozenPairDataMatrix fun _ => 1
  obtain ⟨h₀, mul, hα, -⟩ := (weightZeroSplit frozenPairDataMatrix (fun _ => 1) frozenPairForm
    fun i j => rfl).exists_middleProduct h hinj _
    (exists_mem_interior_positiveChamber _) (frozenPairThetaX h) rfl
  have hnn : ∀ a b : ℤ, 0 ≤ b → ![a, b] ∈ frozenPairThetaX h := fun a b hb => by
    rw [frozenPairThetaX, Set.mem_ofPred_eq, frozenPair_xTropicalPoint]
    exact mem_thetaIndexSet_of_nonneg h (by simpa using hb)
  have hp : ![0, -1] ∈ frozenPairThetaX h := by
    rw [frozenPairThetaX, Set.mem_ofPred_eq, frozenPair_xTropicalPoint]
    simpa using h.frozenPair_mem_thetaIndexSet frozenPairForm_block
      ![0, 1]
  have hmul : IsMiddleProductX frozenPairSeed frozenPairSeed_d frozenPairSeed_ex frozenPairForm
      frozenPairSeed_form 𝔇 h mul := by
    refine ⟨fun g hg => hg, fun a b c hc => ?_, fun a b c => ?_⟩
    · obtain ⟨β, hβ, -, -, hout, -⟩ := hα a b c
      have h1 := hβ 0
      rw [map_zero, add_zero, show β 0 = β.sum fun _ c => c by
        conv_rhs => rw [Finsupp.unique_single β]
        rw [Finsupp.sum_single_index rfl]
        exact congrArg β (Subsingleton.elim _ _), hout hc] at h1
      exact h1
    · obtain ⟨β, hβ, -, hin, -⟩ := hα a b c.1
      have h1 := hβ 0
      rw [map_zero, add_zero, show β 0 = β.sum fun _ c => c by
        conv_rhs => rw [Finsupp.unique_single β]
        rw [Finsupp.sum_single_index rfl]
        exact congrArg β (Subsingleton.elim _ _), hin c.2] at h1
      exact h1
  refine ⟨mul, ⟨_, hp⟩, ⟨![0, 1], hnn 0 1 zero_le_one⟩, ⟨![0, 0], hnn 0 0 le_rfl⟩,
    ⟨![-1, 0], hnn (-1) 0 le_rfl⟩, hmul, rfl, rfl, rfl, rfl, Finsupp.ext fun r => ?_⟩
  obtain ⟨hone, hzero⟩ := pair_constant h ![0, 1] ![0, -1]
  have hc := hmul.2.2 ⟨_, hp⟩ ⟨![0, 1], hnn 0 1 zero_le_one⟩ r
  obtain ⟨a, b, hr⟩ : ∃ a b : ℤ, r.1 = ![a, b] :=
    ⟨r.1 0, r.1 1, funext fun i => by fin_cases i <;> rfl⟩
  simp only [hr, frozenPair_xTropicalPoint] at hc
  simp only [neg_neg, neg_zero] at hc
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff, hr]
  by_cases hab : b = 0 ∧ (a = 0 ∨ a = -1)
  · obtain ⟨rfl, rfl | rfl⟩ := hab
    · rw [if_pos rfl, if_neg (by simp), add_zero]
      exact hc.unique (by simpa using hone 0 zero_le_one)
    · rw [if_pos rfl, if_neg (by simp), zero_add]
      exact hc.unique (by simpa using hone 1 le_rfl)
  · rw [if_neg fun e => hab ?_, if_neg fun e => hab ?_, add_zero]
    · refine hc.unique (hzero _ (fun e => hab ?_) fun e => hab ?_)
      · have e0 := congrFun e (Sum.inl 0)
        have e1 := congrFun e (Sum.inl 1)
        simp at e0 e1
        exact ⟨e0, Or.inl e1⟩
      · have e0 := congrFun e (Sum.inl 0)
        have e1 := congrFun e (Sum.inl 1)
        simp at e0 e1
        exact ⟨e0, Or.inr (by omega)⟩
    · have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp at e0 e1
      exact ⟨e1.symm, Or.inr e0.symm⟩
    · have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp at e0 e1
      exact ⟨e1.symm, Or.inl e0.symm⟩

/-- Non-example. The exponents of the positive chamber, which carry a product, are a proper part
of `Θ` here, which also has `(-1, 0; 0, 0)`: their product is not the whole of `mid(A_prin)`. -/
theorem chamber_ne_theta : chamberPoints ({0} : Finset (Fin 2)) ≠ thetaPrin h := fun e => by
  have hm : (Sum.elim ![-1, 0] 0 : Fin 2 ⊕ Fin 2 → ℤ) ∈ chamberPoints {0} := by
    rw [e, thetaPrin, Set.mem_ofPred_eq, dualBasisPoint_frozenPair]
    exact h.frozenPair_mem_thetaIndexSet frozenPairForm_block 0
  simpa using hm 0 (Finset.mem_singleton_self 0)

omit h in
/-- Example. The diagram of the seed is built: it has the one wall with the function
`1 + z ^ (0, 1; 1, 0)`, and over it the exchange relation holds in `mid(A)` and its constants are
those of the exchange relation. -/
theorem exchange_built :
    ∃ (𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ)
      (h : 𝔇.IsClusterDiagram frozenPairMultipliers),
      (∃ W, 𝔇.walls = {W} ∧ W.series = 1 + PowerSeries.X ∧
        wallExponent (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) W.normal =
          Sum.elim ![0, 1] ![1, 0]) ∧
      𝔇.HasAStructureConstant h ![-1, 0] ![1, 0] ![0, 1] 1 ∧
      ∃ (mul : (frozenPairThetaA h →₀ ℚ) →ₗ[ℚ]
          (frozenPairThetaA h →₀ ℚ) →ₗ[ℚ] (frozenPairThetaA h →₀ ℚ))
        (p q o v : frozenPairThetaA h), 𝔇.IsMiddleProductA h mul ∧
        p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ o.1 = ![0, 0] ∧ v.1 = ![0, 1] ∧
        mul (Finsupp.single p 1) (Finsupp.single q 1) =
          Finsupp.single o 1 + Finsupp.single v 1 := by
  obtain ⟨𝔇, h, hwall⟩ : ∃ (𝔇 : ScatteringDiagram
      (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ)
      (_ : 𝔇.IsClusterDiagram frozenPairMultipliers),
      ∃ W, 𝔇.walls = {W} ∧ W.series = 1 + PowerSeries.X ∧
        wallExponent (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) W.normal =
          Sum.elim ![0, 1] ![1, 0] := by
    rw [show frozenPairDataMatrix = frozenPairBlock from frozenPairForm_block,
      show frozenPairMultipliers = fun _ => 1 from funext fun x => by cases x <;> rfl]
    refine ⟨frozenPairDiagram, frozenPairDiagram_isCluster, frozenPairWall, rfl, rfl, ?_⟩
    refine (wallExponent_frozenPair _).trans ?_
    rw [frozenPairWall_normal, Finsupp.single_eq_same, one_smul]
  exact ⟨𝔇, h, hwall, (a_exchange_constants h).2.1, a_exchange h⟩

omit h in
/-- Example. The same, written out: the seed has the exchangeable index `0`, the frozen index `1`,
the multipliers `1` and `ε 0 1 = 1`, its map `p*` has the matrix `(0, -1; 1, 0)`, and its diagram is
built.  Each of the three middle algebras exists on the whole of its set `Θ`, and the exchange
relation holds in it. -/
theorem exchange_algebras :
    ∃ (s : CoordinateSeed (Fin 2)) (hd : ∀ i, s.d i = ((1 : ℕ+) : ℕ))
      (hex : ∀ i, i ∈ ({0} : Finset (Fin 2)) ↔ i ∉ s.frozen)
      (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen →
        ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) = s.ε j i)
      (𝔇 : ScatteringDiagram (principalCoefficientMatrix
        (Matrix.of fun i (j : ({0} : Finset (Fin 2))) => dualBasisPoint (fun _ => 1)
          (fun a => (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) a j) i) fun _ => 1) ℚ)
      (h : 𝔇.IsClusterDiagram (Sum.elim (fun _ => 1) fun _ => 1)), s.ε 0 1 = 1 ∧
      (∃ mul : (thetaPrin h →₀ ℚ) →ₗ[ℚ] (thetaPrin h →₀ ℚ) →ₗ[ℚ] (thetaPrin h →₀ ℚ),
        𝔇.IsMiddleProductPrin h mul ∧ ∃ p q o v : thetaPrin h,
          p.1 = Sum.elim ![-1, 0] 0 ∧ q.1 = Sum.elim ![1, 0] 0 ∧ o.1 = 0 ∧
          v.1 = Sum.elim ![0, 1] ![1, 0] ∧
          mul (Finsupp.single p 1) (Finsupp.single q 1) =
            Finsupp.single o 1 + Finsupp.single v 1) ∧
      (∃ mul : (thetaA h →₀ ℚ) →ₗ[ℚ] (thetaA h →₀ ℚ) →ₗ[ℚ] (thetaA h →₀ ℚ),
        𝔇.IsMiddleProductA h mul ∧ ∃ p q o v : thetaA h,
          p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ o.1 = ![0, 0] ∧ v.1 = ![0, 1] ∧
          mul (Finsupp.single p 1) (Finsupp.single q 1) =
            Finsupp.single o 1 + Finsupp.single v 1) ∧
      ∃ mul : (thetaX s hd _ hP h →₀ ℚ) →ₗ[ℚ] (thetaX s hd _ hP h →₀ ℚ) →ₗ[ℚ]
          (thetaX s hd _ hP h →₀ ℚ),
        IsMiddleProductX s hd hex _ hP 𝔇 h mul ∧ ∃ a b o v : thetaX s hd _ hP h,
          a.1 = ![0, -1] ∧ b.1 = ![0, 1] ∧ o.1 = ![0, 0] ∧ v.1 = ![-1, 0] ∧
          mul (Finsupp.single a 1) (Finsupp.single b 1) =
            Finsupp.single o 1 + Finsupp.single v 1 := by
  obtain ⟨𝔇, h, -⟩ := exchange_built
  refine ⟨frozenPairSeed, frozenPairSeed_d, frozenPairSeed_ex, frozenPairSeed_form, 𝔇, h,
    by simp [frozenPairSeed], ?_, ?_, ?_⟩
  · obtain ⟨mul, p, q, o, v, hmul, hv⟩ := prin_exchange h
    exact ⟨mul, hmul, p, q, o, v, hv⟩
  · have hA : ∃ mul : (thetaA h →₀ ℚ) →ₗ[ℚ] (thetaA h →₀ ℚ) →ₗ[ℚ] (thetaA h →₀ ℚ),
        𝔇.IsMiddleProductA h mul ∧ ∃ p q o v : thetaA h,
          p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ o.1 = ![0, 0] ∧ v.1 = ![0, 1] ∧
          mul (Finsupp.single p 1) (Finsupp.single q 1) =
            Finsupp.single o 1 + Finsupp.single v 1 := by
      obtain ⟨mul, p, q, o, v, hmul, hv⟩ := a_exchange h
      rw [show thetaA h = frozenPairThetaA h from Set.ext thetaA_eq_image]
      exact ⟨mul, hmul, p, q, o, v, hv⟩
    exact hA
  · obtain ⟨mul, a, b, o, v, hmul, hv⟩ := x_exchange h
    exact ⟨mul, hmul, a, b, o, v, hv⟩

end ExchangeRelation

end Cluster.MiddleProductSanity

end
