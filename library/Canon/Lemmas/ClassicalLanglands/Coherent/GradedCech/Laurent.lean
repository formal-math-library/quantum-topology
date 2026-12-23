import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Laurent exponents for graded Čech complexes

A free graded module of finite rank over `B[z_k : k ∈ ι]`, localised at the variables of a finite
set `S`, has in degree `m` a basis indexed by a generator and a Laurent exponent of total degree
`m` that is non-negative outside `S`. All of these modules lie inside `(J × (ι → ℤ)) →₀ B`, and a
homogeneous map between free modules is the linear extension of its values on the generators.

## Main definitions

* `GradedCech.terms d S m`: degree `m` of the localisation at `S` of the free graded module with
  generators in degrees `d`.
* `GradedCech.map g`: the equivariant map sending the generators to `g`.

## Main results

* `GradedCech.exists_generators`: over a Noetherian ring, a homogeneous submodule of a finite free
  graded module is the image of a finite free graded module.
* `GradedCech.map_exact`: a presentation stays exact after localisation.
-/

noncomputable section

open Finset

namespace GradedCech

variable {B : Type*} [CommRing B] {ι : Type*} {J J' J'' : Type*}

/-- The translation of Laurent exponents by `u`. -/
def shift (u : ι → ℤ) : ((J × (ι → ℤ)) →₀ B) →ₗ[B] (J × (ι → ℤ)) →₀ B :=
  Finsupp.lmapDomain B B fun p ↦ (p.1, p.2 + u)

@[simp]
theorem shift_single (u : ι → ℤ) (p : J × (ι → ℤ)) (b : B) :
    shift u (Finsupp.single p b) = Finsupp.single (p.1, p.2 + u) b :=
  Finsupp.mapDomain_single

@[simp]
theorem shift_shift (u v : ι → ℤ) (x : (J × (ι → ℤ)) →₀ B) :
    shift v (shift u x) = shift (u + v) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p b => simp [add_assoc]

@[simp]
theorem shift_zero (x : (J × (ι → ℤ)) →₀ B) : shift 0 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p b => simp

/-- The equivariant linear map sending the generator `j` to `g j`. -/
def map (g : J' → (J × (ι → ℤ)) →₀ B) : ((J' × (ι → ℤ)) →₀ B) →ₗ[B] (J × (ι → ℤ)) →₀ B :=
  Finsupp.linearCombination B fun p ↦ shift p.2 (g p.1)

@[simp]
theorem map_single (g : J' → (J × (ι → ℤ)) →₀ B) (p : J' × (ι → ℤ)) (b : B) :
    map g (Finsupp.single p b) = b • shift p.2 (g p.1) :=
  Finsupp.linearCombination_single ..

/-- Equivariant maps commute with translations of exponents. -/
theorem map_shift (g : J' → (J × (ι → ℤ)) →₀ B) (u : ι → ℤ) (x : (J' × (ι → ℤ)) →₀ B) :
    map g (shift u x) = shift u (map g x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p b => simp

variable [Fintype ι]

/-- The exponents of degree `m` allowed after inverting the variables of `S`. -/
def exponents (d : J → ℤ) (S : Finset ι) (m : ℤ) : Set (J × (ι → ℤ)) :=
  {p | d p.1 + ∑ k, p.2 k = m ∧ ∀ k ∉ S, 0 ≤ p.2 k}

variable (B) in
/-- Degree `m` of the localisation at `S` of the free graded module with generators in
degrees `d`. -/
def terms (d : J → ℤ) (S : Finset ι) (m : ℤ) : Submodule B ((J × (ι → ℤ)) →₀ B) :=
  Finsupp.supported B B (exponents d S m)

theorem exponents_mono (d : J → ℤ) {S T : Finset ι} (h : S ⊆ T) (m : ℤ) :
    exponents d S m ⊆ exponents d T m :=
  fun _ hp ↦ ⟨hp.1, fun k hk ↦ hp.2 k fun hkS ↦ hk (h hkS)⟩

/-- Inverting more variables gives more terms. -/
theorem terms_mono (d : J → ℤ) {S T : Finset ι} (h : S ⊆ T) (m : ℤ) :
    terms B d S m ≤ terms B d T m :=
  Finsupp.supported_mono (exponents_mono d h m)

theorem mem_terms_iff {d : J → ℤ} {S : Finset ι} {m : ℤ} {x : (J × (ι → ℤ)) →₀ B} :
    x ∈ terms B d S m ↔ ∀ p ∈ x.support, p ∈ exponents d S m :=
  Finsupp.mem_supported _ _

theorem single_mem_terms {d : J → ℤ} {S : Finset ι} {m : ℤ} {p : J × (ι → ℤ)}
    (h : p ∈ exponents d S m) (b : B) : Finsupp.single p b ∈ terms B d S m :=
  Finsupp.single_mem_supported B b h

theorem terms_induction {d : J → ℤ} {S : Finset ι} {m : ℤ}
    {motive : ((J × (ι → ℤ)) →₀ B) → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (single : ∀ p ∈ exponents d S m, ∀ b, motive (Finsupp.single p b))
    {x : (J × (ι → ℤ)) →₀ B} (hx : x ∈ terms B d S m) : motive x := by
  classical
  rw [← x.sum_single]
  exact Finset.sum_induction _ motive add zero fun p hp ↦ single p (mem_terms_iff.1 hx p hp) _

/-- A translation by an exponent that is non-negative outside `T`. -/
theorem shift_mem_terms {d : J → ℤ} {S T : Finset ι} {m m' : ℤ} (hST : S ⊆ T) {u : ι → ℤ}
    (hu : ∀ k ∉ T, 0 ≤ u k) (hm : m + ∑ k, u k = m') {x : (J × (ι → ℤ)) →₀ B}
    (hx : x ∈ terms B d S m) : shift u x ∈ terms B d T m' := by
  refine terms_induction (motive := fun x ↦ shift u x ∈ terms B d T m') (by simp)
    (fun x y hx hy ↦ by simpa using add_mem hx hy) (fun p hp b ↦ ?_) hx
  rw [shift_single]
  refine single_mem_terms ⟨?_, fun k hk ↦ ?_⟩ b
  · rw [← hm, ← hp.1]
    simp [Finset.sum_add_distrib, add_assoc]
  · exact add_nonneg (hp.2 k fun h ↦ hk (hST h)) (hu k hk)

/-- A homogeneous map sends terms to terms. -/
theorem map_mem_terms {d : J → ℤ} {d' : J' → ℤ} {g : J' → (J × (ι → ℤ)) →₀ B}
    (hg : ∀ j, g j ∈ terms B d ∅ (d' j)) {S : Finset ι} {m : ℤ} {x : (J' × (ι → ℤ)) →₀ B}
    (hx : x ∈ terms B d' S m) : map g x ∈ terms B d S m := by
  refine terms_induction (motive := fun x ↦ map g x ∈ terms B d S m) (by simp)
    (fun x y hx hy ↦ by simpa using add_mem hx hy) (fun p hp b ↦ ?_) hx
  rw [map_single]
  exact Submodule.smul_mem _ _ (shift_mem_terms (Finset.empty_subset S) hp.2 hp.1 (hg p.1))

/-- The exponent one on the variables of `S`, zero elsewhere. -/
def indicator [DecidableEq ι] (S : Finset ι) : ι → ℤ := fun k ↦ if k ∈ S then 1 else 0

/-- Multiplying by a power of the inverted variables clears all denominators. -/
theorem exists_shift_mem_terms [DecidableEq ι] {d : J → ℤ} {S : Finset ι} {m : ℤ}
    {x : (J × (ι → ℤ)) →₀ B} (hx : x ∈ terms B d S m) :
    ∃ n : ℕ, shift (n • indicator S) x ∈ terms B d ∅ (m + ∑ k, (n • indicator S) k) := by
  refine ⟨x.support.sup fun p ↦ Finset.univ.sup fun k ↦ (-p.2 k).toNat, ?_⟩
  set n := x.support.sup fun p ↦ Finset.univ.sup fun k ↦ (-p.2 k).toNat
  have key : ∀ p ∈ x.support, ∀ k, -p.2 k ≤ n := fun p hp k ↦ by
    have h := (Finset.le_sup (f := fun k ↦ (-p.2 k).toNat) (Finset.mem_univ k)).trans
      (Finset.le_sup (f := fun p ↦ Finset.univ.sup fun k ↦ (-p.2 k).toNat) hp)
    have h' := Int.self_le_toNat (-p.2 k)
    omega
  classical
  rw [← x.sum_single, Finsupp.sum, _root_.map_sum]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  rw [shift_single]
  refine single_mem_terms ⟨?_, fun k _ ↦ ?_⟩ _
  · rw [← (mem_terms_iff.1 hx p hp).1]
    simp [Finset.sum_add_distrib, add_assoc]
  · by_cases hk : k ∈ S
    · have := key p hp k
      simp [indicator, hk]
      omega
    · simpa [indicator, hk] using (mem_terms_iff.1 hx p hp).2 k hk

/-- If `ψ` covers the kernel of `φ` in every degree, it does so after inverting variables. -/
theorem map_exact {d' : J' → ℤ} {d'' : J'' → ℤ} {φ : J' → (J × (ι → ℤ)) →₀ B}
    {ψ : J'' → (J' × (ι → ℤ)) →₀ B}
    (h : ∀ m x, x ∈ terms B d' ∅ m → map φ x = 0 → x ∈ (terms B d'' ∅ m).map (map ψ))
    {S : Finset ι} {m : ℤ} {x : (J' × (ι → ℤ)) →₀ B} (hx : x ∈ terms B d' S m)
    (hx0 : map φ x = 0) : x ∈ (terms B d'' S m).map (map ψ) := by
  classical
  obtain ⟨n, hn⟩ := exists_shift_mem_terms hx
  obtain ⟨y, hy, hyx⟩ := h _ _ hn (by rw [map_shift, hx0, map_zero])
  refine ⟨shift (-(n • indicator S)) y, shift_mem_terms (Finset.empty_subset S)
    (fun k hk ↦ by simp [indicator, hk]) (by simp) hy, ?_⟩
  rw [map_shift, hyx, shift_shift, add_neg_cancel, shift_zero]

/-- The image of a homogeneous map after inverting the variables of `S` is the saturation of its
image. -/
theorem mem_map_terms_iff [DecidableEq ι] {d : J → ℤ} {d' : J' → ℤ}
    {g : J' → (J × (ι → ℤ)) →₀ B} {S : Finset ι} {m : ℤ} {x : (J × (ι → ℤ)) →₀ B}
    (hg : ∀ j, g j ∈ terms B d ∅ (d' j)) :
    x ∈ (terms B d' S m).map (map g) ↔ x ∈ terms B d S m ∧ ∃ n : ℕ,
      shift (n • indicator S) x ∈
        (terms B d' ∅ (m + ∑ k, (n • indicator S) k)).map (map g) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := exists_shift_mem_terms hy
    exact ⟨map_mem_terms hg hy, n, _, hn, map_shift ..⟩
  · rintro ⟨-, n, y, hy, hyx⟩
    refine ⟨shift (-(n • indicator S)) y, shift_mem_terms (Finset.empty_subset S)
      (fun k hk ↦ by simp [indicator, hk]) (by simp) hy, ?_⟩
    rw [map_shift, hyx, shift_shift, add_neg_cancel, shift_zero]

/-- The non-negative exponents, in all degrees. -/
def polynomialExponents : Set (J × (ι → ℤ)) := {p | ∀ k, 0 ≤ p.2 k}

variable (B) in
/-- Tuples of polynomials, read as elements with non-negative exponents. -/
def ofPolynomials [Fintype J] :
    (J → MvPolynomial ι B) →ₗ[B] (J × (ι → ℤ)) →₀ B :=
  ∑ j, Finsupp.lmapDomain B B (fun a : ι →₀ ℕ ↦ (j, fun k ↦ (a k : ℤ))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap ∘ₗ LinearMap.proj j

omit [Fintype ι] in
theorem ofPolynomials_single [Fintype J] [DecidableEq J] (j : J) (a : ι →₀ ℕ) (b : B) :
    ofPolynomials B (Pi.single j (MvPolynomial.monomial a b)) =
      Finsupp.single (j, fun k ↦ (a k : ℤ)) b := by
  rw [ofPolynomials, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [MvPolynomial.monomial]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

omit [Fintype ι] in
/-- Multiplication by a monomial is translation of exponents. -/
theorem ofPolynomials_monomial_smul [Fintype J] (a : ι →₀ ℕ) (b : B)
    (f : J → MvPolynomial ι B) :
    ofPolynomials B (MvPolynomial.monomial a b • f) =
      b • shift (fun k ↦ (a k : ℤ)) (ofPolynomials B f) := by
  classical
  have h : ∀ (j : J) (q : MvPolynomial ι B),
      ofPolynomials B (Pi.single (M := fun _ ↦ MvPolynomial ι B) j
          (MvPolynomial.monomial a b * q)) =
        b • shift (fun k ↦ (a k : ℤ))
          (ofPolynomials B (Pi.single (M := fun _ ↦ MvPolynomial ι B) j q)) := by
    intro j q
    induction q using MvPolynomial.induction_on' with
    | monomial c r =>
        rw [MvPolynomial.monomial_mul, ofPolynomials_single, ofPolynomials_single, shift_single,
          Finsupp.smul_single, smul_eq_mul]
        congr 2
        funext k
        simp [add_comm]
    | add q r hq hr => simp [mul_add, Pi.single_add, hq, hr]
  conv_lhs => rw [← Finset.univ_sum_single f, Finset.smul_sum]
  conv_rhs => rw [← Finset.univ_sum_single f]
  simp only [_root_.map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← h, ← Pi.single_smul, smul_eq_mul]

/-- Every element with non-negative exponents comes from a tuple of polynomials. -/
theorem supported_le_range_ofPolynomials [Fintype J] [DecidableEq J] :
    Finsupp.supported B B (polynomialExponents (J := J) (ι := ι)) ≤
      LinearMap.range (ofPolynomials B) := by
  classical
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨⟨j, a⟩, ha, rfl⟩
  refine ⟨Pi.single j (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k ↦ (a k).toNat) 1),
    ?_⟩
  rw [ofPolynomials_single]
  congr
  funext k
  simpa using Int.toNat_of_nonneg (ha k)

/-- Over a Noetherian ring a homogeneous submodule of a finite free graded module is the image of
a finite free graded module, in every degree. -/
theorem exists_generators [IsNoetherianRing B] [Finite J] [DecidableEq ι] (d : J → ℤ)
    (K : ℤ → Submodule B ((J × (ι → ℤ)) →₀ B)) (hK : ∀ m, K m ≤ terms B d ∅ m)
    (hshift : ∀ m k, ∀ x ∈ K m, shift (Pi.single k 1) x ∈ K (m + 1)) :
    ∃ (s : ℕ) (d' : Fin s → ℤ) (g : Fin s → (J × (ι → ℤ)) →₀ B),
      (∀ j, g j ∈ terms B d ∅ (d' j)) ∧ ∀ m, (terms B d' ∅ m).map (map g) = K m := by
  classical
  have : Fintype J := Fintype.ofFinite J
  let total : Submodule B ((J × (ι → ℤ)) →₀ B) := ⨆ m, K m
  have htotal : ∀ (k : ι), ∀ x ∈ total, shift (Pi.single k 1) x ∈ total := by
    intro k x hx
    induction hx using Submodule.iSup_induction' with
    | mem m x hx => exact Submodule.mem_iSup_of_mem (m + 1) (hshift m k x hx)
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
  let L : Submodule (MvPolynomial ι B) (J → MvPolynomial ι B) :=
    { carrier := {f | ofPolynomials B f ∈ total}
      add_mem' := fun hf hf' ↦ by simpa using add_mem hf hf'
      zero_mem' := by simp
      smul_mem' := fun p f hf ↦ by
        induction p using MvPolynomial.induction_on generalizing f with
        | C b =>
            simp only [Set.mem_ofPred_eq]
            rw [show MvPolynomial.C b • f = b • f from algebraMap_smul _ b f, map_smul]
            exact total.smul_mem b hf
        | add p q hp hq =>
            simp only [Set.mem_ofPred_eq, add_smul, map_add]
            exact add_mem (hp f hf) (hq f hf)
        | mul_X p k hp =>
            rw [mul_smul]
            refine hp _ ?_
            simp only [Set.mem_ofPred_eq] at hf ⊢
            rw [MvPolynomial.X, ofPolynomials_monomial_smul, one_smul]
            convert htotal k _ hf using 3
            funext i
            simp [Finsupp.single_apply, Pi.single_apply, eq_comm] }
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian L
  -- the homogeneous components of the generators
  have hcomp : ∀ f ∈ G, ∃ T : Finset (Σ m, K m), ofPolynomials B f = ∑ t ∈ T, (t.2 : _) := by
    intro f hf
    have hfL : ofPolynomials B f ∈ ⨆ m, K m :=
      show f ∈ L from hG ▸ Submodule.subset_span hf
    obtain ⟨v, hv, hvsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hfL
    refine ⟨v.support.image fun m ↦ ⟨m, ⟨v m, hv m⟩⟩, ?_⟩
    rw [Finset.sum_image fun _ _ _ _ h ↦ congrArg Sigma.fst h, ← hvsum]
    rfl
  choose T hT using hcomp
  let all : Finset (Σ m, K m) := G.attach.biUnion fun f ↦ T f.1 f.2
  let e : all ≃ Fin all.card := all.equivFin
  let d' : Fin all.card → ℤ := fun i ↦ (e.symm i).1.1
  let g : Fin all.card → (J × (ι → ℤ)) →₀ B := fun i ↦ (e.symm i).1.2
  have hgK : ∀ i, g i ∈ K (d' i) := fun i ↦ (e.symm i).1.2.2
  have hg : ∀ i, g i ∈ terms B d ∅ (d' i) := fun i ↦ hK _ (hgK i)
  refine ⟨all.card, d', g, hg, fun m ↦ le_antisymm ?_ ?_⟩
  · -- a positive translation of a generator stays in the family
    have hmono : ∀ (a : ι →₀ ℕ) (n : ℤ), ∀ x ∈ K n,
        shift (fun k ↦ (a k : ℤ)) x ∈ K (n + ∑ k, (a k : ℤ)) := by
      intro a
      induction a using Finsupp.induction_linear with
      | zero =>
          intro n x hx
          simpa [show (fun _ : ι ↦ (0 : ℤ)) = 0 from rfl] using hx
      | add a b ha hb =>
          intro n x hx
          have h := hb _ _ (ha n x hx)
          rw [shift_shift] at h
          simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
          rw [← add_assoc]
          exact h
      | single k c =>
          induction c with
          | zero =>
              intro n x hx
              simpa [show (fun _ : ι ↦ (0 : ℤ)) = 0 from rfl] using hx
          | succ c ih =>
              intro n x hx
              have h := hshift _ k _ (ih n x hx)
              rw [shift_shift] at h
              convert h using 2
              · simp [Finsupp.single_apply, Finset.sum_add_distrib, add_assoc]
              · congr 1
                funext i
                by_cases hi : i = k <;> simp [hi, Ne.symm, Finsupp.single_apply]
    rintro _ ⟨x, hx, rfl⟩
    refine terms_induction (motive := fun x ↦ map g x ∈ K m) (by simp)
      (fun x y hx hy ↦ by simpa using add_mem hx hy) (fun p hp b ↦ ?_) hx
    rw [map_single]
    refine Submodule.smul_mem _ _ ?_
    have hnn : ∀ k, 0 ≤ p.2 k := fun k ↦ hp.2 k (Finset.notMem_empty k)
    have h := hmono (Finsupp.equivFunOnFinite.symm fun k ↦ (p.2 k).toNat) _ _ (hgK p.1)
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Int.toNat_of_nonneg (hnn _)] at h
    rwa [hp.1] at h
  · intro x hx
    -- first write `x` with non-negative exponents in all degrees, then cut out degree `m`
    let R : Submodule B ((J × (ι → ℤ)) →₀ B) :=
      (Finsupp.supported B B (polynomialExponents (J := Fin all.card) (ι := ι))).map (map g)
    have hRshift : ∀ (a : ι →₀ ℕ), ∀ z ∈ R, shift (fun k ↦ (a k : ℤ)) z ∈ R := by
      rintro a _ ⟨y, hy, rfl⟩
      refine ⟨shift (fun k ↦ (a k : ℤ)) y, ?_, map_shift ..⟩
      rw [SetLike.mem_coe, Finsupp.mem_supported] at hy ⊢
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
      exact fun k ↦ add_nonneg (hy hp k) (Int.natCast_nonneg _)
    have hgR : ∀ i, g i ∈ R := fun i ↦
      ⟨Finsupp.single (i, 0) 1, Finsupp.single_mem_supported B 1 fun _ ↦ le_rfl, by simp⟩
    let L' : Submodule (MvPolynomial ι B) (J → MvPolynomial ι B) :=
      { carrier := {f | ofPolynomials B f ∈ R}
        add_mem' := fun hf hf' ↦ by simpa using add_mem hf hf'
        zero_mem' := by simp
        smul_mem' := fun p f hf ↦ by
          induction p using MvPolynomial.induction_on' with
          | monomial a b =>
              simp only [Set.mem_ofPred_eq, ofPolynomials_monomial_smul]
              exact R.smul_mem b (hRshift a _ hf)
          | add p q hp hq =>
              simp only [Set.mem_ofPred_eq, add_smul, map_add]
              exact add_mem hp hq }
    have hLL' : L ≤ L' := by
      rw [← hG, Submodule.span_le]
      intro f hf
      show ofPolynomials B f ∈ R
      rw [hT f hf]
      refine R.sum_mem fun t ht ↦ ?_
      have hall : t ∈ all := Finset.mem_biUnion.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, ht⟩
      have h := hgR (e ⟨t, hall⟩)
      rwa [show g (e ⟨t, hall⟩) = (t.2 : _) from
        congrArg (fun u : all ↦ (u.1.2 : (J × (ι → ℤ)) →₀ B)) (e.symm_apply_apply ⟨t, hall⟩)] at h
    have hxpoly : x ∈ Finsupp.supported B B (polynomialExponents (J := J) (ι := ι)) :=
      (Finsupp.mem_supported _ _).2 fun p hp k ↦
        (mem_terms_iff.1 (hK m hx) p hp).2 k (Finset.notMem_empty k)
    obtain ⟨f, hf⟩ := supported_le_range_ofPolynomials hxpoly
    obtain ⟨y, hy, hyx⟩ : x ∈ R := hf ▸ hLL'
      (show ofPolynomials B f ∈ total from hf ▸ Submodule.mem_iSup_of_mem m hx)
    let cut : ((Fin all.card × (ι → ℤ)) →₀ B) := y.filter fun p ↦ d' p.1 + ∑ k, p.2 k = m
    refine ⟨cut, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_terms_iff]
      intro p hp
      simp only [cut, Finsupp.support_filter, Finset.mem_filter] at hp
      exact ⟨hp.2, fun k _ ↦ hy hp.1 k⟩
    · -- both sides are the degree `m` part of `map g y`
      have key : ∀ z : (Fin all.card × (ι → ℤ)) →₀ B,
          map g (z.filter fun p ↦ d' p.1 + ∑ k, p.2 k = m) =
            (map g z).filter fun p ↦ d p.1 + ∑ k, p.2 k = m := by
        intro z
        induction z using Finsupp.induction_linear with
        | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
        | add z w hz hw => simp [Finsupp.filter_add, hz, hw]
        | single p b =>
            have hdeg : ∀ q ∈ (map g (Finsupp.single p b)).support,
                d q.1 + ∑ k, q.2 k = d' p.1 + ∑ k, p.2 k := by
              intro q hq
              rw [map_single] at hq
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1
                (Finsupp.mapDomain_support (Finsupp.support_smul hq))
              rw [← (mem_terms_iff.1 (hg p.1) r hr).1]
              simp [Finset.sum_add_distrib, add_assoc]
            by_cases hp : d' p.1 + ∑ k, p.2 k = m
            · rw [Finsupp.filter_single_of_pos (fun r : Fin all.card × (ι → ℤ) ↦ d' r.1 + ∑ k, r.2 k = m) hp, eq_comm,
                Finsupp.filter_eq_self_iff]
              intro q hq
              rw [hdeg q (Finsupp.mem_support_iff.2 hq), hp]
            · rw [Finsupp.filter_single_of_neg (fun r : Fin all.card × (ι → ℤ) ↦ d' r.1 + ∑ k, r.2 k = m) hp, map_zero, eq_comm,
                Finsupp.filter_eq_zero_iff]
              intro q hq
              by_contra h
              exact hp ((hdeg q (Finsupp.mem_support_iff.2 h)).symm.trans hq)
      rw [key, hyx, Finsupp.filter_eq_self_iff]
      intro q hq
      exact (mem_terms_iff.1 (hK m hx) q (Finsupp.mem_support_iff.2 hq)).1

end GradedCech
