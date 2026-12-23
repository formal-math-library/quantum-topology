import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.Localization

/-!
# Sections of the powers of a line bundle glue

Let `r` and `s` generate the unit ideal of `R`. A section of a power of a line bundle over `R_{rs}`
is a sum of a section over `R_r` and a section over `R_s`. Sections over `R_r` and over `R_s` that
agree over `R_{rs}` come from `R`.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.LineBundle

variable {R A B C E P Q N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [AddCommGroup E] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup N] [Module R E] [Module A P]
  [Module B Q] [Module C N] {x : R →+* A} {y : R →+* B} {a : A →+* C} {b : B →+* C}
  {p : E →+ P} {q : E →+ Q} {f : P →+ N} {g : Q →+ N}

/-- Semilinear maps whose images generate have a composite whose image generates. -/
theorem span_range_comp (hps : Submodule.span A (Set.range p) = ⊤)
    (hf : ∀ c v, f (c • v) = a c • f v) (hfs : Submodule.span C (Set.range f) = ⊤) :
    Submodule.span C (Set.range (f.comp p)) = ⊤ := by
  let F : P →ₛₗ[a] N := { f with map_smul' := hf }
  have h : ⊤ ≤ (Submodule.span C (Set.range (f.comp p))).comap F := hps.ge.trans
    (Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact Submodule.subset_span ⟨v, rfl⟩))
  exact top_unique (hfs.ge.trans (Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact h trivial)))

/-- A commutative square of semilinear maps gives a commutative square of symmetric algebras. -/
theorem map_map_eq (hab : a.comp x = b.comp y) (hfg : f.comp p = g.comp q)
    (hp : ∀ c v, p (c • v) = x c • p v) (hq : ∀ c v, q (c • v) = y c • q v)
    (hf : ∀ c v, f (c • v) = a c • f v) (hg : ∀ c v, g (c • v) = b c • g v)
    (w : SymmetricAlgebra R E) : map a f hf (map x p hp w) = map b g hg (map y q hq w) :=
  DFunLike.congr_fun (hom_ext (φ := (map a f hf).comp (map x p hp))
    (ψ := (map b g hg).comp (map y q hq))
    (fun c => by simpa using DFunLike.congr_fun hab c)
    fun v => by simpa using congrArg (SymmetricAlgebra.ι C N) (DFunLike.congr_fun hfg v)) w

/-- The map of symmetric algebras is semilinear. -/
theorem map_smul_eq (hp : ∀ c v, p (c • v) = x c • p v) (c : R) (w : SymmetricAlgebra R E) :
    map x p hp (c • w) = x c • map x p hp w := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, ← Algebra.smul_def]

variable [Module.Invertible R E] [Module.Invertible C N] (hab : a.comp x = b.comp y) {r s : R}
  (hrs : IsCoprime r s) (hx : letI := x.toAlgebra; IsLocalization.Away r A)
  (hy : letI := y.toAlgebra; IsLocalization.Away s B)
  (hz : letI := (a.comp x).toAlgebra; IsLocalization.Away (r * s) C)
  (hp : ∀ c v, p (c • v) = x c • p v) (hps : Submodule.span A (Set.range p) = ⊤)
  (hq : ∀ c v, q (c • v) = y c • q v) (hf : ∀ c v, f (c • v) = a c • f v)
  (hfs : Submodule.span C (Set.range f) = ⊤) (hg : ∀ c v, g (c • v) = b c • g v)
  (hfg : f.comp p = g.comp q) {n : ℕ}

include hab hrs hx hy hz hps hfs hfg

include hp hq in
/-- A section over the intersection is the difference of sections over the two parts. -/
theorem exists_sub_eq {w : SymmetricAlgebra C N} (hw : w ∈ power C N n) :
    ∃ u ∈ power A P n, ∃ v ∈ power B Q n, map b g hg v - map a f hf u = w := by
  have h (c : R) (v : E) : f.comp p (c • v) = a.comp x c • f.comp p v := by simp [hp, hf]
  obtain ⟨k, e, he, hew⟩ := exists_mem_power hz h (span_range_comp hps hf hfs) hw
  have hr : IsUnit (x r ^ k) := .pow _ (@IsLocalization.Away.algebraMap_isUnit _ _ _ _ (_) r hx)
  have hs : IsUnit (y s ^ k) := .pow _ (@IsLocalization.Away.algebraMap_isUnit _ _ _ _ (_) s hy)
  obtain ⟨i, hi⟩ := hr.exists_left_inv
  obtain ⟨j, hj⟩ := hs.exists_left_inv
  obtain ⟨c, d, hcd⟩ := hrs.pow (m := k) (n := k)
  refine ⟨-(x d * i) • map x p hp e, Submodule.smul_mem _ _ (map_mem hp he),
    (y c * j) • map y q hq e, Submodule.smul_mem _ _ (map_mem hq he), ?_⟩
  have e1 : map a f hf (map x p hp e) = a (x (r * s)) ^ k • w :=
    (DFunLike.congr_fun (map_map hp hf h) e).trans hew
  rw [map_smul_eq hg, map_smul_eq hf, ← map_map_eq hab hfg hp hq hf hg, e1, smul_smul, smul_smul,
    ← sub_smul]
  convert one_smul C w
  have hc : ∀ c, b (y c) = a (x c) := fun c => (DFunLike.congr_fun hab c).symm
  replace hi := congrArg a hi
  replace hj := congrArg b hj
  replace hcd := congrArg (a.comp x) hcd
  simp only [map_mul, map_pow, map_neg, map_add, map_one, hc, RingHom.comp_apply] at hi hj hcd ⊢
  linear_combination hcd + a (x c) * a (x r) ^ k * hj + a (x d) * a (x s) ^ k * hi

/-- Sections over the two parts that agree over the intersection come from a section. -/
theorem exists_glue_power [Module.Invertible A P] [Module.Invertible B Q]
    (hqs : Submodule.span B (Set.range q) = ⊤) {u : SymmetricAlgebra A P} (hu : u ∈ power A P n)
    {v : SymmetricAlgebra B Q} (hv : v ∈ power B Q n) (huv : map a f hf u = map b g hg v) :
    ∃ w ∈ power R E n, map x p hp w = u ∧ map y q hq w = v := by
  have h (c : R) (v : E) : f.comp p (c • v) = a.comp x c • f.comp p v := by simp [hp, hf]
  obtain ⟨k, t, ht, htu⟩ := exists_mem_power hx hp hps hu
  obtain ⟨l, t', ht', htv⟩ := exists_mem_power hy hq hqs hv
  have h0 : map _ _ h (s ^ l • t - r ^ k • t') = 0 := by
    rw [← DFunLike.congr_fun (map_map hp hf h), RingHom.comp_apply, map_sub, map_sub, sub_eq_zero,
      map_map_eq hab hfg hp hq hf hg (r ^ k • t'), map_smul_eq hp, map_smul_eq hf, htu,
      map_smul_eq hq, map_smul_eq hg, htv, map_smul_eq hf, map_smul_eq hg, huv, smul_smul,
      smul_smul]
    have hc : ∀ c, b (y c) = a (x c) := fun c => (DFunLike.congr_fun hab c).symm
    simp only [map_pow, hc]
    rw [mul_comm]
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero hz h (span_range_comp hps hf hfs) h0
  have hr : IsUnit (x r ^ (j + k)) :=
    .pow _ (@IsLocalization.Away.algebraMap_isUnit _ _ _ _ (_) r hx)
  have hs : IsUnit (y s ^ (j + l)) :=
    .pow _ (@IsLocalization.Away.algebraMap_isUnit _ _ _ _ (_) s hy)
  obtain ⟨i, hi⟩ := hr.exists_left_inv
  obtain ⟨i', hi'⟩ := hs.exists_left_inv
  obtain ⟨c, d, hcd⟩ := hrs.pow (m := j + k) (n := j + l)
  refine ⟨(c * r ^ j) • t + (d * s ^ j) • t',
    add_mem (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ ht'), ?_, ?_⟩
  · let F := algebraMap A (SymmetricAlgebra A P)
    replace hj := congrArg (map x p hp) hj
    replace hi := congrArg F hi
    replace hcd := congrArg (F.comp x) hcd
    simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_pow, map_algebraMap, map_zero,
      map_one, RingHom.comp_apply] at hj hi hcd htu ⊢
    rw [htu] at hj ⊢
    linear_combination u * hcd - F (x d) * F i * hj +
      F (x d) * (F (x s) ^ (j + l) * u - F (x s) ^ j * map x p hp t') * hi
  · let F := algebraMap B (SymmetricAlgebra B Q)
    replace hj := congrArg (map y q hq) hj
    replace hi' := congrArg F hi'
    replace hcd := congrArg (F.comp y) hcd
    simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_pow, map_algebraMap, map_zero,
      map_one, RingHom.comp_apply] at hj hi' hcd htv ⊢
    rw [htv] at hj ⊢
    linear_combination v * hcd + F (y c) * F i' * hj -
      F (y c) * (F (y r) ^ j * map y q hq t - F (y r) ^ (j + k) * v) * hi'

end ComplementaryLemmas.LineBundle
