import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Parameter
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Unique

/-!
# Two lattices in one module

Two submodules of a module with the pairs of vectors on which they agree.

## Main definitions

* `LanglandsStatement.RelativeDet.equalPairs`: the pairs of equal vectors.
* `LanglandsStatement.RelativeDet.common`: a lattice contained in both.

## Main results

* `LanglandsStatement.RelativeDet.exists_common_le_of_families`
* `LanglandsStatement.RelativeDet.existsUnique_isComposite_of_families`
-/

noncomputable section

universe u

open scoped Pointwise TensorProduct

namespace LanglandsStatement.RelativeDet

section Pairs

variable {A V : Type u} [CommRing A] [AddCommGroup V] [Module A V] (Λ₀ Λ₁ : Submodule A V)

/-- The pairs of equal vectors of two lattices in one module. -/
def equalPairs : Submodule A (Λ₀ × Λ₁) :=
  LinearMap.eqLocus (Λ₀.subtype ∘ₗ .fst A Λ₀ Λ₁) (Λ₁.subtype ∘ₗ .snd A Λ₀ Λ₁)

variable {Λ₀ Λ₁}

theorem eq_zero_of_fst (p : Λ₀ × Λ₁) (hp : p ∈ equalPairs Λ₀ Λ₁) (h : p.1 = 0) : p = 0 :=
  Prod.ext h (Subtype.ext ((show (p.1 : V) = p.2 from hp).symm.trans (congrArg Subtype.val h)))

theorem eq_zero_of_snd (p : Λ₀ × Λ₁) (hp : p ∈ equalPairs Λ₀ Λ₁) (h : p.2 = 0) : p = 0 :=
  Prod.ext (Subtype.ext ((show (p.1 : V) = p.2 from hp).trans (congrArg Subtype.val h))) h

variable (Λ₀ Λ₁) in
/-- The pairs of equal vectors that lie in a third submodule. -/
def diagonalPairs (K : Submodule A V) : Submodule A (Λ₀ × Λ₁) :=
  equalPairs Λ₀ Λ₁ ⊓ K.comap (Λ₀.subtype ∘ₗ .fst A Λ₀ Λ₁)

theorem map_fst_diagonalPairs {K : Submodule A V} (h : K ≤ Λ₁) :
    (diagonalPairs Λ₀ Λ₁ K).map (.fst A Λ₀ Λ₁) = K.submoduleOf Λ₀ := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.2
  · exact fun hv => ⟨(v, ⟨v, h hv⟩), ⟨rfl, hv⟩, rfl⟩

theorem map_snd_diagonalPairs {K : Submodule A V} (h : K ≤ Λ₀) :
    (diagonalPairs Λ₀ Λ₁ K).map (.snd A Λ₀ Λ₁) = K.submoduleOf Λ₁ := by
  ext v
  constructor
  · rintro ⟨p, ⟨hp, hK⟩, rfl⟩
    change (p.2 : V) ∈ K
    rwa [← show (p.1 : V) = p.2 from hp]
  · exact fun hv => ⟨(⟨v, h hv⟩, v), ⟨rfl, hv⟩, rfl⟩

end Pairs

section Lattices

variable {R A V : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup V] [Module A V]
  [Module R V] [IsScalarTower R A V] {Λ₀ Λ₁ Λ₂ K : Submodule A V}
  {J : Ideal A}

/-- A lattice contained in two others, as a common lattice. -/
def common (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁) (l₀ : IsLattice R J (K.submoduleOf Λ₀))
    (l₁ : IsLattice R J (K.submoduleOf Λ₁)) : CommonLattice R J (equalPairs Λ₀ Λ₁) :=
  ⟨diagonalPairs Λ₀ Λ₁ K, inf_le_left, (map_fst_diagonalPairs h₁).symm ▸ l₀,
    (map_snd_diagonalPairs h₀).symm ▸ l₁⟩

/-- Every common lattice of two lattices in one module is a submodule of both. -/
theorem exists_eq_common (L : CommonLattice R J (equalPairs Λ₀ Λ₁)) :
    ∃ (K : Submodule A V) (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁) (l₀ : IsLattice R J (K.submoduleOf Λ₀))
      (l₁ : IsLattice R J (K.submoduleOf Λ₁)), L = common h₀ h₁ l₀ l₁ := by
  let K := L.pairs.map (Λ₀.subtype ∘ₗ .fst A Λ₀ Λ₁)
  have h₀ : K ≤ Λ₀ := by
    rintro _ ⟨p, -, rfl⟩
    exact p.1.2
  have h₁ : K ≤ Λ₁ := by
    rintro _ ⟨p, hp, rfl⟩
    change (p.1 : V) ∈ Λ₁
    rw [show (p.1 : V) = p.2 from L.2.1 hp]
    exact p.2.2
  have e : L.pairs = diagonalPairs Λ₀ Λ₁ K := by
    refine le_antisymm (fun p hp => ⟨L.2.1 hp, p, hp, rfl⟩) fun p ⟨hp, q, hq, h⟩ => ?_
    exact sub_eq_zero.1
      (eq_zero_of_fst _ (sub_mem (L.2.1 hq) hp) (sub_eq_zero.2 (Subtype.ext h))) ▸ hq
  exact ⟨K, h₀, h₁, map_fst_diagonalPairs h₁ ▸ e ▸ L.2.2.1, map_snd_diagonalPairs h₀ ▸ e ▸ L.2.2.2,
    Subtype.ext e⟩

variable (Λ₀ Λ₁ Λ₂) in
/-- The triples of equal vectors that lie in a fourth submodule. -/
def diagonalTriples (K : Submodule A V) : Submodule A (Λ₀ × Λ₁ × Λ₂) :=
  (equalPairs Λ₀ Λ₁).comap (LinearMap.id.prodMap (.fst A Λ₁ Λ₂)) ⊓
    (diagonalPairs Λ₁ Λ₂ K).comap (.snd A Λ₀ (Λ₁ × Λ₂))

theorem isTriple_common (h₀ : K ≤ Λ₀) (h₁ : K ≤ Λ₁) (h₂ : K ≤ Λ₂)
    (l₀ : IsLattice R J (K.submoduleOf Λ₀)) (l₁ : IsLattice R J (K.submoduleOf Λ₁))
    (l₂ : IsLattice R J (K.submoduleOf Λ₂)) : IsTriple (diagonalTriples Λ₀ Λ₁ Λ₂ K)
      (common h₀ h₁ l₀ l₁) (common h₁ h₂ l₁ l₂) (common h₀ h₂ l₀ l₂) := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro ⟨a, b⟩ ⟨hab, ha⟩
    have hab : (a : V) = b := hab
    have ha : (a : V) ∈ K := ha
    exact ⟨(a, b, ⟨a, h₂ ha⟩), ⟨hab, hab.symm, show (b : V) ∈ K from hab ▸ ha⟩, rfl⟩
  · rintro _ ⟨p, ⟨hp, hq, hK⟩, rfl⟩
    exact ⟨hp, show (p.1 : V) ∈ K from (show (p.1 : V) = p.2.1 from hp) ▸ hK⟩
  · rintro ⟨b, c⟩ ⟨hbc, hb⟩
    exact ⟨(⟨b, h₀ hb⟩, b, c), ⟨rfl, hbc, hb⟩, rfl⟩
  · rintro _ ⟨p, ⟨hp, hq⟩, rfl⟩
    exact hq
  · rintro ⟨a, c⟩ ⟨hac, ha⟩
    have hac : (a : V) = c := hac
    have ha : (a : V) ∈ K := ha
    exact ⟨(a, ⟨a, h₁ ha⟩, c), ⟨rfl, hac, ha⟩, rfl⟩
  · rintro _ ⟨p, ⟨hp, hq, hK⟩, rfl⟩
    have hp : (p.1 : V) = p.2.1 := hp
    exact ⟨hp.trans hq, show (p.1 : V) ∈ K from hp ▸ hK⟩

theorem submoduleOf_smul (Λ : Submodule A V) (t : A) : (t • Λ).submoduleOf Λ = t • ⊤ := by
  ext v
  constructor
  · rintro ⟨w, hw, e⟩
    exact ⟨⟨w, hw⟩, trivial, Subtype.ext e⟩
  · rintro ⟨w, -, rfl⟩
    exact ⟨w, w.2, rfl⟩

/-- A common lattice contains the multiples by a high power of the parameter. -/
theorem exists_common_pow_smul_le {t : A}
    (L : CommonLattice R (Ideal.span {t}) (equalPairs Λ₀ Λ₁)) :
    ∃ n : ℕ, ∀ m ≥ n, diagonalPairs Λ₀ Λ₁ (t ^ m • Λ₀) ≤ L.pairs := by
  obtain ⟨-, -, n, hn⟩ := L.2.2.1
  refine ⟨n, fun m hm p hp => ?_⟩
  have h : p.1 ∈ Ideal.span {t} ^ n • (⊤ : Submodule A Λ₀) := by
    refine Submodule.smul_mono_left (Ideal.pow_le_pow_right hm) ?_
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, ← submoduleOf_smul]
    exact hp.2
  obtain ⟨q, hq, e⟩ := hn h
  have h0 := eq_zero_of_fst _ (sub_mem (L.2.1 hq) hp.1) (sub_eq_zero.2 e)
  exact sub_eq_zero.1 h0 ▸ hq

theorem pow_smul_le_pow_smul (Λ : Submodule A V) (t : A) {m n : ℕ} (h : m ≤ n) :
    t ^ n • Λ ≤ t ^ m • Λ := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul]
  exact Submodule.smul_le_self_of_tower _ _

theorem projective_of_exact {L M N : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Module.Projective R M] [Module.Projective R N]
    {i : L →ₗ[R] M} {q : M →ₗ[R] N} (hi : Function.Injective i) (h : Function.Exact i q)
    (hq : Function.Surjective q) : Module.Projective R L := by
  obtain ⟨-, r, -, hri, -, -⟩ := exists_splitting hi h hq
  exact .of_split i r hri

variable (R) in
/-- If the quotients of the module by two submodules are projective, so is the quotient of one by
the other. -/
theorem projective_submoduleOf {K Λ : Submodule A V} (h : K ≤ Λ) [Module.Projective R (V ⧸ K)]
    [Module.Projective R (V ⧸ Λ)] : Module.Projective R (Λ ⧸ K.submoduleOf Λ) := by
  refine projective_of_exact (i := LinearMap.restrictScalars R
    (Submodule.mapQ (K.submoduleOf Λ) K Λ.subtype fun _ h => h)) (q := quotientFactor R h)
    ((injective_iff_map_eq_zero _).2 fun a ha => ?_) (fun a => ?_) (surjective_quotientFactor h)
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero K).1 ha : (v : V) ∈ K)
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    constructor
    · exact fun hv => ⟨Submodule.Quotient.mk ⟨v, (Submodule.Quotient.mk_eq_zero Λ).1 hv⟩, rfl⟩
    · rintro ⟨b, hb⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [← hb]
      exact (Submodule.Quotient.mk_eq_zero Λ).2 w.2

/-- Multiplication by a parameter that is invertible on the module, on quotients. -/
def smulQuotient {t : A} (ht : Function.Bijective fun v : V => t • v) (Λ : Submodule A V) :
    (V ⧸ Λ) ≃ₗ[A] V ⧸ t • Λ :=
  Submodule.Quotient.equiv Λ (t • Λ) (LinearEquiv.ofBijective (LinearMap.lsmul A V t) ht) rfl

theorem bijective_pow_smul {t : A} (ht : Function.Bijective fun v : V => t • v) (n : ℕ) :
    Function.Bijective fun v : V => t ^ n • v := by
  convert ht.iterate n using 1
  exact (smul_iterate t n).symm

variable {t : A} (ht : Function.Bijective fun v : V => t • v)

include ht

theorem eq_zero_of_smul (Λ : Submodule A V) (v : Λ) (h : t • v = 0) : v = 0 :=
  Subtype.ext (ht.1 ((congrArg Subtype.val h).trans (smul_zero t).symm))

theorem projective_quotient_smul (Λ : Submodule A V) [Module.Projective R (V ⧸ Λ)] (n : ℕ) :
    Module.Projective R (V ⧸ t ^ n • Λ) :=
  .of_equiv ((smulQuotient (bijective_pow_smul ht n) Λ).restrictScalars R)

theorem projective_quotient_top (Λ : Submodule A V) [Module.Projective R (V ⧸ Λ)] :
    Module.Projective R (Λ ⧸ (t • ⊤ : Submodule A Λ)) := by
  have h := projective_quotient_smul (R := R) ht Λ 1
  rw [pow_one] at h
  rw [← submoduleOf_smul]
  exact projective_submoduleOf R (Submodule.smul_le_self_of_tower t Λ)

variable [Module.Projective R (V ⧸ Λ₀)] [Module.Finite R (Λ₀ ⧸ (t • ⊤ : Submodule A Λ₀))]

/-- Multiples of a lattice are lattices in any other lattice that contains them. -/
theorem isLattice_pow_smul_submoduleOf [Module.Projective R (V ⧸ Λ₁)] {m n : ℕ}
    (h₀ : t ^ m • Λ₀ ≤ Λ₁) (h₁ : t ^ n • Λ₁ ≤ Λ₀) :
    IsLattice R (Ideal.span {t}) ((t ^ n • Λ₁).submoduleOf Λ₀) := by
  have _ := projective_quotient_top (R := R) ht Λ₀
  have _ := projective_quotient_smul (R := R) ht Λ₁ n
  obtain ⟨_, -, k, hk⟩ := isLattice_pow_smul (R := R) (eq_zero_of_smul ht Λ₀) (n + m)
  have h : (t ^ (n + m) • ⊤ : Submodule A Λ₀) ≤ (t ^ n • Λ₁).submoduleOf Λ₀ := by
    rintro _ ⟨v, -, rfl⟩
    exact ⟨t ^ m • v, h₀ ⟨v, v.2, rfl⟩, (smul_smul _ _ _).trans (by rw [← pow_add]; rfl)⟩
  exact ⟨.of_surjective (quotientFactor R h) (surjective_quotientFactor h),
    projective_submoduleOf R h₁, k, hk.trans h⟩

theorem exists_common_of_families [Module.Projective R (V ⧸ Λ₁)]
    [Module.Finite R (Λ₁ ⧸ (t • ⊤ : Submodule A Λ₁))] {m n : ℕ} (h₀ : t ^ m • Λ₀ ≤ Λ₁)
    (h₁ : t ^ n • Λ₁ ≤ Λ₀) : Nonempty (CommonLattice R (Ideal.span {t}) (equalPairs Λ₀ Λ₁)) :=
  have h := Submodule.smul_le_self_of_tower (t ^ n) Λ₁
  ⟨common h₁ h (isLattice_pow_smul_submoduleOf ht h₀ h₁) (isLattice_pow_smul_submoduleOf ht h h)⟩

/-- Two common lattices of families contain a third. -/
theorem exists_common_le_of_families (L M : CommonLattice R (Ideal.span {t}) (equalPairs Λ₀ Λ₁)) :
    ∃ K : CommonLattice R (Ideal.span {t}) (equalPairs Λ₀ Λ₁),
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs :=
  have _ := projective_quotient_top (R := R) ht Λ₀
  exists_common_le_of_parameter (eq_zero_of_smul ht Λ₀) eq_zero_of_fst eq_zero_of_snd L M

/-- Three families have exactly one canonical isomorphism. -/
theorem existsUnique_isComposite_of_families [Module.Projective R (V ⧸ Λ₁)]
    [Module.Finite R (Λ₁ ⧸ (t • ⊤ : Submodule A Λ₁))] [Module.Projective R (V ⧸ Λ₂)]
    [Module.Finite R (Λ₂ ⧸ (t • ⊤ : Submodule A Λ₂))] {m n k l : ℕ} (h₀₁ : t ^ m • Λ₀ ≤ Λ₁)
    (h₁₀ : t ^ n • Λ₁ ≤ Λ₀) (h₀₂ : t ^ k • Λ₀ ≤ Λ₂) (h₂₀ : t ^ l • Λ₂ ≤ Λ₀) :
    ∃! γ : relativeDetLine R (Ideal.span {t}) (equalPairs Λ₀ Λ₁) ⊗[R]
        relativeDetLine R (Ideal.span {t}) (equalPairs Λ₁ Λ₂) ≃ₗ[R]
      relativeDetLine R (Ideal.span {t}) (equalPairs Λ₀ Λ₂), IsComposite γ := by
  have triple (N : ℕ) (hm : m ≤ N) (hk : k ≤ N) :
      ∃ (M₀₁ : CommonLattice R (Ideal.span {t}) (equalPairs Λ₀ Λ₁))
        (M₁₂ : CommonLattice R (Ideal.span {t}) (equalPairs Λ₁ Λ₂))
        (M₀₂ : CommonLattice R (Ideal.span {t}) (equalPairs Λ₀ Λ₂)),
        M₀₁.pairs = diagonalPairs Λ₀ Λ₁ (t ^ N • Λ₀) ∧
          IsTriple (diagonalTriples Λ₀ Λ₁ Λ₂ (t ^ N • Λ₀)) M₀₁ M₁₂ M₀₂ :=
    have h₀ := Submodule.smul_le_self_of_tower (t ^ N) Λ₀
    have h₁ := (pow_smul_le_pow_smul Λ₀ t hm).trans h₀₁
    have h₂ := (pow_smul_le_pow_smul Λ₀ t hk).trans h₀₂
    ⟨_, _, _, rfl, isTriple_common h₀ h₁ h₂ (isLattice_pow_smul_submoduleOf ht h₀ h₀)
      (isLattice_pow_smul_submoduleOf ht h₁₀ h₁) (isLattice_pow_smul_submoduleOf ht h₂₀ h₂)⟩
  obtain ⟨_, _, _, -, hT⟩ := triple (max m k) (by simp) (by simp)
  refine existsUnique_isComposite eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst eq_zero_of_snd
    eq_zero_of_fst
    eq_zero_of_snd (exists_common_le_of_families ht) (exists_common_le_of_families ht)
    (exists_common_le_of_families ht) (fun T T' L L' _ _ _ _ h h' => ?_) hT
  obtain ⟨a, ha⟩ := exists_common_pow_smul_le L
  obtain ⟨b, hb⟩ := exists_common_pow_smul_le L'
  obtain ⟨_, _, _, e, hN⟩ := triple (max (max m k) (max a b)) (by simp) (by simp)
  exact ⟨_, _, _, _, h.le eq_zero_of_fst hN (e.trans_le (ha _ (by simp))),
    h'.le eq_zero_of_fst hN (e.trans_le (hb _ (by simp))), hN⟩

end Lattices

end LanglandsStatement.RelativeDet
