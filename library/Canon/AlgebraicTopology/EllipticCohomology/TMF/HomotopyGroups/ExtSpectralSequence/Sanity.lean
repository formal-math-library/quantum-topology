import Canon.AlgebraicTopology.EllipticCohomology.TMF.HomotopyGroups.ExtSpectralSequence
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution.Sanity
import Canon.Lemmas.ComplementaryLemmas.MasseyProduct
import Canon.Lemmas.ComplementaryLemmas.SpectralSequence.Collapsing
import Canon.Lemmas.ComplementaryLemmas.SpectralSequence.ExteriorExt
import Canon.Lemmas.ComplementaryLemmas.ExactCouple.Examples
import Mathlib.NumberTheory.Padics.RingHoms

namespace ComplementaryLemmas

universe u v w

open CategoryTheory Finsupp Limits

noncomputable section

/-- Every element of `E_r` is the class of an element of `E₂` that survives to it. -/
theorem exists_survivesTo (E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v}) (pq : ℤ × ℤ)
    (r : ℤ) (hr : 2 ≤ r) : ∀ y : (E.page r hr).X pq, ∃ x, SurvivesTo E x r hr y := by
  induction r, hr using Int.leInduction with
  | base => exact fun y => ⟨y, .start⟩
  | succ r hr ih =>
    intro y
    obtain ⟨c, hc⟩ := (AddCommGrpCat.epi_iff_surjective ((E.page r hr).homologyπ pq)).1
      inferInstance ((E.iso r (r + 1) pq).inv y)
    obtain ⟨x, hx⟩ := ih ((E.page r hr).iCycles pq c)
    refine ⟨x, ?_⟩
    have h := SurvivesTo.next r hr c hx
    rwa [hc, Iso.inv_hom_id_apply] at h

/-- A map of cycles into a page is injective. -/
theorem iCycles_injective (E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v}) (pq : ℤ × ℤ)
    (r : ℤ) (hr : 2 ≤ r) : Function.Injective ((E.page r hr).iCycles pq) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- The class `0 ∈ E₂` survives only to `0`. -/
theorem SurvivesTo.eq_zero {E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v}} {pq : ℤ × ℤ}
    {x : (E.page 2).X pq} {r : ℤ} {hr : 2 ≤ r} {y : (E.page r hr).X pq}
    (h : SurvivesTo E x r hr y) (hx : x = 0) : y = 0 := by
  induction h with
  | start => exact hx
  | next r hr c _ ih =>
    have hc : c = 0 := iCycles_injective E pq r hr (ih.trans (map_zero _).symm)
    rw [hc, map_zero, map_zero]

/-- If `E₂^{p,q}` is annihilated by `2`, then so is every `E_r^{p,q}`. -/
theorem two_nsmul_page (E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v}) (pq : ℤ × ℤ)
    (h : ∀ x : (E.page 2).X pq, 2 • x = 0) (r : ℤ) (hr : 2 ≤ r) :
    ∀ y : (E.page r hr).X pq, 2 • y = 0 := by
  induction r, hr using Int.leInduction with
  | base => exact h
  | succ r hr ih =>
    intro y
    obtain ⟨c, hc⟩ := (AddCommGrpCat.epi_iff_surjective ((E.page r hr).homologyπ pq)).1
      inferInstance ((E.iso r (r + 1) pq).inv y)
    have h0 : 2 • c = 0 := iCycles_injective E pq r hr <| by rw [map_nsmul, ih, map_zero]
    rw [← (E.iso r (r + 1) pq).inv_hom_id_apply y, ← hc, ← map_nsmul, ← map_nsmul, h0, map_zero,
      map_zero]

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} {P : MinimalFreeResolution k R ε 𝒜} {H : ℤ → AddCommGrpCat.{w}}

/-- Every element of `F^s H_n` is represented by a class of `Ext^{s,s+n}`. -/
theorem exists_represents (S : ConvergentSpectralSequence (extTerm P) H) {n : ℤ} {s : ℕ} {x : H n}
    (hx : x ∈ S.F n s) : ∃ φ : Cochain P s, Represents S φ x := by
  obtain ⟨y, hy⟩ := exists_survivesTo S.E (s, -n - s) (S.r₀ n s) (S.two_le_r₀ n s)
    (S.eInftyIso n s (QuotientAddGroup.mk ⟨x, hx⟩))
  let φ : ext P s (-(-n - s)) := (S.e₂Iso s (-n - s)).hom y
  refine ⟨φ.1, φ.2, hx, ?_⟩
  have e : (S.e₂Iso s (-n - s)).inv φ = y := (S.e₂Iso s (-n - s)).hom_inv_id_apply y
  exact e ▸ hy

/-- The product is compatible with the filtration: `F^s · F^{s'} ⊆ F^{s'+s}`. -/
theorem mul_mem_filtration {mul : ∀ {a b c : ℤ}, a + b = c → (H a →+ H b →+ H c)}
    (S : ExtSpectralSequence P H mul) {a b c : ℤ} (h : a + b = c) {s s' : ℕ} {x : H a} {y : H b}
    (hx : x ∈ S.F a s) (hy : y ∈ S.F b s') : mul h x y ∈ S.F c (s' + s) := by
  obtain ⟨φ, hφ⟩ := exists_represents S.toConvergentSpectralSequence hx
  obtain ⟨ψ, hψ⟩ := exists_represents S.toConvergentSpectralSequence hy
  obtain ⟨ψl⟩ := MasseyProduct.nonempty_cocycleLift P s' ψ
  obtain ⟨e, -, he, -⟩ := S.represents_mul h ψl hφ hψ
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using he
  · simpa using he

section ModTwo

variable {R : Type v} [Ring R] [Algebra (ZMod 2) R] {ε : R →ₐ[ZMod 2] ZMod 2}
  {𝒜 : ℕ → Submodule (ZMod 2) R} {P : MinimalFreeResolution (ZMod 2) R ε 𝒜}
  {H : ℤ → AddCommGrpCat.{w}}

/-- `Ext^{0,t}(𝔽₂, 𝔽₂) = 0` for `t ≠ 0`. -/
theorem ext_zero_eq_bot {t : ℤ} (ht : t ≠ 0) {φ : Cochain P 0} (hφ : φ ∈ ext P 0 t) : φ = 0 :=
  Finsupp.lhom_ext' fun g => LinearMap.ext_ring <| hφ g <| by
    rcases P.aug_homogeneous g with h | h
    · exact absurd ((SteenrodAlgebra.MinimalResolutionSanity.aug_single P g).symm.trans h)
        SteenrodAlgebra.MinimalResolutionSanity.mk_one_ne_zero
    · rw [h]
      exact ht.symm

/-- Every element of `H_n`, `n ≠ 0`, has positive filtration. -/
theorem filtration_one_eq_top (S : ConvergentSpectralSequence (extTerm P) H) {n : ℤ} (hn : n ≠ 0) :
    S.F n 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨φ, hφ, hx, h⟩ := exists_represents S (n := n) (s := 0) (x := x)
    (by rw [S.F_zero]; exact AddSubgroup.mem_top x)
  obtain rfl := ext_zero_eq_bot (by simpa using hn) hφ
  have h0 := h.eq_zero (map_zero _)
  rw [EmbeddingLike.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h0
  exact AddSubgroup.mem_addSubgroupOf.1 h0

/-- Multiplication by `2` raises the filtration. -/
theorem two_nsmul_mem_filtration (S : ConvergentSpectralSequence (extTerm P) H) {n : ℤ} {s : ℕ}
    {x : H n} (hx : x ∈ S.F n s) : 2 • x ∈ S.F n (s + 1) := by
  have h (φ : Cochain P s) : 2 • φ = 0 := LinearMap.ext fun c => by
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (φ c)
    rw [LinearMap.smul_apply, ← hr, ← Submodule.Quotient.mk_smul, ZModModule.char_nsmul_eq_zero 2 r]
    rfl
  have h0 := two_nsmul_page S.E (s, -n - s) (fun y => by
    rw [← (S.e₂Iso s (-n - s)).hom_inv_id_apply y, ← map_nsmul]
    have e : 2 • (S.e₂Iso s (-n - s)).hom y = 0 :=
      Subtype.ext (h (show ext P s (-(-n - s)) from (S.e₂Iso s (-n - s)).hom y).1)
    rw [e, map_zero]) _ (S.two_le_r₀ n s) (S.eInftyIso n s (QuotientAddGroup.mk ⟨x, hx⟩))
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_zero_iff] at h0
  exact AddSubgroup.mem_addSubgroupOf.1 h0

end ModTwo

section HZ

open TmfAdams.CofiberSanity ExteriorExt

/-- The quotient `a / 2^s` of a `2`-adic integer, for `2^s ∣ a`. -/
def divPow (s : ℕ) (a : ℤ_[2]) (h : 2 ^ s ∣ a) : ℤ_[2] := h.choose

theorem divPow_spec (s : ℕ) (a : ℤ_[2]) (h : 2 ^ s ∣ a) : a = 2 ^ s * divPow s a h :=
  h.choose_spec

theorem divPow_eq {s : ℕ} {a b : ℤ_[2]} (h : 2 ^ s ∣ a) (e : a = 2 ^ s * b) : divPow s a h = b :=
  mul_left_cancel₀ (pow_ne_zero s two_ne_zero) ((divPow_spec s a h).symm.trans e)

/-- `a / 2^s` modulo `2`. -/
def digit (s : ℕ) (a : ℤ_[2]) (h : 2 ^ s ∣ a) : ZMod 2 := PadicInt.toZMod (divPow s a h)

theorem digit_eq_zero_iff {s : ℕ} {a : ℤ_[2]} (h : 2 ^ s ∣ a) :
    digit s a h = 0 ↔ 2 ^ (s + 1) ∣ a := by
  rw [digit, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, (divPow_spec s a h).trans ?_⟩
    rw [hb, pow_succ, mul_assoc]
    rfl
  · rintro ⟨b, hb⟩
    refine ⟨b, divPow_eq h (hb.trans ?_)⟩
    rw [pow_succ, mul_assoc]
    rfl

theorem digit_add {s : ℕ} {a b : ℤ_[2]} (ha : 2 ^ s ∣ a) (hb : 2 ^ s ∣ b) (hab : 2 ^ s ∣ a + b) :
    digit s (a + b) hab = digit s a ha + digit s b hb := by
  rw [digit, digit, digit, ← map_add]
  congr 1
  refine divPow_eq _ ?_
  rw [mul_add, ← divPow_spec, ← divPow_spec]

theorem digit_mul {s s' : ℕ} {a b : ℤ_[2]} (ha : 2 ^ s ∣ a) (hb : 2 ^ s' ∣ b)
    (hab : 2 ^ (s' + s) ∣ a * b) : digit (s' + s) (a * b) hab = digit s a ha * digit s' b hb := by
  rw [digit, digit, digit, ← map_mul]
  congr 1
  refine divPow_eq _ ?_
  conv_lhs => rw [divPow_spec s a ha, divPow_spec s' b hb]
  ring

/-- `π_n(HZ)`, completed at `2`. -/
def hzHomotopy (n : ℤ) : AddCommGrpCat.{0} := AddCommGrpCat.of (supp ℤ_[2] (n = 0))

/-- The filtration `2^s ℤ₂` of `π_*(HZ)`. -/
def hzFiltration (n : ℤ) (s : ℕ) : AddSubgroup (hzHomotopy n) :=
  (Ideal.span {(2 : ℤ_[2]) ^ s}).toAddSubgroup.comap (supp ℤ_[2] (n = 0)).subtype

theorem mem_hzFiltration {n : ℤ} {s : ℕ} {x : supp ℤ_[2] (n = 0)} :
    x ∈ hzFiltration n s ↔ (2 : ℤ_[2]) ^ s ∣ x.1 := Ideal.mem_span_singleton

/-- The product of `π_*(HZ)`. -/
def hzMul {a b c : ℤ} (h : a + b = c) : hzHomotopy a →+ hzHomotopy b →+ hzHomotopy c :=
  AddMonoidHom.mk' (fun x : supp ℤ_[2] (a = 0) => AddMonoidHom.mk' (fun y : supp ℤ_[2] (b = 0) =>
    (⟨x.1 * y.1, by
      rcases mem_supp.1 x.2 with ha | hx
      · rcases mem_supp.1 y.2 with hb | hy
        · exact mem_supp.2 (.inl (by omega))
        · rw [hy, mul_zero]; exact zero_mem _
      · rw [hx, zero_mul]; exact zero_mem _⟩ : supp ℤ_[2] (c = 0)))
    fun y z => Subtype.ext (mul_add _ _ _)) fun x z => AddMonoidHom.ext fun y =>
      Subtype.ext (add_mul _ _ _)

/-- The class `u h₀ˢ` of `2^s u`. -/
def hzClass (n : ℤ) (s : ℕ) : hzFiltration n s →+ ext exteriorRes s (-(-n - s)) :=
  AddMonoidHom.mk' (fun x => ⟨cochain s (digit s x.1.1 (mem_hzFiltration.1 x.2)), fun g hg => by
    have hn : n ≠ 0 := fun h => hg (by rw [deg_eq, h]; omega)
    have h0 : x.1.1 = 0 := (mem_supp.1 x.1.2).resolve_left hn
    have hd : digit s x.1.1 (mem_hzFiltration.1 x.2) = 0 :=
      (digit_eq_zero_iff _).2 (h0 ▸ dvd_zero _)
    rw [(cochain_eq_zero_iff s _).2 hd]
    rfl⟩) fun x y => Subtype.ext <|
    (congrArg (cochain s) (digit_add (mem_hzFiltration.1 x.2) (mem_hzFiltration.1 y.2) _)).trans
      (cochain_add s _ _)

theorem hzClass_ker (n : ℤ) (s : ℕ) :
    (hzClass n s).ker = (hzFiltration n (s + 1)).addSubgroupOf (hzFiltration n s) := by
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  refine Iff.trans ?_ ((digit_eq_zero_iff (mem_hzFiltration.1 x.2)).trans mem_hzFiltration.symm)
  exact Subtype.ext_iff.trans (cochain_eq_zero_iff s _)

theorem hzClass_surjective (n : ℤ) (s : ℕ) : Function.Surjective (hzClass n s) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨u, rfl⟩ := exists_eq_cochain s φ
  by_cases hn : n = 0
  · obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := 2)) u
    refine ⟨⟨(⟨2 ^ s * a, mem_supp.2 (.inl hn)⟩ : supp ℤ_[2] (n = 0)),
      mem_hzFiltration.2 (dvd_mul_right _ _)⟩, Subtype.ext (congrArg (cochain s) ?_)⟩
    rw [digit, divPow_eq _ rfl, ha]
  · refine ⟨0, Subtype.ext ((map_zero (hzClass n s)).symm ▸ ?_)⟩
    refine (cochain_ext ?_ : cochain s u = 0).symm
    exact hφ _ fun h => hn (by
      have e := (congrArg (Nat.cast : ℕ → ℤ) (deg_eq s TruncatedPolynomial.gen)).symm.trans h
      omega)

theorem smodEq_iff {x y : ℤ_[2]} {s : ℕ} :
    x ≡ y [SMOD (IsLocalRing.maximalIdeal ℤ_[2]) ^ s • (⊤ : Submodule ℤ_[2] ℤ_[2])] ↔
      (2 : ℤ_[2]) ^ s ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rfl

/-- The Adams spectral sequence of `HZ` at `2`, without its products. -/
def hzConvergent : ConvergentSpectralSequence (extTerm exteriorRes) hzHomotopy :=
  collapsingConvergent
    (fun p q hp => by
      cases p with
      | ofNat p => exact absurd hp (by simp)
      | negSucc p => exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit))
    hzFiltration
    (fun n => eq_top_iff.2 fun x _ => mem_hzFiltration.2 (by rw [pow_zero]; exact one_dvd _))
    (fun n s x hx => mem_hzFiltration.2 ((pow_dvd_pow 2 s.le_succ).trans (mem_hzFiltration.1 hx)))
    (fun n => eq_bot_iff.2 fun x hx => Subtype.ext <|
      IsHausdorff.haus (I := IsLocalRing.maximalIdeal ℤ_[2]) inferInstance _ fun s => by
        rw [smodEq_iff, sub_zero]
        exact mem_hzFiltration.1 (AddSubgroup.mem_iInf.1 hx s))
    (fun n x hx => by
      by_cases hn : n = 0
      · obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[2]) inferInstance
          (f := fun s => (show supp ℤ_[2] (n = 0) from x s).1) fun {a b} hab => by
            induction b, hab using Nat.le_induction with
            | base => rfl
            | succ b hab ih =>
              refine ih.trans (smodEq_iff.2 ?_).symm
              exact (pow_dvd_pow 2 hab).trans (mem_hzFiltration.1 (hx b))
        exact ⟨(⟨L, mem_supp.2 (.inl hn)⟩ : supp ℤ_[2] (n = 0)), fun s =>
          mem_hzFiltration.2 (smodEq_iff.1 (hL s).symm)⟩
      · exact ⟨0, fun s => by
          have h0 : x s = 0 :=
            Subtype.ext ((mem_supp.1 (show supp ℤ_[2] (n = 0) from x s).2).resolve_left hn)
          rw [h0, sub_zero]
          exact zero_mem _⟩)
    fun n s => (QuotientAddGroup.quotientAddEquivOfEq (hzClass_ker n s).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (hzClass_surjective n s))

/-- On the page `E₂` a class survives only to itself. -/
theorem SurvivesTo.eq_self {E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v}} {pq : ℤ × ℤ}
    {x : (E.page 2).X pq} {y : (E.page 2).X pq} (h : SurvivesTo E x 2 le_rfl y) : y = x := by
  have key (r : ℤ) (hr : 2 ≤ r) (y : (E.page r hr).X pq) (h : SurvivesTo E x r hr y)
      (e : r = 2) : HEq y x := by
    cases h with
    | start => exact HEq.rfl
    | next r hr c _ => omega
  exact eq_of_heq (key 2 le_rfl y h rfl)

theorem hzConvergent_represents_iff {n : ℤ} {s : ℕ} {φ : Cochain exteriorRes s}
    {x : hzHomotopy n} : Represents hzConvergent φ x ↔
      ∃ hx : x ∈ hzFiltration n s, (hzClass n s ⟨x, hx⟩).1 = φ := by
  constructor
  · rintro ⟨hφ, hx, h⟩
    exact ⟨hx, congrArg Subtype.val h.eq_self⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨(hzClass n s ⟨x, hx⟩).2, hx, .start⟩

/-- The Adams spectral sequence of `HZ` at `2`: `Ext(𝔽₂, 𝔽₂) = 𝔽₂[h₀] ⟹ π_*(HZ) = ℤ₂` over the
exterior algebra on `Sq¹`, in which `h₀ˢ` represents `2^s`. -/
def hzSpectralSequence : ExtSpectralSequence exteriorRes hzHomotopy hzMul where
  toConvergentSpectralSequence := hzConvergent
  represents_mul {a b c} h s s' φ ψ ψl x y hφ hψ := by
    obtain ⟨hx, rfl⟩ := hzConvergent_represents_iff.1 hφ
    obtain ⟨hy, rfl⟩ := hzConvergent_represents_iff.1 hψ
    have hx' := mem_hzFiltration.1 hx
    have hy' := mem_hzFiltration.1 hy
    have hxy : (2 : ℤ_[2]) ^ (s' + s) ∣ (show supp ℤ_[2] (a = 0) from x).1 *
        (show supp ℤ_[2] (b = 0) from y).1 := by
      rw [add_comm, pow_add]
      exact mul_dvd_mul hx' hy'
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    refine hzConvergent_represents_iff.2 ⟨mem_hzFiltration.2 hxy, ?_⟩
    exact (congrArg (cochain (s' + s)) (digit_mul hx' hy' hxy)).trans
      (yonedaProduct_cochain s s' _ _ ψl).symm

end HZ

end

end ComplementaryLemmas
