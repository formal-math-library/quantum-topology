import Canon.ClassicalLanglands.DModule.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.SymbolLocalization

/-!
# Characteristic loci on basic open subsets

For a quasi-coherent `D_X`-module on a smooth scheme in characteristic zero, finitely generated on
an affine open `U`, a good filtration of the sections over `U` induces one on a basic open
`D(g)`, and the annihilator of its graded module is the extension of that over `U`.

## Main results

* `ClassicalLanglands.isGoodFiltration_restrictedLevel`: good filtrations restrict.
* `ClassicalLanglands.symbolAnnihilator_restrictedLevel`: their annihilators extend.
* `ClassicalLanglands.characteristicLocus_basicOpen`: characteristic loci restrict.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
  {N : Type u} [AddCommGroup N] [Module (differentialOperatorsOn X U) N] {F : ℕ → AddSubgroup N}

variable (N) in
/-- A finitely generated module over the operators on a quasi-compact open has a good
filtration. -/
theorem exists_isGoodFiltration (hU : IsCompact (U : Set X.left))
    [Module.Finite (differentialOperatorsOn X U) N] :
    ∃ F : ℕ → AddSubgroup N, IsGoodFiltration (X := X) (U := U) F := by
  obtain ⟨r, m, hm⟩ := Module.Finite.exists_fin (R := differentialOperatorsOn X U) (M := N)
  refine ⟨fun q => AddSubgroup.closure
    {x | ∃ i, 0 ≤ q ∧ ∃ P ∈ orderFiltration X U (q - 0), x = P • m i}, fun x => ?_,
    r, m, fun _ => 0, fun q => rfl⟩
  obtain ⟨P, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (differentialOperatorsOn X U)).1
    (show x ∈ Submodule.span (differentialOperatorsOn X U) (Set.range m) from hm ▸ trivial)
  choose p hp using fun i => exists_isDifferentialOperatorLE X hU (P i)
  refine ⟨Finset.univ.sup p, sum_mem fun i _ => AddSubgroup.subset_closure
    ⟨i, Nat.zero_le _, P i, ?_, rfl⟩⟩
  exact orderFiltration_mono (Finset.le_sup (f := p) (Finset.mem_univ i)) (hp i)

/-- The characteristic locus is cut out by the annihilator of any good filtration. -/
theorem characteristicLocus_eq_zeroLocus_symbolAnnihilator
    (hF : IsGoodFiltration (X := X) (U := U) F) :
    characteristicLocus X U N =
      PrimeSpectrum.zeroLocus (symbolAnnihilator (X := X) (U := U) F : Set (SymbolRing X U)) := by
  ext 𝔭
  refine ⟨fun ⟨G, hG, hle⟩ => ?_, fun h => ⟨F, hF, h⟩⟩
  rw [zeroLocus_symbolAnnihilator_eq hF hG]
  exact hle

theorem generator_mem {r : ℕ} {m : Fin r → N} {d : Fin r → ℕ} (h : ∀ q, F q = AddSubgroup.closure
    {x | ∃ i, d i ≤ q ∧ ∃ P ∈ orderFiltration X U (q - d i), x = P • m i}) (i : Fin r) :
    m i ∈ F (d i) := by
  rw [h]
  exact AddSubgroup.subset_closure
    ⟨i, le_rfl, 1, orderFiltration_mono (Nat.zero_le _) one_mem_orderFiltration,
      (one_smul _ _).symm⟩

theorem smul_mem_extendByZero (hF : IsGoodFiltration (X := X) (U := U) F) {a : ℕ}
    {Q : differentialOperatorsOn X U} (hQ : Q ∈ orderFiltration X U a) {i : ℤ} {z : N}
    (hz : z ∈ extendByZero F i) : Q • z ∈ extendByZero F (a + i) := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [extendByZero_of_neg F hi, AddSubgroup.mem_bot] at hz
    rw [hz, smul_zero]
    exact zero_mem _
  · lift i to ℕ using hi
    rw [extendByZero_natCast] at hz
    rw [← Nat.cast_add, extendByZero_natCast]
    exact hF.smul_mem hQ hz

/-- An operator lowers a filtration as soon as it does so on generators. -/
theorem smul_mem_extendByZero_of_generators (hF : IsGoodFiltration (X := X) (U := U) F) {r : ℕ}
    {m : Fin r → N} {d : Fin r → ℕ} (h : ∀ q, F q = AddSubgroup.closure
      {x | ∃ i, d i ≤ q ∧ ∃ P ∈ orderFiltration X U (q - d i), x = P • m i})
    {p : ℕ} {P : differentialOperatorsOn X U} (hP : P ∈ orderFiltration X U p)
    (hm : ∀ i, P • m i ∈ extendByZero F ((p : ℤ) + d i - 1)) {q : ℕ} {x : N} (hx : x ∈ F q) :
    P • x ∈ extendByZero F ((p : ℤ) + q - 1) := by
  have hd : ∀ i, m i ∈ F (d i) := generator_mem h
  rw [h q] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, Q, hQ, rfl⟩ := hx
    have e : P • Q • m i = Q • P • m i + (P * Q - Q * P) • m i := by
      rw [sub_smul, mul_smul, mul_smul, add_sub_cancel]
    rw [e]
    refine add_mem ?_ ?_
    · have h1 := smul_mem_extendByZero hF hQ (hm i)
      rwa [show ((q - d i : ℕ) : ℤ) + ((p : ℤ) + d i - 1) = (p : ℤ) + q - 1 by omega] at h1
    · have hc := (orderFiltration_isCommutatorFiltration (X := X) (U := U)).commutator_mem hP hQ
      cases hs : p + (q - d i) with
      | zero =>
        rw [hs] at hc
        rw [(hc : P * Q - Q * P = 0), zero_smul]
        exact zero_mem _
      | succ s =>
        rw [hs] at hc
        have h1 := hF.smul_mem (hc : P * Q - Q * P ∈ orderFiltration X U s) (hd i)
        rwa [← extendByZero_natCast F,
          show ((s + d i : ℕ) : ℤ) = (p : ℤ) + q - 1 by omega] at h1
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

end Ring

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens} (g : Γ(X.left, U))

/-- The filtration on sections over `D(g)` with the restrictions of the given generators. -/
def restrictedLevel {r : ℕ} (m : Fin r → sectionsModule X M U) (d : Fin r → ℕ) (q : ℕ) :
    AddSubgroup (sectionsModule X M (X.left.basicOpen g)) :=
  AddSubgroup.closure {y | ∃ i, d i ≤ q ∧ ∃ Q ∈ orderFiltration X (X.left.basicOpen g) (q - d i),
    y = Q • restrictModule X M (X.left.basicOpen_le g) (m i)}

variable {g} {F : ℕ → AddSubgroup (sectionsModule X M U)} {r : ℕ}
  {m : Fin r → sectionsModule X M U} {d : Fin r → ℕ}
  (h : ∀ q, F q = AddSubgroup.closure
    {x | ∃ i, d i ≤ q ∧ ∃ P ∈ orderFiltration X U (q - d i), x = P • m i})

include h in
theorem mulOn_smul_restrictModule_mem_restrictedLevel (v : Γ(X.left, X.left.basicOpen g)) {q : ℕ}
    {x : sectionsModule X M U} (hx : x ∈ F q) :
    mulOn X _ v • restrictModule X M (X.left.basicOpen_le g) x ∈ restrictedLevel g m d q := by
  rw [h q] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, P, hP, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨i, hi,
      mulOn X _ v * restrictOperators X (X.left.basicOpen_le g) P,
      mulOn_mul_mem_orderFiltration v (restrictOperators_mem_orderFiltration X _ hP), ?_⟩
    rw [restrictModule_smul, smul_smul]
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, smul_neg]; exact neg_mem hx

include h in
theorem restrictModule_mem_restrictedLevel {q : ℕ} {x : sectionsModule X M U} (hx : x ∈ F q) :
    restrictModule X M (X.left.basicOpen_le g) x ∈ restrictedLevel g m d q := by
  have := mulOn_smul_restrictModule_mem_restrictedLevel (g := g) h 1 hx
  rwa [map_one, one_smul] at this

include h in
/-- Good filtrations restrict to basic open subsets. -/
theorem isGoodFiltration_restrictedLevel (hM : isQuasicoherentDModule X M) (hU : IsAffineOpen U)
    (hF : IsGoodFiltration (X := X) (U := U) F) :
    IsGoodFiltration (X := X) (U := X.left.basicOpen g) (restrictedLevel g m d) := by
  refine ⟨fun y => ?_, r, fun i => restrictModule X M (X.left.basicOpen_le g) (m i), d,
    fun q => rfl⟩
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g y
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g j
  obtain ⟨q, hq⟩ := hF.1 t
  refine ⟨q, ?_⟩
  have := mulOn_smul_restrictModule_mem_restrictedLevel (g := g) h v hq
  rwa [ht, mulOn_smul_smul, hv, map_one, one_smul] at this

variable [CharZero k] [Smooth X.hom]

include h in
/-- An element of the restricted filtration is, up to a power of `g`, the restriction of an
element of the filtration. -/
theorem exists_restrictModule_eq_of_mem_restrictedLevel (hU : IsAffineOpen U) {q : ℕ}
    {y : sectionsModule X M (X.left.basicOpen g)} (hy : y ∈ restrictedLevel g m d q) :
    ∃ j : ℕ, ∃ t ∈ F q, restrictModule X M (X.left.basicOpen_le g) t =
      mulOn X _ (restrictSections X (X.left.basicOpen_le g) g ^ j) • y := by
  have hmul : ∀ (a : Γ(X.left, U)) {x}, x ∈ F q → mulOn X U a • x ∈ F q := by
    intro a x hx
    rw [h q] at hx ⊢
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, P, hP, rfl⟩ := hx
      exact AddSubgroup.subset_closure
        ⟨i, hi, mulOn X U a * P, mulOn_mul_mem_orderFiltration a hP, smul_smul _ _ _⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact neg_mem hx
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, Q, hQ, rfl⟩ := hy
    obtain ⟨j, P, hP, he⟩ := exists_restrictOperators_eq_pow_mul hU g hQ
    refine ⟨j, P • m i, ?_, ?_⟩
    · rw [h q]
      exact AddSubgroup.subset_closure ⟨i, hi, P, hP, rfl⟩
    · rw [restrictModule_smul, he, mul_smul]
  | zero => exact ⟨0, 0, zero_mem _, by rw [map_zero, smul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨i, z, hz, hza⟩ := ha
    obtain ⟨i', z', hz', hzb⟩ := hb
    exact ⟨i + i', mulOn X U (g ^ i') • z + mulOn X U (g ^ i) • z',
      add_mem (hmul _ hz) (hmul _ hz'), restrictModule_add_pow_smul g i i' z z' a b hza hzb⟩
  | neg a _ ha =>
    obtain ⟨i, z, hz, hza⟩ := ha
    exact ⟨i, -z, neg_mem hz, by rw [map_neg, hza, smul_neg]⟩

include h in
/-- A section whose restriction has lower degree has it after multiplying by a power of `g`. -/
theorem exists_pow_smul_mem_extendByZero (hM : isQuasicoherentDModule X M) (hU : IsAffineOpen U)
    (hF : IsGoodFiltration (X := X) (U := U) F) {i : ℤ} {z : sectionsModule X M U}
    (hz : restrictModule X M (X.left.basicOpen_le g) z ∈
      extendByZero (restrictedLevel g m d) i) :
    ∃ K : ℕ, mulOn X U (g ^ K) • z ∈ extendByZero F i := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [extendByZero_of_neg _ hi, AddSubgroup.mem_bot] at hz
    obtain ⟨K, hK⟩ := exists_pow_smul_eq_zero hM hU g z hz
    exact ⟨K, hK ▸ zero_mem _⟩
  · lift i to ℕ using hi
    rw [extendByZero_natCast] at hz
    obtain ⟨j, t, ht, he⟩ := exists_restrictModule_eq_of_mem_restrictedLevel h hU hz
    obtain ⟨l, hl⟩ := exists_pow_smul_eq_zero hM hU g (mulOn X U (g ^ j) • z - t) (by
      rw [map_sub, restrictModule_pow_smul, he, sub_self])
    refine ⟨l + j, ?_⟩
    rw [extendByZero_natCast, pow_add, ← mulOn_smul_smul]
    rw [smul_sub, sub_eq_zero] at hl
    rw [hl]
    simpa using hF.smul_mem (mulOn_mem_orderFiltration (g ^ l)) ht

include h in
theorem symbolAnnihilator_restrictedLevel_le (hM : isQuasicoherentDModule X M)
    (hU : IsAffineOpen U) (hF : IsGoodFiltration (X := X) (U := U) F) :
    symbolAnnihilator (X := X) (U := X.left.basicOpen g) (restrictedLevel g m d) ≤
      (symbolAnnihilator (X := X) (U := U) F).map
        (restrictSymbols X (X.left.basicOpen_le g)) := by
  have hG := isGoodFiltration_restrictedLevel (g := g) h hM hU hF
  refine Ideal.span_le.2 ?_
  rintro _ ⟨p, Q, hQ, hann, rfl⟩
  obtain ⟨j, P, hP, he⟩ := exists_restrictOperators_eq_pow_mul hU g hQ
  have hgen : ∀ i, ∃ K, mulOn X U (g ^ K) • (P • m i) ∈ extendByZero F ((p : ℤ) + d i - 1) := by
    intro i
    refine exists_pow_smul_mem_extendByZero h hM hU hF ?_
    rw [restrictModule_smul, he, mul_smul]
    have h1 := hann (d i) _ (restrictModule_mem_restrictedLevel h (g := g) (generator_mem h i))
    simpa using smul_mem_extendByZero hG (mulOn_mem_orderFiltration
      (restrictSections X (X.left.basicOpen_le g) g ^ j)) h1
  choose K hK using hgen
  let K₀ := Finset.univ.sup K
  have hP' : mulOn X U (g ^ K₀) * P ∈ orderFiltration X U p :=
    mulOn_mul_mem_orderFiltration _ hP
  have hmem : principalSymbol (mulOn X U (g ^ K₀) * P) hP' ∈
      symbolAnnihilator (X := X) (U := U) F := by
    refine Ideal.subset_span ⟨p, _, hP', fun q x hx => ?_, rfl⟩
    refine smul_mem_extendByZero_of_generators hF h hP' (fun i => ?_) hx
    rw [mul_smul, ← Nat.sub_add_cancel (show K i ≤ K₀ from Finset.le_sup (Finset.mem_univ i)),
      pow_add, ← mulOn_smul_smul]
    simpa using smul_mem_extendByZero hF (mulOn_mem_orderFiltration (g ^ (K₀ - K i))) (hK i)
  have h2 := Ideal.mem_map_of_mem (restrictSymbols X (X.left.basicOpen_le g)) hmem
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g (K₀ + j)
  have h3 := Ideal.mul_mem_left _ (functionSymbol X _ v) h2
  rw [restrictSymbols_principalSymbol, functionSymbol_mul_principalSymbol] at h3
  refine Eq.mpr (congrArg (· ∈ _) (principalSymbol_congr rfl hQ _ ?_)) h3
  rw [map_mul (restrictOperators X _), restrictOperators_mulOn, he, map_pow, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul,
    mul_assoc v, ← pow_add, hv, map_one, one_mul]

include h in
omit [CharZero k] [Smooth X.hom] in
theorem map_symbolAnnihilator_le_restrictedLevel (hM : isQuasicoherentDModule X M)
    (hU : IsAffineOpen U) (hF : IsGoodFiltration (X := X) (U := U) F) :
    (symbolAnnihilator (X := X) (U := U) F).map (restrictSymbols X (X.left.basicOpen_le g)) ≤
      symbolAnnihilator (X := X) (U := X.left.basicOpen g) (restrictedLevel g m d) := by
  have hG := isGoodFiltration_restrictedLevel (g := g) h hM hU hF
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ ⟨p, P, hP, hann, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, restrictSymbols_principalSymbol]
  refine Ideal.subset_span ⟨p, _, _, fun q y hy =>
    smul_mem_extendByZero_of_generators hG (fun _ => rfl)
      (restrictOperators_mem_orderFiltration X _ hP) (fun i => ?_) hy, rfl⟩
  have h1 := hann (d i) (m i) (generator_mem h i)
  rw [← restrictModule_smul]
  rcases lt_or_ge ((p : ℤ) + d i - 1) 0 with hn | hn
  · rw [extendByZero_of_neg F hn, AddSubgroup.mem_bot] at h1
    rw [h1, map_zero]
    exact zero_mem _
  · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hs] at h1 ⊢
    rw [extendByZero_natCast] at h1
    exact (extendByZero_natCast (restrictedLevel g m d) s).ge
      (restrictModule_mem_restrictedLevel h h1)

include h in
/-- The annihilator of the restricted filtration is the extension of the annihilator. -/
theorem symbolAnnihilator_restrictedLevel (hM : isQuasicoherentDModule X M) (hU : IsAffineOpen U)
    (hF : IsGoodFiltration (X := X) (U := U) F) :
    symbolAnnihilator (X := X) (U := X.left.basicOpen g) (restrictedLevel g m d) =
      (symbolAnnihilator (X := X) (U := U) F).map
        (restrictSymbols X (X.left.basicOpen_le g)) :=
  le_antisymm (symbolAnnihilator_restrictedLevel_le h hM hU hF)
    (map_symbolAnnihilator_le_restrictedLevel h hM hU hF)

omit h in
/-- The characteristic locus over a basic open is the part of that over the affine open. -/
theorem characteristicLocus_basicOpen (hM : isQuasicoherentDModule X M) (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) [Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U)] :
    characteristicLocus X (X.left.basicOpen g) (sectionsModule X M (X.left.basicOpen g)) =
      PrimeSpectrum.comap (restrictSymbols X (X.left.basicOpen_le g)) ⁻¹'
        characteristicLocus X U (sectionsModule X M U) := by
  obtain ⟨F, hF⟩ := exists_isGoodFiltration (sectionsModule X M U) hU.isCompact
  obtain ⟨r, m, d, h⟩ := hF.2
  rw [characteristicLocus_eq_zeroLocus_symbolAnnihilator
      (isGoodFiltration_restrictedLevel (g := g) h hM hU hF),
    characteristicLocus_eq_zeroLocus_symbolAnnihilator hF,
    symbolAnnihilator_restrictedLevel h hM hU hF, PrimeSpectrum.preimage_comap_zeroLocus,
    Ideal.map, PrimeSpectrum.zeroLocus_span]

/-- The part of dimension `i` is smooth of relative dimension `i`. -/
theorem ProperComparison.smoothOfRelativeDimension_dimensionLocus {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (i : ℕ) :
    SmoothOfRelativeDimension i ((dimensionLocus X i).ι ≫ X.hom) := by
  let D := dimensionLocus X i
  have h : ∀ z : D.toScheme, ∃ U : X.left.Opens,
      z.1 ∈ U ∧ SmoothOfRelativeDimension i (U.ι ≫ X.hom) := fun z => by
    obtain ⟨U, hU, hzU⟩ := Opens.mem_sSup.1 z.2
    exact ⟨U, hzU, hU⟩
  choose U hzU hU using h
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} i) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension.{u, u} i))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension i)
    (fun z => D.ι ⁻¹ᵁ U z) (eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ⟨z, hzU z⟩) fun z => ?_
  rw [← morphismRestrict_ι_assoc]
  have h := smoothOfRelativeDimension_comp (n := 0) (m := i) (D.ι ∣_ U z) (hg := hU z)
    ((U z).ι ≫ X.hom)
  rwa [Nat.zero_add] at h

end ClassicalLanglands
