import Canon.AlgebraicGeometry.Birational.PositiveVariety
import Canon.AlgebraicGeometry.Group.CartierDualTorus
import Canon.AlgebraicGeometry.Group.PositiveFunction
import Canon.Lemmas.AlgebraicGeometry.PositiveChart
import Canon.Models.PositiveSchemeCharts
import Canon.Models.ShearedPlane

/-!
# Tests for positive varieties and their positive semifields

* General facts. The first law in the form of the source: an open set of the torus of a chart
  contains the complement of the divisor of a positive rational function if and only if it
  contains the locus where some non-empty sum of characters does not vanish. The sums of
  characters of a chart are injective; the positive semifield does not depend on the chart, is
  closed under sums, products and inverses, contains the positive integers and the non-empty
  sums of characters of every chart, and does not contain zero; the rational functions of a
  positive variety form a field.
* Example: a split torus with its identity chart. Its positive rational functions are the
  quotients of two non-empty sums of characters. On the multiplicative group, with coordinate
  `x`: the functions `x + 1`, `1 / (x + 1)` and `x / 2` are positive; `x - 1`, `-x` and `0`
  are not.
* Example: the torus with two charts, the identity and the translation by a rational point
  with positive coordinates, such as `x ↦ 2 x` on the multiplicative group; the positive
  semifield is the one of the identity chart.
* Links. The torus is the scheme given by Cartier duality, and its positive rational functions
  are the positive rational functions of the torus over the integers, the smallest set which
  contains the characters and is closed under sums, products and inverses.
* Non-examples: the identity and the translation `x ↦ -x` of the multiplicative group are not
  two charts of a positive atlas; the inclusion of the multiplicative group without its unit
  point is not a chart of a positive atlas, as every chart of a positive variety is defined at
  the unit point of its torus.
* Example with transition maps which are not monomial: the complement of the curve `1 + x = 0`
  in the two-dimensional torus, with the charts of coordinates `x` and `y (1 + x) ^ s` for the
  integers `s`. In the chart `0` the coordinate `y (1 + x)` of the chart `1` is the sum of
  characters `y + x y`, which is not a multiple of a character; in the chart `1` the coordinate
  `y` of the chart `0` is the quotient of `y (1 + x)` by `1 + x`. The difference `x y` of the
  two coordinates is a positive rational function on this variety, and `-x y` is not.
* The structure map. A scheme has at most one morphism to the spectrum of `ℚ`, so that the
  structure map of a positive variety is a property of its scheme; it makes every positive
  integer an invertible regular function.
* Link with `PositiveScheme`, the form of the same passage with charts from the standard torus
  `𝔾_m^n` and quotients of Laurent polynomials with non-negative rational coefficients: a
  positive scheme is a positive variety with the same charts, the two positive semifields are
  the same set of rational functions, and every positive variety whose charts are from standard
  tori of one rank is the positive variety of a positive scheme.
-/

namespace AlgebraicGeometry.PositiveVarietySanity

open CategoryTheory AddMonoidAlgebra PositiveChart Opposite

section General

variable (X : PositiveVariety)

/-- The rational function of a sum of characters in a chart is the pullback of the sum, a
regular function on the torus, by the inverse of the chart. -/
theorem characterSum_eq {Λ : Type} [AddCommGroup Λ] {Y : Scheme.{0}} [IrreducibleSpace Y]
    (ψ : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).PartialIso Y) :
    ψ.characterSum = ψ.coordinateHom.comp (ratSum Λ) :=
  rfl

/-- A sum of characters of the torus of a chart is determined by its rational function on the
variety. -/
theorem characterSum_injective (α : X.Chart) : Function.Injective (X.chart α).characterSum :=
  chartSum_injective (X.chart α)

/-- The rational functions of a positive variety form a field. -/
theorem isField_functionField : IsField X.scheme.functionField :=
  haveI := isDomain_rat (X.Lattice (Classical.arbitrary X.Chart))
  Scheme.PartialIso.isField_functionField
    (A := CommRingCat.of (AddMonoidAlgebra ℚ (X.Lattice (Classical.arbitrary X.Chart))))
    (X.chart (Classical.arbitrary X.Chart))

/-- Every chart of a positive variety is defined at the unit point of its torus, the point at
which every character takes the value `1`: no non-empty sum of characters vanishes there. -/
theorem unitPoint_mem_domain (α : X.Chart) :
    unitPoint (X.Lattice α) ∈ (X.chart α).toRationalMap.domain := by
  obtain ⟨g, hg, h⟩ := X.exists_basicOpen_le_domain α
  exact h (unitPoint_mem_basicOpen_ratSum hg)

/-- **Regular outside a positive divisor.** On the torus of a chart, an open set contains the
complement of the divisor of a positive rational function `a / b`, the locus where neither of
the non-empty sums of characters `a` and `b` vanishes, if and only if it contains the locus
where some non-empty sum of characters does not vanish. The first law of a positive variety is
stated in the second form, for the domain of the chart. -/
theorem exists_basicOpen_inf_le_iff (α : X.Chart)
    (U : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ (X.Lattice α)))).Opens) :
    (∃ a b : AddMonoidAlgebra ℕ (X.Lattice α), a ≠ 0 ∧ b ≠ 0 ∧
        PrimeSpectrum.basicOpen (mapRingHom (X.Lattice α) (Nat.castRingHom ℚ) a) ⊓
          PrimeSpectrum.basicOpen (mapRingHom (X.Lattice α) (Nat.castRingHom ℚ) b) ≤ U) ↔
      ∃ g : AddMonoidAlgebra ℕ (X.Lattice α), g ≠ 0 ∧
        PrimeSpectrum.basicOpen (mapRingHom (X.Lattice α) (Nat.castRingHom ℚ) g) ≤ U := by
  have := isDomain_rat (X.Lattice α)
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a * b, fun h0 => ?_, ?_⟩
    · have h1 : ratSum (X.Lattice α) a * ratSum (X.Lattice α) b = 0 := by
        rw [← map_mul, h0, map_zero]
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact ha (ratSum_injective _ (by rw [h2, map_zero]))
      · exact hb (ratSum_injective _ (by rw [h2, map_zero]))
    · rw [map_mul, PrimeSpectrum.basicOpen_mul]
      exact h
  · rintro ⟨g, hg, h⟩
    refine ⟨g, 1, hg, one_ne_zero, ?_⟩
    rw [map_one, PrimeSpectrum.basicOpen_one, inf_top_eq]
    exact h

/-- **The chart does not matter.** A rational function is positive if and only if it is, in
every chart, a quotient of two non-empty sums of characters. -/
theorem mem_positiveSemifield_iff_forall (f : X.scheme.functionField) :
    f ∈ X.positiveSemifield ↔ ∀ α : X.Chart, ∃ a b : AddMonoidAlgebra ℕ (X.Lattice α),
      a ≠ 0 ∧ b ≠ 0 ∧ f * (X.chart α).characterSum b = (X.chart α).characterSum a := by
  constructor
  · rintro ⟨β, hf⟩ α
    exact IsQuotient.trans (σ := (X.chart α).characterSum) (τ := (X.chart β).characterSum)
      (fun v => X.exists_characterSum_mul_eq α β v) hf
  · intro h
    exact ⟨Classical.arbitrary X.Chart, h _⟩

/-- The non-empty sums of characters of the torus of a chart are positive. -/
theorem characterSum_mem (α : X.Chart) {a : AddMonoidAlgebra ℕ (X.Lattice α)} (ha : a ≠ 0) :
    (X.chart α).characterSum a ∈ X.positiveSemifield :=
  ⟨α, isQuotient_map ha⟩

/-- The constant function `1` is positive. -/
theorem one_mem : (1 : X.scheme.functionField) ∈ X.positiveSemifield :=
  ⟨Classical.arbitrary X.Chart, isQuotient_one⟩

/-- The sum of two positive rational functions is positive. -/
theorem add_mem {f g : X.scheme.functionField} (hf : f ∈ X.positiveSemifield)
    (hg : g ∈ X.positiveSemifield) : f + g ∈ X.positiveSemifield := by
  obtain ⟨α, hf⟩ := hf
  exact ⟨α, IsQuotient.add hf ((mem_positiveSemifield_iff_forall X g).1 hg α)⟩

/-- The product of two positive rational functions is positive. -/
theorem mul_mem {f g : X.scheme.functionField} (hf : f ∈ X.positiveSemifield)
    (hg : g ∈ X.positiveSemifield) : f * g ∈ X.positiveSemifield := by
  obtain ⟨α, hf⟩ := hf
  exact ⟨α, IsQuotient.mul hf ((mem_positiveSemifield_iff_forall X g).1 hg α)⟩

/-- **Zero is not positive.** -/
theorem zero_notMem : (0 : X.scheme.functionField) ∉ X.positiveSemifield := by
  rintro ⟨α, hf⟩
  have : Nontrivial X.scheme.functionField := (isField_functionField X).nontrivial
  exact IsQuotient.ne_zero (characterSum_injective X α) hf rfl

/-- A positive rational function has an inverse, which is positive: the positive rational
functions form a semifield. -/
theorem exists_inv_mem {f : X.scheme.functionField} (hf : f ∈ X.positiveSemifield) :
    ∃ g ∈ X.positiveSemifield, f * g = 1 := by
  have hf0 : f ≠ 0 := fun h => zero_notMem X (h ▸ hf)
  obtain ⟨g, hg⟩ := (isField_functionField X).mul_inv_cancel hf0
  obtain ⟨α, hf⟩ := hf
  exact ⟨g, ⟨α, IsQuotient.of_mul_eq_one hf hg⟩, hg⟩

/-- The quotient of two positive rational functions is positive. -/
theorem mem_of_mul_mem {f g h : X.scheme.functionField} (hg : g ∈ X.positiveSemifield)
    (hh : h ∈ X.positiveSemifield) (e : f * g = h) : f ∈ X.positiveSemifield := by
  obtain ⟨α, hg⟩ := hg
  exact ⟨α, IsQuotient.of_mul_eq hg ((mem_positiveSemifield_iff_forall X h).1 hh α) e⟩

/-- The positive integers are positive rational functions. -/
theorem natCast_mem (n : ℕ) : ((n + 1 : ℕ) : X.scheme.functionField) ∈ X.positiveSemifield := by
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one]
    exact one_mem X
  | succ n ih =>
    rw [Nat.cast_succ]
    exact add_mem X ih (one_mem X)

/-- The opposite of a positive rational function is not positive: there is no subtraction. -/
theorem neg_notMem {f : X.scheme.functionField} (hf : f ∈ X.positiveSemifield) :
    -f ∉ X.positiveSemifield := fun h =>
  zero_notMem X (by simpa using add_mem X hf h)

end General

section Torus

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

attribute [local instance] isIntegral_ratTorus

/-- **Example.** The split torus over `ℚ` with group of characters `Λ`, the spectrum of `ℚ[Λ]`,
is a positive variety: its atlas has one chart, the identity. -/
noncomputable def torus : PositiveVariety where
  scheme := Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ Λ)))
  Chart := Unit
  Lattice := fun _ => Λ
  chart := fun _ => Scheme.PartialIso.refl _
  exists_basicOpen_le_domain := fun _ =>
    ⟨1, one_ne_zero, le_top.trans (Scheme.PartialIso.source_le_domain
      (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)))))⟩
  exists_characterSum_mul_eq := fun _ _ v =>
    ⟨single v 1, 1, single_ne_zero.2 one_ne_zero, one_ne_zero, by rw [map_one, mul_one]⟩

/-- On the torus, the positive rational functions are those of its one chart. -/
theorem mem_positiveSemifield_torus_iff_isQuotient
    (f : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField) :
    f ∈ (torus Λ).positiveSemifield ↔
      IsQuotient (chartSum (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)))))
        f :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- The positive rational functions on the torus are the quotients of two non-empty sums of
characters with natural numbers as coefficients. -/
theorem mem_positiveSemifield_torus_iff
    (f : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField) :
    f ∈ (torus Λ).positiveSemifield ↔ ∃ a b : AddMonoidAlgebra ℕ Λ, a ≠ 0 ∧ b ≠ 0 ∧
      f * regular Λ (ratSum Λ b) = regular Λ (ratSum Λ a) := by
  rw [mem_positiveSemifield_torus_iff_isQuotient]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ha, hb, by rw [← chartSum_refl, ← chartSum_refl]; exact h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ha, hb, by rw [← chartSum_refl, ← chartSum_refl] at h; exact h⟩

/-- The characters of the torus are positive rational functions. -/
theorem regular_single_mem_torus (v : Λ) :
    regular Λ (single v 1) ∈ (torus Λ).positiveSemifield :=
  (mem_positiveSemifield_torus_iff_isQuotient Λ _).2 (isQuotient_refl_regular_single v one_pos)

/-- A regular function on the torus which is positive has a positive value at the unit point
of the torus, where every character takes the value `1`. -/
theorem unitValue_pos_of_mem_torus {c : AddMonoidAlgebra ℚ Λ}
    (h : regular Λ c ∈ (torus Λ).positiveSemifield) : 0 < unitValue Λ c :=
  unitValue_pos_of_isQuotient ((mem_positiveSemifield_torus_iff_isQuotient Λ _).1 h)

/-- **Non-example.** The difference of two characters of the torus is not positive: it
vanishes at the unit point. -/
theorem regular_single_sub_single_notMem_torus (v w : Λ) :
    regular Λ (single v 1) - regular Λ (single w 1) ∉ (torus Λ).positiveSemifield := fun h => by
  rw [← map_sub] at h
  have h1 := unitValue_pos_of_mem_torus Λ h
  rw [map_sub, unitValue_single, unitValue_single] at h1
  linarith

end Torus

section MultiplicativeGroup

attribute [local instance] isIntegral_ratTorus

/-- The coordinate `x` of the multiplicative group over `ℚ`, the torus with group of
characters `ℤ`, as a rational function. -/
noncomputable def coordinate : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ))).functionField :=
  regular ℤ (single 1 1)

/-- **Example.** On the multiplicative group, the function `x + 1` is positive. -/
theorem coordinate_add_one_mem : coordinate + 1 ∈ (torus ℤ).positiveSemifield :=
  add_mem (torus ℤ) (regular_single_mem_torus ℤ 1) (one_mem (torus ℤ))

/-- **Example.** On the multiplicative group, the function `1 / (x + 1)` is positive. -/
theorem exists_inv_coordinate_add_one_mem :
    ∃ g : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ))).functionField,
      g ∈ (torus ℤ).positiveSemifield ∧ (coordinate + 1) * g = 1 :=
  exists_inv_mem (torus ℤ) coordinate_add_one_mem

/-- **Example.** On the multiplicative group, the function `x / 2` is positive. -/
theorem half_coordinate_mem :
    regular ℤ (single 1 (1 / 2)) ∈ (torus ℤ).positiveSemifield :=
  (mem_positiveSemifield_torus_iff_isQuotient ℤ _).2
    (isQuotient_refl_regular_single 1 (by norm_num))

/-- **Non-example.** On the multiplicative group, the function `x - 1` is not positive. -/
theorem coordinate_sub_one_notMem : coordinate - 1 ∉ (torus ℤ).positiveSemifield := by
  have h := regular_single_sub_single_notMem_torus ℤ 1 0
  rwa [← AddMonoidAlgebra.one_def, map_one] at h

/-- **Non-example.** On the multiplicative group, the function `-x` is not positive. -/
theorem neg_coordinate_notMem : -coordinate ∉ (torus ℤ).positiveSemifield :=
  neg_notMem (torus ℤ) (regular_single_mem_torus ℤ 1)

/-- **Non-example.** On the multiplicative group, zero is not positive. -/
theorem zero_notMem_torus :
    (0 : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ))).functionField) ∉
      (torus ℤ).positiveSemifield :=
  zero_notMem (torus ℤ)

end MultiplicativeGroup

section TwoCharts

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

attribute [local instance] isIntegral_ratTorus

/-- **Example.** The torus with two charts: the identity and the translation by a rational
point `u` whose coordinates `u v` are positive. The transition map multiplies each character
by a positive rational number, a quotient of two positive integers. -/
noncomputable def scaledTorus (u : Multiplicative Λ →* ℚˣ) (hu : ∀ v, 0 < ((u v : ℚˣ) : ℚ)) :
    PositiveVariety where
  scheme := Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ Λ)))
  Chart := Bool
  Lattice := fun _ => Λ
  chart := fun i => bif i then scaleChart u else Scheme.PartialIso.refl _
  exists_basicOpen_le_domain := fun i => by
    refine ⟨1, one_ne_zero, le_top.trans ?_⟩
    cases i
    · exact Scheme.PartialIso.source_le_domain
        (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))))
    · exact Scheme.PartialIso.source_le_domain (scaleChart u)
  exists_characterSum_mul_eq := fun i j v => by
    cases i <;> cases j
    · exact isQuotient_map (single_ne_zero.2 one_ne_zero)
    · change IsQuotient (chartSum (Scheme.PartialIso.refl _)) (chartSum (scaleChart u) _)
      rw [chartSum_scaleChart, ratSum_single, scaleHom_single]
      refine isQuotient_refl_regular_single v (mul_pos ?_ (by norm_num))
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      exact inv_pos.2 (hu _)
    · change IsQuotient (chartSum (scaleChart u)) (chartSum (Scheme.PartialIso.refl _) _)
      rw [chartSum_refl, ratSum_single]
      exact isQuotient_scaleChart_regular_single u hu v (by norm_num)
    · exact isQuotient_map (single_ne_zero.2 one_ne_zero)

/-- The second chart does not change the positive semifield of the torus. -/
theorem positiveSemifield_scaledTorus (u : Multiplicative Λ →* ℚˣ)
    (hu : ∀ v, 0 < ((u v : ℚˣ) : ℚ)) :
    (scaledTorus Λ u hu).positiveSemifield = (torus Λ).positiveSemifield := by
  ext f
  constructor
  · intro h
    exact (mem_positiveSemifield_torus_iff_isQuotient Λ f).2
      ((mem_positiveSemifield_iff_forall (scaledTorus Λ u hu) f).1 h false)
  · intro h
    exact ⟨false, (mem_positiveSemifield_torus_iff_isQuotient Λ f).1 h⟩

/-- The rational point of the multiplicative group with coordinate `2`. -/
noncomputable def twoChar : Multiplicative ℤ →* ℚˣ :=
  zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)

theorem twoChar_pos (v : Multiplicative ℤ) : 0 < ((twoChar v : ℚˣ) : ℚ) := by
  rw [twoChar, zpowersHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  exact zpow_pos two_pos _

/-- **Example.** The multiplicative group with the two charts `x` and `2 x` is a positive
variety; in the second chart the coordinate `x` is the positive function `x / 2`. -/
theorem characterSum_scaleChart_twoChar :
    (scaleChart twoChar).characterSum (single (1 : ℤ) 1) = regular ℤ (single 1 (1 / 2)) := by
  change chartSum (scaleChart twoChar) (single 1 1) = _
  rw [chartSum_scaleChart, ratSum_single, scaleHom_single]
  congr 2
  simp [twoChar]

/-- **Non-example.** The identity and the translation `x ↦ -x` of the multiplicative group are
not two charts of a positive atlas: the coordinate of the second chart is the function `-x`,
which is not a quotient of two non-empty sums of characters of the first chart. -/
theorem not_exists_characterSum_scaleChart_signChar :
    ¬ ∃ a b : AddMonoidAlgebra ℕ ℤ, a ≠ 0 ∧ b ≠ 0 ∧
      (scaleChart signChar).characterSum (single 1 1) *
          (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ)))).characterSum b =
        (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ)))).characterSum a :=
  fun h => not_isQuotient_refl_neg_coordinate (chartSum_scaleChart_signChar ▸ h)

/-- **Example and non-example.** The torus with the identity and the translation by a rational
point `u` as its two charts is a positive variety if and only if the coordinates of `u` are
positive: the transition map multiplies the character `v` by the number `u v`. -/
theorem exists_eq_mk_scaleChart_iff (u : Multiplicative Λ →* ℚˣ) :
    (∃ (X : PositiveVariety) (h₁ : _) (h₂ : _), X =
      { scheme := Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))
        structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ Λ)))
        Chart := Bool
        Lattice := fun _ => Λ
        chart := fun i => bif i then scaleChart u else Scheme.PartialIso.refl _
        exists_basicOpen_le_domain := h₁
        exists_characterSum_mul_eq := h₂ }) ↔ ∀ v, 0 < ((u v : ℚˣ) : ℚ) := by
  refine ⟨?_, fun hu => ⟨scaledTorus Λ u hu, _, _, rfl⟩⟩
  rintro ⟨_, -, h₂, -⟩ v
  have h : IsQuotient (chartSum (Scheme.PartialIso.refl _))
      (chartSum (scaleChart u) (single v.toAdd 1)) := h₂ false true v.toAdd
  rw [chartSum_scaleChart, ratSum_single, scaleHom_single] at h
  have h1 := unitValue_pos_of_isQuotient h
  rw [unitValue_single, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Nat.cast_one, mul_one,
    inv_pos] at h1
  exact h1

/-- **Non-example.** The multiplicative group with the two charts `x` and `-x` is not a
positive variety: the transition map `x ↦ -x` is not positive. -/
theorem not_exists_eq_mk_scaleChart_signChar :
    ¬ ∃ (X : PositiveVariety) (h₁ : _) (h₂ : _), X =
      { scheme := Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ))
        structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ ℤ)))
        Chart := Bool
        Lattice := fun _ => ℤ
        chart := fun i => bif i then scaleChart signChar else Scheme.PartialIso.refl _
        exists_basicOpen_le_domain := h₁
        exists_characterSum_mul_eq := h₂ } := fun h => by
  have h1 := (exists_eq_mk_scaleChart_iff ℤ signChar).1 h (.ofAdd 1)
  simp only [signChar, zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.val_neg, Units.val_one]
    at h1
  linarith

end TwoCharts

section Links

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]

attribute [local instance] isIntegral_ratTorus

/-- The scheme of the torus is the one of Cartier duality: the group scheme of homomorphisms
from `Λ` to the multiplicative group over `ℚ`. -/
theorem scheme_torus_eq_cartierDualTorus [Module.Finite ℤ Λ] :
    (torus Λ).scheme = ((cartierDualTorus ℚ).obj (op (FGModuleCat.of ℤ Λ))).X.left :=
  rfl

omit [Module.Free ℤ Λ] in
/-- A regular function on the torus over the integers is determined by the regular function on
the torus over `ℚ` that it gives. -/
theorem intCast_injective :
    Function.Injective (mapRingHom Λ (Int.castRingHom ℚ)) := fun a b h => by
  ext v
  have h1 := congrArg (fun x => x.coeff v) h
  simpa [coeff_mapRingHom] using h1

/-- The rational functions on the torus over the integers, as rational functions on the torus
over `ℚ`: the two tori have the same field of rational functions. -/
noncomputable def rationalBaseChange :
    (torusOfLattice Λ).X.left.functionField →+*
      (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField :=
  haveI := torusOfLattice.isDomain_functions Λ
  letI := instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
  haveI := functionField_isFractionRing_of_affine (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
  IsFractionRing.lift (A := AddMonoidAlgebra ℤ Λ)
    (K := (Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))).functionField)
    (g := (regular Λ).comp (mapRingHom Λ (Int.castRingHom ℚ)))
    ((regular_injective Λ).comp (intCast_injective Λ))

/-- A regular function on the torus over the integers goes to the regular function with the
same coefficients. -/
theorem rationalBaseChange_toFunctionField (c : AddMonoidAlgebra ℤ Λ) :
    rationalBaseChange Λ (torusOfLattice.toFunctionField Λ c) =
      regular Λ (mapRingHom Λ (Int.castRingHom ℚ) c) :=
  haveI := torusOfLattice.isDomain_functions Λ
  letI := instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
  haveI := functionField_isFractionRing_of_affine (CommRingCat.of (AddMonoidAlgebra ℤ Λ))
  IsFractionRing.lift_algebraMap (A := AddMonoidAlgebra ℤ Λ)
    (K := (Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))).functionField)
    ((regular_injective Λ).comp (intCast_injective Λ)) c

/-- A sum of characters on the torus over the integers goes to the same sum of characters on
the torus over `ℚ`. -/
theorem rationalBaseChange_natSum (a : AddMonoidAlgebra ℕ Λ) :
    rationalBaseChange Λ (torusOfLattice.natSum Λ a) = regular Λ (ratSum Λ a) := by
  rw [torusOfLattice.natSum_apply, rationalBaseChange_toFunctionField]
  congr 1
  ext v
  simp [ratSum, coeff_mapRingHom]

/-- A non-empty sum of characters is a positive rational function on the torus over the
integers. -/
theorem isPositive_natSum {a : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) :
    torusOfLattice.IsPositive (torusOfLattice.natSum Λ a) :=
  map_sum_induction (torusOfLattice.natSum Λ) torusOfLattice.IsPositive
    (fun _ _ hx hy => hx.add hy)
    (fun v => by rw [torusOfLattice.natSum_single_one]; exact .character v) ha

/-- **The two notions of positive rational function agree.** A rational function on the torus
over the integers which is positive, that is, lies in the smallest set which contains the
characters and is closed under sums, products and inverses, is, as a rational function on the
torus over `ℚ`, in the positive semifield of the torus. -/
theorem rationalBaseChange_mem_of_isPositive [Module.Finite ℤ Λ]
    {g : (torusOfLattice Λ).X.left.functionField} (hg : torusOfLattice.IsPositive g) :
    rationalBaseChange Λ g ∈ (torus Λ).positiveSemifield := by
  induction hg with
  | character v =>
    rw [rationalBaseChange_toFunctionField, mapRingHom_single]
    exact regular_single_mem_torus Λ v
  | add _ _ ihf ihg =>
    rw [map_add]
    exact add_mem (torus Λ) ihf ihg
  | mul _ _ ihf ihg =>
    rw [map_mul]
    exact mul_mem (torus Λ) ihf ihg
  | @inv f _ ih =>
    obtain ⟨g', hg', h⟩ := exists_inv_mem (torus Λ) ih
    have h1 : rationalBaseChange Λ f⁻¹ = g' := by
      rw [map_inv₀]
      exact (eq_inv_of_mul_eq_one_right h).symm
    rw [h1]
    exact hg'

/-- Conversely, every positive rational function on the torus over `ℚ` comes from exactly
one rational function on the torus over the integers, and this one is positive. -/
theorem exists_isPositive_of_mem_torus [Module.Finite ℤ Λ]
    {f : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField}
    (hf : f ∈ (torus Λ).positiveSemifield) :
    ∃ g, torusOfLattice.IsPositive g ∧ rationalBaseChange Λ g = f := by
  obtain ⟨a, b, ha, hb, h⟩ := (mem_positiveSemifield_torus_iff Λ f).1 hf
  have hb' : regular Λ (ratSum Λ b) ≠ 0 := fun h0 =>
    hb (ratSum_injective Λ (regular_injective Λ (h0.trans (map_zero _).symm)))
  refine ⟨torusOfLattice.natSum Λ a / torusOfLattice.natSum Λ b,
    (isPositive_natSum Λ ha).mul (isPositive_natSum Λ hb).inv, ?_⟩
  rw [map_div₀, rationalBaseChange_natSum, rationalBaseChange_natSum, ← h,
    mul_div_assoc, div_self hb', mul_one]

end Links

section Punctured

/-- **Non-example.** The multiplicative group without its unit point, with the inclusion into
the multiplicative group as a chart, is not a positive variety: this chart is not defined at
the unit point, where no non-empty sum of characters vanishes, so that it is regular outside
no positive divisor. -/
theorem not_exists_basicOpen_le_domain_puncturedChart :
    ¬ ∃ g : AddMonoidAlgebra ℕ ℤ, g ≠ 0 ∧
      PrimeSpectrum.basicOpen (mapRingHom ℤ (Nat.castRingHom ℚ) g) ≤
        puncturedChart.toRationalMap.domain := by
  rintro ⟨g, hg, h⟩
  exact unitPoint_notMem_domain_puncturedChart (h (unitPoint_mem_basicOpen_ratSum hg))

attribute [local instance] isIntegral_puncturedOpen in
/-- **Non-example.** The multiplicative group without its unit point, with the inclusion into
the multiplicative group as its one chart, is not a positive variety, whatever its morphism to
the spectrum of `ℚ`. -/
theorem not_exists_eq_mk_puncturedChart :
    ¬ ∃ (X : PositiveVariety) (s : puncturedOpen.toScheme ⟶ Spec (CommRingCat.of ℚ)) (h₁ : _)
      (h₂ : _), X =
      { scheme := puncturedOpen.toScheme
        structureMap := s
        Chart := Unit
        Lattice := fun _ => ℤ
        chart := fun _ => puncturedChart
        exists_basicOpen_le_domain := h₁
        exists_characterSum_mul_eq := h₂ } := by
  rintro ⟨_, _, h₁, -, -⟩
  exact not_exists_basicOpen_le_domain_puncturedChart (h₁ ())

end Punctured

section Shear

attribute [local instance] isDomain_shearRing

/-- **Example with transition maps which are not monomial.** The complement of the curve
`1 + x = 0` in the two-dimensional torus with coordinates `x`, `y` is a positive variety: for
each integer `s` it has the chart with coordinates `x` and `y (1 + x) ^ s`, defined wherever
the sum of characters `1 + x` does not vanish. -/
noncomputable abbrev shearedPlane : PositiveVariety where
  scheme := Spec (CommRingCat.of ShearRing)
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℚ ShearRing))
  Chart := ℤ
  Lattice := fun _ => ℤ × ℤ
  chart := shearChart
  exists_basicOpen_le_domain := fun s =>
    ⟨shearDivisor, shearDivisor_ne_zero, basicOpen_le_domain_shearChart s⟩
  exists_characterSum_mul_eq := fun s t v => isQuotient_shearChart s t v

/-- **Value.** The second coordinate `y (1 + x)` of the chart `1` of the sheared plane is, in
the chart `0` with coordinates `x` and `y`, the sum of characters `y + x y`. -/
theorem characterSum_chart_one_shearedPlane :
    (shearedPlane.chart (1 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) =
      (shearedPlane.chart (0 : ℤ)).characterSum (single (0, 1) 1 + single (1, 1) 1) := by
  change chartSum (shearChart 1) (single ((0, 1) : ℤ × ℤ) 1) =
    chartSum (shearChart 0) (single (0, 1) 1 + single (1, 1) 1)
  rw [chartSum_shearChart, chartSum_shearChart, shearHom_zero, ratSum_single, Nat.cast_one,
    shearHom_single, mul_one, zpow_one, shearUnit_val, ← map_mul, map_add, ratSum_single,
    ratSum_single, Nat.cast_one]
  congr 2
  rw [show shearFunction = 1 + single (1, 0) 1 from rfl, mul_add, mul_one, single_mul_single,
    mul_one]
  rfl

/-- **The transition map is not monomial.** The coordinate `y (1 + x)` of the chart `1` is not
a multiple of a character of the chart `0`. -/
theorem characterSum_chart_one_shearedPlane_ne_single (w : ℤ × ℤ) (c : ℕ) :
    (shearedPlane.chart (1 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) ≠
      (shearedPlane.chart (0 : ℤ)).characterSum (single w c) := fun h => by
  rw [characterSum_chart_one_shearedPlane] at h
  replace h : (single (0, 1) 1 + single (1, 1) 1 : AddMonoidAlgebra ℕ (ℤ × ℤ)) = single w c :=
    characterSum_injective shearedPlane (0 : ℤ) h
  by_cases hw : w = (0, 1)
  · subst hw
    simpa [coeff_add, coeff_single] using
      congrArg (fun a : AddMonoidAlgebra ℕ (ℤ × ℤ) => a.coeff (1, 1)) h
  · simpa [coeff_add, coeff_single, hw] using
      congrArg (fun a : AddMonoidAlgebra ℕ (ℤ × ℤ) => a.coeff (0, 1)) h

/-- **The inverse transition map is a quotient.** The coordinate `y` of the chart `0` is, in
the chart `1` with coordinates `x` and `y' = y (1 + x)`, the quotient `y' / (1 + x)`. -/
theorem characterSum_chart_zero_shearedPlane_mul :
    (shearedPlane.chart (0 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) *
        (shearedPlane.chart (1 : ℤ)).characterSum (1 + single ((1, 0) : ℤ × ℤ) 1) =
      (shearedPlane.chart (1 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) := by
  change chartSum (shearChart 0) (single ((0, 1) : ℤ × ℤ) 1) *
      chartSum (shearChart 1) shearDivisor =
    chartSum (shearChart 1) (single ((0, 1) : ℤ × ℤ) 1)
  rw [chartSum_shearChart, chartSum_shearChart, chartSum_shearChart, shearHom_zero,
    ratSum_shearDivisor, shearHom_shearFunction, ratSum_single, Nat.cast_one, shearHom_single,
    mul_one, zpow_one, ← map_mul]

/-- **Positive functions on the sheared plane.** The coordinate `y (1 + x)` of the chart `1`
is a positive rational function on the sheared plane, and so is its difference with the
coordinate `y` of the chart `0`, the function `x y`. -/
theorem characterSum_sub_mem_shearedPlane :
    (shearedPlane.chart (1 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) ∈
        shearedPlane.positiveSemifield ∧
      (shearedPlane.chart (1 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) -
          (shearedPlane.chart (0 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) ∈
        shearedPlane.positiveSemifield := by
  have h1 : (single ((0, 1) : ℤ × ℤ) 1 : AddMonoidAlgebra ℕ (ℤ × ℤ)) ≠ 0 := by simp
  have h2 : (single ((1, 1) : ℤ × ℤ) 1 : AddMonoidAlgebra ℕ (ℤ × ℤ)) ≠ 0 := by simp
  refine ⟨characterSum_mem shearedPlane (1 : ℤ) h1, ?_⟩
  rw [characterSum_chart_one_shearedPlane, map_add, add_sub_cancel_left]
  exact characterSum_mem shearedPlane (0 : ℤ) h2

/-- **A function on the sheared plane which is not positive.** The difference of the coordinate
`y` of the chart `0` and the coordinate `y (1 + x)` of the chart `1`, the function `-x y`, is
not a positive rational function. -/
theorem characterSum_sub_notMem_shearedPlane :
    (shearedPlane.chart (0 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) -
        (shearedPlane.chart (1 : ℤ)).characterSum (single ((0, 1) : ℤ × ℤ) 1) ∉
      shearedPlane.positiveSemifield := by
  rw [← neg_sub]
  exact neg_notMem shearedPlane characterSum_sub_mem_shearedPlane.2

end Shear

section StructureMap

variable (X : PositiveVariety)

/-- **The structure map is unique.** A scheme has at most one morphism to the spectrum of `ℚ`,
as a ring has at most one homomorphism from `ℚ`: to lie over `ℚ` is a property of a scheme,
and the structure map of a positive variety is the only morphism from its scheme to the
spectrum of `ℚ`. -/
theorem structureMap_unique (s : X.scheme ⟶ Spec (CommRingCat.of ℚ)) : s = X.structureMap :=
  ext_to_Spec (CommRingCat.hom_ext (Subsingleton.elim _ _))

/-- **A positive variety lies over `ℚ`.** Every positive integer is an invertible regular
function on a positive variety. -/
theorem isUnit_natCast_of_ne_zero {n : ℕ} (hn : n ≠ 0) : IsUnit (n : Γ(X.scheme, ⊤)) := by
  rw [← map_natCast
    ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ X.structureMap.appTop).hom n]
  exact ((Nat.cast_ne_zero (R := ℚ)).2 hn).isUnit.map _

end StructureMap

section PositiveSchemeForm

/-! ### The positive schemes of the library

`PositiveScheme` states the positive atlas in a second form: the charts are birational
isomorphisms from the standard torus `𝔾_m^n` over `ℚ`, positivity is stated with quotients of
non-zero Laurent polynomials with non-negative rational coefficients, and a rational function
is in the positive semifield `PositiveAtlas.positiveSemifield` when it is such a quotient in
every chart. -/

/-- The positive variety of a positive scheme `P` in the form `PositiveScheme`: the same scheme
over `ℚ`, the same set of charts and the same charts, the characters of the standard torus of
rank `n` being the lattice `ℤ^n`. The two laws of a positive variety are the two laws of the
positive atlas of `P`, with denominators cleared. -/
noncomputable def ofPositiveScheme (P : PositiveScheme) : PositiveVariety where
  scheme := P.toScheme
  structureMap := P.toScheme ↘ Spec (CommRingCat.of ℚ)
  Chart := P.atlas.Index
  nonempty := P.atlas.nonempty
  Lattice := fun _ => Fin P.rank →₀ ℤ
  chart := P.atlas.chart
  exists_basicOpen_le_domain := fun α =>
    PositiveSchemeCharts.exists_basicOpen_le (P.atlas.exists_positive_basicOpen_le_domain α)
  exists_characterSum_mul_eq := PositiveSchemeCharts.exists_characterSum_mul_eq P.atlas

/-- **The two forms of the positive semifield agree.** The positive semifield of the positive
variety of a positive scheme `P` is the positive semifield of the atlas of `P`: a rational
function is a quotient of two non-empty sums of characters with natural numbers as coefficients
in some chart if and only if it is a quotient of two non-zero Laurent polynomials with
non-negative rational coefficients in every chart. -/
theorem positiveSemifield_ofPositiveScheme (P : PositiveScheme) :
    (ofPositiveScheme P).positiveSemifield = P.atlas.positiveSemifield := by
  ext f
  rw [mem_positiveSemifield_iff_forall]
  exact forall_congr' fun α =>
    (PositiveSchemeCharts.isPositiveFraction_coordinates_iff (P.atlas.chart α) f).symm

/-- **The positive varieties with charts from standard tori are the positive schemes.** A
positive variety with a set of charts `I`, in which the torus of every chart is the standard
torus of one rank `n`, is the positive variety of a positive scheme in the form
`PositiveScheme`: the laws in the two forms are equivalent. -/
theorem exists_ofPositiveScheme_eq {S : Scheme.{0}} [IrreducibleSpace S]
    (s : S ⟶ Spec (CommRingCat.of ℚ)) {I : Type} [Nonempty I] {n : ℕ}
    (ψ : I → (standardTorus n).PartialIso S)
    (h₁ : ∀ α, ∃ g : AddMonoidAlgebra ℕ (Fin n →₀ ℤ), g ≠ 0 ∧
      PrimeSpectrum.basicOpen (mapRingHom (Fin n →₀ ℤ) (Nat.castRingHom ℚ) g) ≤
        (ψ α).toRationalMap.domain)
    (h₂ : ∀ α β (v : Fin n →₀ ℤ), ∃ a b : AddMonoidAlgebra ℕ (Fin n →₀ ℤ), a ≠ 0 ∧ b ≠ 0 ∧
      (ψ β).characterSum (single v 1) * (ψ α).characterSum b = (ψ α).characterSum a) :
    ∃ P : PositiveScheme, ofPositiveScheme P =
      { scheme := S, structureMap := s, Chart := I, Lattice := fun _ => Fin n →₀ ℤ, chart := ψ,
        exists_basicOpen_le_domain := h₁, exists_characterSum_mul_eq := h₂ } :=
  ⟨{ toScheme := S, over := ⟨s⟩, rank := n, atlas :=
      { Index := I, nonempty := ‹_›, chart := ψ,
        isPositiveFraction_coordinates := fun α β _ =>
          PositiveSchemeCharts.isPositiveFraction_coordinates_of_characterSum (h₂ α β _)
        exists_positive_basicOpen_le_domain := fun α =>
          PositiveSchemeCharts.exists_nonneg_basicOpen_le (h₁ α) } }, rfl⟩

end PositiveSchemeForm

end AlgebraicGeometry.PositiveVarietySanity
