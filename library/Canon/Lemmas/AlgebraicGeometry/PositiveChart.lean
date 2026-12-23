import Canon.Lemmas.AlgebraicGeometry.TorusPositive
import Mathlib.AlgebraicGeometry.Birational.Birational

/-!
# Charts from tori and quotients of sums of characters

Lemmas on a chart `ψ`, a partial isomorphism from an affine scheme `Spec A` to an irreducible
scheme `X`, and on the rational functions on `X` which are quotients of sums of characters in
the coordinates of a chart from a split torus over `ℚ`.

* `Scheme.PartialIso.coordinateHom`: the pullback `A → K(X)` of regular functions by the
  inverse of the chart; it is injective when `A` is a domain, and then `K(X)` is a field.
* `coordinateHom_refl`, `coordinateHom_ofIso`: the coordinates of the identity chart and of
  the chart of an isomorphism of affine schemes.
* `PositiveChart.IsQuotient`: the quotients of two non-empty sums of characters, for a
  homomorphism `ℕ[Λ] → K`; they are closed under sums, products and quotients.
* `PositiveChart.ratSum`, `PositiveChart.unitValue`: the sums of characters in `ℚ[Λ]` and the
  value of an element of `ℚ[Λ]` at the unit point of the torus.
* `PositiveChart.scaleChart`: the chart of a torus over `ℚ` given by the translation by a
  rational point.
* `PositiveChart.unitPoint`, `PositiveChart.puncturedChart`: the unit point of a torus over
  `ℚ`, and the chart of the multiplicative group without its unit point, which is not defined
  at the unit point.
-/

open CategoryTheory AddMonoidAlgebra

namespace AlgebraicGeometry.Scheme.PartialIso

variable {A B : CommRingCat.{0}} {X : Scheme.{0}} [IrreducibleSpace X]

/-- The coordinates of a chart `ψ` from the affine scheme `Spec A` to the irreducible scheme
`X`: the ring homomorphism `A → K(X)` which pulls a regular function on `Spec A` back to a
rational function on `X` by the inverse of the chart. -/
noncomputable def coordinateHom (ψ : (Spec A).PartialIso X) : A →+* X.functionField :=
  (Spec.preimage (R := A) (S := X.functionField) ψ.symm.toRationalMap.fromFunctionField).hom

/-- The generic point of `X` lies in the target of a chart. -/
theorem genericPoint_mem_target (ψ : (Spec A).PartialIso X) : genericPoint X ∈ ψ.target :=
  ((genericPoint_spec X).mem_open_set_iff ψ.target.isOpen).2
    (by simpa using ψ.dense_target.nonempty)

/-- The coordinates of a chart, as a morphism from the spectrum of the field of rational
functions: the generic point of `X`, seen in the target of the chart, is carried to `Spec A` by
the inverse of the chart. -/
theorem specMap_coordinateHom (ψ : (Spec A).PartialIso X) :
    Spec.map (CommRingCat.ofHom ψ.coordinateHom) =
      ψ.target.fromSpecStalkOfMem (genericPoint X) ψ.genericPoint_mem_target ≫
        ψ.iso.inv ≫ ψ.source.ι := by
  unfold coordinateHom
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  rfl

/-- The coordinates of a chart from an integral affine scheme are injective: the inverse of
the chart carries the generic point of `X` to the generic point of `Spec A`. -/
theorem coordinateHom_injective [IsDomain A] (ψ : (Spec A).PartialIso X) :
    Function.Injective ψ.coordinateHom := by
  have hne : Nonempty ψ.target := ⟨⟨_, ψ.genericPoint_mem_target⟩⟩
  have hint : IsIntegral ψ.target.toScheme :=
    isIntegral_of_isOpenImmersion (ψ.iso.inv ≫ ψ.source.ι)
  have h1 : ψ.target.ι (genericPoint ψ.target.toScheme) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion ψ.target.ι
  have h2 : (ψ.iso.inv ≫ ψ.source.ι) (genericPoint ψ.target.toScheme) = genericPoint (Spec A) :=
    genericPoint_eq_of_isOpenImmersion (ψ.iso.inv ≫ ψ.source.ι)
  obtain ⟨pt, hpt⟩ : ∃ pt : ↥(Spec (X.presheaf.stalk (genericPoint X))),
      X.fromSpecStalk (genericPoint X) pt = genericPoint X :=
    ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  have h3 : (ψ.target.fromSpecStalkOfMem (genericPoint X) ψ.genericPoint_mem_target) pt =
      genericPoint ψ.target.toScheme := by
    apply ψ.target.ι.isOpenEmbedding.injective
    rw [h1, ← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι, hpt]
  have h4 : (Spec.map (CommRingCat.ofHom ψ.coordinateHom)) pt = genericPoint (Spec A) := by
    rw [specMap_coordinateHom, Scheme.Hom.comp_apply, h3, h2]
  rw [genericPoint_eq_bot_of_affine] at h4
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro a ha
  have h5 : a ∈ ((Spec.map (CommRingCat.ofHom ψ.coordinateHom)) pt).asIdeal := by
    change ψ.coordinateHom a ∈ pt.asIdeal
    rw [RingHom.mem_ker.1 ha]
    exact zero_mem _
  rw [h4] at h5
  exact h5

/-- The rational functions of an irreducible scheme with a chart from an integral affine
scheme form a field. -/
theorem isField_functionField [IsDomain A] (ψ : (Spec A).PartialIso X) :
    IsField X.functionField := by
  have hne : Nonempty ψ.target := ⟨⟨_, ψ.genericPoint_mem_target⟩⟩
  have hint : IsIntegral ψ.target.toScheme :=
    isIntegral_of_isOpenImmersion (ψ.iso.inv ≫ ψ.source.ι)
  have h1 : ψ.target.ι (genericPoint ψ.target.toScheme) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion ψ.target.ι
  have h2 : IsField (X.presheaf.stalk (ψ.target.ι (genericPoint ψ.target.toScheme))) :=
    (asIso (ψ.target.ι.stalkMap (genericPoint ψ.target.toScheme))).commRingCatIsoToRingEquiv.isField
      (Field.toIsField ψ.target.toScheme.functionField)
  rw [h1] at h2
  exact h2

omit [IrreducibleSpace X] in
/-- A chart is defined, as a rational map, on its source. -/
theorem source_le_domain {Y : Scheme.{0}} (ψ : Y.PartialIso X) :
    ψ.source ≤ ψ.toRationalMap.domain :=
  ψ.toPartialMap.le_domain_toRationalMap

/-- The coordinates of the chart given by an isomorphism `e` of affine schemes: a regular
function is pulled back by the inverse of `e`. -/
theorem coordinateHom_ofIso [IsDomain B] (e : Spec A ≅ Spec B) (g : A ⟶ B)
    (hg : e.inv = Spec.map g) (a : A) :
    coordinateHom (ofIso e) a = algebraMap B (Spec B).functionField (g.hom a) := by
  have h1 : Spec.map (CommRingCat.ofHom (coordinateHom (ofIso e))) =
      Spec.map (g ≫ StructureSheaf.toStalk B _) := by
    rw [specMap_coordinateHom, Spec.map_comp, ← Spec.fromSpecStalk_eq', ← hg]
    have h0 : (e.inv ≫ (Spec A).topIso.inv) ≫ (⊤ : (Spec A).Opens).ι = e.inv := by simp
    calc (⊤ : (Spec B).Opens).fromSpecStalkOfMem (genericPoint (Spec B))
          (TopologicalSpace.Opens.mem_top _) ≫
          ((⊤ : (Spec B).Opens).ι ≫ e.inv ≫ (Spec A).topIso.inv) ≫ (⊤ : (Spec A).Opens).ι
        = (⊤ : (Spec B).Opens).fromSpecStalkOfMem (genericPoint (Spec B))
          (TopologicalSpace.Opens.mem_top _) ≫ (⊤ : (Spec B).Opens).ι ≫
            ((e.inv ≫ (Spec A).topIso.inv) ≫ (⊤ : (Spec A).Opens).ι) := by
          simp only [Category.assoc]
      _ = _ := by
          rw [h0, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
          rfl
  exact congrArg (fun φ => φ.hom a) (Spec.map_injective h1)

/-- The coordinates of the identity chart of an integral affine scheme: a regular function is
sent to itself, as a rational function. -/
theorem coordinateHom_refl [IsDomain A] (a : A) :
    coordinateHom (PartialIso.refl (Spec A)) a = algebraMap A (Spec A).functionField a := by
  have h1 : Spec.map (CommRingCat.ofHom (coordinateHom (PartialIso.refl (Spec A)))) =
      Spec.map (StructureSheaf.toStalk A _) := by
    rw [specMap_coordinateHom, ← Spec.fromSpecStalk_eq']
    have h0 : (⊤ : (Spec A).Opens).fromSpecStalkOfMem (genericPoint (Spec A))
          (TopologicalSpace.Opens.mem_top _) ≫ 𝟙 _ ≫ (⊤ : (Spec A).Opens).ι =
        (Spec A).fromSpecStalk (genericPoint (Spec A)) := by
      rw [Category.id_comp, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact h0
  exact congrArg (fun φ => φ.hom a) (Spec.map_injective h1)

end AlgebraicGeometry.Scheme.PartialIso

namespace AlgebraicGeometry.PositiveChart

open torusOfLattice

section Quotient

variable {Λ : Type} [AddCommGroup Λ] {K : Type} [CommRing K]

/-- A quotient of two non-empty sums of characters, for a homomorphism `σ` from `ℕ[Λ]` to a
ring `K` of functions: an element `f` with `f · σ b = σ a` for two non-zero elements `a` and `b`
of `ℕ[Λ]`. -/
def IsQuotient (σ : AddMonoidAlgebra ℕ Λ →+* K) (f : K) : Prop :=
  ∃ a b : AddMonoidAlgebra ℕ Λ, a ≠ 0 ∧ b ≠ 0 ∧ f * σ b = σ a

variable {σ : AddMonoidAlgebra ℕ Λ →+* K}

/-- A non-empty sum of characters is a quotient of sums of characters. -/
theorem isQuotient_map {a : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) : IsQuotient σ (σ a) :=
  ⟨a, 1, ha, one_ne_zero, by rw [map_one, mul_one]⟩

/-- The constant function `1` is a quotient of sums of characters. -/
theorem isQuotient_one : IsQuotient σ 1 := by
  have h := isQuotient_map (σ := σ) (one_ne_zero (α := AddMonoidAlgebra ℕ Λ))
  rwa [map_one] at h

/-- An inverse of a quotient of sums of characters is such a quotient. -/
theorem IsQuotient.of_mul_eq_one {f g : K} (hf : IsQuotient σ f) (h : f * g = 1) :
    IsQuotient σ g := by
  obtain ⟨a, b, ha, hb, h1⟩ := hf
  exact ⟨b, a, hb, ha, by rw [← h1, ← mul_assoc, mul_comm g f, h, one_mul]⟩

/-- A quotient of sums of characters is not zero, when `σ` is injective. -/
theorem IsQuotient.ne_zero (hσ : Function.Injective σ) {f : K} (hf : IsQuotient σ f) :
    f ≠ 0 := by
  obtain ⟨a, b, ha, -, h1⟩ := hf
  rintro rfl
  rw [zero_mul] at h1
  exact ha (hσ (h1.symm.trans (map_zero σ).symm))

variable [Module.Free ℤ Λ]

/-- The sum of two quotients of sums of characters is such a quotient. -/
theorem IsQuotient.add {f g : K} (hf : IsQuotient σ f) (hg : IsQuotient σ g) :
    IsQuotient σ (f + g) := by
  obtain ⟨a, b, ha, hb, h1⟩ := hf
  obtain ⟨c, d, hc, hd, h2⟩ := hg
  exact ⟨a * d + c * b, b * d, fun h => mul_ne_zero_nat ha hd (eq_zero_of_add_eq_zero h),
    mul_ne_zero_nat hb hd, by
      rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]
      ring⟩

/-- The product of two quotients of sums of characters is such a quotient. -/
theorem IsQuotient.mul {f g : K} (hf : IsQuotient σ f) (hg : IsQuotient σ g) :
    IsQuotient σ (f * g) := by
  obtain ⟨a, b, ha, hb, h1⟩ := hf
  obtain ⟨c, d, hc, hd, h2⟩ := hg
  exact ⟨a * c, b * d, mul_ne_zero_nat ha hc, mul_ne_zero_nat hb hd, by
    rw [map_mul, map_mul, ← h1, ← h2]
    ring⟩

/-- A quotient of two quotients of sums of characters is such a quotient. -/
theorem IsQuotient.of_mul_eq {f g h : K} (hg : IsQuotient σ g) (hh : IsQuotient σ h)
    (e : f * g = h) : IsQuotient σ f := by
  obtain ⟨c, d, hc, hd, h1⟩ := hg
  obtain ⟨a, b, ha, hb, h2⟩ := hh
  refine ⟨a * d, c * b, mul_ne_zero_nat ha hd, mul_ne_zero_nat hc hb, ?_⟩
  rw [map_mul, map_mul, ← h1, ← h2, ← e]
  ring

omit [Module.Free ℤ Λ] in
/-- Induction on sums of characters: a property of the elements of a semiring which holds for
the images of the characters under a homomorphism `τ` from `ℕ[M]`, and for the sum of two
elements for which it holds, holds for the image of every non-empty sum of characters. -/
theorem map_sum_induction {M : Type} [AddCommGroup M] {L : Type} [Semiring L]
    (τ : AddMonoidAlgebra ℕ M →+* L) (P : L → Prop) (hadd : ∀ x y, P x → P y → P (x + y))
    (h : ∀ m, P (τ (single m 1))) {a : AddMonoidAlgebra ℕ M} (ha : a ≠ 0) : P (τ a) := by
  have key : ∀ a : AddMonoidAlgebra ℕ M, a = 0 ∨ P (τ a) := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact Or.inl rfl
    | add x y hx hy =>
      rcases hx with rfl | hx
      · rwa [zero_add]
      rcases hy with rfl | hy
      · rw [add_zero]
        exact Or.inr hx
      · right
        rw [map_add]
        exact hadd _ _ hx hy
    | single v n =>
      induction n with
      | zero => exact Or.inl (single_zero v)
      | succ n ih =>
        right
        rw [single_add, map_add]
        rcases ih with h0 | h1
        · rw [h0, map_zero, zero_add]
          exact h v
        · exact hadd _ _ h1 (h v)
  exact (key a).resolve_left ha

/-- If a homomorphism `τ` from the sums of characters of a second torus sends the characters to
quotients of sums of characters for `σ`, it sends every non-empty sum of characters to such a
quotient. -/
theorem isQuotient_map_of_forall_single {M : Type} [AddCommGroup M]
    {τ : AddMonoidAlgebra ℕ M →+* K} (h : ∀ m, IsQuotient σ (τ (single m 1)))
    {a : AddMonoidAlgebra ℕ M} (ha : a ≠ 0) : IsQuotient σ (τ a) :=
  map_sum_induction τ (IsQuotient σ) (fun _ _ hx hy => hx.add hy) h ha

/-- Change of chart: if the characters of a second torus are quotients of sums of characters
for `σ`, every quotient of sums of characters of the second torus is one for `σ`. -/
theorem IsQuotient.trans {M : Type} [AddCommGroup M]
    {τ : AddMonoidAlgebra ℕ M →+* K} (h : ∀ m, IsQuotient σ (τ (single m 1))) {f : K}
    (hf : IsQuotient τ f) : IsQuotient σ f := by
  obtain ⟨a, b, ha, hb, h1⟩ := hf
  exact (isQuotient_map_of_forall_single h hb).of_mul_eq (isQuotient_map_of_forall_single h ha) h1

end Quotient

section Rational

variable (Λ : Type) [AddCommGroup Λ]

/-- The group algebra `ℚ[Λ]` of a free abelian group is a domain. -/
theorem isDomain_rat [Module.Free ℤ Λ] : IsDomain (AddMonoidAlgebra ℚ Λ) :=
  haveI := uniqueSums Λ
  NoZeroDivisors.to_isDomain _

/-- A sum of characters as a regular function on the torus over `ℚ`: the map
`ℕ[Λ] → ℚ[Λ]`. -/
noncomputable def ratSum : AddMonoidAlgebra ℕ Λ →+* AddMonoidAlgebra ℚ Λ :=
  mapRingHom Λ (Nat.castRingHom ℚ)

theorem ratSum_single (v : Λ) (n : ℕ) : ratSum Λ (single v n) = single v (n : ℚ) := by
  rw [ratSum, mapRingHom_single]
  rfl

/-- A sum of characters is determined by its regular function on the torus over `ℚ`. -/
theorem ratSum_injective : Function.Injective (ratSum Λ) := fun a b h => by
  ext v
  have h1 := congrArg (fun x => x.coeff v) h
  simpa [ratSum, coeff_mapRingHom] using h1

/-- The value of a regular function on the torus over `ℚ` at the unit point, where every
character takes the value `1`: the sum of the coefficients. -/
noncomputable def unitValue : AddMonoidAlgebra ℚ Λ →+* ℚ :=
  (lift ℚ ℚ Λ (1 : Multiplicative Λ →* ℚ) : AddMonoidAlgebra ℚ Λ →ₐ[ℚ] ℚ)

@[simp]
theorem unitValue_single (v : Λ) (r : ℚ) : unitValue Λ (single v r) = r := by
  simp [unitValue]

/-- The value of a sum of characters at the unit point is the number of its characters. -/
theorem unitValue_ratSum (a : AddMonoidAlgebra ℕ Λ) :
    unitValue Λ (ratSum Λ a) = (count Λ a : ℚ) := by
  have h : (unitValue Λ).comp (ratSum Λ) = (Nat.castRingHom ℚ).comp (count Λ) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro n
      simp [ratSum_single]
    · intro v
      simp [ratSum_single]
  exact congrArg (fun φ => φ a) h

variable {Λ}

/-- A non-empty sum of characters has a positive value at the unit point. -/
theorem unitValue_ratSum_pos {a : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) :
    0 < unitValue Λ (ratSum Λ a) := by
  rw [unitValue_ratSum]
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => ha (eq_zero_of_count_eq_zero h))

end Rational

section Scale

variable {Λ : Type} [AddCommGroup Λ]

/-- The translation of the torus over `ℚ` by a rational point `u`, on functions: the
homomorphism of `ℚ[Λ]` which multiplies the character of `v` by the number `u v`. -/
noncomputable def scaleHom (u : Multiplicative Λ →* ℚˣ) :
    AddMonoidAlgebra ℚ Λ →ₐ[ℚ] AddMonoidAlgebra ℚ Λ :=
  lift ℚ (AddMonoidAlgebra ℚ Λ) Λ
    { toFun := fun v => single v.toAdd ((u v : ℚˣ) : ℚ)
      map_one' := by simpa using (AddMonoidAlgebra.one_def (R := ℚ) (M := Λ)).symm
      map_mul' := fun v w => by simp [single_mul_single] }

theorem scaleHom_single (u : Multiplicative Λ →* ℚˣ) (v : Λ) (r : ℚ) :
    scaleHom u (single v r) = single v ((u (.ofAdd v) : ℚˣ) * r) := by
  simp [scaleHom, lift_single, mul_comm]

theorem scaleHom_comp_inv (u : Multiplicative Λ →* ℚˣ) :
    (scaleHom u).comp (scaleHom u⁻¹) = AlgHom.id ℚ _ := by
  ext v
  simp [scaleHom_single]

/-- The translation by a rational point, as an automorphism of `ℚ[Λ]`. -/
noncomputable def scaleEquiv (u : Multiplicative Λ →* ℚˣ) :
    AddMonoidAlgebra ℚ Λ ≃ₐ[ℚ] AddMonoidAlgebra ℚ Λ :=
  AlgEquiv.ofAlgHom (scaleHom u) (scaleHom u⁻¹) (scaleHom_comp_inv u)
    (by simpa using scaleHom_comp_inv u⁻¹)

/-- The translation of the torus over `ℚ` by a rational point, an automorphism of the
scheme. -/
noncomputable def scaleIso (u : Multiplicative Λ →* ℚˣ) :
    Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)) ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)) :=
  Scheme.Spec.mapIso (scaleEquiv u).toRingEquiv.toCommRingCatIso.op

theorem scaleIso_inv (u : Multiplicative Λ →* ℚˣ) :
    (scaleIso u).inv = Spec.map (CommRingCat.ofHom (scaleHom u⁻¹ : _ →+* _)) :=
  rfl

/-- The chart of the torus over `ℚ` given by the translation by a rational point. -/
noncomputable def scaleChart (u : Multiplicative Λ →* ℚˣ) :
    (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).PartialIso
      (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) :=
  Scheme.PartialIso.ofIso (scaleIso u)

end Scale

section Charts

variable {Λ : Type} [AddCommGroup Λ]

/-- The rational function on `X` of a sum of characters in the coordinates of a chart from the
torus over `ℚ` with group of characters `Λ`. -/
noncomputable def chartSum {X : Scheme.{0}} [IrreducibleSpace X]
    (ψ : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).PartialIso X) :
    AddMonoidAlgebra ℕ Λ →+* X.functionField :=
  ψ.coordinateHom.comp (ratSum Λ)

variable [Module.Free ℤ Λ]

variable (Λ) in
/-- The torus over `ℚ` of a free abelian group is an integral scheme. -/
theorem isIntegral_ratTorus : IsIntegral (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) :=
  haveI := isDomain_rat Λ
  inferInstance

attribute [local instance] isIntegral_ratTorus

/-- A sum of characters is determined by its rational function in the coordinates of a
chart. -/
theorem chartSum_injective {X : Scheme.{0}} [IrreducibleSpace X]
    (ψ : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).PartialIso X) :
    Function.Injective (chartSum ψ) :=
  haveI := isDomain_rat Λ
  (Scheme.PartialIso.coordinateHom_injective
    (A := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) ψ).comp (ratSum_injective Λ)

variable (Λ) in
/-- The regular functions on the torus over `ℚ`, the elements of `ℚ[Λ]`, as rational
functions. -/
noncomputable def regular :
    AddMonoidAlgebra ℚ Λ →+* (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField :=
  haveI := isDomain_rat Λ
  @algebraMap (CommRingCat.of (AddMonoidAlgebra ℚ Λ))
    (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField _ _
    (instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)))

variable (Λ) in
/-- A regular function on the torus over `ℚ` is determined by its rational function. -/
theorem regular_injective : Function.Injective (regular Λ) :=
  haveI := isDomain_rat Λ
  letI := instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))
  haveI := functionField_isFractionRing_of_affine (CommRingCat.of (AddMonoidAlgebra ℚ Λ))
  IsFractionRing.injective (CommRingCat.of (AddMonoidAlgebra ℚ Λ))
    (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField

/-- In the identity chart of the torus, a sum of characters is itself, as a rational
function. -/
theorem chartSum_refl (a : AddMonoidAlgebra ℕ Λ) :
    chartSum (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)))) a =
      regular Λ (ratSum Λ a) :=
  haveI := isDomain_rat Λ
  Scheme.PartialIso.coordinateHom_refl (A := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) _

/-- In the chart of the translation by a rational point `u`, a sum of characters is its
translate by the inverse of `u`. -/
theorem chartSum_scaleChart (u : Multiplicative Λ →* ℚˣ) (a : AddMonoidAlgebra ℕ Λ) :
    chartSum (scaleChart u) a = regular Λ (scaleHom u⁻¹ (ratSum Λ a)) :=
  haveI := isDomain_rat Λ
  Scheme.PartialIso.coordinateHom_ofIso (A := CommRingCat.of (AddMonoidAlgebra ℚ Λ))
    (B := CommRingCat.of (AddMonoidAlgebra ℚ Λ)) (scaleIso u) _ (scaleIso_inv u) _

/-- A regular function which is a quotient of two non-empty sums of characters, in the
identity chart of the torus, has a positive value at the unit point. -/
theorem unitValue_pos_of_isQuotient {c : AddMonoidAlgebra ℚ Λ}
    (h : IsQuotient
      (chartSum (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)))))
      (regular Λ c)) : 0 < unitValue Λ c := by
  obtain ⟨a, b, ha, hb, h1⟩ := h
  rw [chartSum_refl, chartSum_refl, ← map_mul] at h1
  have h2 := congrArg (unitValue Λ) (regular_injective Λ h1)
  rw [map_mul] at h2
  have ha' := unitValue_ratSum_pos ha
  have hb' := unitValue_ratSum_pos hb
  rw [← h2] at ha'
  exact (mul_pos_iff_of_pos_right hb').1 ha'

omit [Module.Free ℤ Λ] in
/-- A positive rational number is a quotient of two positive natural numbers. -/
theorem exists_nat_mul_eq {s : ℚ} (hs : 0 < s) : ∃ p q : ℕ, p ≠ 0 ∧ q ≠ 0 ∧ s * q = p := by
  refine ⟨s.num.toNat, s.den, ?_, s.den_ne_zero, ?_⟩
  · have h := Rat.num_pos.2 hs
    omega
  · have h1 : ((s.num.toNat : ℕ) : ℚ) = ((s.num : ℤ) : ℚ) := by
      have h := Rat.num_pos.2 hs
      exact_mod_cast Int.toNat_of_nonneg h.le
    rw [h1]
    exact Rat.mul_den_eq_num s

/-- If a homomorphism `σ` sends each character to a positive multiple of itself, every positive
multiple of a character is a quotient of two non-empty sums of characters for `σ`. -/
theorem isQuotient_regular_single
    {σ : AddMonoidAlgebra ℕ Λ →+* (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).functionField}
    {t : Λ → ℚ} (ht : ∀ w, 0 < t w)
    (hσ : ∀ (w : Λ) (n : ℕ), σ (single w n) = regular Λ (single w (t w * n))) (v : Λ) {r : ℚ}
    (hr : 0 < r) : IsQuotient σ (regular Λ (single v r)) := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_nat_mul_eq (div_pos (mul_pos hr (ht 0)) (ht v))
  refine ⟨single v p, single 0 q, single_ne_zero.2 hp, single_ne_zero.2 hq, ?_⟩
  rw [hσ, hσ, ← map_mul, single_mul_single, add_zero]
  congr 2
  have h1 := (ht v).ne'
  field_simp at h
  linear_combination h

/-- In the identity chart of the torus, every positive multiple of a character is a quotient
of two non-empty sums of characters. -/
theorem isQuotient_refl_regular_single (v : Λ) {r : ℚ} (hr : 0 < r) :
    IsQuotient
      (chartSum (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ)))))
      (regular Λ (single v r)) :=
  isQuotient_regular_single (t := fun _ => 1) (fun _ => one_pos)
    (fun w n => by rw [chartSum_refl, ratSum_single, one_mul]) v hr

/-- In the chart of the translation by a rational point with positive coordinates, every
positive multiple of a character is a quotient of two non-empty sums of characters. -/
theorem isQuotient_scaleChart_regular_single (u : Multiplicative Λ →* ℚˣ)
    (hu : ∀ v, 0 < ((u v : ℚˣ) : ℚ)) (v : Λ) {r : ℚ} (hr : 0 < r) :
    IsQuotient (chartSum (scaleChart u)) (regular Λ (single v r)) :=
  isQuotient_regular_single (t := fun w => ((u⁻¹ (.ofAdd w) : ℚˣ) : ℚ))
    (fun w => by
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      exact inv_pos.2 (hu _))
    (fun w n => by rw [chartSum_scaleChart, ratSum_single, scaleHom_single]) v hr

/-- The sign character of the integers, a rational point of the multiplicative group: the point
with coordinate `-1`. -/
noncomputable def signChar : Multiplicative ℤ →* ℚˣ :=
  zpowersHom ℚˣ (-1)

/-- In the chart of the translation by the point `-1`, the coordinate `x` of the multiplicative
group is the function `-x`. -/
theorem chartSum_scaleChart_signChar :
    chartSum (scaleChart signChar) (single 1 1) = regular ℤ (single 1 (-1)) := by
  rw [chartSum_scaleChart, ratSum_single, scaleHom_single]
  congr 2
  simp [signChar]

/-- The function `-x` on the multiplicative group is not a quotient of two non-empty sums of
characters: its value at the unit point is negative. -/
theorem not_isQuotient_refl_neg_coordinate :
    ¬ IsQuotient
      (chartSum (Scheme.PartialIso.refl (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ)))))
      (regular ℤ (single 1 (-1))) := fun h => by
  have h1 := unitValue_pos_of_isQuotient h
  rw [unitValue_single] at h1
  linarith

/-- The coordinate `x` of the multiplicative group is not a quotient of two non-empty sums of
characters in the chart of the translation by the point `-1`, where these sums are the sums of
the functions `(-x) ^ n`. -/
theorem not_isQuotient_scaleChart_signChar_coordinate :
    ¬ IsQuotient (chartSum (scaleChart signChar)) (regular ℤ (single 1 1)) := by
  rintro ⟨a, b, ha, hb, h⟩
  rw [chartSum_scaleChart, chartSum_scaleChart, ← map_mul] at h
  have h1 := congrArg (scaleHom signChar) (regular_injective ℤ h)
  have h2 : ∀ c, scaleHom signChar (scaleHom signChar⁻¹ c) = c := fun c =>
    congrArg (fun φ => φ c) (scaleHom_comp_inv signChar)
  rw [map_mul, h2, h2, scaleHom_single] at h1
  have h3 := congrArg (unitValue ℤ) h1
  rw [map_mul, unitValue_single] at h3
  have ha' := unitValue_ratSum_pos ha
  have hb' := unitValue_ratSum_pos hb
  have h4 : ((signChar (.ofAdd 1) : ℚˣ) : ℚ) = -1 := by simp [signChar]
  rw [h4] at h3
  nlinarith

end Charts

/-- The inclusion of a dense open subscheme `U`, as a rational map from a reduced separated
scheme `X` to `U`, is defined on `U` only. -/
theorem domain_symm_partialIsoOfDense_le {X : Scheme.{0}} [IsReduced X] [X.IsSeparated]
    (U : X.Opens) (hU : Dense (U : Set X)) :
    (U.partialIsoOfDense hU).symm.toRationalMap.domain ≤ U := by
  intro x hx
  obtain ⟨g, hxg, hg⟩ := Scheme.RationalMap.mem_domain.1 hx
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.1 hg
  have hdom : IsDominant (X.homOfLE hWl) := Opens.isDominant_homOfLE hW hWl
  have key : g.hom ≫ U.ι = g.domain.ι := by
    apply ext_of_isDominant (ι := X.homOfLE hWl)
    have hWU : W ≤ U := hWr
    have h0 : U.toScheme.topIso.inv ≫ (⊤ : U.toScheme.Opens).ι = 𝟙 _ := by
      rw [← Scheme.topIso_hom, Iso.inv_hom_id]
    have e' : X.homOfLE hWl ≫ g.hom = X.homOfLE hWU ≫
        (U.toScheme.topIso.inv ≫ (⊤ : U.toScheme.Opens).ι) := e
    rw [h0, Category.comp_id] at e'
    rw [← Category.assoc, e']
    simp
  let y : g.domain.toScheme := ⟨x, hxg⟩
  have h1 : U.ι (g.hom y) = x := by
    rw [← Scheme.Hom.comp_apply, key]
    rfl
  rw [← h1]
  exact (g.hom y).2

section UnitPoint

variable (Λ : Type) [AddCommGroup Λ]

/-- The unit point of the torus over `ℚ`, the point at which every character takes the value
`1`: the kernel of the homomorphism `unitValue`. -/
noncomputable def unitPoint : ↥(Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))) :=
  (⟨RingHom.ker (unitValue Λ), RingHom.ker_isPrime _⟩ : PrimeSpectrum (AddMonoidAlgebra ℚ Λ))

/-- A regular function does not vanish at the unit point if and only if its value there is
not zero. -/
theorem unitPoint_mem_basicOpen_iff (c : AddMonoidAlgebra ℚ Λ) :
    unitPoint Λ ∈ (PrimeSpectrum.basicOpen c : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).Opens)
      ↔ unitValue Λ c ≠ 0 :=
  Iff.rfl

variable {Λ}

/-- A non-empty sum of characters does not vanish at the unit point. -/
theorem unitPoint_mem_basicOpen_ratSum {a : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) :
    unitPoint Λ ∈
      (PrimeSpectrum.basicOpen (ratSum Λ a) : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ Λ))).Opens) :=
  (unitPoint_mem_basicOpen_iff Λ _).2 (unitValue_ratSum_pos ha).ne'

end UnitPoint

section Punctured

attribute [local instance] isIntegral_ratTorus

/-- The multiplicative group over `ℚ` without its unit point: the open subset where the
function `x - 1` does not vanish. -/
noncomputable def puncturedOpen : (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ))).Opens :=
  PrimeSpectrum.basicOpen (single 1 1 - 1 : AddMonoidAlgebra ℚ ℤ)

theorem unitPoint_notMem_puncturedOpen : unitPoint ℤ ∉ puncturedOpen := fun h => by
  have h1 := (unitPoint_mem_basicOpen_iff ℤ _).1 h
  rw [map_sub, unitValue_single, map_one, sub_self] at h1
  exact h1 rfl

theorem dense_puncturedOpen :
    Dense (puncturedOpen : Set ↥(Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ)))) := by
  have := isDomain_rat ℤ
  refine puncturedOpen.2.dense ?_
  rw [Set.nonempty_iff_ne_empty]
  intro h
  have h1 : (PrimeSpectrum.basicOpen (single 1 1 - 1 : AddMonoidAlgebra ℚ ℤ)) = ⊥ :=
    TopologicalSpace.Opens.ext h
  rw [PrimeSpectrum.basicOpen_eq_bot_iff, isNilpotent_iff_eq_zero, sub_eq_zero,
    AddMonoidAlgebra.one_def] at h1
  exact one_ne_zero ((single_left_inj one_ne_zero).1 h1)

/-- The chart of the multiplicative group without its unit point given by the inclusion into
the multiplicative group. -/
noncomputable def puncturedChart :
    (Spec (CommRingCat.of (AddMonoidAlgebra ℚ ℤ))).PartialIso puncturedOpen.toScheme :=
  (puncturedOpen.partialIsoOfDense dense_puncturedOpen).symm

/-- The multiplicative group without its unit point is an integral scheme. -/
theorem isIntegral_puncturedOpen : IsIntegral puncturedOpen.toScheme :=
  haveI : Nonempty puncturedOpen := by
    obtain ⟨x, hx⟩ := dense_puncturedOpen.nonempty
    exact ⟨⟨x, hx⟩⟩
  inferInstance

/-- The chart of the multiplicative group without its unit point is not defined at the unit
point. -/
theorem unitPoint_notMem_domain_puncturedChart :
    unitPoint ℤ ∉ puncturedChart.toRationalMap.domain := fun h =>
  unitPoint_notMem_puncturedOpen (domain_symm_partialIsoOfDense_le _ _ h)

end Punctured

end AlgebraicGeometry.PositiveChart
