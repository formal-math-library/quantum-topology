import Canon.AlgebraicGeometry.Shtuka.Lafforgue.LocalShtuka

universe w u

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra AlgebraicGeometry

namespace LocalShtukaSanity

set_option quotPrecheck false in set_option hygiene false in
/-- `R[[t]]/(tⁿ)`. -/
local notation "𝒪[" n "]" => PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}

set_option quotPrecheck false in set_option hygiene false in
/-- `G(R[[t]]) → G(R[[t]]/(tⁿ))`. -/
local notation "red[" n "]" =>
  pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}))

set_option quotPrecheck false in set_option hygiene false in
/-- `G_{mv}(R) → G_{nv}(R)`. -/
local notation "red[" m "↠" n "]" => pointsMap k H (Ideal.Quotient.factorₐ k
  (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (PowerSeries.X : PowerSeries R) hnm) :
    Ideal.span {(PowerSeries.X : PowerSeries R) ^ m} ≤ Ideal.span {PowerSeries.X ^ n}))

set_option quotPrecheck false in set_option hygiene false in
/-- `σ` on `G(R[[t]]/(tⁿ))`. -/
local notation "σ[" n "]" => pointsMap k H (Ideal.quotientMapₐ _
  (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k R))
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by
    rw [map_pow, PowerSeries.mapAlgHom_apply, PowerSeries.map_X]; rfl)))) :
  𝒪[n] →ₐ[k] 𝒪[n])

set_option quotPrecheck false in set_option hygiene false in
/-- `σ` on `G(R[[t]])`. -/
local notation "σA" => pointsMap k H (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k R))

set_option quotPrecheck false in set_option hygiene false in
/-- `σ` on `G(R((t)))`. -/
local notation "σL" => pointsMap k H (LaurentSeries.coeffFrobenius k R)

set_option quotPrecheck false in set_option hygiene false in
/-- `G(R[[t]]) → G(R((t)))`. -/
local notation "ι" => ArcGroup.toLoopGroup k H R

section

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

theorem pointsMap_pointsMap {A B C : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) (g : Points k H A) :
    pointsMap k H ψ (pointsMap k H φ g) = pointsMap k H (ψ.comp φ) g :=
  Units.ext rfl

theorem pointsMap_id {A : Type*} [CommRing A] [Algebra k A] (g : Points k H A) :
    pointsMap k H (AlgHom.id k A) g = g :=
  Units.ext rfl

theorem frobeniusAlgHom_self [Fintype k] : FiniteField.frobeniusAlgHom k k = AlgHom.id k k :=
  AlgHom.ext fun x => FiniteField.pow_card x

theorem mapAlgHom_id : PowerSeries.mapAlgHom (AlgHom.id k k) = AlgHom.id k (PowerSeries k) :=
  AlgHom.ext fun f => PowerSeries.ext fun n => by
    simp [PowerSeries.mapAlgHom_apply]

variable (R : Type*) [CommRing R] [Algebra k R]

theorem toLoopGroup_injective : Function.Injective (ArcGroup.toLoopGroup k H R) := by
  intro a b hab
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x =>
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R) ?_))
  exact congrArg (fun g : LoopGroup k H R => (g : WithConv (H →ₐ[k] LaurentSeries R)).ofConv x) hab

theorem red_red (m n : ℕ) (hnm : n ≤ m) (h : ArcGroup k H R) : red[m ↠ n] (red[m] h) = red[n] h :=
  Units.ext rfl

theorem σ_red [Fintype k] (n : ℕ) (h : ArcGroup k H R) : σ[n] (red[n] h) = red[n] (σA h) :=
  Units.ext rfl

theorem jetFrobenius_residueField [Fintype k] (n : ℕ)
    (g : Points k H (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ n}))
    (P : Ideal.span {(PowerSeries.X : PowerSeries k) ^ n} ≤ Ideal.comap
      (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k k))
      (Ideal.span {(PowerSeries.X : PowerSeries k) ^ n})) :
    pointsMap k H
        (Ideal.quotientMapₐ _ (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k k)) P) g
      = g := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g.val.ofConv x)
  show (Ideal.quotientMapₐ _ (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k k)) P)
    (g.val.ofConv x) = g.val.ofConv x
  rw [← hy]
  show Ideal.Quotient.mk _ (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k k) y) =
    Ideal.Quotient.mk _ y
  rw [frobeniusAlgHom_self, mapAlgHom_id]
  rfl

end

/-- `𝔾_m = Spec 𝔽₂[T, T⁻¹]`. -/
abbrev Gm := LaurentPolynomial (ZMod 2)

/-- The test ring `𝔽₂[T, T⁻¹]`, on which Frobenius moves `T`. -/
abbrev Rt := LaurentPolynomial (ZMod 2)

/-- The point of `𝔾_m(A)` given by a unit `u`. -/
def gmPoint {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (u : Aˣ) : Points (ZMod 2) Gm A :=
  Points.ofAlgHom (ZMod 2) Gm
    (AddMonoidAlgebra.lift (ZMod 2) A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u)))

/-- The value at `T` of a point of `𝔾_m`. -/
def ev {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (g : Points (ZMod 2) Gm A) : A :=
  (g : WithConv (Gm →ₐ[ZMod 2] A)).ofConv (LaurentPolynomial.T 1)

theorem ev_gmPoint {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (u : Aˣ) : ev (gmPoint u) = u := by
  change AddMonoidAlgebra.lift (ZMod 2) A ℤ _ (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]

theorem ev_pointsMap {A B : Type*} [CommRing A] [Algebra (ZMod 2) A] [CommRing B]
    [Algebra (ZMod 2) B] (ψ : A →ₐ[ZMod 2] B) (g : Points (ZMod 2) Gm A) :
    ev (pointsMap (ZMod 2) Gm ψ g) = ψ (ev g) :=
  rfl

theorem T_sq_ne_T :
    (LaurentPolynomial.T 1 : Rt) ^ Fintype.card (ZMod 2) ≠ LaurentPolynomial.T 1 := by
  rw [ZMod.card, LaurentPolynomial.T_pow, LaurentPolynomial.T, LaurentPolynomial.T]
  intro h
  have := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ZMod 2))).mp h
  norm_num at this

/-- The unit `T ∈ 𝔽₂[T, T⁻¹]`. -/
def unitT : Rtˣ := (LaurentPolynomial.isUnit_T 1).unit

/-- The unit `T t ∈ 𝔽₂[T, T⁻¹]((t))`. -/
def unitTt : (LaurentSeries Rt)ˣ where
  val := HahnSeries.single 1 (LaurentPolynomial.T 1)
  inv := HahnSeries.single (-1) (LaurentPolynomial.T (-1))
  val_inv := by rw [HahnSeries.single_mul_single, ← LaurentPolynomial.T_add]; simp
  inv_val := by rw [HahnSeries.single_mul_single, ← LaurentPolynomial.T_add]; simp

/-- The unit `1 + t ∈ 𝔽₂[[t]]`. -/
def unitOnePlusX : (PowerSeries (ZMod 2))ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit (1 + PowerSeries.X : PowerSeries (ZMod 2))).unit

/-- `(fg)(T) = f(T) g(T)`: `T` is group-like. -/
theorem ev_mul {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (f g : Points (ZMod 2) Gm A) :
    ev (f * g) = ev f * ev g := by
  simp only [ev, Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

/-- A point `g ∈ 𝔾_m(A)` is determined by its value `g(T)`. -/
theorem ev_injective {A : Type*} [CommRing A] [Algebra (ZMod 2) A] :
    Function.Injective (ev (A := A)) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint h) (Subsingleton.elim _ _)))

/-- The unit `t ∈ 𝔽₂[T, T⁻¹]((t))`. -/
def unitt : (LaurentSeries Rt)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

/-- The constant `T ∈ 𝔾_m(𝔽₂[T, T⁻¹][[t]])`, not fixed by `σ`. -/
def arcT : ArcGroup (ZMod 2) Gm Rt :=
  gmPoint (Units.map (PowerSeries.C (R := Rt)).toMonoidHom unitT)

/-- `(Id × Frob)^*(T t) = T² t`: the coefficient is squared and `t` is fixed (the absolute
Frobenius would give `T² t²`, the identity `T t`). -/
theorem coeffFrobenius_single :
    LaurentSeries.coeffFrobenius (ZMod 2) Rt (HahnSeries.single 1 (LaurentPolynomial.T 1)) =
      HahnSeries.single 1 (LaurentPolynomial.T 1 ^ Fintype.card (ZMod 2)) := by
  refine HahnSeries.ext (funext fun j => ?_)
  change ((HahnSeries.single (1 : ℤ) (LaurentPolynomial.T 1 : Rt)).map
    (FiniteField.frobeniusAlgHom (ZMod 2) Rt).toRingHom).coeff j = _
  rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs
  · rfl
  · exact map_zero _

/-- Agreement: on `R[[t]] ⊆ R((t))`, `(Id × Frob)^*` is `PowerSeries.mapAlgHom` of the Frobenius. -/
theorem coeffFrobenius_comp_ofPowerSeries {k : Type*} [Field k] [Fintype k] (R : Type*)
    [CommRing R] [Algebra k R] :
    (LaurentSeries.coeffFrobenius k R).comp (LaurentSeries.ofPowerSeriesAlgHom k R) =
      (LaurentSeries.ofPowerSeriesAlgHom k R).comp
        (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k R)) := by
  ext f n
  change HahnSeries.coeff (HahnSeries.map (HahnSeries.ofPowerSeries ℤ R f) _) n =
    HahnSeries.coeff (HahnSeries.ofPowerSeries ℤ R
      (PowerSeries.map (FiniteField.frobeniusAlgHom k R).toRingHom f)) n
  rw [HahnSeries.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp [PowerSeries.coeff_map]

section

variable {k : Type*} [Field k] [Fintype k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- Characterisation: the trivial local chtouca `(1, 1, 1)` has an automorphism with
`h₀ = h₁ = h₂ = h` iff `σ(h) = h`. -/
theorem localChtouca_aut_iff (R : Type*) [CommRing R] [Algebra k R] (h : ArcGroup k H R) :
    (∃ e : LocalChtouca.Iso (⟨1, 1, 1⟩ : LocalChtouca k H R) ⟨1, 1, 1⟩,
      e.h₀ = h ∧ e.h₁ = h ∧ e.h₂ = h) ↔ σA h = h := by
  constructor
  · rintro ⟨e, h0, -, h2⟩
    have := e.comm_θ
    rw [h0, h2] at this
    simpa using this.symm
  · intro hσ
    exact ⟨⟨h, h, h, by simp, by simp, by simp [hσ]⟩, rfl, rfl, rfl⟩

/-- Over `R = k(v)` (`Frob_{S/v} = id`) every `h ∈ G(k[[t]])` is an automorphism of the trivial
local chtouca. -/
theorem localChtouca_aut_residueField (h : ArcGroup k H k) :
    ∃ e : LocalChtouca.Iso (⟨1, 1, 1⟩ : LocalChtouca k H k) ⟨1, 1, 1⟩,
      e.h₀ = h ∧ e.h₁ = h ∧ e.h₂ = h :=
  (localChtouca_aut_iff k h).mpr (by rw [frobeniusAlgHom_self, mapAlgHom_id, pointsMap_id])

end

/-- Non-instance: over `𝔽₂[T, T⁻¹]`, the constant `T ∈ 𝔾_m(R[[t]])` is not an automorphism of the
trivial local chtouca (`σ(T) = T² ≠ T`). -/
theorem not_localChtouca_aut_T :
    ¬ ∃ e : LocalChtouca.Iso (⟨1, 1, 1⟩ : LocalChtouca (ZMod 2) Gm Rt) ⟨1, 1, 1⟩,
      e.h₀ = gmPoint (Units.map (PowerSeries.C (R := Rt)).toMonoidHom unitT) ∧
      e.h₁ = gmPoint (Units.map (PowerSeries.C (R := Rt)).toMonoidHom unitT) ∧
      e.h₂ = gmPoint (Units.map (PowerSeries.C (R := Rt)).toMonoidHom unitT) := by
  rw [localChtouca_aut_iff]
  intro h
  have h' := congrArg ev h
  rw [ev_pointsMap, ev_gmPoint, Units.coe_map, PowerSeries.mapAlgHom_apply] at h'
  change PowerSeries.map _ (PowerSeries.C _) = PowerSeries.C _ at h'
  rw [PowerSeries.map_C] at h'
  exact T_sq_ne_T (PowerSeries.C_injective h')

/-- A nondegenerate local chtouca over `𝔽₂[T, T⁻¹]`: `φ₁ = T t`, `φ₂ = 1`, `θ = 1`. -/
def gmLocalChtouca : LocalChtouca (ZMod 2) Gm Rt := ⟨gmPoint unitTt, 1, 1⟩

/-- A degenerate isomorphism: the automorphism `h = 1 + t` of the trivial local chtouca over the
point `Spec 𝔽₂ = v`, where `σ` is the identity. -/
theorem gmLocalIso_nonempty :
    Nonempty (LocalChtouca.Iso (⟨1, 1, 1⟩ : LocalChtouca (ZMod 2) Gm (ZMod 2)) ⟨1, 1, 1⟩) :=
  let ⟨e, _⟩ := localChtouca_aut_residueField (gmPoint unitOnePlusX)
  ⟨e⟩

/-- The local chtouca `(t, 1, T²)` over `𝔽₂[T, T⁻¹]`, the target of `gmLocalChtoucaIso`. -/
def gmLocalChtoucaTarget : LocalChtouca (ZMod 2) Gm Rt :=
  ⟨gmPoint unitt, 1, gmPoint (Units.map (PowerSeries.C (R := Rt)).toMonoidHom (unitT ^ 2))⟩

/-- A nondegenerate isomorphism over `𝔽₂[T, T⁻¹]`: `(T t, 1, 1) ≅ (t, 1, T²)` via `h₀ = T` (not
Frobenius-fixed) and `h₁ = h₂ = 1`; the `θ` law reads `T² · 1 = σ(T) · 1`. -/
def gmLocalChtoucaIso : LocalChtouca.Iso gmLocalChtouca gmLocalChtoucaTarget where
  h₀ := arcT
  h₁ := 1
  h₂ := 1
  comm₁ := by
    apply ev_injective
    rw [map_one, one_mul, ev_mul, ArcGroup.toLoopGroup]
    change ev (gmPoint unitt) * ev (pointsMap _ _ _ (gmPoint _)) = ev (gmPoint unitTt)
    rw [ev_pointsMap, ev_gmPoint, ev_gmPoint, ev_gmPoint, Units.coe_map]
    change HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ Rt (PowerSeries.C _) = _
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp [unitTt, unitT]
  comm₂ := by simp [gmLocalChtouca, gmLocalChtoucaTarget]
  comm_θ := by
    apply ev_injective
    simp only [gmLocalChtouca, gmLocalChtoucaTarget, mul_one]
    rw [arcT, ev_pointsMap, ev_gmPoint, ev_gmPoint, Units.coe_map,
      Units.coe_map, PowerSeries.mapAlgHom_apply]
    change PowerSeries.C _ = PowerSeries.map _ (PowerSeries.C _)
    rw [PowerSeries.map_C]
    simp [unitT, ZMod.card]

section

variable {k : Type*} [Field k] [Fintype k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- Characterisation (`Cht_1^{res(m,n)} = v/K_{m,n}`): every automorphism of the trivial restricted
chtouca has `h₂ ∈ K_{m,n}`. -/
theorem restricted_aut_mem (Z : Set (LoopGroup k H R × LoopGroup k H R)) (hZ : (1, 1) ∈ Z)
    (m n : ℕ) (hnm : n ≤ m) (e : RestrictedChtouca.Iso m hnm
      (⟨1, 1, hZ, 1⟩ : RestrictedChtouca k H R Z n) ⟨1, 1, hZ, 1⟩) :
    e.h₂ ∈ restrictedLevelSubgroup k H R m n hnm := by
  obtain ⟨h₀, h₁, h, hh, h1, h2, hθ⟩ := e.comm
  simp only [one_mul, mul_one] at h1 h2 hθ
  have e01 := toLoopGroup_injective R (h1.trans h2)
  show σ[n] (red[m ↠ n] e.h₂) = red[m ↠ n] e.h₂
  rw [← hh, red_red R m n hnm, ← e01] at hθ ⊢
  exact hθ.symm

/-- Characterisation (`Cht_1^{res(m,n)} = v/K_{m,n}`, injectivity): two automorphisms of the
trivial restricted chtouca with the same `h₂ ∈ G_{mv}(R)` are equal, so `e ↦ e.h₂` embeds the
automorphism group in `G_{mv}(R)` (the changes `h₀, h₁` of the Gr-point are not data). -/
theorem restricted_aut_ext (Z : Set (LoopGroup k H R × LoopGroup k H R)) (hZ : (1, 1) ∈ Z)
    (m n : ℕ) (hnm : n ≤ m) (e e' : RestrictedChtouca.Iso m hnm
      (⟨1, 1, hZ, 1⟩ : RestrictedChtouca k H R Z n) ⟨1, 1, hZ, 1⟩) (h : e.h₂ = e'.h₂) :
    e = e' := by
  cases e
  cases e'
  cases h
  rfl

/-- Characterisation (`Cht_1^{res(m,n)} = v/K_{m,n}`, surjectivity): every `g ∈ K_{m,n}(R)` with a
lift to `G(R[[t]])` is the `h₂` of an automorphism of the trivial restricted chtouca. -/
theorem restricted_aut_of_mem (Z : Set (LoopGroup k H R × LoopGroup k H R)) (hZ : (1, 1) ∈ Z)
    (m n : ℕ) (hnm : n ≤ m) (g : Points k H 𝒪[m]) (hg : g ∈ restrictedLevelSubgroup k H R m n hnm)
    (hlift : ∃ h : ArcGroup k H R, red[m] h = g) :
    ∃ e : RestrictedChtouca.Iso m hnm
      (⟨1, 1, hZ, 1⟩ : RestrictedChtouca k H R Z n) ⟨1, 1, hZ, 1⟩, e.h₂ = g := by
  obtain ⟨h, rfl⟩ := hlift
  have hσ : σ[n] (red[m ↠ n] (red[m] h)) = red[m ↠ n] (red[m] h) := hg
  rw [red_red R m n hnm] at hσ
  refine ⟨⟨red[m] h, h, h, h, rfl, by simp, by simp, ?_⟩, rfl⟩
  rw [one_mul, mul_one, red_red R m n hnm, hσ]

/-- Characterisation: an isomorphism of local chtoucas restricts (`θ` mod `tⁿ`, `h₂` mod `tᵐ`) to an
isomorphism of restricted chtoucas. -/
theorem restrict_iso (c c' : LocalChtouca k H R) (e : c.Iso c') (m n : ℕ) (hnm : n ≤ m) :
    Nonempty (RestrictedChtouca.Iso m hnm
      (⟨c.φ₁, c.φ₂, Set.mem_univ _, red[n] c.θ⟩ : RestrictedChtouca k H R Set.univ n)
      ⟨c'.φ₁, c'.φ₂, Set.mem_univ _, red[n] c'.θ⟩) := by
  refine ⟨⟨red[m] e.h₂, e.h₀, e.h₁, e.h₂, rfl, e.comm₁, e.comm₂, ?_⟩⟩
  have := congrArg (red[n]) e.comm_θ
  rw [map_mul, map_mul, ← σ_red] at this
  rw [red_red R m n hnm]
  exact this

/-- Degenerate `n = 0`: `G_{0v}` is trivial, so `K_{m,0} = G_{mv}`. -/
theorem restrictedLevelSubgroup_zero (m : ℕ) :
    restrictedLevelSubgroup k H R m 0 (Nat.zero_le m) = ⊤ := by
  have : Subsingleton (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ 0}) :=
    ⟨fun a b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]
      simp⟩
  refine eq_top_iff.mpr fun g _ => ?_
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => Subsingleton.elim _ _))

/-- The kernel of `G_{mv} → G_{nv}` lies in `K_{m,n}`. -/
theorem ker_le_restrictedLevelSubgroup (m n : ℕ) (hnm : n ≤ m) :
    (red[m ↠ n]).ker ≤ restrictedLevelSubgroup k H R m n hnm := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  show σ[n] (red[m ↠ n] g) = red[m ↠ n] g
  rw [hg, map_one]

end

/-- Over `R = k(v)` (Frobenius the identity) `K_{m,n}(k(v)) = G(k(v)[t]/tᵐ)`. -/
theorem restrictedLevelSubgroup_residueField {k : Type*} [Field k] [Fintype k] {H : Type*}
    [CommRing H] [HopfAlgebra k H] (m n : ℕ) (hnm : n ≤ m) :
    restrictedLevelSubgroup k H k m n hnm = ⊤ :=
  eq_top_iff.mpr fun _ _ => jetFrobenius_residueField _ _ _

/-- Over `𝔽₂[T, T⁻¹]`, the constant `T ∈ G_{1v}` is not in `K_{1,1}` (`σ(T) = T² ≠ T`). -/
theorem T_not_mem_restrictedLevelSubgroup :
    pointsMap (ZMod 2) Gm (Ideal.Quotient.mkₐ (ZMod 2)
        (Ideal.span {(PowerSeries.X : PowerSeries Rt) ^ 1}))
      (gmPoint (Units.map (PowerSeries.C (R := Rt)).toMonoidHom unitT)) ∉
      restrictedLevelSubgroup (ZMod 2) Gm Rt 1 1 le_rfl := by
  intro hg
  have h' := congrArg ev hg
  rw [ev_pointsMap, ev_pointsMap, ev_pointsMap, ev_gmPoint, Units.coe_map] at h'
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries Rt) ^ 1})
      (PowerSeries.map (FiniteField.frobeniusAlgHom (ZMod 2) Rt).toRingHom
        (PowerSeries.C (unitT : Rt))) =
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries Rt) ^ 1})
      (PowerSeries.C (unitT : Rt)) at h'
  rw [PowerSeries.map_C, Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_one,
    PowerSeries.X_dvd_iff, ← map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h'
  exact T_sq_ne_T h'

/-- A nondegenerate restricted chtouca over `𝔽₂[T, T⁻¹]`: `φ₁ = T t`, unbounded,
`θ = 1 ∈ G_{1v}`. -/
def gmRestrictedChtouca : RestrictedChtouca (ZMod 2) Gm Rt Set.univ 1 :=
  ⟨gmPoint unitTt, 1, Set.mem_univ _, 1⟩

/-- A degenerate isomorphism of restricted chtoucas over the point `Spec 𝔽₂ = v` (`σ` the
identity): the restriction of `h = 1 + t`. -/
theorem gmRestrictedIso_nonempty :
    Nonempty (RestrictedChtouca.Iso 2 (by norm_num : 1 ≤ 2)
      (⟨1, 1, Set.mem_univ _, 1⟩ : RestrictedChtouca (ZMod 2) Gm (ZMod 2) Set.univ 1)
      ⟨1, 1, Set.mem_univ _, 1⟩) := by
  obtain ⟨e⟩ := gmLocalIso_nonempty
  have := restrict_iso (ZMod 2) _ _ e 2 1 (by norm_num)
  simpa only [map_one] using this

/-- A nondegenerate isomorphism of restricted chtoucas over `𝔽₂[T, T⁻¹]` (`Z = univ`, `n = 1`,
`m = 2`): the restriction of `gmLocalChtoucaIso`, `(T t, 1, 1) ≅ (t, 1, T² mod t)` via `h₀ = T`. -/
theorem gmRestrictedChtoucaIso_nonempty :
    Nonempty (RestrictedChtouca.Iso 2 (by norm_num : 1 ≤ 2) gmRestrictedChtouca
      ⟨gmPoint unitt, 1, Set.mem_univ _, pointsMap (ZMod 2) Gm (Ideal.Quotient.mkₐ (ZMod 2)
        (Ideal.span {(PowerSeries.X : PowerSeries Rt) ^ 1})) gmLocalChtoucaTarget.θ⟩) := by
  have := restrict_iso Rt _ _ gmLocalChtoucaIso 2 1 (by norm_num)
  simp only [gmLocalChtouca, map_one] at this
  exact this

/-- Characterisation (`Fr` is a morphism of stacks): for an isomorphism `e`, any witnesses
`h₀, h₁` and lift `h` of `e.h₂` of its `comm` laws, and compatible lifts `θ̃, θ̃'`, `Fr(c')` is
`Fr(c)` with its torsors changed by `h₁`, `h` and `σ(h₁)`. -/
theorem partialFrobenius_iso {k : Type*} [Field k] [Fintype k] {H : Type*} [CommRing H]
    [HopfAlgebra k H] {R : Type*} [CommRing R] [Algebra k R]
    {Z : Set (LoopGroup k H R × LoopGroup k H R)} {m n : ℕ} {hnm : n ≤ m}
    (c c' : RestrictedChtouca k H R Z n) (e : RestrictedChtouca.Iso m hnm c c')
    (h₀ h₁ h : ArcGroup k H R) (_hh₂ : red[m] h = e.h₂) (h1 : c'.φ₁ * ι h₀ = ι h₁ * c.φ₁)
    (hh : c'.φ₂ * ι h₁ = ι h * c.φ₂) (θ θ' : ArcGroup k H R)
    (hθ : red[n] θ = c.θ) (hθ' : red[n] θ' = c'.θ) (hlift : θ' * h = σA h₀ * θ) :
    c'.partialFrobenius θ' hθ' = (ι h * (c.partialFrobenius θ hθ).1 * (ι h₁)⁻¹,
      σL (ι h₁) * (c.partialFrobenius θ hθ).2 * (ι h)⁻¹) := by
  have e1 : c'.φ₁ = ι h₁ * c.φ₁ * (ι h₀)⁻¹ := eq_mul_inv_of_mul_eq h1
  have e2 : θ' = σA h₀ * θ * h⁻¹ := eq_mul_inv_of_mul_eq hlift
  have e3 : σL (ι h₀) = ι (σA h₀) := by
    rw [ArcGroup.toLoopGroup, pointsMap_pointsMap, pointsMap_pointsMap,
      coeffFrobenius_comp_ofPowerSeries]
  refine Prod.ext (eq_mul_inv_of_mul_eq hh) ?_
  change σL c'.φ₁ * ι θ' = σL (ι h₁) * (σL c.φ₁ * ι θ) * (ι h)⁻¹
  rw [e1, e2, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, e3]
  group

/-- `Fr` of `(φ₁, φ₂, θ) = (T t, 1, 1)` over `𝔽₂[T, T⁻¹]` (lift `θ̃ = 1`) has second leg
`σ(T t) = T² t`. -/
theorem partialFrobenius_gm :
    ev (gmRestrictedChtouca.partialFrobenius 1 (map_one _)).2 =
      HahnSeries.single 1 (LaurentPolynomial.T 1 ^ Fintype.card (ZMod 2)) := by
  change ev (pointsMap (ZMod 2) Gm (LaurentSeries.coeffFrobenius (ZMod 2) Rt) (gmPoint unitTt) *
    ArcGroup.toLoopGroup (ZMod 2) Gm Rt 1) = _
  rw [map_one, mul_one, ev_pointsMap, ev_gmPoint]
  exact coeffFrobenius_single

/-- Degenerate `S = v`, `R = k(v)` (`Frob_{S/v} = id`): for any restricted chtouca and any lift `θ̃`
of `θ`, `Fr` is the plain relabelling `(φ₁, φ₂, θ) ↦ (φ₂, φ₁ θ̃)`. -/
theorem partialFrobenius_residueField {k : Type*} [Field k] [Fintype k] {H : Type*} [CommRing H]
    [HopfAlgebra k H] {Z : Set (LoopGroup k H k × LoopGroup k H k)} {n : ℕ}
    (c : RestrictedChtouca k H k Z n) (θ' : ArcGroup k H k)
    (hθ : pointsMap k H (Ideal.Quotient.mkₐ k
      (Ideal.span {(PowerSeries.X : PowerSeries k) ^ n})) θ' = c.θ) :
    c.partialFrobenius θ' hθ = (c.φ₂, c.φ₁ * ArcGroup.toLoopGroup k H k θ') := by
  have hσ : LaurentSeries.coeffFrobenius k k = AlgHom.id k (LaurentSeries k) := by
    ext f i
    change (HahnSeries.map f (FiniteField.frobeniusAlgHom k k).toRingHom).coeff i = f.coeff i
    rw [HahnSeries.map_coeff]
    exact FiniteField.pow_card _
  refine Prod.ext rfl ?_
  change pointsMap k H (LaurentSeries.coeffFrobenius k k) c.φ₁ * _ = _
  rw [hσ]
  rfl

section

variable (F : ShriekSheafFormalism.{w} (Type u)) {E LG Gr₁₂ Gr : Type u} [Field E] [Group LG]

/-- Degenerate `V = 𝟙` (`ev_𝟙` invertible): `C♭` is an isomorphism (the identity correspondence of
`E_v`). -/
theorem localModelCorrespondence_unit_isIso (S : FDRep E LG ⥤ F.D Gr) (π : Gr₁₂ → Gr) (o : Gr)
    (IC : F.D Gr₁₂) (Ev : F.D PUnit.{u + 1})
    (fusion : (F.pushShriek (TypeCat.ofHom π)).obj IC ≅ S.obj (𝟙_ _ ⊗ 𝟙_ _))
    (unit : S.obj (𝟙_ _) ≅ (F.pushShriek (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj Ev)
    (bc : (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj
        ((F.pushShriek (TypeCat.ofHom π)).obj IC) ≅
      (F.pushShriek (TypeCat.ofHom fun _ : ↥(π ⁻¹' {o}) => PUnit.unit)).obj
        ((F.pull (TypeCat.ofHom (Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂))).obj IC))
    (counit : (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj
      ((F.pushShriek (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj Ev) ≅ Ev) :
    IsIso (Chtouca.localModelCorrespondence F S π o IC (𝟙_ _) (𝟙_ _) Ev fusion unit bc counit) := by
  have : IsIso (ε_ (𝟙_ (FDRep E LG)) (𝟙_ (FDRep E LG))) := by
    change IsIso (ρ_ _).hom
    infer_instance
  unfold Chtouca.localModelCorrespondence
  infer_instance

/-- Characterisation: `C♭` factors through `S(ev_V)`; it vanishes when `S(ev_V) = 0`. -/
theorem localModelCorrespondence_eq_zero [∀ X, Preadditive (F.D X)]
    [∀ (X Y : Type u) (f : X ⟶ Y), (F.pull f).PreservesZeroMorphisms]
    (S : FDRep E LG ⥤ F.D Gr) (π : Gr₁₂ → Gr) (o : Gr) (IC : F.D Gr₁₂) (V Vd : FDRep E LG)
    [ExactPairing Vd V] (Ev : F.D PUnit.{u + 1})
    (fusion : (F.pushShriek (TypeCat.ofHom π)).obj IC ≅ S.obj (V ⊗ Vd))
    (unit : S.obj (𝟙_ _) ≅ (F.pushShriek (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj Ev)
    (bc : (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj
        ((F.pushShriek (TypeCat.ofHom π)).obj IC) ≅
      (F.pushShriek (TypeCat.ofHom fun _ : ↥(π ⁻¹' {o}) => PUnit.unit)).obj
        ((F.pull (TypeCat.ofHom (Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂))).obj IC))
    (counit : (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj
      ((F.pushShriek (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj Ev) ≅ Ev)
    (h : S.map (ε_ Vd V) = 0) :
    Chtouca.localModelCorrespondence F S π o IC V Vd Ev fusion unit bc counit = 0 := by
  unfold Chtouca.localModelCorrespondence
  rw [h]
  simp

end

end LocalShtukaSanity
