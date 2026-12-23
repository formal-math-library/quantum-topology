import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.GoodPolynomial
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.RatioOn

/-!
# The constant term of the ratio of the universal section

For families of sections generating along the two fibres, the ratio of the map of their universal
combination is, where the map is locally good, given by one polynomial in the coefficients, a unit.
Its constant term does not depend on the families, changes with the resolutions as a ratio does and
commutes with changes of base.

## Main definitions

* `DetCohomology.Weil.Twisted.Generators.IsSectionPolynomial`,
  `DetCohomology.Weil.Twisted.IsSectionScalar`.

## Main statements

* `DetCohomology.Weil.Twisted.existsUnique_isSectionScalar`,
  `DetCohomology.Weil.Twisted.IsSectionScalar.isUnit`,
  `DetCohomology.Weil.Twisted.IsSectionScalar.change`,
  `DetCohomology.Weil.Twisted.IsSectionScalar.map`.
-/

open MvPolynomial TensorProduct

universe u

namespace DetCohomology.Weil

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R : Type u} [CommRing R] {P : Type u} [CommRing P] [Algebra R P] {r : ℕ}
  {Q : Charts R P} {E : Bundle Q r} {L M : Twisted E}

namespace Twisted.Generators

section Append

/-- Both pairs of families together. -/
noncomputable def append (G G' : M.Generators) : M.Generators where
  n₀ := G.n₀ + G'.n₀
  n₁ := G.n₁ + G'.n₁
  v := Fin.append G.v G'.v
  w := Fin.append G.w G'.w
  v_mem₀ := Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact G.v_mem₀ i)
    fun i ↦ by rw [Fin.append_right]; exact G'.v_mem₀ i
  w_mem₁ := Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact G.w_mem₁ i)
    fun i ↦ by rw [Fin.append_right]; exact G'.w_mem₁ i
  v_vanish := Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact G.v_vanish i)
    fun i ↦ by rw [Fin.append_right]; exact G'.v_vanish i
  w_vanish := Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact G.w_vanish i)
    fun i ↦ by rw [Fin.append_right]; exact G'.w_vanish i
  gen₀ y hy := by
    obtain ⟨c, z, hz, rfl⟩ := G.gen₀ y hy
    exact ⟨Fin.append c 0, z, hz, by simp [Fin.sum_univ_add]⟩
  gen₁ y hy := by
    obtain ⟨c, z, hz, rfl⟩ := G.gen₁ y hy
    exact ⟨Fin.append c 0, z, hz, by simp [Fin.sum_univ_add]⟩

end Append

variable (G : M.Generators)

/-- The coefficients of the universal combination. -/
abbrev Scalars : Type u :=
  MvPolynomial (Fin G.n₀ ⊕ Fin G.n₁) R

/-- The map of the universal combination. -/
noncomputable def univ (L : Twisted E) :
    Map (L.baseChange G.Scalars).trivial (M.baseChange G.Scalars) :=
  G.map (M.baseChangeHom G.Scalars) (L.baseChange G.Scalars) X

/-- The resolutions over the coefficients. -/
noncomputable abbrev univRes (A : MapResolutions L.trivial M) :
    MapResolutions (L.baseChange G.Scalars).trivial (M.baseChange G.Scalars) :=
  A.baseChange
    (Twisted.Hom.trivial (g := E.baseChangeHom G.Scalars) (L := L) (L' := L.baseChange G.Scalars))
    (M.baseChangeHom G.Scalars)

/-- Wherever a good polynomial of unit content in the first coefficients is invertible the
polynomial is the ratio of the universal combination. -/
def IsSectionPolynomial (A : MapResolutions L.trivial M) (p : G.Scalars) : Prop :=
  ∀ a : MvPolynomial (Fin G.n₀) R, G.IsGood₀ a → Ideal.span (Set.range a.coeff) = ⊤ →
    (G.univ L).IsRatioOn (G.univRes A) (Localization.Away (rename Sum.inl a : G.Scalars))
      (algebraMap _ _ p)

variable {G}

theorem IsGood₀.locallyGood_univ {a : MvPolynomial (Fin G.n₀) R} (ha : G.IsGood₀ a)
    (W : Type u) [CommRing W] [Algebra G.Scalars W]
    (hu : IsUnit (algebraMap G.Scalars W (rename Sum.inl a))) :
    ((G.univ L).baseChange W).LocallyGood := by
  let := ((algebraMap G.Scalars W).comp (algebraMap R G.Scalars)).toAlgebra
  have : IsScalarTower R G.Scalars W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let m := (M.baseChangeHom G.Scalars).comp ((M.baseChange G.Scalars).baseChangeHom W)
  refine (ha _ _ _ _ _ _ _ m ((L.baseChange G.Scalars).baseChange W)
    (fun s ↦ algebraMap G.Scalars W (X s)) ?_).comm ((G.comm_map (M.baseChangeHom G.Scalars)
      (L.baseChange G.Scalars) ((L.baseChange G.Scalars).baseChange W) m X).factor
        ((G.univ L).comm_baseChange W))
  rwa [show (fun s ↦ algebraMap G.Scalars W (X s)) ∘ Sum.inl =
    algebraMap G.Scalars W ∘ (X ∘ Sum.inl) from rfl, aeval_algebraMap_apply,
    show aeval (X ∘ Sum.inl : _ → G.Scalars) a = rename Sum.inl a by
      rw [← aeval_rename, aeval_X_left_apply]]

theorem IsGood₁.locallyGood_univ {b : MvPolynomial (Fin G.n₁) R} (hb : G.IsGood₁ b)
    (W : Type u) [CommRing W] [Algebra G.Scalars W]
    (hu : IsUnit (algebraMap G.Scalars W (rename Sum.inr b))) :
    ((G.univ L).baseChange W).LocallyGood := by
  let := ((algebraMap G.Scalars W).comp (algebraMap R G.Scalars)).toAlgebra
  have : IsScalarTower R G.Scalars W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let m := (M.baseChangeHom G.Scalars).comp ((M.baseChange G.Scalars).baseChangeHom W)
  refine (hb _ _ _ _ _ _ _ m ((L.baseChange G.Scalars).baseChange W)
    (fun s ↦ algebraMap G.Scalars W (X s)) ?_).comm ((G.comm_map (M.baseChangeHom G.Scalars)
      (L.baseChange G.Scalars) ((L.baseChange G.Scalars).baseChange W) m X).factor
        ((G.univ L).comm_baseChange W))
  rwa [show (fun s ↦ algebraMap G.Scalars W (X s)) ∘ Sum.inr =
    algebraMap G.Scalars W ∘ (X ∘ Sum.inr) from rfl, aeval_algebraMap_apply,
    show aeval (X ∘ Sum.inr : _ → G.Scalars) b = rename Sum.inr b by
      rw [← aeval_rename, aeval_X_left_apply]]

variable (G)

theorem exists_isGood₀_self :
    ∃ a, G.IsGood₀ a ∧ Ideal.span (Set.range a.coeff) = ⊤ := by
  obtain ⟨a, ha, hc⟩ := G.exists_isGood₀ (e := id) Function.injective_id G.gen₀
  exact ⟨a, ha, by rwa [← rename_id_apply a, killCompl_rename_app] at hc⟩

theorem exists_isGood₁_self :
    ∃ b, G.IsGood₁ b ∧ Ideal.span (Set.range b.coeff) = ⊤ := by
  obtain ⟨b, hb, hc⟩ := G.exists_isGood₁ (e := id) Function.injective_id G.gen₁
  exact ⟨b, hb, by rwa [← rename_id_apply b, killCompl_rename_app] at hc⟩

variable {A : MapResolutions L.trivial M}

theorem existsUnique_isSectionPolynomial (A : MapResolutions L.trivial M) :
    ∃! p, G.IsSectionPolynomial A p := by
  obtain ⟨a, ha, hac⟩ := G.exists_isGood₀_self
  obtain ⟨b, hb, hbc⟩ := G.exists_isGood₁_self
  let N₀ : G.Scalars := rename Sum.inl a
  let N₁ : G.Scalars := rename Sum.inr b
  have hgood₀ := ha.locallyGood_univ (L := L) (Localization.Away N₀)
    (IsLocalization.Away.algebraMap_isUnit N₀)
  have hgood₁ := hb.locallyGood_univ (L := L) (Localization.Away N₁)
    (IsLocalization.Away.algebraMap_isUnit N₁)
  obtain ⟨x, hx, -⟩ := Map.existsUnique_isRatio hgood₀ ((G.univRes A).baseChange
    (Twisted.baseChangeHom _ _) (Twisted.baseChangeHom _ _))
  obtain ⟨y, hy, -⟩ := Map.existsUnique_isRatio hgood₁ ((G.univRes A).baseChange
    (Twisted.baseChangeHom _ _) (Twisted.baseChangeHom _ _))
  rw [Map.isRatio_baseChange_iff] at hx hy
  let T := Localization.Away (N₀ * N₁)
  let φ₀ : Localization.Away N₀ →+* T := IsLocalization.Away.awayToAwayRight N₀ N₁
  let φ₁ : Localization.Away N₁ →+* T := IsLocalization.Away.awayToAwayLeft N₁ N₀
  let := φ₀.toAlgebra
  let := φ₁.toAlgebra
  have : IsScalarTower G.Scalars (Localization.Away N₀) T := IsScalarTower.of_algebraMap_eq fun z ↦
    (IsLocalization.Away.awayToAwayRight_eq N₀ N₁ z).symm
  have : IsScalarTower G.Scalars (Localization.Away N₁) T := IsScalarTower.of_algebraMap_eq fun z ↦
    (IsLocalization.Away.awayToAwayLeft_eq N₁ N₀ z).symm
  have hT : IsUnit (algebraMap G.Scalars T N₀) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := T) (N₀ * N₁)
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hxy : φ₀ x = φ₁ y := (hx.map T).eq (ha.locallyGood_univ T hT) (hy.map T)
  obtain ⟨p, ⟨hpx, hpy⟩, -⟩ := existsUnique_polynomial_of_away hac hbc x y hxy
  refine ⟨p, fun a' ha' hac' ↦ ?_,
    fun p' hp' ↦ injective_algebraMap_away hac (Eq.trans ?_ hpx.symm)⟩
  · let N' : G.Scalars := rename Sum.inl a'
    obtain ⟨x', hx', -⟩ := Map.existsUnique_isRatio (ha'.locallyGood_univ (L := L)
      (Localization.Away N') (IsLocalization.Away.algebraMap_isUnit N'))
      ((G.univRes A).baseChange (Twisted.baseChangeHom _ _) (Twisted.baseChangeHom _ _))
    rw [Map.isRatio_baseChange_iff] at hx'
    suffices h : algebraMap _ _ p = x' by rw [h]; exact hx'
    let T' := Localization.Away (N' * N₀)
    let ψ' : Localization.Away N' →+* T' := IsLocalization.Away.awayToAwayRight N' N₀
    let ψ₀ : Localization.Away N₀ →+* T' := IsLocalization.Away.awayToAwayLeft N₀ N'
    let := ψ'.toAlgebra
    let := ψ₀.toAlgebra
    have : IsScalarTower G.Scalars (Localization.Away N') T' :=
      IsScalarTower.of_algebraMap_eq fun z ↦
        (IsLocalization.Away.awayToAwayRight_eq N' N₀ z).symm
    have : IsScalarTower G.Scalars (Localization.Away N₀) T' :=
      IsScalarTower.of_algebraMap_eq fun z ↦
        (IsLocalization.Away.awayToAwayLeft_eq N₀ N' z).symm
    have hT' : IsUnit (algebraMap G.Scalars T' N₀) := by
      have := IsLocalization.Away.algebraMap_isUnit (S := T') (N' * N₀)
      rw [map_mul] at this
      exact isUnit_of_mul_isUnit_right this
    have e : ψ' x' = ψ₀ x := (hx'.map T').eq (ha.locallyGood_univ T' hT') (hx.map T')
    rw [← hpx, IsLocalization.Away.awayToAwayLeft_eq] at e
    obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj N' x'
    have hN : ∀ c : MvPolynomial (Fin G.n₀) R, Ideal.span (Set.range c.coeff) = ⊤ →
        (rename Sum.inl c : G.Scalars) ∈ nonZeroDivisors G.Scalars := fun c hc ↦
      mem_nonZeroDivisors_of_span_coeff (span_coeff_rename hc Sum.inl_injective)
    have h := congrArg ψ' hq
    rw [map_mul, map_pow, e, IsLocalization.Away.awayToAwayRight_eq,
      IsLocalization.Away.awayToAwayRight_eq, ← map_pow, ← map_mul] at h
    rw [← ((IsLocalization.Away.algebraMap_isUnit N').pow n).mul_left_inj, hq, ← map_pow, ← map_mul,
      IsLocalization.injective T' (Submonoid.powers_le.2 (mul_mem (hN a' hac') (hN a hac))) h]
  · exact (hp' a ha hac).eq hgood₀ hx

variable {G}

/-- The polynomial is a unit. -/
theorem IsSectionPolynomial.isUnit {p : G.Scalars} (hp : G.IsSectionPolynomial A p) : IsUnit p := by
  obtain ⟨a, ha, hac⟩ := G.exists_isGood₀_self
  obtain ⟨b, hb, hbc⟩ := G.exists_isGood₁_self
  refine isUnit_of_away hac hbc ((Map.isRatio_baseChange_iff.2 (hp a ha hac)).isUnit
    (ha.locallyGood_univ _ (IsLocalization.Away.algebraMap_isUnit _))) ?_
  obtain ⟨y, hy, -⟩ := Map.existsUnique_isRatio (hb.locallyGood_univ (L := L)
    (Localization.Away (rename Sum.inr b : G.Scalars)) (IsLocalization.Away.algebraMap_isUnit _))
    ((G.univRes A).baseChange (Twisted.baseChangeHom _ _) (Twisted.baseChangeHom _ _))
  have hyu := hy.isUnit (hb.locallyGood_univ _ (IsLocalization.Away.algebraMap_isUnit _))
  rw [Map.isRatio_baseChange_iff] at hy
  let N₀ : G.Scalars := rename Sum.inl a
  let N₁ : G.Scalars := rename Sum.inr b
  let T := Localization.Away (N₀ * N₁)
  let φ₀ : Localization.Away N₀ →+* T := IsLocalization.Away.awayToAwayRight N₀ N₁
  let φ₁ : Localization.Away N₁ →+* T := IsLocalization.Away.awayToAwayLeft N₁ N₀
  let := φ₀.toAlgebra
  let := φ₁.toAlgebra
  have : IsScalarTower G.Scalars (Localization.Away N₀) T := IsScalarTower.of_algebraMap_eq fun z ↦
    (IsLocalization.Away.awayToAwayRight_eq N₀ N₁ z).symm
  have : IsScalarTower G.Scalars (Localization.Away N₁) T := IsScalarTower.of_algebraMap_eq fun z ↦
    (IsLocalization.Away.awayToAwayLeft_eq N₁ N₀ z).symm
  have hT : IsUnit (algebraMap G.Scalars T N₀) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := T) (N₀ * N₁)
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨q, ⟨hqx, hqy⟩, -⟩ := existsUnique_polynomial_of_away hac hbc _ y
    (((hp a ha hac).map T).eq (ha.locallyGood_univ T hT) (hy.map T))
  rwa [← show q = p from injective_algebraMap_away hac hqx, hqy]

/-- The polynomial gives the ratio of the combination with the images of the variables. -/
theorem isRatioOn_specialise {p : G.Scalars} (hp : G.IsSectionPolynomial A p)
    {a : MvPolynomial (Fin G.n₀) R} (ha : G.IsGood₀ a)
    (hac : Ideal.span (Set.range a.coeff) = ⊤) {S : Type u} [CommRing S] [Algebra R S]
    [Algebra G.Scalars S] [IsScalarTower R G.Scalars S] {P' : Type u} [CommRing P'] [Algebra S P']
    [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
    {g : Bundle.Hom h E E'} {M' : Twisted E'} (m : Twisted.Hom g M M') (L' : Twisted E')
    (W : Type u) [CommRing W] [Algebra S W] [Algebra G.Scalars W] [IsScalarTower G.Scalars S W]
    (hu : IsUnit (algebraMap G.Scalars W (rename Sum.inl a))) :
    (G.map m L' fun s ↦ algebraMap G.Scalars S (X s)).IsRatioOn
      (A.baseChange (Twisted.Hom.trivial (g := g) (L := L) (L' := L')) m) W
      (algebraMap G.Scalars W p) := by
  let := ((algebraMap S P').comp (algebraMap G.Scalars S)).toAlgebra
  have : IsScalarTower G.Scalars S P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R G.Scalars P' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    show _ = algebraMap S P' (algebraMap G.Scalars S (algebraMap R G.Scalars c))
    rw [← IsScalarTower.algebraMap_apply R G.Scalars S, ← IsScalarTower.algebraMap_apply R S P']
  let N : G.Scalars := rename Sum.inl a
  let := (IsLocalization.Away.lift N (g := algebraMap G.Scalars W) hu :
    Localization.Away N →+* W).toAlgebra
  have : IsScalarTower G.Scalars (Localization.Away N) W :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq N hu x).symm
  have h' := (hp a ha hac).comm
    (G.comm_map (M.baseChangeHom G.Scalars) (L.baseChange G.Scalars) L' m X) W
  rw [← IsScalarTower.algebraMap_apply] at h'
  have hc : Twisted.Hom.IsComp
      (Twisted.Hom.trivial (g := E.baseChangeHom G.Scalars) (L := L) (L' := L.baseChange G.Scalars))
      (Twisted.Hom.trivial (g := (E.baseChangeHom G.Scalars).factor g) (L' := L'))
      (Twisted.Hom.trivial (g := g) (L := L) (L' := L')) :=
    ⟨fun x ↦ factorRing_apply _ _ x, BaseMap.factor_apply _ _ _, BaseMap.factor_apply _ _ _⟩
  exact (Map.IsRatioOn.iff_of_isComp hc (isComp_factor _ _)).1 h'

theorem constantCoeff_killCompl {σ τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (p : MvPolynomial τ R) : constantCoeff (MvPolynomial.killCompl he p) = constantCoeff p := by
  refine RingHom.congr_fun (f := constantCoeff.comp (MvPolynomial.killCompl he).toRingHom) ?_ p
  refine MvPolynomial.ringHom_ext (fun c ↦ by simp) fun i ↦ ?_
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killCompl, aeval_X]
  split <;> simp

/-- Subfamilies give the polynomial with the other variables killed. -/
theorem IsSectionPolynomial.eq_killCompl {G' : M.Generators} {p' : G'.Scalars} {p : G.Scalars}
    (hp' : G'.IsSectionPolynomial A p') (hp : G.IsSectionPolynomial A p)
    {e₀ : Fin G.n₀ → Fin G'.n₀} {e₁ : Fin G.n₁ → Fin G'.n₁} (he₀ : Function.Injective e₀)
    (he₁ : Function.Injective e₁) (hv : ∀ i, G'.v (e₀ i) = G.v i)
    (hw : ∀ j, G'.w (e₁ j) = G.w j) :
    p = MvPolynomial.killCompl (he₀.sumMap he₁) p' := by
  let π := MvPolynomial.killCompl (R := R) (he₀.sumMap he₁)
  obtain ⟨a', ha', hac⟩ := G'.exists_isGood₀ he₀ fun y hy ↦ by
    obtain ⟨c, z, hz, rfl⟩ := G.gen₀ y hy
    exact ⟨c, z, hz, by simp only [hv]⟩
  have hac' : Ideal.span (Set.range a'.coeff) = ⊤ := top_le_iff.1 (hac ▸ Ideal.span_le.2 (by
    rintro _ ⟨d, rfl⟩
    exact Ideal.subset_span ⟨_, (coeff_killCompl he₀).symm⟩))
  have ha : G.IsGood₀ (MvPolynomial.killCompl he₀ a') := ha'.killCompl he₀ he₁ hv hw
  have hπ : ∀ c, π (rename Sum.inl c) = rename Sum.inl (MvPolynomial.killCompl he₀ c) := by
    refine fun c ↦ AlgHom.congr_fun (φ₁ := π.comp (rename Sum.inl))
      (φ₂ := (rename Sum.inl).comp (MvPolynomial.killCompl he₀)) (algHom_ext fun i ↦ ?_) c
    simp only [AlgHom.comp_apply, rename_X, π, killCompl, aeval_X]
    by_cases hi : i ∈ Set.range e₀
    · obtain ⟨k, rfl⟩ := hi
      rw [dif_pos ⟨Sum.inl k, rfl⟩, dif_pos ⟨k, rfl⟩, rename_X]
      congr 1
      refine (Equiv.ofInjective_symm_apply (he₀.sumMap he₁) (Sum.inl k)).trans ?_
      rw [Equiv.ofInjective_symm_apply]
    · rw [dif_neg hi, dif_neg, map_zero]
      rintro ⟨k | k, hk⟩
      exacts [hi ⟨k, Sum.inl_injective hk⟩, Sum.inr_ne_inl hk]
  let := π.toRingHom.toAlgebra
  have : IsScalarTower R G'.Scalars G.Scalars :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  let N : G.Scalars := rename Sum.inl (MvPolynomial.killCompl he₀ a')
  let W := Localization.Away N
  have hu : IsUnit (algebraMap G'.Scalars W (rename Sum.inl a')) := by
    rw [IsScalarTower.algebraMap_apply G'.Scalars G.Scalars W]
    show IsUnit (algebraMap G.Scalars W (π (rename Sum.inl a')))
    rw [hπ]
    exact IsLocalization.Away.algebraMap_isUnit N
  have h' := isRatioOn_specialise hp' ha' hac' (M.baseChangeHom G.Scalars)
    (L.baseChange G.Scalars) W hu
  have hx : (fun s ↦ algebraMap G'.Scalars G.Scalars (X s)) =
      Sum.elim (Function.extend e₀ ((X : _ → G.Scalars) ∘ Sum.inl) 0)
        (Function.extend e₁ ((X : _ → G.Scalars) ∘ Sum.inr) 0) := funext fun s ↦ by
    show π (X s) = _
    rcases s with i | j
    · by_cases hi : i ∈ Set.range e₀
      · obtain ⟨k, rfl⟩ := hi
        rw [Sum.elim_inl, he₀.extend_apply,
          show Sum.inl (e₀ k) = Sum.map e₀ e₁ (Sum.inl k) from rfl,
          ← rename_X (f := Sum.map e₀ e₁), killCompl_rename_app]
        rfl
      · rw [Sum.elim_inl, Function.extend_apply' _ _ _ hi]
        simp only [π, killCompl, aeval_X]
        rw [dif_neg]
        · rfl
        rintro ⟨k | k, hk⟩
        exacts [hi ⟨k, Sum.inl_injective hk⟩, Sum.inr_ne_inl hk]
    · by_cases hj : j ∈ Set.range e₁
      · obtain ⟨k, rfl⟩ := hj
        rw [Sum.elim_inr, he₁.extend_apply,
          show Sum.inr (e₁ k) = Sum.map e₀ e₁ (Sum.inr k) from rfl,
          ← rename_X (f := Sum.map e₀ e₁), killCompl_rename_app]
        rfl
      · rw [Sum.elim_inr, Function.extend_apply' _ _ _ hj]
        simp only [π, killCompl, aeval_X]
        rw [dif_neg]
        · rfl
        rintro ⟨k | k, hk⟩
        exacts [Sum.inl_ne_inr hk, hj ⟨k, Sum.inr_injective hk⟩]
  unfold Generators.map at h'
  simp only [hx, G.comb_extend G' he₀ he₁ hv hw] at h'
  exact injective_algebraMap_away hac
    ((hp _ ha hac).eq (ha.locallyGood_univ W (IsLocalization.Away.algebraMap_isUnit N)) h')

end Twisted.Generators

namespace Twisted

variable (L M)

/-- The constant term of the ratio of the universal combination of some families. -/
def IsSectionScalar (A : MapResolutions L.trivial M) (c : R) : Prop :=
  ∃ (G : M.Generators) (p : G.Scalars), G.IsSectionPolynomial A p ∧ constantCoeff p = c

variable {L M} {A : MapResolutions L.trivial M} {c : R}

/-- The constant term is a unit. -/
theorem IsSectionScalar.isUnit (hc : L.IsSectionScalar M A c) : IsUnit c := by
  obtain ⟨G, p, hp, rfl⟩ := hc
  exact hp.isUnit.map constantCoeff

/-- The constant term does not depend on the families. -/
theorem IsSectionScalar.eq {c' : R} (hc : L.IsSectionScalar M A c)
    (hc' : L.IsSectionScalar M A c') : c = c' := by
  obtain ⟨G, p, hp, rfl⟩ := hc
  obtain ⟨G', p', hp', rfl⟩ := hc'
  obtain ⟨q, hq, -⟩ := (G.append G').existsUnique_isSectionPolynomial A
  rw [hq.eq_killCompl hp (e₀ := Fin.castAdd G'.n₀) (e₁ := Fin.castAdd G'.n₁)
      (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _) (Fin.append_left _ _)
      (Fin.append_left _ _),
    hq.eq_killCompl hp' (e₀ := Fin.natAdd G.n₀) (e₁ := Fin.natAdd G.n₁)
      (Fin.natAdd_injective _ _) (Fin.natAdd_injective _ _) (Fin.append_right _ _)
      (Fin.append_right _ _),
    Generators.constantCoeff_killCompl, Generators.constantCoeff_killCompl]

/-- Given such families there is one constant term. -/
theorem existsUnique_isSectionScalar (L M : Twisted E) (hG : Nonempty M.Generators)
    (A : MapResolutions L.trivial M) : ∃! c, L.IsSectionScalar M A c := by
  obtain ⟨G⟩ := hG
  obtain ⟨p, hp, -⟩ := G.existsUnique_isSectionPolynomial A
  exact ⟨_, ⟨G, p, hp, rfl⟩, fun c' hc' ↦ hc'.eq ⟨G, p, hp, rfl⟩⟩

/-- The constant term changes with the resolutions as a ratio does. -/
theorem IsSectionScalar.change (hc : L.IsSectionScalar M A c) {A' : MapResolutions L.trivial M}
    {c' : R} (hc' : L.IsSectionScalar M A' c') : A.IsChange A' c c' := by
  obtain ⟨G, p, hp, rfl⟩ := hc
  obtain ⟨p', hp', -⟩ := G.existsUnique_isSectionPolynomial A'
  rw [hc'.eq ⟨G, p', hp', rfl⟩]
  obtain ⟨a, ha, hac⟩ := G.exists_isGood₀_self
  let N : G.Scalars := rename Sum.inl a
  exact Resolutions.IsChange.retract ((hp a ha hac).isChange (hp' a ha hac)
    (ha.locallyGood_univ (Localization.Away N) (IsLocalization.Away.algebraMap_isUnit N))
    (injective_algebraMap_away hac)) constantCoeff (constantCoeff_C _)

section Map

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {M' : Twisted E'}

/-- The constant term commutes with changes of base. -/
theorem IsSectionScalar.map (L' : Twisted E') (m : Twisted.Hom g M M')
    (hc : L.IsSectionScalar M A c) :
    L'.IsSectionScalar M'
      (A.baseChange (Twisted.Hom.trivial (g := g) (L := L) (L' := L')) m) (algebraMap R S c) := by
  obtain ⟨G, p, hp, rfl⟩ := hc
  let G' := G.baseChange m
  obtain ⟨p', hp', -⟩ := G'.existsUnique_isSectionPolynomial
    (A.baseChange (Twisted.Hom.trivial (g := g) (L := L) (L' := L')) m)
  refine ⟨G', p', hp', ?_⟩
  obtain ⟨a, ha, hac⟩ := G.exists_isGood₀_self
  have hac' : Ideal.span (Set.range (MvPolynomial.map (algebraMap R S) a).coeff) = ⊤ := by
    rw [← Ideal.map_top (algebraMap R S), ← hac, Ideal.map_span, ← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext fun d ↦ coeff_map _ a d))
  let φ : G.Scalars →+* G'.Scalars := MvPolynomial.map (algebraMap R S)
  let := φ.toAlgebra
  let := ((algebraMap S G'.Scalars).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S G'.Scalars := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R G.Scalars G'.Scalars := IsScalarTower.of_algebraMap_eq fun x ↦
    (MvPolynomial.map_C _ x).symm
  let N : G'.Scalars := rename Sum.inl (MvPolynomial.map (algebraMap R S) a)
  let W := Localization.Away N
  have hu : IsUnit (algebraMap G.Scalars W (rename Sum.inl a)) := by
    rw [IsScalarTower.algebraMap_apply G.Scalars G'.Scalars W]
    show IsUnit (algebraMap G'.Scalars W (MvPolynomial.map (algebraMap R S) (rename Sum.inl a)))
    exact (congrArg (fun z ↦ IsUnit (algebraMap G'.Scalars W z))
      (MvPolynomial.map_rename (algebraMap R S) Sum.inl a)).mpr
        (IsLocalization.Away.algebraMap_isUnit N)
  have h' := Generators.isRatioOn_specialise hp ha hac (m.comp (M'.baseChangeHom G'.Scalars))
    (L'.baseChange G'.Scalars) W hu
  have hmap : (G.map (m.comp (M'.baseChangeHom G'.Scalars)) (L'.baseChange G'.Scalars)
      fun s ↦ algebraMap G.Scalars G'.Scalars (X s)) = G'.univ L' := by
    rw [show (fun s ↦ algebraMap G.Scalars G'.Scalars (X s)) = X from
      funext fun s ↦ MvPolynomial.map_X _ s]
    rfl
  rw [hmap] at h'
  have hcomp : Twisted.Hom.IsComp (Twisted.Hom.trivial (g := g) (L := L) (L' := L'))
      (Twisted.Hom.trivial (g := E'.baseChangeHom G'.Scalars) (L' := L'.baseChange G'.Scalars))
      (Twisted.Hom.trivial (g := g.comp (E'.baseChangeHom G'.Scalars)) (L := L)
        (L' := L'.baseChange G'.Scalars)) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h'' := (Map.IsRatioOn.iff_of_isComp hcomp
    (Twisted.Hom.isComp_comp m (M'.baseChangeHom G'.Scalars))).2 h'
  rw [show p' = φ p from injective_algebraMap_away hac'
    ((hp' _ (ha.baseChange m) hac').eq
      ((ha.baseChange m).locallyGood_univ W (IsLocalization.Away.algebraMap_isUnit N)) h'')]
  exact MvPolynomial.constantCoeff_map _ _

end Map

end Twisted

end DetCohomology.Weil
