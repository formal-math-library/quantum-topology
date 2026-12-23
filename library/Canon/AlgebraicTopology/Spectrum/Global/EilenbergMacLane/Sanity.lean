import Canon.AlgebraicTopology.Spectrum.Global.EilenbergMacLane
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

open CategoryTheory OnePoint OrthogonalSpectrum
open scoped Matrix Wreath

local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

/-- The non-base point of `S⁰`. -/
local notation "pt₀" => ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))

noncomputable section

namespace EilenbergMacLaneSanity

/-- A finitely supported function on `S⁰` vanishing at `∞` is a multiple of the non-base point. -/
theorem finsupp_sphereZero_eq_single {A : Type*} [AddCommMonoid A] (f : 𝕊 0 →₀ A)
    (hf : f ∞ = 0) : f = Finsupp.single pt₀ (f pt₀) := by
  ext y
  induction y using OnePoint.rec with
  | infty => simp [hf]
  | coe a => rw [Subsingleton.elim a 0]; simp

/-- The reflection `-1` lies in `O(1)`. -/
theorem neg_one_mem_orthogonalGroup_one :
    (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simp

/-- The reflection `-1 ∈ O(1)` acts on `ℤ[S¹]` through its action on the sphere:
`(-1) · 3[1] = 3[-1]`. Catches an `O(n)`-action on `A[Sⁿ]` that forgets the action on `Sⁿ`
(the identity action).
Catalogue: ht-con-eilenberg-mac-lane-spectrum. -/
theorem reducedLinearization_act_reflection :
    ((reducedLinearization ℤ).act 1 ⟨-1, neg_one_mem_orthogonalGroup_one⟩
      ((⟨Finsupp.single ((fun _ => 1 : Fin 1 → ℝ) : 𝕊 1) 3, by simp⟩ :
        {f : 𝕊 1 →₀ ℤ // f ∞ = 0}) : (reducedLinearization ℤ).X 1) :
          {f : 𝕊 1 →₀ ℤ // f ∞ = 0}).1 =
      Finsupp.single ((fun _ => -1 : Fin 1 → ℝ) : 𝕊 1) 3 := by
  change ((Finsupp.single _ (3 : ℤ)).mapDomain
    (OnePoint.map ((-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec))).erase ∞ = _
  rw [Finsupp.mapDomain_single, OnePoint.map_some, Finsupp.erase_single_ne (by simp),
    show ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ => 1) = fun _ => -1 from by
      funext i; simp [Matrix.neg_mulVec]]

/-- The structure map `σ : ℤ[S¹] ∧ S¹ → ℤ[S²]` is `3[a] ∧ b ↦ 3[(a, b)]`: at `a = 1`, `b = 2`
the value is `3[(1, 2)]`. Catches a structure map smashing with the antipode of `Sᵐ` or
putting the new coordinates first.
Catalogue: ht-con-eilenberg-mac-lane-spectrum. -/
theorem reducedLinearization_σ_apply :
    ((reducedLinearization ℤ).σ 1 1 2 rfl
      ((⟨Finsupp.single ((![1] : Fin 1 → ℝ) : 𝕊 1) 3, by simp⟩ :
        {f : 𝕊 1 →₀ ℤ // f ∞ = 0}) : (reducedLinearization ℤ).X 1)
      ((![2] : Fin 1 → ℝ) : 𝕊 1) : {f : 𝕊 2 →₀ ℤ // f ∞ = 0}).1 =
      Finsupp.single ((![1, 2] : Fin 2 → ℝ) : 𝕊 2) 3 := by
  change ((Finsupp.single _ (3 : ℤ)).mapDomain _).erase ∞ = _
  simp only [Finsupp.mapDomain_single, OnePoint.elim_some]
  rw [show (Fin.append ![(1 : ℝ)] ![2] ∘ Fin.cast rfl : Fin 2 → ℝ) = ![1, 2] from by
    funext i; fin_cases i <;> rfl, Finsupp.erase_single_ne (by simp)]

/-- `H(ℤ/2)` at level `0` is `(ℤ/2)[S⁰] ≅ ℤ/2`, two points, as `H(ℤ/2)(V)` is a
`K(ℤ/2, dim V)` and at `V = 0` `K(ℤ/2, 0) = ℤ/2`. Catches a carrier that forgets the
coefficients (one point) or keeps the basepoint `∞` (four points).
Catalogue: ht-con-eilenberg-mac-lane-spectrum. -/
theorem card_eilenbergMacLane_zmod_two_zero :
    Nat.card ((eilenbergMacLane (ZMod 2)).X 0) = 2 := by
  have hX : (eilenbergMacLane (ZMod 2)).X 0 = {f : 𝕊 0 →₀ ZMod 2 // f ∞ = 0} := rfl
  have e : {f : 𝕊 0 →₀ ZMod 2 // f ∞ = 0} ≃ ZMod 2 :=
    { toFun := fun f => f.1 pt₀
      invFun := fun a => ⟨Finsupp.single pt₀ a, by simp⟩
      left_inv := fun f => Subtype.ext (finsupp_sphereZero_eq_single f.1 f.2).symm
      right_inv := fun a => by simp }
  rw [hX, Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

/-- `(HA)(ℝ⁰) = A[S⁰]` is discrete: `HA(V)` is a `K(A, dim V)`, here at `V = 0`, where
`K(A, 0)` is `A` discrete (`S⁰` is finite, so every generator of the colimit topology is
coinduced from a discrete space). Catches an indiscrete (or any non-discrete) topology on the
levels, which leaves every algebraic proposition above true.
Catalogue: ht-con-eilenberg-mac-lane-spectrum. -/
theorem discreteTopology_eilenbergMacLane_zero (A : Type) [AddCommGroup A] :
    DiscreteTopology ((eilenbergMacLane A).X 0) := by
  have : Finite (𝕊 0) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
  have hd : ∀ j : ℕ, (inferInstance : TopologicalSpace (Fin j → 𝕊 0)) = ⊥ :=
    fun j => DiscreteTopology.eq_bot
  refine ⟨?_⟩
  change (⨆ (j : ℕ) (a : Fin j → A), TopologicalSpace.coinduced _ _) = ⊥
  refine iSup_eq_bot.2 fun j => iSup_eq_bot.2 fun a => ?_
  rw [hd j, coinduced_bot]

/-- `A[Sⁿ] → (HA)(ℝⁿ)`: a class `[F]` of the library's reduced linearization goes to `F` with
`∞` erased. -/
def eraseInfty (A : Type) [AddCommGroup A] (n : ℕ) :
    ReducedLinearization A (𝕊 n) ∞ → {f : 𝕊 n →₀ A // f ∞ = 0} :=
  fun q => ⟨QuotientAddGroup.lift _ (Finsupp.eraseAddHom ∞) (by
    rintro _ ⟨a, rfl⟩
    simp only [Finsupp.singleAddHom_apply, AddMonoidHom.mem_ker, Finsupp.eraseAddHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.erase_single]) q, by
    induction q using QuotientAddGroup.induction_on with
    | H F => exact Finsupp.erase_same⟩

/-- `eraseInfty` on a class. -/
theorem eraseInfty_mk {A : Type} [AddCommGroup A] {n : ℕ} (F : 𝕊 n →₀ A) :
    (eraseInfty A n (QuotientAddGroup.mk F)).1 = F.erase ∞ := rfl

/-- `[Σ aᵢ xᵢ] = Σ aᵢ · xᵢ` in `A[Sⁿ]`. -/
theorem mk_sum_single {A : Type} [AddCommGroup A] {n j : ℕ} (a : Fin j → A) (x : Fin j → 𝕊 n) :
    (QuotientAddGroup.mk (∑ i, Finsupp.single (x i) (a i)) : ReducedLinearization A (𝕊 n) ∞) =
      ∑ i, ReducedLinearization.of A (𝕊 n) ∞ (a i) (x i) := by
  rw [QuotientAddGroup.mk_sum]
  rfl

/-- Erasing `∞` does not change the class in `A[Sⁿ]`. -/
theorem mk_erase {A : Type} [AddCommGroup A] {n : ℕ} (F : 𝕊 n →₀ A) :
    (QuotientAddGroup.mk (F.erase ∞) : ReducedLinearization A (𝕊 n) ∞) =
      QuotientAddGroup.mk F := by
  rw [QuotientAddGroup.eq]
  exact ⟨F ∞, by
    rw [Finsupp.singleAddHom_apply, eq_neg_add_iff_add_eq, Finsupp.erase_add_single]⟩

/-- The levelwise homeomorphism `(HA)(ℝⁿ) ≅ A[Sⁿ]`, `f ↦ [f]`, inverse ⸢erase `∞`⸣. -/
def eilenbergMacLaneHomeomorph (A : Type) [AddCommGroup A] (n : ℕ) :
    (eilenbergMacLane A).X n ≃ₜ ReducedLinearization A (𝕊 n) ∞ := by
  letI : TopologicalSpace {f : 𝕊 n →₀ A // f ∞ = 0} := (reducedLinearization A).top n
  exact
  { toFun := fun f => QuotientAddGroup.mk (f : {f : 𝕊 n →₀ A // f ∞ = 0}).1
    invFun := eraseInfty A n
    left_inv := fun f => Subtype.ext (Finsupp.erase_of_notMem_support
      (by simpa only [Finsupp.mem_support_iff, ne_eq, not_not] using
        (f : {f : 𝕊 n →₀ A // f ∞ = 0}).2))
    right_inv := fun q => by
      induction q using QuotientAddGroup.induction_on with
      | H F => exact mk_erase F
    continuous_toFun := by
      refine continuous_iSup_dom.2 fun j => continuous_iSup_dom.2 fun a =>
        continuous_coinduced_dom.2 ?_
      refine (continuous_iSup_rng (i := j) (continuous_iSup_rng (i := a)
        continuous_coinduced_rng)).congr fun x => ?_
      change ∑ i, ReducedLinearization.of A (𝕊 n) ∞ (a i) (x i) =
        QuotientAddGroup.mk ((∑ i, Finsupp.single (x i) (a i)).erase ∞)
      rw [mk_erase, mk_sum_single]
    continuous_invFun := by
      refine continuous_iSup_dom.2 fun j => continuous_iSup_dom.2 fun a =>
        continuous_coinduced_dom.2 ?_
      refine (continuous_iSup_rng (i := j) (continuous_iSup_rng (i := a)
        continuous_coinduced_rng)).congr fun x => Subtype.ext ?_
      change (∑ i, Finsupp.single (x i) (a i)).erase ∞ =
        (eraseInfty A n (∑ i, ReducedLinearization.of A (𝕊 n) ∞ (a i) (x i))).1
      rw [← mk_sum_single, eraseInfty_mk] }

/-- `(HA)(ℝⁿ) ≅ A[Sⁿ]`: level `n` of `HA` is homeomorphic to the library's reduced
linearization `ReducedLinearization A Sⁿ ∞` (quotient of `Sⁿ →₀ A` by the multiples of `∞`, the
colimit topology of `⊔ⱼ Aʲ × (Sⁿ)ʲ` with `A` discrete), the source's `A[S^V]`; it carries the
`AddCommGroup` structure of the levels. Catches a carrier that forgets the coefficients or
keeps the basepoint, and a level topology other than the colimit one.
Catalogue: ht-con-eilenberg-mac-lane-spectrum. -/
theorem nonempty_homeomorph_reducedLinearization (A : Type) [AddCommGroup A] (n : ℕ) :
    Nonempty ((eilenbergMacLane A).X n ≃ₜ ReducedLinearization A (𝕊 n) ∞) :=
  ⟨eilenbergMacLaneHomeomorph A n⟩

/-- `Sp⁰` is the trivial spectrum: every level is a single point (the degenerate case).
Catches a filtration indexed from `Sp⁰ = 𝕊` (bound `≤ n + 1`).
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
theorem subsingleton_symmetricProduct_zero (k : ℕ) :
    Subsingleton ((symmetricProduct 0).X k) := by
  have hX : (symmetricProduct 0).X k = {f : {f : 𝕊 k →₀ ℕ // f ∞ = 0} //
      ((f.1.sum fun _ c => c : ℕ) : ℕ∞) ≤ 0} := rfl
  have key : ∀ f : 𝕊 k →₀ ℕ, ((f.sum fun _ c => c : ℕ) : ℕ∞) ≤ 0 → f = 0 := fun f hf => by
    have h0 : (f.sum fun _ c => c) = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hf
    refine Finsupp.ext fun y => ?_
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hy
    exact hy (Finset.sum_eq_zero_iff.1 h0 y (Finsupp.mem_support_iff.2 hy))
  rw [hX]
  exact ⟨fun p q => Subtype.ext (Subtype.ext ((key _ p.2).trans (key _ q.2).symm))⟩

/-- `Spᶜ(S⁰) = {0, [pt], …, c[pt]}`: level `0` of `Spᶜ` has `c + 1` points.
Catches a bound `< c` or `≤ c + 1` in place of `≤ c`.
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
theorem card_symmetricProduct_zero (c : ℕ) : Nat.card ((symmetricProduct c).X 0) = c + 1 := by
  have hX : (symmetricProduct c).X 0 = {f : {f : 𝕊 0 →₀ ℕ // f ∞ = 0} //
      ((f.1.sum fun _ n => n : ℕ) : ℕ∞) ≤ c} := rfl
  have hs : ∀ n : ℕ, (Finsupp.single pt₀ n).sum (fun _ n => n) = n := fun n =>
    Finsupp.sum_single_index rfl
  have e : {f : {f : 𝕊 0 →₀ ℕ // f ∞ = 0} // ((f.1.sum fun _ n => n : ℕ) : ℕ∞) ≤ c} ≃
      Fin (c + 1) :=
    { toFun := fun f => ⟨f.1.1 pt₀, Nat.lt_succ_of_le (by
        have h := f.2
        rw [finsupp_sphereZero_eq_single f.1.1 f.1.2, hs] at h
        exact_mod_cast h)⟩
      invFun := fun i => ⟨⟨Finsupp.single pt₀ i, by simp⟩, by
        rw [hs]; exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
      left_inv := fun f => Subtype.ext (Subtype.ext (finsupp_sphereZero_eq_single f.1.1 f.1.2).symm)
      right_inv := fun i => Fin.ext (Finsupp.single_eq_same) }
  rw [hX, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `Sp²(S⁰) = {0, [pt], 2[pt]}` has three points.
Catches a bound `< n` or `≤ n + 1` in place of `≤ n`.
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
theorem card_symmetricProduct_two_zero : Nat.card ((symmetricProduct 2).X 0) = 3 := by
  simpa using card_symmetricProduct_zero 2

/-- The filtration map `Sp² → Sp⁵` at level `0` sends `2[pt]` to `2[pt]` (levelwise inclusion).
Catches the zero morphism (every point to the basepoint).
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
theorem symmetricProductMap_f_zero_two (h : (2 : ℕ∞) ≤ 5) :
    ((symmetricProductMap h).f 0 ((⟨⟨Finsupp.single pt₀ 2, by simp⟩, by
      simp [Finsupp.sum_single_index]⟩ :
        {f : {f : 𝕊 0 →₀ ℕ // f ∞ = 0} // ((f.1.sum fun _ n => n : ℕ) : ℕ∞) ≤ 2}) :
          (symmetricProduct 2).X 0) :
        {f : {f : 𝕊 0 →₀ ℕ // f ∞ = 0} // ((f.1.sum fun _ n => n : ℕ) : ℕ∞) ≤ 5}).1.1 =
      Finsupp.single pt₀ 2 := rfl

/-- The filtration maps `Spⁿ → Spᵐ` are levelwise injective (`Spⁿ` is a subspectrum of `Spᵐ`).
Catches the zero morphism.
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
theorem symmetricProductMap_f_injective {n m : ℕ∞} (h : n ≤ m) (k : ℕ) :
    Function.Injective ((symmetricProductMap h).f k) := fun _ _ hxy =>
  Subtype.ext (congrArg (fun z => z.1) hxy)

/-- The filtration map into `⊤` lands in `Sp^∞`: composed with (5.3.11) it sends
`1[pt] ∈ Sp¹(S⁰)` to `1[pt] ∈ ℤ[S⁰]`. Catches the zero morphism and a composite `Sp¹ → Hℤ`
that is not the inclusion.
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
theorem symmetricProductMap_top_comp_f_zero :
    ((symmetricProductMap (le_top : (1 : ℕ∞) ≤ ⊤) ≫
      infiniteSymmetricProductToEilenbergMacLane).f 0 ((⟨⟨Finsupp.single pt₀ 1, by simp⟩, by
        simp [Finsupp.sum_single_index]⟩ :
          {f : {f : 𝕊 0 →₀ ℕ // f ∞ = 0} // ((f.1.sum fun _ n => n : ℕ) : ℕ∞) ≤ 1}) :
            (symmetricProduct 1).X 0) : {f : 𝕊 0 →₀ ℤ // f ∞ = 0}).1 =
      Finsupp.single pt₀ 1 := by
  change Finsupp.mapRange (Nat.castAddMonoidHom ℤ) (map_zero _) (Finsupp.single pt₀ 1) = _
  simp only [Finsupp.mapRange_single, Nat.coe_castAddMonoidHom, Nat.cast_one]

/-- `Sp^∞(S⁰) = ℕ` is infinite: `c[pt] ∈ Sp^∞(S⁰)` for every `c`. Catches `Sp^∞` confused with a
finite stage such as `Sp¹ = 𝕊`.
Catalogue: ht-con-infinite-symmetric-product. -/
theorem infinite_infiniteSymmetricProduct_zero : Infinite (infiniteSymmetricProduct.X 0) := by
  have hX : infiniteSymmetricProduct.X 0 = {f : {f : 𝕊 0 →₀ ℕ // f ∞ = 0} //
      ((f.1.sum fun _ n => n : ℕ) : ℕ∞) ≤ ⊤} := rfl
  rw [hX]
  exact Infinite.of_injective
    (fun n : ℕ => ⟨⟨Finsupp.single pt₀ n, by simp⟩, le_top⟩)
    fun m n h => Finsupp.single_injective pt₀ (congrArg (fun f => f.1.1) h)

/-- (5.3.11) at level `0` sends `5[pt] ∈ ℕ[S⁰]` to `5[pt] ∈ ℤ[S⁰]` (levelwise inclusion).
Catches the zero morphism, a multiple of the inclusion, or an `Sp^∞` in which `5[pt]` does not
lie.
Catalogue: ht-con-infinite-symmetric-product. -/
theorem infiniteSymmetricProductToEilenbergMacLane_f_zero :
    ((MatrixGroupSpectrum.Hom.f infiniteSymmetricProductToEilenbergMacLane 0
      ((⟨⟨Finsupp.single pt₀ 5, by simp⟩, le_top⟩ :
        {f : {f : 𝕊 0 →₀ ℕ // f ∞ = 0} // ((f.1.sum fun _ n => n : ℕ) : ℕ∞) ≤ ⊤}) :
          infiniteSymmetricProduct.X 0)) : {f : 𝕊 0 →₀ ℤ // f ∞ = 0}).1 =
      Finsupp.single pt₀ 5 := by
  change Finsupp.mapRange (Nat.castAddMonoidHom ℤ) (map_zero _) (Finsupp.single pt₀ 5) = _
  simp

/-- (5.3.11) is levelwise injective (`ℕ[Sᵏ] ⊆ ℤ[Sᵏ]`). Catches the zero morphism.
Catalogue: ht-con-infinite-symmetric-product. -/
theorem infiniteSymmetricProductToEilenbergMacLane_f_injective (k : ℕ) :
    Function.Injective
      (MatrixGroupSpectrum.Hom.f infiniteSymmetricProductToEilenbergMacLane k) := by
  rintro ⟨⟨f, hf⟩, hfs⟩ ⟨⟨g, hg⟩, hgs⟩ h
  have h' : f.mapRange (Nat.castAddMonoidHom ℤ) (map_zero _) =
      g.mapRange (Nat.castAddMonoidHom ℤ) (map_zero _) := congrArg Subtype.val h
  have hfg : f = g := Finsupp.ext fun y => by simpa using DFunLike.congr_fun h' y
  subst hfg
  rfl

/-- `Ind_e^G 1` is the regular character: its value at `1` is `|G|` (the agreement with
`Nat.card`). Catches the normalisation `|G|⁻¹` in place of `|H|⁻¹`.
Catalogue: ht-def-representation-ring-4. -/
theorem inducedCharacter_bot_apply_one (G : Type) [Group G] [Finite G] :
    (⊥ : Subgroup G).inducedCharacter (fun _ => 1) 1 = Nat.card G := by
  cases nonempty_fintype G
  simp [Subgroup.inducedCharacter, finsum_eq_sum_of_fintype]

/-- The regular character of `S₃` at `1` is `6`. Catches the normalisation `|G|⁻¹` (value `1`).
Catalogue: ht-def-representation-ring-4. -/
theorem inducedCharacter_bot_perm_three_apply_one :
    (⊥ : Subgroup (Equiv.Perm (Fin 3))).inducedCharacter (fun _ => 1) 1 = 6 := by
  rw [inducedCharacter_bot_apply_one, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  norm_num [Nat.factorial]

/-- The regular character of `S₃` vanishes at a transposition. Catches an induced character that
ignores the condition `γ⁻¹ g γ ∈ H`.
Catalogue: ht-def-representation-ring-4. -/
theorem inducedCharacter_bot_perm_three_apply_swap :
    (⊥ : Subgroup (Equiv.Perm (Fin 3))).inducedCharacter (fun _ => 1) (Equiv.swap 0 1) = 0 := by
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := fun h => by
    simpa using congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  have hc : ∀ γ : Equiv.Perm (Fin 3), γ⁻¹ * Equiv.swap 0 1 * γ ∉ (⊥ : Subgroup _) :=
    fun γ hγ => hne (conj_eq_one_iff.1 (by rwa [inv_inv, ← Subgroup.mem_bot]))
  simp [Subgroup.inducedCharacter, hc]

/-- For every `R` satisfying the `RU` axioms, `RU(e) ≅ ℤ`. Catches characters
onto all class functions rather than the virtual characters (then `R(e) ≅ ℂ`).
Catalogue: ht-def-representation-ring-4. -/
theorem isUnitaryRepresentationRing_bijective_intCast (R : GlobalGreenFunctor.{0})
    (hR : R.IsUnitaryRepresentationRing) : Function.Bijective (Int.castRingHom (R.obj Unit)) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · have := congrFun (congrArg (hR.χ Unit) hab) ()
    simpa using this
  · obtain ⟨k, hk⟩ : hR.χ Unit x ∈ (Int.castRingHom (Unit → ℂ)).range := by
      have hx : hR.χ Unit x ∈ (hR.χ Unit).range := ⟨x, rfl⟩
      rw [hR.χ_range] at hx
      refine Subring.closure_le.2 ?_ hx
      rintro c ⟨n, ρ, rfl⟩
      refine ⟨n, funext fun u => ?_⟩
      rw [show ρ u = 1 from ρ.map_one]
      simp [Matrix.trace_one]
    exact ⟨k, hR.χ_injective Unit (by rw [← hk]; simp)⟩

/-- For every `R` satisfying the `RU` axioms, the character of `tr_e^G 1` is the regular
character: `|G|` at `1`, `0` elsewhere (`tr_e^G 1 = [ℂ[G]]`). Catches a transfer condition
`χ_tr` on other than the induced character (for instance the restriction of characters, value
`1` everywhere) and the normalisation `|G|⁻¹` (value `1` at `1`).
Catalogue: ht-def-representation-ring-4. -/
theorem isUnitaryRepresentationRing_χ_tr_bot_one (R : GlobalGreenFunctor.{0})
    (hR : R.IsUnitaryRepresentationRing) (G : Type) [Group G] [Finite G] [DecidableEq G] (g : G) :
    hR.χ G (R.tr ⊥ 1) g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  rw [hR.χ_tr, map_one]
  split_ifs with hg
  · subst hg
    exact inducedCharacter_bot_apply_one G
  · have hc : ∀ γ : G, γ⁻¹ * g * γ ∉ (⊥ : Subgroup G) :=
      fun γ hγ => hg (conj_eq_one_iff.1 (by rwa [inv_inv, ← Subgroup.mem_bot]))
    simp [Subgroup.inducedCharacter, hc]

/-- For the trivial `1`-dimensional representation, `V^{⊗m}` is trivial: its character is `1`
everywhere on `Σ_m ≀ G`.
Catalogue: ht-con-power-operations-on-the-representation-ring-and-the-total-po. -/
theorem tensorPowerCharacter_trivial_one {G : Type} [Group G] (m : ℕ) (x : ≀[m] G) :
    (1 : G →* GL (Fin 1) ℂ).tensorPowerCharacter m x = 1 := by
  simp [MonoidHom.tensorPowerCharacter, Matrix.one_apply]

/-- For `V = ℂ²` trivial, the character of `V ⊗ V` at `(1; (0 1))` is `2` (`= dim Sym² − dim Λ²`).
Catches a character that ignores the permutation (value `4`).
Catalogue: ht-con-power-operations-on-the-representation-ring-and-the-total-po. -/
theorem tensorPowerCharacter_trivial_two_swap :
    (1 : Unit →* GL (Fin 2) ℂ).tensorPowerCharacter 2 (SemidirectProduct.inr (Equiv.swap 0 1)) =
      2 := by
  rw [MonoidHom.tensorPowerCharacter, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.one_apply]

/-- In any `R` satisfying the `RU`-with-powers axioms, `P²` of the class of `ℂ²` (character `2`)
has character `2` at `(1; (0 1))`. Catches power operations whose character ignores the
permutation (`χ(P^m x)(f; σ) = Π χ(x)(fᵢ)`).
Catalogue: ht-con-power-operations-on-the-representation-ring-and-the-total-po. -/
theorem isUnitaryRepresentationRing_χ_pow_two_swap (R : GlobalPowerFunctor.{0})
    (hR : R.IsUnitaryRepresentationRing) (x : R.toGlobalGreenFunctor.obj Unit)
    (hx : hR.χ Unit x = fun _ => 2) :
    hR.χ (≀[2] Unit) (R.P.pow 2 x) (SemidirectProduct.inr (Equiv.swap 0 1)) = 2 := by
  rw [hR.χ_pow (1 : Unit →* GL (Fin 2) ℂ) x (by rw [hx]; funext u; simp [Matrix.trace_one]) 2]
  exact tensorPowerCharacter_trivial_two_swap

/-- In any `R` satisfying the `RU`-with-powers axioms, `P^m` of the class of the trivial line
(character `1`) has character `1`.
Catalogue: ht-con-power-operations-on-the-representation-ring-and-the-total-po. -/
theorem isUnitaryRepresentationRing_χ_pow_trivial_line (R : GlobalPowerFunctor.{0})
    (hR : R.IsUnitaryRepresentationRing) (x : R.toGlobalGreenFunctor.obj Unit)
    (hx : hR.χ Unit x = fun _ => 1) (m : ℕ) :
    hR.χ (≀[m] Unit) (R.P.pow m x) = fun _ => 1 := by
  rw [hR.χ_pow (1 : Unit →* GL (Fin 1) ℂ) x (by rw [hx]; funext u; simp [Matrix.trace_one]) m]
  exact funext (tensorPowerCharacter_trivial_one m)

end EilenbergMacLaneSanity

end
