import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualCharacters
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.StableTorus

/-!
# The duality of finite tori

Let `T` and `T*` be maximal tori of `G` and of a dual group `G*` that are stable under the
Frobenius endomorphisms and in duality. Every character of the finite torus `T^F` corresponds to
exactly one element of the finite torus `T*^F`, and every element of `T*^F` to exactly one
character. This is the theorem (5.2) of Deligne and Lusztig.

* `ComplementaryLemmas.TorusDuality.existsUnique_isDualAt`: the element of a character.
* `ComplementaryLemmas.TorusDuality.exists_isDualAt_of_pointsEnd_eq`: the character of an element.
* `ComplementaryLemmas.TorusDuality.exists_mulEquiv`: the isomorphism of the two groups.
-/

noncomputable section

universe u

open HopfAlgebra DeligneLusztigDatum

namespace ComplementaryLemmas.TorusDuality

/-- Double duality for a finite abelian group `G`, with characters that have values in a field `k`
and characters of the dual group that have values in a field `K`. -/
theorem exists_eq_embedding_apply {G : Type*} [CommGroup G] [Finite G] {k K : Type*} [Field k]
    [Field K] [HasEnoughRootsOfUnity k (Monoid.exponent G)]
    [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    (e : kˣ →* Kˣ) (he : ∀ a, IsOfFinOrder a → e a = 1 → a = 1) (η : (G →* kˣ) →* Kˣ) :
    ∃ g, ∀ φ, η φ = e (φ g) := by
  let α : G → ((G →* kˣ) →* Kˣ) := fun g =>
    { toFun := fun φ => e (φ g)
      map_one' := map_one e
      map_mul' := fun φ ψ => map_mul e _ _ }
  have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G k
  have : Finite (G →* kˣ) := Nat.finite_of_card_ne_zero (hc ▸ Nat.card_pos.ne')
  have : HasEnoughRootsOfUnity K (Monoid.exponent (G →* kˣ)) := by
    rwa [Monoid.exponent_eq_of_mulEquiv
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k).some]
  have hc' := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G →* kˣ) K
  have : Finite ((G →* kˣ) →* Kˣ) := Nat.finite_of_card_ne_zero (hc' ▸ Nat.card_pos.ne')
  have hα : Function.Bijective α := by
    refine (Nat.bijective_iff_injective_and_card α).2 ⟨fun g h hgh => ?_, by rw [hc', hc]⟩
    rw [← CommGroup.forall_apply_eq_apply_iff G (M := k)]
    intro φ
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine he _ (φ.isOfFinOrder (isOfFinOrder_of_finite (g * h⁻¹))) ?_
    have h1 : e (φ g) = e (φ h) := DFunLike.congr_fun hgh φ
    rw [map_mul, map_inv, map_mul, map_inv, h1, mul_inv_cancel]
  obtain ⟨g, hg⟩ := hα.2 η
  exact ⟨g, fun φ => (DFunLike.congr_fun hg φ).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] {𝒢 : ReductiveGroupWithFrobenius k H ι X Y}
  {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X} {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]

theorem isPrimitiveRoot_root (D : DeligneLusztigDatum 𝒢 𝒢' K) {n : ℕ} (hn : ¬ ringChar k ∣ n) :
    IsPrimitiveRoot (D.root (.ofAdd (n : ℚ)⁻¹)) n := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hn (h ▸ dvd_zero _)
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← map_pow, ← ofAdd_nsmul, D.root_eq_one_iff]
    exact ⟨0, 1, by rw [nsmul_eq_mul, mul_inv_cancel₀ hn0, pow_zero, one_mul, Int.cast_one]⟩
  · rw [← map_pow, ← ofAdd_nsmul, D.root_eq_one_iff] at hl
    obtain ⟨e, m, h⟩ := hl
    have h1 : ((ringChar k ^ e * l : ℕ) : ℤ) = n * m := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [← h, nsmul_eq_mul]
      field_simp
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_right e ((𝒢.isFrobenius.1.coprime_iff_not_dvd.2 hn).symm))
      (Int.natCast_dvd_natCast.1 ⟨m, h1⟩)

theorem root_add_int (D : DeligneLusztigDatum 𝒢 𝒢' K) (r : ℚ) (m : ℤ) :
    D.root (.ofAdd (r + m)) = D.root (.ofAdd r) := by
  rw [ofAdd_add, map_mul, (D.root_eq_one_iff m).2 ⟨0, m, by rw [pow_zero, one_mul]⟩, mul_one]

variable {D : DeligneLusztigDatum 𝒢 𝒢' K} {P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y}
  {M : Subgroup (Points k H k)} {M' : Subgroup (Points k H' k)}

/-- An element that corresponds to a character is fixed by the Frobenius endomorphism. -/
theorem pointsEnd_eq {θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ}
    {s : Points k H' k} (h : D.IsDualAt P θ s) : pointsEnd 𝒢'.frobenius k s = s := by
  obtain ⟨x, v, hv, -, rfl⟩ := h
  refine (P.symm.pointsEnd_point _).trans (congrArg P.point' (MonoidHom.ext fun y => ?_))
  change D.root (.ofAdd (v (P.frobenius' y.toAdd))) = D.root (.ofAdd (v y.toAdd))
  rw [← sub_add_cancel (v (P.frobenius' y.toAdd)) (v y.toAdd), hv, add_comm, root_add_int]

variable (D) in
/-- Every character of the finite torus `T^F` corresponds to an element of the dual torus. -/
theorem exists_isDualAt (hM : Set.range P.point = M)
    (θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ) :
    ∃ s, D.IsDualAt P θ s := by
  obtain ⟨hfin, hne⟩ := finite_coinvariants 𝒢.isFrobenius P
  have : NeZero ((Monoid.exponent (Coinvariants P.frobenius) : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.2 fun h => hne.out (by rw [h, Nat.cast_zero])⟩
  obtain ⟨g, hg⟩ := exists_eq_embedding_apply (Units.map (D.embedding : k →* K)) (fun a ha h =>
    Units.ext (D.eq_one_of_embedding a (Units.isOfFinOrder_val.2 ha) (congrArg Units.val h)))
    (θ.comp (torusHom hM))
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective g.toAdd
  obtain ⟨n, hn, h⟩ := exists_not_dvd_nsmul_eq_sub 𝒢.isFrobenius P
  obtain ⟨z, hz⟩ := h x
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hn (h ▸ dvd_zero _)
  refine ⟨_, x, AddMonoidHom.mk' (fun y => (P.splitting.rootDatum.toLinearMap z y : ℚ) / n)
    fun a b => by rw [map_add, Int.cast_add, add_div], fun y => ?_, fun g₀ t ht => ?_, rfl⟩
  · have h1 : P.splitting.rootDatum.toLinearMap (P.frobenius z - z) y =
        n * P.splitting.rootDatum.toLinearMap x y := by
      rw [hz, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    rw [map_sub, LinearMap.sub_apply, P.adjoint] at h1
    change (P.splitting.rootDatum.toLinearMap z (P.frobenius' y) : ℚ) / n -
      (P.splitting.rootDatum.toLinearMap z y : ℚ) / n = _
    rw [← sub_div, ← Int.cast_sub, h1, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hn0]
  · obtain ⟨φ, rfl⟩ := (torusHom_bijective hM).2 g₀
    rw [P.point_injective (ht.trans (torusHom_apply hM φ)), fixedCharacter_apply, hx]
    exact congrArg Units.val (hg φ)

/-- Only the element `1` corresponds to the trivial character. -/
theorem eq_one_of_isDualAt_one (hM : Set.range P.point = M) {s : Points k H' k}
    (h : D.IsDualAt P
      (1 : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ) s) :
    s = 1 := by
  obtain ⟨x, v, hv, hθ, rfl⟩ := h
  obtain ⟨hfin, hne⟩ := finite_coinvariants 𝒢.isFrobenius P
  have hx : (.ofAdd (x : X ⧸ (P.frobenius - .id X).range) : Coinvariants P.frobenius) = 1 := by
    rw [← CommGroup.forall_apply_eq_apply_iff (Coinvariants P.frobenius) (M := k)]
    intro φ
    rw [map_one]
    exact Units.ext (D.eq_one_of_embedding _ (Units.isOfFinOrder_val.2
      (φ.isOfFinOrder (isOfFinOrder_of_finite _)))
        (hθ (torusHom hM φ) _ (torusHom_apply hM φ).symm).symm)
  obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff x).1 hx
  obtain ⟨n, hn, h⟩ := exists_not_dvd_nsmul_eq_sub 𝒢'.isFrobenius P.symm
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hn (h ▸ dvd_zero _)
  have hv' (y : Y) : v y = P.splitting.rootDatum.toLinearMap z y := by
    obtain ⟨w, hw⟩ := h y
    have hw' : P.frobenius' w - w = n • y := hw
    have hz' : P.frobenius z - z = x := hz
    refine mul_left_cancel₀ hn0 ?_
    rw [← nsmul_eq_mul, ← map_nsmul, ← hw', map_sub, hv, ← hz', map_sub, LinearMap.sub_apply,
      P.adjoint, ← map_sub, hw', map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  refine (congrArg P.point' (MonoidHom.ext fun y => ?_)).trans (point_one (P := P.symm))
  change D.root (.ofAdd (v y.toAdd)) = 1
  rw [hv', D.root_eq_one_iff]
  exact ⟨0, _, by rw [pow_zero, one_mul]⟩

variable (D) in
/-- Every character of the finite torus `T^F` corresponds to exactly one element of the dual
torus. -/
theorem existsUnique_isDualAt (hM : Set.range P.point = M)
    (θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ) :
    ∃! s, D.IsDualAt P θ s := by
  obtain ⟨s, hs⟩ := exists_isDualAt D hM θ
  refine ⟨s, hs, fun t ht => mul_inv_eq_one.1 (eq_one_of_isDualAt_one (D := D) (P := P) hM ?_)⟩
  have h := ht.mul hs.inv
  rwa [show θ * θ⁻¹ = 1 from MonoidHom.ext fun g => mul_inv_cancel (θ g)] at h

variable (D) in
/-- Every element of the finite torus `T*^F` corresponds to a character of the finite torus
`T^F`. -/
theorem exists_isDualAt_of_pointsEnd_eq (hM : Set.range P.point = M) {s : Points k H' k}
    (hs : s ∈ Set.range P.point') (hs' : pointsEnd 𝒢'.frobenius k s = s) :
    ∃ θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ,
      D.IsDualAt P θ s := by
  obtain ⟨t, rfl⟩ := hs
  have ht : t.comp P.frobenius'.toMultiplicative = t :=
    P.point'_injective ((P.symm.pointsEnd_point t).symm.trans hs')
  obtain ⟨n, hn, h⟩ := exists_not_dvd_nsmul_eq_sub 𝒢'.isFrobenius P.symm
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have : NeZero n := ⟨hn0⟩
  have hζ := isPrimitiveRoot_root D hn
  have htn (y : Y) : t.toHomUnits (.ofAdd y) ^ n = 1 := by
    obtain ⟨w, hw⟩ := h y
    rw [← map_pow, ← ofAdd_nsmul, ← hw]
    exact Units.ext (apply_sub_eq_one ht w)
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.splitting'.rootDatum.toLinearMap
  obtain ⟨w, hw⟩ := Module.projective_lifting_property
    (LinearMap.toSpanSingleton ℤ (Additive (rootsOfUnity n k)) (.ofMul hζ.toRootsOfUnity))
    (MonoidHom.toAdditiveRight
      (t.toHomUnits.codRestrict (rootsOfUnity n k) fun y => htn y)).toIntLinearMap fun a => by
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one
        (congrArg Units.val ((mem_rootsOfUnity n _).1 a.toMul.2))
      exact ⟨i, (natCast_zsmul _ _).trans (congrArg Additive.ofMul (Subtype.ext (Units.ext hi)))⟩
  let r : kˣ := D.root.toHomUnits (.ofAdd (n : ℚ)⁻¹)
  have hr (m : ℤ) : D.root.toHomUnits (.ofAdd ((m : ℚ) / n)) = r ^ m := by
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, div_eq_mul_inv]
  have hw' (y : Y) : r ^ w y = t.toHomUnits (.ofAdd y) := by
    rw [show r = (hζ.toRootsOfUnity : kˣ) from Units.ext rfl, ← Subgroup.coe_zpow]
    exact congrArg (fun a : Additive (rootsOfUnity n k) => (a.toMul : kˣ))
      (LinearMap.congr_fun hw y)
  have hd (y : Y) : ∃ c : ℤ, w (P.frobenius' y) - w y = n * c := by
    have h1 : r ^ (w (P.frobenius' y) - w y) = 1 := by
      rw [← map_sub, hw']
      exact Units.ext (apply_sub_eq_one ht y)
    exact ((IsPrimitiveRoot.coe_units_iff (ζ := r)).1 hζ).zpow_eq_one_iff_dvd _ |>.1 h1
  choose c hc using hd
  let c' : Y →+ ℤ := AddMonoidHom.mk' c fun a b => by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hn0 : (n : ℤ) ≠ 0) ?_
    rw [← hc, mul_add, ← hc, ← hc, map_add, map_add, map_add, add_sub_add_comm]
  let x := P.splitting.rootDatum.toLinearMap.toPerfPair.symm c'.toIntLinearMap
  have hx (y : Y) : P.splitting.rootDatum.toLinearMap x y = c y :=
    DFunLike.congr_fun (LinearMap.apply_symm_toPerfPair_self
      (p := P.splitting.rootDatum.toLinearMap) c'.toIntLinearMap) y
  let e := MulEquiv.ofBijective (torusHom hM) (torusHom_bijective hM)
  refine ⟨((Units.map (D.embedding : k →* K)).comp (MonoidHom.eval
      (.ofAdd (x : X ⧸ (P.frobenius - .id X).range)))).comp e.symm.toMonoidHom, x,
    AddMonoidHom.mk' (fun y => (w y : ℚ) / n) fun a b => by rw [map_add, Int.cast_add, add_div],
    fun y => ?_, fun g u hu => ?_, congrArg P.point' (MonoidHom.ext fun y => ?_)⟩
  · change (w (P.frobenius' y) : ℚ) / n - (w y : ℚ) / n = _
    rw [← sub_div, ← Int.cast_sub, hc, hx, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn0)]
  · obtain ⟨φ, rfl⟩ := e.surjective g
    rw [P.point_injective (hu.trans (torusHom_apply hM φ)), fixedCharacter_apply]
    exact congrArg (fun ψ : Coinvariants P.frobenius →* kˣ => D.embedding
      (ψ (.ofAdd (x : X ⧸ (P.frobenius - .id X).range)))) (e.symm_apply_apply φ)
  · exact congrArg Units.val (((hr _).trans (hw' y.toAdd)).symm)

variable (D) in
/-- **The duality of finite tori.** For stable maximal tori `T` and `T*` in duality the characters
of the finite torus `T^F` form a group isomorphic to the finite torus `T*^F`. -/
theorem exists_mulEquiv (hM : Set.range P.point = M) (hM' : Set.range P.point' = M') :
    ∃ e : (M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ) ≃*
      M'.subgroupOf ((pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)),
      ∀ θ, D.IsDualAt P θ (e θ : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)) := by
  choose s hs hu using existsUnique_isDualAt D hM
  have hs' (θ) : s θ ∈ M' := by
    obtain ⟨x, v, -, -, h⟩ := hs θ
    rw [h]
    exact (hM' ▸ Set.mem_range_self _ : P.point' _ ∈ (M' : Set (Points k H' k)))
  let f := MonoidHom.mk' (fun θ => (⟨⟨s θ, pointsEnd_eq (hs θ)⟩, hs' θ⟩ :
    M'.subgroupOf ((pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)))) fun θ η =>
      Subtype.ext (Subtype.ext (hu _ _ ((hs θ).mul (hs η))).symm)
  refine ⟨.ofBijective f ⟨fun θ η h => ?_, fun g => ?_⟩, hs⟩
  · have h1 : s θ = s η := congrArg (fun a : M'.subgroupOf
      ((pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)) => (a.1 : Points k H' k)) h
    refine MonoidHom.ext fun g => ?_
    obtain ⟨t, ht⟩ : (g : Points k H k) ∈ Set.range P.point := hM ▸ g.2
    exact (hs θ).apply_eq (h1 ▸ hs η) ht
  · obtain ⟨θ, hθ⟩ := exists_isDualAt_of_pointsEnd_eq D hM
      (hM' ▸ g.2 : (g : Points k H' k) ∈ Set.range P.point') g.1.2
    exact ⟨θ, Subtype.ext (Subtype.ext (hu θ _ hθ).symm)⟩

end ComplementaryLemmas.TorusDuality

end
