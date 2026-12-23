/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageSliceFrame
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeBelowBasis

/-!
# The right basis of a bimodule along a coordinate subspace, on all smaller opens

Let `f : Z → X` be an immersion of smooth schemes, `T` a bimodule under the operators of `X` and
of `Z` whose sections form a sheaf, `U` an affine open off the boundary with coordinates adapted
to `Z`, and `e₀` a section over `f⁻¹U` generating `T(f⁻¹U)`, moved to the right by functions and
tangent coordinate fields and without annihilator on the right. If the sections of `T` over the
`f⁻¹D(g)` are those over `f⁻¹U` with `g` inverted on the left, then the normal monomials of `e₀`
are a right basis of `T` on every open inside `f⁻¹U`.

## Main results

* `ClassicalLanglands.operators_eq_of_restrict_basicOpen`
* `ClassicalLanglands.isFreeBelow_normalMonomial`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

open RelativeBimodule

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- Differential operators on a basic open that agree on the restricted functions are equal. -/
theorem operators_eq_of_restrict_basicOpen {V W : Z.left.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (g : Γ(Z.left, V)) (hWg : W = Z.left.basicOpen g) (hle : W ≤ V)
    {Q Q' : differentialOperatorsOn Z W}
    (h : ∀ a, (evalOperators Z hW.isCompact Q).1 (restrictSections Z hle a) =
      (evalOperators Z hW.isCompact Q').1 (restrictSections Z hle a)) : Q = Q' := by
  subst hWg
  let := restrictionAlgebra Z hle
  have := isScalarTower_restriction Z hle
  have : IsLocalization (Submonoid.powers g) Γ(Z.left, Z.left.basicOpen g) :=
    hV.isLocalization_basicOpen g
  refine evalOperators_injective Z hW (Subtype.ext ?_)
  obtain ⟨m, hm⟩ := (evalOperators Z hW.isCompact Q).2
  obtain ⟨m', hm'⟩ := (evalOperators Z hW.isCompact Q').2
  have h' := ((hm.restrictScalars (A := Γ(Z.left, V))).mono (le_max_left m m')).add
    (((hm'.restrictScalars (A := Γ(Z.left, V))).smul (-1 : k)).mono (le_max_right m m'))
  have h0 := h'.eq_zero_of_localization (Submonoid.powers g)
    (fun a ha b hb => by
      rw [Algebra.smul_def] at hb
      exact (IsLocalization.map_units _ (⟨a, ha⟩ : Submonoid.powers g)).mul_right_eq_zero.1 hb)
    fun a => by
      change (evalOperators Z hW.isCompact Q).1 (restrictSections Z hle a) +
        (-1 : k) • (evalOperators Z hW.isCompact Q').1 (restrictSections Z hle a) = 0
      rw [h, neg_one_smul, add_neg_cancel]
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun h0 x
  rwa [LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, LinearMap.zero_apply,
    add_neg_eq_zero] at h1

/-- An operator on a basic open is a fraction of one on the affine open. -/
theorem exists_restrictOperators_eq_mulOn_pow_mul [Smooth Z.hom] {V W : Z.left.Opens}
    (hV : IsAffineOpen V) (g : Γ(Z.left, V)) (hWg : W = Z.left.basicOpen g) (hle : W ≤ V)
    (Q : differentialOperatorsOn Z W) :
    ∃ (N : ℕ) (P : differentialOperatorsOn Z V),
      restrictOperators Z hle P = mulOn Z W (restrictSections Z hle g ^ N) * Q := by
  subst hWg
  obtain ⟨p, hp⟩ := exists_isDifferentialOperatorLE Z (hV.basicOpen g).isCompact Q
  obtain ⟨N, P, -, hP⟩ := exists_restrictOperators_eq_pow_mul hV g hp
  exact ⟨N, P, hP⟩

omit [CharZero k] in
/-- The values of a restricted operator on restricted functions. -/
theorem evalOperators_restrictOperators {V W : Z.left.Opens} (hV : IsCompact (V : Set Z.left))
    (hW : IsCompact (W : Set Z.left)) (hle : W ≤ V) (P : differentialOperatorsOn Z V)
    (a : Γ(Z.left, V)) :
    (evalOperators Z hW (restrictOperators Z hle P)).1 (restrictSections Z hle a) =
      restrictSections Z hle ((evalOperators Z hV P).1 a) := by
  rw [evalOperators_apply, evalOperators_apply, restrictOperators_apply]
  exact (P.2.1 ⟨V, le_rfl⟩ ⟨W, hle⟩ hle a).symm

omit [CharZero k] in
/-- An operator on a basic open vanishes if its fraction does. -/
theorem eq_zero_of_mulOn_pow_mul_eq_zero {V W : Z.left.Opens} {g : Γ(Z.left, V)} (hle : W ≤ V)
    (hu : IsUnit (restrictSections Z hle g)) {n N : ℕ} {P : differentialOperatorsOn Z V}
    {Q : differentialOperatorsOn Z W} (hP : mulOn Z V (g ^ n) * P = 0)
    (hPQ : restrictOperators Z hle P = mulOn Z W (restrictSections Z hle g ^ N) * Q) : Q = 0 := by
  have h0 : mulOn Z W (restrictSections Z hle g ^ (n + N)) * Q = 0 := by
    rw [pow_add, map_mul, mul_assoc, ← hPQ, ← map_pow, ← restrictOperators_mulOn hle, ← map_mul,
      hP, map_zero]
  obtain ⟨w, hw⟩ := (hu.pow (n + N)).exists_left_inv
  have h1 : mulOn Z W (w * restrictSections Z hle g ^ (n + N)) * Q = 0 := by
    rw [map_mul, mul_assoc, h0, mul_zero]
  rwa [hw, map_one, one_mul] at h1

omit [CharZero k] in
/-- Renaming the indices of coordinates commutes with localising them. -/
theorem reindex_localization {A : Type u} [CommRing A] [Algebra k A] {ι κ : Type}
    (c : CoordinateSystem k A ι) (e : ι ≃ κ) (M : Submonoid A) (B : Type u) [CommRing B]
    [Algebra A B] [Algebra k B] [IsScalarTower k A B] [IsLocalization M B] :
    (c.localization M B).reindex e = (c.reindex e).localization M B :=
  CoordinateSystem.ext fun _ => rfl

variable (f : Z ⟶ X) {S : Sheaf (Opens.grothendieckTopology Z.left) RingCat.{u}}
  (φ : differentialOperatorSheaf X ⟶
    ((Opens.map f.left.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X.left) (Opens.grothendieckTopology Z.left)).obj S)
  (T : RelativeBimodule (𝟙 Z.left.toTopCat) S.obj (differentialOperatorSheaf Z).obj)

omit [CharZero k] in
/-- Restriction commutes with the left action of operators of `X`. -/
theorem res_operatorScalar_smul {U U' : X.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn X U) (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))) :
    T.res (homOfLE (f.left.preimage_mono h)) (operatorScalar f φ P • t) =
      operatorScalar f φ (restrictOperators X h P) •
        T.res (homOfLE (f.left.preimage_mono h)) t := by
  refine (T.res_smul _ _ t).trans (congrArg (· • _) ?_)
  exact (NatTrans.naturality_apply φ.hom (homOfLE h).op P).symm

omit [CharZero k] in
/-- Restriction commutes with the right action of operators of `Z`. -/
theorem res_rightAction {U U' : X.left.Opens} (h : U' ≤ U)
    (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U)) (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))) :
    T.res (homOfLE (f.left.preimage_mono h)) (rightAction f T Q t) =
      rightAction f T (restrictOperators Z (f.left.preimage_mono h) Q)
        (T.res (homOfLE (f.left.preimage_mono h)) t) :=
  (T.act_map_left (homOfLE (f.left.preimage_mono h)) (selfNhds _).2 Q t).trans
    (T.act_map_right (homOfLE (f.left.preimage_mono h)) (selfNhds _).2 Q _).symm

omit [CharZero k] in
/-- The right action reverses products. -/
theorem rightAction_mul {U : X.left.Opens} (Q Q' : differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))) :
    rightAction f T (Q * Q') t = rightAction f T Q' (rightAction f T Q t) :=
  LinearMap.congr_fun (map_mul (T.act (selfNhds _).2) (MulOpposite.op Q') (MulOpposite.op Q)) t

omit [CharZero k] in
/-- The left action of operators of `X` is multiplicative. -/
theorem operatorScalar_mul_smul {U : X.left.Opens} (P P' : differentialOperatorsOn X U)
    (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))) :
    operatorScalar f φ (P * P') • t = operatorScalar f φ P • operatorScalar f φ P' • t :=
  (congrArg (· • t) (show operatorScalar f φ (P * P') = operatorScalar f φ P * operatorScalar f φ P'
    from map_mul (φ.hom.app (op U)).hom P P')).trans (mul_smul _ _ _)

omit [CharZero k] in
/-- The unit acts as the identity. -/
theorem operatorScalar_one_smul {U : X.left.Opens} (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))) :
    operatorScalar f φ (1 : differentialOperatorsOn X U) • t = t :=
  (congrArg (· • t) (show operatorScalar f φ (1 : differentialOperatorsOn X U) = 1
    from map_one (φ.hom.app (op U)).hom)).trans (one_smul _ t)

omit [CharZero k] in
/-- The left action commutes with the right action. -/
theorem rightAction_smul {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U)) (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))) :
    rightAction f T Q (operatorScalar f φ P • t) = operatorScalar f φ P • rightAction f T Q t :=
  (rightAction f T Q).map_smul _ t

variable [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] {U : X.left.Opens}
  (hU : IsAffineOpen U) (hb : U ≤ f.left.coborderRange) {r d : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
  (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal)
  (e₀ : T.carrier.obj (op (f.left ⁻¹ᵁ U)))
  (hfun : ∀ b : Γ(X.left, U), operatorScalar f φ (mulOn X U b) • e₀ =
    rightAction f T (mulOn Z (f.left ⁻¹ᵁ U) (preimageSections f U b)) e₀)
  (hfield : ∀ (i : Fin r) (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U)),
    (∀ b, (evalOperators Z (isAffineOpen_preimage_of_le_coborderRange f hU hb).isCompact Q).1
        (preimageSections f U b) = preimageSections f U (c.deriv (.inl i) b)) →
    operatorScalar f φ ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).op
      (Fin.castAdd d i)) • e₀ = rightAction f T Q e₀)
  (hgen : ∀ t, ∃ P : differentialOperatorsOn X U, operatorScalar f φ P • e₀ = t)
  (hinj : ∀ Q, rightAction f T Q e₀ = 0 → Q = 0)
  (g : Γ(X.left, U))
  (hlift : ∀ t : T.carrier.obj (op (f.left ⁻¹ᵁ X.left.basicOpen g)), ∃ (n : ℕ) (t' : _),
    T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) t' =
      operatorScalar f φ (mulOn X (X.left.basicOpen g)
        (restrictSections X (X.left.basicOpen_le g) g ^ n)) • t)
  (htor : ∀ t : T.carrier.obj (op (f.left ⁻¹ᵁ U)),
    T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) t = 0 →
      ∃ n : ℕ, operatorScalar f φ (mulOn X U (g ^ n)) • t = 0)

omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] in
/-- A power of a function is invertible as a left scalar on its basic open. -/
theorem exists_mul_restrict_pow_eq_one (n : ℕ) :
    ∃ w, w * restrictSections X (X.left.basicOpen_le g) g ^ n = 1 :=
  ((X.left.toRingedSpace.isUnit_res_basicOpen g).pow n).exists_left_inv

omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] in
/-- Cancelling a power of the function. -/
theorem eq_of_operatorScalar_pow_smul_eq (n : ℕ)
    {s t : T.carrier.obj (op (f.left ⁻¹ᵁ X.left.basicOpen g))}
    (h : operatorScalar f φ (mulOn X _ (restrictSections X (X.left.basicOpen_le g) g ^ n)) • s =
      operatorScalar f φ (mulOn X _ (restrictSections X (X.left.basicOpen_le g) g ^ n)) • t) :
    s = t := by
  obtain ⟨w, hw⟩ := exists_mul_restrict_pow_eq_one g n
  have key : ∀ x : T.carrier.obj (op (f.left ⁻¹ᵁ X.left.basicOpen g)),
      operatorScalar f φ (mulOn X _ w) • operatorScalar f φ
        (mulOn X _ (restrictSections X (X.left.basicOpen_le g) g ^ n)) • x = x := fun x => by
    rw [← operatorScalar_mul_smul, ← map_mul, hw, map_one]
    exact operatorScalar_one_smul f φ T x
  exact (key s).symm.trans ((congrArg _ h).trans (key t))

include hfun in
omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] in
/-- Restricted functions move to the right. -/
theorem smul_res_of_restrict (a : Γ(X.left, U)) :
    operatorScalar f φ (mulOn X _ (restrictSections X (X.left.basicOpen_le g) a)) •
        T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀ =
      rightAction f T (mulOn Z _ (preimageSections f _
          (restrictSections X (X.left.basicOpen_le g) a)))
        (T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀) := by
  rw [← restrictOperators_mulOn (X.left.basicOpen_le g),
    ← res_operatorScalar_smul f φ T (X.left.basicOpen_le g), hfun,
    res_rightAction f T (X.left.basicOpen_le g), restrictOperators_mulOn,
    preimageSections_restrict f (X.left.basicOpen_le g)]

include hfun hU in
omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] in
/-- The functions on the basic open move to the right. -/
theorem smul_res_eq_rightAction (b : Γ(X.left, X.left.basicOpen g)) :
    operatorScalar f φ (mulOn X _ b) •
        T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀ =
      rightAction f T (mulOn Z _ (preimageSections f _ b))
        (T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀) := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU.isLocalization_basicOpen g
  obtain ⟨⟨a, _, n, rfl⟩, hab⟩ := IsLocalization.surj (Submonoid.powers g) b
  have hab' : restrictSections X (X.left.basicOpen_le g) g ^ n * b =
      restrictSections X (X.left.basicOpen_le g) a := by
    rw [← map_pow, mul_comm]
    exact hab
  refine eq_of_operatorScalar_pow_smul_eq f φ T g n ?_
  rw [← operatorScalar_mul_smul, ← map_mul, hab', smul_res_of_restrict f φ T e₀ hfun,
    ← hab', map_mul, map_mul, rightAction_mul, ← map_pow,
    ← smul_res_of_restrict f φ T e₀ hfun, rightAction_smul]

omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] in
/-- The preimage of a basic open is the basic open of the pulled back function. -/
theorem preimage_basicOpen_eq :
    f.left ⁻¹ᵁ X.left.basicOpen g = Z.left.basicOpen (preimageSections f U g) := by
  rw [Scheme.preimage_basicOpen, ← preimageSections_apply]

include hgen hlift in
omit [CharZero k] [IsImmersion f.left] [Smooth X.hom] [Smooth Z.hom] in
/-- The restricted section generates on the basic open. -/
theorem exists_smul_res_eq (t : T.carrier.obj (op (f.left ⁻¹ᵁ X.left.basicOpen g))) :
    ∃ P : differentialOperatorsOn X (X.left.basicOpen g), operatorScalar f φ P •
      T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀ = t := by
  obtain ⟨n, t', ht'⟩ := hlift t
  obtain ⟨P, rfl⟩ := hgen t'
  rw [res_operatorScalar_smul f φ T (X.left.basicOpen_le g)] at ht'
  obtain ⟨w, hw⟩ := exists_mul_restrict_pow_eq_one g n
  refine ⟨mulOn X _ w * restrictOperators X (X.left.basicOpen_le g) P, ?_⟩
  rw [operatorScalar_mul_smul, ht', ← operatorScalar_mul_smul, ← map_mul, hw, map_one]
  exact operatorScalar_one_smul f φ T t

include hU hb hfun hinj htor in
omit [Smooth X.hom] in
/-- The restricted section has no annihilator on the right. -/
theorem eq_zero_of_rightAction_res
    (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ X.left.basicOpen g))
    (hQ : rightAction f T Q
      (T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀) = 0) : Q = 0 := by
  let le := f.left.preimage_mono (X.left.basicOpen_le g)
  have hV := isAffineOpen_preimage_of_le_coborderRange f hU hb
  obtain ⟨N, P, hP⟩ := exists_restrictOperators_eq_mulOn_pow_mul hV (preimageSections f U g)
    (preimage_basicOpen_eq f g) le Q
  have hpow : ∀ m : ℕ, restrictSections Z le (preimageSections f U g) ^ m =
      preimageSections f _ (restrictSections X (X.left.basicOpen_le g) (g ^ m)) := fun m => by
    rw [map_pow, map_pow, preimageSections_restrict f (X.left.basicOpen_le g)]
  have hres : T.res (homOfLE le) (rightAction f T P e₀) = 0 := by
    rw [res_rightAction f T (X.left.basicOpen_le g), hP, rightAction_mul, hpow,
      ← smul_res_of_restrict f φ T e₀ hfun, rightAction_smul, hQ]
    exact smul_zero _
  obtain ⟨n, hn⟩ := htor _ hres
  have hn' : rightAction f T (mulOn Z _ (preimageSections f U (g ^ n)) * P) e₀ = 0 :=
    (rightAction_mul f T _ P e₀).trans ((congrArg (rightAction f T P) (hfun (g ^ n)).symm).trans
      ((rightAction_smul f φ T _ P e₀).trans hn))
  refine eq_zero_of_mulOn_pow_mul_eq_zero (n := n) le ?_ ?_ hP
  · rw [← preimageSections_restrict f (X.left.basicOpen_le g)]
    exact (X.left.toRingedSpace.isUnit_res_basicOpen g).map (preimageSections f _)
  · rw [← map_pow]
    exact hinj _ hn'

include hU hb in
omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
/-- An operator on the preimage of a basic open with the values of a restricted one on the
restricted functions is that restriction. -/
theorem eq_restrictOperators_of_preimageSections
    (hV : IsAffineOpen (f.left ⁻¹ᵁ X.left.basicOpen g)) (D : Γ(X.left, U) → Γ(X.left, U))
    (P : differentialOperatorsOn Z (f.left ⁻¹ᵁ U)) {Q : differentialOperatorsOn Z _}
    (hP : ∀ a, (evalOperators Z (isAffineOpen_preimage_of_le_coborderRange f hU hb).isCompact
      P).1 (preimageSections f U a) = preimageSections f U (D a))
    (hQ : ∀ a, (evalOperators Z hV.isCompact Q).1
        (preimageSections f _ (restrictSections X (X.left.basicOpen_le g) a)) =
      preimageSections f _ (restrictSections X (X.left.basicOpen_le g) (D a))) :
    Q = restrictOperators Z (f.left.preimage_mono (X.left.basicOpen_le g)) P := by
  have hVU := isAffineOpen_preimage_of_le_coborderRange f hU hb
  refine operators_eq_of_restrict_basicOpen hVU hV (preimageSections f U g)
    (preimage_basicOpen_eq f g) (f.left.preimage_mono (X.left.basicOpen_le g)) fun z => ?_
  obtain ⟨a, rfl⟩ := surjective_preimageSections f hU hb z
  have hr := fun x => preimageSections_restrict f (X.left.basicOpen_le g) x
  exact (congrArg _ (hr a).symm).trans ((hQ a).trans ((hr _).trans
    ((congrArg (restrictSections Z _) (hP a).symm).trans
      (evalOperators_restrictOperators hVU.isCompact hV.isCompact _ _ _).symm)))

include hU hb hfield in
omit [Smooth X.hom] [Smooth Z.hom] in
/-- The tangent coordinate fields of the basic open move to the right. -/
theorem smul_res_op_eq_rightAction (hV : IsAffineOpen (f.left ⁻¹ᵁ X.left.basicOpen g))
    (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal) (i : Fin r)
    (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ X.left.basicOpen g))
    (hQ : ∀ b : Γ(X.left, U), (evalOperators Z hV.isCompact Q).1
        (preimageSections f _ (restrictSections X (X.left.basicOpen_le g) b)) =
      preimageSections f _
        (restrictSections X (X.left.basicOpen_le g) (c.deriv (.inl i) b))) :
    operatorScalar f φ ((differentialFrameBasicOpen X hU g (c.reindex finSumFinEquiv)).op
        (Fin.castAdd d i)) •
        T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀ =
      rightAction f T Q (T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀) := by
  have hVU := isAffineOpen_preimage_of_le_coborderRange f hU hb
  obtain ⟨σ, -, hσop⟩ := exists_quotientOperators_ringEquiv hVU c (preimageSections f U)
    (surjective_preimageSections f hU hb) hker
  have hQ' := eq_restrictOperators_of_preimageSections f hU hb g hV _ _ (hσop i) hQ
  rw [hQ', ← restrictOperators_op X hU g (c.reindex finSumFinEquiv) (Fin.castAdd d i),
    ← res_rightAction f T (X.left.basicOpen_le g), ← hfield i _ (hσop i),
    res_operatorScalar_smul f φ T (X.left.basicOpen_le g)]

omit [Smooth X.hom] g in
/-- The normal monomials restrict to those of the localised coordinates. -/
theorem restrictOperators_normalMonomial (g : Γ(X.left, U)) (a : Fin d →₀ ℕ) :
    restrictOperators X (X.left.basicOpen_le g) (normalMonomial hU c a) =
      (differentialFrameBasicOpen X hU g (c.reindex finSumFinEquiv)).opMonomial
        (a.mapDomain (Fin.natAdd r)) := by
  let p := a.mapDomain (Fin.natAdd r)
  have h₁ : (differentialFrameOn X hU (c.reindex finSumFinEquiv)).nf
      (MvPolynomial.monomial p 1) = normalMonomial hU c a := by
    rw [DifferentialFrame.nf_monomial, map_one, one_mul]
    rfl
  rw [← h₁, restrictOperators_nf, MvPolynomial.map_monomial, map_one,
    DifferentialFrame.nf_monomial, map_one, one_mul]

include hU hb c hker hfield in
omit [Smooth X.hom] [Smooth Z.hom] in
/-- The localised coordinates are adapted on the basic open, and their tangent fields move to the
right. -/
theorem exists_adapted_basicOpen :
    ∃ c' : CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin r ⊕ Fin d),
      c'.reindex finSumFinEquiv = basicOpenCoordinates X hU g (c.reindex finSumFinEquiv) ∧
      (∀ l, c'.coord l = restrictSections X (X.left.basicOpen_le g) (c.coord l)) ∧
      RingHom.ker (preimageSections f (X.left.basicOpen g)) = c'.subspaceIdeal ∧
      ∀ (i : Fin r) (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ X.left.basicOpen g)),
        (∀ b, (evalOperators Z (isAffineOpen_preimage_of_le_coborderRange f (hU.basicOpen g)
            ((X.left.basicOpen_le g).trans hb)).isCompact Q).1 (preimageSections f _ b) =
          preimageSections f _ (c'.deriv (.inl i) b)) →
        operatorScalar f φ ((differentialFrameOn X (hU.basicOpen g)
            (c'.reindex finSumFinEquiv)).op (Fin.castAdd d i)) •
            T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀ =
          rightAction f T Q
            (T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) e₀) := by
  let U' := X.left.basicOpen g
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, U') := hU.isLocalization_basicOpen g
  let c' : CoordinateSystem k Γ(X.left, U') (Fin r ⊕ Fin d) :=
    c.localization (Submonoid.powers g) Γ(X.left, U')
  have hc' : c'.reindex finSumFinEquiv =
      basicOpenCoordinates X hU g (c.reindex finSumFinEquiv) :=
    reindex_localization c finSumFinEquiv (Submonoid.powers g) Γ(X.left, U')
  refine ⟨c', hc', fun _ => rfl, ?_, fun i Q hQ => ?_⟩
  · refine (ker_preimageSections_basicOpen f hU hb g).trans ?_
    rw [hker]
    refine (Ideal.map_span _ _).trans (congrArg Ideal.span ?_)
    rw [← Set.range_comp]
    rfl
  · rw [hc']
    exact smul_res_op_eq_rightAction f φ T hU hb c e₀ hfield g
      (isAffineOpen_preimage_of_le_coborderRange
        f (hU.basicOpen g) ((X.left.basicOpen_le g).trans hb)) hker i Q fun b =>
      (hQ (restrictSections X (X.left.basicOpen_le g) b)).trans (congrArg (preimageSections f U')
        (c.deriv_localization (Submonoid.powers g) Γ(X.left, U') (.inl i) b))

include hU hb c hker hfun hfield hgen hinj hlift htor in
omit [Smooth X.hom] in
/-- **The normal monomials are a right basis over the basic opens.** -/
theorem bijective_combination_basicOpen :
    Function.Bijective (T.combination
      (fun a : ULift.{u} (Fin d →₀ ℕ) => operatorScalar f φ (normalMonomial hU c a.down) • e₀)
      (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g)))) := by
  let U' := X.left.basicOpen g
  let le := f.left.preimage_mono (X.left.basicOpen_le g)
  have hb' : U' ≤ f.left.coborderRange := (X.left.basicOpen_le g).trans hb
  have hU' : IsAffineOpen U' := hU.basicOpen g
  have hV' := isAffineOpen_preimage_of_le_coborderRange f hU' hb'
  obtain ⟨c', hc', -, hker', hfield'⟩ :=
    exists_adapted_basicOpen f φ T hU hb c hker e₀ hfield g
  have h := bijective_combination_normalMonomial hU' c' f φ T hV'
    (surjective_preimageSections f hU' hb') hker' (T.res (homOfLE le) e₀)
    (smul_res_eq_rightAction f φ T hU e₀ hfun g) hfield'
    (exists_smul_res_eq f φ T e₀ hgen g hlift)
    (eq_zero_of_rightAction_res f φ T hU hb e₀ hfun hinj g htor)
  have hmon : ∀ a : Fin d →₀ ℕ, restrictOperators X (X.left.basicOpen_le g)
      (normalMonomial hU c a) = normalMonomial hU' c' a := fun a => by
    rw [restrictOperators_normalMonomial hU c g a, normalMonomial, hc']
  have heq : ∀ x, T.combination (fun a : ULift.{u} (Fin d →₀ ℕ) =>
      operatorScalar f φ (normalMonomial hU c a.down) • e₀) (homOfLE le) x =
      T.combination (fun a : ULift.{u} (Fin d →₀ ℕ) =>
        operatorScalar f φ (normalMonomial hU' c' a.down) • T.res (homOfLE le) e₀)
          (𝟙 (f.left ⁻¹ᵁ U')) x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single a Q =>
      rw [combination_single, combination_single, res_id,
        res_operatorScalar_smul f φ T (X.left.basicOpen_le g), hmon]
  rw [show ⇑(T.combination _ (homOfLE le)) = _ from funext heq]
  exact h

include hU hb c hker hfun hfield hgen hinj in
omit [Smooth X.hom] hlift htor g in
/-- **The normal monomials are a right basis on every open inside the chart.** -/
theorem isFreeBelow_normalMonomial (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    (hlift : ∀ (g : Γ(X.left, U))
      (t : T.carrier.obj (op (f.left ⁻¹ᵁ X.left.basicOpen g))), ∃ (n : ℕ) (t' : _),
      T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) t' =
        operatorScalar f φ (mulOn X (X.left.basicOpen g)
          (restrictSections X (X.left.basicOpen_le g) g ^ n)) • t)
    (htor : ∀ (g : Γ(X.left, U)) (t : T.carrier.obj (op (f.left ⁻¹ᵁ U))),
      T.res (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g))) t = 0 →
        ∃ n : ℕ, operatorScalar f φ (mulOn X U (g ^ n)) • t = 0) :
    T.IsFreeBelow
      (fun a : ULift.{u} (Fin d →₀ ℕ) => operatorScalar f φ (normalMonomial hU c a.down) • e₀) := by
  classical
  refine isFreeBelow_of_basis hT
    (fun V => ∃ g : Γ(X.left, U), V = f.left ⁻¹ᵁ X.left.basicOpen g) ?_ ?_ ?_
  · rintro _ _ - - ⟨g, rfl⟩ ⟨g', rfl⟩
    exact ⟨g * g', by rw [Scheme.basicOpen_mul]; rfl⟩
  · intro (V : Z.left.Opens) hVU
    have hV := isAffineOpen_preimage_of_le_coborderRange f hU hb
    have hVc : IsCompact (V : Set Z.left) := by
      have h := isCompact_inf_of_smooth hV V
      rwa [inf_eq_right.2 hVU] at h
    have hloc : ∀ z : V, ∃ g : Γ(X.left, U), z.1 ∈ f.left ⁻¹ᵁ X.left.basicOpen g ∧
        f.left ⁻¹ᵁ X.left.basicOpen g ≤ V := fun z => by
      obtain ⟨s, hsV, hzs⟩ := hV.exists_basicOpen_le (V := V) ⟨z.1, z.2⟩ (hVU z.2)
      obtain ⟨g, rfl⟩ := surjective_preimageSections f hU hb s
      have he := preimage_basicOpen_eq f g
      exact ⟨g, (SetLike.ext_iff.1 he z.1).2 hzs, he.le.trans hsV⟩
    choose g hzg hgV using hloc
    obtain ⟨F, hF⟩ := hVc.elim_finite_subcover
      (fun z : V => (f.left ⁻¹ᵁ X.left.basicOpen (g z) : Set Z.left))
      (fun z => (f.left ⁻¹ᵁ X.left.basicOpen (g z)).isOpen)
      (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzg _⟩)
    refine ⟨F.image fun z => f.left ⁻¹ᵁ X.left.basicOpen (g z), fun W hW => ?_, fun z hz => ?_⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hW
      exact ⟨hgV z, g z, rfl⟩
    · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 (hF hz)
      exact SetLike.le_def.1 (Finset.le_sup (f := id) (Finset.mem_image_of_mem
        (fun z => f.left ⁻¹ᵁ X.left.basicOpen (g z)) hi)) hzi
  · rintro _ i ⟨g, rfl⟩
    rw [Subsingleton.elim i (homOfLE (f.left.preimage_mono (X.left.basicOpen_le g)))]
    exact bijective_combination_basicOpen f φ T hU hb c hker e₀ hfun hfield hgen hinj g
      (hlift g) (htor g)

end ClassicalLanglands
