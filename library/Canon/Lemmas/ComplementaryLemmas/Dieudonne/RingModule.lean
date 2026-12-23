import Canon.RingTheory.HopfAlgebra.Dieudonne.Connected
import Canon.RingTheory.HopfAlgebra.Dieudonne.Ring

/-!
# The Dieudonné module as a module over the Dieudonné ring

`F V = V F = p`, `F (c x) = φ(c) F x` and `c V x = V (φ(c) x)` on the Dieudonné module of a
commutative bialgebra over a perfect field of characteristic `p`.
-/

noncomputable section

universe u v

namespace ComplementaryLemmas.Dieudonne

open TruncatedWittVector HopfAlgebra

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]

section Coordinates

variable {n : ℕ}

variable (p κ) in
/-- The generator `a_{p^j}` of the coordinate ring `Wtκ_n` of truncated Witt vectors. -/
def wittCoordinate (j : Fin n) : CoordRing p n κ := MvPolynomial.X j

variable (p κ n) in
/-- The generic Witt vector `(a₁, a_p, …, 0, …)` over `Wtκ_n`. -/
def genericWitt : WittVector p (CoordRing p n κ) :=
  WittVector.extendByZero p (wittCoordinate p κ)

omit [Fact p.Prime] in
theorem coeff_genericWitt (j : Fin n) : (genericWitt p κ n).coeff j = wittCoordinate p κ j := by
  simp [genericWitt, WittVector.extendByZero]

omit [Fact p.Prime] in
theorem coeff_genericWitt_of_le {j : ℕ} (hj : n ≤ j) : (genericWitt p κ n).coeff j = 0 := by
  simp [genericWitt, WittVector.extendByZero, hj]

theorem coordRing_hom_ext {A : Type*} [CommRing A] [Bialgebra κ A] {f g : CoordRing p n κ →ₐc[κ] A}
    (h : ∀ j : Fin n, f (wittCoordinate p κ j) = g (wittCoordinate p κ j)) : f = g :=
  BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext h

/-- The image of the generic Witt vector under a bialgebra map. -/
def wittImage {A : Type*} [CommRing A] [Bialgebra κ A] (f : CoordRing p n κ →ₐc[κ] A) :
    WittVector p A :=
  WittVector.map (f : CoordRing p n κ →+* A) (genericWitt p κ n)

theorem coeff_wittImage {A : Type*} [CommRing A] [Bialgebra κ A] (f : CoordRing p n κ →ₐc[κ] A)
    (j : Fin n) : (wittImage f).coeff j = f (wittCoordinate p κ j) := by
  rw [wittImage, WittVector.map_coeff, coeff_genericWitt]
  rfl

theorem wittMulHom_wittCoordinate (c : WittVector p κ) (j : Fin n) :
    CoordRing.wittMulHom p κ n c (wittCoordinate p κ j) =
      (WittVector.map (algebraMap κ (CoordRing p n κ)) c * genericWitt p κ n).coeff j :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ j

/-- `f ∘ [c]` has the coordinates of `c · (f(a₁), f(a_p), …)`. -/
theorem comp_wittMulHom_wittCoordinate {A : Type*} [CommRing A] [Bialgebra κ A]
    (f : CoordRing p n κ →ₐc[κ] A) (c : WittVector p κ) (j : Fin n) :
    f (CoordRing.wittMulHom p κ n c (wittCoordinate p κ j)) =
      (WittVector.map (algebraMap κ A) c * wittImage f).coeff j := by
  rw [wittMulHom_wittCoordinate]
  refine (WittVector.map_coeff (f : CoordRing p n κ →+* A) _ _).symm.trans ?_
  rw [map_mul, wittImage]
  congr 2
  ext k
  simp only [WittVector.map_coeff]
  exact AlgHomClass.commutes f _

theorem verschiebungHom_restrictHom_wittCoordinate (j : Fin n) :
    CoordRing.verschiebungHom p κ n (CoordRing.restrictHom p κ n (wittCoordinate p κ j)) =
      (WittVector.verschiebung (genericWitt p κ n)).coeff j := by
  rw [show CoordRing.restrictHom p κ n (wittCoordinate p κ j) = wittCoordinate p κ j.castSucc from
    CoordRing.bialgHomOfWitt_X p κ _ _ _ j]
  refine (CoordRing.bialgHomOfWitt_X p κ _ _ _ j.castSucc).trans ?_
  obtain ⟨_ | i, hi⟩ := j
  · exact (WittVector.verschiebung_coeff_zero _).symm
  · rw [WittVector.verschiebung_coeff_add_one]
    exact (coeff_genericWitt (⟨i, by omega⟩ : Fin n)).symm

/-- `V f = f ∘ V` has the coordinates of `V (f(a₁), f(a_p), …)`. -/
theorem comp_verschiebungHom_wittCoordinate {A : Type*} [CommRing A] [Bialgebra κ A]
    (f : CoordRing p n κ →ₐc[κ] A) (j : Fin n) :
    f (CoordRing.verschiebungHom p κ n (CoordRing.restrictHom p κ n (wittCoordinate p κ j))) =
      (WittVector.verschiebung (wittImage f)).coeff j := by
  rw [verschiebungHom_restrictHom_wittCoordinate]
  refine (WittVector.map_coeff (f : CoordRing p n κ →+* A) _ _).symm.trans ?_
  rw [WittVector.map_verschiebung, wittImage]

variable [CharP κ p]

theorem frobeniusHom_wittCoordinate (j : Fin n) :
    CoordRing.frobeniusHom p κ n (wittCoordinate p κ j) = wittCoordinate p κ j ^ p :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ j

/-- `F f = f ∘ F` has the coordinates of `F (f(a₁), f(a_p), …)`. -/
theorem wittImage_comp_frobeniusHom {A : Type*} [CommRing A] [Bialgebra κ A] [CharP A p]
    (f : CoordRing p n κ →ₐc[κ] A) :
    wittImage (f.comp (CoordRing.frobeniusHom p κ n)) = WittVector.frobenius (wittImage f) := by
  ext j
  rw [WittVector.coeff_frobenius_charP]
  obtain hj | hj := lt_or_ge j n
  · lift j to Fin n using hj
    rw [coeff_wittImage, coeff_wittImage, BialgHom.comp_apply, frobeniusHom_wittCoordinate]
    exact map_pow f _ p
  · rw [wittImage, wittImage, WittVector.map_coeff, WittVector.map_coeff,
      coeff_genericWitt_of_le hj, map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

end Coordinates

section Levels

variable {H : Type v} [CommRing H] [Bialgebra κ H] {n : ℕ}

/-- The bialgebra map `Wtκ_n → H` beneath an element of the level `DM(H)ₙ`. -/
abbrev levelHom (f : DieudonneLevel p κ H n) : CoordRing p n κ →ₐc[κ] H :=
  (Additive.toMul f).ofConv

theorem levelHom_injective :
    Function.Injective (levelHom : DieudonneLevel p κ H n → CoordRing p n κ →ₐc[κ] H) :=
  fun _ _ h => Additive.toMul.injective (WithConv.ofConv_injective h)

variable [CharP κ p] [PerfectRing κ p]

theorem levelHom_smul_wittCoordinate (a : WittVector p κ) (f : DieudonneLevel p κ H n)
    (j : Fin n) : levelHom (a • f) (wittCoordinate p κ j) =
      (WittVector.map (algebraMap κ H) ((⇑(WittVector.frobeniusEquiv p κ).symm)^[n - 1] a) *
        wittImage (levelHom f)).coeff j :=
  comp_wittMulHom_wittCoordinate _ _ j

theorem iterate_frobeniusEquiv_symm_frobenius (k : ℕ) (a : WittVector p κ) :
    (⇑(WittVector.frobeniusEquiv p κ).symm)^[k] (WittVector.frobenius a) =
      WittVector.frobenius ((⇑(WittVector.frobeniusEquiv p κ).symm)^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact ((WittVector.frobeniusEquiv p κ).symm_apply_apply _).trans
      ((WittVector.frobeniusEquiv p κ).apply_symm_apply _).symm

omit [PerfectRing κ p] in
theorem map_frobenius_algebraMap [CharP H p] (a : WittVector p κ) :
    WittVector.map (algebraMap κ H) (WittVector.frobenius a) =
      WittVector.frobenius (WittVector.map (algebraMap κ H) a) := by
  ext k
  rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.coeff_frobenius_charP, map_pow]

omit [PerfectRing κ p] in
theorem levelHom_frobenius_wittCoordinate (f : DieudonneLevel p κ H n) (j : Fin n) :
    levelHom (DieudonneLevel.frobenius p κ H n f) (wittCoordinate p κ j) =
      levelHom f (wittCoordinate p κ j) ^ p :=
  (congrArg (levelHom f) (frobeniusHom_wittCoordinate j)).trans (map_pow _ _ p)

variable (p κ H n) in
/-- The Verschiebung `DM(H)ₙ ⊆ DM(H)ₙ₊₁ → DM(H)ₙ` of a level. -/
def levelVerschiebung : DieudonneLevel p κ H n →+ DieudonneLevel p κ H n :=
  (DieudonneLevel.verschiebung p κ H n).comp (DieudonneLevel.transition p κ H n)

omit [CharP κ p] [PerfectRing κ p] in
theorem levelHom_levelVerschiebung_wittCoordinate (f : DieudonneLevel p κ H n) (j : Fin n) :
    levelHom (levelVerschiebung p κ H n f) (wittCoordinate p κ j) =
      (WittVector.verschiebung (wittImage (levelHom f))).coeff j :=
  comp_verschiebungHom_wittCoordinate _ j

theorem frobenius_levelVerschiebung (f : DieudonneLevel p κ H n) :
    DieudonneLevel.frobenius p κ H n (levelVerschiebung p κ H n f) = (p : WittVector p κ) • f := by
  have : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  refine levelHom_injective (coordRing_hom_ext fun j => ?_)
  rw [levelHom_frobenius_wittCoordinate, levelHom_levelVerschiebung_wittCoordinate,
    levelHom_smul_wittCoordinate, ← WittVector.coeff_frobenius_charP,
    WittVector.frobenius_verschiebung, mul_comm, Function.iterate_fixed (map_natCast _ p),
    map_natCast]

theorem levelVerschiebung_frobenius (f : DieudonneLevel p κ H n) :
    levelVerschiebung p κ H n (DieudonneLevel.frobenius p κ H n f) = (p : WittVector p κ) • f := by
  have : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  refine levelHom_injective (coordRing_hom_ext fun j => ?_)
  rw [levelHom_levelVerschiebung_wittCoordinate, levelHom_smul_wittCoordinate,
    show levelHom (DieudonneLevel.frobenius p κ H n f) =
      (levelHom f).comp (CoordRing.frobeniusHom p κ n) from rfl, wittImage_comp_frobeniusHom,
    WittVector.verschiebung_frobenius, mul_comm, Function.iterate_fixed (map_natCast _ p),
    map_natCast]

theorem levelFrobenius_smul (a : WittVector p κ) (f : DieudonneLevel p κ H n) :
    DieudonneLevel.frobenius p κ H n (a • f) =
      WittVector.frobenius a • DieudonneLevel.frobenius p κ H n f := by
  have : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  refine levelHom_injective (coordRing_hom_ext fun j => ?_)
  rw [levelHom_frobenius_wittCoordinate, levelHom_smul_wittCoordinate,
    levelHom_smul_wittCoordinate,
    show levelHom (DieudonneLevel.frobenius p κ H n f) =
      (levelHom f).comp (CoordRing.frobeniusHom p κ n) from rfl, wittImage_comp_frobeniusHom,
    iterate_frobeniusEquiv_symm_frobenius, map_frobenius_algebraMap, ← map_mul,
    WittVector.coeff_frobenius_charP]

theorem smul_levelVerschiebung (a : WittVector p κ) (f : DieudonneLevel p κ H n) :
    a • levelVerschiebung p κ H n f =
      levelVerschiebung p κ H n (WittVector.frobenius a • f) := by
  have : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  have htr {x y : WittVector p H} (h : ∀ j : Fin n, x.coeff j = y.coeff j) :
      WittVector.truncate n x = WittVector.truncate n y :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h]
  refine levelHom_injective (coordRing_hom_ext fun j => ?_)
  rw [levelHom_smul_wittCoordinate, levelHom_levelVerschiebung_wittCoordinate,
    ← WittVector.coeff_truncate _ j, ← WittVector.coeff_truncate _ j, map_mul,
    htr (x := wittImage (levelHom (levelVerschiebung p κ H n f)))
      (y := WittVector.verschiebung (wittImage (levelHom f))) fun i => by
        rw [coeff_wittImage, levelHom_levelVerschiebung_wittCoordinate],
    ← map_mul, mul_comm, ← WittVector.verschiebung_mul_frobenius, ← map_frobenius_algebraMap,
    ← iterate_frobeniusEquiv_symm_frobenius]
  obtain ⟨_ | i, hi⟩ := j
  · simp [WittVector.coeff_truncate]
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    refine (WittVector.verschiebung_coeff_add_one _ i).trans
      (Eq.trans ?_ (WittVector.verschiebung_coeff_add_one _ i).symm)
    rw [mul_comm, ← levelHom_smul_wittCoordinate _ _ (⟨i, by omega⟩ : Fin n)]
    exact (coeff_wittImage _ (⟨i, by omega⟩ : Fin n)).symm

end Levels

section Module

variable {H : Type v} [CommRing H] [Bialgebra κ H]

theorem verschiebung_of (n : ℕ) (f : DieudonneLevel p κ H n) :
    DieudonneModule.verschiebung p κ H (DieudonneModule.of p κ H n f) =
      DieudonneModule.of p κ H n (levelVerschiebung p κ H n f) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

variable [CharP κ p]

theorem frobenius_of (n : ℕ) (f : DieudonneLevel p κ H n) :
    DieudonneModule.frobenius p κ H (DieudonneModule.of p κ H n f) =
      DieudonneModule.of p κ H n (DieudonneLevel.frobenius p κ H n f) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

variable [PerfectRing κ p]

theorem smul_of (a : WittVector p κ) (n : ℕ) (f : DieudonneLevel p κ H n) :
    a • DieudonneModule.of p κ H n f = DieudonneModule.of p κ H n (a • f) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem frobenius_verschiebung (x : DieudonneModule p κ H) :
    DieudonneModule.frobenius p κ H (DieudonneModule.verschiebung p κ H x) = p • x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f =>
    rw [← DieudonneModule.of, verschiebung_of, frobenius_of, frobenius_levelVerschiebung,
      ← smul_of, Nat.cast_smul_eq_nsmul]

theorem verschiebung_frobenius (x : DieudonneModule p κ H) :
    DieudonneModule.verschiebung p κ H (DieudonneModule.frobenius p κ H x) = p • x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f =>
    rw [← DieudonneModule.of, frobenius_of, verschiebung_of, levelVerschiebung_frobenius,
      ← smul_of, Nat.cast_smul_eq_nsmul]

theorem frobenius_smul (a : WittVector p κ) (x : DieudonneModule p κ H) :
    DieudonneModule.frobenius p κ H (a • x) =
      WittVector.frobenius a • DieudonneModule.frobenius p κ H x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f =>
    rw [← DieudonneModule.of, smul_of, frobenius_of, levelFrobenius_smul, ← smul_of, frobenius_of]

theorem smul_verschiebung (a : WittVector p κ) (x : DieudonneModule p κ H) :
    a • DieudonneModule.verschiebung p κ H x =
      DieudonneModule.verschiebung p κ H (WittVector.frobenius a • x) := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f =>
    rw [← DieudonneModule.of, verschiebung_of, smul_of, smul_levelVerschiebung, smul_of,
      verschiebung_of]

variable (p κ H) in
/-- The action of the Dieudonné ring on the Dieudonné module: `W(κ)` by its module structure, `F`
and `V` by the Frobenius and the Verschiebung. -/
def dieudonneAction : DieudonneRing p κ →+* AddMonoid.End (DieudonneModule p κ H) :=
  DieudonneRing.lift (Module.toAddMonoidEnd (WittVector p κ) (DieudonneModule p κ H))
    (DieudonneModule.frobenius p κ H) (DieudonneModule.verschiebung p κ H)
    (AddMonoidHom.ext frobenius_verschiebung) (AddMonoidHom.ext verschiebung_frobenius)
    (fun a => AddMonoidHom.ext (frobenius_smul a))
    fun a => AddMonoidHom.ext (smul_verschiebung a)

/-- The Dieudonné module is a left module over the Dieudonné ring. -/
instance dieudonneModule : Module (DieudonneRing p κ) (DieudonneModule p κ H) :=
  Module.compHom _ (dieudonneAction p κ H)

theorem F_smul (x : DieudonneModule p κ H) :
    DieudonneRing.F p κ • x = DieudonneModule.frobenius p κ H x :=
  DFunLike.congr_fun (DieudonneRing.lift_F_apply _ _ _ _ _ _ _) x

theorem V_smul (x : DieudonneModule p κ H) :
    DieudonneRing.V p κ • x = DieudonneModule.verschiebung p κ H x :=
  DFunLike.congr_fun (DieudonneRing.lift_V_apply _ _ _ _ _ _ _) x

theorem ι_smul (a : WittVector p κ) (x : DieudonneModule p κ H) :
    DieudonneRing.ι a • x = a • x :=
  DFunLike.congr_fun (DieudonneRing.lift_ι_apply _ _ _ _ _ _ _ a) x

/-- Every element of the Dieudonné module is killed by a power of `V`. -/
theorem isVNilpotent : DieudonneRing.IsVNilpotent p κ (DieudonneModule p κ H) := by
  intro x
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f =>
    have hV (k : ℕ) : DieudonneRing.V p κ ^ k • DieudonneModule.of p κ H n f =
        DieudonneModule.of p κ H n ((levelVerschiebung p κ H n)^[k] f) := by
      induction k with
      | zero => rw [pow_zero, one_smul, Function.iterate_zero_apply]
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, V_smul, verschiebung_of, Function.iterate_succ_apply']
    have hc (k : ℕ) (j : Fin n) :
        levelHom ((levelVerschiebung p κ H n)^[k] f) (wittCoordinate p κ j) =
          (WittVector.verschiebung^[k] (wittImage (levelHom f))).coeff j := by
      induction k generalizing j with
      | zero => exact (coeff_wittImage _ j).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', levelHom_levelVerschiebung_wittCoordinate,
          Function.iterate_succ_apply']
        obtain ⟨_ | i, hi⟩ := j
        · rw [WittVector.verschiebung_coeff_zero, WittVector.verschiebung_coeff_zero]
        · rw [WittVector.verschiebung_coeff_add_one, WittVector.verschiebung_coeff_add_one]
          exact (coeff_wittImage _ (⟨i, by omega⟩ : Fin n)).trans (ih _)
    refine ⟨n, ?_⟩
    rw [← DieudonneModule.of, hV, ← map_zero (DieudonneModule.of p κ H n)]
    refine congrArg _ (levelHom_injective (coordRing_hom_ext fun j => ?_))
    rw [hc, WittVector.iterate_verschiebung_coeff_eq_zero _ j.is_lt]
    exact ((congrArg (algebraMap κ H) (MvPolynomial.aeval_X (fun _ => (0 : κ)) j)).trans
      (map_zero _)).symm

variable {H' : Type v} [CommRing H'] [Bialgebra κ H']

omit [CharP κ p] [PerfectRing κ p] in
theorem map_of (φ : H →ₐc[κ] H') (n : ℕ) (f : DieudonneLevel p κ H n) :
    DieudonneModule.map p κ H φ (DieudonneModule.of p κ H n f) =
      DieudonneModule.of p κ H' n (DieudonneLevel.map p κ H φ n f) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

variable (p) in
/-- A map `φ : H → H'` of bialgebras induces a map `DM(H) → DM(H')` of modules over the Dieudonné
ring. -/
def mapLinear (φ : H →ₐc[κ] H') :
    DieudonneModule p κ H →ₗ[DieudonneRing p κ] DieudonneModule p κ H' :=
  DieudonneRing.mkLinearMap (DieudonneModule.map p κ H φ)
    (fun a x => by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih n f =>
        rw [ι_smul, ι_smul, ← DieudonneModule.of, smul_of, map_of, map_of, smul_of]
        rfl)
    (fun x => by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih n f =>
        rw [F_smul, F_smul, ← DieudonneModule.of, frobenius_of, map_of, map_of, frobenius_of]
        rfl)
    (fun x => by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih n f =>
        rw [V_smul, V_smul, ← DieudonneModule.of, verschiebung_of, map_of, map_of, verschiebung_of]
        rfl)

theorem mapLinear_id : mapLinear p (BialgHom.id κ H) = LinearMap.id := by
  ext x
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f => exact map_of _ n f

theorem mapLinear_comp {H'' : Type v} [CommRing H''] [Bialgebra κ H''] (φ : H →ₐc[κ] H')
    (ψ : H' →ₐc[κ] H'') : mapLinear p (ψ.comp φ) = (mapLinear p ψ).comp (mapLinear p φ) := by
  ext x
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n f =>
    exact (map_of _ n f).trans
      ((congrArg (DieudonneModule.map p κ H' ψ) (map_of φ n f)).trans (map_of ψ n _)).symm

end Module

end ComplementaryLemmas.Dieudonne
