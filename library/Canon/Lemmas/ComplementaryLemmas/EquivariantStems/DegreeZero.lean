import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.SmallStems

/-!
# Classes of degree zero

Without the action, the classes of stable maps of degree zero are the integral multiples of the
identity. Therefore invertible stable maps of the same degree agree up to sign.
-/

open CategoryTheory Limits Topology OnePoint Set SymmetricSpectrum FurtherTheory.StableConjugation
open scoped unitInterval

namespace ComplementaryLemmas.EquivariantStems.Stem

open BasedMap

variable {d e f : ℤ × ℤ} {F : BasedMap Coordinates Coordinates}

lemma loopClass_zpow (j : ℕ) (n : ℤ)
    (p q : GenLoop (Fin ((0 : ℤ).toNat + j + 2)) (sphere ((-(0 : ℤ)).toNat + j + 2)) ∞)
    (h : GenLoop.homotopyClass q ^ n = GenLoop.homotopyClass p) :
    loopClass 0 j p = n • loopClass 0 j q := by
  refine Eq.trans ?_ (map_zsmul (colimit.ι (stableStemLevels 0) j).hom n
    (Additive.ofMul (GenLoop.homotopyClass q)))
  exact congrArg (fun z => colimit.ι (stableStemLevels 0) j (Additive.ofMul z)) h.symm

/-- Every class of degree zero is an integral multiple of the identity. -/
theorem exists_eq_zsmul_one (x : Stem false (0, 0)) : ∃ n : ℤ, x = n • one false rfl := by
  obtain ⟨x, rfl⟩ := (stemEquiv 0).surjective x
  obtain ⟨j, p, rfl⟩ := exists_loopClass x
  obtain ⟨n, hn⟩ := (isCollapse_collapse ((0 : ℤ).toNat + j + 1)).bijective_zpow.surjective ⟦p⟧
  refine ⟨n, ?_⟩
  rw [loopClass_zpow j n p (collapse ((0 : ℤ).toNat + j + 1)) hn, map_zsmul]
  congr 1
  refine (toStem_loopClass _).trans (mk_congr ?_)
  exact ofLoop_eq_one (d := (0 : ℤ).toNat + j + 1) (p := collapse ((0 : ℤ).toNat + j + 1))
    fun _ => rfl

/-- The identity is not null-homotopic. -/
theorem one_ne_zero : one false (d := (0, 0)) rfl ≠ 0 := fun h => by
  obtain ⟨r, H, hH, h1, h2, h3⟩ := (isLevel_one (1, 0)).exists_homotopy (a := 0) (by simp)
    (isLevel_zero _ _) (mk_eq_iff.1 h)
  have h4 := homotopic_of_isFamily (d := r) (e := r + 1) (collapse r) GenLoop.const hH.family
    (fun t => by simpa only [add_comm 1 r] using h1 t)
    (h2.trans (ofLoop_eq_one (p := collapse r) fun _ => rfl).symm) (h3.trans stableLoop_const.symm)
  have h5 := (isCollapse_collapse r).bijective_zpow.injective (a₁ := 1) (a₂ := 0)
    ((zpow_one _).trans ((Quotient.sound h4).trans
      (HomotopyGroup.one_def.symm.trans (zpow_zero _).symm)))
  exact absurd h5 (by decide)

lemma zsmul_comp {g : Bool} (h : d + e = f) (n : ℤ) (x : Stem g d) (y : Stem g e) :
    comp h (n • x) y = n • comp h x y :=
  map_zsmul (AddMonoidHom.mk' (comp h · y) fun a b => add_comp h a b y) n x

lemma comp_zsmul {g : Bool} (h : d + e = f) (n : ℤ) (x : Stem g d) (y : Stem g e) :
    comp h x (n • y) = n • comp h x y :=
  map_zsmul (AddMonoidHom.mk' (comp h x) fun a b => comp_add h x a b) n y

lemma comp_neg {g : Bool} (h : d + e = f) (x : Stem g d) (y : Stem g e) :
    comp h x (-y) = -comp h x y := by
  simpa using comp_zsmul h (-1) x y

lemma neg_comp {g : Bool} (h : d + e = f) (x : Stem g d) (y : Stem g e) :
    comp h (-x) y = -comp h x y := by
  simpa using zsmul_comp h (-1) x y

/-- The only invertible classes of degree zero are the identity and its negative. -/
theorem eq_one_or_eq_neg_one {x y : Stem false (0, 0)}
    (h : comp (add_zero _) x y = one false (d := (0, 0)) rfl) :
    x = one false rfl ∨ x = -one false rfl := by
  obtain ⟨n, rfl⟩ := exists_eq_zsmul_one x
  obtain ⟨m, rfl⟩ := exists_eq_zsmul_one y
  rw [zsmul_comp, comp_zsmul, one_comp, cast_one, smul_smul] at h
  have h1 : n * m - 1 = 0 := by
    by_contra h1
    exact one_ne_zero (eq_zero_of_zsmul h1 _ (by
      rw [sub_zsmul, h, one_zsmul, add_neg_cancel]))
  exact (Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.1 h1)).imp
    (fun h => by rw [h, one_zsmul]) fun h => by rw [h, neg_one_zsmul]

/-- Invertible stable maps of the same degree agree up to sign. -/
theorem mk_eq_or_eq_neg {U V : (BasedMap Coordinates Coordinates)ˣ} (hU : IsStableMap false d U.1)
    (hV : IsStableMap false d V.1) (hU' : IsStableMap false (-d) U⁻¹.1)
    (hV' : IsStableMap false (-d) V⁻¹.1) : mk U.1 hU = mk V.1 hV ∨ mk U.1 hU = -mk V.1 hV := by
  have h1 : IsStableMap false (0, 0) (U.1 * V⁻¹.1) := hU.mul (add_neg_cancel d) hV'
  have h2 : IsStableMap false (0, 0) (V.1 * U⁻¹.1) := hV.mul (add_neg_cancel d) hU'
  have h3 : comp (by simp) (mk _ h1) (mk _ hV) = mk _ hU := mk_congr (by
    rw [mul_assoc, Units.inv_mul, mul_one])
  have h4 : comp (add_zero _) (mk _ h1) (mk _ h2) = one false rfl := mk_congr (by
    rw [mul_assoc, ← mul_assoc V⁻¹.1, Units.inv_mul, one_mul, Units.mul_inv])
  rcases eq_one_or_eq_neg_one h4 with h | h
  · left
    rw [← h3, h, one_comp, cast_rfl]
  · right
    rw [← h3, h, ← neg_one_zsmul, zsmul_comp, one_comp, cast_rfl, neg_one_zsmul]

end ComplementaryLemmas.EquivariantStems.Stem
