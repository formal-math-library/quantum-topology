/-
Words in Cherednik's automorphisms that act trivially have the identity matrix.
-/
import Canon.Lemmas.DAHA.TypeA.Symmetries

/-!
# The matrix of a word is determined by its automorphism

Scaling `X_1` by `a` and `π` by `b` is an endomorphism of the algebra, and the automorphism of a
word carries it to the scaling by the image of `(a, b)` under the matrix of the word.  The scalings
are told apart by the polynomial representation, so a word that acts trivially has the identity
matrix.

## Main definitions

* `DAHA.TypeA.scaleHom`: the scaling `X_1 ↦ a X_1`, `π ↦ b π`.

## Main results

* `DAHA.TypeA.scaleHom_comp_scalarTauWord`: words carry scalings to scalings.
* `DAHA.TypeA.modularImage_eq_one_of_scalarTauWord_eq_one`: the kernel of the action.
-/

noncomputable section

namespace DAHA.TypeA

namespace Words

variable {G : Type*} [Group G] {n : ℕ} {t : ℕ → G} {x p e z a b : G}

/-- The elements `X_i` of a central multiple of `x`. -/
theorem lift_central_mul (ha : ∀ h, Commute a h) (k : ℕ) :
    lift t (a * x) k = a * lift t x k := by
  rw [lift, lift, ← mul_assoc, ← (ha (down t k)).eq]
  group

/-- Central multiples of `x` and `p` keep the relations. -/
theorem Rels.scale (R : Rels n t x p e z) (ha : ∀ h, Commute a h) (hb : ∀ h, Commute b h) :
    Rels n t (a * x) (b * p) e z :=
  Rels.mk
    (e_central := R.e_central)
    (z_central := R.z_central)
    (braid := R.braid)
    (far := R.far)
    (x_far := fun j h1 hj => (ha _).mul_left (R.x_far j h1 hj))
    (x_braid := fun hn => by
       have h : t 0 * (a * x) * t 0 = a * (t 0 * x * t 0) := by
         rw [← mul_assoc (t 0), ← (ha (t 0)).eq]
         group
       rw [h]
       exact (ha _).mul_left (((ha x).symm).mul_right (R.x_braid hn)))
    (p_shift := fun i hi => by
       rw [mul_assoc, R.p_shift i hi, ← mul_assoc, (hb (t (i + 1))).eq, mul_assoc])
    (p_sq := fun m hm => by
       have h : b * p * (b * p) = b * b * (p * p) := by
         rw [mul_assoc b p, ← mul_assoc p b, ← (hb p).eq]
         group
       rw [h, mul_assoc, R.p_sq m hm, ← mul_assoc, ((hb (t 0)).mul_left (hb (t 0))).eq, mul_assoc])
    (p_x := fun hn => by
       calc b * p * (a * x) = b * (p * a) * x := by group
         _ = b * a * (p * x) := by rw [← (ha p).eq]; group
         _ = b * a * e * (t 0 * x * t 0) * p := by rw [R.p_x hn]; group
         _ = e * (b * (a * t 0) * x * t 0) * p := by rw [← (R.e_central (b * a)).eq]; group
         _ = e * (b * (t 0 * (a * x) * t 0)) * p := by rw [(ha (t 0)).eq]; group
         _ = e * (t 0 * (a * x) * t 0) * (b * p) := by rw [(hb (t 0 * (a * x) * t 0)).eq]; group)
    (p_last := by
       rw [lift_central_mul ha]
       calc b * p * (a * lift t x n) = b * (p * a) * lift t x n := by group
         _ = b * a * (p * lift t x n) := by rw [← (ha p).eq]; group
         _ = b * a * z * x * p := by rw [R.p_last]; group
         _ = z * (b * (a * x)) * p := by rw [← (R.z_central (b * a)).eq]; group
         _ = z * (a * x) * (b * p) := by rw [(hb (a * x)).eq]; group)

end Words

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The endomorphism `X_1 ↦ a X_1`, `π ↦ b π` that fixes the `T_i`. -/
def scaleHom (a b : Kˣ) : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v :=
  liftHom tUnit (scalar _ a * xUnit) (scalar _ b * piUnit)
    (fun i h => by simp [tUnit, Nat.not_lt.2 h])
    (fun i h => by
      have := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i h)
      simpa [val_tUnit] using this)
    (rels.scale (scalar_central a) (scalar_central b))

/-- The values of a scaling on the generators. -/
theorem scaleHom_apply (a b : Kˣ) :
    Units.map ((scaleHom a b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
        ScaledAlgebra n q e v →* ScaledAlgebra n q e v) xUnit = scalar _ a * xUnit ∧
      Units.map ((scaleHom a b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
        ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit = scalar _ b * piUnit ∧
      ∀ i, Units.map ((scaleHom a b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
        ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (tUnit i) = tUnit i :=
  liftHom_unit _ _ _ _ _ _

/-- The scaling by `1` is the identity. -/
theorem scaleHom_one : (scaleHom 1 1 : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) =
    AlgHom.id K _ := by
  obtain ⟨hx, hp, ht⟩ := scaleHom_apply (n := n) (q := q) (e := e) (v := v) 1 1
  have h1 : scalar (ScaledAlgebra n q e v) (1 : Kˣ) = 1 := map_one _
  rw [h1, one_mul] at hx hp
  exact hom_ext_units hx hp ht

/-- Products of scalars are scalars. -/
theorem scalar_mul (A : Type*) [Ring A] [_root_.Algebra K A] (a b : Kˣ) :
    scalar A (a * b) = scalar A a * scalar A b :=
  map_mul (Units.map (algebraMap K A).toMonoidHom) a b

/-- The element `Y_1` under a scaling. -/
theorem scaleHom_y_zero (a b : Kˣ) :
    Units.map ((scaleHom a b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (y 0) = scalar _ b * y 0 := by
  obtain ⟨-, hp, ht⟩ := scaleHom_apply (n := n) (q := q) (e := e) (v := v) a b
  simp only [y, map_mul, Words.map_down, hp, mul_assoc]
  exact congrArg (fun g => scalar _ b * (piUnit * Words.down g n)) (funext ht)

/-- `τ₊` carries scalings to scalings. -/
theorem scaleHom_comp_piHom (c a b : Kˣ) :
    (scaleHom a b).comp (piHom c) = (piHom c).comp
      (scaleHom a (a * b) : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) := by
  refine hom_ext_units ?_ ?_ fun i => ?_ <;> rw [map_comp, map_comp]
  · rw [(piHom_apply c).1, (scaleHom_apply a b).1, (scaleHom_apply a (a * b)).1, map_mul,
      map_scalar, (piHom_apply c).1]
  · rw [(piHom_apply c).2.1, map_mul, map_mul, map_scalar, (scaleHom_apply a b).1,
      (scaleHom_apply a b).2.1, (scaleHom_apply a (a * b)).2.1, map_mul, map_scalar,
      (piHom_apply c).2.1, scalar_mul]
    calc scalar _ c * (scalar _ a * xUnit) * (scalar _ b * piUnit)
        = scalar _ c * scalar _ a * (xUnit * scalar _ b) * piUnit := by group
      _ = scalar _ c * (scalar _ a * scalar _ b) * xUnit * piUnit := by
          rw [← (scalar_central b xUnit).eq]; group
      _ = scalar _ a * scalar _ b * (scalar _ c * xUnit * piUnit) := by
          rw [(scalar_central c (scalar _ a * scalar _ b)).eq]; group
  · rw [(piHom_apply c).2.2, (scaleHom_apply a b).2.2, (scaleHom_apply a (a * b)).2.2,
      (piHom_apply c).2.2]

/-- `τ₋` carries scalings to scalings. -/
theorem scaleHom_comp_xHom (c a b : Kˣ) :
    (scaleHom a b).comp (xHom c) = (xHom c).comp
      (scaleHom (a * b) b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) := by
  refine hom_ext_units ?_ ?_ fun i => ?_ <;> rw [map_comp, map_comp]
  · rw [(xHom_apply c).1, map_mul, map_mul, map_scalar, scaleHom_y_zero,
      (scaleHom_apply a b).1, (scaleHom_apply (a * b) b).1, map_mul, map_scalar,
      (xHom_apply c).1, scalar_mul]
    calc scalar _ c * (scalar _ b * y 0) * (scalar _ a * xUnit)
        = scalar _ c * (scalar _ b * y 0 * scalar _ a) * xUnit := by group
      _ = scalar _ c * scalar _ a * scalar _ b * (y 0 * xUnit) := by
          rw [← (scalar_central a (scalar _ b * y 0)).eq]; group
      _ = scalar _ a * scalar _ b * scalar _ c * (y 0 * xUnit) := by
          rw [mul_assoc (scalar _ c), (scalar_central c (scalar _ a * scalar _ b)).eq]
      _ = scalar _ a * scalar _ b * (scalar _ c * y 0 * xUnit) := by group
  · rw [(xHom_apply c).2.1, (scaleHom_apply a b).2.1, (scaleHom_apply (a * b) b).2.1, map_mul,
      map_scalar, (xHom_apply c).2.1]
  · rw [(xHom_apply c).2.2, (scaleHom_apply a b).2.2, (scaleHom_apply (a * b) b).2.2,
      (xHom_apply c).2.2]

/-- **Words carry scalings to scalings**, by their matrices. -/
theorem scaleHom_comp_scalarTauWord (c : Kˣ) (g : FreeGroup (Fin 2)) :
    ∀ (a b : Kˣ) (h : ScaledAlgebra n q e v), scaleHom a b (scalarTauWord n q e v c g h) =
      scalarTauWord n q e v c g (scaleHom
        (a ^ (modularImage g).1 0 0 * b ^ (modularImage g).1 1 0)
        (a ^ (modularImage g).1 0 1 * b ^ (modularImage g).1 1 1) h) := by
  induction g using FreeGroup.induction_on with
  | C1 => intro a b h; simp
  | of j =>
    intro a b h
    fin_cases j
    · simp only [scalarTauWord, modularImage, FreeGroup.lift_apply_of]
      simp [upperLetter]
      exact AlgHom.congr_fun (scaleHom_comp_piHom c⁻¹ a b) h
    · simp only [scalarTauWord, modularImage, FreeGroup.lift_apply_of]
      simp [lowerLetter]
      exact AlgHom.congr_fun (scaleHom_comp_xHom c a b) h
  | inv_of j ih =>
    intro a b h
    set f := scalarTauWord n q e v c (FreeGroup.of j)
    rw [map_inv, map_inv]
    show scaleHom a b (f.symm h) = f.symm _
    refine (AlgEquiv.eq_symm_apply _).2 ?_
    have key := ih (a ^ ((modularImage (FreeGroup.of j))⁻¹).1 0 0 *
        b ^ ((modularImage (FreeGroup.of j))⁻¹).1 1 0)
      (a ^ ((modularImage (FreeGroup.of j))⁻¹).1 0 1 *
        b ^ ((modularImage (FreeGroup.of j))⁻¹).1 1 1) (f.symm h)
    rw [AlgEquiv.apply_symm_apply] at key
    have hu : (upperLetter⁻¹).1 = !![1, -1; 0, 1] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]; simp [upperLetter, Matrix.adjugate_fin_two]
    have hl : (lowerLetter⁻¹).1 = !![1, 0; -1, 1] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]; simp [lowerLetter, Matrix.adjugate_fin_two]
    refine Eq.trans ?_ key.symm
    congr 2
    fin_cases j <;> (simp [modularImage, hu, hl]; simp [upperLetter, lowerLetter])
  | mul g₁ g₂ h₁ h₂ =>
    intro a b h
    simp only [map_mul, AlgEquiv.mul_apply]
    rw [h₁, h₂]
    congr 3
    all_goals
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        mul_zpow, ← zpow_mul, zpow_add]
      ac_rfl

/-- A scaling that is the identity has both factors `1`. -/
theorem eq_one_of_scaleHom_eq_id {a b : Kˣ}
    (h : (scaleHom a b : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) = AlgHom.id K _) :
    a = 1 ∧ b = 1 := by
  obtain ⟨hx, hp, -⟩ := scaleHom_apply (n := n) (q := q) (e := e) (v := v) a b
  obtain ⟨hX, hP, -⟩ := polynomialRep_units n q e v
  have key : ∀ (c : Kˣ) (w : (ScaledAlgebra n q e v)ˣ) (f : Laurent K n),
      scalar _ c * w = w →
      ((c : K) • (Units.map (scaledRep n q e v : ScaledAlgebra n q e v →*
        Module.End K (Laurent K n)) w).val f) =
        (Units.map (scaledRep n q e v : ScaledAlgebra n q e v →*
          Module.End K (Laurent K n)) w).val f := fun c w f hw => by
    conv_rhs => rw [← hw, map_mul, map_scalar, Units.val_mul, Module.End.mul_apply]
    rfl
  have hone : ∀ (c : Kˣ) (f : Laurent K n), f ≠ 0 → (c : K) • f = f → c = 1 := fun c f hf hc =>
    Units.ext (sub_eq_zero.1 ((smul_eq_zero.1
      (show ((c : K) - 1) • f = 0 by rw [sub_smul, one_smul, hc, sub_self])).resolve_right hf))
  rw [h] at hx hp
  refine ⟨hone a (mon (eps 0)) (AddMonoidAlgebra.single_ne_zero.2 one_ne_zero) ?_,
    hone b 1 one_ne_zero ?_⟩
  · have := key a xUnit 1 hx.symm
    rw [hX, monUnit_apply, mul_one] at this
    exact this
  · have := key b piUnit 1 hp.symm
    rw [hP, shiftUnit_apply, map_one] at this
    exact this

/-- **The kernel of the action**: a word that acts trivially has the identity matrix, as soon as
the field has a unit of infinite order. -/
theorem modularImage_eq_one_of_scalarTauWord_eq_one {c : Kˣ} {g : FreeGroup (Fin 2)}
    (hg : scalarTauWord n q e v c g = 1) {r : Kˣ} (hr : ∀ m : ℤ, r ^ m = 1 → m = 0) :
    modularImage g = 1 := by
  have key : ∀ a b : Kˣ, (scaleHom
      (a ^ (modularImage g).1 0 0 * b ^ (modularImage g).1 1 0)
      (a ^ (modularImage g).1 0 1 * b ^ (modularImage g).1 1 1) :
        ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) = scaleHom a b := fun a b => by
    refine AlgHom.ext fun h => ?_
    have := scaleHom_comp_scalarTauWord (n := n) (q := q) (e := e) (v := v) c g a b h
    rw [hg] at this
    exact this.symm
  have inj : ∀ {a b a' b' : Kˣ}, (scaleHom a b : ScaledAlgebra n q e v →ₐ[K] _) = scaleHom a' b' →
      a = a' ∧ b = b' := fun {a b a' b'} h => by
    have hc : (scaleHom (a'⁻¹ * a) (b'⁻¹ * b) : ScaledAlgebra n q e v →ₐ[K] _) =
        AlgHom.id K _ := by
      refine hom_ext_units ?_ ?_ fun i => ?_
      · have hx := congrArg (fun f : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v =>
          Units.map (f : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) xUnit) h
        simp only [(scaleHom_apply _ _).1] at hx
        rw [(scaleHom_apply _ _).1, scalar_mul, mul_assoc, hx, ← mul_assoc, ← scalar_mul,
          inv_mul_cancel]
        simp only [scalar, map_one, one_mul]
        exact Units.ext rfl
      · have hx := congrArg (fun f : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v =>
          Units.map (f : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit) h
        simp only [(scaleHom_apply _ _).2.1] at hx
        rw [(scaleHom_apply _ _).2.1, scalar_mul, mul_assoc, hx, ← mul_assoc, ← scalar_mul,
          inv_mul_cancel]
        simp only [scalar, map_one, one_mul]
        exact Units.ext rfl
      · rw [(scaleHom_apply _ _).2.2]
        exact Units.ext rfl
    obtain ⟨h1, h2⟩ := eq_one_of_scaleHom_eq_id hc
    exact ⟨(inv_mul_eq_one.1 h1).symm, (inv_mul_eq_one.1 h2).symm⟩
  obtain ⟨h00, h01⟩ := inj (key r 1)
  obtain ⟨h10, h11⟩ := inj (key 1 r)
  simp only [one_zpow, mul_one, one_mul] at h00 h01 h10 h11
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  · simpa [sub_eq_zero] using hr ((modularImage g).1 0 0 - 1) (by rw [zpow_sub, h00]; simp)
  · simpa using hr _ h01
  · simpa using hr _ h10
  · simpa [sub_eq_zero] using hr ((modularImage g).1 1 1 - 1) (by rw [zpow_sub, h11]; simp)

end DAHA.TypeA

end
