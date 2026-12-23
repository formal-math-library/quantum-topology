import Canon.AlgebraicGeometry.EtaleCohomology.TraceFormula

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace TraceFormulaSanity

/-- Over a commutative ring the Hattori–Stallings trace of an endomorphism of a finite free
module is the class of its ordinary trace. -/
theorem hattoriStallingsTrace_eq_mk_trace {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (α : M →ₗ[R] M) :
    LinearMap.hattoriStallingsTrace R M α = QuotientAddGroup.mk (LinearMap.trace R M α) := by
  have key : ∀ (n : ℕ) (β : (Fin n → R) →ₗ[R] Fin n → R),
      (Pi.basisFun R (Fin n)).hattoriStallingsTrace β =
        QuotientAddGroup.mk (LinearMap.trace R _ β) := by
    intro n β
    rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin n))]
    simp only [Module.Basis.hattoriStallingsTrace, Matrix.trace, Matrix.diag,
      LinearMap.toMatrix_apply]
  have hfg :=
    (Module.Finite.exists_comp_eq_id_of_projective R M).choose_spec.choose_spec.choose_spec.2.2
  unfold LinearMap.hattoriStallingsTrace
  dsimp only
  rw [key, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hfg, LinearMap.comp_id]

section Complexes

variable (R : Type) [CommRing R]

/-- The complex with `R^{d(r)}` in degree `r` and zero differentials. -/
abbrev diagComplex (d : ℤ → ℕ) : CochainComplex (ModuleCat.{0} R) ℤ where
  X r := ModuleCat.of R (Fin (d r) → R)
  d _ _ := 0

/-- The endomorphism of `diagComplex R d` acting by `c r` in degree `r`. -/
abbrev scalarEnd (d : ℤ → ℕ) (c : ℤ → R) : diagComplex R d ⟶ diagComplex R d where
  f r := ModuleCat.ofHom (c r • LinearMap.id)

/-- One copy of the ring in degree `1`. -/
abbrev dOne : ℤ → ℕ := fun r => if r = 1 then 1 else 0

theorem diagComplex_dOne_isPerfect : (diagComplex R dOne).IsPerfect := by
  have hz : ∀ i : ℤ, i ≠ 1 → IsZero ((diagComplex R dOne).X i) := fun i hi =>
    @ModuleCat.isZero_of_subsingleton R _ _ (by
      change Subsingleton (Fin (dOne i) → R)
      rw [show dOne i = 0 from if_neg hi]
      infer_instance)
  refine ⟨⟨1, 1, ?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact hz i (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hz i (by omega)
  · exact (inferInstance : Module.Finite R (Fin (dOne r) → R))
  · exact (inferInstance : Module.Projective R (Fin (dOne r) → R))

/-- The identity perfect model of a perfect complex. -/
abbrev idModel (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : K.IsPerfect) : K.PerfectModel where
  complex := K
  isPerfect := hK
  hom := 𝟙 K

/-- The lift `φ` of `φ` to the identity model. -/
def idLift (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : K.IsPerfect) (φ : K ⟶ K) :
    (idModel R K hK).Lift φ where
  endo := φ
  homotopy := Homotopy.ofEq (by simp [idModel])

end Complexes

/-- The identity model of `ℤ/9` placed in degree `1`. -/
def idModelDegOne : (diagComplex (ZMod 9) dOne).PerfectModel :=
  idModel _ _ (diagComplex_dOne_isPerfect _)

/-- The lift of multiplication by `2` to `idModelDegOne`. -/
def liftDegOne : idModelDegOne.Lift (scalarEnd (ZMod 9) dOne fun _ => 2) :=
  idLift _ _ _ _

section Shear

variable {R : Type} [CommRing R]

/-- The coordinate `v_m` of `v : Rⁿ` (`0` if `m ≥ n`). -/
def coord {n : ℕ} (m : ℕ) : (Fin n → R) →ₗ[R] R where
  toFun v := ∑ l : Fin n, if (l : ℕ) = m then v l else 0
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  map_smul' c v := by
    simp only [smul_eq_mul, RingHom.id_apply, Finset.mul_sum, Pi.smul_apply]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp

theorem coord_eq_of_val {n : ℕ} {m : ℕ} (k : Fin n) (h : (k : ℕ) = m) (v : Fin n → R) :
    coord m v = v k := by
  change (∑ l : Fin n, if (l : ℕ) = m then v l else 0) = _
  rw [Finset.sum_eq_single k]
  · simp [h]
  · intro l _ hl
    rw [if_neg fun h' => hl (Fin.ext (h'.trans h.symm))]
  · simp

theorem coord_of_le {n : ℕ} (m : ℕ) (hm : n ≤ m) (v : Fin n → R) : coord m v = 0 := by
  change (∑ l : Fin n, if (l : ℕ) = m then v l else 0) = 0
  exact Finset.sum_eq_zero fun l _ => if_neg (by omega)

/-- `f v` placed at coordinate `m` when `P` holds, `0` otherwise. -/
def place {n n' : ℕ} (P : Prop) [Decidable P] (m : ℕ) (f : (Fin n → R) →ₗ[R] R) :
    (Fin n → R) →ₗ[R] (Fin n' → R) :=
  LinearMap.pi fun k => if P ∧ (k : ℕ) = m then f else 0

@[simp] theorem place_apply {n n' : ℕ} (P : Prop) [Decidable P] (m : ℕ)
    (f : (Fin n → R) →ₗ[R] R) (v : Fin n → R) (k : Fin n') :
    place P m f v k = if P ∧ (k : ℕ) = m then f v else 0 := by
  simp only [place, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem place_of_not {n n' : ℕ} (P : Prop) [Decidable P] (m : ℕ) (f : (Fin n → R) →ₗ[R] R)
    (h : ¬P) : place P m f = (0 : (Fin n → R) →ₗ[R] (Fin n' → R)) :=
  LinearMap.ext fun v => funext fun k => by rw [place_apply, if_neg fun h' => h h'.1]; rfl

@[simp] theorem coord_place {n n' : ℕ} (P : Prop) [Decidable P] (m m' : ℕ)
    (f : (Fin n → R) →ₗ[R] R) (v : Fin n → R) :
    coord m (place P m' f v : Fin n' → R) = if P ∧ m = m' ∧ m < n' then f v else 0 := by
  by_cases hm : m < n'
  · rw [coord_eq_of_val ⟨m, hm⟩ rfl, place_apply]
    simp [hm]
  · rw [coord_of_le m (by omega)]
    simp [hm]

variable (R)

/-- Ranks of the target: `R` in degree `0`, `R²` in degree `1`. -/
abbrev dShear : ℤ → ℕ := fun r => if r = 0 then 1 else if r = 1 then 2 else 0

@[simp] theorem dShear_zero : dShear 0 = 1 := rfl

@[simp] theorem dShear_one : dShear 1 = 2 := rfl

theorem dShear_eq_zero {r : ℤ} (h0 : r ≠ 0) (h1 : r ≠ 1) : dShear r = 0 := by
  simp only [dShear, if_neg h0, if_neg h1]

@[simp] theorem dOne_one : dOne 1 = 1 := rfl

theorem dOne_eq_zero {r : ℤ} (h : r ≠ 1) : dOne r = 0 := if_neg h

/-- `M`: `R → R²`, `x ↦ (x, 0)`, in degrees `0, 1`. -/
abbrev shearTarget : CochainComplex (ModuleCat.{0} R) ℤ where
  X r := ModuleCat.of R (Fin (dShear r) → R)
  d i j := ModuleCat.ofHom (place (i = 0 ∧ j = 1) 0 (coord 0))
  shape i j h := by
    rw [place_of_not _ _ _ (fun h' => h (by simp [h'.1, h'.2])), ModuleCat.ofHom_zero]
  d_comp_d' i j k _ _ := by
    by_cases hj : j = 1
    · rw [place_of_not (j = 0 ∧ k = 1) _ _ (by omega), ModuleCat.ofHom_zero, comp_zero]
    · rw [place_of_not (i = 0 ∧ j = 1) _ _ (by omega), ModuleCat.ofHom_zero, zero_comp]

/-- The inclusion `R[-1] → M` of the second summand in degree `1`. -/
def shearHom : diagComplex R dOne ⟶ shearTarget R where
  f r := ModuleCat.ofHom (place (r = 1) 1 (coord 0))
  comm' i j _ := by
    dsimp only
    rw [zero_comp]
    by_cases hi : i = 1
    · rw [place_of_not (i = 0 ∧ j = 1) _ _ (by omega), ModuleCat.ofHom_zero, comp_zero]
    · rw [place_of_not (i = 1) _ _ hi, ModuleCat.ofHom_zero, zero_comp]

/-- The projection `M → R[-1]` onto the second summand in degree `1`. -/
def shearInv : shearTarget R ⟶ diagComplex R dOne where
  f r := ModuleCat.ofHom (place (r = 1) 0 (coord 1))
  comm' i j _ := by
    dsimp only
    rw [comp_zero]
    by_cases hj : j = 1
    · have h : (place (j = 1) 0 (coord 1) : (Fin (dShear j) → R) →ₗ[R] (Fin (dOne j) → R)) ∘ₗ
          (place (i = 0 ∧ j = 1) 0 (coord 0) : (Fin (dShear i) → R) →ₗ[R] _) = 0 :=
        LinearMap.ext fun v => funext fun k => by simp
      rw [← ModuleCat.ofHom_comp, h, ModuleCat.ofHom_zero]
    · rw [place_of_not (j = 1) _ _ hj, ModuleCat.ofHom_zero, comp_zero]

/-- `inv ≫ hom` is homotopic to `𝟙 M`, through `h : M¹ → M⁰`, `(a, b) ↦ -a`. -/
def shearHomotopy : Homotopy (shearInv R ≫ shearHom R) (𝟙 (shearTarget R)) where
  hom i j := ModuleCat.ofHom (place (i = 1 ∧ j = 0) 0 (-coord 0))
  zero i j h := by
    rw [place_of_not _ _ _ (fun h' => h (by simp [h'.1, h'.2])), ModuleCat.ofHom_zero]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => ?_)
    simp only [shearHom, shearInv, HomologicalComplex.comp_f, HomologicalComplex.id_f,
      ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_id, ModuleCat.hom_ofHom,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply, place_apply,
      coord_place, LinearMap.neg_apply]
    rcases (by omega : i = 0 ∨ i = 1 ∨ (i ≠ 0 ∧ i ≠ 1)) with rfl | rfl | ⟨h0, h1⟩
    · have hk : (k : ℕ) = 0 := by have := k.isLt; simp only [dShear_zero, dShear_one] at this; omega
      simp [hk, coord_eq_of_val k hk]
    · have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
        have := k.isLt; simp only [dShear_zero, dShear_one] at this; omega
      rcases hk with hk | hk <;> simp [hk, coord_eq_of_val k hk]
    · exact absurd k.isLt (by simp [dShear_eq_zero h0 h1])

/-- `R[-1] → M` is a homotopy equivalence. -/
def shearEquiv : HomotopyEquiv (diagComplex R dOne) (shearTarget R) where
  hom := shearHom R
  inv := shearInv R
  homotopyHomInvId := Homotopy.ofEq <| HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => by
      simp only [shearHom, shearInv, HomologicalComplex.comp_f, HomologicalComplex.id_f,
        ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.id_apply, place_apply, coord_place]
      by_cases hi : i = 1
      · subst hi
        have hk : (k : ℕ) = 0 := by have := k.isLt; simp only [dOne_one] at this; omega
        simp [hk, coord_eq_of_val k hk]
      · exact absurd k.isLt (by simp [dOne_eq_zero hi]))
  homotopyInvHomId := shearHomotopy R

/-- `φ`: `2` on `M⁰`, `(a, b) ↦ (2a + b, 2b)` on `M¹`. -/
def shearEnd : shearTarget R ⟶ shearTarget R where
  f r := ModuleCat.ofHom ((2 : R) • LinearMap.id + place (r = 1) 0 (coord 1))
  comm' i j _ := by
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => ?_)
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply,
        Pi.smul_apply, place_apply, coord_place, map_add, map_smul]
      have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
        have := k.isLt; simp only [dShear_zero, dShear_one] at this; omega
      have hv : coord 0 v = v ⟨0, by simp⟩ := coord_eq_of_val (n := dShear 0) ⟨0, by simp⟩ rfl v
      rcases hk with hk | hk <;> simp [hk, hv]
    · dsimp only
      rw [place_of_not (i = 0 ∧ j = 1) _ _ h, ModuleCat.ofHom_zero, zero_comp, comp_zero]

/-- The lift `2` of `φ`, through the homotopy `h : P¹ → M⁰`, `x ↦ -x`. -/
def shearLiftHomotopy : Homotopy (scalarEnd R dOne (fun _ => 2) ≫ shearHom R)
    (shearHom R ≫ shearEnd R) where
  hom i j := ModuleCat.ofHom (place (i = 1 ∧ j = 0) 0 (-coord 0))
  zero i j h := by
    rw [place_of_not _ _ _ (fun h' => h (by simp [h'.1, h'.2])), ModuleCat.ofHom_zero]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => ?_)
    by_cases hi : i = 1
    · subst hi
      have hv : coord 0 v = v ⟨0, by simp⟩ := coord_eq_of_val (n := dOne 1) ⟨0, by simp⟩ rfl v
      have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
        have := k.isLt; simp only [dShear_one] at this; omega
      simp only [shearHom, shearEnd, scalarEnd, HomologicalComplex.comp_f, ModuleCat.hom_comp,
        ModuleCat.hom_add, ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply, Pi.smul_apply, place_apply,
        coord_place, LinearMap.neg_apply, map_smul, map_add]
      rcases hk with hk | hk <;> simp [hk, hv]
    · have hv : v = 0 := funext fun l => absurd l.isLt (by simp [dOne_eq_zero hi])
      rw [hv, map_zero, map_zero]

/-- `H¹(M) = R ≠ 0`: `(0, 1)` is a cocycle but not a coboundary. -/
theorem shearTarget_not_exactAt [Nontrivial R] : ¬ (shearTarget R).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro h
  obtain ⟨x, hx⟩ := h (fun k => if (k : ℕ) = 1 then 1 else 0) (funext fun k =>
    (place_apply _ _ _ _ _).trans (if_neg (by simp)))
  have h1 : (place (0 = 0 ∧ (1 : ℤ) = 1) 0 (coord 0) :
      (Fin (dShear 0) → R) →ₗ[R] (Fin (dShear 1) → R)) x ⟨1, by simp⟩ = 1 :=
    congrFun hx ⟨1, by simp⟩
  have key : ∀ y : Fin (dShear 0) → R, (place (0 = 0 ∧ (1 : ℤ) = 1) 0 (coord 0) :
      (Fin (dShear 0) → R) →ₗ[R] (Fin (dShear 1) → R)) y ⟨1, by simp⟩ = 0 := fun y => by
    rw [place_apply, if_neg (by simp)]
  exact zero_ne_one ((key x).symm.trans h1)

end Shear

/-- On a complex with free terms, `Tr(φ|K) = Σ_r (−1)ʳ c_r d_r` when `φ` is `c_r` on `R^{d_r}`. -/
theorem perfectTrace_scalarEnd {R : Type} [CommRing R] [Nontrivial R] (d : ℤ → ℕ)
    (hK : (diagComplex R d).IsPerfect) (c : ℤ → R) :
    CochainComplex.perfectTrace hK (scalarEnd R d c) =
      ∑ᶠ r : ℤ, (r.negOnePow : ℤ) •
        (QuotientAddGroup.mk (c r * d r) : Ring.CommutatorQuotient R) := by
  unfold CochainComplex.perfectTrace
  refine finsum_congr fun r => ?_
  congr 1
  have : Module.Free R ((diagComplex R d).X r) := inferInstanceAs (Module.Free R (Fin (d r) → R))
  have : Module.Finite R ((diagComplex R d).X r) := (hK.2 r).1
  rw [hattoriStallingsTrace_eq_mk_trace]
  congr 1
  rw [show ((scalarEnd R d c).f r).hom = c r • LinearMap.id from rfl, map_smul,
    LinearMap.trace_id, show Module.finrank R ((diagComplex R d).X r) = d r from
      Module.finrank_fin_fun R, smul_eq_mul]

/-- Multiplication by `2` on `ℤ/9` placed in degree `1` has trace `−2`. -/
theorem perfectTrace_degOne :
    CochainComplex.perfectTrace (diagComplex_dOne_isPerfect (ZMod 9))
        (scalarEnd (ZMod 9) dOne fun _ => 2) = QuotientAddGroup.mk (-2 : ZMod 9) := by
  have : Fact (1 < 9) := ⟨by norm_num⟩
  rw [perfectTrace_scalarEnd, finsum_eq_single _ 1]
  · simp [Int.negOnePow_one, dOne]
  · intro r hr
    simp [dOne, hr]

/-- The perfect model `R[-1] → (R → R²)`, `x ↦ (0, x)`, `d = (id, 0)`: its quasi-isomorphism is
neither the identity nor zero (a homotopy equivalence). -/
def shearModel : (shearTarget (ZMod 9)).PerfectModel where
  complex := diagComplex (ZMod 9) dOne
  isPerfect := diagComplex_dOne_isPerfect _
  hom := shearHom _
  quasiIso := (shearEquiv _).quasiIso_hom

/-- The lift `2` of `φ` (`2` on `M⁰`, `(a, b) ↦ (2a + b, 2b)` on `M¹`) to `shearModel`: `φ` does
not commute with the inclusion, and the homotopy `x ↦ -x`, `P¹ → M⁰`, is non-zero. -/
def shearLift : shearModel.Lift (shearEnd _) where
  endo := scalarEnd (ZMod 9) dOne (fun _ => 2)
  homotopy := shearLiftHomotopy _

/-- The zero map `R[-1] → M` is no quasi-isomorphism (`H¹(M) ≠ 0`): no perfect model of `M`
has zero structure map. -/
theorem perfectModel_shearTarget_hom_ne_zero (p : (shearTarget (ZMod 9)).PerfectModel) :
    p.hom ≠ 0 := by
  have : Fact (1 < 9) := ⟨by norm_num⟩
  intro h
  have := p.quasiIso
  have hiso : IsIso (HomologicalComplex.homologyMap p.hom 1) := inferInstance
  rw [h, HomologicalComplex.homologyMap_zero] at hiso
  apply shearTarget_not_exactAt (ZMod 9)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact IsZero.of_epi_zero (p.complex.homology 1) ((shearTarget (ZMod 9)).homology 1)

/-- A perfect model of an acyclic complex is acyclic. -/
theorem perfectModel_acyclic {R : Type} [Ring R] {M : CochainComplex (ModuleCat.{0} R) ℤ}
    (p : M.PerfectModel) (hM : M.Acyclic) : p.complex.Acyclic := by
  intro i
  have := p.quasiIso
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((hM i).isZero_homology).of_iso (asIso (HomologicalComplex.homologyMap p.hom i))

/-- Over the identity model of a complex with zero differentials, a lift of `φ` is `φ`. -/
theorem lift_endo_eq {R : Type} [CommRing R] (d : ℤ → ℕ) (hK : (diagComplex R d).IsPerfect)
    {φ : diagComplex R d ⟶ diagComplex R d} (L : (idModel R _ hK).Lift φ) : L.endo = φ := by
  apply HomologicalComplex.hom_ext
  intro r
  have h1 : dNext r L.homotopy.hom = 0 := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl)]
    exact zero_comp
  have h2 : prevD r L.homotopy.hom = 0 := by
    rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (r - 1) r from by simp)]
    exact comp_zero
  simpa [h1, h2] using L.homotopy.comm r

/-- Every lift of multiplication by `2` on `ℤ/9` in degree `1` has trace `−2`. -/
theorem lift_trace_degOne (L : idModelDegOne.Lift (scalarEnd (ZMod 9) dOne fun _ => 2)) :
    L.trace = QuotientAddGroup.mk (-2 : ZMod 9) := by
  rw [CochainComplex.PerfectModel.Lift.trace, lift_endo_eq dOne _ L]
  exact perfectTrace_degOne

/-- The lift `2` of `φ` to `shearModel` has trace `−2`. -/
theorem shearLift_trace : shearLift.trace = QuotientAddGroup.mk (-2 : ZMod 9) :=
  perfectTrace_degOne

/-- Over `shearModel`, every lift of `φ` is `2` on `P¹ = ℤ/9`: the homotopy forces it. -/
theorem lift_shear_endo_eq (L : shearModel.Lift (shearEnd _)) :
    L.endo = scalarEnd (ZMod 9) dOne (fun _ => 2) := by
  refine HomologicalComplex.hom_ext _ _ fun r =>
    ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => ?_)
  by_cases hr : r = 1
  · subst hr
    have e := L.homotopy.comm 1
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl)] at e
    have e' := congrArg (fun f : shearModel.complex.X 1 ⟶ (shearTarget (ZMod 9)).X 1 =>
      (ModuleCat.Hom.hom f v : Fin (dShear 1) → ZMod 9) ⟨1, by simp⟩) e
    have hk : k = ⟨0, by simp⟩ := Fin.ext (by
      show (k : ℕ) = 0
      have := k.isLt; simp only [dOne_one] at this; omega)
    subst hk
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply] at e'
    simp only [shearModel, shearHom, shearEnd, ModuleCat.hom_ofHom, place_apply, coord_place,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply,
      Pi.smul_apply] at e'
    erw [place_apply, place_apply] at e'
    simp only [true_and, and_self, Fin.isValue, ↓reduceIte, one_ne_zero, and_false] at e'
    erw [LinearMap.zero_apply, LinearMap.map_zero, coord_eq_of_val ⟨0, by simp⟩ rfl,
      coord_eq_of_val ⟨0, by simp⟩ rfl] at e'
    exact e'.trans (by erw [Pi.zero_apply]; simp only [add_zero, zero_add]; rfl)
  · exact absurd k.isLt (by simp [dOne_eq_zero hr])

/-- Every lift of `φ` to `shearModel` has trace `−2`. -/
theorem lift_trace_shear (L : shearModel.Lift (shearEnd _)) :
    L.trace = QuotientAddGroup.mk (-2 : ZMod 9) := by
  rw [CochainComplex.PerfectModel.Lift.trace, lift_shear_endo_eq L]
  exact perfectTrace_degOne

section Sections

open AlgebraicGeometry

variable {k : Type u} [Field k] {U X : Scheme.{u}} {Λ : Type} [Ring Λ]
  (j : U ⟶ X) (g : X ⟶ Spec (.of k)) [IsOpenImmersion j] [IsCompletion j g]
  [HasSheafify (Scheme.smallEtaleTopology X) (ModuleCat.{u} Λ)]
  [∀ P : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, j.etaleCompose.op.HasLeftKanExtension P]
  {E : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u} Λ)}
  (I : InjectiveResolution ((j.etaleExtensionByZero (ModuleCat.{u} Λ)).obj E))

/-- In degree `n ≥ 0`, `Γ(X, I•)` is the module of global sections `Γ(X, Iⁿ)`. -/
theorem sectionsComplex_X_iso (n : ℕ) :
    Nonempty ((j.compactSupportSectionsComplex g I).X (n : ℤ) ≅
      ((sheafToPresheaf _ _).obj (I.cocomplex.X n)).obj (op (Scheme.Etale.mk (𝟙 X)))) :=
  ⟨(sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj
    (op (Scheme.Etale.mk (𝟙 X)))).mapIso (I.cochainComplexXIso n n rfl)⟩

/-- `Γ(X, I•)` vanishes in negative degrees. -/
theorem sectionsComplex_isZero_neg (i : ℤ) (hi : i < 0) :
    IsZero ((j.compactSupportSectionsComplex g I).X i) :=
  (sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj
    (op (Scheme.Etale.mk (𝟙 X)))).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 i hi)

end Sections

section Adic

/-- Complexes over `ℤ/ℓⁿ` read over `ℤ_ℓ`. -/
local notation "res[" ℓ ", " n "]" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) n))
    (ComplexShape.up ℤ)

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {M : ∀ n : ℕ, CochainComplex (ModuleCat.{0} (ZMod (ℓ ^ (n + 1)))) ℤ}
  {τ : ∀ n : ℕ, (res[ℓ, n + 1 + 1]).obj (M (n + 1)) ⟶ (res[ℓ, n + 1]).obj (M n)}
  (S : CochainComplex.AdicPerfectSystem ℓ M τ)

/-- The transition induces `P^r_{n+1}/ℓ^{n+1} P^r_{n+1} ≅ P^r_n` (Milne's condition). -/
theorem adic_quotient_equiv (n : ℕ) (r : ℤ) :
    Nonempty ((_ ⧸ LinearMap.range ((ℓ : ℤ_[ℓ]) ^ (n + 1) •
      (LinearMap.id : ((res[ℓ, n + 1 + 1]).obj (S.model (n + 1)).complex).X r →ₗ[ℤ_[ℓ]] _)))
        ≃ₗ[ℤ_[ℓ]] ((res[ℓ, n + 1]).obj (S.model n).complex).X r) :=
  ⟨(Submodule.quotEquivOfEq _ _ (S.ker_eq n r).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (S.surjective n r))⟩

/-- The two-step transitions `P_{n+2} → P_n` are surjective in each degree. -/
theorem adic_transition_comp_surjective (n : ℕ) (r : ℤ) :
    Function.Surjective ((S.transition (n + 1) ≫ S.transition n).f r).hom := by
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (S.surjective n r).comp (S.surjective (n + 1) r)

/-- If every `P_n` is zero, so is `P•(U, ℤ_ℓ)`. -/
theorem adic_limit_isZero (h : ∀ n, IsZero (S.model n).complex) : IsZero S.limit := by
  unfold CochainComplex.AdicPerfectSystem.limit
  rw [IsZero.iff_id_eq_zero]
  exact limit.hom_ext fun n => ((res[ℓ, n.unop + 1]).map_isZero (h n.unop)).eq_of_tgt _ _

end Adic

section AdicPoint

/-- Complexes over `ℤ/ℓⁿ` read over `ℤ_ℓ`. -/
local notation "res[" ℓ ", " n "]" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) n))
    (ComplexShape.up ℤ)

/-- One copy of the ring in degree `0`. -/
abbrev dZeroPt : ℤ → ℕ := fun r => if r = 0 then 1 else 0

theorem diagComplex_dZeroPt_isPerfect (R : Type) [CommRing R] :
    (diagComplex R dZeroPt).IsPerfect := by
  have hz : ∀ i : ℤ, i ≠ 0 → IsZero ((diagComplex R dZeroPt).X i) := fun i hi =>
    @ModuleCat.isZero_of_subsingleton R _ _ (by
      change Subsingleton (Fin (dZeroPt i) → R)
      rw [show dZeroPt i = 0 from if_neg hi]
      infer_instance)
  refine ⟨⟨0, 0, ?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact hz i (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hz i (by omega)
  · exact (inferInstance : Module.Finite R (Fin (dZeroPt r) → R))
  · exact (inferInstance : Module.Projective R (Fin (dZeroPt r) → R))

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Reduction `ℤ/ℓ^{n+2} → ℤ/ℓ^{n+1}`. -/
abbrev ptRed (n : ℕ) : ZMod (ℓ ^ (n + 1 + 1)) →+* ZMod (ℓ ^ (n + 1)) :=
  ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ _)) _

theorem ptRed_toZModPow (n : ℕ) (x : ℤ_[ℓ]) :
    ptRed ℓ n (PadicInt.toZModPow (n + 1 + 1) x) = PadicInt.toZModPow (n + 1) x :=
  RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (n + 1) (n + 1 + 1) (Nat.le_succ _)) x

theorem ptRed_eq_zero_iff (n : ℕ) (x : ZMod (ℓ ^ (n + 1 + 1))) :
    ptRed ℓ n x = 0 ↔ ∃ y, (ℓ : ZMod (ℓ ^ (n + 1 + 1))) ^ (n + 1) * y = x := by
  constructor
  · intro h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, by rw [← ZMod.natCast_zmod_val x, hq]; push_cast; ring⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- The complex `ℤ/ℓ^{n+1}` in degree `0`. -/
abbrev ptComplex (n : ℕ) : CochainComplex (ModuleCat.{0} (ZMod (ℓ ^ (n + 1)))) ℤ :=
  diagComplex _ dZeroPt

/-- Reduction `(ℤ/ℓ^{n+2})^k → (ℤ/ℓ^{n+1})^k`, a `ℤ_ℓ`-linear map. -/
def ptRedLin (n k : ℕ) :
    (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1 + 1))).obj
        (ModuleCat.of _ (Fin k → ZMod (ℓ ^ (n + 1 + 1)))) →ₗ[ℤ_[ℓ]]
      (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1))).obj
        (ModuleCat.of _ (Fin k → ZMod (ℓ ^ (n + 1)))) where
  toFun v := fun i => ptRed ℓ n ((show Fin k → ZMod (ℓ ^ (n + 1 + 1)) from v) i)
  map_add' v w := funext fun i => map_add (ptRed ℓ n) (v i) (w i)
  map_smul' c v := funext fun i => by
    change ptRed ℓ n (PadicInt.toZModPow (n + 1 + 1) c * v i) =
      PadicInt.toZModPow (n + 1) c * ptRed ℓ n (v i)
    rw [map_mul, ptRed_toZModPow]

/-- Degreewise reduction `P_{n+1} → P_n` of the complexes read over `ℤ_ℓ`. -/
def ptRedHom (n : ℕ) :
    (res[ℓ, n + 1 + 1]).obj (ptComplex ℓ (n + 1)) ⟶ (res[ℓ, n + 1]).obj (ptComplex ℓ n) where
  f r := ConcreteCategory.ofHom (C := ModuleCat ℤ_[ℓ])
    (X := ((res[ℓ, n + 1 + 1]).obj (ptComplex ℓ (n + 1))).X r)
    (Y := ((res[ℓ, n + 1]).obj (ptComplex ℓ n)).X r) (ptRedLin ℓ n (dZeroPt r))
  comm' _ _ _ := by
    simp only [Functor.mapHomologicalComplex_obj_d, Functor.map_zero]
    exact comp_zero.trans zero_comp.symm

/-- An `ℓ`-adic integer is determined by its reductions modulo `ℓ^{n+1}`. -/
theorem padicInt_ext_succ {ℓ : ℕ} [Fact ℓ.Prime] {y z : ℤ_[ℓ]}
    (h : ∀ n, PadicInt.toZModPow (n + 1) y = PadicInt.toZModPow (n + 1) z) : y = z :=
  PadicInt.ext_of_toZModPow.mp fun n => by
    cases n with
    | zero => exact Subsingleton.elim (α := ZMod 1) _ _
    | succ n => exact h n

/-- The `ℓ`-adic system of perfect models of a point, `ℤ/ℓ^{n+1}` in degree `0` with reduction as
transitions and as `τ_n` (the construction of the witness `adicPointSystem`, which imports this
file and so cannot be cited here). -/
def ptSystem : CochainComplex.AdicPerfectSystem ℓ (ptComplex ℓ) (ptRedHom ℓ) where
  model _ := idModel _ _ (diagComplex_dZeroPt_isPerfect _)
  transition := ptRedHom ℓ
  surjective n r v :=
    ⟨fun i => (ZMod.ringHom_surjective (ptRed ℓ n) (v i)).choose,
      funext fun i => (ZMod.ringHom_surjective (ptRed ℓ n) (v i)).choose_spec⟩
  ker_eq n r := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change (fun i => ptRed ℓ n (v i)) = 0 ↔ _
    rw [funext_iff]
    simp only [Pi.zero_apply, ptRed_eq_zero_iff]
    constructor
    · intro h
      choose y hy using h
      exact ⟨y, funext fun i => by
        change PadicInt.toZModPow (n + 1 + 1) ((ℓ : ℤ_[ℓ]) ^ (n + 1)) * y i = v i
        rw [map_pow, map_natCast, hy]⟩
    · rintro ⟨y, rfl⟩ i
      refine ⟨y i, ?_⟩
      change _ = PadicInt.toZModPow (n + 1 + 1) ((ℓ : ℤ_[ℓ]) ^ (n + 1)) * y i
      rw [map_pow, map_natCast]
  compat _ := Homotopy.ofEq (by simp [idModel])

/-- The degree-`0` diagram of `ptSystem`. -/
abbrev ptDiagram : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ] :=
  Functor.ofOpSequence (X := fun n => (res[ℓ, n + 1]).obj ((ptSystem ℓ).model n).complex)
    (ptSystem ℓ).transition ⋙ HomologicalComplex.eval _ _ 0

/-- `ℤ_ℓ → ℤ/ℓ^{n+1}`, into the degree-`0` term of `P_n`. -/
def ptProj (n : ℕ) : ModuleCat.of ℤ_[ℓ] ℤ_[ℓ] ⟶ (ptDiagram ℓ).obj (op n) :=
  ConcreteCategory.ofHom (C := ModuleCat ℤ_[ℓ]) (X := ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])
    (Y := (ptDiagram ℓ).obj (op n))
    { toFun x := fun _ => PadicInt.toZModPow (n + 1) x
      map_add' x y := funext fun _ => map_add _ x y
      map_smul' c x := funext fun _ => map_mul _ c x }

theorem ptDiagram_map_succ (n : ℕ) (v : (ptDiagram ℓ).obj (op (n + 1))) (k : Fin 1) :
    ((ptDiagram ℓ).map (homOfLE (n.le_add_right 1)).op).hom v k =
      ptRed ℓ n ((show Fin 1 → ZMod (ℓ ^ (n + 1 + 1)) from v) k) := by
  simp only [ptDiagram, Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- The cone `ℤ_ℓ → (ℤ/ℓ^{n+1})_n`. -/
def ptCone : Cone (ptDiagram ℓ) where
  pt := ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]
  π := NatTrans.ofOpSequence (fun n => ptProj ℓ n) fun n => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => ?_)
    simp only [Functor.const_obj_map, Category.id_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    rw [ptDiagram_map_succ]
    exact (ptRed_toZModPow ℓ n x).symm

variable {ℓ}

/-- The level-`n` component `a_n(x) ∈ ℤ/ℓ^{n+1}` of a point of a cone. -/
def coneComp (s : Cone (ptDiagram ℓ)) (n : ℕ) (x : s.pt) : ZMod (ℓ ^ (n + 1)) :=
  (show Fin 1 → ZMod (ℓ ^ (n + 1)) from (s.π.app (op n)).hom x) 0

theorem coneComp_succ (s : Cone (ptDiagram ℓ)) (n : ℕ) (x : s.pt) :
    coneComp s n x = ptRed ℓ n (coneComp s (n + 1) x) := by
  have h := congrArg (fun f => (show Fin 1 → ZMod (ℓ ^ (n + 1)) from f.hom x) 0)
    (s.w (homOfLE (n.le_add_right 1)).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [ptDiagram_map_succ] at h
  exact h.symm

theorem coneComp_add (s : Cone (ptDiagram ℓ)) (n : ℕ) (x y : s.pt) :
    coneComp s n (x + y) = coneComp s n x + coneComp s n y := by
  unfold coneComp
  rw [map_add]
  rfl

theorem coneComp_smul (s : Cone (ptDiagram ℓ)) (n : ℕ) (c : ℤ_[ℓ]) (x : s.pt) :
    coneComp s n (c • x) = PadicInt.toZModPow (n + 1) c * coneComp s n x := by
  unfold coneComp
  rw [map_smul]
  rfl

/-- The integers `0, a_0(x), a_1(x), …` (`a_n(x) ∈ ℤ/ℓ^{n+1}` by its representative). -/
def coneSeq (s : Cone (ptDiagram ℓ)) (x : s.pt) : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((coneComp s n x).val : ℤ)

theorem coneSeq_dvd (s : Cone (ptDiagram ℓ)) (x : s.pt) (i : ℕ) :
    (ℓ : ℤ) ^ i ∣ coneSeq s x (i + 1) - coneSeq s x i := by
  cases i with
  | zero => simp
  | succ j =>
    simp only [coneSeq]
    rw [coneComp_succ s j x, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have := (Int.mod_modEq ((coneComp s (j + 1) x).val : ℤ) ((ℓ ^ (j + 1) : ℕ) : ℤ)).dvd
    push_cast at this ⊢
    exact this

/-- The `ℓ`-adic integer with reductions `a_n(x)`. -/
def coneLift (s : Cone (ptDiagram ℓ)) (x : s.pt) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (coneSeq s x) ℓ (coneSeq_dvd s x))

theorem toZModPow_coneLift (s : Cone (ptDiagram ℓ)) (x : s.pt) (n : ℕ) :
    PadicInt.toZModPow (n + 1) (coneLift s x) = coneComp s n x := by
  rw [coneLift, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (coneSeq_dvd s x)]
  simp [coneSeq]

variable (ℓ)

/-- `ℤ_ℓ` is the limit of the `ℤ/ℓ^{n+1}` along reduction. -/
def ptConeIsLimit : IsLimit (ptCone ℓ) where
  lift s := ConcreteCategory.ofHom (C := ModuleCat ℤ_[ℓ]) (X := s.pt)
    (Y := ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])
    { toFun := coneLift s
      map_add' x y := padicInt_ext_succ fun n => by
        rw [map_add, toZModPow_coneLift, toZModPow_coneLift, toZModPow_coneLift, coneComp_add]
      map_smul' c x := padicInt_ext_succ fun n => by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, toZModPow_coneLift, toZModPow_coneLift,
          coneComp_smul] }
  fac s j := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => ?_)
    have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      show (k : ℕ) = 0
      have : (k : ℕ) < 1 := k.isLt
      omega)
    subst hk
    exact toZModPow_coneLift s x j.unop
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => padicInt_ext_succ fun n => ?_)
    refine (congrArg (fun f => (show Fin 1 → ZMod (ℓ ^ (n + 1)) from f.hom x) 0)
      (hm (op n))).trans ?_
    exact (toZModPow_coneLift s x n).symm

/-- `P•(Spec k̄, ℤ_3) = lim_n ℤ/3^{n+1}` is `ℤ_3` in degree `0` (Milne's `P•(Spec k̄, ℤ_ℓ)`). -/
theorem adic_limit_X_zero :
    Nonempty (((ptSystem 3).limit).X 0 ≃ₗ[ℤ_[3]] ℤ_[3]) :=
  ⟨(preservesLimitIso (HomologicalComplex.eval _ _ 0) _ ≪≫
    (limit.isLimit _).conePointUniqueUpToIso (ptConeIsLimit 3)).toLinearEquiv⟩

/-- `S.limit` is Mathlib's `Limits.limit` of the system along its transitions. -/
theorem adic_limit_eq_limit : (ptSystem 3).limit = Limits.limit (Functor.ofOpSequence
    (X := fun n => (res[3, n + 1]).obj ((ptSystem 3).model n).complex) (ptSystem 3).transition) :=
  rfl

end AdicPoint

section Frobenius

open AlgebraicGeometry

variable {U V : Scheme.{u}}

/-- For the trivial covering `𝟙 : U → U` the only lift of `F` is `F`. -/
theorem frobeniusLifts_id (F : U ⟶ U) : frobeniusLifts (𝟙 U) F = {F} := by
  ext α
  simp [frobeniusLifts]

/-- `G¹` is stable under conjugation `α ↦ g⁻¹ α g` by `G = Aut_U(V)`. -/
theorem frobeniusLifts_conj {σ : V ⟶ U} {F : U ⟶ U} {α : V ⟶ V}
    (hα : α ∈ frobeniusLifts σ F) (g : Over.mk σ ≅ Over.mk σ) :
    g.inv.left ≫ α ≫ g.hom.left ∈ frobeniusLifts σ F := by
  have hg : g.hom.left ≫ σ = σ := Over.w g.hom
  have hg' : g.inv.left ≫ σ = σ := Over.w g.inv
  have hα' : α ≫ σ = σ ≫ F := hα
  show (g.inv.left ≫ α ≫ g.hom.left) ≫ σ = σ ≫ F
  rw [Category.assoc, Category.assoc, hg, hα', reassoc_of% hg']

/-- For `G` acting trivially, every `g ∈ G` centralizes `α`, so `z(α) = |G|`, whatever `Aut_U(V)`
is. -/
theorem frobeniusLiftCentralizerCard_trivial {G : Type*} [Group G] (σ : V ⟶ U) (α : V ⟶ V) :
    frobeniusLiftCentralizerCard σ (1 : G →* Aut (Over.mk σ)) α = Nat.card G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm)

/-- `z(α)` is counted in the given group `G`, not in `Aut_U(V)`: for `G = ℤ/2` acting trivially on
the trivial covering, `z(F) = 2`, while `Aut_U(U)` is trivial. -/
theorem frobeniusLiftCentralizerCard_id (F : U ⟶ U) :
    frobeniusLiftCentralizerCard (𝟙 U) (1 : Multiplicative (ZMod 2) →* Aut (Over.mk (𝟙 U))) F =
      2 := by
  rw [frobeniusLiftCentralizerCard_trivial, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card]

/-- `z(α) = |G|` exactly when `α` commutes with every element of `G`. -/
theorem frobeniusLiftCentralizerCard_eq_card_iff {G : Type*} [Group G] [Finite G] {σ : V ⟶ U}
    (ρ : G →* Aut (Over.mk σ)) (α : V ⟶ V) :
    frobeniusLiftCentralizerCard σ ρ α = Nat.card G ↔
      ∀ g : G, (ρ g).hom.left ≫ α = α ≫ (ρ g).hom.left := by
  constructor
  · intro h g
    by_contra hg
    exact (Finite.card_subtype_lt (p := fun g : G =>
      (ρ g).hom.left ≫ α = α ≫ (ρ g).hom.left) hg).ne h
  · intro h
    exact Nat.card_congr (Equiv.subtypeUnivEquiv h)

end Frobenius

end TraceFormulaSanity

