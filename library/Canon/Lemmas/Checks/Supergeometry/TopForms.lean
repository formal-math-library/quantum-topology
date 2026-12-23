/-
The twist of degree -1 on finite collections of odd lines.
-/
import Canon.Lemmas.Checks.Supergeometry.PointFamilies
import Canon.Supergeometry.EuclideanFieldTheory
import Canon.Supergeometry.EuclideanLine.Twist.Spinor

/-!
# The twist of degree `-1` over the ordinary point

A bordism over the ordinary point is a finite collection of odd lines.  The odd functions on it
have the coordinates of the lines as a basis, and a section of the twist `T^{-1}` is an alternating
form of top degree on them: its coefficient in a frame times the determinant in the coordinates.

## Main results

* `Checks.exists_equiv_topForms`: the twist `T^{-1}` over the point.
-/

open TopologicalSpace Set CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (ThetaPair OddIsometry)

/-- The pullback of odd functions. -/
def Hom.onOdd {M N : Supermanifold.{u}} (f : Hom M N) : N.oddFunctions ⊤ →ₗ[ℝ] M.oddFunctions ⊤ :=
  f.onGlobal.toAlgHom.toLinearMap.restrict fun a h =>
    (f.onGlobal.map_parity a).symm.trans ((congrArg f.onGlobal.toAlgHom h).trans (map_neg _ a))

theorem Hom.onOdd_comp {L M N : Supermanifold.{u}} (g : Hom M N) (f : Hom L M) :
    (g.comp f).onOdd = f.onOdd.comp g.onOdd :=
  LinearMap.ext fun _ => Subtype.ext (Hom.onGlobal_comp_apply _ _ _)

theorem Hom.onOdd_id (M : Supermanifold.{u}) : (Hom.id M).onOdd = .id :=
  LinearMap.ext fun _ => Subtype.ext (Hom.onGlobal_id_apply _)

end Supermanifold

namespace Checks

open Supermanifold SuperCommAlgebra EuclideanBordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

theorem coeff_smul {A : SuperCommAlgebra.{u}} (r : ℝ) (x : ThetaPair A) :
    (r • x).coeff = r • x.coeff := by
  simp [Algebra.smul_def]

/-- The odd functions on the odd line over the point are the multiples of the coordinate. -/
def thetaCoeff : (oddLine pointSupermanifold).oddFunctions ⊤ ≃ₗ[ℝ] ℝ where
  toFun x := pointFunctionsEquiv (ThetaPair.coeff x.1)
  map_add' _ _ := map_add pointFunctionsEquiv _ _
  map_smul' r x := (congrArg pointFunctionsEquiv (coeff_smul r x.1)).trans
    (map_smul pointFunctionsEquiv r _)
  invFun r := ⟨ThetaPair.mk 0 (pointFunctionsEquiv.symm r), ThetaPair.ext
    ((map_zero (pointSupermanifold.functions ⊤).parity).trans neg_zero.symm)
    (congrArg Neg.neg (parity_function_point _))⟩
  left_inv x := Subtype.ext <| ThetaPair.ext (pointFunctionsEquiv.injective <|
    (map_zero _).trans (self_eq_neg.1 ((congrArg _ ((parity_function_point _).symm.trans
      (congrArg ThetaPair.const x.2))).trans (map_neg _ _))).symm)
        (pointFunctionsEquiv.symm_apply_apply _)
  right_inv r := pointFunctionsEquiv.apply_symm_apply r

theorem bijective_onOdd {B B' : EuclideanBordism I X pointSupermanifold} (h : B ⟶ B') :
    Function.Bijective h.map.onOdd := by
  have e {A A' : EuclideanBordism I X pointSupermanifold} (f : A ⟶ A') (g : A' ⟶ A)
      (hfg : f ≫ g = 𝟙 A) (v) : f.map.onOdd (g.map.onOdd v) = v :=
    congrArg (fun L : _ →ₗ[ℝ] _ => L v) ((Hom.onOdd_comp g.map f.map).symm.trans
      ((congrArg (fun k : A ⟶ A => k.map.onOdd) hfg).trans (Hom.onOdd_id _)))
  exact Function.bijective_iff_has_inverse.2 ⟨(inv h).map.onOdd,
    e (inv h) h (IsIso.inv_hom_id h), e h (inv h) (IsIso.hom_inv_id h)⟩

/-- The odd functions on a union of odd lines are given by their restrictions to the lines. -/
theorem bijective_copies {k : ℕ} (P : Fin k → OddPath I X pointSupermanifold) :
    Function.Bijective fun (v : (copies P).total.oddFunctions ⊤) i =>
      (copiesIncl P i).map.onOdd v := by
  have h (v : (copies P).total.oddFunctions ⊤) (i) : ((copiesIncl P i).map.onOdd v).1 = v.1 i :=
    (oddLine pointSupermanifold).restrict_refl _ _
  refine ⟨fun v w e => Subtype.ext (funext fun i => ?_), fun w => ?_⟩
  · exact (h v i).symm.trans ((congrArg Subtype.val (congrFun e i)).trans (h w i))
  · exact ⟨⟨fun i => (w i).1, funext fun i => (w i).2⟩, funext fun i => Subtype.ext (h _ i)⟩

variable {B B' : EuclideanBordism I X pointSupermanifold} {k : ℕ}

/-- The coefficients of the coordinates of a frame in an odd function. -/
def coords (φ : B.Frame pointSupermanifold k) : B.total.oddFunctions ⊤ →ₗ[ℝ] Fin k → ℝ :=
  .pi fun i => thetaCoeff.toLinearMap.comp (φ.map i).map.onOdd

theorem bijective_coords (φ : B.Frame pointSupermanifold k) : Function.Bijective (coords φ) := by
  obtain ⟨⟨b, m⟩, u⟩ := φ
  obtain rfl : b = .id _ := (eq_toPoint _).trans (eq_toPoint _).symm
  let φ : B.Frame pointSupermanifold k := ⟨⟨.id _, m⟩, u⟩
  let h : copies (B.path φ) ⟶ B := ofFrame φ fun _ => rfl
  have e (v) : coords φ v =
      Pi.map (fun _ => thetaCoeff) fun i => (copiesIncl (B.path φ) i).map.onOdd (h.map.onOdd v) :=
    funext fun i => congrArg thetaCoeff (congrArg (fun L : _ →ₗ[ℝ] _ => L v)
      (Hom.onOdd_comp h.map (copiesIncl (B.path φ) i).map))
  exact (funext e : ⇑(coords φ) = _) ▸ (Function.Bijective.piMap fun _ => thetaCoeff.bijective).comp
    ((bijective_copies _).comp (bijective_onOdd h))

/-- Two frames over the point differ by a permutation and isometries of the odd line. -/
theorem exists_isChange (φ φ' : B.Frame pointSupermanifold k) :
    ∃ σ g, OddFamily.Frame.IsChange φ φ' (.id _) σ g := by
  obtain ⟨W, hW, σ, g, h⟩ := φ.exists_change φ' (r := .id _)
    ((eq_toPoint _).trans (eq_toPoint _).symm) basePoint
  obtain ⟨r, hr, -⟩ := (isOpenEmbeddingOn_incl W).existsUnique (.id pointSupermanifold) fun t =>
    ⟨⟨basePoint, hW⟩, Subsingleton.elim _ _⟩
  have h' := h.comp r
  rw [OddFamily.Frame.comp_comp, hr] at h'
  have e : ((Hom.id pointSupermanifold).comp (pointSupermanifold.incl W)).comp r = .id _ := hr
  rw [e] at h'
  exact ⟨σ, _, (eq_toPoint _).trans (eq_toPoint _).symm, fun i =>
    (congrArg (φ'.map i).map.comp (oddLineMap_id _)).symm.trans (h'.2 i)⟩

/-- The basis of the odd functions given by the coordinates of a frame. -/
def basis (φ : B.Frame pointSupermanifold k) : Module.Basis (Fin k) ℝ (B.total.oddFunctions ⊤) :=
  .ofEquivFun (.ofBijective (coords φ) (bijective_coords φ))

/-- The alternating forms of top degree are the multiples of the determinant. -/
theorem bijective_smul_det (φ : B.Frame pointSupermanifold k) :
    Function.Bijective fun r : ℝ => r • (basis φ).det := by
  have h (r : ℝ) : (r • (basis φ).det) (basis φ) = r :=
    (congrArg (r * ·) (basis φ).det_self).trans (mul_one r)
  exact ⟨fun r r' e => (h r).symm.trans ((congrArg (fun f => f (basis φ)) e).trans (h r')),
    fun f => ⟨f (basis φ), (f.eq_smul_basis_det (basis φ)).symm⟩⟩

/-- The coefficient of a section of the twist in a frame, a real number. -/
def coeffAt (n : ℤ) (φ : B.Frame pointSupermanifold k) :
    (B.toOddFamily.twistSheaf n B.isProperMap).sections ⊤ →ₗ[ℝ] ℝ :=
  pointFunctionsEquiv.toLinearMap.comp <| LinearMap.comp
    (⟨⟨fun s => s.coeff φ, fun _ _ => rfl⟩, fun r s => (congrArg (· * s.coeff φ)
      ((φ.base.pullTo le_rfl).toAlgHom.commutes r)).trans (Algebra.smul_def r _).symm⟩ :
        B.TwistSection n →ₗ[ℝ] pointSupermanifold.functions ⊤)
    ((B.toOddFamily.twistEquiv n B.isProperMap ⊤).toLinearMap.restrictScalars ℝ)

/-- The form that belongs to a section of the twist. -/
def toForm (φ : B.Frame pointSupermanifold k) :
    (B.toOddFamily.twistSheaf (-1) B.isProperMap).sections ⊤ →ₗ[ℝ]
      B.total.oddFunctions ⊤ [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (LinearMap.toSpanSingleton ℝ _ (basis φ).det).comp (coeffAt (-1) φ)

/-- An isometry of the odd line over the point multiplies the odd functions by its sign. -/
theorem thetaCoeff_onOdd (g : OddIsometry (pointSupermanifold.functions ⊤))
    (w : (oddLine pointSupermanifold).oddFunctions ⊤) :
    thetaCoeff ((oddLineMap (.id _) g).onOdd w) = pointFunctionsEquiv g.sign * thetaCoeff w := by
  let θ : (oddLine pointSupermanifold).oddFunctions ⊤ := ⟨oddTheta ⊤, oddTheta_mem ⊤⟩
  have h : thetaCoeff θ = 1 := map_one pointFunctionsEquiv
  have hw : w = thetaCoeff w • θ :=
    thetaCoeff.injective (by rw [map_smul, h, smul_eq_mul, mul_one])
  have e : thetaCoeff ((oddLineMap (.id _) g).onOdd θ) = pointFunctionsEquiv g.sign :=
    congrArg (fun x => pointFunctionsEquiv (ThetaPair.coeff x)) (oddLineMap_onGlobal (.id _) g)
  nth_rw 1 [hw]
  rw [map_smul, map_smul, e, smul_eq_mul, mul_comm]

theorem coords_of_isChange {φ φ' : B.Frame pointSupermanifold k} {σ : Equiv.Perm (Fin k)}
    {g : Fin k → OddIsometry (pointSupermanifold.functions ⊤)}
    (h : OddFamily.Frame.IsChange φ φ' (.id _) σ g) (v) (i : Fin k) :
    coords φ' v i = pointFunctionsEquiv (g i).sign * coords φ v (σ i) :=
  (congrArg thetaCoeff (LinearMap.congr_fun ((congrArg Hom.onOdd (h.2 i)).trans
    (Hom.onOdd_comp _ _)) v)).trans (thetaCoeff_onOdd (g i) _)

/-- The sign of a change of frames over the point. -/
theorem pointFunctionsEquiv_twistFactor (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry (pointSupermanifold.functions ⊤)) :
    pointFunctionsEquiv (OddFamily.twistFactor (-1) σ g) =
      (Equiv.Perm.sign σ : ℤ) * ∏ i, pointFunctionsEquiv (g i).sign := by
  simp [OddFamily.twistFactor, map_list_prod, List.map_ofFn, List.prod_ofFn]

theorem det_of_isChange {φ φ' : B.Frame pointSupermanifold k} {σ : Equiv.Perm (Fin k)}
    {g : Fin k → OddIsometry (pointSupermanifold.functions ⊤)}
    (h : OddFamily.Frame.IsChange φ φ' (.id _) σ g) :
    (basis φ').det = pointFunctionsEquiv (OddFamily.twistFactor (-1) σ g) • (basis φ).det := by
  refine AlternatingMap.ext fun v => ?_
  have e : (basis φ').toMatrix v = Matrix.of fun i j =>
      pointFunctionsEquiv (g i).sign * (((basis φ).toMatrix v).submatrix σ id) i j :=
    Matrix.ext fun i j => coords_of_isChange h (v j) i
  refine (congrArg Matrix.det e).trans ((Matrix.det_mul_column _ _).trans ?_)
  rw [Matrix.det_permute, pointFunctionsEquiv_twistFactor, ← mul_assoc, mul_comm (∏ _, _)]
  rfl

theorem coeffAt_of_isChange (n : ℤ) {φ φ' : B.Frame pointSupermanifold k} {σ : Equiv.Perm (Fin k)}
    {g : Fin k → OddIsometry (pointSupermanifold.functions ⊤)}
    (h : OddFamily.Frame.IsChange φ φ' (.id _) σ g) (x) :
    coeffAt n φ' x = pointFunctionsEquiv (OddFamily.twistFactor n σ g) * coeffAt n φ x := by
  refine (congrArg pointFunctionsEquiv
    ((B.toOddFamily.twistEquiv n B.isProperMap ⊤ x).coeff_of_isChange h)).trans ?_
  rw [map_mul, Hom.onGlobal_id_apply]
  rfl

theorem toForm_eq (φ φ' : B.Frame pointSupermanifold k) : toForm φ = toForm φ' := by
  obtain ⟨σ, g, h⟩ := exists_isChange φ φ'
  generalize hc : pointFunctionsEquiv (OddFamily.twistFactor (-1) σ g) = c
  have hc' : c * c = 1 := by
    rw [← hc, pointFunctionsEquiv_twistFactor, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
      ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    exact Finset.prod_eq_one fun i _ => by rw [← map_mul, (g i).sign_mul_sign, map_one]
  refine LinearMap.ext fun x => Eq.symm ?_
  calc coeffAt (-1) φ' x • (basis φ').det = (c * coeffAt (-1) φ x) • c • (basis φ).det :=
        congrArg₂ (· • ·) (hc ▸ coeffAt_of_isChange _ h x) (hc ▸ det_of_isChange h)
    _ = coeffAt (-1) φ x • (basis φ).det := by rw [smul_smul, mul_right_comm, hc', one_mul]

theorem bijective_toForm (φ : B.Frame pointSupermanifold k) : Function.Bijective (toForm φ) :=
  (bijective_smul_det φ).comp <| pointFunctionsEquiv.bijective.comp <|
    (OddFamily.TwistSection.bijective_coeff (-1) φ ((eq_toPoint _).trans (eq_toPoint _).symm)).comp
      (B.toOddFamily.twistEquiv (-1) B.isProperMap ⊤).bijective

/-- The image of a frame under an isometry. -/
def image (h : B ⟶ B') (φ : B.Frame pointSupermanifold k) : B'.Frame pointSupermanifold k :=
  OddFamily.Isometry.IsFibrewise.frame h.existsUnique φ

theorem det_compLinearMap (h : B ⟶ B') (φ : B.Frame pointSupermanifold k) :
    (basis φ).det.compLinearMap h.map.onOdd = (basis (image h φ)).det :=
  AlternatingMap.ext fun v => congrArg Matrix.det <| Matrix.ext fun i j => Eq.symm <|
    congrArg thetaCoeff (LinearMap.congr_fun (Hom.onOdd_comp h.map (φ.map i).map) (v j))

theorem coeffAt_map (n : ℤ) (h : B ⟶ B') (φ : B.Frame pointSupermanifold k) (x) :
    coeffAt n φ (((twist.power n).map h).app ⊤ x) = coeffAt n (image h φ) x :=
  congrArg (fun s => pointFunctionsEquiv (OddFamily.TwistSection.coeff s φ le_rfl))
    (OddFamily.twistEquiv_twistMap' B.isProperMap B'.isProperMap h.existsUnique x)

theorem toForm_map (h : B ⟶ B') (φ : B.Frame pointSupermanifold k)
    (φ' : B'.Frame pointSupermanifold k) (x) :
    (toForm φ (((twist.power (-1)).map h).app ⊤ x)).compLinearMap h.map.onOdd = toForm φ' x := by
  refine Eq.trans ?_ (LinearMap.congr_fun (toForm_eq (image h φ) φ') x)
  exact congrArg₂ (· • ·) (coeffAt_map (-1) h φ x) (det_compLinearMap h φ)

/-- **The twist `T^{-1}` over the ordinary point.**  Its sections on a bordism are the alternating
forms of top degree on the odd functions on the bordism, naturally in isometries. -/
theorem exists_equiv_topForms (I : ModelWithCorners ℝ E H) (X : Type) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (k : ℕ) :
    ∃ e : ∀ B : EuclideanBordism I X pointSupermanifold,
        Module.finrank ℝ (B.total.oddFunctions ⊤) = k →
          (((twist.power (-1)).obj B).sections ⊤ ≃ₗ[ℝ] B.total.oddFunctions ⊤ [⋀^Fin k]→ₗ[ℝ] ℝ),
      ∀ {B B' : EuclideanBordism I X pointSupermanifold} (h : B ⟶ B') hB hB' x,
        (e B hB (((twist.power (-1)).map h).app ⊤ x)).compLinearMap h.map.onOdd = e B' hB' x := by
  have hφ (B : EuclideanBordism I X pointSupermanifold)
      (hB : Module.finrank ℝ (B.total.oddFunctions ⊤) = k) :
      Nonempty (B.Frame pointSupermanifold k) := by
    obtain ⟨m, φ, -⟩ := exists_frame_point B
    obtain rfl : m = k := by
      rw [← hB, Module.finrank_eq_card_basis (basis φ), Fintype.card_fin]
    exact ⟨φ⟩
  exact ⟨fun B hB => .ofBijective (toForm (hφ B hB).some) (bijective_toForm _),
    fun h hB hB' x => toForm_map h _ _ x⟩

end Checks

end
