import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LubinTateCurves

/-!
# The ramified Witt vectors as curves of the Lubin–Tate formal `A`-module

Let `A` be a discrete valuation ring with finite residue field of `q` elements, and let `F` be the
Lubin–Tate formal `A`-module. For every `A`-algebra `B` the ramified Witt vectors `W(B)` are the
`q`-typical curves of `F` over `B`: the map `E` that carries a Witt vector to the curve with the
same coordinates is `A`-linear and injective, its image consists of the `q`-typical curves, and it
carries the Frobenius to the operator `f_π`.
-/

noncomputable section

universe u

open MvPowerSeries IsLocalRing CategoryTheory

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule RamifiedWitt

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Curves with the same image under a logarithm are equal. -/
theorem curve_ext_of_isLogarithm {A B L : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing L] [Algebra A L] [Algebra B L] {m : ℕ} {G : InfiniteDimFormalAModule A B (Fin m)}
    {g : Fin m → MvPowerSeries (Fin m) L} (hinj : Function.Injective (algebraMap B L))
    (hg : G.IsLogarithm g) {γ δ : G.Curve B}
    (h : ∀ i, (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (γ.toFun j)) =
      (g i).subst fun j ↦ PowerSeries.map (algebraMap B L) (δ.toFun j)) : γ = δ :=
  InfiniteDimFormalAModule.Curve.ext (eq_of_map_subst_eq (fun i n hn ↦ hg.2.1 i n hn) hinj
    γ.constantCoeff_toFun δ.constantCoeff_toFun h)

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K] {π : A} {q : ℕ}
  (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)

/-- The Lubin–Tate formal `A`-module over `B` is the image of that over `B'`. -/
theorem isLogPresentation_lubinTateModule {B B' L : Type*} [CommRing B] [Algebra A B] [CommRing B']
    [Algebra A B'] [CommRing L] [Algebra A L] [Algebra B' L] [Algebra K L] [IsScalarTower A B' L]
    [IsScalarTower A K L] (hinj : Function.Injective (algebraMap B' L)) (φ : B' →ₐ[A] B) :
    (lubinTateModule K hπ hcard hq B).toInfiniteDimFormalAModule.IsLogPresentation K (B := B)
      (lubinTateModule K hπ hcard hq B').toInfiniteDimFormalAModule (lubinTateLogMap K π q L)
        (φ : B' →+* B) := by
  have h {σ : Type} (f : MvPowerSeries σ A) :
      MvPowerSeries.map (φ : B' →+* B) (MvPowerSeries.map (algebraMap A B') f) =
        MvPowerSeries.map (algebraMap A B) f := MvPowerSeries.ext fun n ↦ by
    rw [coeff_map, coeff_map, coeff_map]
    exact φ.commutes _
  exact ⟨hinj, IsScalarTower.algebraMap_apply A K L,
    fun a ↦ (IsScalarTower.algebraMap_apply A B' L a).symm,
    isLogarithm_lubinTateModule K hπ hcard hq, fun _ ↦ h _, fun _ _ ↦ h _⟩

variable (W : RamifiedWittVectorFunctor.{u, u} A π q) (B : CommAlgCat.{u} A)

/-- The curve with the coordinates of a Witt vector. -/
def wittPoint (x : W.toFunctor.obj B) :
    (lubinTateModule K hπ hcard hq B).toInfiniteDimFormalAModule.Curve B where
  toFun _ := wittCurve K hπ hcard hq (W.coord B x)
  constantCoeff_toFun _ := constantCoeff_wittCurve K hπ hcard hq _
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_wittCurve K hπ hcard hq _

/-- The map `E` is natural. -/
theorem map_wittPoint {B B' : CommAlgCat.{u} A} (f : B' ⟶ B) (x : W.toFunctor.obj B') (i : Fin 1) :
    PowerSeries.map (f.hom : B' →+* B) ((wittPoint K hπ hcard hq W B' x).toFun i) =
      (wittPoint K hπ hcard hq W B ((W.toFunctor.map f).hom x)).toFun i :=
  (map_wittCurve K hπ hcard hq f.hom _).trans
    (congrArg (wittCurve K hπ hcard hq) (W.coord_map f x).symm)

/-- The logarithm carries `E(x)` to `Σ π⁻ⁿ wₙ(x) t^{qⁿ}`. -/
theorem subst_wittPoint {B : Type u} [CommRing B] [Algebra A B] {L : Type*} [CommRing L]
    [Algebra A L] [Algebra B L] [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
    (x : W.toFunctor.obj (CommAlgCat.of A B)) (i : Fin 1) : (lubinTateLogMap K π q L i).subst
      (fun j ↦ PowerSeries.map (algebraMap B L) ((wittPoint K hπ hcard hq W _ x).toFun j)) =
        ghostSeries Unit (algebraMap K L (algebraMap A K π)⁻¹) q fun n ↦
          algebraMap B L (W.ghost n _ x) :=
  (subst_wittCurve K hπ hcard hq (L := L) (W.coord (CommAlgCat.of A B) x) i).trans
    (congrArg _ (funext fun n ↦ congrArg _ (ghost_eq W n _ x).symm))

/-- The map `E` is `A`-linear. -/
theorem wittPoint_smul_add (a : A) (x y : W.toFunctor.obj B) :
    wittPoint K hπ hcard hq W B (a • x + y) =
      a • wittPoint K hπ hcard hq W B x + wittPoint K hπ hcard hq W B y := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  obtain ⟨y, rfl⟩ := exists_map_eq W B y
  have hinj : Function.Injective (algebraMap (MvPolynomial B A) (MvPolynomial B K)) :=
    MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K)
  have h : wittPoint K hπ hcard hq W _ (a • x + y) =
      a • wittPoint K hπ hcard hq W _ x + wittPoint K hπ hcard hq W _ y := by
    refine curve_ext_of_isLogarithm hinj (isLogarithm_lubinTateModule K hπ hcard hq) fun i ↦ ?_
    rw [subst_smul_add (isLogarithm_lubinTateModule K hπ hcard hq), subst_wittPoint,
      subst_wittPoint, subst_wittPoint, ← ghostSeries_smul_add]
    refine congrArg _ (funext fun n ↦ ?_)
    rw [map_add, map_add, map_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  refine InfiniteDimFormalAModule.Curve.ext (funext fun i ↦ ?_)
  have h1 := congrArg (fun γ ↦ PowerSeries.map ((evalHom B).hom : _ →+* B) (γ.toFun i)) h
  dsimp only at h1
  rw [map_wittPoint, map_add, map_smul] at h1
  refine h1.trans (map_smul_add
    (isLogPresentation_lubinTateModule K hπ hcard hq hinj (evalHom B).hom)
    (map_wittPoint K hπ hcard hq W _ x) (map_wittPoint K hπ hcard hq W _ y) a i)

/-- The map `E` as a linear map. -/
def wittPointLinear : W.toFunctor.obj B →ₗ[A]
    (lubinTateModule K hπ hcard hq B).toInfiniteDimFormalAModule.Curve B :=
  have h0 : wittPoint K hπ hcard hq W B 0 = 0 := by
    have h := wittPoint_smul_add K hπ hcard hq W B 1 0 0
    rw [smul_zero, add_zero, one_smul] at h
    exact left_eq_add.1 h
  { toFun := wittPoint K hπ hcard hq W B
    map_add' := fun x y ↦ by
      have h := wittPoint_smul_add K hπ hcard hq W B 1 x y
      rwa [one_smul, one_smul] at h
    map_smul' := fun a x ↦ by
      have h := wittPoint_smul_add K hπ hcard hq W B a x 0
      rwa [add_zero, h0, add_zero] at h }

/-- The map `E` is injective. -/
theorem wittPointLinear_injective : Function.Injective (wittPointLinear K hπ hcard hq W B) := by
  have hcoord {x : W.toFunctor.obj B} (hx : wittPointLinear K hπ hcard hq W B x = 0) :
      W.coord B x = fun _ ↦ 0 :=
    funext (eq_zero_of_wittCurve_eq_zero K hπ hcard hq
      (congrFun (congrArg InfiniteDimFormalAModule.Curve.toFun hx) 0))
  exact (injective_iff_map_eq_zero _).2 fun x hx ↦
    (W.coord B).injective ((hcoord hx).trans (hcoord (map_zero _)).symm)

/-- The Frobenius of a Witt vector is that of its curve. -/
theorem frobenius_wittPoint (x : W.toFunctor.obj B) :
    ((lubinTateModule K hπ hcard hq B).frobenius K π hq
      ⟨(wittPoint K hπ hcard hq W B x).toFun,
        (wittPoint K hπ hcard hq W B x).constantCoeff_toFun⟩).toFun =
      (wittPoint K hπ hcard hq W B ((W.frobenius.app B).hom x)).toFun := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  have hinj : Function.Injective (algebraMap (MvPolynomial B A) (MvPolynomial B K)) :=
    MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K)
  have hP := isLogPresentation_lubinTateModule K hπ hcard hq hinj (evalHom B).hom
  funext i
  refine (toFun_frobenius (K := K) hπ hcard hq hinj (isLogarithm_lubinTateModule K hπ hcard hq)
    (evalHom B).hom hP.2.2.2.2.1 hP.2.2.2.2.2
    (γ' := (wittPoint K hπ hcard hq W (CommAlgCat.of A (MvPolynomial B A)) x).toFun)
    (δ' := (wittPoint K hπ hcard hq W (CommAlgCat.of A (MvPolynomial B A))
      ((W.frobenius.app _).hom x)).toFun)
    (wittPoint K hπ hcard hq W _ x).constantCoeff_toFun (map_wittPoint K hπ hcard hq W _ x)
    (wittPoint K hπ hcard hq W _ _).constantCoeff_toFun (fun i ↦ ?_) i).trans ?_
  · have huv := algebraMap_inv_mul K hπ B
    rw [algebraMap_C] at huv
    rw [subst_wittPoint, subst_wittPoint]
    refine Eq.trans (congrArg _ (funext fun n ↦ ?_)) (mul_coeff_ghostSeries hq _ huv).symm
    rw [W.ghost_frobenius]
  · rw [map_wittPoint, map_frobenius]

/-- The curve of a Witt vector is `q`-typical. -/
theorem qTypification_wittPoint (x : W.toFunctor.obj B) :
    ((lubinTateModule K hπ hcard hq B).qTypification K π hq
      ⟨(wittPoint K hπ hcard hq W B x).toFun,
        (wittPoint K hπ hcard hq W B x).constantCoeff_toFun⟩).toFun =
      (wittPoint K hπ hcard hq W B x).toFun := by
  obtain ⟨x, rfl⟩ := exists_map_eq W B x
  have hinj : Function.Injective (algebraMap (MvPolynomial B A) (MvPolynomial B K)) :=
    MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K)
  have hP := isLogPresentation_lubinTateModule K hπ hcard hq hinj (evalHom B).hom
  funext i
  refine (toFun_qTypification (K := K) hπ hcard hq hinj (isLogarithm_lubinTateModule K hπ hcard hq)
    (evalHom B).hom hP.2.2.2.2.1 hP.2.2.2.2.2
    (γ' := (wittPoint K hπ hcard hq W (CommAlgCat.of A (MvPolynomial B A)) x).toFun)
    (δ' := (wittPoint K hπ hcard hq W (CommAlgCat.of A (MvPolynomial B A)) x).toFun)
    (wittPoint K hπ hcard hq W _ x).constantCoeff_toFun (map_wittPoint K hπ hcard hq W _ x)
    (wittPoint K hπ hcard hq W _ _).constantCoeff_toFun (fun i ↦ ?_) i).trans
    (map_wittPoint K hπ hcard hq W _ x i)
  rw [subst_wittPoint]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_ghostSeries']
  split_ifs
  · rw [map_one, one_mul]
  · rw [mul_zero]

/-- Every `q`-typical curve is that of a Witt vector. -/
theorem exists_wittPoint_eq {γ : (lubinTateModule K hπ hcard hq B).law.Curve}
    (hγ : γ ∈ (lubinTateModule K hπ hcard hq B).qTypicalCurves K π hq) :
    ∃ x, (wittPoint K hπ hcard hq W B x).toFun = γ.toFun := by
  have hinj : Function.Injective (algebraMap (MvPolynomial B A) (MvPolynomial B K)) :=
    MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K)
  have hP := isLogPresentation_lubinTateModule K hπ hcard hq hinj (evalHom B).hom
  have hg := isLogarithm_lubinTateModule K hπ hcard hq (B := MvPolynomial B A)
    (L := MvPolynomial B K)
  have hsurj : Function.Surjective ((evalHom B).hom : MvPolynomial B A →+* B) :=
    fun b ↦ ⟨MvPolynomial.X b, MvPolynomial.aeval_X id b⟩
  obtain ⟨γ', hγ'⟩ := exists_lift (lubinTateModule K hπ hcard hq
    (MvPolynomial B A)).toInfiniteDimFormalAModule hsurj
    (M := lubinTateModule K hπ hcard hq B) ⟨γ.toFun, γ.constantCoeff_eq_zero,
      hasSubst_of_constantCoeff_zero γ.constantCoeff_eq_zero⟩
  obtain ⟨δ, hδ0, hδ⟩ := exists_logTransform (K := K) hπ hcard hq hinj hg
    (isIntegralTransform_qTypification hπ hcard hq) γ'.constantCoeff_toFun
  have hδ1 : (fun _ : Fin 1 ↦ δ 0) = δ := funext fun j ↦ by rw [Subsingleton.elim j 0]
  have hsupp (n : ℕ) (hn : q ^ Nat.log q n ≠ n) :
      PowerSeries.coeff n ((lubinTateLogMap K π q (MvPolynomial B K) 0).subst fun _ : Fin 1 ↦
        PowerSeries.map (algebraMap _ (MvPolynomial B K)) (δ 0)) = 0 := by
    have h := congrArg (PowerSeries.coeff n) (hδ 0)
    rw [← hδ1, logTransform, PowerSeries.coeff_mk, if_neg hn, map_zero, zero_mul] at h
    exact h
  obtain ⟨c, hc⟩ := exists_eq_wittCurve K hπ hcard hq (hδ0 0) hsupp
  refine ⟨(W.toFunctor.map (evalHom B)).hom ((W.coord _).symm c), funext fun i ↦ ?_⟩
  rw [← map_wittPoint]
  have h1 := toFun_qTypification (K := K) hπ hcard hq hinj hg (evalHom B).hom hP.2.2.2.2.1
    hP.2.2.2.2.2 γ'.constantCoeff_toFun hγ' hδ0 hδ i
  have h2 : (wittPoint K hπ hcard hq W (CommAlgCat.of A (MvPolynomial B A))
      ((W.coord _).symm c)).toFun i = δ i := by
    rw [← congrFun hδ1 i, hc]
    exact congrArg (wittCurve K hπ hcard hq (B := MvPolynomial B A))
      (Equiv.apply_symm_apply (W.coord (CommAlgCat.of A (MvPolynomial B A))) c)
  rw [h2]
  exact h1.symm.trans (congrArg (fun γ ↦ γ.toFun i) hγ)

end ComplementaryLemmas.FunctionalEquation
