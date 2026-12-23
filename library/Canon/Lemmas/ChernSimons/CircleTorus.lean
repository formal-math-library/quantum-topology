/-
The circle bundle on the torus and the bracket of its variations.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.ChernSimons.TorusSquare
import Canon.Lemmas.Gauge.TrivializationForm
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.ChainStokes
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# The circle bundle on the torus

On the product of the torus with the circle the variations are one-forms of the torus, their
bracket for the product of coordinates is a multiple of the area form, and twice its integral over
the square is a bilinear form with value `2` at `dx` and `dy`.

## Main results

* `ChernSimons.CircleTorus.bracketForm_proj`
* `ChernSimons.CircleTorus.torusForm_eq_integral`
* `ChernSimons.CircleTorus.torusForm_coordVariation`
-/

open Bundle MulOpposite Set MeasureTheory
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace ChernSimons.CircleTorus

/-- The adjoint action of the circle is trivial. -/
theorem adjoint_circle (g : Circle) :
    LieGroup.adjoint (𝓡 1) Circle g = ContinuousLinearMap.id ℝ _ := by
  unfold LieGroup.adjoint
  have e : (fun h : Circle => g * h * g⁻¹) = id := funext fun h => by
    rw [mul_comm g h, mul_inv_cancel_right]; rfl
  rw [e]
  exact mfderiv_id

/-- The coordinate on the Lie algebra of the circle. -/
def lieCoord : GroupLieAlgebra (𝓡 1) Circle →ₗ[ℝ] ℝ where
  toFun c := @id (EuclideanSpace ℝ (Fin 1)) c 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The product of the coordinates on the Lie algebra of the circle. -/
def circleForm : LieGroup.invariantForms (𝓡 1) Circle 2 :=
  ⟨(MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap fun _ => lieCoord,
    fun σ x => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Function.comp_apply]
      exact Equiv.prod_comp σ fun i => lieCoord (x i),
    fun g x => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      refine Finset.prod_congr rfl fun i _ => congrArg lieCoord ?_
      exact congrArg (fun L : GroupLieAlgebra (𝓡 1) Circle →L[ℝ] _ => L (x i)) (adjoint_circle g)⟩

/-- The action of the circle on the product with the torus. -/
@[instance_reducible]
def torusAction : MulAction Circleᵐᵒᵖ (FlatTorus 2 × Circle) where
  smul g q := (q.1, q.2 * g.unop)
  one_smul q := Prod.ext rfl (mul_one q.2)
  mul_smul g h q := Prod.ext rfl (by
    change q.2 * (g * h).unop = q.2 * h.unop * g.unop
    rw [unop_mul, mul_assoc])

attribute [local instance] torusAction

/-- The product bundle of the torus and the circle. -/
abbrev torusProduct : PrincipalBundle.{0} Circle (FlatTorus 2) :=
  { E := FlatTorus 2 × Circle
    mulAction := torusAction
    continuousSMul := @ContinuousSMul.mk _ _ torusAction.toSMul _ _
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst)))
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (FlatTorus 2 × Circle)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

/-- The product bundle is smooth. -/
theorem isSmooth_torusProduct :
    torusProduct.IsSmooth (𝓡 2) (𝓡 1) ((𝓡 2).prod (𝓡 1)) :=
  ⟨contMDiff_fst, fun _ =>
    ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (FlatTorus 2 × Circle)).toOpenPartialHomeomorph
       baseSet := Set.univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl,
      (show ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
        (fun q : FlatTorus 2 × Circle => q) from contMDiff_id).contMDiffOn,
      (show ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
        (fun q : FlatTorus 2 × Circle => q) from contMDiff_id).contMDiffOn⟩,
    show ContMDiff (((𝓡 2).prod (𝓡 1)).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (fun x : (FlatTorus 2 × Circle) × Circle => (x.1.1, x.1.2 * x.2)) from
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩

/-- The circle bundle on the torus. -/
@[reducible] def torusBundle : SurfaceBundle (𝓡 1) Circle :=
  { surface := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
    EQ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
    HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
    IQ := (𝓡 2).prod (𝓡 1)
    bundle := torusProduct
    isSmooth := isSmooth_torusProduct }

/-- The Maurer–Cartan connection. -/
def flatConnection : torusBundle.Connection :=
  ⟨PrincipalBundle.trivializationForm (𝓡 1) ((𝓡 2).prod (𝓡 1))
      (fun q : torusProduct.E => q.2),
    PrincipalBundle.isConnection_trivializationForm isSmooth_torusProduct contMDiff_snd
      fun _ _ => rfl⟩

/-- A translate of the Maurer–Cartan connection is a connection. -/
theorem exists_translate (a : torusBundle.Variation) :
    ∃ A' : torusBundle.Connection, A'.1 = flatConnection.1 + a.1 :=
  ⟨⟨a.1 +ᵥ flatConnection.1, AffineSubspace.vadd_mem_of_mem_direction a.2 flatConnection.2⟩,
    (vadd_eq_add a.1 flatConnection.1).trans (add_comm _ _)⟩

/-- A tangent vector of the torus, read in the plane, depends smoothly on it. -/
theorem contMDiff_tangent_snd :
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : TangentBundle (𝓡 2) (FlatTorus 2) => (p.2 : EuclideanSpace ℝ (Fin 2)) := by
  intro p₀
  have hs : p₀ ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p₀.1).source :=
    (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p₀.1).mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' p₀.1)
  have hn := (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2))
    p₀.1).open_source.mem_nhds hs
  have hc := (contMDiff_snd.contMDiffAt).comp p₀
    (((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2))
      p₀.1).contMDiffOn (IB := 𝓡 2) (n := ∞)).contMDiffAt hn)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hn] with p hp
  have hb : p.1 ∈ (extChartAt (𝓡 2) p₀.1).source := by
    have := (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2))
      p₀.1).mem_source.mp hp
    simpa using this
  have h := FlatTorus.tangentCoordChange_eq_id (x := p.1) (y := p₀.1) (z := p.1)
    (mem_extChartAt_source p.1) hb
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.2)
    h).symm

/-- The coordinate one-form `dx_i` as a form on the bundle with values in the Lie algebra. -/
def coordVector (i : Fin 2) (q : torusProduct.E) :
    TangentSpace ((𝓡 2).prod (𝓡 1)) q →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ∘L
    mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 2) torusProduct.proj q

/-- Adding the coordinate form gives a connection. -/
theorem isConnection_add_coordVector (i : Fin 2) :
    torusProduct.IsConnection (𝓡 1) ((𝓡 2).prod (𝓡 1)) isSmooth_torusProduct
      (flatConnection.1 + coordVector i) := by
  refine ⟨flatConnection.2.contMDiff.add
    ((ContinuousLinearMap.contMDiff
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))).comp
      (contMDiff_tangent_snd.comp (contMDiff_fst.contMDiff_tangentMap (m := ∞) le_rfl))),
    fun g p v => ?_, fun p η => ?_⟩
  · show flatConnection.1 _ _ + coordVector i _ _ = LieGroup.adjoint (𝓡 1) Circle g⁻¹
      (flatConnection.1 p v + coordVector i p v)
    rw [flatConnection.2.equivariant, map_add]
    congr 1
    rw [adjoint_circle]
    have hR : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1))
        (fun q : torusProduct.E => op g • q) p :=
      (isSmooth_torusProduct.contMDiff_smul.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply_of_eq (g := torusProduct.proj)
      (f := fun q : torusProduct.E => op g • q) p mdifferentiableAt_fst hR rfl v
    show (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) : _ →L[ℝ] EuclideanSpace ℝ (Fin 1)) _ = _
    erw [← h]
    rfl
  · show flatConnection.1 p _ + coordVector i p _ = η
    rw [flatConnection.2.vertical]
    refine add_eq_left.2 ?_
    have ho : MDifferentiableAt (𝓡 1) ((𝓡 2).prod (𝓡 1)) (fun a : Circle => op a • p) 1 :=
      (isSmooth_torusProduct.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply_of_eq (g := torusProduct.proj)
      (f := fun a : Circle => op a • p) 1 mdifferentiableAt_fst ho rfl η
    rw [show (torusProduct.proj ∘ fun a : Circle => op a • p) = fun _ => p.1 from rfl,
      mfderiv_const] at h
    erw [mfderiv_fst] at h
    show (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) : _ →L[ℝ] EuclideanSpace ℝ (Fin 1)) _ = _
    erw [mfderiv_fst]
    refine (congrArg _ (?_ : _ = (0 : EuclideanSpace ℝ (Fin 2)))).trans (map_zero _)
    exact h.symm

/-- The variation `dx_i`. -/
def coordVariation (i : Fin 2) : torusBundle.Variation :=
  ⟨coordVector i, by
    have h := AffineSubspace.vsub_mem_direction
      (s := torusBundle.bundle.connections (𝓡 1) torusBundle.IQ torusBundle.isSmooth)
      (isConnection_add_coordVector i) flatConnection.2
    rwa [vsub_eq_sub, add_sub_cancel_left] at h⟩

/-- The scalar one-form on the torus of a variation, along the section at one. -/
def scalarForm (a : torusBundle.Variation) (x : FlatTorus 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘L
    (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      a.1 (x, 1)) ∘L ContinuousLinearMap.inl ℝ _ _

/-- A variation is its scalar form read through the projection. -/
theorem scalarForm_spec (a : torusBundle.Variation) (q : torusBundle.bundle.E)
    (u : TangentSpace torusBundle.IQ q) :
    (@id (EuclideanSpace ℝ (Fin 1)) (a.1 q u)) 0 =
      scalarForm a q.1 (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1 := by
  obtain ⟨x, g⟩ := q
  obtain ⟨A', hA'⟩ := exists_translate a
  have hequiv : ∀ (h : Circle) (p : torusBundle.bundle.E) (v : TangentSpace torusBundle.IQ p),
      a.1 (op h • p) (mfderiv torusBundle.IQ torusBundle.IQ
        (fun r : torusBundle.bundle.E => op h • r) p v) = a.1 p v := fun h p v => by
    have e1 := A'.2.equivariant h p v
    have e2 := flatConnection.2.equivariant h p v
    rw [adjoint_circle, ContinuousLinearMap.id_apply] at e1 e2
    rw [hA'] at e1
    simp only [Pi.add_apply, add_apply] at e1
    exact add_left_cancel (e1.trans (congrArg (· + a.1 p v) e2.symm))
  let R : torusBundle.bundle.E → torusBundle.bundle.E := fun r => op g⁻¹ • r
  let z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv torusBundle.IQ torusBundle.IQ R (x, g) u
  have hz : z.1 = (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1 := by
    have hR : MDifferentiableAt torusBundle.IQ torusBundle.IQ R (x, g) :=
      (isSmooth_torusProduct.contMDiff_smul.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply_of_eq (g := (Prod.fst : FlatTorus 2 × Circle → FlatTorus 2))
      (f := R) (x, g) mdifferentiableAt_fst hR rfl u
    rw [show ((Prod.fst : FlatTorus 2 × Circle → FlatTorus 2) ∘ R) = Prod.fst from rfl,
      mfderiv_fst] at h
    erw [mfderiv_fst] at h
    exact h.symm
  have hv : a.1 ((x, 1) : torusBundle.bundle.E) (mfderiv (𝓡 1) torusBundle.IQ
      (fun h : Circle => op h • ((x, 1) : torusBundle.bundle.E)) 1
        (z.2 : EuclideanSpace ℝ (Fin 1))) = 0 := by
    have e := A'.2.vertical ((x, 1) : torusBundle.bundle.E) (z.2 : EuclideanSpace ℝ (Fin 1))
    rw [hA'] at e
    exact add_eq_left.1 (e.trans
      (flatConnection.2.vertical ((x, 1) : torusBundle.bundle.E) (z.2 : EuclideanSpace ℝ (Fin 1))).symm)
  have hve : mfderiv (𝓡 1) torusBundle.IQ
      (fun h : Circle => op h • ((x, 1) : torusBundle.bundle.E)) 1 =
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) := by
    rw [show (fun h : Circle => op h • ((x, 1) : torusBundle.bundle.E)) =
      fun h : Circle => ((x, h) : torusBundle.bundle.E) from funext fun h => Prod.ext rfl
        (one_mul h)]
    exact (mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id).trans (by
      rw [mfderiv_const, mfderiv_id]; rfl)
  rw [hve] at hv
  have hgx : op g⁻¹ • ((x, g) : torusBundle.bundle.E) = (x, 1) :=
    Prod.ext rfl (mul_inv_cancel g)
  have h := hequiv g⁻¹ (x, g) u
  rw [← h]
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    a.1 (x, 1)
  have hL : (@id (EuclideanSpace ℝ (Fin 1)) (a.1 (op g⁻¹ • ((x, g) : torusBundle.bundle.E))
      (mfderiv torusBundle.IQ torusBundle.IQ R (x, g) u))) = L z :=
    (fun p (hp : p = ((x, 1) : torusBundle.bundle.E)) => by subst hp; rfl :
      ∀ p : torusBundle.bundle.E, p = (x, 1) → @id (EuclideanSpace ℝ (Fin 1)) (a.1 p z) = L z)
      _ hgx
  rw [hL]
  show L z 0 = L (ContinuousLinearMap.inl ℝ _ _ _) 0
  have h0 : L (0, z.2) = 0 := hv
  refine congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) ?_
  calc L z = L (z.1, 0) + L (0, z.2) := by rw [← map_add]; simp
    _ = L (ContinuousLinearMap.inl ℝ _ _ z.1) := by rw [h0, add_zero]; rfl
    _ = _ := by rw [hz]

/-- The scalar form is smooth. -/
theorem contDiff_scalarForm (a : torusBundle.Variation) (e : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => scalarForm a (FlatTorus.proj z) e := by
  obtain ⟨A', hA'⟩ := exists_translate a
  let s : EuclideanSpace ℝ (Fin 2) → torusBundle.bundle.E := fun z => (FlatTorus.proj z, 1)
  have hs : ContMDiff (𝓡 2) torusBundle.IQ ∞ s :=
    (FlatTorus.contMDiff_proj ∞).prodMk contMDiff_const
  have hsec : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      fun z : EuclideanSpace ℝ (Fin 2) =>
        (⟨z, e⟩ : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨contMDiffOn_id, contMDiffOn_const⟩)
  have hT := (hs.contMDiff_tangentMap (m := ∞) le_rfl).comp hsec
  have h1 := (A'.2.contMDiff.comp hT).sub (flatConnection.2.contMDiff.comp hT)
  have h2 := ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
    h1).contDiff
  convert h2 using 1
  funext z
  symm
  have hd : mfderiv (𝓡 2) torusBundle.IQ s z e =
      ((e, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
    rw [mfderiv_prodMk ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_const, FlatTorus.mfderiv_proj, mfderiv_const]
    rfl
  show (@id (EuclideanSpace ℝ (Fin 1)) (A'.1 (s z) (mfderiv (𝓡 2) torusBundle.IQ s z e)) -
    @id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 (s z) (mfderiv (𝓡 2) torusBundle.IQ s z e))) 0
      = _
  rw [hA']
  simp only [Pi.add_apply, add_apply]
  erw [hd]
  exact add_sub_cancel_left _ _

/-- The coefficient of the bracket of two variations. -/
def bracketCoeff (a b : torusBundle.Variation) (x : FlatTorus 2) : ℝ :=
  scalarForm a x (EuclideanSpace.single 0 1) * scalarForm b x (EuclideanSpace.single 1 1) -
    scalarForm a x (EuclideanSpace.single 1 1) * scalarForm b x (EuclideanSpace.single 0 1)

/-- The scalar form of a coordinate variation is the coordinate. -/
theorem scalarForm_coordVariation (i : Fin 2) (x : FlatTorus 2) (e : EuclideanSpace ℝ (Fin 2)) :
    scalarForm (coordVariation i) x e = e i := by
  show (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    ((mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 2) (Prod.fst : FlatTorus 2 × Circle → FlatTorus 2) (x, 1))
      ((e, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) 0 = e i
  rw [mfderiv_fst]
  show (e i • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = e i
  simp

/-- The bracket of two variations as a two-form of the torus. -/
def bracketForm (a b : torusBundle.Variation) (x : FlatTorus 2) :
    TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ from bracketCoeff a b x • area

/-- The scalar form of a sum is the sum. -/
theorem scalarForm_add (a a' : torusBundle.Variation) (x : FlatTorus 2)
    (e : EuclideanSpace ℝ (Fin 2)) :
    scalarForm (a + a') x e = scalarForm a x e + scalarForm a' x e :=
  rfl

/-- The scalar form of a multiple is the multiple. -/
theorem scalarForm_smul (r : ℝ) (a : torusBundle.Variation) (x : FlatTorus 2)
    (e : EuclideanSpace ℝ (Fin 2)) : scalarForm (r • a) x e = r * scalarForm a x e :=
  rfl

/-- The bracket form is smooth. -/
theorem isSmoothForm_bracketForm (a b : torusBundle.Variation) :
    Manifold.IsSmoothForm (𝓡 2) (bracketForm a b) :=
  (FlatTorus.isSmoothForm_iff _).2 ((((contDiff_scalarForm a _).mul (contDiff_scalarForm b _)).sub
    ((contDiff_scalarForm a _).mul (contDiff_scalarForm b _))).smul contDiff_const)

/-- The bracket form pulls back to the bracket. -/
theorem bracketForm_proj (a b : torusBundle.Variation) (q : torusBundle.bundle.E)
    (u v : TangentSpace torusBundle.IQ q) :
    bracketForm a b (torusBundle.bundle.proj q) ![mfderiv torusBundle.IQ (𝓡 2)
        torusBundle.bundle.proj q u, mfderiv torusBundle.IQ (𝓡 2) torusBundle.bundle.proj q v] =
      circleForm.1 ![a.1 q u, b.1 q v] - circleForm.1 ![a.1 q v, b.1 q u] := by
  let u' : EuclideanSpace ℝ (Fin 2) := (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1
  let v' : EuclideanSpace ℝ (Fin 2) := (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1
  have hp : ∀ (c d : GroupLieAlgebra (𝓡 1) Circle),
      circleForm.1 ![c, d] =
        @id (EuclideanSpace ℝ (Fin 1)) c 0 * @id (EuclideanSpace ℝ (Fin 1)) d 0 :=
    fun c d => by
      show ((MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap fun _ => lieCoord) ![c, d] = _
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]
      rfl
  rw [hp, hp, scalarForm_spec, scalarForm_spec, scalarForm_spec, scalarForm_spec]
  have he : ∀ (c : torusBundle.Variation) (x : FlatTorus 2) (z : EuclideanSpace ℝ (Fin 2)),
      scalarForm c x z = z 0 * scalarForm c x (EuclideanSpace.single 0 1) +
        z 1 * scalarForm c x (EuclideanSpace.single 1 1) := fun c x z => by
    have : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    rfl
  show bracketCoeff a b q.1 * area ![_, _] = _
  erw [mfderiv_fst]
  rw [area_apply, bracketCoeff]
  show _ * (u' 0 * v' 1 - v' 0 * u' 1) = scalarForm a q.1 u' * scalarForm b q.1 v' -
    scalarForm a q.1 v' * scalarForm b q.1 u'
  rw [he a q.1 u', he a q.1 v', he b q.1 u', he b q.1 v']
  ring

/-- The square cut along its diagonal. -/
def squareCycle : Manifold.SmoothFundamentalCycle (FlatTorus.orientation 2) 2 where
  chain := squareChain
  isFundamentalCycle := isFundamentalCycle_squareChain

/-- The integral of a form with constant coefficient over the square. -/
theorem chainIntegral_square (c : ℝ) :
    Manifold.chainIntegral (𝓡 2) (fun x =>
      show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from c • area) squareCycle.chain = c :=
  chainIntegral_squareChain c

/-- The integral of a two-form does not depend on the fundamental cycle. -/
theorem chainIntegral_eq_square
    {β : (x : FlatTorus 2) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 2) β)
    (y : Manifold.SmoothFundamentalCycle (FlatTorus.orientation 2) 2) :
    Manifold.chainIntegral (𝓡 2) β y.chain = Manifold.chainIntegral (𝓡 2) β squareCycle.chain := by
  obtain ⟨B, hB⟩ := squareCycle.exists_chainBoundary_eq_sub y
  refine sub_eq_zero.1 ?_
  rw [← map_sub, ← hB, ← Manifold.chainIntegral_extDeriv_three hβ,
    Manifold.form_eq_zero_of_finrank_lt (by simp) (Manifold.extDeriv (𝓡 2) β),
    Manifold.chainIntegral_zero]

/-- The two-form of the circle bundle on the torus. -/
def torusForm : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun a b => 2 * Manifold.chainIntegral (𝓡 2) (bracketForm a b) squareCycle.chain)
    (fun a a' b => by
      rw [show bracketForm (a + a') b = bracketForm a b + bracketForm a' b from by
        funext x; ext m
        simp only [bracketForm, bracketCoeff, scalarForm_add, Pi.add_apply]
        show _ * area m = _ * area m + _ * area m
        ring,
        Manifold.chainIntegral_add (isSmoothForm_bracketForm a b) (isSmoothForm_bracketForm a' b),
        mul_add])
    (fun r a b => by
      rw [show bracketForm (r • a) b = r • bracketForm a b from by
        funext x; ext m
        simp only [bracketForm, bracketCoeff, scalarForm_smul, Pi.smul_apply]
        show _ * area m = r * (_ * area m)
        ring,
        Manifold.chainIntegral_const_smul, smul_eq_mul]
      ring)
    (fun a b b' => by
      rw [show bracketForm a (b + b') = bracketForm a b + bracketForm a b' from by
        funext x; ext m
        simp only [bracketForm, bracketCoeff, scalarForm_add, Pi.add_apply]
        show _ * area m = _ * area m + _ * area m
        ring,
        Manifold.chainIntegral_add (isSmoothForm_bracketForm a b) (isSmoothForm_bracketForm a b'),
        mul_add])
    (fun r a b => by
      rw [show bracketForm a (r • b) = r • bracketForm a b from by
        funext x; ext m
        simp only [bracketForm, bracketCoeff, scalarForm_smul, Pi.smul_apply]
        show _ * area m = r * (_ * area m)
        ring,
        Manifold.chainIntegral_const_smul, smul_eq_mul]
      ring)

/-- The bilinear form is twice the integral of the bracket over any fundamental cycle. -/
theorem torusForm_eq_integral (a b : torusBundle.Variation)
    (y : Manifold.SmoothFundamentalCycle (FlatTorus.orientation 2) 2) :
    torusForm a b = 2 * Manifold.chainIntegral (𝓡 2) (bracketForm a b) y.chain := by
  rw [chainIntegral_eq_square (isSmoothForm_bracketForm a b) y]
  rfl

/-- At `dx` and `dy` it is `2`. -/
theorem torusForm_coordVariation : torusForm (coordVariation 0) (coordVariation 1) = 2 := by
  have hc : ∀ x, bracketCoeff (coordVariation 0) (coordVariation 1) x = 1 := fun x => by
    simp only [bracketCoeff, scalarForm_coordVariation]
    simp
  show 2 * Manifold.chainIntegral (𝓡 2) _ squareCycle.chain = 2
  rw [show bracketForm (coordVariation 0) (coordVariation 1) = fun x =>
      show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from (1 : ℝ) • area from
    funext fun x => by rw [bracketForm, hc], chainIntegral_square, mul_one]

end ChernSimons.CircleTorus
