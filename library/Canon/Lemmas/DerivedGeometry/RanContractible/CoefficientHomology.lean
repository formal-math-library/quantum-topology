import Canon.Lemmas.DerivedGeometry.DGModule.Recursion
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientCycles
import Canon.Lemmas.DerivedGeometry.RanContractible.PointwiseHomology
import Canon.Lemmas.DerivedGeometry.RanContractible.Resolution
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Homology with coefficients in resolutions of algebras

An acyclic surjection of dg algebras gives isomorphisms on homology with coefficients, and with
coefficients in a flat algebra in degree zero the homology of a semifree complex is the tensor
product with its homology.

## Main definitions and results

* `DerivedGeometry.RanContractible.quasiIso_cycleComplexMap`: acyclic surjections.
* `DerivedGeometry.RanContractible.groundHomology`: the homology of the complex.
* `DerivedGeometry.RanContractible.discreteHomologyIso`: coefficients in algebras in degree zero.
-/

universe u

open CategoryTheory Limits TensorProduct

noncomputable section

namespace DerivedGeometry.RanContractible

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J]
  (W : SemifreeModule (groundAlgebra k).obj) (m : ℤ)

/-- Combinations lift along a surjection, keeping the degree. -/
theorem exists_chainMap_eq {T T' : CommDGAlgCat.{u} k} {f : T ⟶ T'}
    (hf : Function.Surjective f.hom.toAlgHom) {y : Chain W T'} (hy : y ∈ chainDeg W T' m) :
    ∃ x ∈ chainDeg W T m, chainMap W f x = y := by
  classical
  choose b hb using fun i => hf (y i)
  let x : Chain W T := ∑ i ∈ y.support,
    Finsupp.single i (DirectSum.decompose T.obj.deg (b i) (m - W.degree i) : T.obj.carrier)
  have hx : ∀ i, x i = if i ∈ y.support then
      (DirectSum.decompose T.obj.deg (b i) (m - W.degree i) : T.obj.carrier) else 0 := fun i => by
    simp only [x, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' y.support i]
  refine ⟨x, fun i => ?_, Finsupp.ext fun i => ?_⟩
  · rw [hx]
    split_ifs
    exacts [Submodule.coe_mem _, zero_mem _]
  · rw [chainMap_apply, hx]
    split_ifs with h
    · rw [CommDGAlgCat.map_decompose, hb, DirectSum.decompose_of_mem_same _ (hy i)]
    · rw [map_zero, Finsupp.notMem_support_iff.1 h]

/-- A cycle that an acyclic surjection kills is a boundary of a combination that it kills. -/
theorem exists_chainD_eq {T T' : CommDGAlgCat.{u} k} {f : T ⟶ T'}
    (hf : ∀ a, f.hom.toAlgHom a = 0 → T.obj.d a = 0 →
      ∃ c, f.hom.toAlgHom c = 0 ∧ T.obj.d c = a)
    {n : ℤ} {x : Chain W T} (hx : x ∈ chainDeg W T (n - 1)) (hfx : chainMap W f x = 0)
    (hdx : chainD W T x = 0) :
    ∃ c ∈ chainDeg W T n, chainMap W f c = 0 ∧ chainD W T c = x := by
  classical
  obtain ⟨c, hc, hfc, hdc⟩ := (coefficients W T).exists_kernel_primitive
    (fun _ : Unit => f.hom)
    (fun l a ha ha₀ hda => by
      obtain ⟨c, hc, hdc⟩ := hf a (ha₀ ()) hda
      refine ⟨_, Submodule.coe_mem (DirectSum.decompose T.obj.deg c l), fun _ => ?_, ?_⟩
      · rw [CommDGAlgCat.map_decompose, hc, DirectSum.decompose_zero]
        rfl
      · rw [CommDGAlgCat.d_decompose, hdc, DirectSum.decompose_of_mem_same _ ha])
    hx (fun i _ => DFunLike.congr_fun hfx i) hdx
  exact ⟨c, hc, Finsupp.ext fun i => hfc i (), hdc⟩

variable {ι ι' : J ⥤ CommDGAlgCat.{u} k}

/-- The map of boundaries inside cycles given by a map of families of algebras. -/
def cycleComplexMap (α : ι ⟶ ι') :
    (cycleComplex W m).map ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj ι) ⟶
      (cycleComplex W m).map ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj ι') :=
  (cycleComplex W m).mapNatTrans ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).map α)

/-- **Acyclic surjections of coefficients** give isomorphisms on homology. -/
theorem quasiIso_cycleComplexMap (α : ι ⟶ ι')
    (hsurj : ∀ j, Function.Surjective (α.app j).hom.toAlgHom)
    (hker : ∀ j a, (α.app j).hom.toAlgHom a = 0 → (ι.obj j).obj.d a = 0 →
      ∃ c, (α.app j).hom.toAlgHom c = 0 ∧ (ι.obj j).obj.d c = a) :
    ShortComplex.QuasiIso (cycleComplexMap W m α) := by
  refine quasiIso_of_pointwise _ (fun j y _ => ?_) fun j x _ b hb => ?_
  · obtain ⟨x, hx, e⟩ := exists_chainMap_eq W m (hsurj j)
      (show (y : chainCycles W (ι'.obj j) m).1 ∈ _ from y.2.1)
    obtain ⟨c, hc, hfc, hdc⟩ := exists_chainD_eq W (hker j) (n := m)
      (x := chainD W (ι.obj j) x) (chainD_mem W hx)
      (by rw [chainMap_chainD, e]; exact y.2.2) (chainD_chainD W x)
    refine ⟨⟨x - c, sub_mem hx hc, show chainD W (ι.obj j) (x - c) = 0 by
      rw [map_sub, hdc, sub_self]⟩, rfl, 0, ?_⟩
    refine (sub_eq_zero.2 (Subtype.ext ?_)).trans (map_zero _).symm
    exact (map_sub (chainMap W (α.app j)) x c).trans (by rw [e, hfc, sub_zero])
  · obtain ⟨b', hb', e⟩ := exists_chainMap_eq W (m + 1) (hsurj j)
      (show (b : chainDeg W (ι'.obj j) (m + 1)).1 ∈ _ from b.2)
    let x' : chainCycles W (ι.obj j) m := x
    have hx' : chainMap W (α.app j) x'.1 = chainD W (ι'.obj j) b.1 := congrArg Subtype.val hb
    obtain ⟨c, hc, -, hdc⟩ := exists_chainD_eq W (hker j) (n := m + 1)
      (x := x'.1 - chainD W (ι.obj j) b')
      (by rw [add_sub_cancel_right]; exact sub_mem x'.2.1 (chainD_mem_cycles W hb').1)
      (by rw [map_sub, chainMap_chainD, e, hx', sub_self])
      (by rw [map_sub, chainD_chainD, sub_zero]; exact x'.2.2)
    refine ⟨⟨b' + c, add_mem hb' hc⟩, Subtype.ext ?_⟩
    show x'.1 = chainD W (ι.obj j) (b' + c)
    rw [map_add, hdc, add_sub_cancel]

section Ground

/-- The boundaries of degree `m` of the complex, among its cycles. -/
abbrev groundBoundary :
    (chainFunctor W (m + 1)).obj (groundAlgebra k) ⟶ (cycleFunctor W m).obj (groundAlgebra k) :=
  (chainBoundary W m).app (groundAlgebra k)

/-- The homology of the complex in degree `m`. -/
abbrev groundHomology : ModuleCat.{u} k :=
  ModuleCat.of k
    ((cycleFunctor W m).obj (groundAlgebra k) ⧸ LinearMap.range (groundBoundary W m).hom)

/-- The class of a cycle. -/
abbrev groundClass : (cycleFunctor W m).obj (groundAlgebra k) ⟶ groundHomology W m :=
  ModuleCat.ofHom (LinearMap.range (groundBoundary W m).hom).mkQ

/-- Tensoring a module with the algebras of a family. -/
def tensorFamily (B : J ⥤ CommAlgCat.{u} k) (M : ModuleCat.{u} k) :
    J ⥤ ModuleCat.{u} k where
  obj j := ModuleCat.of k ((B.obj j) ⊗[k] M)
  map f := ModuleCat.ofHom (LinearMap.rTensor M (B.map f).hom.toLinearMap)
  map_id j := by
    rw [B.map_id]
    exact ModuleCat.hom_ext (LinearMap.rTensor_id M (B.obj j))
  map_comp {i j l} f g := by
    rw [B.map_comp]
    exact ModuleCat.hom_ext (LinearMap.rTensor_comp M (B.map g).hom.toLinearMap
      (B.map f).hom.toLinearMap)

/-- Tensoring a linear map with the algebras of a family. -/
def tensorFamilyMap (B : J ⥤ CommAlgCat.{u} k) {M N : ModuleCat.{u} k} (g : M ⟶ N) :
    tensorFamily B M ⟶ tensorFamily B N where
  app j := ModuleCat.ofHom (LinearMap.lTensor (B.obj j) g.hom)
  naturality _ _ f := ModuleCat.hom_ext
    ((LinearMap.lTensor_comp_rTensor (f := (B.map f).hom.toLinearMap) (g := g.hom)).trans
      (LinearMap.rTensor_comp_lTensor (f := (B.map f).hom.toLinearMap) (g := g.hom)).symm)

variable (B : J ⥤ CommAlgCat.{u} k)

/-- A functor, with zero maps around it. -/
abbrev trivialComplex (X : J ⥤ ModuleCat.{u} k) : ShortComplex (J ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) comp_zero

/-- The homology of a functor with zero maps around it. -/
def trivialComplexHomologyIso (X : J ⥤ ModuleCat.{u} k) : (trivialComplex X).homology ≅ X :=
  (ShortComplex.HomologyData.ofZeros (trivialComplex X) rfl rfl).left.homologyIso

/-- The algebras of a family, in degree zero. -/
abbrev discreteFamily : J ⥤ CommDGAlgCat.{u} k :=
  B ⋙ CommDGAlgCat.ofAlgebraFunctor k

/-- The complex of boundaries and cycles, tensored with the algebras of a family. -/
def tensorCycleComplex : ShortComplex (J ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (tensorFamilyMap B (groundBoundary W m))
    (0 : _ ⟶ tensorFamily B ((cycleFunctor W m).obj (groundAlgebra k))) comp_zero

variable {W m} (A : CommAlgCat.{u} k)

/-- An algebra in degree zero. -/
abbrev discreteAlgebra : CommDGAlgCat.{u} k :=
  (CommDGAlgCat.ofAlgebraFunctor k).obj A

/-- An element of an algebra, as an element of the algebra in degree zero. -/
abbrev asCoefficient (a : A) : (discreteAlgebra A).obj.carrier := a

variable (W) in
/-- The combinations of one degree of the complex, among all. -/
abbrev degIncl (n : ℤ) :
    (chainFunctor W n).obj (groundAlgebra k) →ₗ[k] Chain W (groundAlgebra k) :=
  (chainDeg W (groundAlgebra k) n).subtype

variable (W) in
/-- The cycles of one degree of the complex, among all combinations. -/
abbrev cycleIncl (n : ℤ) :
    (cycleFunctor W n).obj (groundAlgebra k) →ₗ[k] Chain W (groundAlgebra k) :=
  (chainCycles W (groundAlgebra k) n).subtype

/-- Coefficients of an algebra in degree zero times a combination with scalar coefficients. -/
def scaleChain : A ⊗[k] Chain W (groundAlgebra k) →ₗ[k] Chain W (discreteAlgebra A) :=
  letI := Classical.decEq W.basis
  (TensorProduct.finsuppScalarRight k k A W.basis).toLinearMap

theorem scaleChain_tmul (a : A) (x : Chain W (groundAlgebra k)) :
    scaleChain A (a ⊗ₜ[k] x) = asCoefficient A a •
      chainMap W (fromGround (discreteAlgebra A)) x := by
  classical
  refine Finsupp.ext fun i => ?_
  refine (TensorProduct.finsuppScalarRight_apply_tmul_apply (R := k) (S := k) a x i).trans ?_
  have h : (fromGround (discreteAlgebra A)).hom.toAlgHom (x i) =
      (algebraMap k A (x i) : A) :=
    AlgHom.commutes (fromGround (discreteAlgebra A)).hom.toAlgHom (x i)
  refine ((Algebra.smul_def (A := A) (x i) a).trans (mul_comm _ a)).trans ?_
  exact (congrArg (fun c : A => a * c) h).symm

theorem scaleChain_bijective : Function.Bijective (scaleChain (W := W) A) :=
  letI := Classical.decEq W.basis
  (TensorProduct.finsuppScalarRight k k A W.basis).bijective

theorem scaleChain_mem {n : ℤ} (t : A ⊗[k] (chainFunctor W n).obj (groundAlgebra k)) :
    scaleChain A (LinearMap.lTensor A (degIncl W n) t) ∈ chainDeg W (discreteAlgebra A) n := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
  | tmul a x =>
    rw [LinearMap.lTensor_tmul, scaleChain_tmul]
    have h := smul_mem_chainDeg W (T := discreteAlgebra A)
      (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) (A := A) a)
      (chainMap_mem W (fromGround (discreteAlgebra A))
        (show (x : chainDeg W (groundAlgebra k) n).1 ∈ _ from x.2))
    rwa [zero_add] at h

theorem exists_scaleChain_eq {n : ℤ} {y : Chain W (discreteAlgebra A)}
    (hy : y ∈ chainDeg W (discreteAlgebra A) n) :
    ∃ t : A ⊗[k] (chainFunctor W n).obj (groundAlgebra k),
      scaleChain A (LinearMap.lTensor A (degIncl W n) t) = y := by
  classical
  have key : ∀ i, ∃ t : A ⊗[k] (chainFunctor W n).obj (groundAlgebra k),
      scaleChain A (LinearMap.lTensor A (degIncl W n) t) = Finsupp.single i (y i) := fun i => by
    by_cases h : y i = 0
    · exact ⟨0, by rw [map_zero, map_zero, h, Finsupp.single_zero]⟩
    have hd : W.degree i = n := by
      by_contra hne
      exact h (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := A)
        (sub_ne_zero.2 (Ne.symm hne)) (hy i))
    refine ⟨(y i : A) ⊗ₜ[k] (⟨Finsupp.single i 1,
      (coefficients W (groundAlgebra k)).single_mem SetLike.GradedOne.one_mem
        (by rw [zero_add]; exact hd)⟩ : chainDeg W (groundAlgebra k) n), ?_⟩
    refine (congrArg (scaleChain A) (LinearMap.lTensor_tmul _ _ _ _)).trans
      ((scaleChain_tmul A _ _).trans ?_)
    refine Finsupp.ext fun i' => ?_
    show (y i : (discreteAlgebra A).obj.carrier) *
      (fromGround (discreteAlgebra A)).hom.toAlgHom
        ((Finsupp.single i (1 : (groundAlgebra k).obj.carrier) : Chain W (groundAlgebra k)) i') = _
    rcases eq_or_ne i i' with rfl | hne
    · rw [Finsupp.single_eq_same, map_one, mul_one, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' hne, map_zero, mul_zero, Finsupp.single_eq_of_ne' hne]
  choose t ht using key
  refine ⟨∑ i ∈ y.support, t i, ?_⟩
  rw [map_sum, map_sum, Finset.sum_congr rfl fun i _ => ht i]
  exact y.sum_single

theorem chainD_scaleChain (t : A ⊗[k] Chain W (groundAlgebra k)) :
    chainD W (discreteAlgebra A) (scaleChain A t) =
      scaleChain A (LinearMap.lTensor A (chainD W (groundAlgebra k)) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  | tmul a x =>
    have h : Twist.twist (discreteAlgebra A).obj (asCoefficient A a) = asCoefficient A a :=
      (Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) (A := A) a)).trans
        (one_zsmul _)
    rw [LinearMap.lTensor_tmul, scaleChain_tmul, scaleChain_tmul, chainD_smul, chainMap_chainD, h]
    exact (congrArg (· + _) (zero_smul (discreteAlgebra A).obj.carrier _)).trans (zero_add _)

/-- Scaling cycles of the complex. -/
def scaleCycles : A ⊗[k] (cycleFunctor W m).obj (groundAlgebra k) →ₗ[k]
    (cycleFunctor W m).obj (discreteAlgebra A) :=
  LinearMap.codRestrict (chainCycles W (discreteAlgebra A) m)
    ((scaleChain A).comp (LinearMap.lTensor A (cycleIncl W m))) fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      rw [map_add]
      exact add_mem hs ht
    | tmul a z =>
      have hz : (z : chainCycles W (groundAlgebra k) m).1 ∈ chainCycles W (groundAlgebra k) m :=
        z.2
      refine ⟨scaleChain_mem A
        (a ⊗ₜ[k] (⟨_, hz.1⟩ : chainDeg W (groundAlgebra k) m)), ?_⟩
      show chainD W (discreteAlgebra A) (scaleChain A (a ⊗ₜ[k] _)) = 0
      rw [chainD_scaleChain, LinearMap.lTensor_tmul]
      exact (congrArg (fun c => scaleChain A (a ⊗ₜ[k] c)) hz.2).trans
        (by rw [TensorProduct.tmul_zero, map_zero])

theorem scaleCycles_val (t : A ⊗[k] (cycleFunctor W m).obj (groundAlgebra k)) :
    (scaleCycles A t).1 = scaleChain A (LinearMap.lTensor A (cycleIncl W m) t) :=
  rfl

variable (W m) in
/-- Scaling combinations of one degree. -/
def scaleDeg : A ⊗[k] (chainFunctor W m).obj (groundAlgebra k) →ₗ[k]
    (chainFunctor W m).obj (discreteAlgebra A) :=
  LinearMap.codRestrict (chainDeg W (discreteAlgebra A) m)
    ((scaleChain A).comp (LinearMap.lTensor A (degIncl W m))) fun t => scaleChain_mem A t

/-- Scaling commutes with the differential. -/
theorem scaleCycles_boundary (t : A ⊗[k] (chainFunctor W (m + 1)).obj (groundAlgebra k)) :
    (scaleCycles A (LinearMap.lTensor A (groundBoundary W m).hom t)).1 =
      chainD W (discreteAlgebra A) (scaleDeg W (m + 1) A t).1 := by
  refine Eq.trans ?_ (chainD_scaleChain A _).symm
  rw [scaleCycles_val, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  rfl

/-- Scaling is natural in the algebra. -/
theorem chainMap_scaleChain {A' : CommAlgCat.{u} k} (f : A ⟶ A')
    (t : A ⊗[k] Chain W (groundAlgebra k)) :
    chainMap W ((CommDGAlgCat.ofAlgebraFunctor k).map f) (scaleChain A t) =
      scaleChain A' (LinearMap.rTensor _ f.hom.toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  | tmul a x =>
    rw [LinearMap.rTensor_tmul, scaleChain_tmul, scaleChain_tmul, chainMap_smul, ← chainMap_comp,
      groundAlgebra_hom_ext (fromGround (discreteAlgebra A) ≫
        (CommDGAlgCat.ofAlgebraFunctor k).map f) (fromGround (discreteAlgebra A'))]
    rfl

variable (W m) in
/-- Scaling, on cycles, natural in the algebra. -/
def scaleCyclesHom : tensorFamily B ((cycleFunctor W m).obj (groundAlgebra k)) ⟶
    discreteFamily B ⋙ cycleFunctor W m where
  app j := ModuleCat.ofHom (scaleCycles (B.obj j))
  naturality j j' f := ModuleCat.hom_ext (LinearMap.ext fun t => Subtype.ext (by
    refine Eq.trans ?_ (chainMap_scaleChain (B.obj j) (B.map f) _).symm
    refine congrArg (scaleChain (B.obj j')) ?_
    exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor (f := (B.map f).hom.toLinearMap)
      (g := cycleIncl W m)).trans (LinearMap.rTensor_comp_lTensor (f := (B.map f).hom.toLinearMap)
      (g := cycleIncl W m)).symm) t))

variable (W m) in
/-- Scaling, on combinations of one degree, natural in the algebra. -/
def scaleDegHom : tensorFamily B ((chainFunctor W m).obj (groundAlgebra k)) ⟶
    discreteFamily B ⋙ chainFunctor W m where
  app j := ModuleCat.ofHom (scaleDeg W m (B.obj j))
  naturality j j' f := ModuleCat.hom_ext (LinearMap.ext fun t => Subtype.ext (by
    refine Eq.trans ?_ (chainMap_scaleChain (B.obj j) (B.map f) _).symm
    refine congrArg (scaleChain (B.obj j')) ?_
    exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor (f := (B.map f).hom.toLinearMap)
      (g := degIncl W m)).trans (LinearMap.rTensor_comp_lTensor (f := (B.map f).hom.toLinearMap)
      (g := degIncl W m)).symm) t))

variable (W m)

/-- The tensored complex maps to the complex with coefficients in algebras in degree zero. -/
def scaleComplex :
    tensorCycleComplex W m B ⟶
      (cycleComplex W m).map
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj (discreteFamily B)) where
  τ₁ := scaleDegHom W (m + 1) B
  τ₂ := scaleCyclesHom W m B
  τ₃ := 0
  comm₁₂ := NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun t =>
    Subtype.ext (scaleCycles_boundary (B.obj j) t).symm))
  comm₂₃ := comp_zero.trans comp_zero.symm

/-- The tensored complex maps to the tensor product with the homology. -/
def toTensorHomology :
    tensorCycleComplex W m B ⟶ trivialComplex (tensorFamily B (groundHomology W m)) where
  τ₁ := 0
  τ₂ := tensorFamilyMap B (groundClass W m)
  τ₃ := 0
  comm₁₂ := by
    refine NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun t => ?_))
    symm
    show LinearMap.lTensor _ (groundClass W m).hom
      (LinearMap.lTensor _ (groundBoundary W m).hom t) = 0
    refine (LinearMap.lTensor_comp_apply _ _ _ _).symm.trans ?_
    have e : (groundClass W m).hom.comp (groundBoundary W m).hom = 0 := LinearMap.range_mkQ_comp _
    rw [e]
    exact LinearMap.congr_fun (LinearMap.lTensor_zero _) t
  comm₂₃ := comp_zero.trans comp_zero.symm

theorem quasiIso_toTensorHomology : ShortComplex.QuasiIso (toTensorHomology W m B) := by
  let q := (groundClass W m).hom
  refine quasiIso_of_pointwise _ (fun j y _ => ?_) fun j x _ b hb => ?_
  · obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective (B.obj j) (g := q) (Submodule.mkQ_surjective _) y
    exact ⟨x, rfl, 0, sub_eq_zero.2 hx⟩
  · have hex : Function.Exact (groundBoundary W m).hom q := fun z =>
      (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl
    obtain ⟨a, ha⟩ := ((lTensor_exact (B.obj j) hex (Submodule.mkQ_surjective _)) x).1 hb
    exact ⟨a, ha.symm⟩

variable [∀ j, Module.Flat k (B.obj j)]

theorem quasiIso_scaleComplex : ShortComplex.QuasiIso (scaleComplex W m B) := by
  refine quasiIso_of_pointwise _ (fun j y _ => ?_) fun j x _ b hb => ?_
  · let y' : chainCycles W (discreteAlgebra (B.obj j)) m := y
    obtain ⟨t, ht⟩ := exists_scaleChain_eq (B.obj j) y'.2.1
    let i : (cycleFunctor W m).obj (groundAlgebra k) →ₗ[k]
        (chainFunctor W m).obj (groundAlgebra k) :=
      Submodule.inclusion inf_le_left
    have hex : Function.Exact i ((chainD W (groundAlgebra k)).comp (degIncl W m)) := fun z =>
      ⟨fun hz => ⟨⟨(z : chainDeg W (groundAlgebra k) m).1,
          (z : chainDeg W (groundAlgebra k) m).2, hz⟩, rfl⟩,
        by rintro ⟨w, rfl⟩; exact (w : chainCycles W (groundAlgebra k) m).2.2⟩
    have h0 : LinearMap.lTensor (B.obj j) ((chainD W (groundAlgebra k)).comp (degIncl W m)) t =
        0 := by
      apply (scaleChain_bijective (W := W) (B.obj j)).1
      rw [map_zero, LinearMap.lTensor_comp_apply, ← chainD_scaleChain, ht]
      exact y'.2.2
    obtain ⟨s, hs⟩ := ((Module.Flat.lTensor_exact (B.obj j) hex) t).1 h0
    refine ⟨s, rfl, 0, (sub_eq_zero.2 (Subtype.ext ?_)).trans (map_zero _).symm⟩
    refine Eq.trans ?_ ht
    refine (scaleCycles_val (B.obj j) s).trans (congrArg (scaleChain (B.obj j)) ?_)
    rw [← hs, ← LinearMap.lTensor_comp_apply]
    rfl
  · let b' : chainDeg W (discreteAlgebra (B.obj j)) (m + 1) := b
    obtain ⟨s, hs⟩ := exists_scaleChain_eq (B.obj j) b'.2
    refine ⟨s, ?_⟩
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := B.obj j)
      (cycleIncl W m) (Submodule.subtype_injective _)
    apply (scaleChain_bijective (W := W) (B.obj j)).1
    refine (congrArg Subtype.val hb).trans ?_
    refine (congrArg (chainD W (discreteAlgebra (B.obj j))) hs).symm.trans ?_
    exact (scaleCycles_boundary (B.obj j) s).symm

/-- **Coefficients in algebras in degree zero**: the homology is the tensor product with the
homology of the complex. -/
def discreteHomologyIso :
    tensorFamily B (groundHomology W m) ≅ ((cycleComplex W m).map
      ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj (discreteFamily B))).homology :=
  have := quasiIso_toTensorHomology W m B
  have := quasiIso_scaleComplex W m B
  (trivialComplexHomologyIso _).symm ≪≫
    (asIso (ShortComplex.homologyMap (toTensorHomology W m B))).symm ≪≫
      asIso (ShortComplex.homologyMap (scaleComplex W m B))

end Ground

end DerivedGeometry.RanContractible

end
