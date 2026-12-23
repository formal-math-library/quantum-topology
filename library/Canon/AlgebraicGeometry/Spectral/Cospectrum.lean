import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Coalgebra
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.CofibrantReplacement
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.PowerSeries
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.Topology.LocallyConstant.Basic
/-!
# Spectra, formal spectra and cospectra

The functors on algebras that an `E∞`-ring, an adic `E∞`-algebra and a flat coalgebra define: the
spectrum, the formal spectrum and the cospectrum, and the comparison of the cospectrum with the
spectrum of the dual algebra.
-/

universe u

open CategoryTheory TensorProduct Coalgebra

open ComplementaryLemmas.EInfinityRing

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- `E∞` ring spaces and their maps, with strict composition; `Under R` is `CAlg^cn_R`.
See more: Lurie, Elliptic Cohomology II, §1.5, unnumbered, opening paragraph.
Catalogue: ht-def-spectrum-of-a-commutative-ring. -/
instance category : Category (EInfinityRingSpace P) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `Spét A`, the nonconnective spectral Deligne–Mumford stack of `A`, through the functor it
represents: `B ↦ Map_CAlg(A, B)` on connective `E∞`-rings. The mapping space consists of the strict
maps `Q A → B` from the cofibrant replacement of `A`; maps `B → C` act by composition, and
equivalences `B → C` give weak homotopy equivalences.
See more: Lurie, Elliptic Cohomology II, §0, unnumbered, prose.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 7, unnumbered bullet 8.
Catalogue: ht-not-affine-nonconnective-spectral-deligne-mumford-stack-sp-t-a-o. -/
noncomputable def spet (A : EInfinityRingSpace P) : EInfinityRingSpace P ⥤ TopCat.{u} where
  obj B := mappingSpace (cofibrantReplacement A).ring B
  map g := TopCat.ofHom ⟨fun f => Hom.comp g f, continuous_induced_rng.2
    ((ContinuousMap.continuous_postcomp (Hom.toContinuousMap g)).comp continuous_induced_dom)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec A : CAlg^cn_R → S` for a connective `E∞`-algebra `A` over `R`, the functor corepresented
by `A`: `B ↦ Map_{CAlg_R}(A, B)`, the homotopy fibre of `Map(A, B) → Map(R, B)` over `ι_B`. Mapping
spaces are those of maps from cofibrant replacements, as in `spet`: a point is a map `f : Q A → B`
with a path from `f ∘ Q ι_A` to `Q R → R → B` in the space of maps `Q R → B`. Maps of `Under R` act
by composition.
See more: Lurie, Elliptic Cohomology II, §1.5, unnumbered, opening paragraph.
Catalogue: ht-def-spectrum-of-a-commutative-ring. -/
noncomputable def spec {R : EInfinityRingSpace P} (A : Under R) : Under R ⥤ TopCat.{u} where
  obj B := TopCat.of {p : Hom (cofibrantReplacement A.right).ring B.right ×
      C(unitInterval, Hom (cofibrantReplacement R).ring B.right) //
    p.2 0 = p.1.comp (cofibrantReplacementMap A.hom).hom ∧
      p.2 1 = Hom.comp B.hom (cofibrantReplacement R).proj}
  map {B C} g := TopCat.ofHom ⟨fun p => ⟨(Hom.comp g.right p.1.1,
      (⟨Hom.comp g.right, continuous_induced_rng.2 ((ContinuousMap.continuous_postcomp
        (Hom.toContinuousMap g.right)).comp continuous_induced_dom)⟩ :
          C(Hom (cofibrantReplacement R).ring B.right,
            Hom (cofibrantReplacement R).ring C.right)).comp p.1.2),
      congrArg (Hom.comp g.right) p.2.1, (congrArg (Hom.comp g.right) p.2.2).trans
        (congrArg (fun h : R ⟶ C.right => Hom.comp h (cofibrantReplacement R).proj) (Under.w g))⟩,
    by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact continuous_induced_rng.2 ((ContinuousMap.continuous_postcomp
          (Hom.toContinuousMap g.right)).comp
            (continuous_induced_dom.comp (continuous_fst.comp continuous_subtype_val)))
      · exact (ContinuousMap.continuous_postcomp _).comp
          (continuous_snd.comp continuous_subtype_val)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map `π₀f : π₀A → π₀B` of path components induced by `f`, read on the ring `π₀A`.
See more: Lurie, Elliptic Cohomology II, §1.5, unnumbered, opening paragraph.
Catalogue: ht-def-formal-spectrum. -/
def Hom.pi0Comp {A B : EInfinityRingSpace P} (f : Hom A B) (R : A.Pi0Ring) :
    R.ring → ZerothHomotopy B.carrier := fun x =>
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f.toContinuousMap)
    (fun _ _ p => ZerothHomotopy.sound (p.map f.toContinuousMap.continuous)) (R.equiv x)

/-- The map on path components induced by a composite. -/
theorem Hom.pi0Comp_comp {A B C : EInfinityRingSpace P} (g : Hom B C) (f : Hom A B)
    (R : A.Pi0Ring) :
    (g.comp f).pi0Comp R = g.toContinuousMap.onPathComponents ∘ f.pi0Comp R := by
  funext x
  simp only [Hom.pi0Comp, Function.comp_apply]
  generalize R.equiv x = q
  induction q
  rfl

end EInfinityRingSpace

namespace AdicEInfinityAlgebra

open EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- `Spf A ⊆ Spec A` for an adic `E∞`-algebra `A` over `R`: the points of `Spec A` whose map
`π₀f : π₀A → π₀B` is continuous for the discrete topology on `π₀B` (locally constant). For a map
`f : Q A → B` from the cofibrant replacement, `π₀A` is read as `π₀(Q A)`.
See more: Lurie, Elliptic Cohomology II, §1.5, unnumbered, opening paragraph.
Catalogue: ht-def-formal-spectrum. -/
noncomputable def formalSpectrum (A : AdicEInfinityAlgebra R) : Under R ⥤ TopCat.{u} where
  obj B := TopCat.of {f : (spec (Under.mk A.unit)).obj B //
    IsLocallyConstant (X := A.pi0.ring)
      (f.1.1.pi0Comp ((cofibrantReplacement A.ring).pi0Ring A.pi0))}
  map g := TopCat.ofHom ⟨fun f => ⟨((spec (Under.mk A.unit)).map g).hom f.1,
      (congrArg (IsLocallyConstant (X := A.pi0.ring)) (EInfinityRingSpace.Hom.pi0Comp_comp g.right
        f.1.1.1 ((cofibrantReplacement A.ring).pi0Ring A.pi0))).mpr (f.2.comp _)⟩,
    (((spec (Under.mk A.unit)).map g).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end AdicEInfinityAlgebra

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {A : AdicEInfinityAlgebra R}
  {B : Under R}

variable (A B) in
/-- The map of `E∞` ring spaces of a point of `Spf A` depends continuously on the point. -/
theorem continuous_formalSpectrum_hom : Continuous fun f : A.formalSpectrum.obj B => f.1.1.1 := by
  have h₁ : Continuous fun f : A.formalSpectrum.obj B => f.1 := continuous_subtype_val
  have h₂ : Continuous fun f : (EInfinityRingSpace.spec (Under.mk A.unit)).obj B => f.1.1 :=
    continuous_fst.comp continuous_subtype_val
  exact h₂.comp h₁

variable (A B) in
/-- The path over `R` of a point of `Spf A` depends continuously on the point. -/
theorem continuous_formalSpectrum_path : Continuous fun f : A.formalSpectrum.obj B => f.1.1.2 := by
  have h₁ : Continuous fun f : A.formalSpectrum.obj B => f.1 := continuous_subtype_val
  have h₂ : Continuous fun f : (EInfinityRingSpace.spec (Under.mk A.unit)).obj B => f.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact h₂.comp h₁

/-- A family of points of `Spf A` is continuous if its maps and its paths are. -/
theorem continuous_toFormalSpectrum {X : Type*} [TopologicalSpace X]
    {f : X → A.formalSpectrum.obj B} (h₁ : Continuous fun x => (f x).1.1.1)
    (h₂ : Continuous fun x => (f x).1.1.2) : Continuous f := by
  have h : Continuous fun x => (f x).1 := (h₁.prodMk h₂).subtype_mk _
  exact h.subtype_mk _

end ComplementaryLemmas.EInfinityRing

namespace Coalgebra

variable (k C : Type u) [CommRing k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- `cSpec(C)` on discrete algebras: `S ↦ GLike(S ⊗_k C)`, Mathlib's grouplike elements
(`GroupLike`) of the base-change `S`-coalgebra `S ⊗[k] C`; `φ : S → T` acts by `φ ⊗ id`.
See more: Lurie, Elliptic Cohomology II, Construction 1.5.4.
Catalogue: ht-con-cospectrum-of-a-coalgebra-2. -/
def cospectrum : CommAlgCat.{u} k ⥤ Type u where
  obj S := GroupLike S (S ⊗[k] C)
  map {S T} φ := TypeCat.ofHom fun g => ⟨φ.hom.toLinearMap.rTensor C g.1, by
    have e1 (y : S ⊗[k] C) : counit (R := T) (φ.hom.toLinearMap.rTensor C y) =
        φ.hom (counit (R := S) y) := by
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul s c => simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        TensorProduct.counit_tmul, CommSemiring.counit_apply, map_smul]
      | add y z hy hz => simp only [map_add, hy, hz]
    have hs {S : CommAlgCat.{u} k} (s : S) (c : C) : s ⊗ₜ[k] c = s • ((1 : S) ⊗ₜ[k] c) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    have hΔ (S : CommAlgCat.{u} k) (y : S ⊗[k] C) : comul (R := S) y =
        TensorProduct.AlgebraTensorModule.distribBaseChange k S C C
          ((comul (R := k) (A := C)).lTensor S y) := by
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul s c =>
        rw [TensorProduct.comul_def, LinearMap.comp_apply,
          TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.lTensor_tmul]
        generalize comul (R := k) c = w
        induction w using _root_.TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
        | tmul c₁ c₂ =>
          simp only [CommSemiring.comul_apply, LinearEquiv.coe_coe,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
            TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
          rw [hs s c₂, tmul_smul, smul_tmul']
          congr 1
          rw [smul_tmul', smul_eq_mul, mul_one]
    have hm (S : CommAlgCat.{u} k) (y z : S ⊗[k] C) : y ⊗ₜ[S] z =
        TensorProduct.AlgebraTensorModule.distribBaseChange k S C C
          ((LinearMap.mul' k S).rTensor (C ⊗[k] C)
            (tensorTensorTensorComm k S C S C (y ⊗ₜ z))) := by
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
      | tmul s c =>
        induction z using _root_.TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz']
        | tmul s' c' =>
          simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
          rw [hs s' c', tmul_smul, smul_tmul']
          congr 1
          rw [smul_tmul', smul_eq_mul, mul_comm]
    have e2 (y z : S ⊗[k] C) : (LinearMap.mul' k T).rTensor (C ⊗[k] C)
        (tensorTensorTensorComm k T C T C (φ.hom.toLinearMap.rTensor C y ⊗ₜ
          φ.hom.toLinearMap.rTensor C z)) = φ.hom.toLinearMap.rTensor (C ⊗[k] C)
        ((LinearMap.mul' k S).rTensor (C ⊗[k] C)
          (tensorTensorTensorComm k S C S C (y ⊗ₜ z))) := by
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp only [map_zero, zero_tmul]
      | add y y' hy hy' => simp only [map_add, add_tmul, hy, hy']
      | tmul s c =>
        induction z using _root_.TensorProduct.induction_on with
        | zero =>
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_zero, tmul_zero]
        | add z z' hz hz' => simp only [map_add, tmul_add, hz, hz']
        | tmul s' c' => simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          tensorTensorTensorComm_tmul, LinearMap.mul'_apply, map_mul]
    obtain ⟨g, h1, h2⟩ := g
    have h2' : (comul (R := k) (A := C)).lTensor S g = (LinearMap.mul' k S).rTensor (C ⊗[k] C)
        (tensorTensorTensorComm k S C S C (g ⊗ₜ g)) :=
      (TensorProduct.AlgebraTensorModule.distribBaseChange k S C C).injective
        ((hΔ S g).symm.trans (h2.trans (hm S g g)))
    refine ⟨(e1 g).trans (by rw [h1, map_one]), (hΔ T _).trans (Eq.trans ?_ (hm T _ _).symm)⟩
    rw [← LinearMap.comp_apply (comul.lTensor T), LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h2', ← e2]⟩
  map_id S := by ext g; exact LinearMap.rTensor_id_apply C S g.1
  map_comp φ ψ := by
    ext g
    exact LinearMap.rTensor_comp_apply (M := C) (g := ψ.hom.toLinearMap)
      (f := φ.hom.toLinearMap) g.1

variable [IsCocomm k C]

/-- The comparison `ρ : cSpec(C) → Spec(C^∨)` on discrete algebras: a grouplike `g ∈ S ⊗ C` goes
to the algebra map `C^∨ = Hom(C, k) → S`, `φ ↦ (id ⊗ φ) g`, from the convolution algebra.
See more: Lurie, Elliptic Cohomology II, §1.5.2, unnumbered, prose.
Catalogue: ht-con-comparison-map-from-the-cospectrum-to-the-spectrum-of-the-du. -/
noncomputable def cospectrumToSpecDual :
    cospectrum k C ⟶ coyoneda.obj (Opposite.op (CommAlgCat.of k (WithConv (C →ₗ[k] k)))) where
  app S := TypeCat.ofHom fun g => CommAlgCat.ofHom <| AlgHom.ofLinearMap
    { toFun := fun φ => _root_.TensorProduct.rid k S (φ.ofConv.lTensor S g.1)
      map_add' := fun φ ψ => by simp only [WithConv.ofConv_add, LinearMap.lTensor_add,
        LinearMap.add_apply, map_add]
      map_smul' := fun r φ => by simp only [WithConv.ofConv_smul, LinearMap.lTensor_smul,
        LinearMap.smul_apply, map_smul, RingHom.id_apply] }
    (by
      have hε (y : S ⊗[k] C) : counit (R := S) y =
          _root_.TensorProduct.rid k S ((counit (R := k) (A := C)).lTensor S y) := by
        induction y using _root_.TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul s c => rfl
        | add y z hy hz => simp only [map_add, hy, hz]
      change _root_.TensorProduct.rid k S ((Algebra.linearMap k k ∘ₗ counit).lTensor S g.1) = 1
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply,
        show Algebra.linearMap k k = LinearMap.id from LinearMap.ext fun _ => rfl,
        LinearMap.lTensor_id, LinearMap.id_apply, ← hε, g.2.counit_eq_one])
    (fun φ ψ => by
      let D := TensorProduct.AlgebraTensorModule.distribBaseChange k S C C
      have hs (s : S) (c : C) : s ⊗ₜ[k] c = s • ((1 : S) ⊗ₜ[k] c) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hΔ (y : S ⊗[k] C) : comul (R := S) y = D ((comul (R := k) (A := C)).lTensor S y) := by
        induction y using _root_.TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add y z hy hz => simp only [map_add, hy, hz]
        | tmul s c =>
          rw [TensorProduct.comul_def, LinearMap.comp_apply,
            TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.lTensor_tmul]
          generalize comul (R := k) c = w
          induction w using _root_.TensorProduct.induction_on with
          | zero => simp only [tmul_zero, map_zero]
          | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
          | tmul c₁ c₂ =>
            simp only [D, CommSemiring.comul_apply, LinearEquiv.coe_coe,
              TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
              TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
            rw [hs s c₂, tmul_smul, smul_tmul']
            congr 1
            rw [smul_tmul', smul_eq_mul, mul_one]
      have hm (y z : S ⊗[k] C) : y ⊗ₜ[S] z =
          D ((LinearMap.mul' k S).rTensor (C ⊗[k] C)
            (tensorTensorTensorComm k S C S C (y ⊗ₜ z))) := by
        induction y using _root_.TensorProduct.induction_on with
        | zero => simp only [zero_tmul, map_zero]
        | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
        | tmul s c =>
          induction z using _root_.TensorProduct.induction_on with
          | zero => simp only [tmul_zero, map_zero]
          | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz']
          | tmul s' c' =>
            simp only [D, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
              LinearMap.mul'_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
            rw [hs s' c', tmul_smul, smul_tmul']
            congr 1
            rw [smul_tmul', smul_eq_mul, mul_comm]
      have key (y z : S ⊗[k] C) : _root_.TensorProduct.rid k S ((LinearMap.mul' k k).lTensor S
          ((_root_.TensorProduct.map φ.ofConv ψ.ofConv).lTensor S
            ((LinearMap.mul' k S).rTensor (C ⊗[k] C)
              (tensorTensorTensorComm k S C S C (y ⊗ₜ z))))) =
          _root_.TensorProduct.rid k S (φ.ofConv.lTensor S y) *
            _root_.TensorProduct.rid k S (ψ.ofConv.lTensor S z) := by
        induction y using _root_.TensorProduct.induction_on with
        | zero => simp only [zero_tmul, map_zero, zero_mul]
        | add y y' hy hy' => simp only [map_add, add_tmul, hy, hy', add_mul]
        | tmul s c =>
          induction z using _root_.TensorProduct.induction_on with
          | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul, rid_tmul, mul_zero]
          | add z z' hz hz' => simp only [map_add, tmul_add, hz, hz', mul_add]
          | tmul s' c' =>
            simp only [tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
              LinearMap.mul'_apply, LinearMap.lTensor_tmul, map_tmul, rid_tmul, Algebra.smul_def,
              map_mul]
            ring
      have h2 : (comul (R := k) (A := C)).lTensor S g.1 = (LinearMap.mul' k S).rTensor
          (C ⊗[k] C) (tensorTensorTensorComm k S C S C (g.1 ⊗ₜ g.1)) :=
        D.injective ((hΔ g.1).symm.trans (g.2.comul_eq_tmul_self.trans (hm g.1 g.1)))
      change _root_.TensorProduct.rid k S ((LinearMap.mul' k k ∘ₗ
        _root_.TensorProduct.map φ.ofConv ψ.ofConv ∘ₗ comul).lTensor S g.1) = _
      rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, h2]
      exact key g.1 g.1)
  naturality S T φ := by
    ext g
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change _root_.TensorProduct.rid k T (x.ofConv.lTensor T (φ.hom.toLinearMap.rTensor C g.1)) =
      φ.hom (_root_.TensorProduct.rid k S (x.ofConv.lTensor S g.1))
    generalize g.1 = y
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s c => simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      LinearMap.lTensor_tmul, rid_tmul, map_smul]
    | add y z hy hz => simp only [map_add, hy, hz]

end Coalgebra

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- `cSpec(C)` of a flat coalgebra `C` over a connective `E∞`-ring `R`, on discrete `R`-algebras:
`S ↦ GLike(S ⊗_{π₀R} π₀C)` (`S ⊗_R C` is discrete, `π₀C` flat).
See more: Lurie, Elliptic Cohomology II, Construction 1.5.4.
Catalogue: ht-con-cospectrum-of-a-coalgebra-2. -/
def FlatCoalgebra.cospectrum {R : EInfinityRingSpace P} (C : R.FlatCoalgebra) :
    CommAlgCat.{u} C.pi0Ring.ring ⥤ Type u :=
  Coalgebra.cospectrum C.pi0Ring.ring C.coalg.obj

end EInfinityRingSpace
