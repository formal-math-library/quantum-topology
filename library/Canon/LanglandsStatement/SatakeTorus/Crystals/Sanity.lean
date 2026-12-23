import Canon.LanglandsStatement.SatakeTorus.Crystals
import Canon.Lemmas.FurtherTheory.SatakeTorus.AffineModules
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tests for crystals

* The free constant families are quasi-coherent on every functor, so crystals
  (`exists_quasicoherentModule_free`, `freeCrystal`).
* The family of reduced quotients exists (`reducedModules`) and no family with these values is
  one: along `ℚ → ℚ[ε]` the base change is `ℚ[ε]`, the value is `ℚ`
  (`not_isCartesian_of_reducedValues`).
* On `Spec B` quasi-coherent modules are the `B`-modules (`quasicoherentModule_affine_maps`,
  `quasicoherentModule_affine_values`).
* On the point, over a field, crystals are vector spaces, by their values at the base
  (`bijective_valueMap_base`, `exists_value_base`).
* The value at a point is the base change of the value at any point mapping to it, so two maps
  that agree modulo nilpotents give isomorphic base changes (`parallelTransport`).
-/

noncomputable section

universe u w

open CategoryTheory Opposite TensorProduct DualNumber
open scoped ChangeOfRings

namespace StatementNotions.SatakeTorus.CrystalsSanity

section Rings

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The adjoint map sends `s ⊗ m` to `s` times the image of `m`. -/
theorem adjunct_tmul {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (φ : M ⟶ (ModuleCat.restrictScalars f).obj N) (s : S) (m : M) :
    (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm φ).hom (s ⊗ₜ[R,f] m) =
      s • (show N from φ.hom m) := by
  rfl

variable (ι : Type u)

/-- The map of free modules given by a map of rings. -/
def freeMap : ModuleCat.of R (ι →₀ R) ⟶
    (ModuleCat.restrictScalars f).obj (ModuleCat.of S (ι →₀ S)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj (ModuleCat.of S (ι →₀ S)))
    { toFun := fun v => Finsupp.mapRange f (map_zero f) v
      map_add' := fun v w => Finsupp.mapRange_add (map_add f) v w
      map_smul' := fun r v => Finsupp.ext fun i => by
        show f ((r • v) i) = (f r • Finsupp.mapRange f (map_zero f) v) i
        simp }

theorem freeMap_single (i : ι) (r : R) :
    (freeMap f ι).hom (Finsupp.single i r) = (Finsupp.single i (f r) : ι →₀ S) :=
  Finsupp.mapRange_single (hf := map_zero f)

/-- Free modules are sent to free modules by extension of scalars. -/
theorem bijective_adjunct_freeMap :
    Function.Bijective
      (((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (freeMap f ι)).hom := by
  let P := (ModuleCat.extendScalars f).obj (ModuleCat.of R (ι →₀ R))
  let inv : (ι →₀ S) →ₗ[S] P :=
    Finsupp.linearCombination S fun i => ((1 : S) ⊗ₜ[R,f] Finsupp.single i (1 : R) : P)
  set e := ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (freeMap f ι)
  have he : ∀ (s : S) i r, e.hom ((s ⊗ₜ[R,f] Finsupp.single i r : P)) =
      (Finsupp.single i (s * f r) : ι →₀ S) := fun s i r => by
    refine (adjunct_tmul f (freeMap f ι) s _).trans ?_
    rw [freeMap_single]
    exact Finsupp.smul_single _ _ _
  have hi : ∀ i s, inv (Finsupp.single i s) = (s ⊗ₜ[R,f] Finsupp.single i (1 : R) : P) :=
    fun i s => by
      refine (Finsupp.linearCombination_single S s i).trans ?_
      refine (ModuleCat.ExtendScalars.smul_tmul f s 1 _).trans ?_
      exact congrArg (fun t : S => (t ⊗ₜ[R,f] Finsupp.single i (1 : R) : P)) (mul_one s)
  constructor
  · refine Function.LeftInverse.injective (g := inv) fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact (congrArg inv (map_zero _)).trans (map_zero inv)
    | add a b ha hb =>
      exact (congrArg inv (map_add _ a b)).trans
        ((map_add inv _ _).trans (congrArg₂ (· + ·) ha hb))
    | tmul s v =>
      change S at s
      change ι →₀ R at v
      induction v using Finsupp.induction_linear with
      | zero =>
        erw [TensorProduct.tmul_zero]
        exact (congrArg inv (map_zero e.hom)).trans (map_zero inv)
      | add v w hv hw =>
        erw [TensorProduct.tmul_add]
        exact (congrArg inv (map_add _ _ _)).trans
          ((map_add inv _ _).trans (congrArg₂ (· + ·) hv hw))
      | single i r =>
        refine (congrArg inv (he s i r)).trans ((hi i _).trans ?_)
        let := Module.compHom S f
        change ((s : S) * f r) ⊗ₜ[R] (Finsupp.single i (1 : R)) = (s : S) ⊗ₜ[R] Finsupp.single i r
        have h : (s : S) * f r = r • (s : S) := mul_comm _ _
        rw [h]
        refine (TensorProduct.smul_tmul r (s : S) (Finsupp.single i (1 : R))).trans ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · refine Function.RightInverse.surjective (g := inv) fun v => ?_
    change ι →₀ S at v
    induction v using Finsupp.induction_linear with
    | zero => exact (congrArg e.hom (map_zero inv)).trans (map_zero _)
    | add v w hv hw =>
      exact (congrArg e.hom (map_add inv v w)).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) hv hw))
    | single i s =>
      refine (congrArg e.hom (hi i s)).trans ((he s i 1).trans ?_)
      rw [map_one, mul_one]

end Rings

variable {k : Type u} [CommRing k] (F : CommAlgCat.{u} k ⥤ Type w)

/-- The free constant family on a type. -/
def freeModules (G : CommAlgCat.{u} k ⥤ Type w) (ι : Type u) : AffineModules G where
  obj X := (ModuleCat.of ((affineRing G).obj X) (ι →₀ (affineRing G).obj X) :)
  map {X Y} f := freeMap ((affineRing G).map f).hom ι
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
    exact congrArg (fun φ : (affineRing G).obj X ⟶ (affineRing G).obj X =>
      φ.hom ((v : ι →₀ (affineRing G).obj X) i)) ((affineRing G).map_id X)
  map_comp {X Y Z} f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
    exact congrArg (fun φ : (affineRing G).obj X ⟶ (affineRing G).obj Z =>
      φ.hom ((v : ι →₀ (affineRing G).obj X) i)) ((affineRing G).map_comp f g)

/-- On every functor the free constant family is quasi-coherent. -/
theorem isCartesian_freeModules (G : CommAlgCat.{u} k ⥤ Type w) (ι : Type u) : IsCartesianModule G (freeModules G ι) := fun _ _ _ =>
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_adjunct_freeMap _ ι)

/-- **Free modules**: a quasi-coherent module of each rank on every functor, with values the free
modules. -/
theorem exists_quasicoherentModule_free (G : CommAlgCat.{u} k ⥤ Type w) (ι : Type u) :
    ∃ A : QuasicoherentModule G, ∀ X,
      Nonempty (A.obj.obj X ≅ (ModuleCat.of ((affineRing G).obj X) (ι →₀ (affineRing G).obj X) :)) :=
  ⟨⟨freeModules G ι, isCartesian_freeModules G ι⟩, fun _ => ⟨Iso.refl _⟩⟩

/-- The constant crystal of rank `ι`. -/
def freeCrystal (ι : Type u) : Crystal F :=
  ⟨freeModules _ ι, isCartesian_freeModules _ ι⟩

/-- **Parallel transport**: two maps of algebras carrying a point to one point, as maps agreeing
modulo nilpotents do, have isomorphic base changes of the value there. -/
theorem parallelTransport (A : Crystal F) {R S : CommAlgCat.{u} k}
    {y : F.obj ((CommAlgCat.nilradicalReduction k).obj R)}
    {z : F.obj ((CommAlgCat.nilradicalReduction k).obj S)} (f g : R ⟶ S)
    (hf : F.map ((CommAlgCat.nilradicalReduction k).map f) y = z)
    (hg : F.map ((CommAlgCat.nilradicalReduction k).map g) y = z) :
    Nonempty ((ModuleCat.extendScalars f.hom.toRingHom).obj (A.value R y) ≅
      (ModuleCat.extendScalars g.hom.toRingHom).obj (A.value R y)) := by
  have base : ∀ h : R ⟶ S, F.map ((CommAlgCat.nilradicalReduction k).map h) y = z →
      Nonempty ((ModuleCat.extendScalars h.hom.toRingHom).obj (A.value R y) ≅ A.value S z) :=
    fun h hh => by
      let ω : (op (op ⟨R, y⟩) : ((DeRhamPoints F)ᵒᵖ)ᵒᵖ) ⟶ op (op ⟨S, z⟩) :=
        (Quiver.Hom.op (Quiver.Hom.op ⟨h, hh⟩))
      exact ⟨@asIso _ _ _ _ (((ModuleCat.extendRestrictScalarsAdj
        ((pointAlgebra F).map ω).hom).homEquiv _ _).symm (A.obj.map ω)) (A.property ω)⟩
  obtain ⟨e⟩ := base f hf
  obtain ⟨e'⟩ := base g hg
  exact ⟨e ≪≫ e'.symm⟩

/-- The family of reduced quotients `R ↦ R_red`. -/
def reducedModules : PointModules F where
  obj X := (ModuleCat.of ((pointAlgebra F).obj X)
    ((pointAlgebra F).obj X ⧸ nilradical ((pointAlgebra F).obj X)) :)
  map {X Y} f := ModuleCat.ofHom
    (R := (pointAlgebra F).obj X)
    (X := (pointAlgebra F).obj X ⧸ nilradical ((pointAlgebra F).obj X))
    (Y := (ModuleCat.restrictScalars ((pointAlgebra F).map f).hom).obj
      (ModuleCat.of ((pointAlgebra F).obj Y)
        ((pointAlgebra F).obj Y ⧸ nilradical ((pointAlgebra F).obj Y))))
    { toFun := fun v => Ideal.quotientMap _ ((pointAlgebra F).map f).hom
        (fun x hx => Ideal.mem_comap.2 (mem_nilradical.2 ((mem_nilradical.1 hx).map _))) v
      map_add' := map_add _
      map_smul' := fun r v => by
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
        exact congrArg (Ideal.Quotient.mk _) (map_mul _ r v) }
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact congrArg (fun φ : (pointAlgebra F).obj X ⟶ (pointAlgebra F).obj X =>
      Ideal.Quotient.mk (nilradical ((pointAlgebra F).obj X)) (φ.hom v)) ((pointAlgebra F).map_id X)
  map_comp {X Y Z} f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact congrArg (fun φ : (pointAlgebra F).obj X ⟶ (pointAlgebra F).obj Z =>
      Ideal.Quotient.mk (nilradical ((pointAlgebra F).obj Z)) (φ.hom v))
      ((pointAlgebra F).map_comp f g)

/-- **A non-example**: on the point over `ℚ` no family with the values `R_red` is a crystal. -/
theorem not_isCartesian_of_reducedValues :
    ¬ ∃ A : PointModules ((Functor.const (CommAlgCat.{0} ℚ)).obj PUnit.{1}),
      (∀ X, Nonempty (A.obj X ≅ (ModuleCat.of ((pointAlgebra _).obj X)
        ((pointAlgebra _).obj X ⧸ nilradical ((pointAlgebra _).obj X)) :))) ∧
      IsCartesian _ A := by
  rintro ⟨A, hA, h⟩
  let T : CommAlgCat.{0} ℚ ⥤ Type := (Functor.const _).obj PUnit.{1}
  let X : ((DeRhamPoints T)ᵒᵖ)ᵒᵖ := op (op ⟨CommAlgCat.of ℚ ℚ, PUnit.unit⟩)
  let Y : ((DeRhamPoints T)ᵒᵖ)ᵒᵖ := op (op ⟨CommAlgCat.of ℚ (DualNumber ℚ), PUnit.unit⟩)
  let f : X ⟶ Y :=
    Quiver.Hom.op (Quiver.Hom.op ⟨CommAlgCat.ofHom (Algebra.ofId ℚ (DualNumber ℚ)), rfl⟩)
  obtain ⟨eX⟩ := hA X
  obtain ⟨eY⟩ := hA Y
  set φ := ((pointAlgebra T).map f).hom
  let one : (pointAlgebra T).obj X ⧸ nilradical ((pointAlgebra T).obj X) :=
    (Ideal.Quotient.mk (nilradical ℚ) (1 : ℚ) : ℚ ⧸ nilradical ℚ)
  let a : A.obj X := eX.inv.hom one
  let t : (ModuleCat.extendScalars φ).obj (A.obj X) :=
    (ε : DualNumber ℚ) ⊗ₜ[(pointAlgebra T).obj X,φ] a
  have ht : t = 0 := by
    refine ((ConcreteCategory.isIso_iff_bijective _).1 (h f)).1 ?_
    refine ((adjunct_tmul φ _ _ _).trans ?_).trans (map_zero _).symm
    refine eY.toLinearEquiv.injective ((map_smul eY.toLinearEquiv _ _).trans ?_)
    refine Eq.trans ?_ (map_zero _).symm
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
      (eY.toLinearEquiv (show A.obj Y from (A.map f).hom a))
    rw [← hy]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _
      (mem_nilradical.2 ⟨2, ((pow_two (ε : DualNumber ℚ)).trans eps_mul_eps :)⟩))
  have hn : nilradical ℚ = ⊥ := nilradical_eq_zero ℚ
  let L : ℚ ⧸ nilradical ℚ →+* DualNumber ℚ := Ideal.Quotient.lift (nilradical ℚ)
    (algebraMap ℚ (DualNumber ℚ))
    (fun a ha => by rw [hn, Ideal.mem_bot] at ha; rw [ha, map_zero])
  let sndOne : A.obj X ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of (DualNumber ℚ) (DualNumber ℚ)) :=
    eX.hom ≫ ModuleCat.ofHom (R := (pointAlgebra T).obj X)
      (X := (pointAlgebra T).obj X ⧸ nilradical ((pointAlgebra T).obj X))
      (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of (DualNumber ℚ) (DualNumber ℚ)))
      { toFun := fun v => L v
        map_add' := map_add L
        map_smul' := fun r v => by
          obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
          exact map_mul (algebraMap ℚ (DualNumber ℚ)) r v }
  have key := congrArg
    (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm sndOne).hom ht
  rw [map_zero] at key
  have key' : (ε : DualNumber ℚ) * algebraMap ℚ (DualNumber ℚ) 1 = 0 :=
    ((congrArg (fun z => (ε : DualNumber ℚ) * z)
      (show (sndOne.hom a : DualNumber ℚ) = algebraMap ℚ (DualNumber ℚ) 1 from
        congrArg (fun v : ℚ ⧸ nilradical ℚ => L v)
          (eX.toLinearEquiv.apply_symm_apply one))).symm).trans
      ((adjunct_tmul φ sndOne ε a).symm.trans key)
  rw [map_one, mul_one] at key'
  simpa using congrArg TrivSqZeroExt.snd key'

/-- **A non-example**: no quasi-coherent module on the point over `ℚ` has the values `R_red`. -/
theorem not_quasicoherentModule_reducedValues :
    ¬ ∃ A : QuasicoherentModule (CommAlgCat.nilradicalReduction ℚ ⋙
        (Functor.const (CommAlgCat.{0} ℚ)).obj PUnit.{1}),
      ∀ X, Nonempty (A.obj.obj X ≅ (ModuleCat.of ((affineRing _).obj X)
        ((affineRing _).obj X ⧸ nilradical ((affineRing _).obj X)) :)) :=
  fun ⟨A, hA⟩ => not_isCartesian_of_reducedValues ⟨A.obj, hA, A.property⟩

/-- The functor with one point at every algebra. -/
abbrev pointFunctor (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ Type u :=
  (Functor.const _).obj PUnit.{u + 1}

/-- The point over the base ring. -/
abbrev basePoint (k : Type u) [CommRing k] : ((DeRhamPoints (pointFunctor k))ᵒᵖ)ᵒᵖ :=
  op (op ⟨CommAlgCat.of k k, PUnit.unit⟩)

/-- The map from the point over the base ring to any other point. -/
def fromBase (Y : ((DeRhamPoints (pointFunctor k))ᵒᵖ)ᵒᵖ) : basePoint k ⟶ Y :=
  Quiver.Hom.op (Quiver.Hom.op ⟨CommAlgCat.ofHom (Algebra.ofId k Y.unop.unop.1), rfl⟩)

/-- There is one map from the point over the base ring to any other point. -/
theorem eq_fromBase {Y : ((DeRhamPoints (pointFunctor k))ᵒᵖ)ᵒᵖ} (f : basePoint k ⟶ Y) :
    f = fromBase Y := by
  refine Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (CategoryOfElements.ext _ _ _ ?_))
  exact CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)

/-- **On the point crystals are modules over the base**: a map of crystals is the same as a linear
map of the values at the base ring. -/
theorem bijective_valueMap_base (A B : Crystal (pointFunctor k)) :
    Function.Bijective fun φ : A ⟶ B => φ.hom.app (basePoint k) :=
  AffineFunctor.bijective_valueMap_of_initialPoint
    (Limits.IsInitial.ofUniqueHom fromBase fun _ f => eq_fromBase f) A B

/-- **On `Spec B` quasi-coherent modules are `B`-modules, maps**: a map of quasi-coherent modules
on the functor corepresented by `B` is a linear map of the values at the identity of `B`. -/
theorem quasicoherentModule_affine_maps {B : CommAlgCat.{u} k}
    (A C : QuasicoherentModule (coyoneda.obj (op B))) :
    Function.Bijective fun φ : A ⟶ C => φ.hom.app (AffineFunctor.univPoint B) :=
  AffineFunctor.bijective_valueMap_affine A C

/-- **On `Spec B` quasi-coherent modules are `B`-modules, objects**: every `B`-module is the value
at the identity of `B` of one of them. -/
theorem quasicoherentModule_affine_values {B : CommAlgCat.{u} k} (M : ModuleCat.{u} B) :
    ∃ A : QuasicoherentModule (coyoneda.obj (op B)),
      Nonempty (A.obj.obj (AffineFunctor.univPoint B) ≅ M) :=
  AffineFunctor.exists_value_affine M

/-- Over a field every vector space is the value at the base of a crystal on the point, so that
with `bijective_valueMap_base` crystals on the point are the vector spaces. -/
theorem exists_value_base {k : Type u} [Field k] (V : ModuleCat.{u} k) :
    ∃ A : Crystal (pointFunctor k), Nonempty (A.obj.obj (basePoint k) ≅ V) :=
  ⟨freeCrystal (pointFunctor k) (Module.Basis.ofVectorSpaceIndex k V),
    ⟨(Module.Basis.ofVectorSpace k V).repr.symm.toModuleIso⟩⟩


end StatementNotions.SatakeTorus.CrystalsSanity

end
