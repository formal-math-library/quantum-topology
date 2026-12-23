import Canon.Lemmas.Checks.AmpleSections.Extension
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleOperations
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorSections

/-!
# Tensor products of quasi-coherent modules with a line bundle

Over an affine open where a line bundle `L` has a generator `e`, the sections of `M ⊗ L` are
uniquely the products `m ⊗ e`. So tensoring with `L` is exact on quasi-coherent modules and keeps
coherence, and the product with a section `s` of `L`, as a map `M ⟶ M ⊗ L`, is an isomorphism near
the points where `s` has no zero.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.lineTwist`: the functor.
* `AlgebraicGeometry.Scheme.Modules.preservesHomology_lineTwist`: it is exact.
* `AlgebraicGeometry.Scheme.Modules.sectionProduct`: the product with a section.
* `AlgebraicGeometry.Scheme.Modules.sectionProduct_app`: on sections it is `m ↦ m ⊗ s`.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open ClassicalLanglands.CurveBridge (tensorMap_app_tmul)

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N L : X.Modules}

/-- Over an affine open with a generator `e` of `L` the sections of `M ⊗ L` are uniquely the
products with `e`. -/
theorem bijective_tmul_generator [M.IsQuasicoherent] [L.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {e : Γ(L, U)} (he : IsGenerator L e) :
    Function.Bijective fun m : Γ(M, U) => tmul m e := by
  have h := he U le_rfl
  simp only [res_self] at h
  let φ : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(L, U) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ e) h
  convert! (bijective_tmulLinear (M := M) (N := L) hU).comp
    ((TensorProduct.rid Γ(X, U) Γ(M, U)).symm ≪≫ₗ φ.lTensor Γ(M, U)).bijective using 1
  funext m
  show _ = tmulLinear M L U (m ⊗ₜ[Γ(X, U)] ((1 : Γ(X, U)) • e))
  rw [one_smul]
  rfl

section Functor

variable (L) in
/-- `M ↦ M ⊗ L` on quasi-coherent modules. -/
def lineTwist [L.IsQuasicoherent] :
    (qcProp X).FullSubcategory ⥤ (qcProp X).FullSubcategory :=
  (qcProp X).lift ((qcProp X).ι ⋙ (tensorFunctor X).flip.obj L)
    fun M => isQuasicoherent_tensorObj M.obj L

instance [L.IsQuasicoherent] : (lineTwist L).Additive where
  map_add {M N f g} := InducedCategory.hom_ext <| tensorObj_hom_ext fun U m l => by
    refine (tensorMap_app_tmul (f + g).hom (𝟙 L) m l).trans ?_
    refine (add_tmul_left (f.hom.app U m) (g.hom.app U m) _).trans ?_
    exact congrArg₂ (· + ·) (tensorMap_app_tmul f.hom (𝟙 L) m l).symm
      (tensorMap_app_tmul g.hom (𝟙 L) m l).symm

/-- Tensoring with a line bundle is exact on quasi-coherent modules. -/
theorem exact_map_lineTwist [L.IsQuasicoherent] (hL : L.IsInvertible)
    {S : ShortComplex (qcProp X).FullSubcategory} (hS : S.Exact) :
    (S.map (lineTwist L)).Exact := by
  choose U hxU e he using hL.exists_isGenerator
  refine exact_of_exact_affineSections U (top_unique fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) ?_
  rintro W hW ⟨x, h⟩
  have he' := (he x).res h
  refine (ShortComplex.ab_exact_iff _).2 fun y hy => ?_
  obtain ⟨m, rfl⟩ := (bijective_tmul_generator (M := S.X₂.obj) hW he').2 y
  have hm : S.g.hom.app W m = 0 := (bijective_tmul_generator (M := S.X₃.obj) hW he').1 <| by
    refine Eq.trans ?_ (Checks.AmpleSections.zero_tmul _).symm
    exact (tensorMap_app_tmul S.g.hom (𝟙 L) m _).symm.trans hy
  obtain ⟨n, hn⟩ := (ShortComplex.ab_exact_iff _).1 (exact_affineSections hW hS) m hm
  exact ⟨tmul n (L.res h (e x)), (tensorMap_app_tmul S.f.hom (𝟙 L) n _).trans
    (congrArg (fun t => tmul t _) hn)⟩

/-- Tensoring with a line bundle preserves homology. -/
theorem preservesHomology_lineTwist [L.IsQuasicoherent] (hL : L.IsInvertible) :
    (lineTwist L).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ h => exact_map_lineTwist hL h

end Functor

/-- The tensor product of a coherent module with a line bundle is coherent. -/
theorem coherent_tensorObj (hM : coherent M) (hL : L.IsInvertible) : coherent (tensorObj M L) := by
  have := hM.1
  have := hL.isQuasicoherent
  refine ⟨isQuasicoherent_tensorObj M L, fun U hU => ?_⟩
  have := hM.2 U hU
  have := hL.invertible_sections hU
  exact Module.Finite.of_surjective (tmulLinear M L U) (bijective_tmulLinear hU).2

/-- The tensor product with a line bundle vanishes where the module does. -/
theorem IsZeroAt.tensorObj [M.IsQuasicoherent] (hL : L.IsInvertible) {x : X} (h : IsZeroAt M x) :
    IsZeroAt (tensorObj M L) x := by
  have := hL.isQuasicoherent
  have := isQuasicoherent_tensorObj M L
  obtain ⟨U, hU, hx, -, e, he⟩ :=
    Checks.AmpleSections.exists_isAffineOpen_isGenerator hL (W := ⊤) (x := x) trivial
  rw [isZeroAt_iff_notMem_support hU hx, Module.notMem_support_iff'] at h ⊢
  intro t
  obtain ⟨m, rfl⟩ := (bijective_tmul_generator hU he).2 t
  obtain ⟨r, hr, hm⟩ := h m
  exact ⟨r, hr, by rw [← smul_tmul_left, hm, Checks.AmpleSections.zero_tmul]⟩

/-! ### The product with a section -/

variable (M) in
/-- The product with a section of `L`, as a map `M ⟶ M ⊗ L`. -/
def sectionProduct (s : Γ(L, ⊤)) : M ⟶ tensorObj M L :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := M.val.obj U) (Y := (tensorObj M L).val.obj U)
      { toFun := fun m : Γ(M, U.unop) => tmul m (L.res le_top s)
        map_add' := fun m m' => add_tmul_left m m' _
        map_smul' := fun r m => smul_tmul_left r m _ }
     naturality := fun {U _} i => ModuleCat.hom_ext <| LinearMap.ext fun (m : Γ(M, U.unop)) =>
      ((res_tmul i.unop.le m (L.res le_top s)).trans
        (congrArg (tmul _) (res_res le_top i.unop.le s))).symm }⟩

theorem sectionProduct_app (s : Γ(L, ⊤)) {U : X.Opens} (m : Γ(M, U)) :
    (sectionProduct M s).app U m = tmul m (L.res le_top s) :=
  rfl

/-- Near a point where a section of `L` has no zero, the product with it is bijective on
sections. -/
theorem exists_bijective_sectionProduct [M.IsQuasicoherent] (hL : L.IsInvertible) {s : Γ(L, ⊤)}
    {x : X} (hx : x ∈ nonvanishingLocus L s) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ Function.Bijective ((sectionProduct M s).app U) := by
  have := hL.isQuasicoherent
  obtain ⟨U, hU, hxU, -, e, he⟩ :=
    Checks.AmpleSections.exists_isAffineOpen_isGenerator hL (W := ⊤) (x := x) trivial
  obtain ⟨f, hf⟩ := (he U le_rfl).2 (L.res le_top s)
  replace hf : L.res le_top s = f • e := hf.symm.trans (by rw [res_self])
  refine ⟨X.basicOpen f, hU.basicOpen f, (StatementNotions.mem_nonvanishingLocus_iff he hf hxU).1 hx,
    bijective_tmul_generator (hU.basicOpen f) ?_⟩
  rw [← res_res le_top (X.basicOpen_le f), hf, res_smul]
  exact (he.res _).smul (X.toRingedSpace.isUnit_res_basicOpen f)

end AlgebraicGeometry.Scheme.Modules
