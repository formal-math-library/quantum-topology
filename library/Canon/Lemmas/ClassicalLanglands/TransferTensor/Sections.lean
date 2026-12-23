/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorSections
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Basic

/-!
# Maps out of the transfer bimodule tensored with the canonical bundles

Natural additive maps on the sections of `ω_Y ⊗ D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹` are determined by their
values at the sections `η ⊗ φ ⊗ l`.

## Main results

* `ClassicalLanglands.formTransfer_ext_sections`: two such maps agree if they do at `η ⊗ φ ⊗ l`.
* `ClassicalLanglands.FormTransferEquiv.sections_apply_eq`: the same for the endomorphisms of two
  bimodules whose sheaf is identified with the tensor product.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge (toSheafify_app_eq)

/-- Two natural additive maps on the sections of a tensor product agree if they do on products of
sections. -/
theorem tensorObj_ext_sections {X : Scheme.{u}} {M N Q : X.Modules} {U : X.Opens}
    (φ ψ : ∀ V : X.Opens, V ≤ U → (Γ(tensorObj M N, V) →+ Γ(Q, V)))
    (hφ : ∀ (V W : X.Opens) (h : V ≤ U) (i : W ≤ V) (y : Γ(tensorObj M N, V)),
      sectionRes Q i (φ V h y) = φ W (i.trans h) (sectionRes _ i y))
    (hψ : ∀ (V W : X.Opens) (h : V ≤ U) (i : W ≤ V) (y : Γ(tensorObj M N, V)),
      sectionRes Q i (ψ V h y) = ψ W (i.trans h) (sectionRes _ i y))
    (he : ∀ (V : X.Opens) (h : V ≤ U) (m : Γ(M, V)) (n : Γ(N, V)),
      φ V h (tmul m n) = ψ V h (tmul m n))
    (y : Γ(tensorObj M N, U)) : φ U le_rfl y = ψ U le_rfl y := by
  let P := MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val
  refine TopCat.Presheaf.IsSheaf.section_ext Q.isSheaf fun x hx => ?_
  obtain ⟨V, i, ⟨z, hz⟩, hxV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) (U := op U) y x hx
  refine ⟨V, i.le, hxV, (hφ U V le_rfl i.le y).trans (Eq.trans ?_ (hψ U V le_rfl i.le y).symm)⟩
  have hy : sectionRes (tensorObj M N) i.le y = tmulLinear M N V z :=
    hz.symm.trans (toSheafify_app_eq P V z).symm
  let a : TensorProduct Γ(X, V) Γ(M, V) Γ(N, V) →+ Γ(Q, V) :=
    (φ V i.le).comp (tmulLinear M N V).toAddMonoidHom
  let b : TensorProduct Γ(X, V) Γ(M, V) Γ(N, V) →+ Γ(Q, V) :=
    (ψ V i.le).comp (tmulLinear M N V).toAddMonoidHom
  have key (z : TensorProduct Γ(X, V) Γ(M, V) Γ(N, V)) : a z = b z := by
    induction z using TensorProduct.induction_on with
    | zero => exact a.map_zero.trans b.map_zero.symm
    | tmul m n => exact he V i.le m n
    | add y z hy hz =>
      exact (a.map_add y z).trans ((congrArg₂ (· + ·) hy hz).trans (b.map_add y z).symm)
  exact (congrArg (φ V i.le) hy).trans ((key z).trans (congrArg (ψ V i.le) hy).symm)

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

open AlgebraicGeometry.Scheme.Modules (sectionRes)

section

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y ⟶ Y'}

/-- Two natural additive maps on the sections of `ω_Y ⊗ D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹` agree if they do on
the sections `η ⊗ t ⊗ l`. -/
theorem formTransfer_ext_sections {N : Y.left.Modules} {U : Y.left.Opens}
    (φ ψ : ∀ V : Y.left.Opens, V ≤ U → (Γ(formTransfer f, V) →+ Γ(N, V)))
    (hφ : ∀ (V W : Y.left.Opens) (h : V ≤ U) (i : W ≤ V) (y : Γ(formTransfer f, V)),
      sectionRes N i (φ V h y) = φ W (i.trans h) (sectionRes _ i y))
    (hψ : ∀ (V W : Y.left.Opens) (h : V ≤ U) (i : W ≤ V) (y : Γ(formTransfer f, V)),
      sectionRes N i (ψ V h y) = ψ W (i.trans h) (sectionRes _ i y))
    (he : ∀ (V : Y.left.Opens) (h : V ≤ U) (B : Y'.left.Opens) (hB : V ≤ f.left ⁻¹ᵁ B)
      (η : TopForm Y V) (t : (functionSetting f).operators V) (l : FormDual Y' B),
      φ V h (formTransferTmul hB η t l) = ψ V h (formTransferTmul hB η t l))
    (y : Γ(formTransfer f, U)) : φ U le_rfl y = ψ U le_rfl y := by
  refine Scheme.Modules.tensorObj_ext_sections φ ψ hφ hψ (fun V h η n => ?_) y
  let T := transferOverStructure f
  let K : Y.left.Modules := T.sheafTensorOnSheaves.obj (Scheme.Modules.dual (topFormSheaf Y'))
  let τ (W : Y.left.Opens) (i : W ≤ V) : Γ(K, W) →+ Γ(formTransfer f, W) :=
    AddMonoidHom.mk' (fun z : Γ(K, W) => Scheme.Modules.tmul (sectionRes (topFormSheaf Y) i η) z)
      fun z z' => Scheme.Modules.tmul_add_right _ z z'
  have hτ (W W' : Y.left.Opens) (i : W ≤ V) (j : W' ≤ W) (z : Γ(K, W)) :
      sectionRes (formTransfer f) j (τ W i z) = τ W' (j.trans i) (sectionRes K j z) :=
    (Scheme.Modules.res_tmul j _ z).trans (congrArg (Scheme.Modules.tmul · (sectionRes K j z))
      (Scheme.Modules.sectionRes_sectionRes (topFormSheaf Y) i j η))
  have hη : sectionRes (topFormSheaf Y) le_rfl η = η := rfl
  have key := T.sheafTensor_hom_ext_sections (M := Scheme.Modules.dual (topFormSheaf Y')) (N := N)
    (U := V) (fun W i => (φ W (i.trans h)).comp (τ W i)) (fun W i => (ψ W (i.trans h)).comp (τ W i))
    (fun W W' i j z => (hφ W W' _ j _).trans (congrArg (φ W' _) (hτ W W' i j z)))
    (fun W W' i j z => (hψ W W' _ j _).trans (congrArg (ψ W' _) (hτ W W' i j z)))
    (fun W i B t l => he W (i.trans h) B.1 B.2 _ t l) n
  exact key

namespace FormTransferEquiv

variable {T T' : TransferBimodules f} (e : FormTransferEquiv T) (e' : FormTransferEquiv T')

/-- The identification of the sections of the two bimodules. -/
def sections (U : Y.left.Opens) : T.carrier.obj (op U) ≃+ T'.carrier.obj (op U) :=
  (e.equiv U).symm.trans (e'.equiv U)

theorem sections_equiv (U : Y.left.Opens) (z : Γ(formTransfer f, U)) :
    e.sections e' U (e.equiv U z) = e'.equiv U z :=
  congrArg (e'.equiv U) ((e.equiv U).symm_apply_apply z)

theorem restrict_symm {U W : Y.left.Opens} (i : W ≤ U) (x : T.carrier.obj (op U)) :
    sectionRes (formTransfer f) i ((e.equiv U).symm x) =
      (e.equiv W).symm (T.res (homOfLE i) x) := by
  refine (e.equiv W).injective ((e.map_restrict i _).trans ?_)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem sections_res {U W : Y.left.Opens} (i : W ≤ U) (x : T.carrier.obj (op U)) :
    e.sections e' W (T.res (homOfLE i) x) = T'.res (homOfLE i) (e.sections e' U x) := by
  obtain ⟨z, rfl⟩ := (e.equiv U).surjective x
  rw [← e.map_restrict, sections_equiv, sections_equiv, e'.map_restrict]

include e in
/-- Sections of the bimodule agree if they agree near every point. -/
theorem ext_nhds {U : Y.left.Opens} {x y : T.carrier.obj (op U)}
    (h : ∀ p ∈ U, ∃ (W : Y.left.Opens) (i : W ≤ U), p ∈ W ∧
      T.res (homOfLE i) x = T.res (homOfLE i) y) : x = y := by
  refine (e.equiv U).symm.injective (TopCat.Presheaf.IsSheaf.section_ext (formTransfer f).isSheaf
    fun p hp => ?_)
  obtain ⟨W, i, hpW, hW⟩ := h p hp
  exact ⟨W, i, hpW, (e.restrict_symm i x).trans
    ((congrArg _ hW).trans (e.restrict_symm i y).symm)⟩

/-- Natural endomorphisms of the two bimodules correspond if they do on the sections
`η ⊗ t ⊗ l`. -/
theorem sections_apply_eq {U : Y.left.Opens}
    (α : ∀ W : Y.left.Opens, W ≤ U → (T.carrier.obj (op W) →+ T.carrier.obj (op W)))
    (α' : ∀ W : Y.left.Opens, W ≤ U → (T'.carrier.obj (op W) →+ T'.carrier.obj (op W)))
    (hα : ∀ (V W : Y.left.Opens) (h : V ≤ U) (i : W ≤ V) x,
      T.res (homOfLE i) (α V h x) = α W (i.trans h) (T.res (homOfLE i) x))
    (hα' : ∀ (V W : Y.left.Opens) (h : V ≤ U) (i : W ≤ V) x,
      T'.res (homOfLE i) (α' V h x) = α' W (i.trans h) (T'.res (homOfLE i) x))
    (he : ∀ (V : Y.left.Opens) (h : V ≤ U) (B : Y'.left.Opens) (hB : V ≤ f.left ⁻¹ᵁ B)
      (η : TopForm Y V) (t : (functionSetting f).operators V) (l : FormDual Y' B),
      e.sections e' V (α V h (e.equiv V (formTransferTmul hB η t l))) =
        α' V h (e'.equiv V (formTransferTmul hB η t l)))
    (x : T.carrier.obj (op U)) :
    e.sections e' U (α U le_rfl x) = α' U le_rfl (e.sections e' U x) := by
  obtain ⟨z, rfl⟩ := (e.equiv U).surjective x
  rw [sections_equiv]
  refine (e'.equiv U).symm.injective ?_
  let φ (V : Y.left.Opens) (h : V ≤ U) : Γ(formTransfer f, V) →+ Γ(formTransfer f, V) :=
    (e.equiv V).symm.toAddMonoidHom.comp ((α V h).comp (e.equiv V).toAddMonoidHom)
  let ψ (V : Y.left.Opens) (h : V ≤ U) : Γ(formTransfer f, V) →+ Γ(formTransfer f, V) :=
    (e'.equiv V).symm.toAddMonoidHom.comp ((α' V h).comp (e'.equiv V).toAddMonoidHom)
  refine (AddEquiv.symm_apply_apply _ _).trans (formTransfer_ext_sections φ ψ
    (fun V W h i y => ?_) (fun V W h i y => ?_) (fun V h B hB η t l => ?_) z)
  · refine (e.restrict_symm i _).trans (congrArg _ ((hα V W h i _).trans ?_))
    exact congrArg _ (e.map_restrict i y).symm
  · refine (e'.restrict_symm i _).trans (congrArg _ ((hα' V W h i _).trans ?_))
    exact congrArg _ (e'.map_restrict i y).symm
  · exact (AddEquiv.symm_apply_apply _ _).symm.trans
      (congrArg (e'.equiv V).symm (he V h B hB η t l))

end FormTransferEquiv

end

end ClassicalLanglands
