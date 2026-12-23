import Canon.ClassicalLanglands.ConnectionAlong
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.FormsMap

/-!
# One-forms with values in the trivial bundle

The sections of the bundle associated with the trivial representation are the multiples of the
constant section `1`.  Over an affine open its one-forms are the differentials, and the covariant
derivative of a function is its differential, for every connection.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.oneSection`: the constant section.

## Main results

* `AlgebraicGeometry.SchemeTorsor.bijective_smul_oneSection`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.exists_equiv`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
  KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Unit

variable {Y Y' : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- The constant section of the trivial bundle. -/
def oneSection (U : Y.left.Opens) : Γ(P.associatedBundle (FDComod.unitObj k H), U) :=
  (⟨(1 : totalSections Y.hom P.proj.left U) ⊗ₜ[k] (1 : k),
    one_tmul_mem_equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (FDComod.unitObj k H) rfl U⟩ :
    equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj (FDComod.unitObj k H) U)

/-- The constant section spans the trivial bundle. -/
theorem isSpanning_oneSection (U : Y.left.Opens) :
    P.IsSpanning (FDComod.unitObj k H) fun _ => P.oneSection U := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
  | tmul a c =>
    have h : a ⊗ₜ[k] c = (c • a) • ((1 : totalSections Y.hom P.proj.left U) ⊗ₜ[k] (1 : k)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul, smul_eq_mul,
        mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨0, (Module.finrank_self k).symm ▸ one_pos⟩, rfl⟩)

variable {P} in
/-- The inverse image of the constant section is constant. -/
theorem pullSection_oneSection {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k))) Y'} {f : Y' ⟶ Y} (m : MapOver f Q P) (U : Y.left.Opens) :
    pullSection m (FDComod.unitObj k H) (P.oneSection U) = Q.oneSection (f.left ⁻¹ᵁ U) :=
  Subtype.ext (congrArg (· ⊗ₜ[k] (1 : k)) (map_one (totalPullback Y.hom Y'.hom P.proj.left
    Q.proj.left f.left (Over.w f) m.hom.left (congrArg CommaMorphism.left m.isPullback.w) U)))

/-- The restriction of the constant section is constant. -/
theorem map_oneSection {U U' : Y.left.Opens} (h : U' ≤ U) :
    (P.associatedBundle (FDComod.unitObj k H)).presheaf.map (homOfLE h).op (P.oneSection U) =
      P.oneSection U' :=
  Subtype.ext (congrArg (· ⊗ₜ[k] (1 : k)) (map_one (totalRes Y.hom P.proj.left h)))

/-- **The sections of the trivial bundle are the functions.** -/
theorem bijective_smul_oneSection (U : Y.left.Opens) :
    Function.Bijective fun b : Γ(Y.left, U) => b • P.oneSection U := by
  have : Unique (Fin (Module.finrank k (FDComod.unitObj k H))) := by
    rw [show Module.finrank k (FDComod.unitObj k H) = 1 from Module.finrank_self k]
    infer_instance
  have h := ((isFrame_of_span P (P.isSpanning_oneSection U)) U le_rfl).comp
    (Equiv.funUnique (Fin (Module.finrank k (FDComod.unitObj k H))) Γ(Y.left, U)).symm.bijective
  convert! h using 1
  funext b
  exact (congrArg (b • ·) (P.map_oneSection le_rfl).symm).trans (Fintype.sum_unique fun
    _ : Fin (Module.finrank k (FDComod.unitObj k H)) => b • (P.associatedBundle
      (FDComod.unitObj k H)).presheaf.map (homOfLE le_rfl).op (P.oneSection U)).symm

end Unit

namespace ConnectionAlongFst

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {K : Type u} [CommRing K] {W : (X ⊗ S).left.Opens} [Algebra K Γ((X ⊗ S).left, W)]
  {θ : Ω[Γ((X ⊗ S).left, W)⁄K] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)}

omit [Algebra K Γ((X ⊗ S).left, W)] in
/-- A multiple of the constant section of the neighbourhood is a form exactly when the function
vanishes on the diagonal. -/
theorem exists_formValue_eq_iff
    (x : Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)) :
    (∃ m : Γ(formsModule P (FDComod.unitObj k H), W), formValue (FDComod.unitObj k H) m =
      x • (P.pullback (firstFst X ▷ S)).oneSection _) ↔
        (firstDiag X ▷ S).left.appLE _ W (le_firstDiag_preimage W) x = 0 := by
  let φ := bundleComparison (onDiagonal P) (FDComod.unitObj k H)
  let Φ := (Scheme.Modules.pushforward (firstFst X ▷ S).left).map φ
  let s := (P.pullback (firstFst X ▷ S)).oneSection ((firstFst X ▷ S).left ⁻¹ᵁ W)
  have hδ : (firstDiag X ▷ S).left ≫ (firstFst X ▷ S).left = 𝟙 (X ⊗ S).left := by
    rw [← Over.comp_left, firstDiag_whisker_fst]
    rfl
  have hv : Scheme.Modules.valueAt φ (le_firstDiag_preimage W) s = P.oneSection W :=
    (congrArg _ (pullSection_oneSection (onDiagonal P) _)).trans
      (P.map_oneSection (le_firstDiag_preimage W))
  have key : Φ.app W (x • s) = 0 ↔
      (firstDiag X ▷ S).left.appLE _ W (le_firstDiag_preimage W) x = 0 := by
    rw [Scheme.Modules.pushforward_map_app_eq_zero_iff φ hδ W, Scheme.Modules.valueAt_smul, hv]
    exact ⟨fun h => (P.bijective_smul_oneSection W).1 (h.trans (zero_smul _ _).symm),
      fun h => h ▸ zero_smul _ _⟩
  refine ⟨fun ⟨m, hm⟩ => key.1 (hm ▸ ConcreteCategory.congr_hom (congrArg (fun ψ =>
    Scheme.Modules.Hom.app ψ W) (kernel.condition Φ)) m), fun h => ?_⟩
  have : Mono (ShortComplex.mk (kernel.ι Φ) Φ (kernel.condition _)).f :=
    inferInstanceAs (Mono (kernel.ι _))
  exact Scheme.Modules.exists_app_eq_of_exact (S := .mk (kernel.ι Φ) Φ (kernel.condition _))
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) W (x • s) (key.2 h)

omit [Algebra K Γ((X ⊗ S).left, W)] in
/-- The transport of the constant section is constant. -/
theorem transportSection_oneSection (c : P.ConnectionAlongFst) :
    c.transportSection (FDComod.unitObj k H) (P.oneSection W) =
      (P.pullback (firstFst X ▷ S)).oneSection _ :=
  (congrArg _ (pullSection_oneSection c.transport W)).trans
    ((P.pullback (firstFst X ▷ S)).map_oneSection (preimage_firstSnd_whisker W))

omit [Algebra K Γ((X ⊗ S).left, W)] in
/-- **The constant section is horizontal.** -/
theorem derivativeApp_oneSection (c : P.ConnectionAlongFst) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) :
    c.derivativeApp sA (FDComod.unitObj k H) W (P.oneSection W) = 0 :=
  (c.derivativeApp_eq_zero_iff sA _).2
    ((transportSection_oneSection c).trans (pullSection_oneSection _ W).symm)

/-- **The one-forms with values in the trivial bundle are the differentials**, read on the
neighbourhood as functions, and the derivative of a function is its differential. -/
theorem IsFormsMap.exists_equiv (hθ : IsFormsMap θ) :
    ∃ e : Ω[Γ((X ⊗ S).left, W)⁄K] ≃ₗ[Γ((X ⊗ S).left, W)]
        Γ(formsModule P (FDComod.unitObj k H), W),
      (∀ ω, formValue (FDComod.unitObj k H) (e ω) =
        θ ω • (P.pullback (firstFst X ▷ S)).oneSection _) ∧
      ∀ (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) b,
        e (D K _ b) = c.derivativeApp sA (FDComod.unitObj k H) W (b • P.oneSection W) := by
  let Q := P.pullback (firstFst X ▷ S)
  have hinj := formValue_injective (P := P) (FDComod.unitObj k H) W
  choose e he using fun ω => (exists_formValue_eq_iff (P := P) (θ ω)).2 (hθ.appLE_diag ω)
  have hb : Function.Bijective e := by
    refine ⟨fun ω ω' h => hθ.injective ((Q.bijective_smul_oneSection _).1
      ((he ω).symm.trans ((congrArg _ h).trans (he ω')))), fun m => ?_⟩
    obtain ⟨x, hx⟩ := (Q.bijective_smul_oneSection _).2 (formValue _ m)
    obtain ⟨ω, rfl⟩ := hθ.exists_eq x ((exists_formValue_eq_iff x).1 ⟨m, hx.symm⟩)
    exact ⟨ω, hinj ((he ω).trans hx)⟩
  refine ⟨LinearEquiv.ofBijective
    { toFun := e
      map_add' := fun a b => hinj (by rw [map_add, he, he, he, map_add, add_smul])
      map_smul' := fun b ω => hinj (by
        rw [RingHom.id_apply, formValue_smul, he, he, hθ.smul_eq, mul_smul]) } hb, he,
    fun c A sA b => hinj ?_⟩
  refine (he _).trans ?_
  rw [formValue_derivativeApp, transportSection_smul, pullSection_ofPullback_smul, hθ.D_eq,
    sub_smul, pullSection_oneSection, transportSection_oneSection]

end ConnectionAlongFst

end AlgebraicGeometry.SchemeTorsor
