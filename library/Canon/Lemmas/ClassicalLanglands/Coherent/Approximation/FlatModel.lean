import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.SubringDiagram
import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.ClassicalLanglands.Coherent.Flatness.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Adjoin.Tower

/-!
# Flatness over the base descends to a stage

On affine opens the sections of a module pulled back along a base change of the affine base are
the sections tensored with the new base. So descent of flatness for finite modules over finitely
generated algebras gives descent of flatness for coherent modules to a finitely generated subring.

## Main results

* `GLCoherent.exists_stage_isFlatOver`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over affine opens, base change of the affine base tensors the sections with the new base. -/
theorem exists_linearEquiv_sections_pullback {A₀ B : CommRingCat.{u}} (φ : A₀ ⟶ B)
    {X₀ X : Scheme.{u}} {p : X₀ ⟶ Spec A₀} {f : X ⟶ Spec B} {ψ : X ⟶ X₀}
    (sq : IsPullback f ψ (Spec.map φ) p) [IsAffineHom ψ] (M : X₀.Modules) [M.IsQuasicoherent]
    {W : X₀.Opens} (hW : IsAffineOpen W) :
    letI := φ.hom.toAlgebra
    letI := sectionsModuleOver p M W
    letI := sectionsModuleOver f ((pullback ψ).obj M) (ψ ⁻¹ᵁ W)
    Nonempty ((B ⊗[A₀] Γ(M, W)) ≃ₗ[B] Γ((pullback ψ).obj M, ψ ⁻¹ᵁ W)) := by
  let := φ.hom.toAlgebra
  let N := (pullback ψ).obj M
  have hW' : IsAffineOpen (ψ ⁻¹ᵁ W) := hW.preimage ψ
  have hUY : ψ ⁻¹ᵁ W = f ⁻¹ᵁ ⊤ ⊓ ψ ⁻¹ᵁ W := by simp
  have hp := (isIso_pushoutSection_iff sq (US := ⊤) (UX := ⊤) (UT := W) (by simp) (by simp)
    hUY).1 (isIso_pushoutSection_of_isAffineOpen sq (by simp) (by simp) hUY (isAffineOpen_top _)
      hW (isAffineOpen_top _))
  have h₁ := CommRingCat.isBaseChangeMap_comp_of_isPushout hp
    (isBaseChangeMap_pullbackSection ψ M hW hW' le_rfl)
  let := sectionsModuleOver p M W
  let := sectionsModuleOver f N (ψ ⁻¹ᵁ W)
  have h₂ : φ.hom.IsBaseChangeMap (pullbackSectionHom ψ M (le_refl (ψ ⁻¹ᵁ W))) := by
    let : Module Γ(Spec A₀, ⊤) Γ(M, W) :=
      Module.compHom _ (p.appLE ⊤ W (by simp)).hom
    let : Module Γ(Spec B, ⊤) Γ(N, ψ ⁻¹ᵁ W) :=
      Module.compHom _ (f.appLE ⊤ (ψ ⁻¹ᵁ W) (by simp)).hom
    refine h₁.of_addEquiv (Scheme.ΓSpecIso A₀).commRingCatIsoToRingEquiv
      (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv (fun r => ?_) (AddEquiv.refl _)
      (AddEquiv.refl _) (fun r x => ?_) (fun s y => ?_) fun x => rfl
    · simp [Scheme.Hom.appLE]
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ) r).symm
    · change p.appLE ⊤ W (by simp) r • x =
        baseToSections p W ((Scheme.ΓSpecIso A₀).hom r) • x
      congr 1
      simp [baseToSections, Scheme.Hom.appLE, Scheme.Hom.appTop]
    · change f.appLE ⊤ (ψ ⁻¹ᵁ W) (by simp) s • y =
        baseToSections f (ψ ⁻¹ᵁ W) ((Scheme.ΓSpecIso B).hom s) • y
      congr 1
      simp [baseToSections, Scheme.Hom.appLE, Scheme.Hom.appTop]
  let : Module A₀ Γ(N, ψ ⁻¹ᵁ W) := Module.compHom _ φ.hom
  have : IsScalarTower A₀ B Γ(N, ψ ⁻¹ᵁ W) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l : Γ(M, W) →ₗ[A₀] Γ(N, ψ ⁻¹ᵁ W) :=
    { toFun := pullbackSectionHom ψ M le_rfl
      map_add' := map_add _
      map_smul' := h₂.map_smul }
  exact ⟨(RingHom.IsBaseChangeMap.isBaseChange rfl l (fun _ => rfl) h₂).equiv⟩

end AlgebraicGeometry.Scheme.Modules

namespace GLCoherent

open AlgebraicGeometry.Scheme.Modules CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A coherent module over a finitely generated subring that becomes flat over `A` becomes flat
over a larger finitely generated subring. -/
theorem exists_stage_isFlatOver {A : CommRingCat.{u}} {T : (FGSubalgebra A)ᵒᵖ}
    {X₀ X : Scheme.{u}} {p : X₀ ⟶ (subringDiagram A).obj T} [LocallyOfFiniteType p]
    [CompactSpace X₀] {f : X ⟶ Spec A} {ψ : X ⟶ X₀}
    (sq : IsPullback f ψ ((subringCone A).π.app T) p) (F₀ : X₀.Modules) (hF₀ : coherent F₀)
    (hF : IsFlatOverSpec f ((Scheme.Modules.pullback ψ).obj F₀)) :
    ∃ (T' : (FGSubalgebra A)ᵒᵖ) (h : T' ⟶ T),
      IsFlatOverSpec (A := CommRingCat.of T'.unop.1) (pullback.fst ((subringDiagram A).map h) p)
        ((Scheme.Modules.pullback (pullback.snd ((subringDiagram A).map h) p)).obj F₀) := by
  classical
  have := hF₀.1
  let A₀ : CommRingCat.{u} := CommRingCat.of T.unop.1
  let φ : A₀ ⟶ A := CommRingCat.ofHom T.unop.1.val.toRingHom
  let q : X₀ ⟶ Spec A₀ := p
  have sq₁ : IsPullback f ψ (Spec.map φ) q := sq
  have : IsAffineHom ψ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) sq₁
      (isAffineHom_of_isAffine _)
  have := isQuasicoherent_pullback_obj ψ F₀
  obtain ⟨W, hWfin, hW⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    ⟨(isCompact_univ : IsCompact (Set.univ : Set X₀)), isOpen_univ⟩
  have := hWfin.to_subtype
  have hstep (w : W) : ∃ B₀ : Subalgebra T.unop.1 A, B₀.FG ∧
      ∀ B : Subalgebra T.unop.1 A, B.FG → B₀ ≤ B →
        letI := sectionsModuleOver q F₀ w.1.1
        Module.Flat B (B ⊗[T.unop.1] Γ(F₀, w.1.1)) := by
    let := sectionsModuleOver q F₀ w.1.1
    let : Algebra T.unop.1 Γ(X₀, w.1.1) := (baseToSections q w.1.1).hom.toAlgebra
    have : IsScalarTower T.unop.1 Γ(X₀, w.1.1) Γ(F₀, w.1.1) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Algebra.FiniteType T.unop.1 Γ(X₀, w.1.1) := by
      have : LocallyOfFiniteType q := ‹LocallyOfFiniteType p›
      have h1 := LocallyOfFiniteType.finiteType_appLE q (isAffineOpen_top _) w.1.2
        (show w.1.1 ≤ q ⁻¹ᵁ ⊤ by simp)
      have h2 : (baseToSections q w.1.1).hom =
          (q.appLE ⊤ w.1.1 (by simp)).hom.comp (Scheme.ΓSpecIso A₀).inv.hom := by
        simp [baseToSections, Scheme.Hom.appLE, Scheme.Hom.appTop, RingHom.comp_assoc]
      have h3 : (baseToSections q w.1.1).hom.FiniteType :=
        h2 ▸ h1.comp (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso A₀).symm.commRingCatIsoToRingEquiv.surjective)
      exact h3
    have := hF₀.2 w.1.1 w.1.2
    refine ClassicalLanglands.Flatness.exists_fg_forall_flat_baseChange
      Γ(X₀, w.1.1) A ?_
    let := sectionsModuleOver f ((Scheme.Modules.pullback ψ).obj F₀) (ψ ⁻¹ᵁ w.1.1)
    obtain ⟨e⟩ := exists_linearEquiv_sections_pullback φ sq₁ F₀ w.1.2
    have := flat_sections_of_isFlatOver f hF (w.1.2.preimage ψ)
    exact Module.Flat.of_linearEquiv e
  choose B₀ hB₀ hflat using hstep
  have := Fintype.ofFinite W
  have hfg : ∀ S : Finset W, (S.sup B₀).FG := by
    intro S
    induction S using Finset.induction with
    | empty => rw [Finset.sup_empty]; exact Subalgebra.fg_bot
    | insert a S _ hS => rw [Finset.sup_insert]; exact (hB₀ a).sup hS
  let B := Finset.univ.sup B₀
  have : Algebra.FiniteType ℤ T.unop.1 := Subalgebra.fg_iff_finiteType _ |>.mp T.unop.2
  have : Algebra.FiniteType T.unop.1 B := Subalgebra.fg_iff_finiteType _ |>.mp (hfg _)
  have hB : (B.restrictScalars ℤ).FG := (Subalgebra.fg_top _).mp
    (Algebra.fg_trans' (S := T.unop.1) Algebra.FiniteType.out Algebra.FiniteType.out :
      (⊤ : Subalgebra ℤ B).FG)
  let T' : FGSubalgebra A := ⟨B.restrictScalars ℤ, hB⟩
  let h : Opposite.op T' ⟶ T :=
    (homOfLE (show T.unop.1 ≤ T'.1 from fun x hx => B.algebraMap_mem ⟨x, hx⟩)).op
  refine ⟨.op T', h, ?_⟩
  let A' : CommRingCat.{u} := CommRingCat.of T'.1
  let φ' : A₀ ⟶ A' := (subringFunctor A).map h.unop
  let f' : Limits.pullback ((subringDiagram A).map h) p ⟶ Spec A' :=
    pullback.fst ((subringDiagram A).map h) p
  let ψ' := pullback.snd ((subringDiagram A).map h) p
  have sq' : IsPullback f' ψ' (Spec.map φ') q :=
    IsPullback.of_hasPullback ((subringDiagram A).map h) p
  have : IsAffineHom ψ' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) sq'
      (isAffineHom_of_isAffine _)
  have := isQuasicoherent_pullback_obj ψ' F₀
  refine isFlatOver_of_flat_sections f' fun x => ?_
  obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hW.le (Set.mem_univ (ψ' x)))
  refine ⟨ψ' ⁻¹ᵁ w.1, w.2.preimage ψ', hxw, ?_⟩
  let := sectionsModuleOver q F₀ w.1
  let := sectionsModuleOver f' ((Scheme.Modules.pullback ψ').obj F₀) (ψ' ⁻¹ᵁ w.1)
  let := φ'.hom.toAlgebra
  obtain ⟨e⟩ := exists_linearEquiv_sections_pullback φ' sq' F₀ w.2
  have : Module.Flat A' (A' ⊗[A₀] Γ(F₀, w.1)) :=
    hflat ⟨w, hw⟩ B (hfg _) (Finset.le_sup (Finset.mem_univ _))
  exact Module.Flat.of_linearEquiv e.symm

end GLCoherent
