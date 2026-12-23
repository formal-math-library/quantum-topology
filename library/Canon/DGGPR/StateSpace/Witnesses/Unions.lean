import Canon.DGGPR.StateSpace.Witnesses.Pairings
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Disjoint unions and state spaces

Disjoint unions of fillings define natural maps `V(S) ⊗ V(T) → V(S ⊔ T)`, injective when the
renormalised invariant has at most one value on admissible closed cobordisms.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff TensorProduct

universe w v u

namespace DGGPR.StateSpaceTest

/-- A bilinear map is injective on the tensor product when products of linear forms that separate
the vectors factor through it. -/
theorem injective_lift_of_forms {k V W X : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X] {u : V →ₗ[k] W →ₗ[k] X}
    {A : Set (V →ₗ[k] k)} {B : Set (W →ₗ[k] k)} (hA : ∀ v, (∀ φ ∈ A, φ v = 0) → v = 0)
    (hB : ∀ w, (∀ φ ∈ B, φ w = 0) → w = 0)
    (h : ∀ φ ∈ A, ∀ φ' ∈ B, ∃ ψ : X →ₗ[k] k, ∀ v w, ψ (u v w) = φ v * φ' w) :
    Function.Injective (TensorProduct.lift u) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective ?_
  rw [map_zero]
  ext j
  refine hB _ fun φ' hφ' => ?_
  let g : V ⊗[k] W →ₗ[k] V := TensorProduct.lift ((LinearMap.lsmul k V).flip.compl₂ φ')
  have hj : φ' (TensorProduct.equivFinsuppOfBasisLeft b x j) = b.repr (g x) j :=
    LinearMap.congr_fun (f := φ'.comp ((Finsupp.lapply j).comp
      (TensorProduct.equivFinsuppOfBasisLeft b).toLinearMap))
      (g := (Finsupp.lapply j).comp (b.repr.toLinearMap.comp g))
      (TensorProduct.ext' fun v w => by simp [g, mul_comm]) x
  rw [hj, hA (g x) fun φ hφ => ?_]
  · simp
  obtain ⟨ψ, hψ⟩ := h φ hφ φ' hφ'
  have e : φ.comp g = ψ.comp (TensorProduct.lift u) :=
    TensorProduct.ext' fun v w => by simp [g, hψ, mul_comm]
  exact (LinearMap.congr_fun e x).trans ((congrArg ψ hx).trans (map_zero ψ))

open SkeinStructure.GraphBasis GraphCob BichromeCobordism StateSpace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S T S' T' : DecoratedSurface C}

/-- **The disjoint union of two cofillings**: its composite with two fillings side by side is the
disjoint union of the two closed composites. -/
theorem exists_union_cofilling {M : BichromeCobordism i S DecoratedSurface.empty}
    {M' : BichromeCobordism i T DecoratedSurface.empty} (hM : M.IsAdmissible)
    (hM' : M'.IsAdmissible) :
    ∃ U : BichromeCobordism i (S.sum T) DecoratedSurface.empty, U.IsAdmissible ∧
      ∀ (N : BichromeCobordism i DecoratedSurface.empty S)
        (N' : BichromeCobordism i DecoratedSurface.empty T),
          (beside N.hom N'.hom ≫ (blueSumIso S T).inv) ≫ U.hom =
            (N.hom ≫ M.hom) ≫ N'.hom ≫ M'.hom := by
  obtain ⟨V, hV, hVu⟩ := M.exists_isDisjointUnion M'
  obtain ⟨A, hA, -, hA'⟩ := exists_hom_eq_ofIso i
    (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C))
  obtain ⟨U, hU⟩ := V.exists_isGluing (ofBlue i A)
  refine ⟨U, (hV hM hM').of_isGluing (isAdmissible_ofBlue_iff.2 hA) hU, fun N N' => ?_⟩
  have key : ∀ a b : emptyObj C ⟶ emptyObj C, beside a b =
      (a ≫ b) ≫ ofIso (T := emptyObj C ⊗ emptyObj C) (inrEmpty DecoratedSurface.empty) := by
    intro a b
    have e : inlEmpty (DecoratedSurface.empty : DecoratedSurface C) =
        inrEmpty DecoratedSurface.empty := SurfaceIso.ext_apply fun x =>
      isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
    rw [beside_eq_left, e, Category.assoc]
    exact congrArg (a ≫ ·) (comp_ofIso_inr (S := emptyObj C) (T := emptyObj C)
      DecoratedSurface.blue_empty b (inrEmpty DecoratedSurface.empty) (fun _ => rfl)
      (inrEmpty DecoratedSurface.empty) fun _ => rfl).symm
  rw [← hom_comp hU, hom_eq_of_isDisjointUnion hVu, hA']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (beside _ _), beside_comp, key]
  have hid : ofIso (T := emptyObj C ⊗ emptyObj C) (inrEmpty DecoratedSurface.empty) ≫
      (blueSumIso (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty).inv ≫
        ofIso (S := blueObj (DecoratedSurface.empty.sum DecoratedSurface.empty)) (T := emptyObj C)
          (SurfaceIso.emptySum DecoratedSurface.empty).blue = 𝟙 _ := by
    rw [blueSumIso, isoMk_inv, ofIso_comp, ofIso_comp]
    refine Eq.trans (congrArg ofIso (SurfaceIso.ext_apply fun x => ?_)) (ofIso_refl (emptyObj C))
    exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
  exact (Category.assoc _ _ _).trans ((congrArg (((N.hom ≫ M.hom) ≫ N'.hom ≫ M'.hom) ≫ ·)
    hid).trans ((Category.comp_id _).trans (Category.assoc _ _ _)))

/-- The empty cobordism followed by the disjoint union of two fillings has these fillings side by
side. -/
theorem hom_eq_beside {N : BichromeCobordism i DecoratedSurface.empty S}
    {N' : BichromeCobordism i DecoratedSurface.empty T}
    {X : BichromeCobordism i (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum T)}
    {P : BichromeCobordism i DecoratedSurface.empty (S.sum T)}
    (hX : N.toDecorated.IsDisjointUnion N'.toDecorated ((X.toDecorated.relabelIn
      (SurfaceIso.blueSum _ _).symm).relabelOut (SurfaceIso.blueSum S T)))
    (hP : (emptyClass i DecoratedSurface.empty (DecoratedSurface.empty.sum DecoratedSurface.empty)
      0).1.toDecorated.IsGluing X.toDecorated P.toDecorated) :
    P.hom = beside N.hom N'.hom ≫ (blueSumIso S T).inv := by
  let O : DecoratedSurface C := DecoratedSurface.empty
  have hE : (emptyClass i O (O.sum O) 0).1.hom = ofIso (S := blueObj O) (T := blueObj (O.sum O))
      (SurfaceIso.sumEmpty O).symm.blue :=
    (ofIso_eq_homMk (S := blueObj O) (T := blueObj (O.sum O)) (SurfaceIso.sumEmpty O).symm.blue
      (DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _)).symm
  rw [← hom_comp hP, hom_eq_of_isDisjointUnion hX, hE, beside, blueSumIso, isoMk_hom, inlEmpty,
    ← ofIso_comp]
  simp only [Category.assoc]
  rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- **Disjoint unions** of fillings define a bilinear map `V(S) × V(T) → V(S ⊔ T)`. -/
theorem exists_unionMap (S T : DecoratedSurface C) :
    ∃ u : StateSpace k θ hF Λ t D δ S →ₗ[k] StateSpace k θ hF Λ t D δ T →ₗ[k]
        StateSpace k θ hF Λ t D δ (S.sum T),
      ∀ {N : BichromeCobordism i DecoratedSurface.empty S}
        {N' : BichromeCobordism i DecoratedSurface.empty T}
        {P : BichromeCobordism i DecoratedSurface.empty (S.sum T)} (hN : N.IsAdmissible)
        (hN' : N'.IsAdmissible) (hP : P.IsAdmissible),
          P.hom = beside N.hom N'.hom ≫ (blueSumIso S T).inv →
            u (vector k θ hF Λ t D δ N hN) (vector k θ hF Λ t D δ N' hN') =
              vector k θ hF Λ t D δ P hP := by
  choose W hW hWh using fun N' : {M : BichromeCobordism i DecoratedSurface.empty T //
    M.IsAdmissible} => exists_comp_eq_beside_left (S := S) N'.2
  let h : AdmissibleClass i DecoratedSurface.empty T → (emptyObj C ⟶ blueObj T) :=
    Quot.lift (fun N => N.1.hom) fun _ _ e => homMk_congr e
  let f : AdmissibleClass i DecoratedSurface.empty T → StateSpace k θ hF Λ t D δ S →ₗ[k]
      StateSpace k θ hF Λ t D δ (S.sum T) := fun N' => map k θ hF Λ t D δ (W N'.out) (hW N'.out)
  have hf : ∀ {N : BichromeCobordism i DecoratedSurface.empty S} (hN : N.IsAdmissible)
      (N' : AdmissibleClass i DecoratedSurface.empty T)
      {P : BichromeCobordism i DecoratedSurface.empty (S.sum T)} (hP : P.IsAdmissible),
      P.hom = beside N.hom (h N') ≫ (blueSumIso S T).inv →
        f N' (vector k θ hF Λ t D δ N hN) = vector k θ hF Λ t D δ P hP := by
    intro N hN N' P hP e
    exact map_vector _ hN hP ((hWh _ _).trans ((congrArg (fun N' => beside N.hom (h N') ≫
      (blueSumIso S T).inv) (Quot.out_eq N')).trans e.symm))
  let B := Finsupp.linearCombination k f
  have hB : ∀ {N : BichromeCobordism i DecoratedSurface.empty S} (hN : N.IsAdmissible),
      ∃ g : StateSpace k θ hF Λ t D δ T →ₗ[k] StateSpace k θ hF Λ t D δ (S.sum T),
        ∀ a, B a (vector k θ hF Λ t D δ N hN) = g (Submodule.Quotient.mk a) := by
    intro N hN
    obtain ⟨W', hW', hWh'⟩ := exists_comp_eq_beside_right (T := T) hN
    refine ⟨map k θ hF Λ t D δ W' hW', LinearMap.congr_fun
      (f := B.flip (vector k θ hF Λ t D δ N hN)) (g := map k θ hF Λ t D δ W' hW' ∘ₗ Submodule.mkQ _)
      (Finsupp.lhom_ext' fun N' => LinearMap.ext_ring ?_)⟩
    obtain ⟨⟨N', hN'⟩, rfl⟩ := Quot.exists_rep N'
    obtain ⟨P, hP⟩ := N'.exists_isGluing W'
    have hPa := hN'.of_isGluing hW' hP
    refine Eq.trans ?_ (map_vector hW' hN' hPa (hom_comp hP)).symm
    refine Eq.trans ?_ (hf hN (Quot.mk _ ⟨N', hN'⟩) hPa ((hom_comp hP).symm.trans (hWh' _)))
    simp [B]
  refine ⟨(Submodule.liftQ _ B fun a ha => ?_).flip, fun {N N' P} hN hN' hP e => ?_⟩
  · refine LinearMap.mem_ker.2 (StateSpace.hom_ext fun N hN => ?_)
    obtain ⟨g, hg⟩ := hB hN
    rw [hg, (Submodule.Quotient.mk_eq_zero _).2 ha, map_zero]
    rfl
  · refine Eq.trans ?_ (hf hN (Quot.mk _ ⟨N', hN'⟩) hP e)
    show B (Finsupp.single _ 1) _ = _
    simp [B]

/-- The pairings with a cofilling are linear forms on the state space. -/
theorem exists_form {M : BichromeCobordism i S DecoratedSurface.empty} (hM : M.IsAdmissible) {l}
    (hl : IsPairing k θ hF Λ t D δ M l) :
    ∃ φ : StateSpace k θ hF Λ t D δ S →ₗ[k] k,
      ∀ N hN, φ (vector k θ hF Λ t D δ N hN) = l (Quot.mk _ ⟨N, hN⟩) :=
  ⟨Submodule.liftQ _ (Finsupp.linearCombination k l) (iInf_le_of_le ⟨l, M, hM, hl⟩ le_rfl),
    fun N hN => (Submodule.liftQ_apply _ _ _).trans (by simp)⟩

variable (S θ hF Λ t D δ) in
/-- The linear forms `⟨M', -⟩` on the state space. -/
def pairingForms : Set (StateSpace k θ hF Λ t D δ S →ₗ[k] k) :=
  {φ | ∃ (M : BichromeCobordism i S DecoratedSurface.empty) (l : _), M.IsAdmissible ∧
    IsPairing k θ hF Λ t D δ M l ∧ ∀ N hN, φ (vector k θ hF Λ t D δ N hN) = l (Quot.mk _ ⟨N, hN⟩)}

/-- The pairings separate the vectors of the state space. -/
theorem eq_zero_of_pairingForms {v : StateSpace k θ hF Λ t D δ S}
    (h : ∀ φ ∈ pairingForms S θ hF Λ t D δ, φ v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine (mk_eq_zero_iff a).2 fun M l hM hl => ?_
  obtain ⟨φ, hφ⟩ := exists_form hM hl
  refine Eq.trans ?_ (h φ ⟨M, l, hM, hl, hφ⟩)
  refine LinearMap.congr_fun (f := Finsupp.linearCombination k l) (g := φ ∘ₗ Submodule.mkQ _)
    (Finsupp.lhom_ext' fun N => LinearMap.ext_ring ?_) a
  obtain ⟨⟨N, hN⟩, rfl⟩ := Quot.exists_rep N
  exact Eq.trans (by simp) (hφ N hN).symm

/-- **The lax monoidal structure is a monomorphism**: when the invariant has at most one value on
admissible closed cobordisms, the disjoint unions of fillings define natural injective maps
`V(S) ⊗ V(T) → V(S ⊔ T)`. -/
theorem exists_natural_injective (hL : IsSingleValued θ hF Λ t D δ) :
    ∃ μ : ∀ S T : DecoratedSurface C, StateSpace k θ hF Λ t D δ S ⊗[k]
        StateSpace k θ hF Λ t D δ T →ₗ[k] StateSpace k θ hF Λ t D δ (S.sum T),
      (∀ S T, Function.Injective (μ S T)) ∧
      (∀ {S T : DecoratedSurface C} {N : BichromeCobordism i DecoratedSurface.empty S}
        {N' : BichromeCobordism i DecoratedSurface.empty T}
        {P : BichromeCobordism i DecoratedSurface.empty (S.sum T)} (hN : N.IsAdmissible)
        (hN' : N'.IsAdmissible) (hP : P.IsAdmissible),
          P.hom = beside N.hom N'.hom ≫ (blueSumIso S T).inv →
            μ S T (vector k θ hF Λ t D δ N hN ⊗ₜ vector k θ hF Λ t D δ N' hN') =
              vector k θ hF Λ t D δ P hP) ∧
      ∀ {S T S' T' : DecoratedSurface C} {M : BichromeCobordism i S T}
        {M' : BichromeCobordism i S' T'} {X : BichromeCobordism i (S.sum S') (T.sum T')}
        (hM : M.IsAdmissible) (hM' : M'.IsAdmissible) (hX : X.IsAdmissible),
        M.toDecorated.IsDisjointUnion M'.toDecorated ((X.toDecorated.relabelIn
          (SurfaceIso.blueSum S S').symm).relabelOut (SurfaceIso.blueSum T T')) →
          μ T T' ∘ₗ TensorProduct.map (map k θ hF Λ t D δ M hM) (map k θ hF Λ t D δ M' hM') =
            map k θ hF Λ t D δ X hX ∘ₗ μ S S' := by
  choose u hu using exists_unionMap (k := k) (θ := θ) (hF := hF) (Λ := Λ) (t := t) (D := D) (δ := δ)
  have hP : ∀ {S T : DecoratedSurface C} (N : BichromeCobordism i DecoratedSurface.empty S)
      {N' : BichromeCobordism i DecoratedSurface.empty T}, N.IsAdmissible → N'.IsAdmissible →
        ∃ P : BichromeCobordism i DecoratedSurface.empty (S.sum T), P.IsAdmissible ∧
          P.hom = beside N.hom N'.hom ≫ (blueSumIso S T).inv := fun {S T} N N' hN hN' => by
    obtain ⟨W, hW, hWh⟩ := exists_comp_eq_beside_left (S := S) hN'
    obtain ⟨P, hP⟩ := N.exists_isGluing W
    exact ⟨P, hN.of_isGluing hW hP, (hom_comp hP).symm.trans (hWh _)⟩
  refine ⟨fun S T => TensorProduct.lift (u S T), fun S T => ?_,
    fun {S T N N' P} hN hN' hP h => (TensorProduct.lift.tmul _ _).trans (hu S T hN hN' hP h),
    fun {S T S' T' M M' X} hM hM' hX h => TensorProduct.ext ?_⟩
  · refine injective_lift_of_forms (A := pairingForms S θ hF Λ t D δ)
      (B := pairingForms T θ hF Λ t D δ) (fun v => eq_zero_of_pairingForms)
      (fun v => eq_zero_of_pairingForms) ?_
    rintro φ ⟨M, l, hM, hl, hφ⟩ φ' ⟨M', l', hM', hl', hφ'⟩
    obtain ⟨U, hU, hUn⟩ := exists_union_cofilling hM hM'
    obtain ⟨ψ, hψ⟩ := exists_form hU (isPairing_pick (θ := θ) (hF := hF) (Λ := Λ) (t := t) (D := D)
      (δ := δ) U)
    refine ⟨ψ, fun v w => ?_⟩
    have key : (u S T).compr₂ ψ = (LinearMap.mul k k).compl₁₂ φ φ' := by
      refine StateSpace.hom_ext fun N hN => StateSpace.hom_ext fun N' hN' => ?_
      obtain ⟨P, hPa, hPu⟩ := hP N hN hN'
      obtain ⟨X, hX⟩ := P.exists_isGluing U
      obtain ⟨Y, hY⟩ := N.exists_isGluing M
      obtain ⟨Y', hY'⟩ := N'.exists_isGluing M'
      obtain ⟨Z, hZ⟩ := Y.exists_isGluing Y'
      have hZX : Z.hom = X.hom := by
        rw [← hom_comp hZ, ← hom_comp hY, ← hom_comp hY', ← hUn, ← hPu, hom_comp hX]
      have h₁ : l (Quot.mk _ ⟨N, hN⟩) = pick (values θ hF Λ t D δ Y) :=
        (congrFun ((isPairing_iff_eq_pick hL hM).1 hl) _).trans
          (congrArg pick (pairingValues_mk hY))
      have h₂ : l' (Quot.mk _ ⟨N', hN'⟩) = pick (values θ hF Λ t D δ Y') :=
        (congrFun ((isPairing_iff_eq_pick hL hM').1 hl') _).trans
          (congrArg pick (pairingValues_mk hY'))
      show ψ (u S T _ _) = φ _ * φ' _
      rw [hu S T hN hN' hPa hPu, hψ, hφ, hφ', h₁, h₂, pairingValues_mk (N := ⟨P, hPa⟩) hX,
        ← values_congr (Quotient.exact hZX), pick_values_of_isGluing (hL.ne_zero)
          (hL Z ((hN.of_isGluing hM hY).of_isGluing (hN'.of_isGluing hM' hY') hZ)) hZ]
    exact LinearMap.congr_fun (LinearMap.congr_fun key v) w
  · refine StateSpace.hom_ext fun N hN => StateSpace.hom_ext fun N' hN' => ?_
    obtain ⟨P, hPa, hPu⟩ := hP N hN hN'
    obtain ⟨Y, hY⟩ := N.exists_isGluing M
    obtain ⟨Y', hY'⟩ := N'.exists_isGluing M'
    obtain ⟨Z, hZ⟩ := P.exists_isGluing X
    have hYa := hN.of_isGluing hM hY
    have hYa' := hN'.of_isGluing hM' hY'
    have hZa := hPa.of_isGluing hX hZ
    show u T T' (map k θ hF Λ t D δ M hM _) (map k θ hF Λ t D δ M' hM' _) =
      map k θ hF Λ t D δ X hX (u S S' _ _)
    rw [hu S S' hN hN' hPa hPu, map_vector hM hN hYa (hom_comp hY),
      map_vector hM' hN' hYa' (hom_comp hY'), map_vector hX hPa hZa (hom_comp hZ)]
    refine hu T T' hYa hYa' hZa ?_
    rw [← hom_comp hZ, hPu, hom_eq_of_isDisjointUnion h, ← hom_comp hY, ← hom_comp hY',
      ← beside_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

end DGGPR.StateSpaceTest

end
