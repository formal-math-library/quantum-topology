import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPullback
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPathDiagram

/-!
# The classes of charts on a common refinement

A map from a semifree algebra to an exterior algebra on generators of degree one and a linear form
on the generators give values on the generators of the algebra: the scalar part of the contraction
of the image.  These are the values of a class lifting the contraction, they are linear in the
form, and along a map of algebras they are related when the maps to exterior algebras agree up to
a path and the forms agree.  So over two charts with a common refinement the classes of the second
chart are related to the combinations, by the matrix comparing the forms, of those of the first.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.PathForms.exists_lift_resolution`: paths lift to the resolution.
* `DerivedGeometry.SupportConditions.isRelatedValues_contractionValue`: related values.
* `DerivedGeometry.SupportConditions.exists_isRelatedClass_levelClasses`: the classes at a level.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A map from a semifree algebra to the paths in a connective algebra lifts to the paths in its
resolution. -/
theorem PathForms.exists_lift_resolution {A T : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
    (hT : ∀ m : ℤ, m < 0 → ∀ a ∈ T.obj.deg m, a = 0) (P : A ⟶ PathForms.obj T) :
    ∃ H : A ⟶ PathForms.obj (semifreeResolution T), H ≫ PathForms.map (resolutionProj T) = P := by
  let q := resolutionProj T
  have hlift : ∀ (n : ℤ) y, y ∈ (PathForms.obj T).obj.deg n →
      ∃ x ∈ (PathForms.obj (semifreeResolution T)).obj.deg n,
        (PathForms.map q).hom.toAlgHom x = y := by
    intro n y hy
    induction hy using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := hz
      exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
    | smul c y _ hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨c • a, Submodule.smul_mem _ c ha, map_smul _ _ _⟩
    | mem y hy =>
      obtain ⟨i, j, a, w, rfl, ha, hw, rfl⟩ := hy
      obtain ⟨p, hp, rfl⟩ := CellExtension.Factorization.exists_proj_eq (fromGround T) hT i a ha
      exact ⟨PathForms.pure _ p w, tm_mem hp hw, PathForms.map_pure q p w⟩
  obtain ⟨H, hH⟩ := GA.exists_lift (C := fun _ : Unit => PathForms.obj T)
    (fun _ => PathForms.map q) (fun _ => P)
    (fun i => by
      obtain ⟨b, hb, hb'⟩ := hlift _ _ (P.hom.map_mem (GA.gen_mem i))
      exact ⟨b, hb, fun _ => hb'⟩)
    fun m b hb hqb hdb => by
      let a := (PathForms.eval (semifreeResolution T) 0).hom.toAlgHom b
      obtain ⟨w, hw, hqw, hdw⟩ : ∃ w ∈ (semifreeResolution T).obj.deg ((m : ℤ) - 1 + 1),
          q.hom.toAlgHom w = 0 ∧ (semifreeResolution T).obj.d w = a :=
        CellExtension.Factorization.exists_primitive (fromGround T) groundAlgebra_deg_eq_zero _ a
          ((PathForms.eval _ 0).hom.map_mem hb)
          ((PathForms.eval_map q 0 b).symm.trans ((congrArg _ (hqb ())).trans (map_zero _)))
          (((PathForms.eval _ 0).hom.map_d b).symm.trans ((congrArg _ hdb).trans (map_zero _)))
      obtain ⟨y, hy, hqy, -, hdy⟩ := PathForms.exists_primitive_of_start q
        (x := b - (PathForms.const _).hom.toAlgHom a)
        (sub_mem hb ((PathForms.const _).hom.map_mem ((PathForms.eval _ 0).hom.map_mem hb)))
        (by
          rw [map_sub, hqb (), PathForms.map_const, ← PathForms.eval_map, hqb (), map_zero,
            map_zero, sub_zero])
        (by rw [map_sub, PathForms.eval_const, sub_self])
        (by
          rw [map_sub, hdb, ← DGAlgCat.Hom.map_d, ← DGAlgCat.Hom.map_d, hdb, map_zero, map_zero,
            sub_zero])
      rw [sub_add_cancel] at hw hy
      refine ⟨y + (PathForms.const _).hom.toAlgHom w,
        add_mem hy ((PathForms.const _).hom.map_mem hw), fun _ => ?_, ?_⟩
      · rw [map_add, hqy, PathForms.map_const, hqw, map_zero, add_zero]
      · rw [map_add, hdy, ← DGAlgCat.Hom.map_d, hdw, sub_add_cancel]
  exact ⟨H, hH ()⟩

namespace SupportConditions

open DG

section Scalar

variable {C : Type u} [CommRing C] {W : Type u} [AddCommGroup W] [Module C W]

variable (C W) in
/-- The scalar part of the contraction by a linear form, linearly in the form. -/
noncomputable def scalarContraction : Module.Dual C W →ₗ[C] ExteriorAlgebra C W →ₗ[C] C :=
  CliffordAlgebra.contractLeft.compr₂ ExteriorAlgebra.algebraMapInv.toLinearMap

theorem scalarContraction_apply (l : Module.Dual C W) (x : ExteriorAlgebra C W) :
    scalarContraction C W l x =
      ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft l x) :=
  rfl

theorem algebraMapInv_ι (v : W) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι C v) = 0 := by
  simp [ExteriorAlgebra.algebraMapInv]

theorem scalarContraction_algebraMap (l : Module.Dual C W) (c : C) :
    scalarContraction C W l (algebraMap C _ c) = 0 := by
  rw [scalarContraction_apply, CliffordAlgebra.contractLeft_algebraMap, map_zero]

theorem scalarContraction_ι (l : Module.Dual C W) (v : W) :
    scalarContraction C W l (ExteriorAlgebra.ι C v) = l v := by
  rw [scalarContraction_apply, CliffordAlgebra.contractLeft_ι]
  exact ExteriorAlgebra.algebraMap_leftInverse W _

/-- The scalar part of a contraction is a derivation over the scalar part. -/
theorem scalarContraction_mul (l : Module.Dual C W) (x y : ExteriorAlgebra C W) :
    scalarContraction C W l (x * y) =
      ExteriorAlgebra.algebraMapInv x * scalarContraction C W l y +
        ExteriorAlgebra.algebraMapInv y * scalarContraction C W l x := by
  induction x using ExteriorAlgebra.induction generalizing y with
  | algebraMap c =>
    rw [scalarContraction_apply, CliffordAlgebra.contractLeft_algebraMap_mul, map_mul,
      scalarContraction_algebraMap, mul_zero, add_zero]
    rfl
  | ι v =>
    rw [scalarContraction_ι, algebraMapInv_ι, zero_mul, zero_add, scalarContraction_apply,
      CliffordAlgebra.contractLeft_ι_mul (d := l) v y, map_sub, map_smul, map_mul, algebraMapInv_ι,
      zero_mul, sub_zero, smul_eq_mul, mul_comm]
  | mul a b ha hb =>
    rw [mul_assoc, ha, hb, ha b, map_mul, map_mul]
    ring
  | add a b ha hb => rw [add_mul, map_add, map_add, map_add, ha, hb]; ring

theorem algebraMapInv_eq_zero_of_mem {n : ℕ} (hn : n ≠ 0) {x : ExteriorAlgebra C W}
    (hx : x ∈ ⋀[C]^n W) : ExteriorAlgebra.algebraMapInv x = 0 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => exact absurd rfl hn
  | add a b l _ _ ha hb => rw [map_add, ha hn, hb hn, add_zero]
  | mem_mul m hm l a _ _ =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, algebraMapInv_ι, zero_mul]

/-- The scalar part of a contraction only sees the degree one. -/
theorem scalarContraction_eq_zero_of_mem (l : Module.Dual C W) {n : ℕ} (hn : n ≠ 1)
    {x : ExteriorAlgebra C W} (hx : x ∈ ⋀[C]^n W) : scalarContraction C W l x = 0 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => exact scalarContraction_algebraMap l r
  | add a b m _ _ ha hb => rw [map_add, ha hn, hb hn, add_zero]
  | mem_mul m hm i a ha _ =>
    obtain ⟨v, rfl⟩ := hm
    rw [scalarContraction_mul, algebraMapInv_ι, algebraMapInv_eq_zero_of_mem (by omega) ha,
      zero_mul, zero_mul, add_zero]

variable {C₁ : Type u} [CommRing C₁] {W₁ : Type u} [AddCommGroup W₁] [Module C₁ W₁]
  (f : C →+* C₁) (w : W →+ W₁) (hw : ∀ c x, w (c • x) = f c • w x)

theorem algebraMapInv_exteriorRingHom (x : ExteriorAlgebra C W) :
    ExteriorAlgebra.algebraMapInv (exteriorRingHom f w hw x) =
      f (ExteriorAlgebra.algebraMapInv x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [exteriorRingHom_algebraMap]
    exact (ExteriorAlgebra.algebraMap_leftInverse W₁ _).trans
      (congrArg f (ExteriorAlgebra.algebraMap_leftInverse W c).symm)
  | ι v => rw [exteriorRingHom_ι, algebraMapInv_ι, algebraMapInv_ι, map_zero]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The scalar part of contractions along a map of exterior algebras. -/
theorem scalarContraction_exteriorRingHom {l : Module.Dual C W} {l₁ : Module.Dual C₁ W₁}
    (hl : ∀ x, l₁ (w x) = f (l x)) (x : ExteriorAlgebra C W) :
    scalarContraction C₁ W₁ l₁ (exteriorRingHom f w hw x) = f (scalarContraction C W l x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [exteriorRingHom_algebraMap, scalarContraction_algebraMap, scalarContraction_algebraMap,
      map_zero]
  | ι v => rw [exteriorRingHom_ι, scalarContraction_ι, scalarContraction_ι, hl]
  | mul a b ha hb =>
    rw [map_mul, scalarContraction_mul, scalarContraction_mul, map_add, map_mul, map_mul, ha, hb,
      algebraMapInv_exteriorRingHom, algebraMapInv_exteriorRingHom]
  | add a b ha hb => simp only [map_add, ha, hb]

end Scalar

section Values

variable {C : Type u} [CommRing C] [Algebra k C] {W : Type u} [AddCommGroup W] [Module C W]
  [Module k W] [IsScalarTower k C W] {A : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
  (ρ : A ⟶ exteriorDG k C W) (e : A.zeroHomology ≃ₐ[k] C)
  (hρ : ∀ a : zeroCycles A, ρ.hom.toAlgHom a.1 =
    algebraMap C (ExteriorAlgebra C W) (e (CommDGAlgCat.toZeroHomology A a)))

/-- The values on the generators given by a linear form: the scalar parts of the contractions of
their images. -/
noncomputable def contractionValue (l : Module.Dual C W) (i : GA.Index) : A.zeroHomology :=
  e.symm (scalarContraction C W l (ρ.hom.toAlgHom (GA.gen i)))

include hρ in
omit [Algebra ℚ k] in
theorem algebraMapInv_hom_apply (x : A.obj.carrier) :
    ExteriorAlgebra.algebraMapInv (R := C) (M := W) (ρ.hom.toAlgHom x) = e (GA.classZero x) := by
  induction x using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [← ha, ← hb]
  | @homogeneous m a =>
    rcases eq_or_ne m 0 with rfl | hm
    · have h := hρ ⟨a.1, a.2, GA.eq_zero_of_neg (by omega) (A.obj.d_mem a.2)⟩
      erw [h, ExteriorAlgebra.algebraMap_leftInverse W]
      refine congrArg e (congrArg (CommDGAlgCat.toZeroHomology A) (Subtype.ext ?_))
      exact (decompose_of_mem_same A.obj.deg a.2).symm
    · rw [GA.classZero_of_ne hm a.2, map_zero]
      have ha : (ρ.hom.toAlgHom a.1 : ExteriorAlgebra C W) ∈ exteriorDeg k C W m :=
        ρ.hom.map_mem a.2
      rcases lt_or_ge m 0 with hneg | hpos
      · erw [eq_zero_of_mem_exteriorDeg k C W hneg ha, map_zero]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
        exact algebraMapInv_eq_zero_of_mem (by simpa using hm) (mem_exteriorDeg.1 ha)

include hρ in
/-- On all elements the values are the scalar parts of the contractions. -/
theorem linearCombination_contractionValue (l : Module.Dual C W) (x : A.obj.carrier) :
    Finsupp.linearCombination A.zeroHomology (contractionValue GA ρ e l) (GA.linearPart x) =
      e.symm (scalarContraction C W l (ρ.hom.toAlgHom x)) := by
  let h : A.obj.carrier →ₗ[k] A.zeroHomology :=
    (e.symm.toLinearMap.comp ((scalarContraction C W l).restrictScalars k)).comp
      ρ.hom.toAlgHom.toLinearMap
  refine ((eq_valueDerivation GA (𝟙 A) h (fun a b => ?_) x).trans (evalValues_id GA _ _)).symm
  show e.symm (scalarContraction C W l (ρ.hom.toAlgHom (a * b))) = _
  rw [map_mul]
  erw [scalarContraction_mul, algebraMapInv_hom_apply GA ρ e hρ,
    algebraMapInv_hom_apply GA ρ e hρ]
  rw [mapZeroHomology_id_apply, mapZeroHomology_id_apply, map_add, map_mul, map_mul,
    e.symm_apply_apply, e.symm_apply_apply]
  rfl

omit [Algebra ℚ k] in
theorem contractionValue_of_degree_ne (l : Module.Dual C W) {i : GA.Index}
    (hi : GA.degree i ≠ 1) : contractionValue GA ρ e l i = 0 := by
  have h : (ρ.hom.toAlgHom (GA.gen i) : ExteriorAlgebra C W) ∈ exteriorDeg k C W (GA.degree i) :=
    ρ.hom.map_mem (GA.gen_mem i)
  rw [contractionValue, scalarContraction_eq_zero_of_mem l hi (mem_exteriorDeg.1 h), map_zero]

include hρ in
/-- The values kill the linear differential. -/
theorem linearCombination_contractionValue_linearD (l : Module.Dual C W) (z : GA.LinearModule) :
    Finsupp.linearCombination A.zeroHomology (contractionValue GA ρ e l) (GA.linearD z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | single i c =>
    rw [GA.linearD_single, map_smul, linearCombination_contractionValue GA ρ e hρ,
      ρ.hom.map_d]
    erw [map_zero, map_zero, smul_zero]

omit [Algebra ℚ k] in
theorem contractionValue_sum {ι : Type*} (s : Finset ι) (c : ι → C)
    (l : ι → Module.Dual C W) (i : GA.Index) :
    contractionValue GA ρ e (∑ j ∈ s, c j • l j) i =
      ∑ j ∈ s, e.symm (c j) * contractionValue GA ρ e (l j) i := by
  simp only [contractionValue, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, map_mul]

include hρ in
omit [Algebra ℚ k] in
/-- The values of a class lifting the contraction are those of the form. -/
theorem classValue_eq_contractionValue {l : Module.Dual C W}
    {ξ : DGModule.homCycles (differentials A) (DGModule.self A.obj) (-1)}
    (hξ : ∀ a, ρ.hom.toAlgHom ((derivationOfCycle ξ).1 a) =
      (contractionDerivation k l).1 (ρ.hom.toAlgHom a)) :
    classValue GA GA ξ.1 = contractionValue GA ρ e l := by
  refine funext fun i => ?_
  rw [contractionValue, e.eq_symm_apply]
  refine (algebraMapInv_hom_apply GA ρ e hρ _).symm.trans ?_
  exact congrArg ExteriorAlgebra.algebraMapInv (hξ (GA.gen i))

variable {C₁ : Type u} [CommRing C₁] [Algebra k C₁] {W₁ : Type u} [AddCommGroup W₁]
  [Module C₁ W₁] [Module k W₁] [IsScalarTower k C₁ W₁] {B : CommDGAlgCat.{u} k}
  (GB : FreeGenerators B) (ρ₁ : B ⟶ exteriorDG k C₁ W₁) (e₁ : B.zeroHomology ≃ₐ[k] C₁)
  (hρ₁ : ∀ a : zeroCycles B, ρ₁.hom.toAlgHom a.1 =
    algebraMap C₁ (ExteriorAlgebra C₁ W₁) (e₁ (CommDGAlgCat.toZeroHomology B a)))

include hρ hρ₁ in
/-- **Related values.**  When the two maps to the exterior algebra of the target agree up to a
path and the forms agree, the values are related. -/
theorem isRelatedValues_contractionValue {g : C →ₐ[k] C₁} {w : W →+ W₁}
    (hw : ∀ c x, w (c • x) = g c • w x) {ψ : A ⟶ B}
    (P : A ⟶ PathForms.obj (exteriorDG k C₁ W₁)) {v v' : Fin 2}
    (hv : P ≫ PathForms.eval _ v = ψ ≫ ρ₁)
    (hv' : P ≫ PathForms.eval _ v' = ρ ≫ exteriorMap g w hw)
    {l : Module.Dual C W} {l₁ : Module.Dual C₁ W₁} (hl : ∀ x, l₁ (w x) = g (l x)) :
    IsRelatedValues GA GB ψ (contractionValue GA ρ e l) (contractionValue GB ρ₁ e₁ l₁) := by
  let Λ := exteriorDG k C₁ W₁
  let q := resolutionProj Λ
  have hΛ : ∀ m : ℤ, m < 0 → ∀ a ∈ Λ.obj.deg m, a = 0 := fun m hm a ha =>
    eq_zero_of_mem_exteriorDeg k C₁ W₁ hm ha
  obtain ⟨GQ⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution Λ)
  let eL : (semifreeResolution Λ).zeroHomology ≃ₐ[k] C₁ :=
    (AlgEquiv.ofBijective (zeroHomologyMap q) (bijective_zeroHomologyMap_of_isHomologyBijective
      (isHomologyBijective_resolutionProj_of_exact fun m hm a ha _ =>
        ⟨0, by rw [hΛ m hm a ha, map_zero]⟩))).trans (exteriorZeroHomology k C₁ W₁).symm
  have hq : ∀ a : zeroCycles (semifreeResolution Λ), q.hom.toAlgHom a.1 =
      algebraMap C₁ (ExteriorAlgebra C₁ W₁) (eL (CommDGAlgCat.toZeroHomology _ a)) := fun a => by
    have hmem : (q.hom.toAlgHom a.1 : ExteriorAlgebra C₁ W₁) ∈ ⋀[C₁]^0 W₁ :=
      mem_exteriorDeg.1 (show _ ∈ exteriorDeg k C₁ W₁ ((0 : ℕ) : ℤ) from q.hom.map_mem a.2.1)
    rw [show ⋀[C₁]^0 W₁ = 1 from pow_zero _, Submodule.mem_one] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← hc]
    refine congrArg _ ?_
    show c = (exteriorZeroHomology k C₁ W₁).symm
      (zeroHomologyMap q (CommDGAlgCat.toZeroHomology _ a))
    rw [AlgEquiv.eq_symm_apply, exteriorZeroHomology_apply]
    exact (congrArg (CommDGAlgCat.toZeroHomology Λ) (Subtype.ext hc)).trans
      (zeroHomologyMap_toZeroHomology q a).symm
  obtain ⟨H, hH⟩ := PathForms.exists_lift_resolution GA hΛ P
  have hHv : ∀ (i : Fin 2) x, q.hom.toAlgHom ((H ≫ PathForms.eval _ i).hom.toAlgHom x) =
      (P ≫ PathForms.eval _ i).hom.toAlgHom x := fun i x => by
    rw [← hH]
    exact (PathForms.eval_map q i _).symm
  obtain ⟨L, hL⟩ := exists_evalValues_eval_sub GA GQ H v' v (contractionValue GQ q eL l₁)
    (linearCombination_contractionValue_linearD GQ q eL hq l₁)
  have hclass : ∀ x, eL (mapZeroHomology (H ≫ PathForms.eval _ 0) (GA.classZero x)) =
      e₁ (mapZeroHomology ψ (GA.classZero x)) := fun x => by
    have h0 : mapZeroHomology (H ≫ PathForms.eval _ 0) =
        mapZeroHomology (H ≫ PathForms.eval _ v) := by
      rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl
      · rfl
      · exact (mapZeroHomology_eval GQ GA H).symm
    rw [h0, ← classZero_map GQ GA, ← classZero_map GB GA, ← algebraMapInv_hom_apply GQ q eL hq,
      ← algebraMapInv_hom_apply GB ρ₁ e₁ hρ₁, hHv, hv]
    rfl
  have key : ∀ z, e₁.symm (eL (evalValues GA (H ≫ PathForms.eval _ 0) L z)) =
      evalValues GA ψ (fun i => e₁.symm (eL (L i))) z := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero, map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i c =>
      obtain ⟨x, -, rfl⟩ := GA.exists_classZero_eq c
      rw [evalValues_single, evalValues_single, map_mul, map_mul, hclass, e₁.symm_apply_apply]
  refine ⟨fun i => e₁.symm (eL (L i)), fun i _ => ?_⟩
  rw [← key, ← hL i, linearCombination_contractionValue GB ρ₁ e₁ hρ₁,
    linearCombination_contractionValue GQ q eL hq, linearCombination_contractionValue GQ q eL hq,
    map_sub, map_sub, eL.apply_symm_apply, eL.apply_symm_apply, hHv, hHv, hv, hv']
  congr 1
  rw [contractionValue]
  show _ = e₁.symm (scalarContraction C₁ W₁ l₁ (exteriorRingHom g.toRingHom w hw _))
  rw [scalarContraction_exteriorRingHom g.toRingHom w hw hl]
  refine e₁.injective ?_
  rw [e₁.apply_symm_apply]
  obtain ⟨x, -, hx⟩ := GA.exists_classZero_eq
    (e.symm (scalarContraction C W l (ρ.hom.toAlgHom (GA.gen i))))
  rw [← hx, ← classZero_map GB GA, ← algebraMapInv_hom_apply GB ρ₁ e₁ hρ₁]
  have hP : (ρ₁.hom.toAlgHom (ψ.hom.toAlgHom x) : ExteriorAlgebra C₁ W₁) =
      (P ≫ PathForms.eval _ v).hom.toAlgHom x := by rw [hv]; rfl
  have hP' : (P ≫ PathForms.eval _ v').hom.toAlgHom x =
      (exteriorRingHom g.toRingHom w hw (ρ.hom.toAlgHom x) : ExteriorAlgebra C₁ W₁) := by
    rw [hv']; rfl
  have hvv : mapZeroHomology (H ≫ PathForms.eval _ v) =
      mapZeroHomology (H ≫ PathForms.eval _ v') := by
    rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨v', rfl⟩ with rfl | rfl <;>
        simp only [mapZeroHomology_eval GQ GA H]
  rw [hP, ← hHv, algebraMapInv_hom_apply GQ q eL hq, classZero_map GQ GA, hvv,
    ← classZero_map GQ GA, ← algebraMapInv_hom_apply GQ q eL hq, hHv, hP',
    algebraMapInv_exteriorRingHom, algebraMapInv_hom_apply GA ρ e hρ, hx, e.apply_symm_apply]
  rfl

end Values

variable [IsNoetherianRing k] {R R₂ R₁ : CommDGAlgCat.{u} k} (hR : IsSemifree R)
  (hR₂ : IsSemifree R₂) (hR₁ : IsSemifree R₁)
  [Algebra.FiniteType k R.zeroHomology] [Algebra.FiniteType k R₂.zeroHomology]
  [Algebra.FiniteType k R₁.zeroHomology]
  (hqR : IsQuasiSmoothAlgebra ⟨R, hR⟩) (hqR₂ : IsQuasiSmoothAlgebra ⟨R₂, hR₂⟩)
  (hqR₁ : IsQuasiSmoothAlgebra ⟨R₁, hR₁⟩)
  {C C₂ C₁ : Type u} [CommRing C] [Algebra k C] [CommRing C₂] [Algebra k C₂] [CommRing C₁]
  [Algebra k C₁] {W W₂ W₁ : Type u} [AddCommGroup W] [Module C W] [Module k W]
  [IsScalarTower k C W] [AddCommGroup W₂] [Module C₂ W₂] [Module k W₂] [IsScalarTower k C₂ W₂]
  [AddCommGroup W₁] [Module C₁ W₁] [Module k W₁] [IsScalarTower k C₁ W₁]
  {ρ : R ⟶ exteriorDG k C W} {e : R.zeroHomology ≃ₐ[k] C}
  (hρ : ∀ a : zeroCycles R, ρ.hom.toAlgHom a.1 =
    algebraMap C (ExteriorAlgebra C W) (e (CommDGAlgCat.toZeroHomology R a)))
  {ρ₂ : R₂ ⟶ exteriorDG k C₂ W₂} {e₂ : R₂.zeroHomology ≃ₐ[k] C₂}
  (hρ₂ : ∀ a : zeroCycles R₂, ρ₂.hom.toAlgHom a.1 =
    algebraMap C₂ (ExteriorAlgebra C₂ W₂) (e₂ (CommDGAlgCat.toZeroHomology R₂ a)))
  {ρ₁ : R₁ ⟶ exteriorDG k C₁ W₁} {e₁ : R₁.zeroHomology ≃ₐ[k] C₁}
  (hρ₁ : ∀ a : zeroCycles R₁, ρ₁.hom.toAlgHom a.1 =
    algebraMap C₁ (ExteriorAlgebra C₁ W₁) (e₁ (CommDGAlgCat.toZeroHomology R₁ a)))
  {ι ι₂ : Type*} [Fintype ι] {l : ι → Module.Dual C W} {l₂ : ι₂ → Module.Dual C₂ W₂}
  {ξ : ι → DGModule.homCycles (differentials R) (DGModule.self R.obj) (-1)}
  (hξ : ∀ j a, ρ.hom.toAlgHom ((derivationOfCycle (ξ j)).1 a) =
    (contractionDerivation k (l j)).1 (ρ.hom.toAlgHom a))
  {ξ₂ : ι₂ → DGModule.homCycles (differentials R₂) (DGModule.self R₂.obj) (-1)}
  (hξ₂ : ∀ i a, ρ₂.hom.toAlgHom ((derivationOfCycle (ξ₂ i)).1 a) =
    (contractionDerivation k (l₂ i)).1 (ρ₂.hom.toAlgHom a))
  {φ : R ⟶ R₁} {g : C →ₐ[k] C₁} {w : W →+ W₁} {hw : ∀ c x, w (c • x) = g c • w x}
  {P : R ⟶ PathForms.obj (exteriorDG k C₁ W₁)} {v v' : Fin 2}
  (hv : P ≫ PathForms.eval _ v = φ ≫ ρ₁)
  (hv' : P ≫ PathForms.eval _ v' = ρ ≫ exteriorMap g w hw)
  {φ₂ : R₂ ⟶ R₁} {g₂ : C₂ →ₐ[k] C₁} {w₂ : W₂ →+ W₁}
  {hw₂ : ∀ c x, w₂ (c • x) = g₂ c • w₂ x}
  {P₂ : R₂ ⟶ PathForms.obj (exteriorDG k C₁ W₁)} {v₂ v₂' : Fin 2}
  (hv₂ : P₂ ≫ PathForms.eval _ v₂ = φ₂ ≫ ρ₁)
  (hv₂' : P₂ ≫ PathForms.eval _ v₂' = ρ₂ ≫ exteriorMap g₂ w₂ hw₂)
  {m : ι → Module.Dual C₁ W₁} (hm : ∀ j x, m j (w x) = g (l j x))
  {b : ι₂ → ι → C₁} (hb : ∀ i x, ∑ j, b i j * m j (w₂ x) = g₂ (l₂ i x))

include hR hR₂ hR₁ hqR hqR₂ hqR₁ hρ hρ₂ hρ₁ hξ hξ₂ hv hv' hv₂ hv₂' hm hb in
/-- **The classes at a level.**  Over a common refinement of two charts there are classes related
to those of the first chart, and the combinations of them by the matrix comparing the forms are
related to the classes of the second. -/
theorem exists_isRelatedClass_levelClasses [Fact (IsSemifree R₂)] [Fact (IsSemifree R)]
    [Fact (IsSemifree R₁)] :
    ∃ η : ι → DegreeTwoClass R₁, (∀ j, IsRelatedClass φ (DGModule.homClass (ξ j)) (η j)) ∧
      ∀ i, IsRelatedClass φ₂ (DGModule.homClass (ξ₂ i)) (∑ j, e₁.symm (b i j) • η j) := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨GA₂⟩ := FreeGenerators.nonempty_of_isSemifree hR₂
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hR₁
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing R₂.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing R₁.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨nA, xA, hxA⟩ := exists_surjective_classMap (A := R)
  obtain ⟨n₂, x₂, hx₂⟩ := exists_surjective_classMap (A := R₂)
  obtain ⟨nB, xB, hxB⟩ := exists_surjective_classMap (A := R₁)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hqR
  obtain ⟨eA₂, fA₂⟩ := (isQuasiSmoothAlgebra_iff GA₂).1 hqR₂
  obtain ⟨eB, fB⟩ := (isQuasiSmoothAlgebra_iff GB).1 hqR₁
  have cA := Amplitude.exists_contraction GA xA hxA eA fA
  have cA₂ := Amplitude.exists_contraction GA₂ x₂ hx₂ eA₂ fA₂
  have cB := Amplitude.exists_contraction GB xB hxB eB fB
  have hex : ∀ j, ∃ z : DGModule.homCycles (differentials R₁) (DGModule.self R₁.obj) (-1),
      classValue GB GB z.1 = contractionValue GB ρ₁ e₁ (m j) := fun j => by
    obtain ⟨z, hz⟩ := exists_homCycles_classValue GB GB (𝟙 R₁) eB cB
      (contractionValue GB ρ₁ e₁ (m j))
      (fun i hi => contractionValue_of_degree_ne GB ρ₁ e₁ (m j) hi) fun i _ => by
        rw [evalValues_id, linearCombination_contractionValue GB ρ₁ e₁ hρ₁, ρ₁.hom.map_d]
        erw [map_zero, map_zero]
    exact ⟨⟨z.1, z.2⟩, hz⟩
  choose z hz using hex
  refine ⟨fun j => DGModule.homClass (z j), fun j =>
    (isRelatedClass_iff_values GA GB eA cA φ _ _).2 ?_, fun i => ?_⟩
  · rw [classValue_eq_contractionValue GA ρ e hρ (hξ j)]
    exact hz j ▸ isRelatedValues_contractionValue GA ρ e hρ GB ρ₁ e₁ hρ₁ hw P hv hv' (hm j)
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective
    (∑ j, e₁.symm (b i j) • DGModule.homClass (z j))
  rw [← hy]
  refine (isRelatedClass_iff_values GA₂ GB eA₂ cA₂ φ₂ _ _).2 ?_
  obtain ⟨θ, hθ⟩ := exists_classValue_eq_sum (GA := GB) Finset.univ (fun j => e₁.symm (b i j))
    z y hy
  obtain ⟨ψ, hψ⟩ := isRelatedValues_contractionValue GA₂ ρ₂ e₂ hρ₂ GB ρ₁ e₁ hρ₁ hw₂ P₂ hv₂ hv₂'
    (l := l₂ i) (l₁ := ∑ j, b i j • m j) fun x => by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hb i x
  have h : IsImageValues GA₂ GB φ₂ (𝟙 R₁)
      (fun s => mapZeroHomology φ₂ (contractionValue GA₂ ρ₂ e₂ (l₂ i) s))
      (contractionValue GB ρ₁ e₁ (∑ j, b i j • m j)) := ⟨ψ, fun s hs => by
    rw [evalValues_id, Category.comp_id]
    exact hψ s hs⟩
  obtain ⟨ψ', hψ'⟩ := h.congr_right (d' := classValue GB GB y.1) (θ := -θ) fun s hs => by
    rw [evalValues_neg, ← hθ s hs, contractionValue_sum, neg_sub]
    simp only [hz]
  refine ⟨ψ', fun s hs => ?_⟩
  have hs' := hψ' s hs
  rw [evalValues_id, Category.comp_id] at hs'
  rw [classValue_eq_contractionValue GA₂ ρ₂ e₂ hρ₂ (hξ₂ i)]
  exact hs'

end SupportConditions

end DerivedGeometry
