/-
The homology of values of modules as graded vector spaces.
-/
import Canon.ChainFactorization.FieldTheory
import Canon.Lemmas.ChainFactorization.ClosedSector.Formal
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedTensor
import Canon.Lemmas.ChainFactorization.ClosedSector.Tensor
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex

/-!
# Homology as a graded vector space

An internally graded complex *has the homology* of a graded vector space `H` when some linear
maps of each degree give a quasi-isomorphism from `⊕ H n` with differential zero.  Every complex
over a field has the homology of its homology; the property passes along quasi-isomorphisms in
both directions and multiplies along h-split pairings.

* `ChainFactorization.ClosedSector.HasHomology`: the property.
* `ChainFactorization.ClosedSector.HasHomology.pairing`: the Künneth formula along a pairing.
-/

universe u u₁ u₂ u₃

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory DirectSum DerivedExtension
open scoped TensorProduct

variable {K : Type u} [Field K] {ι : Type u₁} {κ : Type u₂} {θ : Type u₃}
  {M : ComplexFamily.{u, u} K ι} {a : ι} {N : ComplexFamily.{u, u} K κ} {b : κ}
  {P : ComplexFamily.{u, u} K θ} {c : θ}

variable (M a) in
/-- The complex at `a` has the homology `H`: there are maps of each degree that together form a
quasi-isomorphism from `⊕ H n` with differential zero. -/
def HasHomology (H : ℤ → ModuleCat.{u} K) : Prop :=
  ∃ f : ∀ n, H n →ₗ[K] M.obj a, (∀ n y, f n y ∈ M.deg a n) ∧
    IsHomologyIso (0 : (⨁ n, H n) →ₗ[K] ⨁ n, H n) (M.d a) (toModule K ℤ (M.obj a) f)

variable (M a) in
/-- The part of degree `n` of an element. -/
def degreePart (n : ℤ) : M.obj a →ₗ[K] M.obj a :=
  (M.deg a n).subtype ∘ₗ DirectSum.component K ℤ _ n ∘ₗ (GComplex.ofFamily M a).parts

theorem degreePart_of_mem {m : ℤ} {x : M.obj a} (hx : x ∈ M.deg a m) (n : ℤ) :
    degreePart M a n x = if m = n then x else 0 := by
  simp only [degreePart, LinearMap.comp_apply, (GComplex.ofFamily M a).parts_of_mem hx]
  split_ifs with h
  · subst h; simp
  · simp [DirectSum.component.of, h]

theorem degreePart_mem (n : ℤ) (x : M.obj a) : degreePart M a n x ∈ M.deg a n :=
  Subtype.coe_prop _

theorem d_degreePart (n : ℤ) (x : M.obj a) :
    M.d a (degreePart M a (n + 1) x) = degreePart M a n (M.d a x) := by
  revert x
  refine (GComplex.ofFamily M a).induction (by simp) (fun {m x} hx => ?_)
    (fun x y hx hy => by simp [hx, hy])
  rw [degreePart_of_mem hx, degreePart_of_mem (M.d_mem hx)]
  split_ifs <;> first | rfl | exact map_zero _ | (exfalso; omega)

theorem mem_boundaries {n : ℤ} {z : cycles M a n} :
    z ∈ boundaries M a n ↔ ∃ w ∈ M.deg a (n + 1), M.d a w = z.1 :=
  Submodule.mem_comap.trans Submodule.mem_map

/-- A degreewise map out of a graded vector space, in one degree. -/
theorem degreePart_toModule {H : ℤ → ModuleCat.{u} K} {f : ∀ n, H n →ₗ[K] M.obj a}
    (hf : ∀ n y, f n y ∈ M.deg a n) (x : ⨁ n, H n) (n : ℤ) :
    degreePart M a n (toModule K ℤ (M.obj a) f x) = f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of m y =>
    rw [← lof_eq_of K, toModule_lof, degreePart_of_mem (hf m y)]
    split_ifs with h
    · subst h; simp
    · simp [lof_eq_of, DirectSum.of_eq_of_ne m n _ (Ne.symm h)]

/-- The homology is determined. -/
theorem HasHomology.nonempty_homology_iso {H : ℤ → ModuleCat.{u} K} (h : HasHomology M a H)
    (n : ℤ) : Nonempty (homology M a n ≅ H n) := by
  obtain ⟨f, hf, hd, hinj, hsurj⟩ := h
  have hcyc : ∀ y, f n y ∈ cycles M a n := fun y => Submodule.mem_inf.2 ⟨hf n y, by
    rw [LinearMap.mem_ker, ← toModule_lof K (φ := f), ← LinearMap.comp_apply (M.d a), ← hd]
    simp⟩
  let g : H n →ₗ[K] (cycles M a n ⧸ boundaries M a n) :=
    (boundaries M a n).mkQ ∘ₗ LinearMap.codRestrict (cycles M a n) (f n) hcyc
  have hzero : ∀ y, g y = 0 → y = 0 := fun y hy => by
    have hy' : (⟨f n y, hcyc y⟩ : cycles M a n) ∈ boundaries M a n :=
      (Submodule.Quotient.mk_eq_zero _).1 hy
    obtain ⟨w, -, hw⟩ := mem_boundaries.1 hy'
    obtain ⟨v, hv⟩ := hinj (lof K ℤ _ n y) (by simp) ⟨w, by rw [toModule_lof]; exact hw⟩
    simp only [LinearMap.zero_apply] at hv
    have h0 := congrArg (component K ℤ (fun m => (H m : Type u)) n) hv
    rw [map_zero, component.lof_self] at h0
    exact h0.symm
  refine ⟨(LinearEquiv.ofBijective g ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hzero),
    fun q => ?_⟩).symm.toModuleIso⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨x, -, w, hw⟩ := hsurj z (Submodule.mem_inf.1 hz).2
  refine ⟨x n, (Submodule.Quotient.eq _).2
    (mem_boundaries.2 ⟨-degreePart M a (n + 1) w, neg_mem (degreePart_mem _ _), ?_⟩)⟩
  rw [Submodule.coe_sub]
  rw [map_neg, d_degreePart, hw, map_sub, degreePart_toModule hf,
    degreePart_of_mem (Submodule.mem_inf.1 hz).1, if_pos rfl]
  exact neg_sub _ _

theorem HasHomology.congr {H H' : ℤ → ModuleCat.{u} K} (h : HasHomology M a H)
    (e : ∀ n, Nonempty (H n ≅ H' n)) : HasHomology M a H' := by
  obtain ⟨f, hf, hq⟩ := h
  let i (n : ℤ) : H' n →ₗ[K] H n := (e n).some.inv.hom
  let j (n : ℤ) : H n →ₗ[K] H' n := (e n).some.hom.hom
  have hji : ∀ n y, j n (i n y) = y := fun n y =>
    congrArg (fun φ => φ.hom y) (e n).some.inv_hom_id
  have hij : ∀ n y, i n (j n y) = y := fun n y =>
    congrArg (fun φ => φ.hom y) (e n).some.hom_inv_id
  have hbij : Function.Bijective (DirectSum.lmap i) := Function.bijective_iff_has_inverse.2
    ⟨DirectSum.lmap j,
      fun t => LinearMap.congr_fun (DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
        simp [hji] : DirectSum.lmap j ∘ₗ DirectSum.lmap i = LinearMap.id) t,
      fun t => LinearMap.congr_fun (DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
        simp [hij] : DirectSum.lmap i ∘ₗ DirectSum.lmap j = LinearMap.id) t⟩
  refine ⟨fun n => f n ∘ₗ i n, fun n y => hf n _, ?_⟩
  convert (IsHomologyIso.of_bijective (dM := (0 : (⨁ n, H' n) →ₗ[K] ⨁ n, H' n)) (dN := 0)
    (f := DirectSum.lmap i) (by simp) hbij).comp hq using 1
  exact DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by simp

variable (M a) in
/-- Every complex over a field has the homology of its homology. -/
theorem hasHomology_homology : HasHomology M a (homology M a) := by
  have hs : ∀ n, ∃ s : homology M a n →ₗ[K] cycles M a n,
      (boundaries M a n).mkQ ∘ₗ s = LinearMap.id := fun n =>
    Module.projective_lifting_property _ LinearMap.id (Submodule.mkQ_surjective _)
  choose s hs using hs
  let f (n : ℤ) : homology M a n →ₗ[K] M.obj a := (cycles M a n).subtype ∘ₗ s n
  have hf : ∀ n y, f n y ∈ M.deg a n := fun n y => (Submodule.mem_inf.1 (s n y).2).1
  refine ⟨f, hf, DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => ?_, fun x _ hx => ?_,
    fun z hz => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, toModule_lof]
    exact ((Submodule.mem_inf.1 (s n y).2).2).symm
  · obtain ⟨w, hw⟩ := hx
    refine ⟨0, (DFinsupp.ext fun n => ?_ : (0 : ⨁ n, homology M a n) = x)⟩
    refine (Eq.symm ?_)
    have hb : s n (x n) ∈ boundaries M a n :=
      mem_boundaries.2 ⟨degreePart M a (n + 1) w, degreePart_mem _ _, ?_⟩
    · exact (LinearMap.congr_fun (hs n) (x n)).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hb)
    rw [d_degreePart, hw, degreePart_toModule hf]
    rfl
  · let C := GComplex.ofFamily M a
    have key : ∀ n, degreePart M a n z ∈ cycles M a n := fun n => Submodule.mem_inf.2
      ⟨degreePart_mem _ _, by
        rw [LinearMap.mem_ker, show n = n - 1 + 1 by ring, d_degreePart, hz, map_zero]⟩
    classical
    refine ⟨∑ n ∈ (C.parts z).support, lof K ℤ _ n ((boundaries M a n).mkQ ⟨_, key n⟩), by simp, ?_⟩
    have hsum : z = ∑ n ∈ (C.parts z).support, degreePart M a n z := by
      conv_lhs => rw [← C.coe_parts z, ← DirectSum.sum_support_of (C.parts z), map_sum]
      exact Finset.sum_congr rfl fun n _ => DirectSum.coeLinearMap_of _ _ _
    rw [map_sum]
    nth_rw 1 [hsum]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun n _ => ?_
    let q : homology M a n := (boundaries M a n).mkQ ⟨_, key n⟩
    have hb : ⟨_, key n⟩ - s n q ∈ boundaries M a n :=
      (Submodule.Quotient.eq _).1 (LinearMap.congr_fun (hs n) q).symm
    obtain ⟨w, -, hw⟩ := mem_boundaries.1 hb
    exact ⟨w, hw.trans (congrArg (_ - ·) (toModule_lof K (φ := f) n _).symm)⟩

/-- Quasi-isomorphisms that keep degrees carry the homology forward. -/
theorem HasHomology.map {H : ℤ → ModuleCat.{u} K} (h : HasHomology M a H)
    {g : M.obj a →ₗ[K] N.obj b} (hg : ∀ {n x}, x ∈ M.deg a n → g x ∈ N.deg b n)
    (hq : IsHomologyIso (M.d a) (N.d b) g) : HasHomology N b H := by
  obtain ⟨f, hf, hq'⟩ := h
  refine ⟨fun n => g ∘ₗ f n, fun n y => hg (hf n y), ?_⟩
  convert hq'.comp hq using 1
  exact DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by simp

/-- Quasi-isomorphisms that keep degrees carry the homology back. -/
theorem HasHomology.comap {H : ℤ → ModuleCat.{u} K} (h : HasHomology N b H)
    {g : M.obj a →ₗ[K] N.obj b} (hg : ∀ {n x}, x ∈ M.deg a n → g x ∈ N.deg b n)
    (hq : IsHomologyIso (M.d a) (N.d b) g) : HasHomology M a H :=
  (hasHomology_homology M a).congr fun n =>
    (((hasHomology_homology M a).map hg hq).nonempty_homology_iso n).elim fun e =>
      (h.nonempty_homology_iso n).map fun e' => e.symm ≪≫ e'

/-- **Künneth formula along a pairing**: a quasi-isomorphism from a tensor product carries the
graded tensor product of the homologies. -/
theorem HasHomology.pairing {X Y : ChainComplex (ModuleCat.{u} K) ℤ}
    (hX : HasHomology M a X.X) (hY : HasHomology N b Y.X)
    {g : M.obj a ⊗[K] N.obj b →ₗ[K] P.obj c}
    (hg : ∀ {p q x y}, x ∈ M.deg a p → y ∈ N.deg b q → g (x ⊗ₜ y) ∈ P.deg c (p + q))
    (hq : IsHomologyIso (tensorD M N a b) (P.d c) g) :
    HasHomology P c (HomologicalComplex.tensorObj X Y).X := by
  classical
  obtain ⟨f, hf, hqf⟩ := hX
  obtain ⟨f', hf', hqf'⟩ := hY
  let C := GComplex.ofFamily M a
  have hten : IsHomologyIso
      (0 : (⨁ n, (X.X n : Type u)) ⊗[K] (⨁ n, (Y.X n : Type u)) →ₗ[K] _) (tensorD M N a b)
      (TensorProduct.map (toModule K ℤ (M.obj a) f) (toModule K ℤ (N.obj b) f')) := by
    have hfε : toModule K ℤ (M.obj a) f ∘ₗ
        DirectSum.lmap (fun n => GComplex.koszul K n • LinearMap.id) =
        degreeSign M a ∘ₗ toModule K ℤ (M.obj a) f :=
      DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, toModule_lof, LinearMap.smul_apply,
          LinearMap.id_apply, map_smul, degreeSign_apply M (hf n y)]
        exact (GComplex.negOnePow_smul n _).symm
    have hanti : M.d a ∘ₗ degreeSign M a + degreeSign M a ∘ₗ M.d a = 0 := by
      refine C.hom_ext fun n x hx => ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        degreeSign_apply M hx, degreeSign_apply M (M.d_mem hx), Units.smul_def, map_zsmul,
        Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]
      rw [mul_neg, mul_one, neg_smul, add_neg_cancel]
    have hinv : degreeSign M a ∘ₗ degreeSign M a = LinearMap.id := by
      refine C.hom_ext fun n x hx => ?_
      rw [LinearMap.comp_apply, degreeSign_apply M hx, Units.smul_def, map_zsmul,
        degreeSign_apply M hx, Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_smul]
      rfl
    have h := IsHomologyIso.tensorMap
      (εA := DirectSum.lmap fun n => GComplex.koszul K n • LinearMap.id)
      (by simp) (LinearMap.ext fun x => M.d_d x) (by simp) (LinearMap.ext fun y => N.d_d y)
      (by simp) hanti hinv hfε hqf hqf'
    convert h using 1
    · simp
    · rfl
  let F := toModule K ℤ (M.obj a) f
  let F' := toModule K ℤ (N.obj b) f'
  let T := totalTensorEquiv X Y
  refine ⟨fun n => g ∘ₗ TensorProduct.map F F' ∘ₗ totalTensorPart X Y n, fun n t => ?_, ?_⟩
  · have h0 : (P.deg c n).mkQ ∘ₗ g ∘ₗ TensorProduct.map F F' ∘ₗ totalTensorPart X Y n = 0 :=
      tensorObj_hom_ext fun p q h x y => by
        simp only [LinearMap.comp_apply, totalTensorPart_summand, TensorProduct.map_tmul, F, F',
          toModule_lof, LinearMap.zero_apply]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h ▸ hg (hf p x) (hf' q y))
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h0 t)
  · convert ((IsHomologyIso.of_bijective
      (dM := (0 : (⨁ n, ((HomologicalComplex.tensorObj X Y).X n : Type u)) →ₗ[K] _))
      (dN := 0) (f := T.toLinearMap) (by simp) T.bijective).comp hten).comp hq using 1
    refine DirectSum.linearMap_ext K fun n => LinearMap.ext fun t => ?_
    simp only [LinearMap.comp_apply, toModule_lof, LinearEquiv.coe_coe, T]
    refine congrArg (fun z => g (TensorProduct.map F F' z)) ?_
    exact (toModule_lof K (φ := totalTensorPart X Y) n t).symm

/-- A generator of the homology in degree zero gives the homology of the ground field. -/
theorem hasHomology_tensorUnit {x : M.obj a} (hx : x ∈ M.deg a 0)
    (hq : IsHomologyIso (0 : K →ₗ[K] K) (M.d a) (LinearMap.toSpanSingleton K (M.obj a) x)) :
    HasHomology M a
      (HomologicalComplex.tensorUnit (ModuleCat.{u} K) (ComplexShape.down ℤ)).X := by
  classical
  let U := HomologicalComplex.tensorUnit (ModuleCat.{u} K) (ComplexShape.down ℤ)
  let e : U.X 0 ≅ ModuleCat.of K K := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 _
  let f (n : ℤ) : U.X n →ₗ[K] M.obj a :=
    if h : n = 0 then LinearMap.toSpanSingleton K _ x ∘ₗ (U.XIsoOfEq h ≪≫ e).hom.hom else 0
  have hne : ∀ n, n ≠ 0 → Subsingleton (U.X n) := fun n hn =>
    ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ n hn)
  refine ⟨f, fun n y => ?_, ?_⟩
  · simp only [f]
    split_ifs with h
    · subst h
      exact Submodule.smul_mem _ _ hx
    · exact zero_mem _
  let T : (⨁ n, (U.X n : Type u)) →ₗ[K] K := e.hom.hom ∘ₗ component K ℤ _ 0
  have hbij : Function.Bijective T := by
    refine Function.bijective_iff_has_inverse.2 ⟨lof K ℤ _ 0 ∘ₗ e.inv.hom, fun t => ?_, fun k => ?_⟩
    · refine DFinsupp.ext fun n => ?_
      by_cases hn : n = 0
      · subst hn
        simp [T, DirectSum.component, DFinsupp.lapply, lof_eq_of]
      · exact (hne n hn).elim _ _
    · simp [T]
  convert (IsHomologyIso.of_bijective (dM := (0 : (⨁ n, (U.X n : Type u)) →ₗ[K] _))
    (dN := (0 : K →ₗ[K] K)) (f := T) (by simp) hbij).comp hq using 1
  refine DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => ?_
  by_cases hn : n = 0
  · subst hn
    simp only [T, f, dif_pos, LinearMap.comp_apply, toModule_lof]
    erw [component.lof_self]
    rfl
  · have := hne n hn
    simp [Subsingleton.elim y 0]

section Value

variable {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A] [ChainDGCategory K A]
  [DGSymmetricMonoidalCategory K A] {E : DGSymmetricMonoidalCategory.LeftModule.{u, u, u, u} K A}

/-- A chain of the value complex as an element of the value. -/
def valueVal (a : A) (n : ℤ) : (valueComplex E a).X n →ₗ[K] E.obj a := (E.deg a n).subtype

theorem valueVal_mem (a : A) {n : ℤ} (x : (valueComplex E a).X n) :
    valueVal a n x ∈ E.deg a n :=
  (show E.deg a n from x).2

theorem valueVal_injective (a : A) (n : ℤ) : Function.Injective (valueVal (E := E) a n) :=
  Subtype.val_injective

theorem valueVal_d (a : A) {i j : ℤ} (h : j + 1 = i) (x : (valueComplex E a).X i) :
    valueVal a j (((valueComplex E a).d i j).hom x) = E.d a (valueVal a i x) := by
  subst h
  simp [valueComplex, valueVal]
  rfl

/-- The homology of the value as a chain complex is the homology of the value. -/
theorem nonempty_valueComplex_homology_iso (a : A) (n : ℤ) :
    Nonempty ((valueComplex E a).homology n ≅ homology E.toComplexFamily a n) := by
  obtain ⟨e⟩ := nonempty_homology_iso (valueComplex E a) n
  have hcyc : ∀ z : cyclesAt (valueComplex E a) n,
      valueVal a n z.1 ∈ cycles E.toComplexFamily a n := fun z =>
    Submodule.mem_inf.2 ⟨valueVal_mem a _, by
      rw [LinearMap.mem_ker, ← valueVal_d a (sub_add_cancel n 1), LinearMap.mem_ker.1 z.2,
        map_zero]⟩
  let g : cyclesAt (valueComplex E a) n →ₗ[K]
      (cycles E.toComplexFamily a n ⧸ boundaries E.toComplexFamily a n) :=
    (boundaries E.toComplexFamily a n).mkQ ∘ₗ LinearMap.codRestrict _
      (valueVal a n ∘ₗ (cyclesAt (valueComplex E a) n).subtype) hcyc
  have hker : LinearMap.ker g =
      (boundariesAt (valueComplex E a) n).comap (cyclesAt (valueComplex E a) n).subtype := by
    refine Submodule.ext fun z => ?_
    constructor
    · intro hz
      have hz' : (⟨_, hcyc z⟩ : cycles E.toComplexFamily a n) ∈ boundaries E.toComplexFamily a n :=
        (Submodule.Quotient.mk_eq_zero _).1 hz
      obtain ⟨w, hw, hd⟩ := mem_boundaries.1 hz'
      exact ⟨(⟨w, hw⟩ : E.deg a (n + 1)), valueVal_injective a n ((valueVal_d a rfl _).trans hd)⟩
    · rintro ⟨w, hw⟩
      have hz' : (⟨_, hcyc z⟩ : cycles E.toComplexFamily a n) ∈ boundaries E.toComplexFamily a n :=
        mem_boundaries.2 ⟨valueVal a (n + 1) w, valueVal_mem a w,
          (valueVal_d a rfl w).symm.trans (congrArg (valueVal a n) hw)⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 hz'
  have hsurj : Function.Surjective g := fun q => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨⟨(⟨z, (Submodule.mem_inf.1 hz).1⟩ : E.deg a n), valueVal_injective a _ ?_⟩, rfl⟩
    rw [map_zero]
    exact (valueVal_d a (sub_add_cancel n 1) _).trans (Submodule.mem_inf.1 hz).2
  exact ⟨e ≪≫ ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (g.quotKerEquivOfSurjective hsurj)).toModuleIso⟩

end Value

end ChainFactorization.ClosedSector
