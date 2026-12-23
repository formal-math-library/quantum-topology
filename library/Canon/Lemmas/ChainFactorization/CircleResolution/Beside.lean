/-
Free presentations beside an object.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.PresentationNormalForm

/-!
# Free presentations beside an object

Let the functors `a ↦ B(f a, b)` be freely presented modulo units, compatibly with tensor products.
Then every morphism `f a ⟶ b ⊗ y` is a combination of the generators for `b` beside `y`, uniquely up
to morphisms through the units.

* `ChainFactorization.AnnulusFreeness.PairingData.iSup_beside`
* `ChainFactorization.AnnulusFreeness.PairingData.mem_unitPart_of_besideEval_eq_zero`
-/

universe u

noncomputable section

namespace ChainFactorization.AnnulusFreeness.PairingData

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open scoped DirectSum

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {F : ∀ b : B, FreePresentation (homFunctor f b)}
  {s : Splitting f} (D : PairingData F s) {b y : B}

variable (F) in
/-- A generator as a morphism. -/
def genHom {b : B} (i : (F b).Index) : f.obj ((F b).target i) ⟶ b := (F b).gen i

variable (F s) in
/-- The part of the morphisms to `b ⊗ y` at a pair of generators. -/
def pairHom (a : A) (i : (F b).Index) (i' : (F y).Index) :
    (a ⟶ tensorObj ((F b).target i) ((F y).target i')) →ₗ[R] (f.obj a ⟶ tensorObj b y) :=
  Linear.rightComp R _ (s.ν _ _ ≫ tensorHom (genHom F i) (genHom F i')) ∘ₗ mapLinear f _ _

variable (F s) in
/-- The part of the morphisms to `f t ⊗ y` at a generator for `y`. -/
def sideHom (a t : A) (i' : (F y).Index) :
    (a ⟶ tensorObj t ((F y).target i')) →ₗ[R] (f.obj a ⟶ tensorObj (f.obj t) y) :=
  Linear.rightComp R _ (s.ν _ _ ≫ tensorHom (𝟙 (f.obj t)) (genHom F i')) ∘ₗ mapLinear f _ _

theorem sideHom_comp (a : A) (i : (F b).Index) (i' : (F y).Index)
    (φ : a ⟶ tensorObj ((F b).target i) ((F y).target i')) :
    sideHom F s a _ i' φ ≫ tensorHom (genHom F i) (𝟙 y) = pairHom F s a i i' φ := by
  have h := tensorHom_comp (genHom F i) (genHom F i') (id_mem (f.obj ((F b).target i))) (id_mem y)
  rw [zero_mul, Int.negOnePow_zero, one_smul, Category.id_comp, Category.comp_id] at h
  change (f.map φ ≫ s.ν _ _ ≫ _) ≫ _ = f.map φ ≫ s.ν _ _ ≫ _
  rw [Category.assoc, Category.assoc, h]

theorem map_relabel_gen (a : A) (i : (F b).Index) (i' : (F y).Index)
    (φ : a ⟶ tensorObj ((F b).target i) ((F y).target i')) :
    f.map (φ ≫ (D.relabel i i').hom) ≫ genHom F (D.pair b y (i, i')) = pairHom F s a i i' φ := by
  rw [f.map_comp, Category.assoc]
  exact congrArg (f.map φ ≫ ·) (D.gen_pair i i').symm

include D in
/-- The morphisms to a tensor product are combinations of pairs of generators. -/
theorem iSup_pairHom (a : A) :
    (⊤ : Submodule R (f.obj a ⟶ tensorObj b y)) ≤
      ⨆ (i : (F b).Index) (i' : (F y).Index), LinearMap.range (pairHom F s a i i') := by
  refine ((F (tensorObj b y)).span_gen a).trans (iSup_le fun k => ?_)
  obtain ⟨⟨i, i'⟩, rfl⟩ := (D.pair b y).surjective k
  rintro _ ⟨φ, rfl⟩
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem i'
    ⟨φ ≫ (D.relabel i i').inv, (D.map_relabel_gen a i i' _).symm.trans ?_⟩)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

include D in
/-- **Generation beside an object.** -/
theorem iSup_beside (a : A) :
    (⊤ : Submodule R (f.obj a ⟶ tensorObj b y)) ≤
      ⨆ i : (F b).Index, LinearMap.range (Linear.rightComp R (f.obj a)
        (tensorHom (genHom F i) (𝟙 y))) := by
  refine (D.iSup_pairHom a).trans (iSup_mono fun i => iSup_le fun i' => ?_)
  rintro _ ⟨φ, rfl⟩
  exact ⟨sideHom F s a _ i' φ, sideHom_comp a i i' φ⟩

theorem genHom_mem {b : B} (i : (F b).Index) :
    genHom F i ∈ homDeg (f.obj ((F b).target i)) b ((F b).degree i) := (F b).gen_mem i

theorem sideHom_map (a : A) {t t' : A} (g : t ⟶ t') {p : ℤ}
    (hg : f.map g ∈ homDeg (f.obj t) (f.obj t') p) (i' : (F y).Index)
    (φ : a ⟶ tensorObj t ((F y).target i')) :
    sideHom F s a t i' φ ≫ tensorHom (f.map g) (𝟙 y) =
      (p * (F y).degree i').negOnePow • sideHom F s a t' i' (φ ≫ tensorHom g (𝟙 _)) := by
  have h := tensorHom_comp (f.map g) (genHom F i') (id_mem (f.obj t)) (id_mem y)
  have h' := tensorHom_comp (𝟙 (f.obj t')) (𝟙 _) hg (genHom_mem (F := F) i')
  have hn := congrArg (· ≫ tensorHom (𝟙 (f.obj t')) (genHom F i'))
    (s.natural g (𝟙 ((F y).target i')))
  simp only [f.map_id, Category.assoc] at hn
  rw [zero_mul, Int.negOnePow_zero, one_smul, Category.id_comp, Category.comp_id] at h
  rw [Category.id_comp, Category.comp_id] at h'
  change (f.map φ ≫ s.ν _ _ ≫ _) ≫ _ = _ • (f.map (φ ≫ tensorHom g (𝟙 _)) ≫ s.ν _ _ ≫ _)
  rw [Category.assoc, Category.assoc, h, f.map_comp, Category.assoc, ← hn, h']
  simp only [Units.smul_def, Preadditive.comp_zsmul, smul_smul]
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

include D in
/-- The morphisms to `f t ⊗ y` are combinations of generators for `y` beside `t`. -/
theorem iSup_sideHom (hf : ∀ a a' : A, Function.Surjective (f.map : (a ⟶ a') → _)) (a t : A) :
    (⊤ : Submodule R (f.obj a ⟶ tensorObj (f.obj t) y)) ≤
      ⨆ i' : (F y).Index, LinearMap.range (sideHom F s a t i') := by
  refine (D.iSup_pairHom a).trans (iSup_le fun i => iSup_mono fun i' => ?_)
  rintro _ ⟨φ, rfl⟩
  obtain ⟨g, hg⟩ := hf _ _ (genHom F i)
  rw [← sideHom_comp, ← hg, sideHom_map a g (hg ▸ genHom_mem i), Units.smul_def]
  exact zsmul_mem (LinearMap.mem_range_self _ _) _

/-- The morphisms to a generator for `b` beside `y` that go through a unit. -/
def unitPart (a : A) (y : B) (i : (F b).Index) :
    Submodule R (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y) :=
  ⨆ j, LinearMap.range (Linear.rightComp R (f.obj a)
    (tensorHom (f.map (unitIdem F i j)) (𝟙 y)))

include D in
/-- A pair of generators with a morphism through a unit goes through a unit of the first, or is
zero. -/
theorem sideHom_mem_unitPart (a : A) (i : (F b).Index) (i' : (F y).Index)
    (φ : a ⟶ tensorObj ((F b).target i) ((F y).target i'))
    (hφ : φ ≫ (D.relabel i i').hom ∈ ⨆ j, LinearMap.range (Linear.rightComp R a
      ((F _).unit (D.pair b y (i, i')) j))) :
    sideHom F s a _ i' φ ∈ unitPart a y i := by
  have key : ∀ (x : Fin ((F b).numUnits i) ⊕ Fin ((F y).numUnits i')) (θ : a ⟶ _),
      sideHom F s a _ i' (θ ≫ Sum.elim (fun j => tensorHom (unitIdem F i j) (𝟙 _))
        (fun j => tensorHom (𝟙 _) (unitIdem F i' j)) x) ∈ unitPart a y i := by
    rintro (j | j) θ
    · have h := sideHom_map (s := s) a (unitIdem F i j)
        (f.map_mem (closedDegZero_unitIdem F i j).1) i' θ
      rw [zero_mul, Int.negOnePow_zero, one_smul] at h
      exact Submodule.mem_iSup_of_mem j ⟨_, h⟩
    · have h₀ : f.map (unitIdem F i' j) ≫ genHom F i' = 0 :=
        ((homFunctor f y).act_comp _ _ _).trans ((congrArg _ ((F y).act_unit i' j)).trans
          (map_zero _))
      have h₁ := tensorHom_comp (𝟙 (f.obj ((F b).target i))) (f.map (unitIdem F i' j))
        (id_mem (f.obj ((F b).target i))) (genHom_mem (F := F) i')
      have hn := congrArg (· ≫ tensorHom (𝟙 (f.obj ((F b).target i))) (genHom F i'))
        (s.natural (𝟙 ((F b).target i)) (unitIdem F i' j))
      simp only [f.map_id, Category.assoc] at hn
      rw [h₀, map_zero, smul_zero] at h₁
      rw [h₁, Limits.comp_zero] at hn
      have h : sideHom F s a _ i' (θ ≫ tensorHom (𝟙 ((F b).target i)) (unitIdem F i' j)) = 0 := by
        change f.map (θ ≫ _) ≫ s.ν _ _ ≫ _ = 0
        rw [f.map_comp, Category.assoc, ← hn, Limits.comp_zero]
      rw [Sum.elim_inr, h]
      exact zero_mem _
  have hφ' : φ = (φ ≫ (D.relabel i i').hom) ≫ (D.relabel i i').inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hφ']
  refine (iSup_le fun j => ?_ : (⨆ j, LinearMap.range (Linear.rightComp R a
    ((F _).unit (D.pair b y (i, i')) j))) ≤ (unitPart a y i).comap (sideHom F s a _ i' ∘ₗ
      Linear.rightComp R a (D.relabel i i').inv)) hφ
  rintro _ ⟨ψ, rfl⟩
  have hj : j ∈ ((List.finRange ((F b).numUnits i)).map Sum.inl ++
      (List.finRange ((F y).numUnits i')).map Sum.inr).map (D.unitIndex i i') := by
    rw [D.unitIndex_finRange]
    exact List.mem_finRange j
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hj
  have hx := D.unit_pair i i' x
  rw [← Iso.eq_comp_inv] at hx
  have e := key x (ψ ≫ (F _).unit _ (D.unitIndex i i' x) ≫ (D.relabel i i').inv)
  rw [hx] at e
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at e
  rw [unitIdem, Category.assoc, ← Category.assoc ((F _).unit _ _) ((F _).merge _ _),
    (F _).unit_merge, Category.id_comp] at e
  simpa using e

open Classical in
variable (F b y) in
/-- The combinations of the generators for `b` beside `y`. -/
def besideEval (a : A) :
    (⨁ i : (F b).Index, (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y)) →ₗ[R]
      (f.obj a ⟶ tensorObj b y) :=
  DirectSum.toModule R _ _ fun i => Linear.rightComp R (f.obj a) (tensorHom (genHom F i) (𝟙 y))

include D in
/-- **Relations beside an object** come from units. -/
theorem mem_unitPart_of_besideEval_eq_zero
    (hf : ∀ a a' : A, Function.Surjective (f.map : (a ⟶ a') → _)) (a : A)
    {w : ⨁ i : (F b).Index, (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y)}
    (hw : besideEval F b y a w = 0) (i : (F b).Index) : w i ∈ unitPart a y i := by
  classical
  -- combinations of pairs of generators
  let P := ⨁ p : (F b).Index × (F y).Index,
    (a ⟶ tensorObj ((F b).target p.1) ((F y).target p.2))
  let G : P →ₗ[R] ⨁ i : (F b).Index, (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y) :=
    DirectSum.toModule R _ _ fun p => DirectSum.lof R _
      (fun i : (F b).Index => (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y)) p.1 ∘ₗ
        sideHom F s a _ p.2
  let H : P →ₗ[R] ⨁ k, (a ⟶ (F (tensorObj b y)).target k) :=
    DirectSum.toModule R _ _ fun p => DirectSum.lof R _
      (fun k => (a ⟶ (F (tensorObj b y)).target k)) (D.pair b y p) ∘ₗ
        Linear.rightComp R a (D.relabel p.1 p.2).hom
  have hG : Function.Surjective G := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 fun v _ => ?_)
    rw [← DirectSum.sum_support_of v]
    refine sum_mem fun l _ => ?_
    have h := D.iSup_sideHom hf a ((F b).target l) (Submodule.mem_top (x := v l))
    refine (iSup_le fun i' => ?_ : (⨆ i' : (F y).Index, LinearMap.range (sideHom F s a _ i')) ≤
      (LinearMap.range G).comap (DirectSum.lof R _
        (fun i : (F b).Index => (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y)) l)) h
    rintro _ ⟨φ, rfl⟩
    refine ⟨DirectSum.lof R _ (fun p : (F b).Index × (F y).Index =>
      (a ⟶ tensorObj ((F b).target p.1) ((F y).target p.2))) (l, i') φ, ?_⟩
    exact DirectSum.toModule_lof _ _ _
  obtain ⟨z, rfl⟩ := hG w
  have hGl : ∀ p φ, G (DirectSum.lof R _ (fun p : (F b).Index × (F y).Index =>
      (a ⟶ tensorObj ((F b).target p.1) ((F y).target p.2))) p φ) = DirectSum.lof R _
        (fun i : (F b).Index => (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y)) p.1
          (sideHom F s a _ p.2 φ) := fun p φ => DirectSum.toModule_lof _ _ _
  have hHl : ∀ p φ, H (DirectSum.lof R _ (fun p : (F b).Index × (F y).Index =>
      (a ⟶ tensorObj ((F b).target p.1) ((F y).target p.2))) p φ) = DirectSum.lof R _
        (fun k => (a ⟶ (F (tensorObj b y)).target k)) (D.pair b y p)
          (φ ≫ (D.relabel p.1 p.2).hom) := fun p φ => DirectSum.toModule_lof _ _ _
  have hcomm : besideEval F b y a ∘ₗ G = (F (tensorObj b y)).eval a ∘ₗ H := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun φ => ?_
    simp only [LinearMap.comp_apply]
    rw [hGl, hHl, FreePresentation.eval_lof, besideEval, DirectSum.toModule_lof]
    exact (sideHom_comp a p.1 p.2 φ).trans (D.map_relabel_gen a p.1 p.2 φ).symm
  have hHz : (F (tensorObj b y)).eval a (H z) = 0 := by
    rw [← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply, hw]
  have hz : ∀ p, H z (D.pair b y p) = z p ≫ (D.relabel p.1 p.2).hom := fun p => by
    refine LinearMap.congr_fun (f := DirectSum.component R _
        (fun k => (a ⟶ (F (tensorObj b y)).target k)) (D.pair b y p) ∘ₗ H)
      (g := Linear.rightComp R a (D.relabel p.1 p.2).hom ∘ₗ DirectSum.component R _ _ p)
      (DirectSum.linearMap_ext R fun q => LinearMap.ext fun φ => ?_) z
    simp only [LinearMap.comp_apply]
    rw [hHl]
    rcases eq_or_ne q p with rfl | h
    · rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
      rfl
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg h,
        dif_neg fun e => h ((D.pair b y).injective e), map_zero]
  rw [← DirectSum.sum_support_of z, map_sum, DFinsupp.finsetSum_apply]
  refine sum_mem fun p _ => ?_
  rw [← DirectSum.lof_eq_of R, hGl]
  rcases eq_or_ne p.1 i with rfl | h
  · rw [DirectSum.lof_apply]
    refine D.sideHom_mem_unitPart a p.1 p.2 (z p) ?_
    rw [← hz p]
    exact (F (tensorObj b y)).relations a (H z) hHz _
  · have h0 := DirectSum.of_eq_of_ne (β := fun i : (F b).Index =>
      (f.obj a ⟶ tensorObj (f.obj ((F b).target i)) y)) p.1 i (sideHom F s a _ p.2 (z p)) h.symm
    rw [DirectSum.lof_eq_of, h0]
    exact zero_mem _

end ChainFactorization.AnnulusFreeness.PairingData
