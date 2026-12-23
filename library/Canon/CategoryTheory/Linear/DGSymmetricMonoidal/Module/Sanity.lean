import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module
import Canon.Lemmas.CategoryTheory.Linear.DeRhamDG
import Canon.Lemmas.CategoryTheory.Linear.DegreeZeroDG
import Canon.Lemmas.CategoryTheory.Linear.KoszulDG
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic

universe w v u

namespace CategoryTheory.DGSMModuleSanity

open ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

def dmul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

def deg (n : ℤ) : Submodule ℚ (ℚ × ℚ) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨fun h => by simp [ha0 h, hb0 h], fun h => by simp [ha1 h, hb1 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨h0, h1⟩
    exact ⟨fun h => by simp [h0 h], fun h => by simp [h1 h]⟩

theorem mem_deg {n : ℤ} {x : ℚ × ℚ} : x ∈ deg n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0) :=
  Iff.rfl

theorem deg_cases {n : ℤ} {x : ℚ × ℚ} (h : x ∈ deg n) :
    (n = 0 ∧ x.2 = 0) ∨ (n = 1 ∧ x.1 = 0) ∨ x = 0 := by
  obtain ⟨h0, h1⟩ := mem_deg.1 h
  by_cases hn0 : n = 0
  · exact Or.inl ⟨hn0, h1 (by omega)⟩
  · by_cases hn1 : n = 1
    · exact Or.inr (Or.inl ⟨hn1, h0 hn0⟩)
    · exact Or.inr (Or.inr (Prod.ext (h0 hn0) (h1 hn1)))

def proj0 : ℚ × ℚ →ₗ[ℚ] deg 0 :=
  LinearMap.codRestrict (deg 0) (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
    (fun _ => ⟨fun h => absurd rfl h, fun _ => rfl⟩)

def proj1 : ℚ × ℚ →ₗ[ℚ] deg 1 :=
  LinearMap.codRestrict (deg 1) (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
    (fun _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩)

def decomposeHom : ℚ × ℚ →+ DirectSum ℤ (fun n => ↥(deg n)) :=
  (DirectSum.of (fun n => ↥(deg n)) 0).comp proj0.toAddMonoidHom +
    (DirectSum.of (fun n => ↥(deg n)) 1).comp proj1.toAddMonoidHom

@[instance_reducible]
def decomp : DirectSum.Decomposition deg :=
  DirectSum.Decomposition.ofAddHom _ decomposeHom
    (AddMonoidHom.ext fun x => by
      simp [decomposeHom]
      show ((x.1, 0) : ℚ × ℚ) + (0, x.2) = x
      simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl
      · have a : proj0 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext rfl h2.symm)
        have b : proj1 y = 0 := Subtype.ext (Prod.ext rfl h2)
        simp [decomposeHom, a, b]
      · have a : proj0 y = 0 := Subtype.ext (Prod.ext h1 rfl)
        have b : proj1 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext h1.symm rfl)
        simp [decomposeHom, a, b]
      · simp
        exact (map_zero (DirectSum.of (fun i => ↥(deg i)) i)).symm)

def dd (c : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (c * x.2, 0)
  map_add' a b := Prod.ext (by simp [mul_add]) (by simp)
  map_smul' r a := Prod.ext (by simp; ring) (by simp)

@[simp] theorem dd_apply (c : ℚ) (x : ℚ × ℚ) : dd c x = (c * x.2, 0) := rfl

theorem dmul_one_left (x : ℚ × ℚ) : dmul (1, 0) x = x :=
  Prod.ext (by simp [dmul]) (by simp [dmul])

theorem dmul_one_right (x : ℚ × ℚ) : dmul x (1, 0) = x :=
  Prod.ext (by simp [dmul]) (by simp [dmul])

theorem dmul_assoc (x y z : ℚ × ℚ) : dmul (dmul x y) z = dmul x (dmul y z) :=
  Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)

theorem dmul_add_left (x x' y : ℚ × ℚ) : dmul (x + x') y = dmul x y + dmul x' y :=
  Prod.ext (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)

theorem dmul_add_right (x y y' : ℚ × ℚ) : dmul x (y + y') = dmul x y + dmul x y' :=
  Prod.ext (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)

theorem dmul_smul_left (r : ℚ) (x y : ℚ × ℚ) : dmul (r • x) y = r • dmul x y :=
  Prod.ext (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dmul_smul_right (r : ℚ) (x y : ℚ × ℚ) : dmul x (r • y) = r • dmul x y :=
  Prod.ext (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dd_dd (c : ℚ) (x : ℚ × ℚ) : dd c (dd c x) = 0 := Prod.ext (by simp) (by simp)

theorem dd_mem (c : ℚ) {n : ℤ} {x : ℚ × ℚ} (hx : x ∈ deg n) : dd c x ∈ deg (n - 1) :=
  mem_deg.2 ⟨fun h => by simp [(mem_deg.1 hx).2 (by omega)], fun _ => rfl⟩

theorem dmul_mem {p q : ℤ} {x y : ℚ × ℚ} (hx : x ∈ deg p) (hy : y ∈ deg q) :
    dmul x y ∈ deg (p + q) := by
  obtain ⟨hx1, hx2⟩ := mem_deg.1 hx
  obtain ⟨hy1, hy2⟩ := mem_deg.1 hy
  refine mem_deg.2 ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [dmul]
  · by_cases hp : p = 0
    · rw [hy1 (by omega), mul_zero]
    · rw [hx1 hp, zero_mul]
  · by_cases hp : p = 0
    · rw [hx2 (by omega), hy2 (by omega)]; ring
    · rw [hx1 hp]
      by_cases hp1 : p = 1
      · rw [hy1 (by omega)]; ring
      · rw [hx2 hp1]; ring

theorem leibniz_right (c : ℚ) {q : ℤ} (x : ℚ × ℚ) {y : ℚ × ℚ} (hy : y ∈ deg q) :
    dd c (dmul x y) = dmul x (dd c y) + q.negOnePow • dmul (dd c x) y := by
  rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem leibniz_left (c : ℚ) {p : ℤ} {x : ℚ × ℚ} (y : ℚ × ℚ) (hx : x ∈ deg p) :
    dd c (dmul x y) = dmul (dd c x) y + p.negOnePow • dmul x (dd c y) := by
  rcases deg_cases hx with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem interchange {p q : ℤ} {x : ℚ × ℚ} (x' y : ℚ × ℚ) {y' : ℚ × ℚ} (hx : x ∈ deg p)
    (hy' : y' ∈ deg q) :
    dmul (dmul x y) (dmul x' y') = (p * q).negOnePow • dmul (dmul x x') (dmul y y') := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy' with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem comm_sign {p q : ℤ} {x y : ℚ × ℚ} (hx : x ∈ deg p) (hy : y ∈ deg q) :
    dmul (dmul x y) (1, 0) = (p * q).negOnePow • dmul (1, 0) (dmul y x) := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

inductive DualObj (c : ℚ) : Type
  | star

namespace DualObj

variable (c : ℚ)

instance : Category (DualObj c) where
  Hom _ _ := ℚ × ℚ
  id _ := (1, 0)
  comp f g := dmul f g
  id_comp f := dmul_one_left f
  comp_id f := dmul_one_right f
  assoc f g h := dmul_assoc f g h

@[simp] theorem comp_def {X Y Z : DualObj c} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = dmul f g := rfl

@[simp] theorem id_def (X : DualObj c) : 𝟙 X = ((1 : ℚ), (0 : ℚ)) := rfl

instance : Preadditive (DualObj c) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℚ × ℚ))
  add_comp _ _ _ f f' g := dmul_add_left f f' g
  comp_add _ _ _ f g g' := dmul_add_right f g g'

instance : Linear ℚ (DualObj c) where
  homModule _ _ := inferInstanceAs (Module ℚ (ℚ × ℚ))
  smul_comp _ _ _ r f g := dmul_smul_left r f g
  comp_smul _ _ _ f r g := dmul_smul_right r f g

instance : ChainDGCategory ℚ (DualObj c) where
  homDeg _ _ := deg
  decomposition _ _ := decomp
  d _ _ := dd c
  d_mem hx := dd_mem c hx
  d_d x := dd_dd c x
  id_mem _ := mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩
  comp_mem hf hg := dmul_mem hf hg
  d_comp f _ hg := leibniz_right c f hg

@[simp] theorem d_eq (X Y : DualObj c) (x : X ⟶ Y) : d X Y x = (c * x.2, 0) := rfl

instance : DGSymmetricMonoidalCategory ℚ (DualObj c) where
  tensorObj _ _ := .star
  tensorHom := Linear.comp (S := ℚ) (DualObj.star : DualObj c) .star .star
  tensorHom_mem hf hg := dmul_mem hf hg
  d_tensorHom g hf := leibniz_left c g hf
  tensorHom_id _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  tensorHom_comp f' g := fun hf hg' => interchange f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := (closedDegZero (DualObj c)).id_mem _
  associator_naturality f g h := Prod.ext (by simp [dmul]; ring) (by simp [dmul]; ring)
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := (closedDegZero (DualObj c)).id_mem _
  braiding_naturality hf hg := comm_sign hf hg
  pentagon _ _ _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  hexagon _ _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])

def eps : (DualObj.star : DualObj c) ⟶ .star := ((0 : ℚ), (1 : ℚ))

theorem eps_mem (c : ℚ) : eps c ∈ homDeg (DualObj.star : DualObj c) .star 1 :=
  mem_deg.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem d_eps : ChainDGCategory.d _ _ (eps 1) = 𝟙 (DualObj.star : DualObj 1) :=
  Prod.ext (by simp [eps]) rfl

end DualObj

open DualObj

def mulL : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ dmul dmul_add_left dmul_smul_left dmul_add_right dmul_smul_right

theorem leftModule_regular (c : ℚ) :
    ∃ M : LeftModule ℚ (DualObj c), M.obj .star = ModuleCat.of ℚ (ℚ × ℚ) :=
  ⟨{ obj := fun _ => ModuleCat.of ℚ (ℚ × ℚ)
     deg := fun _ => deg
     decomposition := fun _ => decomp
     d := fun _ => dd c
     d_mem := fun h => dd_mem c h
     d_d := fun m => dd_dd c m
     act := fun {_ _} => mulL.flip
     act_mem := fun hf hm => dmul_mem hm hf
     d_act := fun m => fun hf => leibniz_right c m hf
     act_id := fun m => dmul_one_right m
     act_comp := fun f g m => (dmul_assoc m f g).symm
     μ := fun _ _ => TensorProduct.lift mulL
     μ_mem := fun hm hm' => dmul_mem hm hm'
     d_μ := fun m' => fun hm => leibniz_left c m' hm
     μ_act := fun f => fun m' hm hg => interchange m' f hm hg
     μ_assoc := fun m m' m'' => (dmul_one_right _).trans (dmul_assoc m m' m'')
     μ_braiding := fun hm hm' => by
       have h := comm_sign hm hm'
       rw [dmul_one_left] at h
       exact h }, rfl⟩

theorem rightModule_regular (c : ℚ) :
    ∃ P : RightModule ℚ (DualObj c), P.obj .star = ModuleCat.of ℚ (ℚ × ℚ) :=
  ⟨{ obj := fun _ => ModuleCat.of ℚ (ℚ × ℚ)
     deg := fun _ => deg
     decomposition := fun _ => decomp
     d := fun _ => dd c
     d_mem := fun h => dd_mem c h
     d_d := fun m => dd_dd c m
     act := fun {_ _} => mulL
     act_mem := fun hf hm => dmul_mem hf hm
     d_act := fun f => fun hm => leibniz_right c f hm
     act_id := fun m => dmul_one_left m
     act_comp := fun f g m => dmul_assoc f g m
     μ := fun _ _ => TensorProduct.lift mulL
     μ_mem := fun hm hm' => dmul_mem hm hm'
     d_μ := fun m' => fun hm => leibniz_left c m' hm
     μ_act := fun g m => fun hf hm' => interchange g m hf hm'
     μ_assoc := fun m m' m'' => (dmul_one_left _).trans (dmul_assoc m m' m'').symm
     μ_braiding := fun hm hm' => by
       have h := comm_sign hm' hm
       rw [dmul_one_right, dmul_one_left, mul_comm] at h
       exact (dmul_one_left _).trans h }, rfl⟩

theorem leftModule_acyclic (M : LeftModule ℚ (DualObj 1)) {m : M.obj .star}
    (hm : M.d _ m = 0) : M.d _ (M.act (eps 1) m) = m := by
  rw [M.d_act m (eps_mem 1), d_eps, M.act_id, hm, map_zero, smul_zero, add_zero]

theorem rightModule_acyclic (P : RightModule ℚ (DualObj 1)) {q : ℤ} {m : P.obj .star}
    (hq : m ∈ P.deg _ q) (hm : P.d _ m = 0) : P.d _ (P.act (eps 1) m) = q.negOnePow • m := by
  rw [P.d_act (eps 1) hq, d_eps, P.act_id, hm, map_zero, zero_add]

theorem leftModule_odd_sq {c : ℚ} (M : LeftModule ℚ (DualObj c)) {p : ℤ} (hp : Odd p)
    {m : M.obj .star} (hm : m ∈ M.deg _ p) : M.μ _ _ (m ⊗ₜ m) = 0 := by
  have h := M.μ_braiding hm hm
  rw [show (braiding (DualObj.star : DualObj c) .star).hom = 𝟙 _ from rfl, M.act_id,
    Int.negOnePow_odd _ (hp.mul hp)] at h
  have h2 : (2 : ℚ) • M.μ _ _ (m ⊗ₜ m) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    rw [Units.neg_smul, one_smul, neg_add_cancel]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

section General

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℚ A] [ChainDGCategory ℚ A]
  [DGSymmetricMonoidalCategory ℚ A]

theorem leftModule_hom_scalar {M : LeftModule ℚ A} (φ : LeftModule.Hom M M) (r : ℚ)
    (hφ : ∀ X (n : M.obj X), φ.app X n = r • n) {X Y : A} (m : M.obj X) (m' : M.obj Y)
    (h : M.μ X Y (m ⊗ₜ m') ≠ 0) : r = 0 ∨ r = 1 := by
  have e := φ.app_μ m m'
  rw [hφ, hφ, hφ, TensorProduct.smul_tmul_smul, map_smul] at e
  have h0 : (r * r - r) • M.μ X Y (m ⊗ₜ m') = 0 := by rw [sub_smul, ← e, sub_self]
  have hr : r * (r - 1) = 0 := by rw [mul_sub, mul_one]; exact (smul_eq_zero.1 h0).resolve_right h
  rcases mul_eq_zero.1 hr with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.1 h1)

theorem rightModule_hom_scalar {P : RightModule ℚ A} (φ : RightModule.Hom P P) (r : ℚ)
    (hφ : ∀ X (n : P.obj X), φ.app X n = r • n) {X Y : A} (m : P.obj X) (m' : P.obj Y)
    (h : P.μ X Y (m ⊗ₜ m') ≠ 0) : r = 0 ∨ r = 1 := by
  have e := φ.app_μ m m'
  rw [hφ, hφ, hφ, TensorProduct.smul_tmul_smul, map_smul] at e
  have h0 : (r * r - r) • P.μ X Y (m ⊗ₜ m') = 0 := by rw [sub_smul, ← e, sub_self]
  have hr : r * (r - 1) = 0 := by rw [mul_sub, mul_one]; exact (smul_eq_zero.1 h0).resolve_right h
  rcases mul_eq_zero.1 hr with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.1 h1)

theorem bimodule_ract_homotopy (M : Bimodule ℚ A (DualObj 1)) {a : A} {q : ℤ}
    {m : M.obj (a, .star)} (hq : m ∈ M.deg _ q) (hm : M.d _ m = 0) :
    M.d _ (M.ract (eps 1) m) = q.negOnePow • m := by
  rw [M.d_ract (eps 1) hq, d_eps, M.ract_id, hm, map_zero, zero_add]

theorem bimodule_lact_homotopy (M : Bimodule ℚ (DualObj 1) A) {b : A}
    {m : M.obj (.star, b)} (hm : M.d _ m = 0) : M.d _ (M.lact (eps 1) m) = m := by
  rw [M.d_lact m (eps_mem 1), d_eps, M.lact_id, hm, map_zero, smul_zero, add_zero]

theorem diagonal_μ_id (a a' : A) :
    (Bimodule.diagonal ℚ A).μ a a' a a' ((𝟙 a : a ⟶ a) ⊗ₜ (𝟙 a' : a' ⟶ a')) = 𝟙 (tensorObj a a') :=
  tensorHom_id a a'

end General

theorem diagonal_eps_cycle_iff (c : ℚ) :
    (Bimodule.diagonal ℚ (DualObj c)).d (.star, .star) (eps c) = 0 ↔ c = 0 := by
  show ((c * 1, 0) : ℚ × ℚ) = 0 ↔ c = 0
  simp [Prod.ext_iff]

theorem diagonal_acyclic :
    (Bimodule.diagonal ℚ (DualObj 1)).d _ ((Bimodule.diagonal ℚ (DualObj 1)).ract (eps 1)
      (𝟙 (DualObj.star : DualObj 1))) = 𝟙 (DualObj.star : DualObj 1) := by
  show dd 1 (dmul (eps 1) (1, 0)) = ((1 : ℚ), (0 : ℚ))
  simp [eps, dmul]

section NatTrans

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℚ A] [ChainDGCategory ℚ A]
  [DGSymmetricMonoidalCategory ℚ A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℚ B]
  [ChainDGCategory ℚ B] [DGSymmetricMonoidalCategory ℚ B]

theorem dgsmNatTrans_id (F : DGSymmetricMonoidalFunctor ℚ A B) :
    ∃ φ : DGSymmetricMonoidalNatTrans F F, ∀ X, φ.app X = 𝟙 (F.obj X) :=
  ⟨⟨fun X => 𝟙 (F.obj X), fun X => (closedDegZero B).id_mem (F.obj X),
    fun f => by rw [Category.comp_id, Category.id_comp],
    fun X Y => by rw [tensorHom_id, Category.comp_id, Category.id_comp]⟩, fun _ => rfl⟩

end NatTrans

def epsScale (s : ℚ) : DGSymmetricMonoidalFunctor ℚ (DualObj 0) (DualObj 0) where
  obj _ := .star
  map f := ((f.1, s * f.2) : ℚ × ℚ)
  map_id _ := Prod.ext rfl (mul_zero s)
  map_comp f g := by
    change ((dmul f g).1, s * (dmul f g).2) = dmul (f.1, s * f.2) (g.1, s * g.2)
    exact Prod.ext rfl (by simp only [dmul]; ring)
  map_add f g := Prod.ext rfl (mul_add s f.2 g.2)
  map_smul r f := Prod.ext rfl (by
    change s * (r * f.2) = r * (s * f.2)
    ring)
  map_mem h := mem_deg.2 ⟨fun h' => (mem_deg.1 h).1 h', fun h' => by
    change s * _ = 0
    rw [(mem_deg.1 h).2 h', mul_zero]⟩
  map_d f := Prod.ext (by
    change (0 : ℚ) * f.2 = 0 * (s * f.2)
    simp) (by
    change s * 0 = 0
    simp)
  μ _ _ := 𝟙 (DualObj.star : DualObj 0)
  μ_mem _ _ := (closedDegZero (DualObj 0)).id_mem _
  μ_natural f g := by
    change dmul (dmul (f.1, s * f.2) (g.1, s * g.2)) (1, 0) =
      dmul (1, 0) ((dmul f g).1, s * (dmul f g).2)
    exact Prod.ext (by simp [dmul]) (by simp [dmul]; ring)
  associativity _ _ _ := by
    change dmul (dmul (1, 0) (1, 0)) (dmul (1, 0) ((1 : ℚ), s * 0)) =
      dmul (1, 0) (dmul (dmul (1, 0) (1, 0)) (1, 0))
    exact Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := by
    change dmul (1, 0) (1, 0) = dmul (1, 0) ((1 : ℚ), s * 0)
    exact Prod.ext (by simp [dmul]) (by simp [dmul])

theorem epsScale_app_snd {s t : ℚ} (φ : DGSymmetricMonoidalNatTrans (epsScale s) (epsScale t)) :
    (φ.app .star).2 = 0 :=
  (mem_deg.1 (φ.app_mem .star).1).2 (by decide)

theorem epsScale_natTrans_eq_zero {s t : ℚ} (hst : s ≠ t)
    (φ : DGSymmetricMonoidalNatTrans (epsScale s) (epsScale t)) : φ.app .star = 0 := by
  have h2 := epsScale_app_snd φ
  have e := congrArg (fun p : ℚ × ℚ => p.2) (φ.naturality (eps 0))
  change (dmul ((0 : ℚ), s * 1) (φ.app .star)).2 = (dmul (φ.app .star) ((0 : ℚ), t * 1)).2 at e
  simp only [dmul, h2, zero_mul, mul_zero, mul_one, add_zero, zero_add] at e
  have h1 : (s - t) * (φ.app .star).1 = 0 := by rw [sub_mul, e, mul_comm, sub_self]
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hst)) h2

theorem epsScale_natTrans_idem {s : ℚ} (φ : DGSymmetricMonoidalNatTrans (epsScale s) (epsScale s)) :
    φ.app .star = 0 ∨ φ.app .star = 𝟙 (DualObj.star : DualObj 0) := by
  have h2 := epsScale_app_snd φ
  have e := congrArg (fun p : ℚ × ℚ => p.1) (φ.app_μ .star .star)
  change (dmul (1, 0) (φ.app .star)).1 = (dmul (dmul (φ.app .star) (φ.app .star)) (1, 0)).1 at e
  simp only [dmul, one_mul, mul_one] at e
  have h : (φ.app .star).1 * ((φ.app .star).1 - 1) = 0 := by rw [mul_sub, mul_one, ← e, sub_self]
  rcases mul_eq_zero.1 h with h1 | h1
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext (sub_eq_zero.1 h1) h2)

section Inhabitants

def epsComplex (c : ℚ) : ComplexFamily ℚ (DualObj c) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := deg
  decomposition _ := decomp
  d _ := dd c
  d_mem h := dd_mem c h
  d_d m := dd_dd c m

def leftRegular (c : ℚ) : LeftModule ℚ (DualObj c) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := deg
  decomposition _ := decomp
  d _ := dd c
  d_mem h := dd_mem c h
  d_d m := dd_dd c m
  act {_ _} := mulL.flip
  act_mem hf hm := dmul_mem hm hf
  d_act m hf := leibniz_right c m hf
  act_id m := dmul_one_right m
  act_comp f g m := (dmul_assoc m f g).symm
  μ _ _ := TensorProduct.lift mulL
  μ_mem hm hm' := dmul_mem hm hm'
  d_μ m' hm := leibniz_left c m' hm
  μ_act f := fun m' hm hg => interchange m' f hm hg
  μ_assoc m m' m'' := (dmul_one_right _).trans (dmul_assoc m m' m'')
  μ_braiding hm hm' := by
    have h := comm_sign hm hm'
    rw [dmul_one_left] at h
    exact h

def rightRegular (c : ℚ) : RightModule ℚ (DualObj c) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := deg
  decomposition _ := decomp
  d _ := dd c
  d_mem h := dd_mem c h
  d_d m := dd_dd c m
  act {_ _} := mulL
  act_mem hf hm := dmul_mem hf hm
  d_act f := fun hm => leibniz_right c f hm
  act_id m := dmul_one_left m
  act_comp f g m := dmul_assoc f g m
  μ _ _ := TensorProduct.lift mulL
  μ_mem hm hm' := dmul_mem hm hm'
  d_μ m' hm := leibniz_left c m' hm
  μ_act g m := fun hf hm' => interchange g m hf hm'
  μ_assoc m m' m'' := (dmul_one_left _).trans (dmul_assoc m m' m'').symm
  μ_braiding hm hm' := by
    have h := comm_sign hm' hm
    rw [dmul_one_right, dmul_one_left, mul_comm] at h
    exact (dmul_one_left _).trans h

def deg2 (n : ℤ) : Submodule ℚ ((ℚ × ℚ) × (ℚ × ℚ)) := (deg n).prod (deg n)

theorem mem_deg2 {n : ℤ} {x : (ℚ × ℚ) × (ℚ × ℚ)} :
    x ∈ deg2 n ↔ x.1 ∈ deg n ∧ x.2 ∈ deg n :=
  Submodule.mem_prod

def proj0₂ : (ℚ × ℚ) × (ℚ × ℚ) →ₗ[ℚ] deg2 0 :=
  LinearMap.codRestrict (deg2 0)
    (LinearMap.prodMap ((deg 0).subtype ∘ₗ proj0) ((deg 0).subtype ∘ₗ proj0))
    (fun x => mem_deg2.2 ⟨(proj0 x.1).2, (proj0 x.2).2⟩)

def proj1₂ : (ℚ × ℚ) × (ℚ × ℚ) →ₗ[ℚ] deg2 1 :=
  LinearMap.codRestrict (deg2 1)
    (LinearMap.prodMap ((deg 1).subtype ∘ₗ proj1) ((deg 1).subtype ∘ₗ proj1))
    (fun x => mem_deg2.2 ⟨(proj1 x.1).2, (proj1 x.2).2⟩)

def decomposeHom2 : (ℚ × ℚ) × (ℚ × ℚ) →+ DirectSum ℤ (fun n => ↥(deg2 n)) :=
  (DirectSum.of (fun n => ↥(deg2 n)) 0).comp proj0₂.toAddMonoidHom +
    (DirectSum.of (fun n => ↥(deg2 n)) 1).comp proj1₂.toAddMonoidHom

@[instance_reducible]
def decomp2 : DirectSum.Decomposition deg2 :=
  DirectSum.Decomposition.ofAddHom _ decomposeHom2
    (AddMonoidHom.ext fun x => by
      simp [decomposeHom2]
      show (((x.1.1, 0), (x.2.1, 0)) : (ℚ × ℚ) × (ℚ × ℚ)) + ((0, x.1.2), (0, x.2.2)) = x
      simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      obtain ⟨hy1, hy2⟩ := mem_deg2.1 hy
      by_cases hi0 : i = 0
      · subst hi0
        have e1 := (mem_deg.1 hy1).2 (by decide)
        have e2 := (mem_deg.1 hy2).2 (by decide)
        have a : proj0₂ y = ⟨y, hy⟩ :=
          Subtype.ext (Prod.ext (Prod.ext rfl e1.symm) (Prod.ext rfl e2.symm))
        have b : proj1₂ y = 0 := Subtype.ext (Prod.ext (Prod.ext rfl e1) (Prod.ext rfl e2))
        simp [decomposeHom2, a, b]
      · by_cases hi1 : i = 1
        · subst hi1
          have e1 := (mem_deg.1 hy1).1 (by decide)
          have e2 := (mem_deg.1 hy2).1 (by decide)
          have a : proj0₂ y = 0 := Subtype.ext (Prod.ext (Prod.ext e1 rfl) (Prod.ext e2 rfl))
          have b : proj1₂ y = ⟨y, hy⟩ :=
            Subtype.ext (Prod.ext (Prod.ext e1.symm rfl) (Prod.ext e2.symm rfl))
          simp [decomposeHom2, a, b]
        · have hy0 : y = 0 :=
            Prod.ext (Prod.ext ((mem_deg.1 hy1).1 hi0) ((mem_deg.1 hy1).2 hi1))
              (Prod.ext ((mem_deg.1 hy2).1 hi0) ((mem_deg.1 hy2).2 hi1))
          subst hy0
          simp
          exact (map_zero (DirectSum.of (fun i => ↥(deg2 i)) i)).symm)

def dd2 (c : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) := (dd c).prodMap (dd c)

theorem dd2_dd2 (c : ℚ) (x : (ℚ × ℚ) × (ℚ × ℚ)) : dd2 c (dd2 c x) = 0 :=
  Prod.ext (dd_dd c x.1) (dd_dd c x.2)

theorem dd2_mem (c : ℚ) {n : ℤ} {x : (ℚ × ℚ) × (ℚ × ℚ)} (hx : x ∈ deg2 n) :
    dd2 c x ∈ deg2 (n - 1) :=
  mem_deg2.2 ⟨dd_mem c (mem_deg2.1 hx).1, dd_mem c (mem_deg2.1 hx).2⟩

def dmul2 (x y : (ℚ × ℚ) × (ℚ × ℚ)) : (ℚ × ℚ) × (ℚ × ℚ) := (dmul x.1 y.1, dmul x.2 y.2)

def mulL2 : ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ dmul2
    (fun x x' y => Prod.ext (dmul_add_left x.1 x'.1 y.1) (dmul_add_left x.2 x'.2 y.2))
    (fun r x y => Prod.ext (dmul_smul_left r x.1 y.1) (dmul_smul_left r x.2 y.2))
    (fun x y y' => Prod.ext (dmul_add_right x.1 y.1 y'.1) (dmul_add_right x.2 y.2 y'.2))
    (fun r x y => Prod.ext (dmul_smul_right r x.1 y.1) (dmul_smul_right r x.2 y.2))

def actL2 : (ℚ × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun f m => (dmul m.1 f, dmul m.2 f))
    (fun f f' m => Prod.ext (dmul_add_right m.1 f f') (dmul_add_right m.2 f f'))
    (fun r f m => Prod.ext (dmul_smul_right r m.1 f) (dmul_smul_right r m.2 f))
    (fun f m m' => Prod.ext (dmul_add_left m.1 m'.1 f) (dmul_add_left m.2 m'.2 f))
    (fun r f m => Prod.ext (dmul_smul_left r m.1 f) (dmul_smul_left r m.2 f))

def actR2 : (ℚ × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] (ℚ × ℚ) × (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun f m => (dmul f m.1, dmul f m.2))
    (fun f f' m => Prod.ext (dmul_add_left f f' m.1) (dmul_add_left f f' m.2))
    (fun r f m => Prod.ext (dmul_smul_left r f m.1) (dmul_smul_left r f m.2))
    (fun f m m' => Prod.ext (dmul_add_right f m.1 m'.1) (dmul_add_right f m.2 m'.2))
    (fun r f m => Prod.ext (dmul_smul_right r f m.1) (dmul_smul_right r f m.2))

def leftRegularPair (c : ℚ) : LeftModule ℚ (DualObj c) where
  obj _ := ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ))
  deg _ := deg2
  decomposition _ := decomp2
  d _ := dd2 c
  d_mem h := dd2_mem c h
  d_d m := dd2_dd2 c m
  act {_ _} := actL2
  act_mem hf hm := mem_deg2.2 ⟨dmul_mem (mem_deg2.1 hm).1 hf, dmul_mem (mem_deg2.1 hm).2 hf⟩
  d_act m hf := Prod.ext (leibniz_right c m.1 hf) (leibniz_right c m.2 hf)
  act_id m := Prod.ext (dmul_one_right m.1) (dmul_one_right m.2)
  act_comp f g m := Prod.ext (dmul_assoc m.1 f g).symm (dmul_assoc m.2 f g).symm
  μ _ _ := TensorProduct.lift mulL2
  μ_mem hm hm' := mem_deg2.2 ⟨dmul_mem (mem_deg2.1 hm).1 (mem_deg2.1 hm').1,
    dmul_mem (mem_deg2.1 hm).2 (mem_deg2.1 hm').2⟩
  d_μ m' hm := Prod.ext (leibniz_left c m'.1 (mem_deg2.1 hm).1)
    (leibniz_left c m'.2 (mem_deg2.1 hm).2)
  μ_act f := fun m' hm hg => Prod.ext (interchange m'.1 f (mem_deg2.1 hm).1 hg)
    (interchange m'.2 f (mem_deg2.1 hm).2 hg)
  μ_assoc m m' m'' := Prod.ext ((dmul_one_right _).trans (dmul_assoc m.1 m'.1 m''.1))
    ((dmul_one_right _).trans (dmul_assoc m.2 m'.2 m''.2))
  μ_braiding hm hm' := by
    have h1 := comm_sign (mem_deg2.1 hm).1 (mem_deg2.1 hm').1
    have h2 := comm_sign (mem_deg2.1 hm).2 (mem_deg2.1 hm').2
    rw [dmul_one_left] at h1 h2
    exact Prod.ext h1 h2

def rightRegularPair (c : ℚ) : RightModule ℚ (DualObj c) where
  obj _ := ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ))
  deg _ := deg2
  decomposition _ := decomp2
  d _ := dd2 c
  d_mem h := dd2_mem c h
  d_d m := dd2_dd2 c m
  act {_ _} := actR2
  act_mem hf hm := mem_deg2.2 ⟨dmul_mem hf (mem_deg2.1 hm).1, dmul_mem hf (mem_deg2.1 hm).2⟩
  d_act f := fun hm =>
    Prod.ext (leibniz_right c f (mem_deg2.1 hm).1) (leibniz_right c f (mem_deg2.1 hm).2)
  act_id m := Prod.ext (dmul_one_left m.1) (dmul_one_left m.2)
  act_comp f g m := Prod.ext (dmul_assoc f g m.1) (dmul_assoc f g m.2)
  μ _ _ := TensorProduct.lift mulL2
  μ_mem hm hm' := mem_deg2.2 ⟨dmul_mem (mem_deg2.1 hm).1 (mem_deg2.1 hm').1,
    dmul_mem (mem_deg2.1 hm).2 (mem_deg2.1 hm').2⟩
  d_μ m' hm := Prod.ext (leibniz_left c m'.1 (mem_deg2.1 hm).1)
    (leibniz_left c m'.2 (mem_deg2.1 hm).2)
  μ_act g m := fun hf hm' => Prod.ext (interchange g m.1 hf (mem_deg2.1 hm').1)
    (interchange g m.2 hf (mem_deg2.1 hm').2)
  μ_assoc m m' m'' := Prod.ext ((dmul_one_left _).trans (dmul_assoc m.1 m'.1 m''.1).symm)
    ((dmul_one_left _).trans (dmul_assoc m.2 m'.2 m''.2).symm)
  μ_braiding hm hm' := by
    have h1 := comm_sign (mem_deg2.1 hm').1 (mem_deg2.1 hm).1
    have h2 := comm_sign (mem_deg2.1 hm').2 (mem_deg2.1 hm).2
    rw [dmul_one_right, dmul_one_left, mul_comm] at h1 h2
    exact Prod.ext ((dmul_one_left _).trans h1) ((dmul_one_left _).trans h2)

def epsComplexOne : ComplexFamily ℚ (DualObj 1) := epsComplex 1

def leftRegularOne : LeftModule ℚ (DualObj 1) := leftRegular 1

def leftRegularPairOne : LeftModule ℚ (DualObj 1) := leftRegularPair 1

def rightRegularOne : RightModule ℚ (DualObj 1) := rightRegular 1

def rightRegularPairOne : RightModule ℚ (DualObj 1) := rightRegularPair 1

def leftDiag : LeftModule.Hom leftRegularOne leftRegularPairOne where
  app _ := LinearMap.prod LinearMap.id LinearMap.id
  app_mem hm := mem_deg2.2 ⟨hm, hm⟩
  d_app _ := rfl
  app_act _ _ := rfl
  app_μ _ _ := rfl

def leftFst : LeftModule.Hom leftRegularPairOne leftRegularOne where
  app _ := LinearMap.fst ℚ (ℚ × ℚ) (ℚ × ℚ)
  app_mem hm := (mem_deg2.1 hm).1
  d_app _ := rfl
  app_act _ _ := rfl
  app_μ _ _ := rfl

def rightDiag : RightModule.Hom rightRegularOne rightRegularPairOne where
  app _ := LinearMap.prod LinearMap.id LinearMap.id
  app_mem hm := mem_deg2.2 ⟨hm, hm⟩
  d_app _ := rfl
  app_act _ _ := rfl
  app_μ _ _ := rfl

def rightFst : RightModule.Hom rightRegularPairOne rightRegularOne where
  app _ := LinearMap.fst ℚ (ℚ × ℚ) (ℚ × ℚ)
  app_mem hm := (mem_deg2.1 hm).1
  d_app _ := rfl
  app_act _ _ := rfl
  app_μ _ _ := rfl

theorem leftDiag_app (m : ℚ × ℚ) : leftDiag.app .star m = (m, m) := rfl

theorem leftFst_app (m : (ℚ × ℚ) × (ℚ × ℚ)) : leftFst.app .star m = m.1 := rfl

theorem leftDiag_comp_leftFst : leftDiag ≫ leftFst = 𝟙 leftRegularOne :=
  LeftModule.Hom.ext (funext fun _ => LinearMap.ext fun _ => rfl)

theorem rightDiag_comp_rightFst : rightDiag ≫ rightFst = 𝟙 rightRegularOne :=
  RightModule.Hom.ext (funext fun _ => LinearMap.ext fun _ => rfl)

def diagonalOne : Bimodule ℚ (DualObj 1) (DualObj 1) := Bimodule.diagonal ℚ (DualObj 1)

theorem diagonalOne_obj : diagonalOne.obj (.star, .star) = ModuleCat.of ℚ (ℚ × ℚ) := rfl

theorem diagonalOne_lact_eq_ract (f m : (DualObj.star : DualObj 1) ⟶ .star) :
    diagonalOne.lact (b := DualObj.star) f m = diagonalOne.ract (a := DualObj.star) f m := by
  show dmul m f = dmul f m
  exact Prod.ext (mul_comm m.1 f.1) (by simp only [dmul]; ring)

theorem epsComplexOne_d_eps :
    epsComplexOne.d .star ((0 : ℚ), (1 : ℚ)) = ((1 : ℚ), (0 : ℚ)) :=
  Prod.ext (mul_one (1 : ℚ)) rfl

theorem epsComplexOne_d_eps_ne : epsComplexOne.d .star ((0 : ℚ), (1 : ℚ)) ≠ 0 := by
  rw [epsComplexOne_d_eps]
  intro h
  have e := congrArg (fun p : ℚ × ℚ => p.1) h
  change (1 : ℚ) = 0 at e
  exact one_ne_zero e

theorem epsComplexOne_cycle_boundary (m : ℚ × ℚ) (hm : epsComplexOne.d .star m = 0) :
    ∃ m' : ℚ × ℚ, epsComplexOne.d .star m' = m := by
  have e := congrArg (fun p : ℚ × ℚ => p.1) hm
  change (1 : ℚ) * m.2 = 0 at e
  rw [one_mul] at e
  exact ⟨((0 : ℚ), m.1), Prod.ext (one_mul m.1) e.symm⟩

theorem leftRegularPairOne_μ_one :
    leftRegularPairOne.μ .star .star ((((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) ⊗ₜ
      (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))) = (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) := by
  change dmul2 (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))
    = _
  norm_num [dmul2, dmul]

theorem leftRegularPairOne_μ_cross :
    leftRegularPairOne.μ .star .star ((((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))) ⊗ₜ
      (((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))) = 0 := by
  change dmul2 (((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))) (((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))
    = ((0, 0), (0, 0))
  norm_num [dmul2, dmul]

theorem leftRegularPairOne_d_act_eps :
    leftRegularPairOne.d .star
      (leftRegularPairOne.act (eps 1) (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))) =
      (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) := by
  change (dd 1 (dmul ((1 : ℚ), (0 : ℚ)) (eps 1)), dd 1 (dmul ((1 : ℚ), (0 : ℚ)) (eps 1))) = _
  norm_num [dmul, eps]

theorem leftRegularPairOne_act_eps_ne :
    leftRegularPairOne.act (eps 1) (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) ≠ 0 := by
  intro h
  have e := leftRegularPairOne_d_act_eps
  rw [h, map_zero] at e
  have e1 := congrArg (fun p : (ℚ × ℚ) × (ℚ × ℚ) => p.1.1) e
  change (0 : ℚ) = 1 at e1
  exact zero_ne_one e1

theorem rightRegularPairOne_μ_one :
    rightRegularPairOne.μ .star .star ((((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) ⊗ₜ
      (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))) = (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) := by
  change dmul2 (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))
    = _
  norm_num [dmul2, dmul]

theorem rightRegularPairOne_μ_cross :
    rightRegularPairOne.μ .star .star ((((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))) ⊗ₜ
      (((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))) = 0 := by
  change dmul2 (((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))) (((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))
    = ((0, 0), (0, 0))
  norm_num [dmul2, dmul]

theorem rightRegularPairOne_d_act_eps :
    rightRegularPairOne.d .star
      (rightRegularPairOne.act (eps 1) (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)))) =
      (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) := by
  change (dd 1 (dmul (eps 1) ((1 : ℚ), (0 : ℚ))), dd 1 (dmul (eps 1) ((1 : ℚ), (0 : ℚ)))) = _
  norm_num [dmul, eps]

theorem rightRegularPairOne_act_eps_ne :
    rightRegularPairOne.act (eps 1) (((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) ≠ 0 := by
  intro h
  have e := rightRegularPairOne_d_act_eps
  rw [h, map_zero] at e
  have e1 := congrArg (fun p : (ℚ × ℚ) × (ℚ × ℚ) => p.1.1) e
  change (0 : ℚ) = 1 at e1
  exact zero_ne_one e1

def epsDouble : DGSymmetricMonoidalFunctor ℚ (DualObj 2) (DualObj 1) where
  obj _ := .star
  map f := ((f.1, 2 * f.2) : ℚ × ℚ)
  map_id _ := Prod.ext rfl (mul_zero 2)
  map_comp f g := by
    change ((dmul f g).1, 2 * (dmul f g).2) = dmul (f.1, 2 * f.2) (g.1, 2 * g.2)
    exact Prod.ext rfl (by simp only [dmul]; ring)
  map_add f g := Prod.ext rfl (mul_add 2 f.2 g.2)
  map_smul r f := Prod.ext rfl (by
    change 2 * (r * f.2) = r * (2 * f.2)
    ring)
  map_mem h := mem_deg.2 ⟨fun h' => (mem_deg.1 h).1 h', fun h' => by
    change 2 * _ = 0
    rw [(mem_deg.1 h).2 h', mul_zero]⟩
  map_d f := Prod.ext (by
    change (2 : ℚ) * f.2 = 1 * (2 * f.2)
    ring) (by
    change (2 : ℚ) * 0 = 0
    simp)
  μ _ _ := 𝟙 (DualObj.star : DualObj 1)
  μ_mem _ _ := (closedDegZero (DualObj 1)).id_mem _
  μ_natural f g := by
    change dmul (dmul (f.1, 2 * f.2) (g.1, 2 * g.2)) (1, 0) =
      dmul (1, 0) ((dmul f g).1, 2 * (dmul f g).2)
    exact Prod.ext (by simp [dmul]) (by simp [dmul]; ring)
  associativity _ _ _ := by
    change dmul (dmul (1, 0) (1, 0)) (dmul (1, 0) ((1 : ℚ), 2 * 0)) =
      dmul (1, 0) (dmul (dmul (1, 0) (1, 0)) (1, 0))
    exact Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := by
    change dmul (1, 0) (1, 0) = dmul (1, 0) ((1 : ℚ), 2 * 0)
    exact Prod.ext (by simp [dmul]) (by simp [dmul])

theorem epsDouble_map_eps : epsDouble.map (eps 2) = (2 : ℚ) • eps 1 :=
  Prod.ext (by
    change (0 : ℚ) = (2 : ℚ) • (0 : ℚ)
    simp) (by
    change (2 : ℚ) * 1 = (2 : ℚ) • (1 : ℚ)
    simp)

def epsDoubleId : DGSymmetricMonoidalNatTrans epsDouble epsDouble where
  app X := 𝟙 (epsDouble.obj X)
  app_mem X := (closedDegZero (DualObj 1)).id_mem (epsDouble.obj X)
  naturality f := by rw [Category.comp_id, Category.id_comp]
  app_μ X Y := by rw [tensorHom_id, Category.comp_id, Category.id_comp]

theorem epsDoubleId_app : epsDoubleId.app .star = ((1 : ℚ), (0 : ℚ)) := rfl

example : CategoryTheory.DGSymmetricMonoidalCategory.LeftModule.Hom leftRegularOne
    leftRegularPairOne := leftDiag

example : CategoryTheory.DGSymmetricMonoidalCategory.LeftModule.Hom leftRegularPairOne
    leftRegularOne := leftFst

example : CategoryTheory.DGSymmetricMonoidalCategory.RightModule.Hom rightRegularOne
    rightRegularPairOne := rightDiag

example : CategoryTheory.DGSymmetricMonoidalCategory.RightModule.Hom rightRegularPairOne
    rightRegularOne := rightFst

theorem leftFst_comp_leftDiag_ne : leftFst ≫ leftDiag ≠ 𝟙 leftRegularPairOne := by
  intro h
  have e := congrArg (fun φ : leftRegularPairOne ⟶ leftRegularPairOne =>
    (φ.app .star (((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)))).2.1) h
  change (1 : ℚ) = 0 at e
  exact one_ne_zero e

theorem rightFst_comp_rightDiag_ne : rightFst ≫ rightDiag ≠ 𝟙 rightRegularPairOne := by
  intro h
  have e := congrArg (fun φ : rightRegularPairOne ⟶ rightRegularPairOne =>
    (φ.app .star (((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)))).2.1) h
  change (1 : ℚ) = 0 at e
  exact one_ne_zero e

theorem not_leftHom_twice_diag :
    ¬ ∃ φ : CategoryTheory.DGSymmetricMonoidalCategory.LeftModule.Hom leftRegularOne
      leftRegularPairOne, ∀ m : ℚ × ℚ, φ.app .star m = ((2 : ℚ) • m, (2 : ℚ) • m) := by
  rintro ⟨φ, hφ⟩
  have e := φ.app_μ (a := DualObj.star) (a' := DualObj.star) ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ))
  have e1 := congrArg (fun p : (ℚ × ℚ) × (ℚ × ℚ) => p.1.1) e
  change (φ.app .star (dmul ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ)))).1.1 =
    (dmul (φ.app .star ((1 : ℚ), (0 : ℚ))).1 (φ.app .star ((1 : ℚ), (0 : ℚ))).1).1 at e1
  rw [hφ, hφ] at e1
  norm_num [dmul] at e1

theorem not_rightHom_twice_diag :
    ¬ ∃ φ : CategoryTheory.DGSymmetricMonoidalCategory.RightModule.Hom rightRegularOne
      rightRegularPairOne, ∀ m : ℚ × ℚ, φ.app .star m = ((2 : ℚ) • m, (2 : ℚ) • m) := by
  rintro ⟨φ, hφ⟩
  have e := φ.app_μ (a := DualObj.star) (a' := DualObj.star) ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ))
  have e1 := congrArg (fun p : (ℚ × ℚ) × (ℚ × ℚ) => p.1.1) e
  change (φ.app .star (dmul ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ)))).1.1 =
    (dmul (φ.app .star ((1 : ℚ), (0 : ℚ))).1 (φ.app .star ((1 : ℚ), (0 : ℚ))).1).1 at e1
  rw [hφ, hφ] at e1
  norm_num [dmul] at e1

def conjDiag (m : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) := (m, (m.1, -m.2))

theorem conjDiag_mul (m m' : ℚ × ℚ) :
    conjDiag (dmul m m') = dmul2 (conjDiag m) (conjDiag m') :=
  Prod.ext rfl (Prod.ext rfl (by simp only [conjDiag, dmul2, dmul]; ring))

theorem not_rightHom_conjDiag :
    ¬ ∃ φ : CategoryTheory.DGSymmetricMonoidalCategory.RightModule.Hom rightRegularOne
      rightRegularPairOne, ∀ m : ℚ × ℚ, φ.app .star m = conjDiag m := by
  rintro ⟨φ, hφ⟩
  have e := φ.d_app (a := DualObj.star) ((0 : ℚ), (1 : ℚ))
  have e1 := congrArg (fun p : (ℚ × ℚ) × (ℚ × ℚ) => p.2.1) e
  change (φ.app .star (dd 1 ((0 : ℚ), (1 : ℚ)))).2.1 =
    (dd 1 (φ.app .star ((0 : ℚ), (1 : ℚ))).2).1 at e1
  rw [hφ, hφ] at e1
  norm_num [conjDiag] at e1

def epsDoubleTw (m : ℚ) : DGSymmetricMonoidalFunctor ℚ (DualObj 2) (DualObj 1) where
  obj _ := .star
  map f := ((f.1, 2 * f.2) : ℚ × ℚ)
  map_id _ := Prod.ext rfl (mul_zero 2)
  map_comp f g := by
    change ((dmul f g).1, 2 * (dmul f g).2) = dmul (f.1, 2 * f.2) (g.1, 2 * g.2)
    exact Prod.ext rfl (by simp only [dmul]; ring)
  map_add f g := Prod.ext rfl (mul_add 2 f.2 g.2)
  map_smul r f := Prod.ext rfl (by
    change 2 * (r * f.2) = r * (2 * f.2)
    ring)
  map_mem h := mem_deg.2 ⟨fun h' => (mem_deg.1 h).1 h', fun h' => by
    change 2 * _ = 0
    rw [(mem_deg.1 h).2 h', mul_zero]⟩
  map_d f := Prod.ext (by
    change (2 : ℚ) * f.2 = 1 * (2 * f.2)
    ring) (by
    change (2 : ℚ) * 0 = 0
    simp)
  μ _ _ := ((m, 0) : ℚ × ℚ)
  μ_mem _ _ := ⟨mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩, Prod.ext (by
    change (1 : ℚ) * 0 = 0
    simp) rfl⟩
  μ_natural f g := by
    change dmul (dmul (f.1, 2 * f.2) (g.1, 2 * g.2)) (m, 0) =
      dmul (m, 0) ((dmul f g).1, 2 * (dmul f g).2)
    exact Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)
  associativity _ _ _ := by
    change dmul (dmul (m, 0) (1, 0)) (dmul (m, 0) ((1 : ℚ), 2 * 0)) =
      dmul (1, 0) (dmul (dmul (1, 0) (m, 0)) (m, 0))
    exact Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)
  symmetry _ _ := by
    change dmul (1, 0) (m, 0) = dmul (m, 0) ((1 : ℚ), 2 * 0)
    exact Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)

theorem epsDoubleTw_μ_ne : (epsDoubleTw 2).μ .star .star ≠ (epsDoubleTw 1).μ .star .star := by
  intro h
  have e := congrArg (fun p : ℚ × ℚ => p.1) h
  change (2 : ℚ) = 1 at e
  norm_num at e

def epsTwoNat : DGSymmetricMonoidalNatTrans (epsDoubleTw 2) (epsDoubleTw 1) where
  app _ := ((2 : ℚ), (0 : ℚ))
  app_mem _ := ⟨mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩, Prod.ext (by
    change (1 : ℚ) * 0 = 0
    simp) rfl⟩
  naturality f := by
    change dmul (f.1, 2 * f.2) (2, 0) = dmul (2, 0) (f.1, 2 * f.2)
    exact Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)
  app_μ _ _ := by
    change dmul (2, 0) (2, 0) = dmul (dmul (2, 0) (2, 0)) (1, 0)
    exact Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)

theorem epsTwoNat_app : epsTwoNat.app .star = ((2 : ℚ), (0 : ℚ)) := rfl

theorem epsTwoNat_app_ne_id :
    epsTwoNat.app .star ≠ 𝟙 (DualObj.star : DualObj 1) := by
  intro h
  have e := congrArg (fun p : ℚ × ℚ => p.1) h
  change (2 : ℚ) = 1 at e
  norm_num at e

theorem epsTwoNat_app_cases (φ : DGSymmetricMonoidalNatTrans (epsDoubleTw 2) (epsDoubleTw 1)) :
    φ.app .star = 0 ∨ φ.app .star = ((2 : ℚ), (0 : ℚ)) := by
  have h2 : (φ.app .star).2 = 0 := (mem_deg.1 (φ.app_mem .star).1).2 (by decide)
  have e := congrArg (fun p : ℚ × ℚ => p.1) (φ.app_μ .star .star)
  change (dmul ((2 : ℚ), (0 : ℚ)) (φ.app .star)).1 =
    (dmul (dmul (φ.app .star) (φ.app .star)) ((1 : ℚ), (0 : ℚ))).1 at e
  simp only [dmul, mul_one] at e
  have h : (φ.app .star).1 * ((φ.app .star).1 - 2) = 0 := by
    rw [mul_sub, ← e]
    ring
  rcases mul_eq_zero.1 h with h1 | h1
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext (sub_eq_zero.1 h1) h2)

theorem not_epsDoubleTw_natTrans_id :
    ¬ ∃ φ : DGSymmetricMonoidalNatTrans (epsDoubleTw 2) (epsDoubleTw 1),
      φ.app .star = 𝟙 (DualObj.star : DualObj 1) := by
  rintro ⟨φ, hφ⟩
  rcases epsTwoNat_app_cases φ with h | h
  · have e := congrArg (fun p : ℚ × ℚ => p.1) (hφ.symm.trans h)
    change (1 : ℚ) = 0 at e
    exact one_ne_zero e
  · have e := congrArg (fun p : ℚ × ℚ => p.1) (hφ.symm.trans h)
    change (1 : ℚ) = 2 at e
    norm_num at e

def kdeg (n : ℤ) : Submodule ℚ (ℚ × (ℚ × ℚ) × ℚ) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2.1 = 0) ∧ (n ≠ 2 → x.2.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩
    exact ⟨fun h => by simp only [Prod.fst_add, ha0 h, hb0 h, add_zero],
      fun h => by simp only [Prod.snd_add, Prod.fst_add, ha1 h, hb1 h, add_zero],
      fun h => by simp only [Prod.snd_add, ha2 h, hb2 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨h0, h1, h2⟩
    exact ⟨fun h => by simp only [Prod.smul_fst, h0 h, smul_zero],
      fun h => by simp only [Prod.smul_snd, Prod.smul_fst, h1 h, smul_zero],
      fun h => by simp only [Prod.smul_snd, h2 h, smul_zero]⟩

theorem mem_kdeg {n : ℤ} {x : ℚ × (ℚ × ℚ) × ℚ} :
    x ∈ kdeg n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2.1 = 0) ∧ (n ≠ 2 → x.2.2 = 0) :=
  Iff.rfl

def kproj0 : ℚ × (ℚ × ℚ) × ℚ →ₗ[ℚ] kdeg 0 :=
  LinearMap.codRestrict (kdeg 0) (LinearMap.inl ℚ ℚ _ ∘ₗ LinearMap.fst ℚ ℚ _)
    (fun _ => ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩)

def kproj1 : ℚ × (ℚ × ℚ) × ℚ →ₗ[ℚ] kdeg 1 :=
  LinearMap.codRestrict (kdeg 1)
    (LinearMap.inr ℚ ℚ _ ∘ₗ LinearMap.inl ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.fst ℚ (ℚ × ℚ) ℚ ∘ₗ
      LinearMap.snd ℚ ℚ _)
    (fun _ => ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩)

def kproj2 : ℚ × (ℚ × ℚ) × ℚ →ₗ[ℚ] kdeg 2 :=
  LinearMap.codRestrict (kdeg 2)
    (LinearMap.inr ℚ ℚ _ ∘ₗ LinearMap.inr ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.snd ℚ (ℚ × ℚ) ℚ ∘ₗ
      LinearMap.snd ℚ ℚ _)
    (fun _ => ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩)

def kdecomposeHom : ℚ × (ℚ × ℚ) × ℚ →+ DirectSum ℤ (fun n => ↥(kdeg n)) :=
  (DirectSum.of (fun n => ↥(kdeg n)) 0).comp kproj0.toAddMonoidHom +
    (DirectSum.of (fun n => ↥(kdeg n)) 1).comp kproj1.toAddMonoidHom +
    (DirectSum.of (fun n => ↥(kdeg n)) 2).comp kproj2.toAddMonoidHom

@[instance_reducible]
def kdecomp : DirectSum.Decomposition kdeg :=
  DirectSum.Decomposition.ofAddHom _ kdecomposeHom
    (AddMonoidHom.ext fun x => by
      simp [kdecomposeHom]
      show ((x.1, 0) : ℚ × (ℚ × ℚ) × ℚ) + (0, (x.2.1, 0)) + (0, (0, x.2.2)) = x
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add])
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      obtain ⟨h0, h1, h2⟩ := mem_kdeg.1 hy
      by_cases hi0 : i = 0
      · subst hi0
        have a : kproj0 y = ⟨y, hy⟩ :=
          Subtype.ext (Prod.ext rfl (Prod.ext (h1 (by decide)).symm (h2 (by decide)).symm))
        have b : kproj1 y = 0 := Subtype.ext (Prod.ext rfl (Prod.ext (h1 (by decide)) rfl))
        have c : kproj2 y = 0 := Subtype.ext (Prod.ext rfl (Prod.ext rfl (h2 (by decide))))
        simp [kdecomposeHom, a, b, c]
      · by_cases hi1 : i = 1
        · subst hi1
          have a : kproj0 y = 0 := Subtype.ext (Prod.ext (h0 (by decide)) rfl)
          have b : kproj1 y = ⟨y, hy⟩ :=
            Subtype.ext (Prod.ext (h0 (by decide)).symm (Prod.ext rfl (h2 (by decide)).symm))
          have c : kproj2 y = 0 := Subtype.ext (Prod.ext rfl (Prod.ext rfl (h2 (by decide))))
          simp [kdecomposeHom, a, b, c]
        · by_cases hi2 : i = 2
          · subst hi2
            have a : kproj0 y = 0 := Subtype.ext (Prod.ext (h0 (by decide)) rfl)
            have b : kproj1 y = 0 := Subtype.ext (Prod.ext rfl (Prod.ext (h1 (by decide)) rfl))
            have c : kproj2 y = ⟨y, hy⟩ :=
              Subtype.ext (Prod.ext (h0 (by decide)).symm (Prod.ext (h1 (by decide)).symm rfl))
            simp [kdecomposeHom, a, b, c]
          · have hy0 : y = 0 := Prod.ext (h0 hi0) (Prod.ext (h1 hi1) (h2 hi2))
            subst hy0
            rw [show (⟨0, hy⟩ : kdeg i) = 0 from rfl, map_zero, map_zero]
            rfl)

def kd (t : ℚ) : ℚ × (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ × (ℚ × ℚ) × ℚ where
  toFun x := (x.2.1.1 + t * x.2.1.2, (-(t * x.2.2), x.2.2), 0)
  map_add' a b := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r a := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

theorem kd_kd (t : ℚ) (x : ℚ × (ℚ × ℚ) × ℚ) : kd t (kd t x) = 0 :=
  Prod.ext (show -(t * x.2.2) + t * x.2.2 = (0 : ℚ) by ring)
    (Prod.ext (Prod.ext (show -(t * 0) = (0 : ℚ) by ring) rfl) rfl)

theorem kd_mem (t : ℚ) {n : ℤ} {x : ℚ × (ℚ × ℚ) × ℚ} (hx : x ∈ kdeg n) :
    kd t x ∈ kdeg (n - 1) := by
  obtain ⟨_, h1, h2⟩ := mem_kdeg.1 hx
  refine mem_kdeg.2 ⟨fun h => ?_, fun h => ?_, fun _ => rfl⟩
  · have e := h1 (by omega)
    show x.2.1.1 + t * x.2.1.2 = 0
    simp only [e, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  · show ((-(t * x.2.2), x.2.2) : ℚ × ℚ) = 0
    rw [h2 (by omega)]
    exact Prod.ext (neg_eq_zero.2 (mul_zero t)) rfl

def kt (b : Bool) : ℚ := cond b 1 2

def koszulFamily : ComplexFamily ℚ Bool where
  obj _ := ModuleCat.of ℚ (ℚ × (ℚ × ℚ) × ℚ)
  deg _ := kdeg
  decomposition _ := kdecomp
  d b := kd (kt b)
  d_mem h := kd_mem _ h
  d_d m := kd_kd _ m

theorem koszulFamily_d_top :
    koszulFamily.d true ((0 : ℚ), ((0 : ℚ), (0 : ℚ)), (1 : ℚ)) =
      ((0 : ℚ), ((-1 : ℚ), (1 : ℚ)), (0 : ℚ)) :=
  Prod.ext (show (0 : ℚ) + 1 * 0 = 0 by ring)
    (Prod.ext (Prod.ext (show -((1 : ℚ) * 1) = -1 by ring) rfl) rfl)

theorem koszulFamily_d_cancel :
    koszulFamily.d true ((0 : ℚ), ((-1 : ℚ), (1 : ℚ)), (0 : ℚ)) = 0 :=
  Prod.ext (show (-1 : ℚ) + 1 * 1 = 0 by ring)
    (Prod.ext (Prod.ext (show -((1 : ℚ) * 0) = 0 by ring) rfl) rfl)

theorem koszulFamily_d_true_ne_false :
    koszulFamily.d true ((0 : ℚ), ((0 : ℚ), (1 : ℚ)), (0 : ℚ)) ≠
      koszulFamily.d false ((0 : ℚ), ((0 : ℚ), (1 : ℚ)), (0 : ℚ)) := by
  intro h
  have e := congrArg (fun p : ℚ × (ℚ × ℚ) × ℚ => p.1) h
  change (0 : ℚ) + 1 * 1 = 0 + 2 * 1 at e
  norm_num at e

def HasTwoSteps {ι : Type} (K : ComplexFamily.{0, 0, 0} ℚ ι) : Prop :=
  ∃ (i : ι) (n : ℤ) (x y : K.obj i), x ∈ K.deg i n ∧ y ∈ K.deg i (n - 1) ∧
    K.d i x ≠ 0 ∧ K.d i y ≠ 0

theorem koszulFamily_hasTwoSteps : HasTwoSteps koszulFamily := by
  refine ⟨true, 2, ((0 : ℚ), ((0 : ℚ), (0 : ℚ)), (1 : ℚ)), ((0 : ℚ), ((1 : ℚ), (0 : ℚ)), (0 : ℚ)),
    ⟨fun _ => rfl, fun _ => rfl, fun h => (h rfl).elim⟩,
    ⟨fun _ => rfl, fun h => (h (by norm_num)).elim, fun _ => rfl⟩, ?_, ?_⟩
  · rw [koszulFamily_d_top]
    intro h
    have e := congrArg (fun p : ℚ × (ℚ × ℚ) × ℚ => p.2.1.2) h
    change (1 : ℚ) = 0 at e
    exact one_ne_zero e
  · intro h
    have e := congrArg (fun p : ℚ × (ℚ × ℚ) × ℚ => p.1) h
    change (1 : ℚ) + 1 * 0 = 0 at e
    norm_num at e

theorem not_hasTwoSteps_epsComplexOne : ¬ HasTwoSteps epsComplexOne := by
  rintro ⟨i, n, x, y, hx, hy, hdx, hdy⟩
  have hn : n = 1 := by
    by_contra hn
    apply hdx
    have e : x.2 = 0 := (mem_deg.1 hx).2 hn
    exact Prod.ext (show (1 : ℚ) * x.2 = 0 by rw [e, mul_zero]) rfl
  subst hn
  apply hdy
  have e : y.2 = 0 := (mem_deg.1 hy).2 (by decide)
  exact Prod.ext (show (1 : ℚ) * y.2 = 0 by rw [e, mul_zero]) rfl

def kdUnsigned (x : ℚ × (ℚ × ℚ) × ℚ) : ℚ × (ℚ × ℚ) × ℚ :=
  (x.2.1.1 + x.2.1.2, (x.2.2, x.2.2), 0)

theorem kdUnsigned_sq_ne :
    kdUnsigned (kdUnsigned ((0 : ℚ), ((0 : ℚ), (0 : ℚ)), (1 : ℚ))) ≠ 0 := by
  intro h
  have e := congrArg (fun p : ℚ × (ℚ × ℚ) × ℚ => p.1) h
  change (1 : ℚ) + 1 = 0 at e
  norm_num at e

end Inhabitants

section RightDictionary

variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

theorem linearMap_units_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] (φ : M →ₗ[R] N) (u : ℤˣ) (x : M) : φ (u • x) = u • φ x := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]

theorem units_smul_tmul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] (u : ℤˣ) (x : M) (y : N) : (u • x) ⊗ₜ[R] y = u • (x ⊗ₜ[R] y) := by
  rw [Units.smul_def, Units.smul_def, TensorProduct.smul_tmul']

theorem tmul_units_smul {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] (u : ℤˣ) (x : M) (y : N) : x ⊗ₜ[R] (u • y) = u • (x ⊗ₜ[R] y) := by
  rw [Units.smul_def, Units.smul_def, TensorProduct.tmul_smul]

theorem rightModule_twist_d_act (P : RightModule R A) {X Y : A} {p q : ℤ} {f : X ⟶ Y}
    {m : P.obj Y} (hm : m ∈ P.deg Y q) :
    P.d X ((p * q).negOnePow • P.act f m) =
      ((p - 1) * q).negOnePow • P.act (ChainDGCategory.d X Y f) m +
        p.negOnePow • ((p * (q - 1)).negOnePow • P.act f (P.d Y m)) := by
  have e1 : (p * q + q).negOnePow = ((p - 1) * q).negOnePow :=
    (Int.negOnePow_eq_iff _ _).2 ⟨q, by ring⟩
  have e2 : (p * q).negOnePow = (p + p * (q - 1)).negOnePow := congrArg _ (by ring)
  rw [linearMap_units_smul, P.d_act f hm, smul_add, smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add, e1, e2]
  exact add_comm _ _

theorem rightModule_twist_act_comp (P : RightModule R A) {X Y Z : A} {p r q : ℤ} (f : X ⟶ Y)
    (g : Y ⟶ Z) (m : P.obj Z) :
    ((p + r) * q).negOnePow • P.act (f ≫ g) m =
      (p * r).negOnePow • ((p * (r + q)).negOnePow • P.act f ((r * q).negOnePow • P.act g m)) := by
  rw [P.act_comp, linearMap_units_smul, smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  congr 1
  exact (Int.negOnePow_eq_iff _ _).2 ⟨-(p * r), by ring⟩

theorem rightModule_twist_μ_act (P : RightModule R A) {X X' Y Y' : A} {p a r q : ℤ}
    {f : X ⟶ X'} (g : Y ⟶ Y') (m : P.obj X') {m' : P.obj Y'} (hf : f ∈ homDeg X X' p)
    (hm' : m' ∈ P.deg Y' q) :
    P.μ X Y (((p * a).negOnePow • P.act f m) ⊗ₜ ((r * q).negOnePow • P.act g m')) =
      (r * a).negOnePow •
        (((p + r) * (a + q)).negOnePow • P.act (tensorHom f g) (P.μ X' Y' (m ⊗ₜ m'))) := by
  rw [units_smul_tmul, tmul_units_smul, linearMap_units_smul, linearMap_units_smul,
    P.μ_act g m hf hm', smul_smul, smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact congrArg (· • _) ((Int.negOnePow_eq_iff _ _).2 ⟨-(r * a), by ring⟩)

theorem rightModule_twist_μ_assoc (P : RightModule R A) {X Y Z : A} (m : P.obj X)
    (m' : P.obj Y) (m'' : P.obj Z) :
    P.act (associator X Y Z).inv (P.μ _ Z (P.μ X Y (m ⊗ₜ m') ⊗ₜ m'')) =
      P.μ X _ (m ⊗ₜ P.μ Y Z (m' ⊗ₜ m'')) := by
  rw [← P.μ_assoc, ← P.act_comp, Iso.inv_hom_id, P.act_id]

theorem rightModule_twist_μ_braiding (P : RightModule R A) {X Y : A} {p q : ℤ} {m : P.obj X}
    {m' : P.obj Y} (hm : m ∈ P.deg X p) (hm' : m' ∈ P.deg Y q) :
    P.act (braiding Y X).hom (P.μ X Y (m ⊗ₜ m')) = (p * q).negOnePow • P.μ Y X (m' ⊗ₜ m) := by
  rw [P.μ_braiding hm' hm, mul_comm]

end RightDictionary

def degShift (n : ℤ) : Submodule ℚ (ℚ × ℚ) := deg (n - 1)

def projShift1 : ℚ × ℚ →ₗ[ℚ] degShift 1 :=
  LinearMap.codRestrict (degShift 1) (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
    (fun _ => ⟨fun h => absurd (by norm_num) h, fun _ => rfl⟩)

def projShift2 : ℚ × ℚ →ₗ[ℚ] degShift 2 :=
  LinearMap.codRestrict (degShift 2) (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
    (fun _ => ⟨fun _ => rfl, fun h => absurd (by norm_num) h⟩)

def decomposeShift : ℚ × ℚ →+ DirectSum ℤ (fun n => ↥(degShift n)) :=
  (DirectSum.of (fun n => ↥(degShift n)) 1).comp projShift1.toAddMonoidHom +
    (DirectSum.of (fun n => ↥(degShift n)) 2).comp projShift2.toAddMonoidHom

@[instance_reducible]
def decompShift : DirectSum.Decomposition degShift :=
  DirectSum.Decomposition.ofAddHom _ decomposeShift
    (AddMonoidHom.ext fun x => by
      simp only [decomposeShift, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.add_apply,
          LinearMap.toAddMonoidHom_coe, map_add, DirectSum.coeAddMonoidHom_of,
          AddMonoidHom.id_apply]
      show ((x.1, 0) : ℚ × ℚ) + (0, x.2) = x
      simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta])
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      rcases deg_cases hy with ⟨hi, h2⟩ | ⟨hi, h1⟩ | rfl
      · obtain rfl : i = 1 := by omega
        have a : projShift1 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext rfl h2.symm)
        have b : projShift2 y = 0 := Subtype.ext (Prod.ext rfl h2)
        simp only [decomposeShift, AddMonoidHom.coe_comp, Function.comp_apply,
            DirectSum.coeAddMonoidHom_of, AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe, a,
            b, map_zero, add_zero, AddMonoidHom.id_apply]
      · obtain rfl : i = 2 := by omega
        have a : projShift1 y = 0 := Subtype.ext (Prod.ext h1 rfl)
        have b : projShift2 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext h1.symm rfl)
        simp only [decomposeShift, AddMonoidHom.coe_comp, Function.comp_apply,
            DirectSum.coeAddMonoidHom_of, AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe, a,
            map_zero, b, zero_add, AddMonoidHom.id_apply]
      · simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
          map_zero, AddMonoidHom.id_apply]
        exact (map_zero (DirectSum.of (fun i => ↥(degShift i)) i)).symm)

theorem rightModule_twist_ne :
    ∃ P : RightModule.{0, 0, 0, 0} ℚ (DualObj 1), ∃ m : P.obj .star,
      m ∈ P.deg .star 1 ∧ P.d _ m = 0 ∧ P.act (eps 1) m ≠ 0 ∧
      ((1 : ℤ) * 1).negOnePow • P.act (eps 1) m = -P.act (eps 1) m ∧
      P.d _ (P.act (eps 1) m) = -P.act (ChainDGCategory.d _ _ (eps 1)) m := by
  let P : RightModule.{0, 0, 0, 0} ℚ (DualObj 1) :=
    { obj := fun _ => ModuleCat.of ℚ (ℚ × ℚ)
      deg := fun _ => degShift
      decomposition := fun _ => decompShift
      d := fun _ => -dd 1
      d_mem := fun h => neg_mem (dd_mem 1 h)
      d_d := fun m => by simp only [LinearMap.neg_apply, map_neg, neg_neg, dd_dd]
      act := fun {_ _} => mulL
      act_mem := fun {_ _ p q _ _} hf hm => by
        have h := dmul_mem hf hm
        rw [show p + (q - 1) = p + q - 1 by ring] at h
        exact h
      act_id := fun m => dmul_one_left m
      act_comp := fun f g m => dmul_assoc f g m
      d_act := fun {_ _ q} f {m} hm => by
        have h := leibniz_right 1 f hm
        have e : (q - 1).negOnePow = -q.negOnePow := by
          rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
        change -(dd 1 (dmul f m)) = dmul f (-(dd 1 m)) + q.negOnePow • dmul (dd 1 f) m
        rw [h, e, Units.neg_smul, neg_add, neg_neg]
        congr 1
        refine Prod.ext ?_ ?_ <;> simp only [dmul, dd_apply, one_mul, mul_zero, zero_add,
            Prod.neg_mk, neg_zero, mul_neg]
      μ := fun _ _ => 0
      μ_mem := fun _ _ => by simp only [LinearMap.zero_apply, zero_mem]
      d_μ := fun _ _ => by simp only [LinearMap.zero_apply, LinearMap.neg_apply, dd_apply,
          Prod.snd_zero, mul_zero, Prod.neg_mk, neg_zero, one_mul, smul_zero, add_zero,
          Prod.mk_eq_zero, and_self]
      μ_act := fun _ _ => fun _ _ => by simp only [LinearMap.zero_apply, map_zero, smul_zero]
      μ_assoc := fun _ _ _ => by simp only [LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero,
          TensorProduct.zero_tmul]
      μ_braiding := fun _ _ => by simp only [LinearMap.zero_apply, map_zero, smul_zero] }
  refine ⟨P, ((1 : ℚ), (0 : ℚ)), ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_deg.2 ⟨fun h => absurd (by norm_num) h, fun _ => rfl⟩
  · exact Prod.ext (by simp only [LinearMap.neg_apply, dd_apply, mul_zero, Prod.neg_mk, neg_zero,
      Prod.fst_zero, P]) (by simp only [LinearMap.neg_apply, dd_apply, mul_zero, Prod.neg_mk,
      neg_zero, Prod.snd_zero, P])
  · intro h
    have e := congrArg (fun x : ℚ × ℚ => x.2) h
    change (0 : ℚ) * 0 + 1 * 1 = 0 at e
    norm_num at e
  · rw [Int.mul_one, Int.negOnePow_one, Units.neg_smul, one_smul]
  · refine Prod.ext ?_ ?_ <;> simp only [mulL, eps, LinearMap.mk₂_apply, dmul, mul_one, mul_zero,
      zero_add, LinearMap.neg_apply, dd_apply, Prod.neg_mk, neg_zero, d_eq, add_zero, P]

section Koszul

/-! ### Morphisms over the Koszul categories

The Koszul category `KoszulDG c` of Lemmas has one object, with morphisms `a + bε`, `ε` of degree
one, `ε² = 0` and `dε = c`. Its regular modules, the modules that it gets from the augmentation
`ε ↦ 0`, and its monoidal endofunctors `ε ↦ sε` are small enough to list all their morphisms. -/

/-- The regular left module of the Koszul category of `c`, with structure maps `u` times the
product: the Koszul algebra `ℚ[ε]/(ε²)`, `dε = c`, on which a morphism `f` acts by `m ↦ m f`,
with `μ (m ⊗ m') = u m m'`. -/
def koszulLeft (c u : ℚ) : LeftModule ℚ (KoszulDG c) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := KoszulDG.deg ℚ
  decomposition _ := KoszulDG.decomposition ℚ
  d _ := KoszulDG.diff c
  d_mem h := KoszulDG.diff_mem c h
  d_d m := KoszulDG.diff_diff c m
  act {_ _} := (Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG c) .star .star).flip
  act_mem hf hm := KoszulDG.mul_mem hm hf
  d_act m hf := KoszulDG.leibniz_right c m hf
  act_id m := KoszulDG.mul_one m
  act_comp f g m := (KoszulDG.mul_assoc m f g).symm
  μ _ _ := TensorProduct.lift (u • Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG c) .star .star)
  μ_mem hm hm' := Submodule.smul_mem _ u (KoszulDG.mul_mem hm hm')
  d_μ {_ _ p m} m' hm := by
    change KoszulDG.diff c (u • KoszulDG.mul m m') = u • KoszulDG.mul (KoszulDG.diff c m) m' +
      p.negOnePow • u • KoszulDG.mul m (KoszulDG.diff c m')
    rw [map_smul, KoszulDG.leibniz_left c m' hm, smul_add, smul_comm u]
  μ_act {_ _ _ _ p q} f {g m} m' hm hg := by
    change u • KoszulDG.mul (KoszulDG.mul m f) (KoszulDG.mul m' g) =
      (p * q).negOnePow • KoszulDG.mul (u • KoszulDG.mul m m') (KoszulDG.mul f g)
    rw [KoszulDG.interchange m' f hm hg, KoszulDG.smul_mul, smul_comm u]
  μ_assoc m m' m'' := by
    change KoszulDG.mul (u • KoszulDG.mul (u • KoszulDG.mul m m') m'') (1, 0) =
      u • KoszulDG.mul m (u • KoszulDG.mul m' m'')
    rw [KoszulDG.mul_one, KoszulDG.smul_mul, KoszulDG.mul_smul, KoszulDG.mul_assoc]
  μ_braiding {_ _ p q m m'} hm hm' := by
    change KoszulDG.mul (u • KoszulDG.mul m m') (1, 0) =
      (p * q).negOnePow • u • KoszulDG.mul m' m
    have h := KoszulDG.comm_sign hm hm'
    rw [KoszulDG.one_mul] at h
    rw [KoszulDG.smul_mul, h, smul_comm u]

/-- The regular right module of the Koszul category of `c`, with structure maps `u` times the
product: the Koszul algebra `ℚ[ε]/(ε²)`, `dε = c`, on which a morphism `f` acts by `m ↦ f m`,
with `μ (m ⊗ m') = u m m'`. -/
def koszulRight (c u : ℚ) : RightModule ℚ (KoszulDG c) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := KoszulDG.deg ℚ
  decomposition _ := KoszulDG.decomposition ℚ
  d _ := KoszulDG.diff c
  d_mem h := KoszulDG.diff_mem c h
  d_d m := KoszulDG.diff_diff c m
  act {_ _} := Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG c) .star .star
  act_mem hf hm := KoszulDG.mul_mem hf hm
  d_act f _ hm := KoszulDG.leibniz_right c f hm
  act_id m := KoszulDG.one_mul m
  act_comp f g m := KoszulDG.mul_assoc f g m
  μ _ _ := TensorProduct.lift (u • Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG c) .star .star)
  μ_mem hm hm' := Submodule.smul_mem _ u (KoszulDG.mul_mem hm hm')
  d_μ {_ _ p m} m' hm := by
    change KoszulDG.diff c (u • KoszulDG.mul m m') = u • KoszulDG.mul (KoszulDG.diff c m) m' +
      p.negOnePow • u • KoszulDG.mul m (KoszulDG.diff c m')
    rw [map_smul, KoszulDG.leibniz_left c m' hm, smul_add, smul_comm u]
  μ_act {_ _ _ _ p q f} g m {m'} hf hm' := by
    change u • KoszulDG.mul (KoszulDG.mul f m) (KoszulDG.mul g m') =
      (p * q).negOnePow • KoszulDG.mul (KoszulDG.mul f g) (u • KoszulDG.mul m m')
    rw [KoszulDG.interchange g m hf hm', KoszulDG.mul_smul, smul_comm u]
  μ_assoc m m' m'' := by
    change KoszulDG.mul (1, 0) (u • KoszulDG.mul m (u • KoszulDG.mul m' m'')) =
      u • KoszulDG.mul (u • KoszulDG.mul m m') m''
    rw [KoszulDG.one_mul, KoszulDG.smul_mul, KoszulDG.mul_smul, KoszulDG.mul_assoc]
  μ_braiding {_ _ p q m m'} hm hm' := by
    change KoszulDG.mul (1, 0) (u • KoszulDG.mul m' m) =
      (p * q).negOnePow • u • KoszulDG.mul m m'
    have h := KoszulDG.comm_sign hm hm'
    rw [KoszulDG.one_mul, KoszulDG.mul_one] at h
    rw [KoszulDG.one_mul, h, smul_comm u, smul_smul, Int.units_mul_self, one_smul]

/-- A linear endomorphism `g` of the Koszul algebra that is multiplication by `g 1`, with `g 1`
a scalar `r` and `g (u 1) = u' (g 1) (g 1)`, is multiplication by `r`, and `r u = u' r²`. -/
theorem koszul_eq_smul {u u' : ℚ} (g : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (h0 : (g (1, 0)).2 = 0)
    (hact : ∀ m : ℚ × ℚ, g m = KoszulDG.mul (g (1, 0)) m)
    (hμ : g (u • ((1 : ℚ), (0 : ℚ))) = u' • KoszulDG.mul (g (1, 0)) (g (1, 0))) :
    ∃ r : ℚ, r * u = u' * (r * r) ∧ ∀ m : ℚ × ℚ, g m = r • m := by
  refine ⟨(g (1, 0)).1, ?_, fun m => ?_⟩
  · have e := congrArg (fun p : ℚ × ℚ => p.1) hμ
    rw [map_smul] at e
    simpa only [Prod.smul_fst, smul_eq_mul, KoszulDG.mul, mul_comm u] using e
  · rw [hact m]
    exact Prod.ext (by simp [KoszulDG.mul]) (by simp [KoszulDG.mul, h0])

/-- Every morphism between the regular left modules of a Koszul category with structure maps
`u` and `u'` times the product is multiplication by a scalar `r` with `r u = u' r²`: naturality
makes it the multiplication by the image of `1`, the degree makes that image a scalar, and the
structure maps give the equation. -/
theorem leftHom_koszulLeft (c u u' : ℚ)
    (φ : LeftModule.Hom (koszulLeft c u) (koszulLeft c u')) :
    ∃ r : ℚ, r * u = u' * (r * r) ∧ ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = r • m :=
  koszul_eq_smul (φ.app KoszulDG.star)
    ((KoszulDG.mem_deg.1 (φ.app_mem (a := KoszulDG.star) (x := ((1 : ℚ), (0 : ℚ)))
      (KoszulDG.scalar_mem_deg 1))).2 (by decide))
    (fun m => (congrArg (φ.app KoszulDG.star) (KoszulDG.one_mul m).symm).trans
      (φ.app_act (a := KoszulDG.star) (a' := KoszulDG.star) m ((1 : ℚ), (0 : ℚ))))
    ((congrArg (fun x : ℚ × ℚ => φ.app KoszulDG.star (u • x))
      (KoszulDG.mul_one ((1 : ℚ), (0 : ℚ))).symm).trans
      (φ.app_μ (a := KoszulDG.star) (a' := KoszulDG.star) ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ))))

/-- Multiplication by a scalar `r` with `r u = u' r²` commutes with the products `u m m'` and
`u' m m'` of the Koszul algebra. -/
theorem koszul_smul_mul {u u' r : ℚ} (h : r * u = u' * (r * r)) (m m' : ℚ × ℚ) :
    r • u • KoszulDG.mul m m' = u' • KoszulDG.mul (r • m) (r • m') := by
  rw [KoszulDG.smul_mul, KoszulDG.mul_smul, smul_smul, smul_smul, smul_smul, h, mul_assoc]

/-- Conversely, multiplication by a scalar `r` with `r u = u' r²` is a morphism between the
regular left modules with structure maps `u` and `u'` times the product. -/
theorem exists_leftHom_koszulLeft (c : ℚ) {u u' r : ℚ} (h : r * u = u' * (r * r)) :
    ∃ φ : LeftModule.Hom (koszulLeft c u) (koszulLeft c u'),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = r • m :=
  ⟨{ app := fun _ => r • LinearMap.id
     app_mem := fun hm => Submodule.smul_mem _ r hm
     d_app := fun m => (map_smul (KoszulDG.diff c) r m).symm
     app_act := fun f m => (KoszulDG.smul_mul r m f).symm
     app_μ := fun m m' => koszul_smul_mul h m m' },
    fun _ => rfl⟩

/-- The regular left module has the two endomorphisms `0` and `1` only: the category of left
modules is not additive. -/
theorem leftHom_koszulLeft_one (c : ℚ) (φ : LeftModule.Hom (koszulLeft c 1) (koszulLeft c 1)) :
    (∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (0 : ℚ × ℚ)) ∨
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = m := by
  obtain ⟨r, hr, h⟩ := leftHom_koszulLeft c 1 1 φ
  have hr' : r * (r - 1) = 0 := by rw [mul_sub, ← one_mul (r * r), ← hr]; ring
  rcases mul_eq_zero.1 hr' with h0 | h1
  · exact Or.inl fun m => (h m).trans (by rw [h0, zero_smul])
  · exact Or.inr fun m => (h m).trans (by rw [sub_eq_zero.1 h1, one_smul])

/-- Twice the identity is natural, of degree `0` and closed, but it does not commute with the
structure maps: it is no morphism of the regular left module. -/
theorem not_leftHom_koszulLeft_two (c : ℚ) :
    ¬ ∃ φ : LeftModule.Hom (koszulLeft c 1) (koszulLeft c 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (2 : ℚ) • m := by
  rintro ⟨φ, hφ⟩
  rcases leftHom_koszulLeft_one c φ with h | h
  · have e := congrArg (fun p : ℚ × ℚ => p.1) ((hφ (1, 0)).symm.trans (h (1, 0)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e
  · have e := congrArg (fun p : ℚ × ℚ => p.1) ((hφ (1, 0)).symm.trans (h (1, 0)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e

/-- Naturality alone excludes the ring endomorphism `a + bε ↦ a + 2bε` of the Koszul algebra of
`0`: it preserves degrees, commutes with the zero differential and with the product, but not
with the action of `ε`, so it is no morphism of the regular left module. -/
theorem not_leftHom_koszulLeft_epsScale :
    ¬ ∃ φ : LeftModule.Hom (koszulLeft 0 1) (koszulLeft 0 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (m.1, 2 * m.2) := by
  rintro ⟨φ, hφ⟩
  rcases leftHom_koszulLeft_one 0 φ with h | h
  · have e := congrArg (fun p : ℚ × ℚ => p.1) ((hφ (1, 0)).symm.trans (h (1, 0)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e
  · have e := congrArg (fun p : ℚ × ℚ => p.2) ((hφ (0, 1)).symm.trans (h (0, 1)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e

/-- The degree alone excludes multiplication by `ε` on the regular left module of the Koszul
category of `0` with zero structure maps: it is natural, commutes with the zero differential and
with the zero structure maps, but raises the degree by one. -/
theorem not_leftHom_koszulLeft_eps :
    ¬ ∃ φ : LeftModule.Hom (koszulLeft 0 0) (koszulLeft 0 0),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = KoszulDG.mul (0, 1) m := by
  rintro ⟨φ, hφ⟩
  obtain ⟨r, -, h⟩ := leftHom_koszulLeft 0 0 0 φ
  have e := congrArg (fun p : ℚ × ℚ => p.2) ((hφ (1, 0)).symm.trans (h (1, 0)))
  norm_num [KoszulDG.mul] at e

/-- Every morphism between the regular right modules of a Koszul category with structure maps
`u` and `u'` times the product is multiplication by a scalar `r` with `r u = u' r²`. -/
theorem rightHom_koszulRight (c u u' : ℚ)
    (φ : RightModule.Hom (koszulRight c u) (koszulRight c u')) :
    ∃ r : ℚ, r * u = u' * (r * r) ∧ ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = r • m :=
  koszul_eq_smul (φ.app KoszulDG.star)
    ((KoszulDG.mem_deg.1 (φ.app_mem (a := KoszulDG.star) (x := ((1 : ℚ), (0 : ℚ)))
      (KoszulDG.scalar_mem_deg 1))).2 (by decide))
    (fun m => (congrArg (φ.app KoszulDG.star) (KoszulDG.mul_one m).symm).trans
      ((φ.app_act (a := KoszulDG.star) (a' := KoszulDG.star) m ((1 : ℚ), (0 : ℚ))).trans
        (KoszulDG.mul_comm m _)))
    ((congrArg (fun x : ℚ × ℚ => φ.app KoszulDG.star (u • x))
      (KoszulDG.mul_one ((1 : ℚ), (0 : ℚ))).symm).trans
      (φ.app_μ (a := KoszulDG.star) (a' := KoszulDG.star) ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ))))

/-- Conversely, multiplication by a scalar `r` with `r u = u' r²` is a morphism between the
regular right modules with structure maps `u` and `u'` times the product. -/
theorem exists_rightHom_koszulRight (c : ℚ) {u u' r : ℚ} (h : r * u = u' * (r * r)) :
    ∃ φ : RightModule.Hom (koszulRight c u) (koszulRight c u'),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = r • m :=
  ⟨{ app := fun _ => r • LinearMap.id
     app_mem := fun hm => Submodule.smul_mem _ r hm
     d_app := fun m => (map_smul (KoszulDG.diff c) r m).symm
     app_act := fun f m => (KoszulDG.mul_smul r f m).symm
     app_μ := fun m m' => koszul_smul_mul h m m' },
    fun _ => rfl⟩

/-- The regular right module has the two endomorphisms `0` and `1` only: the category of right
modules is not additive. -/
theorem rightHom_koszulRight_one (c : ℚ)
    (φ : RightModule.Hom (koszulRight c 1) (koszulRight c 1)) :
    (∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (0 : ℚ × ℚ)) ∨
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = m := by
  obtain ⟨r, hr, h⟩ := rightHom_koszulRight c 1 1 φ
  have hr' : r * (r - 1) = 0 := by rw [mul_sub, ← one_mul (r * r), ← hr]; ring
  rcases mul_eq_zero.1 hr' with h0 | h1
  · exact Or.inl fun m => (h m).trans (by rw [h0, zero_smul])
  · exact Or.inr fun m => (h m).trans (by rw [sub_eq_zero.1 h1, one_smul])

/-- Twice the identity is natural, of degree `0` and closed, but it does not commute with the
structure maps: it is no morphism of the regular right module. -/
theorem not_rightHom_koszulRight_two (c : ℚ) :
    ¬ ∃ φ : RightModule.Hom (koszulRight c 1) (koszulRight c 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (2 : ℚ) • m := by
  rintro ⟨φ, hφ⟩
  rcases rightHom_koszulRight_one c φ with h | h
  · have e := congrArg (fun p : ℚ × ℚ => p.1) ((hφ (1, 0)).symm.trans (h (1, 0)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e
  · have e := congrArg (fun p : ℚ × ℚ => p.1) ((hφ (1, 0)).symm.trans (h (1, 0)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e

/-- Naturality alone excludes the ring endomorphism `a + bε ↦ a + 2bε` of the Koszul algebra of
`0`: it preserves degrees, commutes with the zero differential and with the product, but not
with the action of `ε`, so it is no morphism of the regular right module. -/
theorem not_rightHom_koszulRight_epsScale :
    ¬ ∃ φ : RightModule.Hom (koszulRight 0 1) (koszulRight 0 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (m.1, 2 * m.2) := by
  rintro ⟨φ, hφ⟩
  rcases rightHom_koszulRight_one 0 φ with h | h
  · have e := congrArg (fun p : ℚ × ℚ => p.1) ((hφ (1, 0)).symm.trans (h (1, 0)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e
  · have e := congrArg (fun p : ℚ × ℚ => p.2) ((hφ (0, 1)).symm.trans (h (0, 1)))
    norm_num [Prod.fst_zero, Prod.snd_zero] at e

/-- The degree alone excludes multiplication by `ε` on the regular right module of the Koszul
category of `0` with zero structure maps: it is natural, commutes with the zero differential and
with the zero structure maps, but raises the degree by one. -/
theorem not_rightHom_koszulRight_eps :
    ¬ ∃ φ : RightModule.Hom (koszulRight 0 0) (koszulRight 0 0),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = KoszulDG.mul (0, 1) m := by
  rintro ⟨φ, hφ⟩
  obtain ⟨r, -, h⟩ := rightHom_koszulRight 0 0 0 φ
  have e := congrArg (fun p : ℚ × ℚ => p.2) ((hφ (1, 0)).symm.trans (h (1, 0)))
  norm_num [KoszulDG.mul] at e

/-- The monoidal endofunctor `a + bε ↦ a + sbε` of the Koszul category of `0`, with the scalar
`u` as its structure maps. -/
def koszulScale (s u : ℚ) : DGSymmetricMonoidalFunctor ℚ (KoszulDG (0 : ℚ)) (KoszulDG (0 : ℚ)) where
  obj _ := .star
  map f := ((f.1, s * f.2) : ℚ × ℚ)
  map_id _ := Prod.ext rfl (mul_zero s)
  map_comp f g := by
    change ((KoszulDG.mul f g).1, s * (KoszulDG.mul f g).2) =
      KoszulDG.mul (f.1, s * f.2) (g.1, s * g.2)
    exact Prod.ext rfl (by simp only [KoszulDG.mul]; ring)
  map_add f g := Prod.ext rfl (mul_add s f.2 g.2)
  map_smul r f := Prod.ext rfl (by
    change s * (r * f.2) = r * (s * f.2)
    ring)
  map_mem h := KoszulDG.mem_deg.2 ⟨fun h' => (KoszulDG.mem_deg.1 h).1 h', fun h' => by
    change s * _ = 0
    rw [(KoszulDG.mem_deg.1 h).2 h', mul_zero]⟩
  map_d f := Prod.ext (by
    change (0 : ℚ) * f.2 = 0 * (s * f.2)
    rw [zero_mul, zero_mul]) (by
    change s * 0 = 0
    rw [mul_zero])
  μ _ _ := ((u, 0) : ℚ × ℚ)
  μ_mem _ _ := (KoszulDG.closedDegZero_iff 0 _).2 rfl
  μ_natural f g := by
    change KoszulDG.mul (KoszulDG.mul (f.1, s * f.2) (g.1, s * g.2)) (u, 0) =
      KoszulDG.mul (u, 0) ((KoszulDG.mul f g).1, s * (KoszulDG.mul f g).2)
    exact Prod.ext (by simp only [KoszulDG.mul]; ring) (by simp only [KoszulDG.mul]; ring)
  associativity _ _ _ := by
    change KoszulDG.mul (KoszulDG.mul (u, 0) (1, 0)) (KoszulDG.mul (u, 0) ((1 : ℚ), s * 0)) =
      KoszulDG.mul (1, 0) (KoszulDG.mul (KoszulDG.mul (1, 0) (u, 0)) (u, 0))
    exact Prod.ext (by simp only [KoszulDG.mul]; ring) (by simp only [KoszulDG.mul]; ring)
  symmetry _ _ := by
    change KoszulDG.mul (1, 0) (u, 0) = KoszulDG.mul (u, 0) ((1 : ℚ), s * 0)
    exact Prod.ext (by simp only [KoszulDG.mul]; ring) (by simp only [KoszulDG.mul]; ring)

/-- Every natural transformation from the functor `ε ↦ sε` with structure maps `u` to the
functor `ε ↦ tε` with structure maps `v` is a scalar `r` with `r (s - t) = 0` and `u r = v r²`:
closed of degree `0` means scalar, naturality at `ε` gives the first equation and the structure
maps the second. -/
theorem natTrans_koszulScale (s u t v : ℚ)
    (φ : DGSymmetricMonoidalNatTrans (koszulScale s u) (koszulScale t v)) :
    ∃ r : ℚ, r * (s - t) = 0 ∧ u * r = v * (r * r) ∧
      φ.app KoszulDG.star = ((r, 0) : ℚ × ℚ) := by
  have h2 : (φ.app KoszulDG.star).2 = 0 :=
    (KoszulDG.closedDegZero_iff 0 _).1 (φ.app_mem KoszulDG.star)
  refine ⟨(φ.app KoszulDG.star).1, ?_, ?_, Prod.ext rfl h2⟩
  · have e := congrArg (fun p : ℚ × ℚ => p.2)
      (φ.naturality (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)))
    change (KoszulDG.mul ((0 : ℚ), s * 1) (φ.app KoszulDG.star)).2 =
      (KoszulDG.mul (φ.app KoszulDG.star) ((0 : ℚ), t * 1)).2 at e
    simp only [KoszulDG.mul, h2, zero_mul, mul_zero, mul_one, add_zero, zero_add] at e
    rw [mul_sub, mul_comm _ s, e]
    ring
  · have e := congrArg (fun p : ℚ × ℚ => p.1) (φ.app_μ KoszulDG.star KoszulDG.star)
    change (KoszulDG.mul (u, 0) (φ.app KoszulDG.star)).1 =
      (KoszulDG.mul (KoszulDG.mul (φ.app KoszulDG.star) (φ.app KoszulDG.star)) (v, 0)).1 at e
    simp only [KoszulDG.mul] at e
    rw [e]
    ring

/-- Conversely, a scalar `r` with `r (s - t) = 0` and `u r = v r²` is a natural transformation
from the functor `ε ↦ sε` with structure maps `u` to the functor `ε ↦ tε` with structure maps
`v`. -/
theorem exists_natTrans_koszulScale {s u t v r : ℚ} (h₁ : r * (s - t) = 0)
    (h₂ : u * r = v * (r * r)) :
    ∃ φ : DGSymmetricMonoidalNatTrans (koszulScale s u) (koszulScale t v),
      φ.app KoszulDG.star = ((r, 0) : ℚ × ℚ) :=
  ⟨{ app := fun _ => ((r, 0) : ℚ × ℚ)
     app_mem := fun _ => (KoszulDG.closedDegZero_iff 0 _).2 rfl
     naturality := fun f => by
       change KoszulDG.mul (f.1, s * f.2) (r, 0) = KoszulDG.mul (r, 0) (f.1, t * f.2)
       have h : s * f.2 * r = r * (t * f.2) := by
         have e : s * f.2 * r - r * (t * f.2) = r * (s - t) * f.2 := by ring
         rw [← sub_eq_zero, e, h₁, zero_mul]
       exact Prod.ext (by simp only [KoszulDG.mul]; ring) (by simp only [KoszulDG.mul, h]; ring)
     app_μ := fun _ _ => by
       change KoszulDG.mul (u, 0) (r, 0) = KoszulDG.mul (KoszulDG.mul (r, 0) (r, 0)) (v, 0)
       exact Prod.ext (by simp only [KoszulDG.mul, h₂]; ring) (by simp only [KoszulDG.mul]; ring) },
    rfl⟩

/-- Naturality alone excludes the identity as a transformation from the identity functor to the
functor `ε ↦ 2ε`: it is closed of degree `0` and commutes with the structure maps. -/
theorem not_natTrans_koszulScale_one :
    ¬ ∃ φ : DGSymmetricMonoidalNatTrans (koszulScale 1 1) (koszulScale 2 1),
      φ.app KoszulDG.star = (((1 : ℚ), (0 : ℚ)) : ℚ × ℚ) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨r, h₁, -, h⟩ := natTrans_koszulScale 1 1 2 1 φ
  have e := congrArg (fun p : ℚ × ℚ => p.1) (hφ.symm.trans h)
  change (1 : ℚ) = r at e
  rw [← e] at h₁
  norm_num at h₁

/-- The structure maps alone exclude the scalar `2` as a transformation of the identity functor:
it is closed of degree `0` and natural. The natural transformations of monoidal functors are not
closed under sums. -/
theorem not_natTrans_koszulScale_two :
    ¬ ∃ φ : DGSymmetricMonoidalNatTrans (koszulScale 1 1) (koszulScale 1 1),
      φ.app KoszulDG.star = (((2 : ℚ), (0 : ℚ)) : ℚ × ℚ) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨r, -, h₂, h⟩ := natTrans_koszulScale 1 1 1 1 φ
  have e := congrArg (fun p : ℚ × ℚ => p.1) (hφ.symm.trans h)
  change (2 : ℚ) = r at e
  rw [← e] at h₂
  norm_num at h₂

/-- The degree alone excludes `ε` as a transformation of the identity functor with zero
structure maps: it is closed, natural and commutes with the zero structure maps. -/
theorem not_natTrans_koszulScale_eps :
    ¬ ∃ φ : DGSymmetricMonoidalNatTrans (koszulScale 1 0) (koszulScale 1 0),
      φ.app KoszulDG.star = (((0 : ℚ), (1 : ℚ)) : ℚ × ℚ) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨r, -, -, h⟩ := natTrans_koszulScale 1 0 1 0 φ
  have e := congrArg (fun p : ℚ × ℚ => p.2) (hφ.symm.trans h)
  change (1 : ℚ) = 0 at e
  exact one_ne_zero e

/-- The Koszul algebra of `c` as a left module over the Koszul category of `0` through the
augmentation `ε ↦ 0`: a morphism `a + bε` acts as the scalar `a`, the differential is that of
`c`, and `μ` is the product. Every linear map between two of these modules is natural. -/
def koszulAugLeft (c : ℚ) : LeftModule ℚ (KoszulDG (0 : ℚ)) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := KoszulDG.deg ℚ
  decomposition _ := KoszulDG.decomposition ℚ
  d _ := KoszulDG.diff c
  d_mem h := KoszulDG.diff_mem c h
  d_d m := KoszulDG.diff_diff c m
  act {_ _} := (LinearMap.lsmul ℚ (ℚ × ℚ)).comp (LinearMap.fst ℚ ℚ ℚ)
  act_mem {_ _ p q f m} hf hm := by
    change f.1 • m ∈ KoszulDG.deg ℚ (q + p)
    by_cases hp : p = 0
    · rw [hp, add_zero]
      exact Submodule.smul_mem _ _ hm
    · rw [(KoszulDG.mem_deg.1 hf).1 hp, zero_smul]
      exact Submodule.zero_mem _
  d_act {_ _ p f} m hf := by
    change KoszulDG.diff c (f.1 • m) = ((0 : ℚ) * f.2) • m + p.negOnePow • f.1 • KoszulDG.diff c m
    by_cases hp : p = 0
    · rw [hp, Int.negOnePow_zero, one_smul, zero_mul, zero_smul, zero_add, map_smul]
    · simp only [(KoszulDG.mem_deg.1 hf).1 hp, zero_smul, zero_mul, map_zero, smul_zero, add_zero]
  act_id m := one_smul ℚ m
  act_comp f g m := by
    change (f.1 * g.1) • m = g.1 • f.1 • m
    rw [mul_comm, mul_smul]
  μ _ _ := TensorProduct.lift (Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG (0 : ℚ)) .star .star)
  μ_mem hm hm' := KoszulDG.mul_mem hm hm'
  d_μ m' hm := KoszulDG.leibniz_left c m' hm
  μ_act {_ _ _ _ p q} f {g m} m' hm hg := by
    change KoszulDG.mul (f.1 • m) (g.1 • m') = (p * q).negOnePow • (f.1 * g.1) • KoszulDG.mul m m'
    by_cases hq : q = 0
    · rw [hq, mul_zero, Int.negOnePow_zero, one_smul, KoszulDG.smul_mul, KoszulDG.mul_smul,
        smul_smul]
    · rw [(KoszulDG.mem_deg.1 hg).1 hq, zero_smul, mul_zero, zero_smul, smul_zero]
      exact Prod.ext (by simp [KoszulDG.mul]) (by simp [KoszulDG.mul])
  μ_assoc m m' m'' := (one_smul ℚ _).trans (KoszulDG.mul_assoc m m' m'')
  μ_braiding {_ _ p q m m'} hm hm' := by
    have h := KoszulDG.comm_sign hm hm'
    rw [KoszulDG.mul_one, KoszulDG.one_mul] at h
    exact (one_smul ℚ _).trans h

/-- The example of the source: `ε ↦ 2ε` is a morphism from the Koszul algebra with `dε = 2` to
that with `dε = 1`. -/
theorem exists_leftHom_koszulAugLeft :
    ∃ φ : LeftModule.Hom (koszulAugLeft 2) (koszulAugLeft 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (m.1, 2 * m.2) :=
  ⟨{ app := fun _ => LinearMap.prodMap LinearMap.id ((2 : ℚ) • LinearMap.id)
     app_mem := fun {_ n m} hm => KoszulDG.mem_deg.2
       ⟨fun h => (KoszulDG.mem_deg.1 hm).1 h, fun h => by
         change (2 : ℚ) • m.2 = 0
         rw [(KoszulDG.mem_deg.1 hm).2 h, smul_zero]⟩
     d_app := fun m => Prod.ext (by
       change (2 : ℚ) * m.2 = 1 * ((2 : ℚ) • m.2)
       rw [one_mul, smul_eq_mul]) (by
       change (2 : ℚ) • (0 : ℚ) = 0
       rw [smul_zero])
     app_act := fun f m => Prod.ext rfl (by
       change (2 : ℚ) • (f.1 • m.2) = f.1 • ((2 : ℚ) • m.2)
       rw [smul_comm])
     app_μ := fun m m' => Prod.ext rfl (by
       change (2 : ℚ) • (m.1 * m'.2 + m.2 * m'.1) = m.1 * ((2 : ℚ) • m'.2) + ((2 : ℚ) • m.2) * m'.1
       simp only [smul_eq_mul]
       ring) },
    fun m => Prod.ext rfl (smul_eq_mul (2 : ℚ) m.2)⟩

/-- Closedness alone excludes the identity from the Koszul algebra with `dε = 2` to that with
`dε = 1`: it preserves degrees, is natural and commutes with the products, but not with the
differentials. -/
theorem not_leftHom_koszulAugLeft_id :
    ¬ ∃ φ : LeftModule.Hom (koszulAugLeft 2) (koszulAugLeft 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = m := by
  rintro ⟨φ, hφ⟩
  have e := congrArg (fun p : ℚ × ℚ => p.1) (φ.d_app (a := KoszulDG.star) ((0 : ℚ), (1 : ℚ)))
  change (φ.app KoszulDG.star ((2 : ℚ) * 1, (0 : ℚ))).1 =
    (1 : ℚ) * (φ.app KoszulDG.star ((0 : ℚ), (1 : ℚ))).2 at e
  rw [hφ, hφ] at e
  norm_num at e

/-- The Koszul algebra of `c` as a right module over the Koszul category of `0` through the
augmentation `ε ↦ 0`: a morphism `a + bε` acts as the scalar `a`, the differential is that of
`c`, and `μ` is the product. Every linear map between two of these modules is natural. -/
def koszulAugRight (c : ℚ) : RightModule ℚ (KoszulDG (0 : ℚ)) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := KoszulDG.deg ℚ
  decomposition _ := KoszulDG.decomposition ℚ
  d _ := KoszulDG.diff c
  d_mem h := KoszulDG.diff_mem c h
  d_d m := KoszulDG.diff_diff c m
  act {_ _} := (LinearMap.lsmul ℚ (ℚ × ℚ)).comp (LinearMap.fst ℚ ℚ ℚ)
  act_mem {_ _ p q f m} hf hm := by
    change f.1 • m ∈ KoszulDG.deg ℚ (p + q)
    by_cases hp : p = 0
    · rw [hp, zero_add]
      exact Submodule.smul_mem _ _ hm
    · rw [(KoszulDG.mem_deg.1 hf).1 hp, zero_smul]
      exact Submodule.zero_mem _
  d_act {_ _ q} f m hm := by
    change KoszulDG.diff c (f.1 • m) = f.1 • KoszulDG.diff c m + q.negOnePow • ((0 : ℚ) * f.2) • m
    rw [zero_mul, zero_smul, smul_zero, add_zero, map_smul]
  act_id m := one_smul ℚ m
  act_comp f g m := by
    change (f.1 * g.1) • m = f.1 • g.1 • m
    rw [mul_smul]
  μ _ _ := TensorProduct.lift (Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG (0 : ℚ)) .star .star)
  μ_mem hm hm' := KoszulDG.mul_mem hm hm'
  d_μ m' hm := KoszulDG.leibniz_left c m' hm
  μ_act {_ _ _ _ p q f} g m {m'} hf hm' := by
    change KoszulDG.mul (f.1 • m) (g.1 • m') = (p * q).negOnePow • (f.1 * g.1) • KoszulDG.mul m m'
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, one_smul, KoszulDG.smul_mul, KoszulDG.mul_smul,
        smul_smul]
    · rw [(KoszulDG.mem_deg.1 hf).1 hp, zero_smul, zero_mul, zero_smul, smul_zero]
      exact Prod.ext (by simp [KoszulDG.mul]) (by simp [KoszulDG.mul])
  μ_assoc m m' m'' := (one_smul ℚ _).trans (KoszulDG.mul_assoc m m' m'').symm
  μ_braiding {_ _ p q m m'} hm hm' := by
    have h := KoszulDG.comm_sign hm' hm
    rw [KoszulDG.mul_one, KoszulDG.one_mul, mul_comm q p] at h
    exact (one_smul ℚ _).trans h

/-- The example of the source: `ε ↦ 2ε` is a morphism from the Koszul algebra with `dε = 2` to
that with `dε = 1`, as right modules. -/
theorem exists_rightHom_koszulAugRight :
    ∃ φ : RightModule.Hom (koszulAugRight 2) (koszulAugRight 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = (m.1, 2 * m.2) :=
  ⟨{ app := fun _ => LinearMap.prodMap LinearMap.id ((2 : ℚ) • LinearMap.id)
     app_mem := fun {_ n m} hm => KoszulDG.mem_deg.2
       ⟨fun h => (KoszulDG.mem_deg.1 hm).1 h, fun h => by
         change (2 : ℚ) • m.2 = 0
         rw [(KoszulDG.mem_deg.1 hm).2 h, smul_zero]⟩
     d_app := fun m => Prod.ext (by
       change (2 : ℚ) * m.2 = 1 * ((2 : ℚ) • m.2)
       rw [one_mul, smul_eq_mul]) (by
       change (2 : ℚ) • (0 : ℚ) = 0
       rw [smul_zero])
     app_act := fun f m => Prod.ext rfl (by
       change (2 : ℚ) • (f.1 • m.2) = f.1 • ((2 : ℚ) • m.2)
       rw [smul_comm])
     app_μ := fun m m' => Prod.ext rfl (by
       change (2 : ℚ) • (m.1 * m'.2 + m.2 * m'.1) = m.1 * ((2 : ℚ) • m'.2) + ((2 : ℚ) • m.2) * m'.1
       simp only [smul_eq_mul]
       ring) },
    fun m => Prod.ext rfl (smul_eq_mul (2 : ℚ) m.2)⟩

/-- Closedness alone excludes the identity from the Koszul algebra with `dε = 2` to that with
`dε = 1`, as right modules: it preserves degrees, is natural and commutes with the products, but
not with the differentials. -/
theorem not_rightHom_koszulAugRight_id :
    ¬ ∃ φ : RightModule.Hom (koszulAugRight 2) (koszulAugRight 1),
      ∀ m : ℚ × ℚ, φ.app KoszulDG.star m = m := by
  rintro ⟨φ, hφ⟩
  have e := congrArg (fun p : ℚ × ℚ => p.1) (φ.d_app (a := KoszulDG.star) ((0 : ℚ), (1 : ℚ)))
  change (φ.app KoszulDG.star ((2 : ℚ) * 1, (0 : ℚ))).1 =
    (1 : ℚ) * (φ.app KoszulDG.star ((0 : ℚ), (1 : ℚ))).2 at e
  rw [hφ, hφ] at e
  norm_num at e

end Koszul

section Degrees

/-! ### Degrees and signs

The parts of a complex family exhaust its modules and its differential lowers the degree by one,
also at the bottom. Over the Koszul category of `c` the morphism `ε` has degree one and `dε = c`:
in a module it raises the degree, and the Leibniz rule with its sign makes it a homotopy from
multiplication by `c` to zero. -/

/-- A complex all of whose parts vanish is zero: the parts of a complex family exhaust the module
of every index. -/
theorem complexFamily_eq_zero_of_deg_eq_bot {ι : Type} (K : ComplexFamily.{0, 0, 0} ℚ ι) (i : ι)
    (h : ∀ n : ℤ, K.deg i n = ⊥) (m : K.obj i) : m = 0 := by
  have := K.decomposition i
  refine DirectSum.Decomposition.inductionOn (K.deg i) rfl (fun {n} x => ?_)
    (fun a b ha hb => ?_) m
  · exact (Submodule.mem_bot ℚ).1 (h n ▸ x.2)
  · rw [ha, hb, add_zero]

/-- At the bottom of a complex the differential vanishes: if the parts of negative degree of the
complex of `i` are zero, then its differential kills the part of degree zero. -/
theorem complexFamily_d_eq_zero_of_nonneg {ι : Type} (K : ComplexFamily.{0, 0, 0} ℚ ι) (i : ι)
    (h : ∀ n : ℤ, n < 0 → K.deg i n = ⊥) (m : K.obj i) (hm : m ∈ K.deg i 0) : K.d i m = 0 := by
  have hd := K.d_mem hm
  rwa [h (0 - 1) (by norm_num), Submodule.mem_bot] at hd

/-- In a left module over the Koszul category of `c` the morphism `ε` raises the degree by one, so
it kills the part of top degree: if the part of degree `q + 1` is zero, then `ε` acts by zero on
the part of degree `q`. -/
theorem leftModule_act_eps_eq_zero_of_top (c : ℚ) (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG c))
    (q : ℤ) (hq : M.deg KoszulDG.star (q + 1) = ⊥) (m : M.obj KoszulDG.star)
    (hm : m ∈ M.deg KoszulDG.star q) :
    M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) m = 0 := by
  have h := M.act_mem (a := KoszulDG.star) (a' := KoszulDG.star) (φ := ((0 : ℚ), (1 : ℚ)))
    (KoszulDG.eps_mem_deg (1 : ℚ)) hm
  rwa [hq, Submodule.mem_bot] at h

/-- In a right module over the Koszul category of `c` the morphism `ε` raises the degree by one,
so it kills the part of top degree: if the part of degree `q + 1` is zero, then `ε` acts by zero
on the part of degree `q`. -/
theorem rightModule_act_eps_eq_zero_of_top (c : ℚ) (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG c))
    (q : ℤ) (hq : P.deg KoszulDG.star (q + 1) = ⊥) (m : P.obj KoszulDG.star)
    (hm : m ∈ P.deg KoszulDG.star q) :
    P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) m = 0 := by
  have h := P.act_mem (a := KoszulDG.star) (a' := KoszulDG.star) (φ := ((0 : ℚ), (1 : ℚ)))
    (KoszulDG.eps_mem_deg (1 : ℚ)) hm
  rwa [add_comm, hq, Submodule.mem_bot] at h

/-- In a left module the degree of a product is the sum of the degrees: if the part of degree
`p + q` is zero, then so are the products of elements of degrees `p` and `q`. -/
theorem leftModule_μ_eq_zero_of_top (c : ℚ) (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG c)) (p q : ℤ)
    (hpq : M.deg KoszulDG.star (p + q) = ⊥) (x y : M.obj KoszulDG.star)
    (hx : x ∈ M.deg KoszulDG.star p) (hy : y ∈ M.deg KoszulDG.star q) :
    M.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y) = 0 :=
  (Submodule.mem_bot ℚ).1 (hpq ▸ M.μ_mem hx hy)

/-- In a right module the degree of a product is the sum of the degrees: if the part of degree
`p + q` is zero, then so are the products of elements of degrees `p` and `q`. -/
theorem rightModule_μ_eq_zero_of_top (c : ℚ) (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG c)) (p q : ℤ)
    (hpq : P.deg KoszulDG.star (p + q) = ⊥) (x y : P.obj KoszulDG.star)
    (hx : x ∈ P.deg KoszulDG.star p) (hy : y ∈ P.deg KoszulDG.star q) :
    P.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y) = 0 :=
  (Submodule.mem_bot ℚ).1 (hpq ▸ P.μ_mem hx hy)

/-- The homotopy formula of a left module over the Koszul category of `c`: the action of `ε` is a
homotopy from multiplication by `c` to zero, `d (ε m) + ε (d m) = c m`. -/
theorem leftModule_d_act_eps (c : ℚ) (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG c))
    (m : M.obj KoszulDG.star) :
    M.d KoszulDG.star
        (M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) m) +
      M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
        (M.d KoszulDG.star m) = c • m := by
  have h := M.d_act (a := KoszulDG.star) (a' := KoszulDG.star) (φ := ((0 : ℚ), (1 : ℚ))) m
    (KoszulDG.eps_mem_deg (1 : ℚ))
  have hd : ChainDGCategory.d (KoszulDG.star : KoszulDG c) KoszulDG.star ((0 : ℚ), (1 : ℚ)) =
      c • 𝟙 (KoszulDG.star : KoszulDG c) := by
    refine Prod.ext ?_ ?_
    · show c * 1 = c * 1
      rfl
    · show (0 : ℚ) = c * 0
      rw [mul_zero]
  rw [h, hd, map_smul, LinearMap.smul_apply, M.act_id, Int.negOnePow_one, Units.neg_smul, one_smul,
    neg_add_cancel_right]

/-- The homotopy formula of a right module over the Koszul category of `c`, on the part of degree
`q`: `d (ε m) = ε (d m) + (-1) ^ q c m`. -/
theorem rightModule_d_act_eps (c : ℚ) (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG c)) (q : ℤ)
    (m : P.obj KoszulDG.star) (hm : m ∈ P.deg KoszulDG.star q) :
    P.d KoszulDG.star
        (P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) m) =
      P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
        (P.d KoszulDG.star m) + q.negOnePow • c • m := by
  have hd : ChainDGCategory.d (KoszulDG.star : KoszulDG c) KoszulDG.star ((0 : ℚ), (1 : ℚ)) =
      c • 𝟙 (KoszulDG.star : KoszulDG c) := by
    refine Prod.ext ?_ ?_
    · show c * 1 = c * 1
      rfl
    · show (0 : ℚ) = c * 0
      rw [mul_zero]
  rw [P.d_act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) hm, hd, map_smul,
    LinearMap.smul_apply, P.act_id]

/-- Over the Koszul category of `1` there is a left module with a nonzero homogeneous element:
the regular module, a contractible complex that is not zero. -/
theorem exists_leftModule_koszul_one_ne_zero :
    ∃ (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG (1 : ℚ))) (q : ℤ) (m : M.obj KoszulDG.star),
      m ∈ M.deg KoszulDG.star q ∧ m ≠ 0 :=
  ⟨koszulLeft 1 1, 0, ((1 : ℚ), (0 : ℚ)), KoszulDG.scalar_mem_deg 1, fun h =>
    one_ne_zero (congrArg (fun p : ℚ × ℚ => p.1) h)⟩

/-- Over the Koszul category of `1` there is a right module with a nonzero homogeneous element:
the regular module, a contractible complex that is not zero. -/
theorem exists_rightModule_koszul_one_ne_zero :
    ∃ (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG (1 : ℚ))) (q : ℤ) (m : P.obj KoszulDG.star),
      m ∈ P.deg KoszulDG.star q ∧ m ≠ 0 :=
  ⟨koszulRight 1 1, 0, ((1 : ℚ), (0 : ℚ)), KoszulDG.scalar_mem_deg 1, fun h =>
    one_ne_zero (congrArg (fun p : ℚ × ℚ => p.1) h)⟩

end Degrees

section Laws

/-! ### Composites, products and squares

The differential of a complex has square zero. Over the Koszul category of `c`, where `ε ≫ ε` is
zero and the associators are identities: in a module `ε` acts with square zero, and the pairing is
an associative product, in which the product of two cycles is a cycle and `ε` can be moved out. -/

/-- A differential that is onto vanishes, because its square does. -/
theorem complexFamily_d_eq_zero_of_surjective {ι : Type} (K : ComplexFamily.{0, 0, 0} ℚ ι) (i : ι)
    (h : Function.Surjective (K.d i)) (m : K.obj i) : K.d i m = 0 := by
  obtain ⟨x, rfl⟩ := h m
  exact K.d_d x

/-- In the Koszul algebra `ε ^ 2` is zero. -/
theorem koszul_eps_mul_eps : KoszulDG.mul ((0 : ℚ), (1 : ℚ)) ((0 : ℚ), (1 : ℚ)) = 0 :=
  Prod.ext (by simp [KoszulDG.mul]) (by simp [KoszulDG.mul])

/-- In a left module over the Koszul category `ε` acts with square zero. -/
theorem leftModule_act_eps_act_eps (c : ℚ) (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG c))
    (m : M.obj KoszulDG.star) :
    M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
      (M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) m) = 0 := by
  refine (M.act_comp (a := KoszulDG.star) (a' := KoszulDG.star) (a'' := KoszulDG.star)
    ((0 : ℚ), (1 : ℚ)) ((0 : ℚ), (1 : ℚ)) m).symm.trans ((congrArg
      (fun f : (KoszulDG.star : KoszulDG c) ⟶ KoszulDG.star => M.act f m)
        koszul_eps_mul_eps).trans ?_)
  change M.act (0 : (KoszulDG.star : KoszulDG c) ⟶ KoszulDG.star) m = 0
  rw [map_zero, LinearMap.zero_apply]

/-- In a right module over the Koszul category `ε` acts with square zero. -/
theorem rightModule_act_eps_act_eps (c : ℚ) (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG c))
    (m : P.obj KoszulDG.star) :
    P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
      (P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) m) = 0 := by
  refine (P.act_comp (a := KoszulDG.star) (a' := KoszulDG.star) (a'' := KoszulDG.star)
    ((0 : ℚ), (1 : ℚ)) ((0 : ℚ), (1 : ℚ)) m).symm.trans ((congrArg
      (fun f : (KoszulDG.star : KoszulDG c) ⟶ KoszulDG.star => P.act f m)
        koszul_eps_mul_eps).trans ?_)
  change P.act (0 : (KoszulDG.star : KoszulDG c) ⟶ KoszulDG.star) m = 0
  rw [map_zero, LinearMap.zero_apply]

/-- In a left module the product of two cycles is a cycle. -/
theorem leftModule_d_μ_eq_zero (c : ℚ) (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG c)) (p : ℤ)
    (x y : M.obj KoszulDG.star) (hp : x ∈ M.deg KoszulDG.star p) (hx : M.d KoszulDG.star x = 0)
    (hy : M.d KoszulDG.star y = 0) :
    M.d KoszulDG.star (M.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y)) = 0 :=
  (M.d_μ y hp).trans (by
    rw [hx, hy, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero])

/-- In a right module the product of two cycles is a cycle. -/
theorem rightModule_d_μ_eq_zero (c : ℚ) (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG c)) (p : ℤ)
    (x y : P.obj KoszulDG.star) (hp : x ∈ P.deg KoszulDG.star p) (hx : P.d KoszulDG.star x = 0)
    (hy : P.d KoszulDG.star y = 0) :
    P.d KoszulDG.star (P.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y)) = 0 :=
  (P.d_μ y hp).trans (by
    rw [hx, hy, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero])

/-- In a left module over the Koszul category `ε x · y = ε (x · y)`. -/
theorem leftModule_μ_act_eps (c : ℚ) (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG c)) (p : ℤ)
    (x y : M.obj KoszulDG.star) (hp : x ∈ M.deg KoszulDG.star p) :
    M.μ KoszulDG.star KoszulDG.star
        (M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) x ⊗ₜ y) =
      M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
        (M.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y)) := by
  have h := M.μ_act (a := KoszulDG.star) (b := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) y hp
    (id_mem (KoszulDG.star : KoszulDG c))
  rw [M.act_id, mul_zero, Int.negOnePow_zero, one_smul] at h
  exact h.trans (congrArg (fun f : (KoszulDG.star : KoszulDG c) ⟶ KoszulDG.star =>
    M.act f (M.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y))) (KoszulDG.mul_one ((0 : ℚ), (1 : ℚ))))

/-- In a right module over the Koszul category `x · ε y = ε (x · y)`. -/
theorem rightModule_μ_act_eps (c : ℚ) (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG c)) (q : ℤ)
    (x y : P.obj KoszulDG.star) (hq : y ∈ P.deg KoszulDG.star q) :
    P.μ KoszulDG.star KoszulDG.star
        (x ⊗ₜ P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) y) =
      P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
        (P.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y)) := by
  have h := P.μ_act (a' := KoszulDG.star) (b' := KoszulDG.star) ((0 : ℚ), (1 : ℚ)) x
    (id_mem (KoszulDG.star : KoszulDG c)) hq
  rw [P.act_id, zero_mul, Int.negOnePow_zero, one_smul] at h
  exact h.trans (congrArg (fun f : (KoszulDG.star : KoszulDG c) ⟶ KoszulDG.star =>
    P.act f (P.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y))) (KoszulDG.one_mul ((0 : ℚ), (1 : ℚ))))

/-- In a left module over the Koszul category the product is associative. -/
theorem leftModule_μ_assoc (c : ℚ) (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG c))
    (x y z : M.obj KoszulDG.star) :
    M.μ KoszulDG.star KoszulDG.star (M.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y) ⊗ₜ z) =
      M.μ KoszulDG.star KoszulDG.star (x ⊗ₜ M.μ KoszulDG.star KoszulDG.star (y ⊗ₜ z)) :=
  (M.act_id _).symm.trans (M.μ_assoc x y z)

/-- In a right module over the Koszul category the product is associative. -/
theorem rightModule_μ_assoc (c : ℚ) (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG c))
    (x y z : P.obj KoszulDG.star) :
    P.μ KoszulDG.star KoszulDG.star (P.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y) ⊗ₜ z) =
      P.μ KoszulDG.star KoszulDG.star (x ⊗ₜ P.μ KoszulDG.star KoszulDG.star (y ⊗ₜ z)) :=
  (P.μ_assoc x y z).symm.trans (P.act_id _)

end Laws

section Bimodules

/-! ### Laws of bimodules

Bimodules over two Koszul categories: the two actions of `ε` commute, and the pairing is an
associative and graded commutative product, in which the product of two cycles is a cycle and both
actions of `ε` can be moved out. -/

variable {c c' : ℚ} (M : Bimodule.{0, 0, 0, 0, 0, 0} ℚ (KoszulDG c) (KoszulDG c'))

/-- The product of two cycles is a cycle. -/
theorem bimodule_d_μ_eq_zero (p : ℤ) (x y : M.obj (KoszulDG.star, KoszulDG.star))
    (hp : x ∈ M.deg (KoszulDG.star, KoszulDG.star) p) (hx : M.d _ x = 0) (hy : M.d _ y = 0) :
    M.d _ (M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star (x ⊗ₜ y)) = 0 :=
  (M.d_μ y hp).trans (by
    rw [hx, hy, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero])

/-- The product is associative. -/
theorem bimodule_μ_assoc (x y z : M.obj (KoszulDG.star, KoszulDG.star)) :
    M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star
        (M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star (x ⊗ₜ y) ⊗ₜ z) =
      M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star
        (x ⊗ₜ M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star (y ⊗ₜ z)) :=
  (M.lact_id _).symm.trans ((M.μ_assoc x y z).trans (M.ract_id _))

/-- The product is graded commutative: `x · y = (-1) ^ (p q) y · x`. -/
theorem bimodule_μ_comm (p q : ℤ) (x y : M.obj (KoszulDG.star, KoszulDG.star))
    (hp : x ∈ M.deg (KoszulDG.star, KoszulDG.star) p)
    (hq : y ∈ M.deg (KoszulDG.star, KoszulDG.star) q) :
    M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star (x ⊗ₜ y) =
      (p * q).negOnePow • M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star (y ⊗ₜ x) :=
  (M.lact_id _).symm.trans ((M.μ_braiding hp hq).trans (congrArg _ (M.ract_id _)))

/-- The Koszul algebra of `c` as a bimodule over the Koszul categories of `c` and of `0`: the left
action is the product, and the right action is through the augmentation `ε ↦ 0`. -/
def koszulAugBimodule (c : ℚ) :
    Bimodule.{0, 0, 0, 0, 0, 0} ℚ (KoszulDG c) (KoszulDG (0 : ℚ)) where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := KoszulDG.deg ℚ
  decomposition _ := KoszulDG.decomposition ℚ
  d _ := KoszulDG.diff c
  d_mem h := KoszulDG.diff_mem c h
  d_d m := KoszulDG.diff_diff c m
  lact {_ _ _} := (Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG c) .star .star).flip
  ract {_ _ _} := (LinearMap.lsmul ℚ (ℚ × ℚ)).comp (LinearMap.fst ℚ ℚ ℚ)
  lact_mem hf hm := KoszulDG.mul_mem hm hf
  ract_mem {_ _ _ p q f m} hf hm := by
    change f.1 • m ∈ KoszulDG.deg ℚ (p + q)
    by_cases hp : p = 0
    · rw [hp, zero_add]
      exact Submodule.smul_mem _ _ hm
    · rw [(KoszulDG.mem_deg.1 hf).1 hp, zero_smul]
      exact Submodule.zero_mem _
  d_lact m hf := KoszulDG.leibniz_right c m hf
  d_ract {_ _ _ q} f m _ := by
    change KoszulDG.diff c (f.1 • m) = f.1 • KoszulDG.diff c m + q.negOnePow • ((0 : ℚ) * f.2) • m
    rw [zero_mul, zero_smul, smul_zero, add_zero, map_smul]
  lact_id m := KoszulDG.mul_one m
  ract_id m := one_smul ℚ m
  lact_comp f g m := (KoszulDG.mul_assoc m f g).symm
  ract_comp f g m := by
    change (f.1 * g.1) • m = f.1 • g.1 • m
    rw [mul_smul]
  lact_ract f g m := (KoszulDG.smul_mul g.1 m f).symm
  μ _ _ _ _ := TensorProduct.lift (Linear.comp (S := ℚ) (KoszulDG.star : KoszulDG c) .star .star)
  μ_mem hm hm' := KoszulDG.mul_mem hm hm'
  d_μ m' hm := KoszulDG.leibniz_left c m' hm
  μ_lact f := fun m' hm hg => KoszulDG.interchange m' f hm hg
  μ_ract {_ _ _ _ _ _ p q f} g m {m'} hf _ := by
    change KoszulDG.mul (f.1 • m) (g.1 • m') = (p * q).negOnePow • (f.1 * g.1) • KoszulDG.mul m m'
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, one_smul, KoszulDG.smul_mul, KoszulDG.mul_smul,
        smul_smul]
    · rw [(KoszulDG.mem_deg.1 hf).1 hp, zero_smul, zero_mul, zero_smul, smul_zero]
      exact Prod.ext (by simp [KoszulDG.mul]) (by simp [KoszulDG.mul])
  μ_assoc m m' m'' := (KoszulDG.mul_one _).trans
    ((KoszulDG.mul_assoc m m' m'').trans (one_smul ℚ _).symm)
  μ_braiding {_ _ _ _ p q m m'} hm hm' := by
    have h := KoszulDG.comm_sign hm hm'
    rw [KoszulDG.one_mul] at h
    exact h.trans (congrArg _ (one_smul ℚ _).symm)

end Bimodules

section Forms

/-! ### Closedness of the components

In the Koszul categories every morphism of degree zero is closed. In the category of polynomial
forms on the line the function `x` has degree zero and is not closed. -/

open Polynomial

/-- The identity functor of the category of polynomial forms, with zero structure maps. -/
noncomputable def formsZero : DGSymmetricMonoidalFunctor ℚ (DeRhamDG ℚ) (DeRhamDG ℚ) where
  __ := 𝟭 (DeRhamDG ℚ)
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := 0
  μ_mem _ _ := ⟨zero_mem _, map_zero _⟩
  μ_natural _ _ := Limits.comp_zero.trans Limits.zero_comp.symm
  associativity _ _ _ := by simp only [Limits.zero_comp, Limits.comp_zero]
  symmetry _ _ := Limits.comp_zero.trans Limits.zero_comp.symm

/-- A function commutes with every form, as the components of a transformation of the identity
functor must. -/
theorem function_comm (f : ℚ[X]) {a b : DeRhamDG ℚ} (φ : a ⟶ b) :
    φ ≫ (show b ⟶ b from (f, 0)) = (show a ⟶ a from (f, 0)) ≫ φ := by
  show DeRhamDG.mul φ (f, 0) = DeRhamDG.mul (f, 0) φ
  exact Prod.ext (mul_comm _ _) (by simp only [DeRhamDG.mul]; ring)

/-- The transformations from the identity functor with zero structure maps to itself are the
constant functions. -/
theorem natTrans_formsZero_iff (f : ℚ[X] × ℚ[X]) :
    (∃ φ : DGSymmetricMonoidalNatTrans formsZero formsZero, φ.app DeRhamDG.star = f) ↔
      ∃ c : ℚ, f = (C c, 0) := by
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨h, h'⟩ := (DeRhamDG.closedDegZero_iff _).1 (φ.app_mem DeRhamDG.star)
    exact ⟨_, Prod.ext (eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h)) h'⟩
  · rintro ⟨c, rfl⟩
    exact ⟨{  app := fun _ => ((C c, 0) : ℚ[X] × ℚ[X])
              app_mem := fun _ => (DeRhamDG.closedDegZero_iff _).2 ⟨derivative_C, rfl⟩
              naturality := fun φ => function_comm (C c) φ
              app_μ := fun _ _ => Limits.zero_comp.trans Limits.comp_zero.symm }, rfl⟩

/-- The function `x` on the line has degree zero. -/
theorem forms_X_mem : ((X, 0) : ℚ[X] × ℚ[X]) ∈ homDeg (DeRhamDG.star : DeRhamDG ℚ) .star 0 :=
  DeRhamDG.function_mem_deg X

/-- The function `x` on the line has degree zero, commutes with every form and with the zero
structure maps: that it is not closed alone keeps it from being a transformation. -/
theorem not_natTrans_formsZero_X :
    ¬ ∃ φ : DGSymmetricMonoidalNatTrans formsZero formsZero,
      φ.app DeRhamDG.star = ((X, 0) : ℚ[X] × ℚ[X]) := fun h => by
  obtain ⟨c, hc⟩ := (natTrans_formsZero_iff _).1 h
  exact X_ne_C c (congrArg (fun f : ℚ[X] × ℚ[X] => f.1) hc)

end Forms

section Exterior

/-! ### The exterior algebra on two generators

In the modules above the product of two elements of positive degree is zero. The exterior algebra
on `ε` and a second generator `η` of degree one is a left module of the Koszul category of `0` in
which `ε η` is not zero, so that the sign in the naturality of the pairing can be seen. -/

/-- The product of the exterior algebra on two generators `ε` and `η` of degree one, whose element
`a + b ε + b' η + e εη` is written `(a, (b, b'), e)`. -/
def extMul : (ℚ × (ℚ × ℚ) × ℚ) →ₗ[ℚ] (ℚ × (ℚ × ℚ) × ℚ) →ₗ[ℚ] (ℚ × (ℚ × ℚ) × ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y => (x.1 * y.1, x.1 • y.2.1 + y.1 • x.2.1,
      x.1 * y.2.2 + x.2.2 * y.1 + (x.2.1.1 * y.2.1.2 - x.2.1.2 * y.2.1.1)))
    (fun x x' y => by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun r x y => by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun x y y' => by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun r x y => by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

theorem extMul_apply (x y : ℚ × (ℚ × ℚ) × ℚ) :
    extMul x y = (x.1 * y.1, x.1 • y.2.1 + y.1 • x.2.1,
      x.1 * y.2.2 + x.2.2 * y.1 + (x.2.1.1 * y.2.1.2 - x.2.1.2 * y.2.1.1)) := rfl

theorem extMul_assoc (x y z : ℚ × (ℚ × ℚ) × ℚ) :
    extMul (extMul x y) z = extMul x (extMul y z) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [extMul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

theorem kdeg_cases {n : ℤ} {x : ℚ × (ℚ × ℚ) × ℚ} (h : x ∈ kdeg n) :
    (n = 0 ∧ x.2 = 0) ∨ (n = 1 ∧ x.1 = 0 ∧ x.2.2 = 0) ∨ (n = 2 ∧ x.1 = 0 ∧ x.2.1 = 0) ∨ x = 0 := by
  obtain ⟨h0, h1, h2⟩ := mem_kdeg.1 h
  by_cases e0 : n = 0
  · exact .inl ⟨e0, Prod.ext (h1 (by omega)) (h2 (by omega))⟩
  · by_cases e1 : n = 1
    · exact .inr (.inl ⟨e1, h0 e0, h2 (by omega)⟩)
    · by_cases e2 : n = 2
      · exact .inr (.inr (.inl ⟨e2, h0 e0, h1 e1⟩))
      · exact .inr (.inr (.inr (Prod.ext (h0 e0) (Prod.ext (h1 e1) (h2 e2)))))

theorem extMul_mem {p q : ℤ} {x y : ℚ × (ℚ × ℚ) × ℚ} (hx : x ∈ kdeg p) (hy : y ∈ kdeg q) :
    extMul x y ∈ kdeg (p + q) := by
  rcases kdeg_cases hx with ⟨rfl, hx⟩ | ⟨rfl, hx, hx'⟩ | ⟨rfl, hx, hx'⟩ | rfl <;>
  rcases kdeg_cases hy with ⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ | rfl <;>
    refine mem_kdeg.2 ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp_all [extMul_apply]

theorem extMul_comm {p q : ℤ} {x y : ℚ × (ℚ × ℚ) × ℚ} (hx : x ∈ kdeg p) (hy : y ∈ kdeg q) :
    extMul x y = (p * q).negOnePow • extMul y x := by
  rcases kdeg_cases hx with ⟨rfl, hx⟩ | ⟨rfl, hx, hx'⟩ | ⟨rfl, hx, hx'⟩ | rfl <;>
  rcases kdeg_cases hy with ⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩ | ⟨rfl, hy, hy'⟩ | rfl <;>
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp_all [extMul_apply] <;> ring

theorem extMul_one (x : ℚ × (ℚ × ℚ) × ℚ) : extMul (1, (0, 0), 0) x = x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [extMul_apply]

/-- The morphism `a + b ε` of the Koszul category as an element of the exterior algebra on `ε` and
`η`. -/
def extOfKoszul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × (ℚ × ℚ) × ℚ) :=
  LinearMap.prodMap LinearMap.id (LinearMap.inl ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.inl ℚ ℚ ℚ)

theorem extOfKoszul_mem {p : ℤ} {f : ℚ × ℚ} (hf : f ∈ KoszulDG.deg ℚ p) :
    extOfKoszul f ∈ kdeg p :=
  mem_kdeg.2 ⟨(KoszulDG.mem_deg.1 hf).1, fun h => Prod.ext ((KoszulDG.mem_deg.1 hf).2 h) rfl,
    fun _ => rfl⟩

theorem extOfKoszul_mul (f g : ℚ × ℚ) :
    extOfKoszul (KoszulDG.mul f g) = extMul (extOfKoszul g) (extOfKoszul f) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [extOfKoszul, extMul_apply, KoszulDG.mul] <;> ring

/-- The exterior algebra on `ε` and `η`, with zero differential, as a left module of the Koszul
category of `0`: morphisms `a + b ε` act by multiplication from the left, and the pairing is the
product. -/
def exteriorLeft : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG (0 : ℚ)) where
  obj _ := ModuleCat.of ℚ (ℚ × (ℚ × ℚ) × ℚ)
  deg _ := kdeg
  decomposition _ := kdecomp
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {_ _} := extMul ∘ₗ extOfKoszul
  act_mem {_ _ p q _ _} hf hm := add_comm q p ▸ extMul_mem (extOfKoszul_mem hf) hm
  d_act {_ _ p f} m _ := by
    have h : ChainDGCategory.d (KoszulDG.star : KoszulDG (0 : ℚ)) .star f = 0 :=
      Prod.ext (zero_mul f.2) rfl
    change (0 : ℚ × (ℚ × ℚ) × ℚ) = extMul (extOfKoszul _) m + p.negOnePow • extMul (extOfKoszul f) 0
    rw [show ChainDGCategory.d _ _ f = ((0 : ℚ × ℚ)) from h, map_zero, map_zero,
      LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  act_id m := by
    exact extMul_one m
  act_comp f g m := by
    change extMul (extOfKoszul (KoszulDG.mul f g)) m =
      extMul (extOfKoszul g) (extMul (extOfKoszul f) m)
    rw [extOfKoszul_mul, extMul_assoc]
  μ _ _ := TensorProduct.lift extMul
  μ_mem hm hm' := extMul_mem hm hm'
  d_μ {_ _ p m} m' _ := by
    change (0 : ℚ × (ℚ × ℚ) × ℚ) = extMul 0 m' + p.negOnePow • extMul m 0
    rw [map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  μ_act {_ _ _ _ p q} f {g m} m' hm hg := by
    change extMul (extMul (extOfKoszul f) m) (extMul (extOfKoszul g) m') =
      (p * q).negOnePow • extMul (extOfKoszul (KoszulDG.mul f g)) (extMul m m')
    rw [KoszulDG.mul_comm, extOfKoszul_mul, extMul_assoc, ← extMul_assoc m,
      extMul_comm hm (extOfKoszul_mem hg), extMul_assoc (extOfKoszul f), ← extMul_assoc _ m]
    simp only [linearMap_units_smul, LinearMap.smul_apply]
  μ_assoc m m' m'' := by
    change extMul (1, (0, 0), 0) (extMul (extMul m m') m'') = extMul m (extMul m' m'')
    rw [extMul_one, extMul_assoc]
  μ_braiding {_ _ p q m m'} hm hm' := by
    change extMul (1, (0, 0), 0) (extMul m m') = (p * q).negOnePow • extMul m' m
    rw [extMul_one, extMul_comm hm hm']

/-- Over the Koszul category of `0` there is a left module in which `ε` does not kill the product
of an element of degree one with one of degree zero: the exterior algebra on `ε` and `η`, with
`ε (η · 1) = εη`. Without the sign in the naturality of the pairing there would be none. -/
theorem exists_leftModule_act_eps_μ_ne_zero :
    ∃ (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG (0 : ℚ))) (x y : M.obj KoszulDG.star),
      x ∈ M.deg KoszulDG.star 1 ∧ y ∈ M.deg KoszulDG.star 0 ∧
        M.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
          (M.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y)) ≠ 0 := by
  refine ⟨exteriorLeft, ((0 : ℚ), ((0 : ℚ), (1 : ℚ)), (0 : ℚ)),
    ((1 : ℚ), ((0 : ℚ), (0 : ℚ)), (0 : ℚ)),
    mem_kdeg.2 ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩,
    mem_kdeg.2 ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  have e := congrArg (fun p : ℚ × (ℚ × ℚ) × ℚ => p.2.2) h
  change (0 : ℚ) * _ + 0 * _ + (1 * (0 * 0 + 1 * 1) - 0 * _) = 0 at e
  norm_num at e

end Exterior

section Signs

/-! ### Signs of the pairing

Each sign in the laws of the pairing is seen by an example in which it could not be left out. -/

theorem extMul_mul_one (x : ℚ × (ℚ × ℚ) × ℚ) : extMul x (1, (0, 0), 0) = x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [extMul_apply]

/-- The exterior algebra on `ε` and `η`, with zero differential, as a right module of the Koszul
category of `0`: morphisms `a + b ε` act by multiplication from the right, and the pairing is the
product. -/
def exteriorRight : RightModule.{0, 0, 0, 0} ℚ (KoszulDG (0 : ℚ)) where
  obj _ := ModuleCat.of ℚ (ℚ × (ℚ × ℚ) × ℚ)
  deg _ := kdeg
  decomposition _ := kdecomp
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {_ _} := extMul.flip ∘ₗ extOfKoszul
  act_mem {_ _ p q _ _} hf hm := add_comm q p ▸ extMul_mem hm (extOfKoszul_mem hf)
  d_act {_ _ q} f m _ := by
    have h : ChainDGCategory.d (KoszulDG.star : KoszulDG (0 : ℚ)) .star f = 0 :=
      Prod.ext (zero_mul f.2) rfl
    change (0 : ℚ × (ℚ × ℚ) × ℚ) = extMul 0 (extOfKoszul f) + q.negOnePow • extMul m (extOfKoszul _)
    rw [show ChainDGCategory.d _ _ f = ((0 : ℚ × ℚ)) from h, map_zero, map_zero,
      LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  act_id m := by
    change extMul m (1, (0, 0), 0) = m
    exact extMul_mul_one m
  act_comp f g m := by
    change extMul m (extOfKoszul (KoszulDG.mul f g)) =
      extMul (extMul m (extOfKoszul g)) (extOfKoszul f)
    rw [extOfKoszul_mul, extMul_assoc]
  μ _ _ := TensorProduct.lift extMul
  μ_mem hm hm' := extMul_mem hm hm'
  d_μ {_ _ p m} m' _ := by
    change (0 : ℚ × (ℚ × ℚ) × ℚ) = extMul 0 m' + p.negOnePow • extMul m 0
    rw [map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  μ_act {_ _ _ _ p q f} g m {m'} hf hm' := by
    change extMul (extMul m (extOfKoszul f)) (extMul m' (extOfKoszul g)) =
      (p * q).negOnePow • extMul (extMul m m') (extOfKoszul (KoszulDG.mul f g))
    rw [KoszulDG.mul_comm, extOfKoszul_mul, extMul_assoc, ← extMul_assoc _ m',
      extMul_comm (extOfKoszul_mem hf) hm', extMul_assoc m, ← extMul_assoc m']
    simp only [linearMap_units_smul, LinearMap.smul_apply]
  μ_assoc m m' m'' := by
    change extMul (extMul m (extMul m' m'')) (1, (0, 0), 0) = extMul (extMul m m') m''
    rw [extMul_mul_one, extMul_assoc]
  μ_braiding {_ _ p q m m'} hm hm' := by
    change extMul (extMul m' m) (1, (0, 0), 0) = (p * q).negOnePow • extMul m m'
    rw [extMul_mul_one, extMul_comm hm' hm, mul_comm]

/-- Over the Koszul category of `0` there is a right module in which `ε` does not kill the product
of an element of degree zero with one of degree one: the exterior algebra on `ε` and `η`, with
`(1 · η) ε = -εη`. Without the sign in the naturality of the pairing there would be none. -/
theorem exists_rightModule_act_eps_μ_ne_zero :
    ∃ (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG (0 : ℚ))) (x y : P.obj KoszulDG.star),
      x ∈ P.deg KoszulDG.star 0 ∧ y ∈ P.deg KoszulDG.star 1 ∧
        P.act (a := KoszulDG.star) (a' := KoszulDG.star) ((0 : ℚ), (1 : ℚ))
          (P.μ KoszulDG.star KoszulDG.star (x ⊗ₜ y)) ≠ 0 := by
  refine ⟨exteriorRight, ((1 : ℚ), ((0 : ℚ), (0 : ℚ)), (0 : ℚ)),
    ((0 : ℚ), ((0 : ℚ), (1 : ℚ)), (0 : ℚ)),
    mem_kdeg.2 ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩,
    mem_kdeg.2 ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩, fun h => ?_⟩
  have e := congrArg (fun p : ℚ × (ℚ × ℚ) × ℚ => p.2.2) h
  change extMul (extMul ((1 : ℚ), ((0 : ℚ), (0 : ℚ)), (0 : ℚ)) ((0 : ℚ), ((0 : ℚ), (1 : ℚ)), (0 : ℚ)))
    ((0 : ℚ), ((1 : ℚ), (0 : ℚ)), (0 : ℚ)) |>.2.2 = 0 at e
  norm_num [extMul_apply] at e

/-- In the regular left module of the Koszul category of `1` the boundaries `dε = 1` have a product
that is not zero. Without the sign in the Leibniz rule of the pairing, `0 = d (d (x · y))` would be
`2 (dx · dy)`. -/
theorem exists_leftModule_μ_d_d_ne_zero :
    ∃ (M : LeftModule.{0, 0, 0, 0} ℚ (KoszulDG (1 : ℚ))) (x y : M.obj KoszulDG.star),
      x ∈ M.deg KoszulDG.star 1 ∧ M.μ KoszulDG.star KoszulDG.star
        (M.d KoszulDG.star x ⊗ₜ M.d KoszulDG.star y) ≠ 0 := by
  refine ⟨koszulLeft 1 1, ((0 : ℚ), (1 : ℚ)), ((0 : ℚ), (1 : ℚ)), KoszulDG.eps_mem_deg (1 : ℚ),
    fun h => ?_⟩
  have e := congrArg (fun p : ℚ × ℚ => p.1) h
  change (1 : ℚ) * ((1 * 1) * (1 * 1)) = 0 at e
  norm_num at e

/-- In the regular right module of the Koszul category of `1` the boundaries `dε = 1` have a product
that is not zero, which shows the sign in the Leibniz rule of the pairing. -/
theorem exists_rightModule_μ_d_d_ne_zero :
    ∃ (P : RightModule.{0, 0, 0, 0} ℚ (KoszulDG (1 : ℚ))) (x y : P.obj KoszulDG.star),
      x ∈ P.deg KoszulDG.star 1 ∧ P.μ KoszulDG.star KoszulDG.star
        (P.d KoszulDG.star x ⊗ₜ P.d KoszulDG.star y) ≠ 0 := by
  refine ⟨koszulRight 1 1, ((0 : ℚ), (1 : ℚ)), ((0 : ℚ), (1 : ℚ)), KoszulDG.eps_mem_deg (1 : ℚ),
    fun h => ?_⟩
  have e := congrArg (fun p : ℚ × ℚ => p.1) h
  change (1 : ℚ) * ((1 * 1) * (1 * 1)) = 0 at e
  norm_num at e

end Signs

section BimoduleDegrees

/-! ### Degrees and composites in bimodules

Bimodules over two Koszul categories: either action of `ε` raises the degree by one and has square
zero, and the degree of a product is the sum of the degrees. -/

variable {c c' : ℚ} (M : Bimodule.{0, 0, 0, 0, 0, 0} ℚ (KoszulDG c) (KoszulDG c'))

/-- The degree of a product is the sum of the degrees: if the part of degree `p + q` is zero, then
so are the products of elements of degrees `p` and `q`. -/
theorem bimodule_μ_eq_zero_of_top (p q : ℤ)
    (hpq : M.deg (KoszulDG.star, KoszulDG.star) (p + q) = ⊥)
    (x y : M.obj (KoszulDG.star, KoszulDG.star)) (hx : x ∈ M.deg (KoszulDG.star, KoszulDG.star) p)
    (hy : y ∈ M.deg (KoszulDG.star, KoszulDG.star) q) :
    M.μ KoszulDG.star KoszulDG.star KoszulDG.star KoszulDG.star (x ⊗ₜ y) = 0 :=
  (Submodule.mem_bot ℚ).1 (hpq ▸ M.μ_mem hx hy)

end BimoduleDegrees

section VectorSpaces

/-! ### Vector spaces

The category of rational vector spaces, with all morphisms in degree zero, acts on itself from the
left by evaluation and from the right by duality. A map with a section acts surjectively on every
left module and injectively on every right module. -/

section Grading

variable (V : Type u) [AddCommGroup V] [Module ℚ V]

/-- The grading of a vector space with everything in degree zero. -/
def zeroDeg (n : ℤ) : Submodule ℚ V := if n = 0 then ⊤ else ⊥

variable {V}

theorem mem_zeroDeg {n : ℤ} {v : V} : v ∈ zeroDeg V n ↔ (n ≠ 0 → v = 0) := by
  by_cases h : n = 0 <;> simp [zeroDeg, h]

/-- Every vector has degree zero. -/
theorem mem_zeroDeg_zero (v : V) : v ∈ zeroDeg V 0 := mem_zeroDeg.2 fun h => absurd rfl h

variable (V) in
/-- A vector space is the direct sum of its parts, all but one of which vanish. -/
@[instance_reducible]
def zeroDecomp : DirectSum.Decomposition (zeroDeg V) :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun n => ↥(zeroDeg V n)) 0).comp
      (LinearMap.codRestrict (zeroDeg V 0) LinearMap.id mem_zeroDeg_zero).toAddMonoidHom)
    (AddMonoidHom.ext fun v => by simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      by_cases hi : i = 0
      · subst hi
        simp
        rfl
      · obtain rfl := mem_zeroDeg.1 hy hi
        simp
        exact (map_zero (DirectSum.of (fun n => ↥(zeroDeg V n)) i)).symm)

end Grading

/-- The dg category of rational vector spaces. -/
abbrev Vect : Type 1 := DegreeZeroDG ℚ (ModuleCat.{0} ℚ)

/-- The vector space that is an object of the category. -/
abbrev Vect.space (V : Vect) : ModuleCat.{0} ℚ := V

/-- The linear map that is a morphism of the category. -/
def Vect.map (V W : Vect) : (V ⟶ W) →ₗ[ℚ] V.space →ₗ[ℚ] W.space :=
  (ModuleCat.homLinearEquiv (S := ℚ) (M := V.space) (N := W.space)).toLinearMap

theorem Vect.map_mem {V W : Vect} {p q r : ℤ} (hr : p + q = r) {φ : V ⟶ W} {v : V.space}
    (hφ : φ ∈ homDeg V W p) (hv : v ∈ zeroDeg V.space q) : Vect.map V W φ v ∈ zeroDeg W.space r := by
  refine mem_zeroDeg.2 fun h => ?_
  by_cases hp : p = 0
  · rw [mem_zeroDeg.1 hv (by omega), map_zero]
  · rw [show φ = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hφ hp, map_zero, LinearMap.zero_apply]

/-- The sign of an exchange with a vector of degree `p` does nothing to what is linear in it. -/
theorem zeroDeg_sign {V : Type u} [AddCommGroup V] [Module ℚ V] {M : Type v} [AddCommGroup M]
    [Module ℚ M] (F : V →ₗ[ℚ] M) {p : ℤ} (q : ℤ) {x : V} (hx : x ∈ zeroDeg V p) :
    (p * q).negOnePow • F x = F x := by
  by_cases hp : p = 0
  · rw [hp, zero_mul, Int.negOnePow_zero, one_smul]
  · rw [mem_zeroDeg.1 hx hp, map_zero, smul_zero]

/-- Vector spaces acting on themselves: the left module that sends a vector space to itself, with
the action `φ v = φ(v)` and the pairing `v ⊗ w`. -/
def vectLeft : LeftModule.{0, 0, 1, 0} ℚ Vect where
  obj V := V.space
  deg V := zeroDeg V.space
  decomposition V := zeroDecomp V.space
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {V W} := Vect.map V W
  act_mem hφ hv := Vect.map_mem (add_comm _ _) hφ hv
  d_act {V W p f} m _ := by
    change (0 : W.space) = Vect.map V W 0 m + p.negOnePow • Vect.map V W f 0
    rw [map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  act_id m := rfl
  act_comp f g m := rfl
  μ V W := LinearMap.id
  μ_mem {V W p q x y} hx hy := by
    refine mem_zeroDeg.2 fun h => ?_
    by_cases hp : p = 0
    · rw [mem_zeroDeg.1 hy (by omega), TensorProduct.tmul_zero, map_zero]
    · rw [mem_zeroDeg.1 hx hp, TensorProduct.zero_tmul, map_zero]
  d_μ {V W p x} y hm := by
    change (0 : V.space ⊗[ℚ] W.space) = (0 : V.space) ⊗ₜ y + p.negOnePow • (x ⊗ₜ (0 : W.space))
    rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero]
  μ_act {V V' W W' p q} f {g m} m' hm hg :=
    (zeroDeg_sign ((TensorProduct.mk ℚ V'.space W'.space).flip (Vect.map W W' g m') ∘ₗ
      Vect.map V V' f) q hm).symm
  μ_assoc m m' m'' := rfl
  μ_braiding {V W p q m m'} hm hm' :=
    (zeroDeg_sign (TensorProduct.mk ℚ W.space V.space m') q hm).symm

/-- The duality of vector spaces: the right module that sends a vector space to its dual, with the
action `f φ = f ∘ φ` and the pairing `(f ⊗ g) (v ⊗ w) = f v * g w`. -/
def vectRight : RightModule.{0, 0, 1, 0} ℚ Vect where
  obj V := ModuleCat.of ℚ (Module.Dual ℚ V.space)
  deg V := zeroDeg (Module.Dual ℚ V.space)
  decomposition V := zeroDecomp (Module.Dual ℚ V.space)
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {V W} := Module.Dual.transpose ∘ₗ Vect.map V W
  act_mem {V W p q φ f} hφ hf := by
    refine mem_zeroDeg.2 fun h => ?_
    by_cases hp : p = 0
    · rw [mem_zeroDeg.1 hf (by omega), map_zero]
    · rw [show φ = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hφ hp, map_zero, LinearMap.zero_apply]
  d_act {V W q} φ f _ := by
    change (0 : Module.Dual ℚ V.space) = Module.Dual.transpose (Vect.map V W φ) 0 +
      q.negOnePow • Module.Dual.transpose (Vect.map V W 0) f
    rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  act_id m := rfl
  act_comp f g m := rfl
  μ V W := TensorProduct.dualDistrib ℚ V.space W.space
  μ_mem {V W p q x y} hx hy := by
    refine mem_zeroDeg.2 fun h => ?_
    by_cases hp : p = 0
    · rw [mem_zeroDeg.1 hy (by omega), TensorProduct.tmul_zero, map_zero]
    · rw [mem_zeroDeg.1 hx hp, TensorProduct.zero_tmul, map_zero]
  d_μ {V W p x} y hm := by
    change (0 : Module.Dual ℚ (V.space ⊗[ℚ] W.space)) =
      TensorProduct.dualDistrib ℚ V.space W.space (0 ⊗ₜ y) +
        p.negOnePow • TensorProduct.dualDistrib ℚ V.space W.space (x ⊗ₜ 0)
    rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
  μ_act {V V' W W' p q φ} ψ x {y} _ hy := by
    rw [mul_comm p]
    refine Eq.trans ?_ (zeroDeg_sign (Module.Dual.transpose (Vect.map _ _ (tensorHom φ ψ)) ∘ₗ
      TensorProduct.dualDistrib ℚ V'.space W'.space ∘ₗ TensorProduct.mk ℚ _ _ x) p hy).symm
    exact TensorProduct.ext' (M := V.space) (N := W.space) fun v w => rfl
  μ_assoc {U V W} x y z := TensorProduct.ext_threefold (M := U.space) (N := V.space) (P := W.space)
    fun u v w => (mul_assoc (x u) (y v) (z w)).symm
  μ_braiding {V W p q x y} hx _ :=
    (TensorProduct.ext' (M := V.space) (N := W.space) fun v w => mul_comm (y w) (x v)).trans
      (zeroDeg_sign ((TensorProduct.dualDistrib ℚ V.space W.space) ∘ₗ
        (TensorProduct.mk ℚ _ _).flip y) q hx).symm

/-- The values of the left module `vectLeft`: a linear map is applied to a vector, and the pairing
of two vectors is their tensor product. -/
theorem vectLeft_apply {V W : Vect} (φ : V ⟶ W) (v : V.space) (w : W.space) :
    vectLeft.act φ v = Vect.map V W φ v ∧ vectLeft.μ V W (v ⊗ₜ w) = v ⊗ₜ[ℚ] w :=
  ⟨rfl, rfl⟩

/-- The values of the right module `vectRight`: a functional is composed with a linear map, and the
pairing of two functionals is the product of their values. -/
theorem vectRight_apply {V W : Vect} (φ : V ⟶ W) (f : Module.Dual ℚ V.space)
    (g : Module.Dual ℚ W.space) (v : V.space) (w : W.space) :
    (show Module.Dual ℚ V.space from vectRight.act φ g) v = g (Vect.map V W φ v) ∧
      (show Module.Dual ℚ (V.space ⊗[ℚ] W.space) from vectRight.μ V W (f ⊗ₜ g)) (v ⊗ₜ w) =
        f v * g w :=
  ⟨rfl, rfl⟩

/-- Vector spaces as a bimodule over themselves: at `(V, W)` the linear maps from `W` to `V`, which
are composed with linear maps at either end. -/
theorem vectBimodule_apply {U V W X : Vect} (φ : V ⟶ X) (ψ : U ⟶ W) (f : W ⟶ V) (u : U.space)
    (w : W.space) :
    Vect.map W X ((Bimodule.diagonal ℚ Vect).lact (b := W) φ f) w =
        Vect.map V X φ (Vect.map W V f w) ∧
      Vect.map U V ((Bimodule.diagonal ℚ Vect).ract (a := V) ψ f) u =
        Vect.map W V f (Vect.map U W ψ u) :=
  ⟨rfl, rfl⟩

/-- A linear map with a section acts surjectively on every left module. -/
theorem leftModule_act_surjective {V W : DegreeZeroDG ℚ (ModuleCat.{0} ℚ)} (φ : V ⟶ W) (σ : W ⟶ V)
    (h : σ ≫ φ = 𝟙 W) (M : LeftModule.{0, 0, 1, 0} ℚ (DegreeZeroDG ℚ (ModuleCat.{0} ℚ))) :
    Function.Surjective (M.act φ) := fun x =>
  ⟨M.act σ x, by rw [← M.act_comp, h, M.act_id]⟩

/-- A linear map with a section acts injectively on every right module. -/
theorem rightModule_act_injective {V W : DegreeZeroDG ℚ (ModuleCat.{0} ℚ)} (φ : V ⟶ W) (σ : W ⟶ V)
    (h : σ ≫ φ = 𝟙 W) (P : RightModule.{0, 0, 1, 0} ℚ (DegreeZeroDG ℚ (ModuleCat.{0} ℚ))) :
    Function.Injective (P.act φ) := fun x y e => by
  rw [← P.act_id x, ← P.act_id y, ← h, P.act_comp, P.act_comp, e]

end VectorSpaces

end CategoryTheory.DGSMModuleSanity
