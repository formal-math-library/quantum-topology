/-
Morphisms out of an object that can be filled in.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Basic
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.CategoryTheory.Twisted.Units
import Canon.Lemmas.StatementNotions.OpenModuli.HomologyInverse

/-!
# Morphisms out of a resolution

Let `A : r ⟶ c` be a closed morphism of a differential graded symmetric monoidal category, such that
morphisms out of `r` do not distinguish `r` from `c`.  If `c` can be filled in, and if it can be
doubled so that filling in one copy undoes this, then morphisms out of `c` are the same as morphisms
out of `r` as soon as this holds after some opening of the other copy.

## Main definitions

* `CategoryTheory.ChainDGCategory.fill`: a morphism to the unit fills in an object beside another.

## Main results

* `CategoryTheory.ChainDGCategory.isHomologyIso_leftComp_resolution`
-/

universe w v u

namespace CategoryTheory.ChainDGCategory

open DGSymmetricMonoidalCategory ChainFactorization StatementNotions.OpenModuli

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

section Closed

variable {X Y Z : C}

theorem d_comp_of_closed {f : X ⟶ Y} (hf : d X Y f = 0) (g : Y ⟶ Z) :
    d X Z (f ≫ g) = f ≫ d Y Z g := by
  induction g using hom_induction with
  | zero => simp
  | add g g' h h' => simp only [Preadditive.comp_add, map_add, h, h']
  | homogeneous n g hg => rw [d_comp f hg, hf, Limits.zero_comp, smul_zero, add_zero]

theorem _root_.StatementNotions.OpenModuli.AreHomologous.negOnePow_smul {f g : X ⟶ Y}
    (h : AreHomologous f g) (n : ℤ) : AreHomologous (n.negOnePow • f) (n.negOnePow • g) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨n.negOnePow • k, by rw [map_negOnePow_smul, hk, smul_sub]⟩

/-- A closed morphism lies in a submodule that contains the closed ones with a degree. -/
theorem mem_of_closed {S : Submodule R (X ⟶ Y)}
    (h : ∀ n, ∀ x ∈ homDeg X Y n, d X Y x = 0 → x ∈ S) {x : X ⟶ Y} (hx : d X Y x = 0) : x ∈ S := by
  classical
  have hd (n : ℤ) : d X Y (DirectSum.decompose (homDeg X Y) x n) =
      DirectSum.decompose (homDeg X Y) (d X Y x) (n - 1) := by
    clear hx
    induction x using hom_induction with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | homogeneous m y hy =>
      obtain rfl | hm := eq_or_ne m n
      · rw [DirectSum.decompose_of_mem_same _ hy, DirectSum.decompose_of_mem_same _ (d_mem hy)]
      · rw [DirectSum.decompose_of_mem_ne _ hy hm, map_zero,
          DirectSum.decompose_of_mem_ne _ (d_mem hy) fun h => hm (sub_left_injective h)]
  rw [← DirectSum.sum_support_decompose (homDeg X Y) x]
  exact sum_mem fun n _ => h n _ (DirectSum.decompose (homDeg X Y) x n).2
    ((hd n).trans (by rw [hx]; simp))

end Closed

variable [DGSymmetricMonoidalCategory R C]

section Tensor

variable {X X' Y Y' : C}

theorem tensorHom_exchange {f : X ⟶ X'} {g : Y ⟶ Y'} {p q : ℤ} (hf : f ∈ homDeg X X' p)
    (hg : g ∈ homDeg Y Y' q) : tensorHom f (𝟙 Y) ≫ tensorHom (𝟙 X') g =
      (p * q).negOnePow • (tensorHom (𝟙 X) g ≫ tensorHom f (𝟙 Y')) := by
  have h₁ := tensorHom_comp f g (id_mem X) (id_mem Y')
  have h₂ := tensorHom_comp (𝟙 X') (𝟙 Y) hf hg
  rw [mul_zero, Int.negOnePow_zero, one_smul, Category.id_comp, Category.comp_id] at h₁
  rw [Category.id_comp, Category.comp_id] at h₂
  rw [h₁, h₂]

theorem d_tensorHom_id (f : X ⟶ X') (Y : C) :
    d _ _ (tensorHom f (𝟙 Y)) = tensorHom (d X X' f) (𝟙 Y) := by
  induction f using hom_induction with
  | zero => simp
  | add f g h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | homogeneous n f hf => rw [d_tensorHom _ hf, d_id, map_zero, smul_zero, add_zero]

theorem d_id_tensorHom (g : Y ⟶ Y') (X : C) :
    d _ _ (tensorHom (𝟙 X) g) = tensorHom (𝟙 X) (d Y Y' g) := by
  simp [d_tensorHom g (id_mem X), d_id]

theorem id_tensorHom_comp {Z : C} (g : Y ⟶ Y') (h : Y' ⟶ Z) (X : C) :
    tensorHom (𝟙 X) g ≫ tensorHom (𝟙 X) h = tensorHom (𝟙 X) (g ≫ h) := by
  rw [tensorHom_comp_of_left _ _ _ (id_mem X), Category.comp_id]

theorem associator_inv_mem (X Y Z : C) : closedDegZero C (associator X Y Z).inv :=
  closedDegZero_iso_inv _ (associator_mem X Y Z)

end Tensor

section Filling

variable {c u : C} (ρ : RightUnit u) (e : c ⟶ u)

/-- A morphism to the unit fills in the object `c` beside all others. -/
def fill (x : C) : tensorObj x c ⟶ x := tensorHom (𝟙 x) e ≫ ρ.app x

variable {e} {q : ℤ}

theorem fill_mem (he : e ∈ homDeg c u q) (x : C) : fill ρ e x ∈ homDeg _ _ q :=
  comp_mem_of_right (by simpa using tensorHom_mem (id_mem x) he) (ρ.app_mem x).1

theorem d_fill (hde : d c u e = 0) (x : C) : d _ _ (fill ρ e x) = 0 := by
  rw [fill, d_comp_of_right _ (ρ.app_mem x), d_id_tensorHom, hde, map_zero, Limits.zero_comp]

theorem tensorHom_comp_fill (he : e ∈ homDeg c u q) {x y : C} {p : ℤ} {g : x ⟶ y}
    (hg : g ∈ homDeg x y p) :
    tensorHom g (𝟙 c) ≫ fill ρ e y = (p * q).negOnePow • (fill ρ e x ≫ g) := by
  rw [fill, fill, ← Category.assoc, tensorHom_exchange hg he, Linear.units_smul_comp,
    Category.assoc, ρ.naturality, Category.assoc]

theorem associator_comp_fill (x y : C) :
    (associator x y c).hom ≫ tensorHom (𝟙 x) (fill ρ e y) = fill ρ e (tensorObj x y) := by
  rw [fill, fill, ← id_tensorHom_comp, ← Category.assoc, ← associator_naturality, tensorHom_id,
    Category.assoc, ρ.app_tensor]

end Filling

variable {b b' c r u W Z : C} {A : r ⟶ c} (ρ : RightUnit u) {e : c ⟶ u} {m : ℤ}
  (he : e ∈ homDeg c u m) (hde : d c u e = 0)

include he hde

/-- Drilling a hole that opens to a known morphism, and filling it in. -/
theorem exists_lift {P : r ⟶ tensorObj r c} (hP : d _ _ P = 0)
    (hPe : AreHomologous (P ≫ fill ρ e r) (𝟙 r)) {k : c ⟶ b} {q : ℤ} (hk : k ∈ homDeg c b q)
    {Q : c ⟶ tensorObj r b} (hQ : d _ _ Q = 0)
    (hPQ : AreHomologous (P ≫ tensorHom (𝟙 r) k) (A ≫ Q))
    (hcap : ∀ (F : tensorObj W r ⟶ tensorObj Z c) (x : tensorObj W c ⟶ tensorObj Z b),
      d _ _ F = 0 → d _ _ x = 0 →
      AreHomologous (F ≫ tensorHom (𝟙 Z) k) (tensorHom (𝟙 W) A ≫ x) →
        ∃ g, d _ _ g = 0 ∧ AreHomologous F (tensorHom (𝟙 W) A ≫ g))
    {f : tensorObj W r ⟶ Z} {n : ℤ} (hn : f ∈ homDeg _ _ n) (hf : d _ _ f = 0) :
    ∃ g : tensorObj W c ⟶ Z, d _ _ g = 0 ∧ AreHomologous f (tensorHom (𝟙 W) A ≫ g) := by
  have hPW : d _ _ (tensorHom (𝟙 W) P) = 0 := by rw [d_id_tensorHom, hP, map_zero]
  have hQW : d _ _ (tensorHom (𝟙 W) Q) = 0 := by rw [d_id_tensorHom, hQ, map_zero]
  have hfc (x : C) : d _ _ (tensorHom f (𝟙 x)) = 0 := by rw [d_tensorHom_id, hf]; simp
  have hα (x : C) := associator_inv_mem W r x
  let F := tensorHom (𝟙 W) P ≫ (associator W r c).inv ≫ tensorHom f (𝟙 c)
  let x := tensorHom (𝟙 W) Q ≫ (associator W r b).inv ≫ tensorHom f (𝟙 b)
  have hF : d _ _ F = 0 := by
    rw [d_comp_of_closed hPW, d_comp_of_closed (hα c).2, hfc, Limits.comp_zero, Limits.comp_zero]
  have hb' : d _ _ ((associator W r b).inv ≫ tensorHom f (𝟙 b)) = 0 := by
    rw [d_comp_of_closed (hα b).2, hfc, Limits.comp_zero]
  have hx : d _ _ x = 0 := by rw [d_comp_of_closed hQW, hb', Limits.comp_zero]
  have hb : (associator W r b).inv ≫ tensorHom f (𝟙 b) ∈ homDeg _ _ n := by
    simpa using comp_mem (hα b).1 (tensorHom_mem hn (id_mem b))
  have h₁ : F ≫ tensorHom (𝟙 Z) k = (n * q).negOnePow • (tensorHom (𝟙 W) (P ≫ tensorHom (𝟙 r) k) ≫
      (associator W r b).inv ≫ tensorHom f (𝟙 b)) := by
    have h := associator_naturality (𝟙 W) (𝟙 r) k
    rw [tensorHom_id, ← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
    simp only [F, Category.assoc]
    rw [tensorHom_exchange hn hk, Linear.comp_units_smul, Linear.comp_units_smul,
      ← id_tensorHom_comp, Category.assoc, reassoc_of% h]
  have h₂ : F ≫ fill ρ e Z = (n * m).negOnePow • (tensorHom (𝟙 W) (P ≫ fill ρ e r) ≫ f) := by
    have h := associator_comp_fill ρ (e := e) W r
    rw [← Iso.eq_inv_comp] at h
    simp only [F, Category.assoc]
    rw [tensorHom_comp_fill ρ he hn, Linear.comp_units_smul, Linear.comp_units_smul,
      ← id_tensorHom_comp, Category.assoc, h, Category.assoc]
  have h₃ : AreHomologous (F ≫ tensorHom (𝟙 Z) k) (tensorHom (𝟙 W) A ≫
      ((n * q).negOnePow • x)) := by
    rw [h₁, Linear.comp_units_smul, show tensorHom (𝟙 W) A ≫ x = _ from (Category.assoc ..).symm,
      id_tensorHom_comp]
    exact ((hPQ.tensorHom_left (id_mem W) (d_id W)).comp_right hb hb').negOnePow_smul _
  obtain ⟨g, hg, hFg⟩ := hcap F _ hF (by rw [map_negOnePow_smul, hx, smul_zero]) h₃
  refine ⟨(n * m).negOnePow • (g ≫ fill ρ e Z), ?_, ?_⟩
  · rw [map_negOnePow_smul, d_comp_of_closed hg, d_fill ρ hde, Limits.comp_zero, smul_zero]
  · have h₄ := (hFg.comp_right (fill_mem ρ he Z) (d_fill ρ hde Z)).negOnePow_smul (n * m)
    rw [h₂, smul_smul, Int.units_mul_self, one_smul, Category.assoc, ← Linear.comp_units_smul] at h₄
    have h₅ := (hPe.tensorHom_left (id_mem W) (d_id W)).comp_right hn hf
    rw [tensorHom_id, Category.id_comp] at h₅
    exact h₅.symm.trans h₄

/-- **Morphisms out of a resolution.**  Let `r` be a resolution of `c`, as far as morphisms from `r`
are concerned.  Suppose that `c` can be doubled by `P` so that filling in one copy undoes this, and
that opening this copy by `k` gives a morphism that factors through an object over `r`.  Then the
morphisms from `W ⊗ c` are those from `W ⊗ r`, if morphisms can be recognised after opening. -/
theorem isHomologyIso_leftComp_resolution (hA : closedDegZero C A)
    (h₀ : IsHomologyIso (d r r) (d r c) (Linear.rightComp R r A))
    (h₁ : IsHomologyIso (d r (tensorObj r c)) (d r (tensorObj c c))
      (Linear.rightComp R r (tensorHom A (𝟙 c))))
    (h₂ : IsHomologyIso (d r (tensorObj r b)) (d r (tensorObj c b))
      (Linear.rightComp R r (tensorHom A (𝟙 b))))
    {P : c ⟶ tensorObj c c} (hP : d _ _ P = 0) (hPe : AreHomologous (P ≫ fill ρ e c) (𝟙 c))
    {k : c ⟶ b} {q : ℤ} (hk : k ∈ homDeg c b q) (hdk : d c b k = 0)
    {Q : c ⟶ tensorObj b' b} (hQ : d _ _ Q = 0) {j : b' ⟶ r} (hj : d b' r j = 0)
    (hPQ : AreHomologous (P ≫ tensorHom (𝟙 c) k) (Q ≫ tensorHom (j ≫ A) (𝟙 b)))
    (hlift : ∀ (x : tensorObj W c ⟶ tensorObj Z b) (w : tensorObj W b' ⟶ tensorObj Z c),
      d _ _ x = 0 → d _ _ w = 0 →
      AreHomologous (tensorHom (𝟙 W) (j ≫ A) ≫ x) (w ≫ tensorHom (𝟙 Z) k) →
        ∃ g, d _ _ g = 0 ∧ AreHomologous x (g ≫ tensorHom (𝟙 Z) k))
    (hcap : ∀ F : tensorObj W r ⟶ tensorObj Z c, d _ _ F = 0 →
      F ≫ tensorHom (𝟙 Z) k ∈ LinearMap.range (d _ _) → F ∈ LinearMap.range (d _ _))
    (hinj : ∀ x : tensorObj W c ⟶ Z, d _ _ x = 0 →
      tensorHom (𝟙 W) (j ≫ A) ≫ x ∈ LinearMap.range (d _ _) → x ∈ LinearMap.range (d _ _)) :
    IsHomologyIso (d (tensorObj W c) Z) (d (tensorObj W r) Z)
      (Linear.leftComp R Z (tensorHom (𝟙 W) A)) := by
  have hAW : d _ _ (tensorHom (𝟙 W) A) = 0 := by rw [d_id_tensorHom, hA.2, map_zero]
  refine ⟨LinearMap.ext fun x => (d_comp_of_closed hAW x).symm, fun x hx h => hinj x hx ?_,
    fun f hf => ?_⟩
  · obtain ⟨y, hy⟩ := h
    refine ⟨tensorHom (𝟙 W) j ≫ y, ?_⟩
    rw [d_comp_of_closed (by rw [d_id_tensorHom, hj, map_zero]), hy, ← id_tensorHom_comp,
      Category.assoc]
    rfl
  · have hkx (x : C) : d _ _ (tensorHom (𝟙 x) k) = 0 := by rw [d_id_tensorHom, hdk, map_zero]
    -- the doubling lifts to the resolution
    obtain ⟨P', hP', h⟩ := h₁.2.2 (A ≫ P) (by rw [d_comp_of_closed hA.2, hP, Limits.comp_zero])
    replace h : AreHomologous (P' ≫ tensorHom A (𝟙 c)) (A ≫ P) := AreHomologous.symm h
    have hPe' : AreHomologous (P' ≫ fill ρ e r) (𝟙 r) := by
      refine h₀.2.1 _ ?_ ?_
      · rw [map_sub, d_comp_of_closed hP', d_fill ρ hde, d_id, Limits.comp_zero, sub_zero]
      · have h₃ := tensorHom_comp_fill ρ he hA.1
        rw [zero_mul, Int.negOnePow_zero, one_smul] at h₃
        have h₄ := (h.comp_right (fill_mem ρ he c) (d_fill ρ hde c)).trans
          (by simpa using AreHomologous.comp_left hA.2 hPe)
        rw [map_sub, Linear.rightComp_apply, Linear.rightComp_apply, Category.id_comp,
          Category.assoc, ← h₃, ← Category.assoc]
        exact h₄
    have hQj : d _ _ (Q ≫ tensorHom j (𝟙 b)) = 0 := by
      rw [d_comp_of_closed hQ, d_tensorHom_id, hj]
      simp
    have hPk' : AreHomologous (P' ≫ tensorHom (𝟙 r) k) (A ≫ Q ≫ tensorHom j (𝟙 b)) := by
      refine h₂.2.1 _ ?_ ?_
      · rw [map_sub, d_comp_of_closed hP', hkx, d_comp_of_closed hA.2, hQj, Limits.comp_zero,
          Limits.comp_zero, sub_zero]
      · have h₃ := tensorHom_exchange hA.1 hk
        rw [zero_mul, Int.negOnePow_zero, one_smul] at h₃
        have h₄ := (h.comp_right (tensorHom_mem (id_mem c) hk) (hkx c)).trans
          (by simpa using AreHomologous.comp_left hA.2 hPQ)
        rw [map_sub, Linear.rightComp_apply, Linear.rightComp_apply, Category.assoc, ← h₃,
          ← Category.assoc, Category.assoc A, Category.assoc Q, tensorHom_comp_of_right _ _ _
            (id_mem b), Category.comp_id]
        exact h₄
    have hjW : d _ _ (tensorHom (𝟙 W) j) = 0 := by rw [d_id_tensorHom, hj, map_zero]
    have key (F : tensorObj W r ⟶ tensorObj Z c) (x : tensorObj W c ⟶ tensorObj Z b)
        (hF : d _ _ F = 0) (hx : d _ _ x = 0)
        (h : AreHomologous (F ≫ tensorHom (𝟙 Z) k) (tensorHom (𝟙 W) A ≫ x)) :
        ∃ g, d _ _ g = 0 ∧ AreHomologous F (tensorHom (𝟙 W) A ≫ g) := by
      obtain ⟨g, hg, hxg⟩ := hlift x (tensorHom (𝟙 W) j ≫ F) hx
        (by rw [d_comp_of_closed hjW, hF, Limits.comp_zero]) (by
          rw [← id_tensorHom_comp, Category.assoc, Category.assoc]
          exact h.symm.comp_left hjW)
      refine ⟨g, hg, hcap _ ?_ ?_⟩
      · rw [map_sub, hF, d_comp_of_closed hAW, hg, Limits.comp_zero, sub_zero]
      · rw [Preadditive.sub_comp, Category.assoc]
        exact h.trans (hxg.comp_left hAW)
    have hS : f ∈ LinearMap.range (d (tensorObj W r) Z) ⊔ (LinearMap.ker (d (tensorObj W c) Z)).map
        (Linear.leftComp R Z (tensorHom (𝟙 W) A)) := by
      refine mem_of_closed (fun n f hn hf => ?_) hf
      obtain ⟨g, hg, h⟩ := exists_lift ρ he hde hP' hPe' hk hQj hPk' key hn hf
      exact sub_add_cancel f _ ▸ Submodule.add_mem_sup h ⟨g, hg, rfl⟩
    obtain ⟨y, hy, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hS
    exact ⟨g, hg, (add_sub_cancel_right y _).symm ▸ hy⟩

end CategoryTheory.ChainDGCategory
