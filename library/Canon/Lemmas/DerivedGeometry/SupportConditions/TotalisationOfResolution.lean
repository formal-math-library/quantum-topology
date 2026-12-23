import Canon.Lemmas.CategoryTheory.Triangulated.ResolutionTower
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteTotalisation
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The totalisation tower of a levelwise resolution

The maps out of the stages of the tower of a levelwise resolution of `x` form a totalisation
tower whose cochains are the maps out of the terms, with the differential of the resolution up to
sign, and the maps out of `x` are its limit.

## Main definitions and results

* `DerivedGeometry.SupportConditions.TotalisationTower.ofResolution`: the tower.
* `DerivedGeometry.SupportConditions.TotalisationTower.ofResolutionLimit`: its limit.
* `DerivedGeometry.SupportConditions.TotalisationTower.termCochain`: maps out of a term as cochains.
-/

universe w v v' u u'

noncomputable section

open CategoryTheory Limits Pretriangulated

namespace DerivedGeometry.SupportConditions.TotalisationTower

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {J : Type w} {E : J → Type u'} [∀ j, Category.{v'} (E j)] [∀ j, Preadditive (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, HasShift (E j) ℤ]
  [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] [∀ j, Pretriangulated (E j)]
  {G : ∀ j, S ⥤ E j} [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]
  {x : S} {P : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ x}
  (R : ResolutionTower G P x d e) (F : S)

/-- A translate of a shifted map, read in the shifts of the target. -/
def shiftHom {A : S} (i : ℤ) : (A ⟶ F⟦i⟧) →+ (A⟦(1 : ℤ)⟧ ⟶ F⟦i + 1⟧) :=
  AddMonoidHom.mk' (fun f => f⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd' S i 1 (i + 1) rfl).inv.app F)
    fun f g => by rw [Functor.map_add, Preadditive.add_comp]

omit [HasZeroObject S] [Pretriangulated S] in
/-- Translation is bijective on shifted maps. -/
theorem bijective_shiftHom {A : S} (i : ℤ) : Function.Bijective (shiftHom F (A := A) i) :=
  ⟨fun f g h => (shiftFunctor S (1 : ℤ)).map_injective ((cancel_mono _).1 h), fun g => by
    obtain ⟨f, hf⟩ := (shiftFunctor S (1 : ℤ)).map_surjective
      (g ≫ (shiftFunctorAdd' S i 1 (i + 1) rfl).hom.app F)
    exact ⟨f, by change f⟦(1 : ℤ)⟧' ≫ _ = g; rw [hf, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]⟩⟩

/-- The totalisation tower of maps out of the stages. -/
def ofResolution : TotalisationTower.{v} where
  C s i := AddCommGrpCat.of ((P s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ F⟦i + 1⟧)
  T s i := AddCommGrpCat.of (R.U s ⟶ F⟦i + 1⟧)
  r s _ := Preadditive.leftComp _ (R.m s)
  a s _ := Preadditive.leftComp _ (R.p s)
  δ s i := (Preadditive.leftComp _ (R.q s)).comp (shiftHom F (i + 1))
  exact_a_r s i f := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ (R.triangle_mem s) f h
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      change R.m s ≫ R.p (s + 1) ≫ c = 0
      rw [show R.m s ≫ R.p (s + 1) ≫ c = (R.m s ≫ R.p (s + 1)) ≫ c from (Category.assoc _ _ _).symm,
        show R.m s ≫ R.p (s + 1) = 0 from comp_distTriang_mor_zero₁₂ _ (R.triangle_mem s),
        zero_comp]
  exact_r_δ s i f := by
    have h31 : R.q s ≫ (R.m s)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ (R.triangle_mem s)
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨g, hg⟩ : ∃ g, shiftHom F (i + 1) f = (-(R.m s)⟦(1 : ℤ)⟧' ) ≫ g :=
        Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (R.triangle_mem s)) _ h
      obtain ⟨g, rfl⟩ := (bijective_shiftHom F (i + 1)).2 g
      refine ⟨-g, (bijective_shiftHom F (i + 1)).1 ?_⟩
      rw [hg, Preadditive.neg_comp]
      change (R.m s ≫ (-g))⟦(1 : ℤ)⟧' ≫ _ = -((R.m s)⟦(1 : ℤ)⟧' ≫ g⟦(1 : ℤ)⟧' ≫ _)
      rw [Preadditive.comp_neg, Functor.map_neg, Preadditive.neg_comp, Functor.map_comp,
        Category.assoc]
    · rintro ⟨c, rfl⟩
      change R.q s ≫ (R.m s ≫ c)⟦(1 : ℤ)⟧' ≫ _ = 0
      rw [Functor.map_comp, Category.assoc, reassoc_of% h31, zero_comp]
  exact_δ_a s i f := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨g, hg⟩ : ∃ g, f = R.q s ≫ g := Triangle.yoneda_exact₃ _ (R.triangle_mem s) f h
      obtain ⟨g, rfl⟩ := (bijective_shiftHom F (i + 1)).2 g
      exact ⟨g, hg.symm⟩
    · rintro ⟨c, rfl⟩
      have h23 : R.p (s + 1) ≫ R.q s = 0 := comp_distTriang_mor_zero₂₃ _ (R.triangle_mem s)
      change R.p (s + 1) ≫ R.q s ≫ _ = 0
      rw [← Category.assoc, h23, zero_comp]
  bijective_a_zero i := by
    have := R.isIso_p_zero
    exact ⟨fun f g h => (cancel_epi (R.p 0)).1 h,
      fun g => ⟨inv (R.p 0) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩

/-- The maps out of the resolved object are the limit of the tower. -/
def ofResolutionLimit [HasColimitsOfShape (Discrete ℕ) S]
    [∀ j, PreservesColimitsOfShape (Discrete ℕ) (G j)]
    (hG : ∀ {A B : S} (f : A ⟶ B), (∀ j, IsIso ((G j).map f)) → IsIso f) :
    Limit (ofResolution R F) where
  G i := AddCommGrpCat.of (x ⟶ F⟦i⟧)
  π s i := (Preadditive.leftComp _ (R.γ s)).comp (shiftHom F i)
  r_π s i g := by
    change R.m s ≫ R.γ (s + 1) ≫ _ = _
    rw [← Category.assoc, R.m_γ]
    rfl
  exists_eq i f hf := by
    obtain ⟨g, hg⟩ := R.exists_comp_eq hG f hf
    obtain ⟨g, rfl⟩ := (bijective_shiftHom F i).2 g
    exact ⟨g, hg⟩
  eq_zero i hi g hg := by
    have h : g⟦(1 : ℤ)⟧' = 0 := by
      refine R.eq_zero hG _ (fun s => (cancel_mono
        ((shiftFunctorAdd' S (i + 1) 1 (i + 1 + 1) rfl).inv.app F)).1 ?_) hi
      rw [zero_comp, Category.assoc]
      exact hg s
    exact (shiftFunctor S (1 : ℤ)).map_injective (h.trans (Functor.map_zero _ _ _).symm)

variable {F}

/-- A map out of a term to a translate of `F`, as a cochain. -/
def termCochain (s : ℕ) (i j : ℤ) (h : j + (s : ℤ) = i) :
    (P s ⟶ F⟦j⟧) →+ (ofResolution R F).C s i :=
  (shiftHom F i).comp (AddMonoidHom.mk'
    (fun f => f⟦(s : ℤ)⟧' ≫ (shiftFunctorAdd' S j s i h).inv.app F)
    fun f g => by rw [Functor.map_add, Preadditive.add_comp])

omit [∀ j, (G j).IsTriangulated] [∀ j, (G j).CommShift ℤ] [∀ j, Pretriangulated (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive]
  [∀ j, Preadditive (E j)] [∀ j, HasShift (E j) ℤ] in
/-- All cochains are maps out of the terms. -/
theorem bijective_termCochain (s : ℕ) (i j : ℤ) (h : j + (s : ℤ) = i) :
    Function.Bijective (termCochain R (F := F) s i j h) := by
  refine (bijective_shiftHom F i).comp ⟨fun f g hfg =>
    (shiftFunctor S (s : ℤ)).map_injective ((cancel_mono _).1 hfg), fun g => ?_⟩
  obtain ⟨f, hf⟩ := (shiftFunctor S (s : ℤ)).map_surjective
    (g ≫ (shiftFunctorAdd' S j s i h).hom.app F)
  exact ⟨f, by change f⟦(s : ℤ)⟧' ≫ _ = g; rw [hf, Category.assoc, Iso.hom_inv_id_app,
    Category.comp_id]⟩

omit [∀ j, (G j).IsTriangulated] [∀ j, (G j).CommShift ℤ] [∀ j, Pretriangulated (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive]
  [∀ j, Preadditive (E j)] [∀ j, HasShift (E j) ℤ] in
/-- **The differential of the cochains is the differential of the resolution, up to sign.** -/
theorem d_termCochain (s : ℕ) (i j : ℤ) (h : j + (s : ℤ) = i) (f : P s ⟶ F⟦j⟧) :
    (ofResolution R F).d s i (termCochain R s i j h f) =
      -termCochain R (s + 1) (i + 1) j (by omega) (d s ≫ f) := by
  let A := shiftFunctorAdd' S j (s : ℤ) i h
  let B := shiftFunctorAdd' S i 1 (i + 1) rfl
  let A' := shiftFunctorAdd' S j ((s + 1 : ℕ) : ℤ) (i + 1) (by omega)
  let a := shiftFunctorAdd' S (s : ℤ) 1 ((s + 1 : ℕ) : ℤ) (Nat.cast_succ s).symm
  let K := (shiftFunctorAdd' S (i + 1) 1 (i + 1 + 1) rfl).inv.app F
  have hA : a.hom.app (F⟦j⟧) ≫ (A.inv.app F)⟦(1 : ℤ)⟧' ≫ B.inv.app F = A'.inv.app F := by
    rw [shiftFunctorAdd'_assoc_inv_app j (s : ℤ) 1 i ((s + 1 : ℕ) : ℤ) (i + 1) h
      (Nat.cast_succ s).symm (by omega) F, Iso.hom_inv_id_app_assoc]
  have hn : shiftedD P d s ≫ (f⟦(s : ℤ)⟧' )⟦(1 : ℤ)⟧' =
      (d s ≫ f)⟦((s + 1 : ℕ) : ℤ)⟧' ≫ a.hom.app (F⟦j⟧) := by
    rw [shiftedD, Category.assoc, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (a.hom.naturality f).symm
  change R.q s ≫ (R.p s ≫ (f⟦(s : ℤ)⟧' ≫ A.inv.app F)⟦(1 : ℤ)⟧' ≫ B.inv.app F)⟦(1 : ℤ)⟧' ≫ K =
    -(((d s ≫ f)⟦((s + 1 : ℕ) : ℤ)⟧' ≫ A'.inv.app F)⟦(1 : ℤ)⟧' ≫ K)
  rw [Functor.map_comp, Category.assoc, reassoc_of% R.q_p s, Preadditive.neg_comp,
    ← Functor.map_comp_assoc]
  refine congrArg (fun t => -(t⟦(1 : ℤ)⟧' ≫ K)) ?_
  rw [Functor.map_comp, Category.assoc, reassoc_of% hn, hA]

/-- The first projection is the augmentation, up to sign. -/
theorem π_zero [HasColimitsOfShape (Discrete ℕ) S]
    [∀ j, PreservesColimitsOfShape (Discrete ℕ) (G j)]
    (hG : ∀ {A B : S} (f : A ⟶ B), (∀ j, IsIso ((G j).map f)) → IsIso f) (i : ℤ)
    (g : x ⟶ F⟦i⟧) : (ofResolutionLimit R F hG).π 0 i g =
      (ofResolution R F).a 0 i (-termCochain R 0 i i (by simp) (e ≫ g)) := by
  have key : ∀ (n : ℤ) (hn : n = 0) (h : i + n = i) {A : S} (f : A ⟶ F⟦i⟧),
      f⟦n⟧' ≫ (shiftFunctorAdd' S i n i h).inv.app F =
        (shiftFunctorZero' S n hn).hom.app A ≫ f := by
    rintro _ rfl h A f
    rw [shiftFunctorAdd'_add_zero_inv_app]
    simp [shiftFunctorZero']
  change R.γ 0 ≫ g⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd' S i 1 (i + 1) rfl).inv.app F = R.p 0 ≫
    (-(((e ≫ g)⟦((0 : ℕ) : ℤ)⟧' ≫
      (shiftFunctorAdd' S i ((0 : ℕ) : ℤ) i (by simp)).inv.app F)⟦(1 : ℤ)⟧' ≫ _))
  rw [R.γ_zero, key _ Nat.cast_zero, Category.assoc, Preadditive.neg_comp,
    ← Functor.map_comp_assoc, Category.assoc]

end DerivedGeometry.SupportConditions.TotalisationTower
