import Canon.AlgebraicTopology.ModelCategory.DerivedFunctor.Classical
import Canon.AlgebraicTopology.ModelCategory.DerivedFunctor.Classical.Sanity
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Data.ZMod.Basic

open CategoryTheory Functor Limits

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.DerivedFunctor.Classical

section deformation

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  (F : C ⥤ H) (Q : C ⥤ C) (q : Q ⟶ 𝟭 C) (hq : ∀ c, W (q.app c))
  (hQ : W.IsInvertedBy (Q ⋙ F))

noncomputable abbrev leftDef : D ⥤ H := Localization.lift (Q ⋙ F) hQ L

noncomputable abbrev leftDefCounit : L ⋙ leftDef L W F Q hQ ⟶ F :=
  (Localization.fac (Q ⋙ F) hQ L).hom ≫ whiskerRight q F ≫ F.leftUnitor.hom

include hq in
lemma leftDef_isLeftDerived
    (hqq : ∀ c, F.map (Q.map (q.app c)) = F.map (q.app (Q.obj c))) :
    (leftDef L W F Q hQ).IsLeftDerivedFunctor (leftDefCounit L W F Q q hQ) W := by
  have hL : ∀ c, IsIso (L.map (q.app c)) := fun c => Localization.inverts L W _ (hq c)
  set e := Localization.fac (Q ⋙ F) hQ L
  let τ : ∀ (G : D ⥤ H) (_ : L ⋙ G ⟶ F), L ⋙ G ⟶ L ⋙ leftDef L W F Q hQ := fun G ξ =>
    { app := fun c => G.map (inv (L.map (q.app c))) ≫ ξ.app (Q.obj c) ≫ e.inv.app c
      naturality := fun c c' f => by
        have h1 := e.inv.naturality f
        have h2 := ξ.naturality (Q.map f)
        have h3 : L.map f ≫ inv (L.map (q.app c')) = inv (L.map (q.app c)) ≫ L.map (Q.map f) := by
          rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, ← L.map_comp,
            ← L.map_comp, q.naturality f]
          rfl
        dsimp at h1 h2 ⊢
        simp only [Category.assoc]
        rw [← h1, ← reassoc_of% h2, ← G.map_comp_assoc, ← G.map_comp_assoc, h3] }
  obtain ⟨σ, hσ⟩ : ∃ σ : ∀ (G : D ⥤ H) (_ : L ⋙ G ⟶ F), G ⟶ leftDef L W F Q hQ,
      ∀ G ξ c, (σ G ξ).app (L.obj c) =
        G.map (inv (L.map (q.app c))) ≫ ξ.app (Q.obj c) ≫ e.inv.app c :=
    ⟨fun G ξ => (Localization.whiskeringLeftFunctor' L W H).preimage (τ G ξ), fun G ξ c =>
      congr_app ((Localization.whiskeringLeftFunctor' L W H).map_preimage (τ G ξ)) c⟩
  clear_value τ
  constructor
  constructor
  refine ⟨IsTerminal.ofUniqueHom (fun Y => CostructuredArrow.homMk
    (σ Y.left Y.hom) ?_) ?_⟩
  · ext c
    have h := Y.hom.naturality (q.app c)
    dsimp at h
    change (σ Y.left Y.hom).app (L.obj c) ≫ (e.hom.app c ≫ F.map (q.app c) ≫ 𝟙 _) = _
    rw [hσ, Category.comp_id, Category.assoc, Category.assoc, e.inv_hom_id_app_assoc, ← h,
      Functor.map_inv, IsIso.inv_hom_id_assoc]
  · intro Y m
    suffices h : ∀ σ' : Y.left ⟶ leftDef L W F Q hQ,
        (∀ c, σ'.app (L.obj c) ≫ (e.hom.app c ≫ F.map (q.app c) ≫ 𝟙 _) = Y.hom.app c) →
          σ' = σ Y.left Y.hom from
      CostructuredArrow.hom_ext _ _ (h m.left fun c => congr_app (CostructuredArrow.w m) c)
    intro σ' w'
    refine Localization.natTrans_ext L W fun c => ?_
    rw [hσ, Functor.map_inv, IsIso.eq_inv_comp]
    refine (σ'.naturality (L.map (q.app c))).trans ?_
    rw [← w' (Q.obj c)]
    simp only [Category.assoc, Category.id_comp]
    congr 1
    have h2 := e.hom.naturality (q.app c)
    dsimp at h2
    rw [← hqq, ← reassoc_of% h2, e.hom_inv_id_app]
    exact (Category.comp_id _).symm

end deformation

section rightDeformation

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  (F : C ⥤ H) (R : C ⥤ C) (r : 𝟭 C ⟶ R) (hr : ∀ c, W (r.app c))
  (hR : W.IsInvertedBy (R ⋙ F))

noncomputable abbrev rightDef : D ⥤ H := Localization.lift (R ⋙ F) hR L

noncomputable abbrev rightDefUnit : F ⟶ L ⋙ rightDef L W F R hR :=
  F.leftUnitor.inv ≫ whiskerRight r F ≫ (Localization.fac (R ⋙ F) hR L).inv

include hr in
lemma rightDef_isRightDerived
    (hrr : ∀ c, F.map (R.map (r.app c)) = F.map (r.app (R.obj c))) :
    (rightDef L W F R hR).IsRightDerivedFunctor (rightDefUnit L W F R r hR) W := by
  have hL : ∀ c, IsIso (L.map (r.app c)) := fun c => Localization.inverts L W _ (hr c)
  set e := Localization.fac (R ⋙ F) hR L
  let τ : ∀ (G : D ⥤ H) (_ : F ⟶ L ⋙ G), L ⋙ rightDef L W F R hR ⟶ L ⋙ G := fun G ζ =>
    { app := fun c => e.hom.app c ≫ ζ.app (R.obj c) ≫ G.map (inv (L.map (r.app c)))
      naturality := fun c c' f => by
        have h1 := e.hom.naturality f
        have h2 := ζ.naturality (R.map f)
        have h3 : inv (L.map (r.app c)) ≫ L.map f = L.map (R.map f) ≫ inv (L.map (r.app c')) := by
          rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, ← L.map_comp,
            ← L.map_comp, ← r.naturality f]
          rfl
        dsimp at h1 h2 ⊢
        rw [reassoc_of% h1, reassoc_of% h2, ← G.map_comp, Category.assoc, Category.assoc,
          ← G.map_comp, h3] }
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ∀ (G : D ⥤ H) (_ : F ⟶ L ⋙ G), rightDef L W F R hR ⟶ G,
      ∀ G ζ c, (ρ G ζ).app (L.obj c) =
        e.hom.app c ≫ ζ.app (R.obj c) ≫ G.map (inv (L.map (r.app c))) :=
    ⟨fun G ζ => (Localization.whiskeringLeftFunctor' L W H).preimage (τ G ζ), fun G ζ c =>
      congr_app ((Localization.whiskeringLeftFunctor' L W H).map_preimage (τ G ζ)) c⟩
  clear_value τ
  constructor
  constructor
  refine ⟨IsInitial.ofUniqueHom (fun Y => StructuredArrow.homMk (ρ Y.right Y.hom) ?_) ?_⟩
  · ext c
    have h := Y.hom.naturality (r.app c)
    dsimp at h
    change (𝟙 _ ≫ F.map (r.app c) ≫ e.inv.app c) ≫ (ρ Y.right Y.hom).app (L.obj c) = _
    rw [hρ, Category.id_comp, Category.assoc, e.inv_hom_id_app_assoc, reassoc_of% h,
      Functor.map_inv, IsIso.hom_inv_id, Category.comp_id]
  · intro Y m
    suffices h : ∀ ρ' : rightDef L W F R hR ⟶ Y.right,
        (∀ c, (𝟙 _ ≫ F.map (r.app c) ≫ e.inv.app c) ≫ ρ'.app (L.obj c) = Y.hom.app c) →
          ρ' = ρ Y.right Y.hom from
      StructuredArrow.hom_ext _ _ (h m.right fun c => congr_app (StructuredArrow.w m) c)
    intro ρ' w'
    refine Localization.natTrans_ext L W fun c => ?_
    rw [hρ, Functor.map_inv, ← Category.assoc, IsIso.eq_comp_inv]
    refine (ρ'.naturality (L.map (r.app c))).symm.trans ?_
    rw [← w' (R.obj c)]
    simp only [Category.assoc, Category.id_comp]
    have h2 := e.hom.naturality (r.app c)
    dsimp at h2
    rw [← Category.assoc (e.hom.app c), ← hrr, ← h2, Category.assoc, e.hom_inv_id_app_assoc]

end rightDeformation

section model

def wL : MorphismProperty (Fin 3) := fun i j _ => i = j ∨ (i = 1 ∧ j = 2)

def cofRep : Fin 3 ⥤ Fin 3 :=
  Monotone.functor (f := fun i => min i 1) fun _ _ h => min_le_min_right 1 h

def cofRepπ : cofRep ⟶ 𝟭 (Fin 3) where
  app i := homOfLE (min_le_left i 1)
  naturality _ _ _ := Subsingleton.elim _ _

def F₀ : ComposableArrows (Type) 2 :=
  ComposableArrows.mk₂ (TypeCat.ofHom fun n : ℕ => (n : ℤ))
    (TypeCat.ofHom fun z : ℤ => (z : ZMod 4))

def dbl : F₀ ⟶ F₀ :=
  ComposableArrows.homMk₂ (TypeCat.ofHom fun n : ℕ => 2 * n) (TypeCat.ofHom fun z : ℤ => 2 * z)
    (TypeCat.ofHom fun x : ZMod 4 => 2 * x)
    (by ext (n : ℕ); change 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ); push_cast; rfl)
    (by ext (z : ℤ); change 2 * (z : ZMod 4) = ((2 * z : ℤ) : ZMod 4); push_cast; rfl)

lemma cofRep_mem (i : Fin 3) : wL (cofRepπ.app i) := by
  fin_cases i <;> (change _ ∨ _; decide)

lemma cofRep_inverts : wL.IsInvertedBy (cofRep ⋙ F₀) := by
  intro i j f hf
  have h : cofRep.obj j ≤ cofRep.obj i := by
    rcases hf with rfl | ⟨rfl, rfl⟩
    · exact le_rfl
    · decide
  have : IsIso (cofRep.map f) := ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact inferInstanceAs (IsIso (F₀.map (cofRep.map f)))

def wR : MorphismProperty (Fin 3) := fun i j _ => i = j ∨ (i = 0 ∧ j = 1)

def fibRep : Fin 3 ⥤ Fin 3 :=
  Monotone.functor (f := fun i => max i 1) fun _ _ h => max_le_max_right 1 h

def fibRepι : 𝟭 (Fin 3) ⟶ fibRep where
  app i := homOfLE (le_max_left i 1)
  naturality _ _ _ := Subsingleton.elim _ _

lemma fibRep_mem (i : Fin 3) : wR (fibRepι.app i) := by
  fin_cases i <;> (change _ ∨ _; decide)

lemma fibRep_inverts : wR.IsInvertedBy (fibRep ⋙ F₀) := by
  intro i j f hf
  have h : fibRep.obj j ≤ fibRep.obj i := by
    rcases hf with rfl | ⟨rfl, rfl⟩
    · exact le_rfl
    · decide
  have : IsIso (fibRep.map f) := ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact inferInstanceAs (IsIso (F₀.map (fibRep.map f)))

instance : (leftDef wL.Q wL F₀ cofRep cofRep_inverts).IsLeftDerivedFunctor
    (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) wL :=
  leftDef_isLeftDerived _ _ _ _ _ cofRep_mem _ fun _ => congrArg F₀.map (Subsingleton.elim _ _)

instance : (rightDef wR.Q wR F₀ fibRep fibRep_inverts).IsRightDerivedFunctor
    (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) wR :=
  rightDef_isRightDerived _ _ _ _ _ fibRep_mem _ fun _ => congrArg F₀.map (Subsingleton.elim _ _)

lemma not_isIso_leftDefCounit_two :
    ¬ IsIso ((leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts).app 2) := by
  intro h
  set e := Localization.fac (cofRep ⋙ F₀) cofRep_inverts wL.Q
  have : IsIso (e.hom.app 2 ≫ F₀.map (cofRepπ.app 2) ≫ 𝟙 _) := h
  have h' : IsIso (F₀.map (cofRepπ.app 2) ≫ 𝟙 _) := IsIso.of_isIso_comp_left (e.hom.app 2) _
  rw [Category.comp_id] at h'
  have h4 : (4 : ℤ) = 0 := ((isIso_iff_bijective _).1 h').1
    (show ((4 : ℤ) : ZMod 4) = ((0 : ℤ) : ZMod 4) by decide)
  omega

lemma not_isIso_rightDefUnit_zero :
    ¬ IsIso ((rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts).app 0) := by
  intro h
  set e := Localization.fac (fibRep ⋙ F₀) fibRep_inverts wR.Q
  have : IsIso (𝟙 _ ≫ F₀.map (fibRepι.app 0) ≫ e.inv.app 0) := h
  rw [← Category.assoc] at this
  have h' : IsIso (𝟙 _ ≫ F₀.map (fibRepι.app 0)) := IsIso.of_isIso_comp_right _ (e.inv.app 0)
  rw [Category.id_comp] at h'
  obtain ⟨(n : ℕ), hn⟩ := ((isIso_iff_bijective _).1 h').2 (-1 : ℤ)
  have hn' : (n : ℤ) = -1 := hn
  omega

open DerivedNatTransSanity in
theorem isLeftDerivedNatTrans_dbl :
    IsLeftDerivedNatTrans (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts)
      (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) dbl
      (leftDerivedNatTrans _ _ (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts)
        (leftDefCounit wL.Q wL F₀ cofRep cofRepπ cofRep_inverts) wL dbl) :=
  isLeftDerivedNatTrans_leftDerivedNatTrans wL _ _ dbl

open DerivedNatTransSanity in
theorem isRightDerivedNatTrans_dbl :
    IsRightDerivedNatTrans (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts)
      (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) dbl
      (rightDerivedNatTrans _ _ (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts)
        (rightDefUnit wR.Q wR F₀ fibRep fibRepι fibRep_inverts) wR dbl) :=
  isRightDerivedNatTrans_rightDerivedNatTrans wR _ _ dbl

end model

end HT.Witnesses.AlgebraicTopology.ModelCategory.DerivedFunctor.Classical
