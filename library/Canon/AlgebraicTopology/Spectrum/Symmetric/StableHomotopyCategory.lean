import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Mathlib.CategoryTheory.Localization.Predicate


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe w v v' u u'

namespace SSet.SymmetricSpectrum

variable {A X Y : SSet.SymmetricSpectrum.{u}}

noncomputable def Homotopy.postcomp {f g : A ⟶ X} (H : Homotopy f g) (m : X ⟶ Y) :
    Homotopy (f ≫ m) (g ≫ m) where
  app n := RelativeMorphism.Homotopy.postcomp (H.app n)
    (RelativeMorphism.botEquiv.symm (Hom.app m n))
    (Limits.IsInitial.hom_ext Subcomplex.isInitialBot _ _)
  base n := by
    change (A.base n ▷ Δ[1]) ≫ (H.app n).h ≫ Hom.app m n = _
    rw [reassoc_of% (H.base n), Hom.base m n]
  act n γ := by
    change _ ≫ (H.app n).h ≫ Hom.app m n = ((H.app n).h ≫ Hom.app m n) ≫ _
    rw [reassoc_of% (H.act n γ), Hom.act m n γ, Category.assoc]
  σ n := by
    change (((H.app n).h ≫ Hom.app m n) ▷ Δ[1]) ≫ Y.σ n =
      _ ≫ _ ≫ (H.app (n + 1)).h ≫ Hom.app m (n + 1)
    rw [comp_whiskerRight, Category.assoc, ← Hom.σ m n, reassoc_of% (H.σ n)]

noncomputable def Homotopy.precomp {f g : X ⟶ Y} (H : Homotopy f g) (q : A ⟶ X) :
    Homotopy (q ≫ f) (q ≫ g) where
  app n := RelativeMorphism.Homotopy.precomp (H.app n)
    (RelativeMorphism.botEquiv.symm (Hom.app q n))
    (Limits.IsInitial.hom_ext Subcomplex.isInitialBot _ _)
  base n := by
    change (A.base n ▷ Δ[1]) ≫ (Hom.app q n ▷ Δ[1]) ≫ (H.app n).h = _
    rw [← comp_whiskerRight_assoc, Hom.base q n, H.base n]
  act n γ := by
    change _ ≫ (Hom.app q n ▷ Δ[1]) ≫ (H.app n).h = ((Hom.app q n ▷ Δ[1]) ≫ (H.app n).h) ≫ _
    rw [← comp_whiskerRight_assoc, Hom.act q n γ, comp_whiskerRight_assoc, H.act n γ,
      Category.assoc]
  σ n := by
    have e : ((Hom.app q n ▷ Δ[1]) ▷ Δ[1]) ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
        (fst _ _ ≫ snd _ _) = lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫
          ((Hom.app q n ▷ Δ[1]) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [comp_lift, whiskerRight_fst_assoc, whiskerRight_fst, whiskerRight_snd,
          lift_fst, lift_snd, lift_whiskerRight, Category.assoc]
    change (((Hom.app q n ▷ Δ[1]) ≫ (H.app n).h) ▷ Δ[1]) ≫ Y.σ n =
      _ ≫ (A.σ n ▷ Δ[1]) ≫ (Hom.app q (n + 1) ▷ Δ[1]) ≫ (H.app (n + 1)).h
    rw [comp_whiskerRight, Category.assoc, H.σ n, ← comp_whiskerRight_assoc (A.σ n), Hom.σ q n,
      comp_whiskerRight_assoc, reassoc_of% e]

def HomotopyClasses.postcomp (m : X ⟶ Y) : HomotopyClasses A X → HomotopyClasses A Y :=
  Quot.lift (fun f => Quot.mk _ (f ≫ m)) fun _ _ ⟨H⟩ => Quot.sound ⟨H.postcomp m⟩

def HomotopyClasses.precomp (q : A ⟶ X) : HomotopyClasses X Y → HomotopyClasses A Y :=
  Quot.lift (fun f => Quot.mk _ (q ≫ f)) fun _ _ ⟨H⟩ => Quot.sound ⟨H.precomp q⟩

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

def gradedSphere (n : ℤ) : C :=
  match n with
  | Int.ofNat 0 => S.sphere
  | Int.ofNat (k + 1) => S.free 0 (k + 1)
  | Int.negSucc k => S.free (k + 1) 0

def gradedNaiveFundamentalClass (n : ℤ) : (S.naive n).obj (S.gradedSphere n) :=
  match n with
  | Int.ofNat 0 => S.freeClass 0 0 S.sphere S.sphereIso.hom
  | Int.ofNat (k + 1) => S.naiveFundamentalClass 0 (k + 1)
  | Int.negSucc k => S.naiveFundamentalClass (k + 1) 0

def gradedFundamentalClass (n : ℤ) : (S.trueHomotopy n).obj (S.gradedSphere n) :=
  (S.comparison n).app _ (S.gradedNaiveFundamentalClass n)

variable {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

noncomputable abbrev trueHomotopyLift (n : ℤ) : D ⥤ AddCommGrpCat.{w} :=
  Localization.lift (S.trueHomotopy n) (fun X Y f hf => S.isIso_naive n (S.Q.map f)
    (S.stableEquivalence_Q f hf) (S.isOmegaSpectrum_Q X) (S.isOmegaSpectrum_Q Y)) L

noncomputable instance liftingTrueHomotopy (n : ℤ) :
    Localization.Lifting L S.stableEquivalence (S.trueHomotopy n) (S.trueHomotopyLift L n) :=
  Localization.liftingLift _ _ _

noncomputable def evalFundamentalClass (n : ℤ) {X : C} (α : L.obj (S.gradedSphere n) ⟶ L.obj X) :
    (S.trueHomotopy n).obj X :=
  (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy n)
      (S.trueHomotopyLift L n)).hom.app
    X ((S.trueHomotopyLift L n).map α ((Localization.Lifting.iso L S.stableEquivalence
      (S.trueHomotopy n) (S.trueHomotopyLift L n)).inv.app _ (S.gradedFundamentalClass n)))

class FreeRepresentable : Prop where
  freeClass_injective_Q (m n : ℕ) {X : C} (hX : S.IsOmegaSpectrum X) (f g : S.free m n ⟶ X) :
    S.freeClass m n X f = S.freeClass m n X g →
      S.stableEquivalence.Q.map f = S.stableEquivalence.Q.map g
  Q_map_surjective_free (m n : ℕ) {X : C} (hX : S.IsOmegaSpectrum X) :
    Function.Surjective (fun f : S.free m n ⟶ X => S.stableEquivalence.Q.map f)

noncomputable def evalAt (d : ℤ) {A X : C} (x : (S.trueHomotopy d).obj A)
    (α : L.obj A ⟶ L.obj X) : (S.trueHomotopy d).obj X :=
  (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy d)
      (S.trueHomotopyLift L d)).hom.app
    X ((S.trueHomotopyLift L d).map α ((Localization.Lifting.iso L S.stableEquivalence
      (S.trueHomotopy d) (S.trueHomotopyLift L d)).inv.app _ x))

theorem evalAt_comp_map (d : ℤ) {A X Y : C} (x : (S.trueHomotopy d).obj A)
    (α : L.obj A ⟶ L.obj X) (g : X ⟶ Y) :
    S.evalAt L d x (α ≫ L.map g) = (S.trueHomotopy d).map g (S.evalAt L d x α) := by
  have h := ConcreteCategory.congr_hom ((Localization.Lifting.iso L S.stableEquivalence
    (S.trueHomotopy d) (S.trueHomotopyLift L d)).hom.naturality g)
    ((S.trueHomotopyLift L d).map α ((Localization.Lifting.iso L S.stableEquivalence
      (S.trueHomotopy d) (S.trueHomotopyLift L d)).inv.app _ x))
  simp only [Functor.comp_map, ConcreteCategory.comp_apply] at h
  simp only [evalAt, Functor.map_comp, ConcreteCategory.comp_apply]
  exact h

theorem evalAt_id (d : ℤ) {A : C} (x : (S.trueHomotopy d).obj A) :
    S.evalAt L d x (𝟙 (L.obj A)) = x := by
  simp only [evalAt, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app (Localization.Lifting.iso L
    S.stableEquivalence (S.trueHomotopy d) (S.trueHomotopyLift L d)) A) x

theorem evalAt_map (d : ℤ) {A X : C} (x : (S.trueHomotopy d).obj A) (f : A ⟶ X) :
    S.evalAt L d x (L.map f) = (S.trueHomotopy d).map f x := by
  rw [← Category.id_comp (L.map f), S.evalAt_comp_map, S.evalAt_id]

theorem map_eq_of_Q_map_eq {A X : C} (f g : A ⟶ X)
    (h : S.stableEquivalence.Q.map f = S.stableEquivalence.Q.map g) : L.map f = L.map g := by
  refine (Localization.uniq L S.stableEquivalence.Q S.stableEquivalence).functor.map_injective ?_
  rw [← cancel_mono ((Localization.compUniqFunctor L S.stableEquivalence.Q
    S.stableEquivalence).hom.app X)]
  have h₁ := (Localization.compUniqFunctor L S.stableEquivalence.Q
    S.stableEquivalence).hom.naturality f
  have h₂ := (Localization.compUniqFunctor L S.stableEquivalence.Q
    S.stableEquivalence).hom.naturality g
  simp only [Functor.comp_map] at h₁ h₂
  rw [h₁, h₂, h]

theorem exists_map_eq {A X : C}
    (hs : Function.Surjective (fun f : A ⟶ X => S.stableEquivalence.Q.map f))
    (α : L.obj A ⟶ L.obj X) : ∃ f : A ⟶ X, L.map f = α := by
  let E := Localization.uniq L S.stableEquivalence.Q S.stableEquivalence
  let e := Localization.compUniqFunctor L S.stableEquivalence.Q S.stableEquivalence
  obtain ⟨f, hf⟩ := hs (e.inv.app A ≫ E.functor.map α ≫ e.hom.app X)
  refine ⟨f, E.functor.map_injective ?_⟩
  rw [← cancel_mono (e.hom.app X)]
  have h₁ := e.hom.naturality f
  simp only [Functor.comp_map] at h₁ hf
  rw [h₁, hf, Iso.hom_inv_id_app_assoc]

theorem evalAt_bijective_of_free [S.FreeRepresentable] (m k : ℕ) {A X : C} (e : S.free m k ≅ A)
    (hX : S.IsOmegaSpectrum X) :
    Function.Bijective (S.evalAt L ((k : ℤ) - m) (X := X)
      ((S.comparison _).app A (S.freeClass m k A e.hom))) := by
  have hc : IsIso ((S.comparison ((k : ℤ) - m)).app X) :=
    S.isIso_naive _ (S.η.app X) (S.stableEquivalence_η X) hX (S.isOmegaSpectrum_Q X)
  have hcb := ConcreteCategory.bijective_of_isIso ((S.comparison ((k : ℤ) - m)).app X)
  have hkey : ∀ f : A ⟶ X, S.evalAt L ((k : ℤ) - m)
      ((S.comparison _).app A (S.freeClass m k A e.hom)) (L.map f) =
        (S.comparison _).app X (S.freeClass m k X (e.hom ≫ f)) := fun f => by
    rw [S.evalAt_map, S.freeClass_comp]
    exact (ConcreteCategory.congr_hom ((S.comparison _).naturality f) _).symm
  have hall : ∀ α : L.obj A ⟶ L.obj X, ∃ f : A ⟶ X, L.map f = α := fun α => by
    obtain ⟨g, hg⟩ := S.exists_map_eq L (FreeRepresentable.Q_map_surjective_free m k hX)
      (L.map e.hom ≫ α)
    refine ⟨e.inv ≫ g, ?_⟩
    rw [L.map_comp, hg, ← Category.assoc, ← L.map_comp, e.inv_hom_id, L.map_id,
      Category.id_comp]
  refine ⟨fun α β hαβ => ?_, fun y => ?_⟩
  · obtain ⟨f, rfl⟩ := hall α
    obtain ⟨g, rfl⟩ := hall β
    rw [hkey, hkey] at hαβ
    have h₁ := S.map_eq_of_Q_map_eq L _ _
      (FreeRepresentable.freeClass_injective_Q m k hX _ _ (hcb.1 hαβ))
    rw [L.map_comp, L.map_comp] at h₁
    exact (cancel_epi (L.map e.hom)).1 h₁
  · obtain ⟨z, rfl⟩ := hcb.2 y
    obtain ⟨g, rfl⟩ := S.freeClass_surjective m k hX z
    exact ⟨L.map (e.inv ≫ g), by rw [hkey, Iso.hom_inv_id_assoc]⟩

theorem evalAt_bijective_of_Q (d : ℤ) {A : C} (x : (S.trueHomotopy d).obj A) (X : C)
    (h : Function.Bijective (S.evalAt L d x (X := S.Q.obj X))) :
    Function.Bijective (S.evalAt L d x (X := X)) := by
  have hL : IsIso (L.map (S.η.app X)) :=
    Localization.inverts L S.stableEquivalence _ (S.stableEquivalence_η X)
  have hF : IsIso ((S.trueHomotopy d).map (S.η.app X)) :=
    S.isIso_naive d _ (S.stableEquivalence_Q _ (S.stableEquivalence_η X))
      (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)
  have hpost : Function.Bijective (fun α : L.obj A ⟶ L.obj X => α ≫ L.map (S.η.app X)) :=
    ⟨fun α β hαβ => (cancel_mono (L.map (S.η.app X))).1 hαβ,
      fun β => ⟨β ≫ inv (L.map (S.η.app X)), by simp⟩⟩
  have heq : (S.evalAt L d x (X := S.Q.obj X)) ∘
      (fun α : L.obj A ⟶ L.obj X => α ≫ L.map (S.η.app X)) =
        ((S.trueHomotopy d).map (S.η.app X)) ∘ (S.evalAt L d x (X := X)) :=
    funext fun α => S.evalAt_comp_map L d x α _
  refine (Function.Bijective.of_comp_iff'
    (ConcreteCategory.bijective_of_isIso ((S.trueHomotopy d).map (S.η.app X))) _).1 ?_
  rw [← heq]
  exact h.comp hpost

theorem evalFundamentalClass_bijective [S.FreeRepresentable] (n : ℤ) (X : C) :
    Function.Bijective (S.evalFundamentalClass L n (X := X)) := by
  refine S.evalAt_bijective_of_Q L n (S.gradedFundamentalClass n) X ?_
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact S.evalAt_bijective_of_free L 0 0 S.sphereIso (S.isOmegaSpectrum_Q X)
    | succ k =>
      exact S.evalAt_bijective_of_free L 0 (k + 1) (Iso.refl _) (S.isOmegaSpectrum_Q X)
  | negSucc k => exact S.evalAt_bijective_of_free L (k + 1) 0 (Iso.refl _) (S.isOmegaSpectrum_Q X)

noncomputable def comparisonMorphism [S.FreeRepresentable] (n : ℤ) :
    L.obj (S.gradedSphere (1 + n)) ⟶ L.obj (S.susp.obj (S.gradedSphere n)) :=
  (Equiv.ofBijective _ (S.evalFundamentalClass_bijective L (1 + n) _)).symm
    ((S.trueSusp n).app _ (S.gradedFundamentalClass n))

end SymmetricSpectrum.HomotopySetting
