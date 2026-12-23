/-
Maps out of a resolved object when the cochains are exact above a stage.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteTotalisationColimit
import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisationOfResolution
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Maps out of a resolved object

The totalisation tower of a resolution of `x` depends functorially on the target.  If its cochains
are exact above a stage, the maps out of `x` into translates keep every filtered colimit that the
maps out of the terms keep.

## Main results

* `DerivedGeometry.SupportConditions.TotalisationTower.nonempty_isColimit_hom`
-/

universe w v v' u u'

noncomputable section

open CategoryTheory Limits Pretriangulated Opposite

namespace DerivedGeometry.SupportConditions.TotalisationTower

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {J : Type w} {E : J → Type u'} [∀ j, Category.{v'} (E j)] [∀ j, Preadditive (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, HasShift (E j) ℤ]
  [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] [∀ j, Pretriangulated (E j)]
  {G : ∀ j, S ⥤ E j} [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]
  {x : S} {P : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ x}
  (R : ResolutionTower G P x d e)

omit [HasZeroObject S] [Pretriangulated S] in
/-- Translating commutes with maps of targets. -/
theorem shiftHom_comp {A F F' : S} (φ : F ⟶ F') (i : ℤ) (f : A ⟶ F⟦i⟧) :
    shiftHom F' i (f ≫ φ⟦i⟧' ) = shiftHom F i f ≫ φ⟦i + 1⟧' := by
  change (f ≫ φ⟦i⟧' )⟦(1 : ℤ)⟧' ≫ _ = (f⟦(1 : ℤ)⟧' ≫ _) ≫ _
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ ((shiftFunctorAdd' S i 1 (i + 1) rfl).inv.naturality φ)

/-- The tower as a functor of the target. -/
def ofResolutionFunctor : S ⥤ TotalisationTower.{v} where
  obj F := ofResolution R F
  map φ :=
    { onC := fun _ i => Preadditive.rightComp _ (φ⟦i + 1⟧' )
      onT := fun _ i => Preadditive.rightComp _ (φ⟦i + 1⟧' )
      r_onT := fun _ _ _ => (Category.assoc _ _ _).symm
      a_onC := fun _ _ _ => (Category.assoc _ _ _).symm
      δ_onT := fun s i f =>
        (congrArg (R.q s ≫ ·) (shiftHom_comp φ (i + 1) f)).trans (Category.assoc _ _ _).symm }
  map_id F := Hom.ext
    (funext fun _ => funext fun i => AddMonoidHom.ext fun f =>
      (congrArg (f ≫ ·) ((shiftFunctor S (i + 1)).map_id F)).trans (Category.comp_id f))
    (funext fun _ => funext fun i => AddMonoidHom.ext fun f =>
      (congrArg (f ≫ ·) ((shiftFunctor S (i + 1)).map_id F)).trans (Category.comp_id f))
  map_comp φ ψ := Hom.ext
    (funext fun _ => funext fun i => AddMonoidHom.ext fun f =>
      (congrArg (f ≫ ·) ((shiftFunctor S (i + 1)).map_comp φ ψ)).trans (Category.assoc _ _ _).symm)
    (funext fun _ => funext fun i => AddMonoidHom.ext fun f =>
      (congrArg (f ≫ ·) ((shiftFunctor S (i + 1)).map_comp φ ψ)).trans (Category.assoc _ _ _).symm)

omit [∀ j, (G j).IsTriangulated] [∀ j, Pretriangulated (E j)] [∀ j, (G j).CommShift ℤ]
  [∀ j, HasZeroObject (E j)] [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive]
  [∀ j, Preadditive (E j)] [∀ j, HasShift (E j) ℤ] in
/-- Reading maps out of a term as cochains is natural in the target. -/
theorem termCochain_comp {F F' : S} (φ : F ⟶ F') (s : ℕ) (i j : ℤ) (h : j + (s : ℤ) = i)
    (f : P s ⟶ F⟦j⟧) :
    termCochain R s i j h (f ≫ φ⟦j⟧' ) =
      ((ofResolutionFunctor R).map φ).onC s i (termCochain R s i j h f) := by
  change shiftHom F' i ((f ≫ φ⟦j⟧' )⟦(s : ℤ)⟧' ≫ _) = shiftHom F i _ ≫ φ⟦i + 1⟧'
  rw [← shiftHom_comp]
  refine congrArg _ ?_
  rw [Functor.map_comp, Category.assoc]
  exact (congrArg _ ((shiftFunctorAdd' S j (s : ℤ) i h).inv.naturality φ)).trans
    (Category.assoc _ _ _).symm

omit [∀ j, (G j).IsTriangulated] [∀ j, Pretriangulated (E j)] [∀ j, (G j).CommShift ℤ]
  [∀ j, HasZeroObject (E j)] [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive]
  [∀ j, Preadditive (E j)] [∀ j, HasShift (E j) ℤ] in
/-- The cochains are exact above a stage when the maps out of the terms killed by the
differential come from the term before. -/
theorem isExactAbove_ofResolution (hd : ∀ n, d (n + 1) ≫ d n = 0) {N : ℕ} {F : S}
    (h : ∀ s (j : ℤ), N ≤ s → ∀ f : P (s + 1) ⟶ F⟦j⟧, d (s + 1) ≫ f = 0 → ∃ g, d s ≫ g = f) :
    (ofResolution R F).IsExactAbove N := by
  intro s i hs c
  obtain ⟨f, rfl⟩ := (bijective_termCochain R (s + 1) (i + 1) (i - s) (by omega)).2 c
  refine ⟨fun hc => ?_, ?_⟩
  · rw [d_termCochain, neg_eq_zero] at hc
    obtain ⟨g, rfl⟩ := h s (i - s) hs f
      ((bijective_termCochain R (s + 1 + 1) (i + 1 + 1) (i - s) (by omega)).1
        (hc.trans (map_zero _).symm))
    exact ⟨-termCochain R s i (i - s) (by omega) g, by rw [map_neg, d_termCochain, neg_neg]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := (bijective_termCochain R s i (i - s) (by omega)).2 c
    rw [d_termCochain] at hc
    have hdd : d (s + 1) ≫ d s ≫ g = 0 := by rw [← Category.assoc, hd, zero_comp]
    rw [← hc, map_neg, d_termCochain, neg_neg, hdd, map_zero]

variable [HasColimitsOfShape (Discrete ℕ) S] [∀ j, PreservesColimitsOfShape (Discrete ℕ) (G j)]
  (hG : ∀ {A B : S} (f : A ⟶ B), (∀ j, IsIso ((G j).map f)) → IsIso f)
include hG

/-- The projections are natural in the target. -/
theorem π_comp {F F' : S} (φ : F ⟶ F') (s : ℕ) (i : ℤ) (g : x ⟶ F⟦i⟧) :
    (ofResolutionLimit R F' hG).π s i (g ≫ φ⟦i⟧' ) =
      ((ofResolutionFunctor R).map φ).onT s i ((ofResolutionLimit R F hG).π s i g) :=
  (congrArg (R.γ s ≫ ·) (shiftHom_comp φ i g)).trans (Category.assoc _ _ _).symm

omit hG [HasColimitsOfShape (Discrete ℕ) S] [∀ j, PreservesColimitsOfShape (Discrete ℕ) (G j)]
  [∀ j, (G j).IsTriangulated] [∀ j, Pretriangulated (E j)] [∀ j, (G j).CommShift ℤ]
  [∀ j, HasZeroObject (E j)] [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive]
  [∀ j, Preadditive (E j)] [∀ j, HasShift (E j) ℤ] in
/-- The cochains of a cocone of targets are colimits when the maps out of the terms are. -/
theorem nonempty_isColimit_cochainFunctor {K : Type v} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ S} (c : Cocone D) (hc : ∀ (n : ℕ) (j : ℤ), Nonempty (IsColimit
      ((shiftFunctor S j ⋙ preadditiveCoyoneda.obj (op (P n))).mapCocone c))) (s : ℕ) (i : ℤ) :
    Nonempty (IsColimit
      ((cochainFunctor s i).mapCocone ((ofResolutionFunctor R).mapCocone c))) := by
  rw [nonempty_isColimit_iff_exists]
  have h : i - (s : ℤ) + (s : ℤ) = i := by omega
  obtain ⟨hs, hz⟩ := (nonempty_isColimit_iff_exists _).1 (hc s (i - s))
  refine ⟨fun z => ?_, fun k z hk => ?_⟩
  · obtain ⟨f, rfl⟩ := (bijective_termCochain R s i (i - s) h).2 z
    obtain ⟨k, g, hg⟩ := hs f
    exact ⟨k, termCochain R s i (i - s) h g,
      (termCochain_comp R (c.ι.app k) s i (i - s) h g).symm.trans (congrArg _ hg)⟩
  · obtain ⟨f, rfl⟩ := (bijective_termCochain R (F := D.obj k) s i (i - s) h).2 z
    obtain ⟨m, a, ha⟩ := hz k f ((bijective_termCochain R s i (i - s) h).1
      ((termCochain_comp R (c.ι.app k) s i (i - s) h f).trans (hk.trans (map_zero _).symm)))
    exact ⟨m, a, (termCochain_comp R (D.map a) s i (i - s) h f).symm.trans
      ((congrArg _ ha).trans (map_zero _))⟩

/-- Maps out of the resolved object keep the filtered colimits that maps out of the terms keep,
when the cochains are exact above a stage. -/
theorem nonempty_isColimit_hom {K : Type v} [SmallCategory K] [IsFiltered K] {D : K ⥤ S}
    (c : Cocone D) (hc : ∀ (n : ℕ) (j : ℤ), Nonempty (IsColimit
      ((shiftFunctor S j ⋙ preadditiveCoyoneda.obj (op (P n))).mapCocone c)))
    {N : ℕ} (hD : ∀ k, (ofResolution R (D.obj k)).IsExactAbove N)
    (hpt : (ofResolution R c.pt).IsExactAbove N) (i : ℤ) :
    Nonempty (IsColimit ((shiftFunctor S i ⋙ preadditiveCoyoneda.obj (op x)).mapCocone c)) := by
  have hst := nonempty_isColimit_stage _ (nonempty_isColimit_cochainFunctor R c hc)
  exact nonempty_isColimit_of_range_le _ (hst N i) (hst (N + 1) i) _
    (fun k => (ofResolutionLimit R (D.obj k) hG).π N i) ((ofResolutionLimit R c.pt hG).π N i)
    (fun a g => π_comp R hG (D.map a) N i g) (fun k g => π_comp R hG (c.ι.app k) N i g)
    (fun k => (ofResolutionLimit R _ hG).injective_π (hD k) i)
    ((ofResolutionLimit R _ hG).injective_π hpt i)
    (fun k => ((ofResolutionLimit R _ hG).range_π_eq (hD k) i).ge)
    ((ofResolutionLimit R _ hG).range_π_eq hpt i).le

end DerivedGeometry.SupportConditions.TotalisationTower
