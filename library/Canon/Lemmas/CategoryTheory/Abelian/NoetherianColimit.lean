import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.EffaceableExt
import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSerre
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Generator.Basic

/-!
# Extensions of noetherian objects and filtered colimits

Let `C` be a Grothendieck abelian category in which the noetherian objects separate morphisms.  Then
the morphisms and the extensions from a noetherian object commute with filtered colimits.
-/

universe w w' v u

namespace CategoryTheory

open Limits Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let `P` be a class of objects that is closed under extensions and separates morphisms. Every
epimorphism onto a noetherian object stays one on some object in `P`. -/
theorem exists_epi_of_isSeparating {P : ObjectProperty C} [P.ContainsZero]
    [P.IsClosedUnderExtensions] (h : P.IsSeparating) {Z X : C} [IsNoetherianObject X] (p : Z ⟶ X)
    [Epi p] : ∃ (G : C) (q : G ⟶ Z), P G ∧ Epi (q ≫ p) := by
  obtain ⟨G₀, hG₀, hPG₀⟩ := P.exists_prop_of_containsZero
  obtain ⟨_, ⟨G, q, hG, rfl⟩, hmax⟩ := (wellFounded_gt (α := Subobject X)).has_min
    {A | ∃ (G : C) (q : G ⟶ Z), P G ∧ A = imageSubobject (q ≫ p)} ⟨_, G₀, 0, hPG₀, rfl⟩
  refine ⟨G, q, hG,
    Preadditive.epi_of_cokernel_zero (zero_of_epi_comp p (h _ _ fun G' hG' u => ?_))⟩
  have hle : imageSubobject (q ≫ p) ≤ imageSubobject (biprod.desc u q ≫ p) := by
    have : q ≫ p = biprod.inr ≫ biprod.desc u q ≫ p := by simp
    rw [this]
    exact imageSubobject_comp_le _ _
  have heq := eq_of_le_of_not_lt hle (hmax _ ⟨G' ⊞ G, biprod.desc u q, P.prop_biprod hG' hG, rfl⟩)
  have hu : (imageSubobject (q ≫ p)).Factors (u ≫ p) := by
    have : u ≫ p = biprod.inl ≫ biprod.desc u q ≫ p := by simp
    rw [heq, this]
    exact imageSubobject_factors_comp_self (f := biprod.desc u q ≫ p) biprod.inl
  rw [comp_zero, ← Category.assoc, ← Subobject.factorThru_arrow _ _ hu, Category.assoc,
    imageSubobject_arrow_comp_eq_zero (cokernel.condition (q ≫ p)), comp_zero]

/-- If the noetherian objects separate morphisms, every epimorphism onto a noetherian object stays
one on some noetherian object. -/
theorem exists_isNoetherianObject_epi (h : (isNoetherianObject (C := C)).IsSeparating) {Z X : C}
    [IsNoetherianObject X] (p : Z ⟶ X) [Epi p] :
    ∃ (G : C) (q : G ⟶ Z), IsNoetherianObject G ∧ Epi (q ≫ p) :=
  let ⟨G, q, hG, hq⟩ := exists_epi_of_isSeparating h p
  ⟨G, q, ⟨hG⟩, hq⟩

/-- If a filtered family of morphisms to a noetherian object is jointly epimorphic, one of them is
an epimorphism. -/
theorem exists_epi_of_isNoetherianObject {J : Type*} [Category* J] [IsFiltered J] {X : C}
    [IsNoetherianObject X] {F : J ⥤ C} (f : ∀ j, F.obj j ⟶ X)
    (hf : ∀ {i j : J} (u : i ⟶ j), F.map u ≫ f j = f i)
    (h : ∀ {T : C} (t : X ⟶ T), (∀ j, f j ≫ t = 0) → t = 0) : ∃ j, Epi (f j) := by
  have : Nonempty J := IsFiltered.nonempty
  obtain ⟨_, ⟨j, rfl⟩, hmax⟩ := (wellFounded_gt (α := Subobject X)).has_min
    (Set.range fun j => imageSubobject (f j)) (Set.range_nonempty _)
  refine ⟨j, Preadditive.epi_of_cokernel_zero (h _ fun i => ?_)⟩
  have hle {i j : J} (u : i ⟶ j) : imageSubobject (f i) ≤ imageSubobject (f j) := by
    rw [← hf u]
    exact imageSubobject_comp_le _ _
  have hi : (imageSubobject (f j)).Factors (f i) := by
    have := eq_of_le_of_not_lt (hle (IsFiltered.rightToMax i j)) (hmax _ ⟨_, rfl⟩)
    rw [this]
    refine Subobject.factors_of_le _ (hle (IsFiltered.leftToMax i j)) ?_
    simpa using imageSubobject_factors_comp_self (f := f i) (𝟙 _)
  rw [← Subobject.factorThru_arrow _ _ hi, Category.assoc,
    imageSubobject_arrow_comp_eq_zero (cokernel.condition _), comp_zero]

variable [IsGrothendieckAbelian.{w} C] {J : Type w} [SmallCategory J] [IsFiltered J] {Y : J ⥤ C}
  {c : Cocone Y} (hc : IsColimit c) {X : C} [IsNoetherianObject X]

include hc

open IsGrothendieckAbelian.IsPresentable in
/-- A morphism from a noetherian object that vanishes in a filtered colimit vanishes at some
stage. -/
theorem exists_comp_map_eq_zero_of_isNoetherianObject {i : J} (f : X ⟶ Y.obj i)
    (hf : f ≫ c.ι.app i = 0) : ∃ (j : J) (u : i ⟶ j), f ≫ Y.map u = 0 := by
  obtain ⟨j, hj⟩ := exists_epi_of_isNoetherianObject (F := kernel (injectivity₀.g f))
    (fun j => (kernel.ι (injectivity₀.g f)).app j) (fun u => by simp) fun t ht => by
      have := injectivity₀.epi_f hc hf
      refine zero_of_epi_comp (injectivity₀.f f) (colimit.hom_ext fun j => ?_)
      rw [comp_zero, ← Category.assoc, injectivity₀.hf]
      exact ht j
  refine ⟨j.right, j.hom, zero_of_epi_comp ((kernel.ι (injectivity₀.g f)).app j) ?_⟩
  exact NatTrans.congr_app (kernel.condition (injectivity₀.g f)) j

open IsGrothendieckAbelian.IsPresentable in
/-- If the noetherian objects separate morphisms, a morphism from a noetherian object to a filtered
colimit comes from some stage. -/
theorem exists_comp_ι_eq_of_isNoetherianObject (h : (isNoetherianObject (C := C)).IsSeparating)
    (f : X ⟶ c.pt) : ∃ (j : J) (g : X ⟶ Y.obj j), g ≫ c.ι.app j = f := by
  let P := pullback c.ι ((Functor.const J).map f)
  obtain ⟨j, hj⟩ := exists_epi_of_isNoetherianObject (F := P)
    (fun j => (pullback.snd c.ι ((Functor.const J).map f)).app j) (fun u => by simp [P])
    fun t ht => by
      have := surjectivity.epi_f hc f
      refine zero_of_epi_comp (surjectivity.f f) (colimit.hom_ext fun j => ?_)
      rw [comp_zero, ← Category.assoc, surjectivity.hf]
      exact ht j
  obtain ⟨G, q, hG, hq⟩ := exists_isNoetherianObject_epi h (X := X)
    ((pullback.snd c.ι ((Functor.const J).map f)).app j)
  let a : G ⟶ Y.obj j := q ≫ (pullback.fst c.ι ((Functor.const J).map f)).app j
  let b : G ⟶ X := q ≫ (pullback.snd c.ι ((Functor.const J).map f)).app j
  have hb : Epi b := hq
  have hab : a ≫ c.ι.app j = b ≫ f := by
    have := NatTrans.congr_app (pullback.condition (f := c.ι) (g := (Functor.const J).map f)) j
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) this).trans (Category.assoc _ _ _).symm)
  have : IsNoetherianObject (kernel b) := isNoetherianObject_of_mono (kernel.ι b)
  obtain ⟨k, u, hu⟩ := exists_comp_map_eq_zero_of_isNoetherianObject hc (kernel.ι b ≫ a)
    (by rw [Category.assoc, hab, kernel.condition_assoc, zero_comp])
  rw [Category.assoc] at hu
  refine ⟨k, Abelian.epiDesc b (a ≫ Y.map u) hu, ?_⟩
  rw [← cancel_epi b, Abelian.comp_epiDesc_assoc, Category.assoc, c.w, hab]

variable [HasExt.{w'} C]

omit [IsGrothendieckAbelian.{w} C] [IsFiltered J] hc in
/-- If the noetherian objects separate morphisms, an extension class of positive degree from a
noetherian object comes from the kernel of an epimorphism from a noetherian object. -/
theorem exists_extClass_comp_eq (h : (isNoetherianObject (C := C)).IsSeparating) {Z : C} {n : ℕ}
    (x : Ext.{w'} X Z (n + 1)) : ∃ (G : C) (g : G ⟶ X) (_ : Epi g), IsNoetherianObject G ∧
      ∃ y : Ext.{w'} (kernel g) Z n,
        (FurtherTheory.shortExact_kernel g).extClass.comp y (add_comm 1 n) = x := by
  obtain ⟨Z, p, hp, hx⟩ := FurtherTheory.exists_epi_comp_eq_zero x
  obtain ⟨G, q, hG, hq⟩ := exists_isNoetherianObject_epi h p
  refine ⟨G, q ≫ p, hq, hG, Ext.contravariant_sequence_exact₃ (FurtherTheory.shortExact_kernel _)
    _ _ ?_ _⟩
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hx, Ext.comp_zero]

/-- **Extensions of a noetherian object commute with filtered colimits**, if the noetherian objects
separate morphisms: every class comes from some stage, and a class that vanishes in the colimit
vanishes at some stage. -/
theorem exists_ext_of_isNoetherianObject (h : (isNoetherianObject (C := C)).IsSeparating) (n : ℕ) :
    (∀ x : Ext.{w'} X c.pt n, ∃ (j : J) (y : Ext.{w'} X (Y.obj j) n),
      y.comp (Ext.mk₀ (c.ι.app j)) (add_zero n) = x) ∧
    ∀ {i : J} (x : Ext.{w'} X (Y.obj i) n), x.comp (Ext.mk₀ (c.ι.app i)) (add_zero n) = 0 →
      ∃ (j : J) (u : i ⟶ j), x.comp (Ext.mk₀ (Y.map u)) (add_zero n) = 0 := by
  induction n generalizing X with
  | zero =>
    refine ⟨fun x => ?_, fun {i} x hx => ?_⟩
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨j, g, rfl⟩ := exists_comp_ι_eq_of_isNoetherianObject hc h f
      exact ⟨j, Ext.mk₀ g, Ext.mk₀_comp_mk₀ _ _⟩
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at hx
      obtain ⟨j, u, hu⟩ := exists_comp_map_eq_zero_of_isNoetherianObject hc f hx
      exact ⟨j, u, by rw [Ext.mk₀_comp_mk₀, hu, Ext.mk₀_zero]⟩
  | succ n ih =>
    refine ⟨fun x => ?_, fun {i} x hx => ?_⟩
    · obtain ⟨G, g, _, _, y, rfl⟩ := exists_extClass_comp_eq h x
      have : IsNoetherianObject (kernel g) := isNoetherianObject_of_mono (kernel.ι g)
      obtain ⟨j, z, rfl⟩ := (ih (X := kernel g)).1 y
      exact ⟨j, (FurtherTheory.shortExact_kernel g).extClass.comp z (add_comm 1 n),
        Ext.comp_assoc_of_third_deg_zero _ _ _ _⟩
    · obtain ⟨G, g, _, _, y, rfl⟩ := exists_extClass_comp_eq h x
      have : IsNoetherianObject (kernel g) := isNoetherianObject_of_mono (kernel.ι g)
      rw [Ext.comp_assoc_of_third_deg_zero] at hx
      obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ _ _ _ _ hx
      obtain ⟨j, t, rfl⟩ := (ih (X := G)).1 z
      have comp {a b : J} (u : a ⟶ b) {S : C} (s : Ext.{w'} S (Y.obj a) n) {d : C}
          (v : Y.obj b ⟶ d) : (s.comp (Ext.mk₀ (Y.map u)) (add_zero n)).comp (Ext.mk₀ v)
            (add_zero n) = s.comp (Ext.mk₀ (Y.map u ≫ v)) (add_zero n) := by
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
      have sub_comp {S T Z : C} (a b : Ext.{w'} S T n) (v : T ⟶ Z) :
          (a - b).comp (Ext.mk₀ v) (add_zero n) =
            a.comp (Ext.mk₀ v) (add_zero n) - b.comp (Ext.mk₀ v) (add_zero n) := by
        rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, ← sub_eq_add_neg]
      obtain ⟨l, u, hu⟩ := (ih (X := kernel g)).2
        (y.comp (Ext.mk₀ (Y.map (IsFiltered.leftToMax i j))) (add_zero n) -
          (Ext.mk₀ (kernel.ι g)).comp
            (t.comp (Ext.mk₀ (Y.map (IsFiltered.rightToMax i j))) (add_zero n)) (zero_add n)) (by
        rw [sub_comp, comp, c.w, Ext.comp_assoc_of_third_deg_zero, comp, c.w, sub_eq_zero]
        exact hz.symm)
      refine ⟨l, IsFiltered.leftToMax i j ≫ u, ?_⟩
      rw [sub_comp, comp, ← Y.map_comp, Ext.comp_assoc_of_third_deg_zero, comp, ← Y.map_comp,
        sub_eq_zero] at hu
      rw [Ext.comp_assoc_of_third_deg_zero, hu]
      exact (FurtherTheory.shortExact_kernel g).extClass_comp_assoc _

end CategoryTheory
