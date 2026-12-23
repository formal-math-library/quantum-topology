import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Descent of compactness and generation along the atlas of a quotient stack

Let `q : X → X/G` be the atlas of a quotient by an affine group and `A = q_* 𝟙`, so that
`q_* q^* M = M ⊗ A`. In characteristic zero the trivial representation has a finite resolution by
cofree comodules, so the unit lies in the thick envelope of the objects `W ⊗ A`; consequently an
object is compact as soon as its pullback is. The regular representation lies in the localising
closure of the finite-dimensional ones, so generators of `X` pulled back from `X/G`, twisted by
duals of these, generate `X/G`. No embedding of `G` in a general linear group and no base change
along `X/G → BG` is used.

The statements are for triangulated monoidal categories `C`, `D` and an adjunction `q ⊣ qs`.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

universe w v u v₂ u₂

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An additive functor carries the restriction to finitely many summands to the restriction. -/
lemma sigmaRestrict_sigmaComparison {D : Type u₂} [Category.{v₂} D] [Preadditive D] (H : C ⥤ D)
    [H.Additive] {J : Type w} (Y : J → C) [HasCoproduct Y] [HasCoproduct fun j => H.obj (Y j)]
    (s : Finset J) :
    sigmaRestrict (fun j => H.obj (Y j)) s ≫ sigmaComparison H Y =
      sigmaComparison H Y ≫ H.map (sigmaRestrict Y s) := by
  refine Sigma.hom_ext _ _ fun j => ?_
  rw [ι_comp_sigmaComparison_assoc, ← H.map_comp]
  by_cases h : j ∈ s
  · rw [reassoc_of% ι_sigmaRestrict_of_mem _ h, ι_comp_sigmaComparison,
      ι_sigmaRestrict_of_mem Y h]
  · rw [reassoc_of% ι_sigmaRestrict_of_notMem _ h, zero_comp, ι_sigmaRestrict_of_notMem Y h,
      H.map_zero]

/-- Every map from `X` into the value of `E` at a coproduct only sees finitely many summands. -/
def FinitelySupported (X : C) (E : C ⥤ C) : Prop :=
  ∀ ⦃J : Type w⦄ (Y : J → C) [HasCoproduct Y] (f : X ⟶ E.obj (∐ Y)),
    ∃ s : Finset J, f ≫ E.map (sigmaRestrict Y s) = f

/-- If the left adjoint sends `X` to a compact object, then the composite of the right adjoint
with a coproduct preserving functor is finitely supported at `X`. -/
lemma finitelySupported_of_adjunction {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [HasCoproducts.{w} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (H : C ⥤ D) [H.Additive]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {E : C ⥤ C} (e : H ⋙ R ≅ E) {X : C}
    (hX : factorsFiniteSums.{w} D (L.obj X)) : FinitelySupported.{w} X E := by
  intro J Y _ f
  let g : L.obj X ⟶ H.obj (∐ Y) := (adj.homEquiv _ _).symm (f ≫ e.inv.app _)
  obtain ⟨s, hs⟩ := hX (fun j => H.obj (Y j)) (g ≫ inv (sigmaComparison H Y))
  refine ⟨s, ?_⟩
  have hg : g ≫ H.map (sigmaRestrict Y s) = g := by
    have h := congrArg (· ≫ sigmaComparison H Y) hs
    simpa [Category.assoc, sigmaRestrict_sigmaComparison] using h
  have h := congrArg (adj.homEquiv _ _) hg
  rw [adj.homEquiv_naturality_right] at h
  have hf : adj.homEquiv _ _ g = f ≫ e.inv.app _ := Equiv.apply_symm_apply _ _
  rw [hf, Category.assoc] at h
  have hn : R.map (H.map (sigmaRestrict Y s)) ≫ e.hom.app _ =
      e.hom.app _ ≫ E.map (sigmaRestrict Y s) := e.hom.naturality _
  simpa [hn] using congrArg (· ≫ e.hom.app _) h

variable [HasShift C ℤ]

/-- The second variables `I` such that the functors `M ↦ T M I⟦n⟧` are finitely supported at `X`. -/
def supportedVariables (T : C ⥤ C ⥤ C) (X : C) : ObjectProperty C :=
  fun I => ∀ n : ℤ, FinitelySupported.{w} X (T.flip.obj (I⟦n⟧))

variable {T : C ⥤ C ⥤ C} {X : C}

omit [HasShift C ℤ] in
/-- Being finitely supported passes to retracts of the second variable. -/
lemma finitelySupported_of_retract {I I' : C} (r : Retract I I')
    (h : FinitelySupported.{w} X (T.flip.obj I')) : FinitelySupported.{w} X (T.flip.obj I) := by
  intro J Y _ f
  obtain ⟨s, hs⟩ := h Y (f ≫ (T.obj (∐ Y)).map r.i)
  refine ⟨s, ?_⟩
  have h' := congrArg (· ≫ (T.obj (∐ Y)).map r.r) hs
  dsimp at h' ⊢
  simpa only [Category.assoc, ← NatTrans.naturality, ← Functor.map_comp_assoc, r.retract,
    ← Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using h'

instance : (supportedVariables.{w} T X).IsStableUnderRetracts where
  of_retract r h n := finitelySupported_of_retract (r.map (shiftFunctor C n)) (h n)

instance : (supportedVariables.{w} T X).IsClosedUnderIsomorphisms where
  of_iso i h n := finitelySupported_of_retract ((shiftFunctor C n).mapIso i.symm).retract (h n)

instance : (supportedVariables.{w} T X).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun I h n =>
    finitelySupported_of_retract ((shiftFunctorAdd C m n).app I).symm.retract (h (m + n))⟩

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ M, (T.obj M).CommShift ℤ] [∀ M, (T.obj M).IsTriangulated]

instance : (supportedVariables.{w} T X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n J Y _ f =>
    ⟨∅, ((T.obj (∐ Y)).map_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))).eq_of_tgt _ _⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun Δ hΔ h₁ h₃ n J Y _ => by
    classical
    let Δ' := (Triangle.shiftFunctor C n).obj Δ
    have hΔ' : Δ' ∈ distTriang C := Triangle.shift_distinguished Δ hΔ n
    suffices ∀ f : X ⟶ (T.obj (∐ Y)).obj Δ'.obj₂,
        ∃ s, f ≫ (T.map (sigmaRestrict Y s)).app Δ'.obj₂ = f from this
    intro f
    obtain ⟨s, hs⟩ := h₃ n Y (f ≫ (T.obj (∐ Y)).map Δ'.mor₂)
    let e : Finset J → (T.obj (∐ Y) ⟶ T.obj (∐ Y)) := fun s => T.map (sigmaRestrict Y s)
    replace hs : (f ≫ (T.obj (∐ Y)).map Δ'.mor₂) ≫ (e s).app Δ'.obj₃ =
      f ≫ (T.obj (∐ Y)).map Δ'.mor₂ := hs
    obtain ⟨a, ha⟩ : ∃ a : X ⟶ (T.obj (∐ Y)).obj Δ'.obj₁,
        f - f ≫ (e s).app Δ'.obj₂ = a ≫ (T.obj (∐ Y)).map Δ'.mor₁ :=
      Triangle.coyoneda_exact₂ _ ((T.obj (∐ Y)).map_distinguished _ hΔ')
      (f - f ≫ (e s).app Δ'.obj₂) (by
        change (f - f ≫ (e s).app Δ'.obj₂) ≫ (T.obj (∐ Y)).map Δ'.mor₂ = 0
        rw [Preadditive.sub_comp, Category.assoc, ← (e s).naturality, ← Category.assoc, hs,
          sub_self])
    obtain ⟨t, ht⟩ := h₁ n Y a
    replace ht : a ≫ (e t).app Δ'.obj₁ = a := ht
    have hmono {s t : Finset J} (h : s ⊆ t) (I : C) : (e s).app I ≫ (e t).app I = (e s).app I := by
      have h' : sigmaRestrict Y s ≫ sigmaRestrict Y t = sigmaRestrict Y s := by
        conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Category.assoc, ι_sigmaRestrict_of_mem Y (h hj)]
      rw [← NatTrans.comp_app, ← T.map_comp, h']
    refine ⟨s ∪ t, ?_⟩
    have ha' : (a ≫ (T.obj (∐ Y)).map Δ'.mor₁) ≫ (e (s ∪ t)).app Δ'.obj₂ =
        a ≫ (T.obj (∐ Y)).map Δ'.mor₁ := by
      conv_lhs => rw [← ht]
      rw [Category.assoc, (e (s ∪ t)).naturality, Category.assoc,
        reassoc_of% (hmono (Finset.subset_union_right (s₁ := s)) Δ'.obj₁), reassoc_of% ht]
    have hf : f = f ≫ (e s).app Δ'.obj₂ + a ≫ (T.obj (∐ Y)).map Δ'.mor₁ := by
      rw [← ha, add_sub_cancel]
    calc f ≫ (e (s ∪ t)).app Δ'.obj₂
        = (f ≫ (e s).app Δ'.obj₂ + a ≫ (T.obj (∐ Y)).map Δ'.mor₁) ≫
            (e (s ∪ t)).app Δ'.obj₂ := congrArg (· ≫ _) hf
      _ = f ≫ (e s).app Δ'.obj₂ + a ≫ (T.obj (∐ Y)).map Δ'.mor₁ := by
          rw [Preadditive.add_comp, ha', Category.assoc, hmono Finset.subset_union_left]
      _ = f := hf.symm

/-- The second variables `I` such that no shifted map `X ⟶ T M I⟦n⟧` is non-zero. -/
def orthogonalVariables (T : C ⥤ C ⥤ C) (M X : C) : ObjectProperty C :=
  fun I => ∀ (n : ℤ) (f : X ⟶ (T.obj M).obj (I⟦n⟧)), f = 0

/-- For compact `X` the orthogonal variables form a localising subcategory. -/
lemma isLocalizing_orthogonalVariables [HasCoproducts.{w} C] (M : C)
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (T.obj M)]
    (hX : factorsFiniteSums.{w} C X) : (orthogonalVariables T M X).IsLocalizing.{w} where
  exists_zero := ⟨0, isZero_zero C, fun n _ =>
    ((T.obj M).map_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))).eq_of_tgt _ _⟩
  of_iso i h n f := by
    rw [← cancel_mono ((T.obj M).map (i.inv⟦n⟧' )), zero_comp]
    exact h n _
  isStableUnderShiftBy m := ⟨fun I h n f => by
    rw [← cancel_mono ((T.obj M).map ((shiftFunctorAdd C m n).inv.app I)), zero_comp]
    exact h (m + n) _⟩
  toIsTriangulatedClosed₂ :=
    have : (orthogonalVariables T M X).IsClosedUnderIsomorphisms :=
      ⟨fun i h n f => by
        rw [← cancel_mono ((T.obj M).map (i.inv⟦n⟧' )), zero_comp]
        exact h n _⟩
    .mk' fun Δ hΔ h₁ h₃ n f => by
      obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _
        ((T.obj M).map_distinguished _ (Triangle.shift_distinguished Δ hΔ n)) f (h₃ n _)
      rw [ha, show a = 0 from h₁ n a]
      exact zero_comp
  isClosedUnderCoproducts J := ⟨fun Z ⟨hZ⟩ n f => by
    have hc := isColimitOfPreserves (shiftFunctor C n ⋙ T.obj M) hZ.isColimit
    let F := hZ.diag ⋙ shiftFunctor C n ⋙ T.obj M
    let Y : J → C := fun j => F.obj ⟨j⟩
    let i : F ≅ Discrete.functor Y := Discrete.natIsoFunctor
    let e : _ ≅ ∐ Y := hc.coconePointsIsoOfNatIso (colimit.isColimit _) i
    obtain ⟨s, hs⟩ := hX Y (f ≫ e.hom)
    rw [← cancel_mono e.hom, zero_comp]
    have hz : (f ≫ e.hom) ≫ sigmaRestrict Y s = 0 := by
      rw [sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : (f ≫ e.hom) ≫ sigmaProj Y j = 0 := hZ.prop_diag_obj ⟨j⟩ n _
      rw [← Category.assoc, h0, zero_comp]
    exact hs.symm.trans hz⟩

omit [HasZeroObject C] [Pretriangulated C] in
/-- A map out of a shift vanishes if its transpose into the shift of the target does. -/
lemma shiftHom_eq_zero {X Y : C} {n : ℤ} (f : X⟦n⟧ ⟶ Y)
    (h : (shiftShiftNeg X n).inv ≫ f⟦-n⟧' = 0) : f = 0 := by
  apply (shiftFunctor C (-n)).map_injective
  rw [Functor.map_zero]
  exact (cancel_epi (shiftShiftNeg X n).inv).1 (h.trans comp_zero.symm)

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ (W : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight W)]
  [HasCoproducts.{w} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasCoproducts.{w} D]
  {q : C ⥤ D} [q.Additive] {qs : D ⥤ C} (adj : q ⊣ qs) {A : C} (proj : q ⋙ qs ≅ tensorRight A)
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) q]

include adj proj

variable [(tensorRight A).CommShift ℤ]

omit [HasCoproducts.{w} C] in
/-- If the unit lies in the thick envelope of the objects `W ⊗ A`, an object whose pullback is
compact is compact. -/
theorem factorsFiniteSums_of_pullback
    (hone : ObjectProperty.triangEnvelope (fun I : C => ∃ W, Nonempty (I ≅ W ⊗ A)) (𝟙_ C))
    (hX : factorsFiniteSums.{w} D (q.obj X)) : factorsFiniteSums.{w} C X := by
  let : ∀ M, ((curriedTensor C).obj M).CommShift ℤ := fun M =>
    inferInstanceAs ((tensorLeft M).CommShift ℤ)
  have : ∀ M, ((curriedTensor C).obj M).IsTriangulated := fun M => (inferInstance :
    (tensorLeft M).IsTriangulated)
  have hA : ∀ W : C, FinitelySupported.{w} X ((curriedTensor C).flip.obj (W ⊗ A)) := fun W =>
    finitelySupported_of_adjunction adj (tensorRight W ⋙ q)
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (tensorRight W) proj ≪≫
        (NatIso.ofComponents (fun M => α_ M W A) (fun f => associator_naturality_left f W A) :
          tensorRight W ⋙ tensorRight A ≅ (curriedTensor C).flip.obj (W ⊗ A))) hX
  have h1 : supportedVariables.{w} (curriedTensor C) X (𝟙_ C) := by
    refine ((ObjectProperty.triangEnvelope_le_iff _).2 ?_) _ hone
    rintro I ⟨W, ⟨i⟩⟩ n
    obtain ⟨W', ⟨i'⟩⟩ : ∃ W', Nonempty (I⟦n⟧ ≅ W' ⊗ A) :=
      ⟨W⟦n⟧, ⟨(shiftFunctor C n).mapIso i ≪≫ (((tensorRight A).commShiftIso n).app W).symm⟩⟩
    exact finitelySupported_of_retract i'.retract (hA W')
  intro J Y _ f
  obtain ⟨s, hs⟩ := h1 0 Y
    (f ≫ (ρ_ (∐ Y)).inv ≫ (∐ Y) ◁ (shiftFunctorZero C ℤ).inv.app (𝟙_ C))
  refine ⟨s, ?_⟩
  have h := congrArg
    (· ≫ (∐ Y) ◁ (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ (ρ_ (∐ Y)).hom) hs
  dsimp at h
  simpa [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc] using h

variable [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [q.CommShift ℤ]
  [∀ (M : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

/-- Generation descends along the atlas: if the regular representation `A` lies in the localising
closure of a shift-stable family of dualisable objects `V a`, and the pullbacks of the `G k` are
compact and detect zero objects, then the objects `G k ⊗ Vd a` detect zero objects. -/
theorem isZero_of_twists
    (hone : ObjectProperty.triangEnvelope (fun I : C => ∃ W, Nonempty (I ≅ W ⊗ A)) (𝟙_ C))
    (hcons : ∀ M : C, IsZero (q.obj M) → IsZero M) {κ ι : Type*} (G : κ → C) (V Vd : ι → C)
    [∀ a, ExactPairing (Vd a) (V a)] (hV : ∀ a (n : ℤ), ∃ b, Nonempty ((V a)⟦n⟧ ≅ V b))
    (hA : ObjectProperty.localizingClosure.{w} (fun I => ∃ a, Nonempty (I ≅ V a)) A)
    (hG : ∀ k, factorsFiniteSums.{w} D (q.obj (G k)))
    (hgen : ∀ N : D, (∀ k (n : ℤ) (f : (q.obj (G k))⟦n⟧ ⟶ N), f = 0) → IsZero N) {M : C}
    (hM : ∀ k a (n : ℤ) (f : (G k ⊗ Vd a)⟦n⟧ ⟶ M), f = 0) : IsZero M := by
  let : ∀ M, ((curriedTensor C).obj M).CommShift ℤ := fun M =>
    inferInstanceAs ((tensorLeft M).CommShift ℤ)
  have : ∀ M, ((curriedTensor C).obj M).IsTriangulated := fun M => (inferInstance :
    (tensorLeft M).IsTriangulated)
  have : ∀ (M : C) (J : Type w),
      PreservesColimitsOfShape (Discrete J) ((curriedTensor C).obj M) := fun M J =>
    (inferInstance : PreservesColimitsOfShape (Discrete J) (tensorLeft M))
  -- no map from a shift of `G k` reaches `M ⊗ V`, hence none reaches `M ⊗ A`
  have hzero : ∀ (m : ℤ) k a (f : G k ⟶ M⟦m⟧ ⊗ V a), f = 0 := fun m k a f => by
    refine (tensorRightHomEquiv (G k) (Vd a) (V a) (M⟦m⟧)).symm.injective ?_
    have h : ∀ g : G k ⊗ Vd a ⟶ M⟦m⟧, g = 0 := fun g => by
      have h0 := hM k a (-m) (g⟦-m⟧' ≫ (shiftShiftNeg M m).hom)
      apply (shiftFunctor C (-m)).map_injective
      rw [Functor.map_zero]
      exact (cancel_mono (shiftShiftNeg M m).hom).1 (h0.trans zero_comp.symm)
    rw [h ((tensorRightHomEquiv (G k) (Vd a) (V a) (M⟦m⟧)).symm f),
      h ((tensorRightHomEquiv (G k) (Vd a) (V a) (M⟦m⟧)).symm 0)]
  have hA' : ∀ (m : ℤ) k (f : G k ⟶ M⟦m⟧ ⊗ A), f = 0 := fun m k f => by
    have h : orthogonalVariables (curriedTensor C) (M⟦m⟧) (G k) A :=
      hA _ (isLocalizing_orthogonalVariables _
        (factorsFiniteSums_of_pullback adj proj hone (hG k))) fun I ⟨a, ⟨i⟩⟩ n g => by
        obtain ⟨b, ⟨j⟩⟩ := hV a n
        have h0 := hzero m k b (g ≫ M⟦m⟧ ◁ ((shiftFunctor C n).mapIso i ≪≫ j).hom)
        exact (cancel_mono (M⟦m⟧ ◁ ((shiftFunctor C n).mapIso i ≪≫ j).hom)).1
          (h0.trans zero_comp.symm)
    exact (cancel_mono (M⟦m⟧ ◁ (shiftFunctorZero C ℤ).inv.app A)).1
      ((h 0 _).trans zero_comp.symm)
  refine hcons M (hgen _ fun k n f => ?_)
  refine shiftHom_eq_zero (C := D) f ?_
  have h : ∀ g : q.obj (G k) ⟶ q.obj (M⟦-n⟧), g = 0 := fun g => by
    apply (adj.homEquiv _ _).injective
    refine (cancel_mono (proj.hom.app (M⟦-n⟧))).1 ?_
    exact (hA' (-n) k _).trans (hA' (-n) k _).symm
  exact (cancel_mono ((q.commShiftIso (-n)).inv.app M)).1 ((h _).trans zero_comp.symm)

end Monoidal

end DerivedGeometry.PerfectStacks
