import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Where a transformation of exact functors is invertible

Let `τ` be a natural transformation between triangulated functors, not assumed to be compatible
with the shifts. By the five lemma the objects all of whose shifts `τ` inverts form a
triangulated subcategory, closed under the coproducts which the functors preserve. So `τ` is
invertible as soon as it inverts the shifts of a family of compact generators. No compatibility
of the projection map or of a base change map with suspensions is then needed.

## Main results

* `CategoryTheory.NatTrans.shiftInvertible`: the objects all of whose shifts are inverted.
* `CategoryTheory.NatTrans.isIso_app_obj₂_of_exact`, `CategoryTheory.NatTrans.isIso_app_obj₂`:
  the five lemma.
* `CategoryTheory.NatTrans.isIso_app_of_compact_generators`: the criterion.
-/

universe w

namespace CategoryTheory.NatTrans

open Category Limits Pretriangulated Triangulated ZeroObject

variable {C D : Type*} [Category* C] [Category* D]
  [HasShift C ℤ] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (τ : F ⟶ G)

/-- The objects all of whose shifts are inverted by a natural transformation. -/
def shiftInvertible : ObjectProperty C := fun X => ∀ n : ℤ, IsIso (τ.app (X⟦n⟧))

omit [HasZeroObject C] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated] in
instance isClosedUnderIsomorphisms_shiftInvertible :
    τ.shiftInvertible.IsClosedUnderIsomorphisms where
  of_iso e h n := (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctor C n).mapIso e)).1 (h n)

omit [F.IsTriangulated] [G.IsTriangulated] in
/-- Exactness of the image of a distinguished triangle under a triangulated functor, at its
second object. -/
theorem exists_lift_of_comp_map_eq_zero (H : C ⥤ D) [H.CommShift ℤ] [H.IsTriangulated]
    {T : Triangle C} (hT : T ∈ distTriang C) {Z : D} (g : Z ⟶ H.obj T.obj₂)
    (hg : g ≫ H.map T.mor₂ = 0) : ∃ h : Z ⟶ H.obj T.obj₁, g = h ≫ H.map T.mor₁ :=
  Triangle.coyoneda_exact₂ _ (H.map_distinguished T hT) g hg

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated] in
/-- The five lemma for two additive functors which are exact on every distinguished triangle: its
middle object is inverted if the outer two and their neighbours in the long exact sequence are. -/
theorem isIso_app_obj₂_of_exact [F.Additive] [G.Additive]
    (hF : ∀ T ∈ distTriang C, ∀ {Z : D} (g : Z ⟶ F.obj T.obj₂), g ≫ F.map T.mor₂ = 0 →
      ∃ h : Z ⟶ F.obj T.obj₁, g = h ≫ F.map T.mor₁)
    (hG : ∀ T ∈ distTriang C, ∀ {Z : D} (g : Z ⟶ G.obj T.obj₂), g ≫ G.map T.mor₂ = 0 →
      ∃ h : Z ⟶ G.obj T.obj₁, g = h ≫ G.map T.mor₁)
    {T : Triangle C} (hT : T ∈ distTriang C)
    (h₀ : IsIso (τ.app (T.obj₃⟦(-1 : ℤ)⟧))) (h₁ : IsIso (τ.app T.obj₁))
    (h₃ : IsIso (τ.app T.obj₃)) (h₄ : IsIso (τ.app (T.obj₁⟦(1 : ℤ)⟧))) :
    IsIso (τ.app T.obj₂) := by
  refine isIso_of_yoneda_map_bijective _ fun Z => ⟨?_, ?_⟩
  · suffices h : ∀ g : Z ⟶ F.obj T.obj₂, g ≫ τ.app T.obj₂ = 0 → g = 0 by
      intro a b hab
      exact sub_eq_zero.1 (h _ (by rw [Preadditive.sub_comp]; exact sub_eq_zero.2 hab))
    intro g hg
    have hg₂ : g ≫ F.map T.mor₂ = 0 := by
      rw [← cancel_mono (τ.app T.obj₃), assoc, τ.naturality, ← assoc, hg, zero_comp, zero_comp]
    obtain ⟨a, rfl⟩ := hF _ hT g hg₂
    have ha : (a ≫ τ.app T.obj₁) ≫ G.map T.mor₁ = 0 := by
      rw [assoc, ← τ.naturality, ← assoc, hg]
    let m : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    obtain ⟨b, hb⟩ : ∃ b : Z ⟶ G.obj (T.obj₃⟦(-1 : ℤ)⟧), a ≫ τ.app T.obj₁ = b ≫ G.map m :=
      hG _ (inv_rot_of_distTriang _ hT) (a ≫ τ.app T.obj₁) ha
    have hab : a = (b ≫ inv (τ.app _)) ≫ F.map m := by
      rw [← cancel_mono (τ.app T.obj₁), hb, assoc, τ.naturality, assoc,
        IsIso.inv_hom_id_assoc]
    have hz : m ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT)
    rw [hab, assoc, ← F.map_comp, hz, F.map_zero, comp_zero]
  · intro g
    obtain ⟨a, ha⟩ : ∃ a : Z ⟶ F.obj T.obj₃, a ≫ τ.app T.obj₃ = g ≫ G.map T.mor₂ :=
      ⟨g ≫ G.map T.mor₂ ≫ inv (τ.app T.obj₃), by simp⟩
    have ha₃ : a ≫ F.map T.mor₃ = 0 := by
      rw [← cancel_mono (τ.app (T.obj₁⟦(1 : ℤ)⟧)), assoc, τ.naturality, ← assoc, ha, assoc,
        ← G.map_comp, comp_distTriang_mor_zero₂₃ _ hT, G.map_zero, comp_zero, zero_comp]
    obtain ⟨b, hb⟩ : ∃ b : Z ⟶ F.obj T.obj₂, a = b ≫ F.map T.mor₂ :=
      hF _ (rot_of_distTriang _ hT) a ha₃
    have hd : (g - b ≫ τ.app T.obj₂) ≫ G.map T.mor₂ = 0 := by
      rw [Preadditive.sub_comp, assoc, ← τ.naturality, ← assoc, ← hb, ha, sub_self]
    obtain ⟨c, hc⟩ := hG _ hT _ hd
    refine ⟨b + (c ≫ inv (τ.app T.obj₁)) ≫ F.map T.mor₁, ?_⟩
    change (b + _) ≫ τ.app T.obj₂ = g
    rw [Preadditive.add_comp, assoc, assoc, τ.naturality, IsIso.inv_hom_id_assoc, ← hc]
    abel

/-- The five lemma: the middle object of a distinguished triangle is inverted if the outer two
and their neighbours in the long exact sequence are. -/
theorem isIso_app_obj₂ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₀ : IsIso (τ.app (T.obj₃⟦(-1 : ℤ)⟧))) (h₁ : IsIso (τ.app T.obj₁))
    (h₃ : IsIso (τ.app T.obj₃)) (h₄ : IsIso (τ.app (T.obj₁⟦(1 : ℤ)⟧))) :
    IsIso (τ.app T.obj₂) :=
  τ.isIso_app_obj₂_of_exact (fun _ hT => exists_lift_of_comp_map_eq_zero F hT)
    (fun _ hT => exists_lift_of_comp_map_eq_zero G hT) hT h₀ h₁ h₃ h₄

/-- The objects all of whose shifts are inverted form a triangulated subcategory. -/
instance isTriangulated_shiftInvertible : τ.shiftInvertible.IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n =>
    ⟨0, (F.map_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))).eq_of_src _ _,
      (G.map_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))).eq_of_src _ _⟩⟩
  isStableUnderShiftBy m :=
    { le_shift := fun X h n =>
        (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C m n).app X)).1 (h (m + n)) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    have hS := Triangle.shift_distinguished T hT n
    refine τ.isIso_app_obj₂ hS ?_ (h₁ n) (h₃ n) ?_
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C n (-1)).app _)).1 (h₃ _)
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C n 1).app _)).1 (h₁ _)

omit [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [F.CommShift ℤ] [G.CommShift ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [F.IsTriangulated] [G.IsTriangulated] in
/-- The objects all of whose shifts are inverted are closed under the colimits of a shape which
both functors preserve. -/
theorem isClosedUnderColimitsOfShape_shiftInvertible (J : Type*) [Category* J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    τ.shiftInvertible.IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X hX n => ?_⟩
  obtain ⟨hX⟩ := hX
  let K := hX.diag ⋙ shiftFunctor C n
  have : ∀ j, IsIso (τ.app (K.obj j)) := fun j => hX.prop_diag_obj j n
  let α : K ⋙ F ⟶ K ⋙ G := Functor.whiskerLeft K τ
  have : ∀ j, IsIso (α.app j) := fun j => inferInstanceAs (IsIso (τ.app _))
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have hc := isColimitOfPreserves (shiftFunctor C n) hX.isColimit
  let h₁ := isColimitOfPreserves F hc
  let h₂ := isColimitOfPreserves G hc
  have h : τ.app (X⟦n⟧) = (h₁.coconePointsIsoOfNatIso h₂ (asIso α)).hom := by
    refine h₁.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact τ.naturality _
  rw [h]
  infer_instance

/-- A natural transformation of triangulated functors which preserve coproducts is invertible
as soon as it inverts all shifts of compact objects which detect zero objects. -/
theorem isIso_app_of_compact_generators [IsTriangulated C] [HasCoproducts.{w} C]
    [LocallySmall.{w} C] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] {ι : Type w} (S : ι → C)
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} C ((S i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hS : ∀ (i : ι) (n : ℤ), IsIso (τ.app ((S i)⟦n⟧))) (X : C) : IsIso (τ.app X) := by
  have := fun J : Type w => τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J)
  have h := CompactLocalizing.prop_of_compact_generators τ.shiftInvertible S hc hS hgen X 0
  exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero C ℤ).app X)).1 h

end CategoryTheory.NatTrans
