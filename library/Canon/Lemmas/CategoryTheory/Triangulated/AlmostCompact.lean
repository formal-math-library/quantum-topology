import Canon.Lemmas.CategoryTheory.Triangulated.GeneratedTStructure
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Objects that are compact for some coproducts

An object is compact for a class of objects if every map from it to a coproduct in this class
factors through finitely many summands.  Such objects are closed under extensions.  If a compact
object `O` generates the category, and the maps from its shifts to `O` and `X` are noetherian and
vanish in low degrees, then `X` is compact for the class of objects that are bounded for `O`.

## Main definitions and results

* `CategoryTheory.Triangulated.factorsSumsIn`
* `CategoryTheory.Triangulated.factorsSumsIn_of_isNoetherian`
-/

universe w v u

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

open CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The objects from which every map to a coproduct in a given class factors through finitely many
summands. -/
def factorsSumsIn (B : ObjectProperty C) : ObjectProperty C := fun X =>
  ∀ ⦃J : Type w⦄ (Y : J → C) [HasCoproduct Y], B (∐ Y) → ∀ f : X ⟶ ∐ Y,
    ∃ s : Finset J, f ≫ sigmaRestrict Y s = f

/-- The restriction to a finite set is not changed by the restriction to a larger one. -/
theorem sigmaRestrict_comp {J : Type*} (Y : J → C) [HasCoproduct Y] {s t : Finset J} (h : s ⊆ t) :
    sigmaRestrict Y s ≫ sigmaRestrict Y t = sigmaRestrict Y s := by
  conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j hj => by rw [Category.assoc, ι_sigmaRestrict_of_mem Y (h hj)]

variable [HasShift C ℤ]

/-- The objects without maps from the non-negative shifts of `O⟦l⟧`. -/
theorem orthogonalShifts_shift_iff {O N : C} {l : ℤ} :
    orthogonalShifts (fun _ : PUnit.{w + 1} => O⟦l⟧) N ↔ ∀ m ≥ l, ∀ f : O⟦m⟧ ⟶ N, f = 0 := by
  refine ⟨fun hN m hm f => ?_, fun hN _ n f => ?_⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - l by lia)
    rw [← cancel_epi ((shiftFunctorAdd' C l n m (by lia)).app O).inv, comp_zero]
    exact hN ⟨⟩ n _
  · rw [← cancel_epi ((shiftFunctorAdd' C l n (l + n) rfl).app O).hom, comp_zero]
    exact hN _ (by lia) _

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Maps from a shift of `O` to a shift of `X` vanish if maps from the difference do. -/
theorem eq_zero_of_shift {O X : C} {m n : ℤ} (h : ∀ f : O⟦m - n⟧ ⟶ X, f = 0) (f : O⟦m⟧ ⟶ X⟦n⟧) :
    f = 0 := by
  let e : O⟦m⟧ ≅ O⟦m - n⟧⟦n⟧ := (shiftFunctorAdd' C (m - n) n m (by lia)).app O
  obtain ⟨g, hg⟩ := (shiftFunctor C n).map_surjective (e.inv ≫ f)
  rw [h g, Functor.map_zero] at hg
  rw [← cancel_epi e.inv, ← hg, comp_zero]

section FiniteSums

variable {A Z : C} {J : Type*} [Finite J] [HasCoproduct fun _ : J => Z]

/-- Maps to the suspension of a finite sum are zero if their components are. -/
theorem eq_zero_of_comp_sigmaProj {g : A ⟶ (∐ fun _ : J => Z)⟦(1 : ℤ)⟧}
    (hg : ∀ j, g ≫ (sigmaProj (fun _ : J => Z) j)⟦(1 : ℤ)⟧' = 0) : g = 0 := by
  have := Fintype.ofFinite J
  have h : sigmaRestrict (fun _ : J => Z) Finset.univ = 𝟙 _ := Sigma.hom_ext _ _ fun j => by
    rw [ι_sigmaRestrict_of_mem _ (Finset.mem_univ j), Category.comp_id]
  rw [← Category.comp_id g, ← (shiftFunctor C (1 : ℤ)).map_id, ← h, sigmaRestrict, Functor.map_sum,
    Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Functor.map_comp, ← Category.assoc, hg, zero_comp]

/-- Noetherian maps to the suspension of a finite sum. -/
theorem isNoetherian_sigma_shift [IsNoetherian (End A)ᵐᵒᵖ (A ⟶ Z⟦(1 : ℤ)⟧)] :
    IsNoetherian (End A)ᵐᵒᵖ (A ⟶ (∐ fun _ : J => Z)⟦(1 : ℤ)⟧) :=
  let π (j : J) : (A ⟶ (∐ fun _ : J => Z)⟦(1 : ℤ)⟧) →ₗ[(End A)ᵐᵒᵖ] (A ⟶ Z⟦(1 : ℤ)⟧) :=
    ((preadditiveCoyonedaObj A).map
      ((shiftFunctor C (1 : ℤ)).map (sigmaProj (fun _ : J => Z) j))).hom
  isNoetherian_of_injective (LinearMap.pi π) ((injective_iff_map_eq_zero _).2 fun _ hg =>
    eq_zero_of_comp_sigmaProj fun j => congrFun hg j)

end FiniteSums

variable [HasZeroObject C] [Pretriangulated C]

/-- Noetherian maps from an object to the outer terms of a triangle. -/
theorem isNoetherian_of_triangle {A : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsNoetherian (End A)ᵐᵒᵖ (A ⟶ T.obj₁)) (h₃ : IsNoetherian (End A)ᵐᵒᵖ (A ⟶ T.obj₃)) :
    IsNoetherian (End A)ᵐᵒᵖ (A ⟶ T.obj₂) := by
  let F := preadditiveCoyonedaObj A
  have : IsNoetherian (End A)ᵐᵒᵖ (F.obj T.obj₁) := h₁
  have : IsNoetherian (End A)ᵐᵒᵖ (F.obj T.obj₃) := h₃
  refine isNoetherian_of_range_eq_ker (F.map T.mor₁).hom (F.map T.mor₂).hom
    (Submodule.ext fun f => ⟨?_, fun hf => ?_⟩)
  · rintro ⟨g, rfl⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero)
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f hf
    exact ⟨g, hg.symm⟩

/-- **Extensions**: if maps from the outer terms of a triangle factor through finitely many
summands, so do maps from the middle term. -/
theorem exists_comp_sigmaRestrict_of_triangle {J : Type*} {Y : J → C} [HasCoproduct Y]
    {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : ∀ f : T.obj₁ ⟶ ∐ Y, ∃ s : Finset J, f ≫ sigmaRestrict Y s = f)
    (h₃ : ∀ f : T.obj₃ ⟶ ∐ Y, ∃ s : Finset J, f ≫ sigmaRestrict Y s = f) (f : T.obj₂ ⟶ ∐ Y) :
    ∃ s : Finset J, f ≫ sigmaRestrict Y s = f := by
  classical
  obtain ⟨s, hs⟩ := h₁ (T.mor₁ ≫ f)
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT (f - f ≫ sigmaRestrict Y s) (by
    rw [Preadditive.comp_sub, ← Category.assoc, hs, sub_self])
  obtain ⟨t, ht⟩ := h₃ g
  refine ⟨s ∪ t, ?_⟩
  have h : (f - f ≫ sigmaRestrict Y s) ≫ sigmaRestrict Y (s ∪ t) = f - f ≫ sigmaRestrict Y s := by
    rw [hg, Category.assoc, comp_sigmaRestrict_mono Y Finset.subset_union_right ht]
  rwa [Preadditive.sub_comp, Category.assoc, sigmaRestrict_comp Y Finset.subset_union_left,
    sub_left_inj] at h

variable [HasCoproducts.{w} C] {O : C} (hO : factorsFiniteSums.{w} C O)
  (hdet : ∀ Z : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
  (hneg : ∀ n : ℤ, n < 0 → ∀ f : O⟦n⟧ ⟶ O, f = 0)

include hO hneg

/-- An object generated by `O⟦l⟧` is in high degrees. -/
theorem eq_zero_of_generated {A : C} {l : ℤ} (hA : generated (fun _ : PUnit.{w + 1} => O⟦l⟧) A)
    {m : ℤ} (hm : m < l) (f : O⟦m⟧ ⟶ A) : f = 0 := by
  let Q : ObjectProperty C := fun W => ∀ m < l, ∀ f : O⟦m⟧ ⟶ W, f = 0
  have hQ₀ : Q.IsClosedUnderIsomorphisms := ⟨fun e hX m hm f => by
    rw [← cancel_mono e.inv, hX m hm (f ≫ e.inv), zero_comp]⟩
  refine hA Q hQ₀ (.mk' fun T hT h₁ h₃ m hm f => ?_) (fun J => ?_)
    (fun Y hY m hm f => eq_zero_of_shift (hY (m - 1) (by lia)) f)
    (fun _ m hm f => eq_zero_of_shift (hneg (m - l) (by lia)) f) m hm f
  · obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f (h₃ m hm _)
    rw [h₁ m hm g, zero_comp]
  · refine ⟨fun X ⟨p⟩ => ?_⟩
    let Y (j : J) : C := p.diag.obj ⟨j⟩
    let e : ∐ Y ≅ X := (colimit.isColimit (Discrete.functor Y)).coconePointsIsoOfNatIso
      p.isColimit (Discrete.natIso fun _ => Iso.refl _)
    refine Q.prop_of_iso e fun m hm f => ?_
    obtain ⟨s, hs⟩ := (factorsFiniteSums.{w} C).le_shift m _ hO Y f
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Category.assoc, p.prop_diag_obj ⟨j⟩ m hm (f ≫ sigmaProj Y j), zero_comp]

variable [LocallySmall.{w} C]

include hdet

/-- Maps from an object in high degrees to an object in low degrees are zero, where the degrees are
measured by a compact generator without maps from its desuspensions. -/
theorem eq_zero_of_degrees {X N : C} {l : ℤ} (hX : ∀ m < l, ∀ f : O⟦m⟧ ⟶ X, f = 0)
    (hN : ∀ m ≥ l, ∀ f : O⟦m⟧ ⟶ N, f = 0) (f : X ⟶ N) : f = 0 := by
  let G : PUnit.{w + 1} → C := fun _ => O⟦l⟧
  obtain ⟨A, Z, a, b, c, hT, hA, hZ⟩ := exists_generated_triangle G
    (fun _ => (factorsFiniteSums.{w} C).le_shift l _ hO) X
  have hZ0 : IsZero Z := hdet Z fun m y => by
    by_cases hm : m < l
    · obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ hT y
        (eq_zero_of_generated hO hneg (generated_suspension G hA) hm _)
      exact (congrArg (· ≫ b) (hX m hm g)).trans zero_comp
    · exact orthogonalShifts_shift_iff.1 hZ m (not_lt.1 hm) y
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hT f (by
    have h : orthogonalShifts G N := orthogonalShifts_shift_iff.2 hN
    rw [orthogonalShifts_eq_rightOrthogonal] at h
    exact h (a ≫ f) hA)
  exact (congrArg (b ≫ ·) (hZ0.eq_of_src g 0)).trans comp_zero

/-- **Noetherian objects that are bounded below** are compact for the bounded objects. -/
theorem factorsSumsIn_of_isNoetherian
    (hOO : ∀ m n : ℤ, IsNoetherian (End (O⟦m⟧))ᵐᵒᵖ (O⟦m⟧ ⟶ O⟦n⟧)) {X : C} {l : ℤ}
    (hX : ∀ m < l, ∀ f : O⟦m⟧ ⟶ X, f = 0)
    (hX' : ∀ m : ℤ, IsNoetherian (End (O⟦m⟧))ᵐᵒᵖ (O⟦m⟧ ⟶ X)) :
    factorsSumsIn.{w} (fun N => ∃ b : ℤ, ∀ n, b < n → ∀ f : O⟦n⟧ ⟶ N, f = 0) X := by
  rintro J Y _ ⟨b, hb⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b < l + d := ⟨(b + 1 - l).toNat, by lia⟩
  induction d generalizing X l with
  | zero => exact fun f => ⟨∅, by
      rw [eq_zero_of_degrees hO hdet hneg hX (fun m hm => hb m (by lia)) f, zero_comp]⟩
  | succ d ih =>
    classical
    obtain ⟨s, hs⟩ := (hX' l).noetherian ⊤
    have := hasFiniteCoproducts_of_hasCoproducts.{w} C
    let q : (∐ fun _ : s => O⟦l⟧) ⟶ X := Sigma.desc fun f => f.1
    obtain ⟨X', a, δ, hT⟩ := distinguished_cocone_triangle q
    refine exists_comp_sigmaRestrict_of_triangle hT (fun f => ?_)
      (ih (l := l + 1) (fun m hm f => ?_) (fun m => ?_) (by lia))
    · choose t ht using fun j => (factorsFiniteSums.{w} C).le_shift l _ hO Y
        (Sigma.ι (fun _ : s => O⟦l⟧) j ≫ f)
      refine ⟨Finset.univ.biUnion t, Sigma.hom_ext _ _ fun j => ?_⟩
      exact (Category.assoc _ _ _).symm.trans (comp_sigmaRestrict_mono Y
        (Finset.subset_biUnion_of_mem t (Finset.mem_univ j)) (ht j))
    · obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ hT f (eq_zero_of_comp_sigmaProj fun j =>
        eq_zero_of_shift (eq_zero_of_shift (hneg (m - 1 - l) (by lia))) _)
      obtain hm | rfl := (Int.lt_add_one_iff.1 hm).lt_or_eq
      · exact (congrArg (· ≫ a) (hX m hm g)).trans zero_comp
      · let F := preadditiveCoyonedaObj (O⟦m⟧)
        have hq : (⊤ : Submodule (End (O⟦m⟧))ᵐᵒᵖ (O⟦m⟧ ⟶ X)) ≤ LinearMap.range (F.map q).hom :=
          hs ▸ Submodule.span_le.2 fun f hf =>
            ⟨Sigma.ι (fun _ : s => O⟦m⟧) ⟨f, hf⟩, Sigma.ι_desc _ _⟩
        obtain ⟨h, rfl⟩ := hq (show g ∈ _ from trivial)
        exact (Category.assoc _ _ _).trans
          ((congrArg (h ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero)
    · have h : IsNoetherian (End (O⟦m⟧))ᵐᵒᵖ (O⟦m⟧ ⟶ O⟦l⟧⟦(1 : ℤ)⟧) :=
        let F := preadditiveCoyonedaObj (O⟦m⟧)
        have : IsNoetherian (End (O⟦m⟧))ᵐᵒᵖ (F.obj (O⟦l + 1⟧)) := hOO m (l + 1)
        isNoetherian_of_linearEquiv (F.mapIso ((shiftFunctorAdd C l 1).app O)).toLinearEquiv
      exact isNoetherian_of_triangle (rot_of_distTriang _ hT) (hX' m) isNoetherian_sigma_shift

end CategoryTheory.Triangulated
