import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Embeddings into direct images of injective objects

Let exact functors `r w` from a triangulated category with a t-structure have right adjoints `g w`.
An object is local for a finite set of these functors if it receives no maps from the objects
which they send to zero.  Local objects in degrees at least zero embed into finite sums of objects
`g w I`, so that the cone is of the same kind.

## Main definition

* `CategoryTheory.Triangulated.jointKernel r l`: the objects which finitely many functors send to
  zero.

## Main results

* `CategoryTheory.Triangulated.ge_cone_of_comp`: cones in degrees at least zero.
* `CategoryTheory.Triangulated.exists_embedding_of_adjunctions`: embeddings of local objects.
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If the first map of the triangle of a truncation is zero, then so is the truncation. -/
theorem isZero_of_le_of_ge {t : TStructure C} {Z Y Y' : C} {a : Z ⟶ Y} {b : Y ⟶ Y'}
    {c : Y' ⟶ Z⟦(1 : ℤ)⟧} (hT : Triangle.mk a b c ∈ distTriang C) (ha : a = 0) (hZ : t.le (-1) Z)
    (hY' : t.ge 0 Y') : IsZero Z := by
  obtain ⟨g, hg⟩ : ∃ g : Z⟦(1 : ℤ)⟧ ⟶ Y', 𝟙 _ = g ≫ c := Triangle.coyoneda_exact₁ _ hT (𝟙 _) (by
    show 𝟙 _ ≫ a⟦1⟧' = 0
    rw [ha, Functor.map_zero, comp_zero])
  refine (IsZero.iff_id_eq_zero _).2 ((shiftFunctor C (1 : ℤ)).map_injective ?_)
  rw [Functor.map_id, Functor.map_zero, hg, t.zero_of_isLE_of_isGE g (-2) 0 (by lia)
    ⟨t.le_shift (-1) 1 (-2) (by lia) _ hZ⟩ ⟨hY'⟩, zero_comp]

/-- The cone of a map to an object in degrees at least zero is in these degrees if the cone of its
composite with another map is. -/
theorem ge_cone_of_comp {t : TStructure C} {X E Y E' Y' : C} {f : X ⟶ E} {p : E ⟶ Y}
    {q : Y ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f p q ∈ distTriang C) (hE : t.ge 0 E) {k : E ⟶ E'}
    {p' : E' ⟶ Y'} {q' : Y' ⟶ X⟦(1 : ℤ)⟧} (hT' : Triangle.mk (f ≫ k) p' q' ∈ distTriang C)
    (hY' : t.ge 0 Y') : t.ge 0 Y := by
  refine ((t.isGE_iff_orthogonal (-1) 0 (by lia) _).2 fun N u hN => ?_).ge
  have hq : q ≫ f⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  obtain ⟨v, hv⟩ : ∃ v : N ⟶ Y', u ≫ q = v ≫ q' := Triangle.coyoneda_exact₁ _ hT' _ (by
    show (u ≫ q) ≫ (f ≫ k)⟦1⟧' = 0
    rw [Functor.map_comp, assoc, reassoc_of% hq, zero_comp, comp_zero])
  obtain ⟨v', hv'⟩ : ∃ v' : N ⟶ E, u = v' ≫ p := Triangle.coyoneda_exact₃ _ hT u (by
    show u ≫ q = 0
    rw [hv, t.zero_of_isLE_of_isGE v (-1) 0 (by lia) hN ⟨hY'⟩, zero_comp])
  rw [hv', t.zero_of_isLE_of_isGE v' (-1) 0 (by lia) hN ⟨hE⟩, zero_comp]

variable {W : Type*} {B : W → Type*} [∀ w, Category* (B w)] [∀ w, Preadditive (B w)]
  [∀ w, HasZeroObject (B w)] [∀ w, HasShift (B w) ℤ] [∀ w (n : ℤ), (shiftFunctor (B w) n).Additive]
  [∀ w, Pretriangulated (B w)]

/-- The objects which the functors `r w`, `w ∈ l`, send to zero. -/
def jointKernel (r : ∀ w, C ⥤ B w) (l : Finset W) : ObjectProperty C :=
  fun Z => ∀ w ∈ l, IsZero ((r w).obj Z)

variable {r : ∀ w, C ⥤ B w}

instance (l : Finset W) : (jointKernel r l).IsClosedUnderIsomorphisms :=
  ⟨fun e h w hw => (h w hw).of_iso ((r w).mapIso e.symm)⟩

variable [∀ w, (r w).CommShift ℤ] [∀ w, (r w).IsTriangulated]

instance (l : Finset W) : (jointKernel r l).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun w _ => (r w).map_isZero (isZero_zero C)⟩
  isStableUnderShiftBy n := ⟨fun Z hZ w hw =>
    ((shiftFunctor (B w) n).map_isZero (hZ w hw)).of_iso (((r w).commShiftIso n).app Z)⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ w hw =>
    Triangle.isZero₂_of_isZero₁₃ _ ((r w).map_distinguished _ hT) (h₁ w hw) (h₃ w hw)

variable {g : ∀ w, B w ⥤ C} (adj : ∀ w, r w ⊣ g w) {s : TStructure C} {t : ∀ w, TStructure (B w)}
  (hle : ∀ w n X, s.le n X → (t w).le n ((r w).obj X))
  (hge : ∀ w n X, s.ge n X → (t w).ge n ((r w).obj X)) {I : ∀ w, ObjectProperty (B w)}
  (hI : ∀ w X, (t w).ge 0 X → ∃ (E Y : B w) (f : X ⟶ E) (p : E ⟶ Y) (q : Y ⟶ X⟦(1 : ℤ)⟧),
    I w E ∧ (t w).ge 0 E ∧ (t w).ge 0 Y ∧ Triangle.mk f p q ∈ distTriang (B w))

include adj hle hge hI in
/-- **Local objects embed into direct images of injective objects.** -/
theorem exists_embedding_of_adjunctions (l : Finset W) (J : ObjectProperty C)
    [J.IsClosedUnderIsomorphisms] [J.IsTriangulatedClosed₂] [J.ContainsZero]
    (hJ : ∀ w ∈ l, ∀ E, I w E → J ((g w).obj E)) {X : C} (hX : (jointKernel r l).rightOrthogonal X)
    (hX' : s.ge 0 X) :
    ∃ (E Y : C) (f : X ⟶ E) (p : E ⟶ Y) (q : Y ⟶ X⟦(1 : ℤ)⟧), J E ∧
      (jointKernel r l).rightOrthogonal Y ∧ s.ge 0 Y ∧ Triangle.mk f p q ∈ distTriang C := by
  classical
  have key (m : Finset W) (hm : m ⊆ l) : ∃ (E : C) (f : X ⟶ E), J E ∧
      (jointKernel r l).rightOrthogonal E ∧ s.ge 0 E ∧ ∀ w ∈ m, ∃ (E' Y : B w)
        (p : E' ⟶ Y) (q : Y ⟶ ((r w).obj X)⟦(1 : ℤ)⟧) (k : (r w).obj E ⟶ E'),
          (t w).ge 0 Y ∧ Triangle.mk ((r w).map f ≫ k) p q ∈ distTriang (B w) := by
    induction m using Finset.induction_on with
    | empty =>
      exact ⟨0, 0, J.prop_zero, ObjectProperty.prop_zero _, s.ge_of_isGE _ _, by simp⟩
    | insert w m hw ih =>
      obtain ⟨E₁, f₁, hJ₁, hl₁, hs₁, h₁⟩ := ih ((Finset.subset_insert w m).trans hm)
      have hwl : w ∈ l := hm (Finset.mem_insert_self w m)
      obtain ⟨E', Y, f', p, q, hE, hE', hY, hT⟩ := hI w _ (hge w 0 X hX')
      have hD := binaryBiproductTriangle_distinguished E₁ ((g w).obj E')
      refine ⟨E₁ ⊞ (g w).obj E', biprod.lift f₁ ((adj w).homEquiv _ _ f'),
        J.ext_of_isTriangulatedClosed₂ _ hD hJ₁ (hJ w hwl E' hE),
        ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hD hl₁ fun Z u hZ => ?_,
        (s.isGE₂ _ hD _ ⟨hs₁⟩ ((s.isGE_iff_orthogonal (-1) 0 (by lia) _).2 fun Z u hZ => ?_)).ge,
        fun w' hw' => ?_⟩
      · exact ((adj w).homEquiv Z E').symm.injective ((hZ w hwl).eq_of_src _ _)
      · have hZ' : (t w).IsLE ((r w).obj Z) (-1) := ⟨hle w _ _ hZ.le⟩
        exact ((adj w).homEquiv Z E').symm.injective
          (((t w).zero_of_isLE_of_isGE _ (-1) 0 (by lia) hZ' ⟨hE'⟩).trans
            ((t w).zero_of_isLE_of_isGE _ (-1) 0 (by lia) hZ' ⟨hE'⟩).symm)
      · obtain rfl | hw' := Finset.mem_insert.1 hw'
        · refine ⟨E', Y, p, q, (r w').map biprod.snd ≫ (adj w').counit.app E', hY, ?_⟩
          rw [← Functor.map_comp_assoc, biprod.lift_snd, ← (adj w').homEquiv_counit,
            Equiv.symm_apply_apply]
          exact hT
        · obtain ⟨E₂, Y₂, p₂, q₂, k, h₂, h₂'⟩ := h₁ w' hw'
          refine ⟨E₂, Y₂, p₂, q₂, (r w').map biprod.fst ≫ k, h₂, ?_⟩
          rwa [← Functor.map_comp_assoc, biprod.lift_fst]
  obtain ⟨E, f, hE, hE', hE'', h⟩ := key l subset_rfl
  obtain ⟨Y, p, q, hT⟩ := distinguished_cocone_triangle f
  have hY : (jointKernel r l).rightOrthogonal Y :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hX hE'
  have hY' (w) (hw : w ∈ l) : (t w).ge 0 ((r w).obj Y) := by
    obtain ⟨E₁, Y₁, p₁, q₁, k, h₁, h₁'⟩ := h w hw
    exact ge_cone_of_comp ((r w).map_distinguished _ hT) (hge w _ _ hE'') h₁' h₁
  obtain ⟨Z, Y', hZ, hY'', a, b, c, hT'⟩ := s.exists_triangle Y (-1) 0 (by lia)
  have h1 : jointKernel r l Z := fun w hw => by
    refine isZero_of_le_of_ge ((r w).map_distinguished _ hT') ?_ (hle w _ _ hZ) (hge w _ _ hY'')
    exact (t w).zero_of_isLE_of_isGE _ (-1) 0 (by lia) ⟨hle w _ _ hZ⟩ ⟨hY' w hw⟩
  have h2 : IsZero Z := isZero_of_le_of_ge hT' (hY a h1) hZ hY''
  exact ⟨E, Y, f, p, q, hE, hY, (s.isGE₂ _ hT' _ (s.isGE_of_isZero h2 _) ⟨hY''⟩).ge, hT⟩

end CategoryTheory.Triangulated
