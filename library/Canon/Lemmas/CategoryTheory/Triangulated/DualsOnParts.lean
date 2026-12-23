import Canon.Lemmas.CategoryTheory.Triangulated.InjectiveDimension
import Canon.Lemmas.CategoryTheory.Triangulated.LocalEmbedding

/-!
# Maps to duals on a part of a category

Let exact functors `r w` from a triangulated category with a t-structure have right adjoints `g w`.
A finite set `l` of these functors sees a part of the category, the quotient by the objects which
they send to zero.  If the direct images of injective objects are in bounded degrees on this part,
then the maps to the duals of bounded objects vanish there in high degrees, and the bound depends
only on the degrees of these objects.

## Main definition

* `CategoryTheory.Triangulated.toPart r l`: the part which the functors `r w`, `w ∈ l`, see.

## Main result

* `CategoryTheory.Triangulated.eq_zero_of_isCharacterDual`
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {W : Type*} {B : W → Type*} [∀ w, Category* (B w)] [∀ w, Preadditive (B w)]
  [∀ w, HasZeroObject (B w)] [∀ w, HasShift (B w) ℤ] [∀ w (n : ℤ), (shiftFunctor (B w) n).Additive]
  [∀ w, Pretriangulated (B w)]

/-- The part of the category which the functors `r w`, `w ∈ l`, see. -/
noncomputable abbrev toPart (r : ∀ w, C ⥤ B w) [∀ w, (r w).CommShift ℤ] [∀ w, (r w).IsTriangulated]
    (l : Finset W) : C ⥤ (jointKernel r l).trW.Localization :=
  (jointKernel r l).trW.Q

variable {r : ∀ w, C ⥤ B w} [∀ w, (r w).CommShift ℤ] [∀ w, (r w).IsTriangulated]
  {g : ∀ w, B w ⥤ C} (adj : ∀ w, r w ⊣ g w) {s : TStructure C} {t : ∀ w, TStructure (B w)}
  (hle : ∀ w n X, s.le n X → (t w).le n ((r w).obj X))
  (hge : ∀ w n X, s.ge n X → (t w).ge n ((r w).obj X)) {I : ∀ w, ObjectProperty (B w)}
  (hI : ∀ w X, (t w).ge 0 X → ∃ (E Y : B w) (f : X ⟶ E) (p : E ⟶ Y) (q : Y ⟶ X⟦(1 : ℤ)⟧),
    I w E ∧ (t w).ge 0 E ∧ (t w).ge 0 Y ∧ Triangle.mk f p q ∈ distTriang (B w))

include adj hle hge hI in
/-- **Maps to duals on a part.**  Let the part given by `l` cut every object `g w I` into an object
which is zero there and a local object in degrees at most `d`.  Let `Y` have no maps on the part to
local objects in degrees at most `-m`.  Let `T` be the dual of an object in degrees at most `b`
which is supported on some finite set of functors and bounded below.  Then `Y` has no maps on the
part to the translates of `T` by at least `m + d + b`. -/
theorem eq_zero_of_isCharacterDual (l : Finset W) {d : ℤ}
    (hloc : ∀ w E, I w E → ∃ (K F : C) (f : K ⟶ (g w).obj E) (p : (g w).obj E ⟶ F)
      (q : F ⟶ K⟦(1 : ℤ)⟧), jointKernel r l K ∧ (jointKernel r l).rightOrthogonal F ∧ s.le d F ∧
        Triangle.mk f p q ∈ distTriang C)
    {Y : C} {m : ℤ} (hY : ∀ F, (jointKernel r l).rightOrthogonal F → s.le 0 F → ∀ i ≥ m,
      ∀ u : (toPart r l).obj Y ⟶ (toPart r l).obj (F⟦i⟧), u = 0)
    {E : C} {b : ℤ} (hE : s.le b E)
    {l' : Finset W} (hl' : ∀ Z, jointKernel r l' Z → ∀ f : E ⟶ Z, f = 0)
    {n : ℤ} (hn : ∀ Z, s.le n Z → ∀ f : E ⟶ Z, f = 0)
    {T : C} {ε : (E ⟶ T) →+ AddCircle (1 : ℚ)} (hT : IsCharacterDual ε)
    {i : ℤ} (hi : m + d + b ≤ i) (u : (toPart r l).obj Y ⟶ (toPart r l).obj (T⟦i⟧)) : u = 0 := by
  let Φ (c : ℤ) : ObjectProperty C := fun T =>
    ∀ i ≥ c, ∀ u : (toPart r l).obj Y ⟶ (toPart r l).obj (T⟦i⟧), u = 0
  have h1 (c) : (Φ c).IsClosedUnderIsomorphisms := ⟨fun {T T'} a h i hi u => by
    rw [← cancel_mono ((toPart r l).map ((shiftFunctor C i).map a.inv)), zero_comp]
    exact h i hi _⟩
  have h2 (c) : (Φ c).IsStableUnderRetracts := ⟨fun {T T'} a h i hi u => by
    have h1 : (shiftFunctor C i).map a.i ≫ (shiftFunctor C i).map a.r = 𝟙 _ := by
      rw [← Functor.map_comp, a.retract, Functor.map_id]
    rw [← comp_id u, ← (toPart r l).map_id, ← h1, Functor.map_comp, ← assoc,
      h i hi (u ≫ (toPart r l).map ((shiftFunctor C i).map a.i)), zero_comp]⟩
  have h3 (c) : (Φ c).IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ i hi u => by
    obtain ⟨v, rfl⟩ := Triangle.coyoneda_exact₂ _ ((toPart r l).map_distinguished _
      (Triangle.shift_distinguished _ hT i)) u (h₃ i hi _)
    exact (congrArg (· ≫ _) (h₁ i hi v)).trans zero_comp
  have h4 (c) : (Φ c).ContainsZero := ⟨0, isZero_zero C, fun i _ u =>
    ((toPart r l).map_isZero ((shiftFunctor C i).map_isZero (isZero_zero C))).eq_of_tgt _ _⟩
  have h5 (w) (E') (hE' : I w E') : Φ (m + d) ((g w).obj E') := fun j hj u => by
    obtain ⟨K, F, f, p, q, hK, hF, hF', hD⟩ := hloc w E' hE'
    let x : ((g w).obj E')⟦j⟧ ⟶ F⟦j⟧ := ((Triangle.shiftFunctor C j).obj (Triangle.mk f p q)).mor₂
    have : IsIso ((toPart r l).map x) := Localization.inverts _ (jointKernel r l).trW _
      (((jointKernel r l).trW_iff_of_distinguished' _ (Triangle.shift_distinguished _ hD j)).2
        ((jointKernel r l).le_shift j _ hK))
    let a : F⟦j⟧ ≅ (F⟦d⟧)⟦j - d⟧ := (shiftFunctorAdd' C d (j - d) j (by ring)).app F
    rw [← cancel_mono ((toPart r l).map x), zero_comp, ← cancel_mono ((toPart r l).map a.hom),
      zero_comp]
    exact hY _ (ObjectProperty.le_shift _ d _ hF) (s.le_shift d d 0 (add_zero _) _ hF') _ (by lia) _
  refine prop_of_injectiveDimension (J := Φ (m + d)) (N := (jointKernel r l').rightOrthogonal)
    (fun X hX hX' => exists_embedding_of_adjunctions adj hle hge hI l' _ (fun w _ => h5 w) hX hX')
    (fun X n hX => ObjectProperty.le_shift _ n _ hX) (fun Z f hZ => hT.eq_zero f fun f' => ?_)
    ((s.isGE_iff_orthogonal n (n + 1) rfl _).2 fun Z f hZ => hT.eq_zero f fun f' => ?_).ge
    (fun Z _ hZ i hi => hT.eq_zero_of_ge hE hZ hi) (Φ (m + d + b)) (fun X hX j hj k hk v => ?_) i hi
    u
  · rw [hl' Z hZ f', zero_comp, map_zero]
  · rw [hn Z hZ.le f', zero_comp, map_zero]
  · let a : X⟦k - j⟧ ≅ (X⟦-j⟧)⟦k⟧ := (shiftFunctorAdd' C (-j) k (k - j) (by ring)).app X
    rw [← cancel_mono ((toPart r l).map a.inv), zero_comp]
    exact hX _ (by lia) _

end CategoryTheory.Triangulated
