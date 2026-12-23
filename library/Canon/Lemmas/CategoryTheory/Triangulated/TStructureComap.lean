import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# The t-structure pulled back along a triangulated colocalisation

Let `F : D ⥤ C` be an exact functor of pretriangulated categories with a fully faithful right
adjoint `G`, and let `t` be a t-structure on `C`. Declaring an object of `D` to be `≤ n` when
its image is `≤ n` gives a t-structure on `D`; no presentability is needed, because the
truncation of `A` is the fibre of `A ⟶ G (τ≥ F A)`. An object is `≥ n` for it iff its image is
`≥ n` and the unit is invertible at it, so `F` is t-exact and restricts to an equivalence
between the bounded below objects.

This is the formal half of the comparison between ind-coherent sheaves with prescribed singular
support and quasi-coherent sheaves: `F` extends the inclusion of a small subcategory containing
a set of compact generators, and `G` is then fully faithful by `isIso_counit_of_bijective_map`.

## Main results

* `CategoryTheory.Triangulated.TStructure.comap`: the t-structure.
* `CategoryTheory.Triangulated.TStructure.comap_ge_iff`: its coconnective objects.
* `CategoryTheory.Triangulated.TStructure.isEquivalence_comapGEFunctor`,
  `CategoryTheory.Triangulated.TStructure.isEquivalence_comapPlusFunctor`: `F` is an
  equivalence on objects `≥ n`, and on bounded below objects.
* `CategoryTheory.Adjunction.isIso_counit_of_bijective_map`: the counit is invertible if some
  objects on which `F` is bijective on maps out detect isomorphisms in `C`.
-/

namespace CategoryTheory

open Category Limits Pretriangulated

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : D ⥤ C} {G : C ⥤ D}

/-- If `F` is bijective on maps out of each `s i` and the objects `F (s i)` detect isomorphisms,
then the counit of `F ⊣ G` is invertible. For the extension of an inclusion of a small
subcategory to its ind-completion, `s` is a set of compact generators of `C`. -/
lemma isIso_counit_of_bijective_map (adj : F ⊣ G) {ι : Type*} (s : ι → D)
    (hs : ∀ i X, Function.Bijective (F.map : (s i ⟶ X) → (F.obj (s i) ⟶ F.obj X)))
    (hdetect : ∀ ⦃X Y : C⦄ (φ : X ⟶ Y),
      (∀ i, Function.Bijective fun g : F.obj (s i) ⟶ X => g ≫ φ) → IsIso φ) :
    IsIso adj.counit := by
  suffices ∀ Y, IsIso (adj.counit.app Y) from NatIso.isIso_of_isIso_app _
  intro Y
  refine hdetect _ fun i => ?_
  rw [← Function.Bijective.of_comp_iff _ (hs i (G.obj Y))]
  have heq : ⇑(adj.homEquiv (s i) Y).symm =
      (fun g => g ≫ adj.counit.app Y) ∘ fun f : s i ⟶ G.obj Y => F.map f :=
    funext fun g => adj.homEquiv_counit (s i) Y g
  exact heq ▸ (adj.homEquiv (s i) Y).symm.bijective

/-- A left adjoint restricted to objects at which the unit is invertible is an equivalence onto
the full subcategory of the objects that the right adjoint sends into them. -/
lemma isEquivalence_lift_of_isIso_unit [G.Full] [G.Faithful] (adj : F ⊣ G) (P : ObjectProperty D)
    (Q : ObjectProperty C) (h : ∀ X, P X → Q (F.obj X))
    (hunit : ∀ X, P X → IsIso (adj.unit.app X)) (hG : ∀ Y, Q Y → P (G.obj Y)) :
    (Q.lift (P.ι ⋙ F) fun X => h _ X.property).IsEquivalence := by
  have hff : ∀ (X X' : D), P X' → Function.Bijective (F.map : (X ⟶ X') → _) := by
    intro X X' hX'
    have := hunit X' hX'
    have : Function.Bijective fun f : X ⟶ X' => f ≫ adj.unit.app X' :=
      ⟨fun f g h => (cancel_mono _).1 h, fun g => ⟨g ≫ inv (adj.unit.app X'), by simp⟩⟩
    convert (adj.homEquiv X (F.obj X')).symm.bijective.comp this
    ext f
    simp [Adjunction.homEquiv_counit]
  exact
    { faithful := ⟨fun {X X'} f g hfg => ObjectProperty.hom_ext _
        ((hff X.obj X'.obj X'.property).1 (congrArg (fun φ => φ.hom) hfg))⟩
      full := ⟨fun {X X'} φ => by
        obtain ⟨f, hf⟩ := (hff X.obj X'.obj X'.property).2 φ.hom
        exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
      essSurj := ⟨fun Y => ⟨⟨G.obj Y.obj, hG _ Y.property⟩,
        ⟨ObjectProperty.isoMk _ (asIso (adj.counit.app Y.obj))⟩⟩⟩ }

end Adjunction

namespace Triangulated.TStructure

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  (t : TStructure C) {F : D ⥤ C} {G : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
  [G.Full] [G.Faithful]

/-- Objects of `D` admitting no nonzero map from an object with image `≤ n - 1`. -/
private abbrev comapGE (F : D ⥤ C) (n : ℤ) : ObjectProperty D :=
  ObjectProperty.rightOrthogonal ((t.le (n - 1)).inverseImage F)

omit [G.Full] [G.Faithful] in
/-- A map from an object with image `≤ n - 1` to `G Y`, with `Y` at least `n`, is zero. -/
private lemma comapGE_obj (adj : F ⊣ G) {Y : C} {n : ℤ} (hY : t.ge n Y) :
    comapGE t F n (G.obj Y) := by
  intro X f hX
  have h : (adj.homEquiv X Y).symm f = 0 :=
    t.zero_of_isLE_of_isGE _ (n - 1) n (by lia) ⟨hX⟩ ⟨hY⟩
  have := adj.right_adjoint_additive
  rw [Equiv.symm_apply_eq] at h
  rw [h, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

omit [G.Full] [G.Faithful] [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] in
/-- Shifting an object whose image is `≤ n` lowers the bound. -/
private lemma le_inverseImage_shift {n a n' : ℤ} (h : a + n' = n) {X : D}
    (hX : t.le n (F.obj X)) : t.le n' (F.obj (X⟦a⟧)) :=
  (t.le n').prop_of_iso ((F.commShiftIso a).app X).symm (t.le_shift n a n' h _ hX)

/-- The truncation triangle of an object of `D`. -/
private lemma exists_comap_triangle (adj : F ⊣ G) (A : D) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    ∃ (X : D) (Y : C) (_ : t.le n₀ (F.obj X)) (_ : t.ge n₁ Y) (f : X ⟶ A) (g : A ⟶ G.obj Y)
      (δ : G.obj Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang D := by
  obtain ⟨X₀, Y, hX₀, hY, f₀, g₀, δ₀, hT₀⟩ := t.exists_triangle (F.obj A) n₀ n₁ h
  let g : A ⟶ G.obj Y := adj.homEquiv A Y g₀
  obtain ⟨Z, u, v, hT⟩ := distinguished_cocone_triangle g
  have hZ : t.le (n₀ - 1) (F.obj Z) := by
    refine (t.le _).prop_of_iso (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _
      (rot_of_distTriang _ hT₀) (F.map_distinguished _ hT) (Iso.refl _)
      (asIso (adj.counit.app Y)).symm ?_)) (t.le_shift n₀ 1 (n₀ - 1) (by lia) _ hX₀)
    change g₀ ≫ inv (adj.counit.app Y) = 𝟙 (F.obj A) ≫ F.map g
    rw [id_comp, IsIso.comp_inv_eq]
    simp [g, Adjunction.homEquiv_unit]
  have hinv := inv_rot_of_distTriang _ hT
  exact ⟨Z⟦(-1 : ℤ)⟧, Y, le_inverseImage_shift t (by lia) hZ, hY, _, g, _, hinv⟩

/-- The t-structure on `D` whose objects `≤ n` are those with image `≤ n`, for an exact
functor `F : D ⥤ C` with a fully faithful right adjoint. -/
noncomputable def comap (adj : F ⊣ G) : TStructure D where
  le n := (t.le n).inverseImage F
  ge n := comapGE t F n
  le_shift _ _ _ h _ hX := le_inverseImage_shift t h hX
  ge_isClosedUnderIsomorphisms n := ⟨fun {X Y} e hX Z f hZ => by
    simpa [hX (f ≫ e.inv) hZ] using (show f = (f ≫ e.inv) ≫ e.hom by simp)⟩
  ge_shift n a n' h X hX Y f hY := by
    obtain ⟨g, rfl⟩ := ((shiftEquiv D a).symm.toAdjunction.homEquiv Y X).surjective f
    have hg : g = 0 := hX g
      (le_inverseImage_shift t (n := n' - 1) (n' := n - 1) (a := -a) (by lia) hY)
    rw [hg, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    rfl
  zero' X Y f hX hY := hY f hX
  le_zero_le X hX := t.le_zero_le _ hX
  ge_one_le X hX Y f hY := hX f (t.le_monotone (by lia : (0 : ℤ) - 1 ≤ 1 - 1) _ hY)
  exists_triangle_zero_one A := by
    obtain ⟨X, Y, hX, hY, f, g, δ, hT⟩ := exists_comap_triangle t adj A 0 1 rfl
    exact ⟨X, G.obj Y, hX, comapGE_obj t adj hY, f, g, δ, hT⟩

/-- The connective objects of `t.comap adj` are those with connective image. -/
lemma comap_le_iff (adj : F ⊣ G) (X : D) (n : ℤ) : (t.comap adj).le n X ↔ t.le n (F.obj X) :=
  Iff.rfl

/-- The right adjoint sends objects `≥ n` to objects `≥ n` of `t.comap adj`. -/
lemma comap_ge_obj (adj : F ⊣ G) {Y : C} {n : ℤ} (hY : t.ge n Y) :
    (t.comap adj).ge n (G.obj Y) :=
  comapGE_obj t adj hY

/-- An object is `≥ n` for `t.comap adj` iff its image is `≥ n` and the unit is invertible
at it: coconnective objects are exactly the images of coconnective objects under `G`. -/
lemma comap_ge_iff (adj : F ⊣ G) (X : D) (n : ℤ) :
    (t.comap adj).ge n X ↔ t.ge n (F.obj X) ∧ IsIso (adj.unit.app X) := by
  refine ⟨fun hX => ?_, fun ⟨hY, _⟩ => ((t.comap adj).ge n).prop_of_iso
    (asIso (adj.unit.app X)).symm (comapGE_obj t adj hY)⟩
  obtain ⟨W, Y, hW, hY, f, g, δ, hT⟩ := exists_comap_triangle t adj X (n - 1) n (by lia)
  have hf : f = 0 := hX f hW
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ hT (𝟙 (W⟦(1 : ℤ)⟧)) (by subst hf; exact (id_comp _).trans ((shiftFunctor D (1 : ℤ)).map_zero _ _))
  have hs₀ : s = 0 := comapGE_obj t adj hY s
    (t.le_monotone (by lia) _ (le_inverseImage_shift t (n' := n - 2) (by lia) hW))
  have hW₁ : IsZero W := by
    rw [IsZero.iff_id_eq_zero, ← (shiftFunctor D (1 : ℤ)).map_eq_zero_iff, Functor.map_id]
    rw [hs₀, zero_comp] at hs
    exact hs
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hW₁
  exact ⟨(t.ge n).prop_of_iso (F.mapIso (asIso g) ≪≫ asIso (adj.counit.app Y)).symm hY,
    (NatTrans.isIso_app_iff_of_iso adj.unit (asIso g)).2 inferInstance⟩

/-- The unit is invertible at the bounded below objects of `t.comap adj`. -/
lemma isIso_unit_of_comap_plus (adj : F ⊣ G) {X : D} (hX : (t.comap adj).plus X) :
    IsIso (adj.unit.app X) := by
  obtain ⟨n, hn⟩ := hX
  exact ((t.comap_ge_iff adj X n).1 hn.ge).2

/-- The restriction of `F` to the objects `≥ n`. -/
noncomputable def comapGEFunctor (adj : F ⊣ G) (n : ℤ) :
    ((t.comap adj).ge n).FullSubcategory ⥤ (t.ge n).FullSubcategory :=
  (t.ge n).lift (ObjectProperty.ι _ ⋙ F) fun X => ((t.comap_ge_iff adj _ n).1 X.property).1

/-- `F` restricts to an equivalence between the objects `≥ n`. -/
theorem isEquivalence_comapGEFunctor (adj : F ⊣ G) (n : ℤ) :
    (t.comapGEFunctor adj n).IsEquivalence :=
  adj.isEquivalence_lift_of_isIso_unit ((t.comap adj).ge n) (t.ge n)
    (fun _ hX => ((t.comap_ge_iff adj _ n).1 hX).1)
    (fun _ hX => ((t.comap_ge_iff adj _ n).1 hX).2) fun _ hY => t.comap_ge_obj adj hY

/-- The restriction of `F` to the bounded below objects. -/
noncomputable def comapPlusFunctor (adj : F ⊣ G) :
    (t.comap adj).plus.FullSubcategory ⥤ t.plus.FullSubcategory :=
  t.plus.lift (ObjectProperty.ι _ ⋙ F) fun X =>
    X.property.imp fun n hn => ⟨((t.comap_ge_iff adj _ n).1 hn.ge).1⟩

/-- `F` restricts to an equivalence between the bounded below objects. -/
theorem isEquivalence_comapPlusFunctor (adj : F ⊣ G) :
    (t.comapPlusFunctor adj).IsEquivalence :=
  adj.isEquivalence_lift_of_isIso_unit (t.comap adj).plus t.plus
    (fun _ hX => hX.imp fun n hn => ⟨((t.comap_ge_iff adj _ n).1 hn.ge).1⟩)
    (fun _ hX => t.isIso_unit_of_comap_plus adj hX)
    fun _ hY => hY.imp fun _ hn => ⟨t.comap_ge_obj adj hn.ge⟩

end Triangulated.TStructure

end CategoryTheory
