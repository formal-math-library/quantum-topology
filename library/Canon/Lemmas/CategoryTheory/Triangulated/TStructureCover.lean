import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# t-structures glued along finitely many localisations

Finitely many exact localisations `L i : T ⥤ A i` jointly detecting zero objects, like the
restrictions of sheaves to the members of a finite affine cover, glue t-structures on the `A i` to
one on `T` with both parts read after every `L i`, provided that the right adjoints keep
coconnective objects coconnective after every `L j`, and that the truncation `τ≥1` of an object at
`i` has zero extension at `j` when the object is connective at `j`.  No descent for `T` is needed:
an object is truncated at one member after the other.

## Main results

* `CategoryTheory.Triangulated.exists_tStructure_of_localisations`.
-/

universe v u v' u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated ZeroObject

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {A : ι → Type u'} [∀ i, Category.{v'} (A i)] [∀ i, Preadditive (A i)]
  [∀ i, HasZeroObject (A i)] [∀ i, HasShift (A i) ℤ]
  [∀ i, ∀ n : ℤ, (shiftFunctor (A i) n).Additive] [∀ i, Pretriangulated (A i)]
  (L : ∀ i, T ⥤ A i) [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated]
  (R : ∀ i, A i ⥤ T) [∀ i, (R i).Full] [∀ i, (R i).Faithful]
  (adj : ∀ i, L i ⊣ R i) (t : ∀ i, TStructure (A i))

/-- The condition that lets one member be truncated without spoiling the others. -/
private def CutCondition : Prop :=
  ∀ (i j : ι) (X : T) (a b : A i) (f : a ⟶ (L i).obj X) (g : (L i).obj X ⟶ b)
    (h : b ⟶ a⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang (A i) → (t i).le 0 a → (t i).ge 1 b →
      (t j).le 0 ((L j).obj X) → IsZero ((L j).obj ((R i).obj b))

omit [∀ i, (R i).Full] [∀ i, (R i).Faithful] [∀ i, (L i).IsTriangulated] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [∀ i, (L i).CommShift ℤ]
  [Preadditive T] [HasShift T ℤ] in
/-- An object coconnective everywhere that vanishes at `j` keeps vanishing there after being
pushed forward from `i`. -/
private lemma isZero_of_ge (hcut : CutCondition L R t) {i j : ι} {Y : T}
    (hY : (t i).ge 1 ((L i).obj Y)) (hj : IsZero ((L j).obj Y)) :
    IsZero ((L j).obj ((R i).obj ((L i).obj Y))) := by
  refine hcut i j Y 0 _ 0 (𝟙 _) 0 (contractible_distinguished₁ _) ?_ hY ?_
  · have : (t i).IsLE (0 : A i) 0 := (t i).isLE_of_isZero (isZero_zero _) 0
    exact (t i).le_of_isLE _ 0
  · have : (t j).IsLE ((L j).obj Y) 0 := (t j).isLE_of_isZero hj 0
    exact (t j).le_of_isLE _ 0

include adj in
/-- There are no maps from objects connective everywhere to objects coconnective everywhere. -/
private lemma eq_zero_of_le_ge (hzero : ∀ X, (∀ i, IsZero ((L i).obj X)) → IsZero X)
    (hpush : ∀ i j b, (t i).ge 1 b → (t j).ge 1 ((L j).obj ((R i).obj b)))
    (hcut : CutCondition L R t) {X : T} (hX : ∀ i, (t i).le 0 ((L i).obj X)) (s : Finset ι) :
    ∀ (Y : T), (∀ i, (t i).ge 1 ((L i).obj Y)) → (∀ i ∉ s, IsZero ((L i).obj Y)) →
      ∀ f : X ⟶ Y, f = 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact fun Y _ hs f => (hzero Y fun i => hs i (Finset.notMem_empty i)).eq_of_tgt f 0
  | @insert i s hi ih =>
    intro Y hY hs f
    let g : Y ⟶ (R i).obj ((L i).obj Y) := (adj i).unit.app Y
    obtain ⟨F, a, c, hT⟩ := distinguished_cocone_triangle₁ g
    have hf : f ≫ g = 0 := by
      refine ((adj i).homEquiv _ _).symm.injective ?_
      exact ((t i).zero_of_isLE_of_isGE _ 0 1 zero_lt_one ⟨hX i⟩ ⟨hY i⟩).trans
        ((t i).zero_of_isLE_of_isGE _ 0 1 zero_lt_one ⟨hX i⟩ ⟨hY i⟩).symm
    obtain ⟨f', rfl⟩ := Triangle.coyoneda_exact₂ _ hT f hf
    have hF : ∀ j, (t j).ge 1 ((L j).obj F) := fun j => by
      have : (t j).IsGE ((L j).obj ((R i).obj ((L i).obj Y))) 1 := ⟨hpush i j _ (hY i)⟩
      have := (t j).isGE_shift ((L j).obj ((R i).obj ((L i).obj Y))) 1 (-1) 2
      have := (t j).isGE_of_ge (((L j).obj ((R i).obj ((L i).obj Y)))⟦(-1 : ℤ)⟧) 1 2
      exact ((t j).isGE₂ _ (inv_rot_of_distTriang _ ((L j).map_distinguished _ hT)) 1
        this ⟨hY j⟩).ge
    refine (congrArg (· ≫ a) (ih F hF (fun j hj => ?_) f')).trans zero_comp
    by_cases hji : j = i
    · subst hji
      have : IsIso ((L j).map g) := by
        have h := (adj j).left_triangle_components Y
        exact (IsIso.eq_inv_of_inv_hom_id (g := (L j).map g) h) ▸ inferInstance
      exact (Triangle.isZero₁_iff_isIso₂ _ ((L j).map_distinguished _ hT)).2 this
    · have hj' : j ∉ insert i s := fun h => (Finset.mem_insert.1 h).elim hji hj
      exact Triangle.isZero₁_of_isZero₂₃ _ ((L j).map_distinguished _ hT)
        (hs j hj') (isZero_of_ge L R t hcut (hY i) (hs j hj'))

omit [∀ i, (R i).Full] [∀ i, (R i).Faithful] in
/-- An object truncated at the members in `s`. -/
private lemma exists_truncation [IsTriangulated T]
    (hpush : ∀ i j b, (t i).ge 1 b → (t j).ge 1 ((L j).obj ((R i).obj b)))
    (hcut : CutCondition L R t) (hiso : ∀ i b, IsIso ((adj i).counit.app b)) (Z : T)
    (s : Finset ι) :
    ∃ (X Y : T) (f : X ⟶ Z) (g : Z ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang T ∧ (∀ i ∈ s, (t i).le 0 ((L i).obj X)) ∧
        ∀ i, (t i).ge 1 ((L i).obj Y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨Z, 0, 𝟙 Z, 0, 0, contractible_distinguished Z, fun i hi => ?_, fun i => ?_⟩
    · exact absurd hi (Finset.notMem_empty i)
    · have : (t i).IsGE ((L i).obj 0) 1 :=
        (t i).isGE_of_isZero ((L i).map_isZero (isZero_zero _)) 1
      exact (t i).ge_of_isGE _ 1
  | @insert i s hi ih =>
    obtain ⟨X, Y, f, g, h, hT, hX, hY⟩ := ih
    obtain ⟨a, b, ha, hb, f₀, g₀, h₀, hT₀⟩ := (t i).exists_triangle_zero_one ((L i).obj X)
    obtain ⟨X', u, w, hT'⟩ := distinguished_cocone_triangle₁ ((adj i).homEquiv X b g₀)
    obtain ⟨Y', v', w', hT''⟩ := distinguished_cocone_triangle (u ≫ f)
    let o := someOctahedron rfl hT' hT hT''
    refine ⟨X', Y', u ≫ f, v', w', hT'', fun j hj => ?_, fun j => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · have := hiso j b
        have hcomm : (L j).map ((adj j).homEquiv X b g₀) ≫ (adj j).counit.app b = 𝟙 _ ≫ g₀ := by
          simp [Adjunction.homEquiv_unit]
        obtain ⟨c, hc⟩ := complete_distinguished_triangle_morphism₁ _ _
          ((L j).map_distinguished _ hT') hT₀ (𝟙 _) ((adj j).counit.app b) hcomm
        let φ : (L j).mapTriangle.obj (Triangle.mk u ((adj j).homEquiv X b g₀) w) ⟶
            Triangle.mk f₀ g₀ h₀ :=
          { hom₁ := c
            hom₂ := 𝟙 _
            hom₃ := (adj j).counit.app b
            comm₁ := hc.1
            comm₂ := hcomm
            comm₃ := hc.2 }
        have hφ := isIso₁_of_isIso₂₃ φ ((L j).map_distinguished _ hT') hT₀
          (show IsIso (𝟙 _) from inferInstance) (show IsIso ((adj j).counit.app b) from inferInstance)
        exact ((t j).le 0).prop_of_iso (@asIso _ _ _ _ φ.hom₁ hφ).symm ha
      · have hz := hcut i j X a b f₀ g₀ h₀ hT₀ ha hb (hX j hj)
        have : IsIso ((L j).map u) :=
          (Triangle.isZero₃_iff_isIso₁ _ ((L j).map_distinguished _ hT')).1 hz
        exact ((t j).le 0).prop_of_iso (asIso ((L j).map u)).symm (hX j hj)
    · exact ((t j).isGE₂ _ ((L j).map_distinguished _ o.mem) 1 ⟨hpush i j b hb⟩ ⟨hY j⟩).ge

include adj in
/-- **Gluing t-structures along finitely many localisations.** -/
theorem exists_tStructure_of_localisations [IsTriangulated T] [Finite ι]
    (hzero : ∀ X, (∀ i, IsZero ((L i).obj X)) → IsZero X)
    (hpush : ∀ i j b, (t i).ge 1 b → (t j).ge 1 ((L j).obj ((R i).obj b)))
    (hcut : ∀ (i j : ι) (X : T) (a b : A i) (f : a ⟶ (L i).obj X) (g : (L i).obj X ⟶ b)
      (h : b ⟶ a⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang (A i) → (t i).le 0 a →
        (t i).ge 1 b → (t j).le 0 ((L j).obj X) → IsZero ((L j).obj ((R i).obj b))) :
    ∃ t' : TStructure T, ∀ (n : ℤ) (X : T),
      (t'.le n X ↔ ∀ i, (t i).le n ((L i).obj X)) ∧
        (t'.ge n X ↔ ∀ i, (t i).ge n ((L i).obj X)) := by
  classical
  cases nonempty_fintype ι
  let t' : TStructure T :=
    { le n X := ∀ i, (t i).le n ((L i).obj X)
      ge n X := ∀ i, (t i).ge n ((L i).obj X)
      le_isClosedUnderIsomorphisms n :=
        ⟨fun e h i => ((t i).le n).prop_of_iso ((L i).mapIso e) (h i)⟩
      ge_isClosedUnderIsomorphisms n :=
        ⟨fun e h i => ((t i).ge n).prop_of_iso ((L i).mapIso e) (h i)⟩
      le_shift n a n' h X hX i :=
        ((t i).le n').prop_of_iso (((L i).commShiftIso a).app X).symm
          ((t i).le_shift n a n' h _ (hX i))
      ge_shift n a n' h X hX i :=
        ((t i).ge n').prop_of_iso (((L i).commShiftIso a).app X).symm
          ((t i).ge_shift n a n' h _ (hX i))
      zero' X Y f hX hY := eq_zero_of_le_ge L R adj t hzero hpush hcut hX Finset.univ Y hY
        (fun i hi => absurd (Finset.mem_univ i) hi) f
      le_zero_le X hX i := (t i).le_zero_le _ (hX i)
      ge_one_le X hX i := (t i).ge_one_le _ (hX i)
      exists_triangle_zero_one Z := by
        obtain ⟨X, Y, f, g, h, hT, hX, hY⟩ :=
          exists_truncation L R adj t hpush hcut (fun i b => inferInstance) Z Finset.univ
        exact ⟨X, Y, fun i => hX i (Finset.mem_univ i), hY, f, g, h, hT⟩ }
  exact ⟨t', fun n X => ⟨Iff.rfl, Iff.rfl⟩⟩

end CategoryTheory.Triangulated
