import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Quotients extend along a t-exact localisation

Let `L : T ⥤ B` be a t-exact functor with a fully faithful right adjoint `r`, let `O` be connective
and let `u : L O ⟶ M` have coconnective target and connective fibre, so that `M` is a quotient of
`L O` in the heart when it lies there.  The quotient of `O` by the connective part of the fibre of
the adjoint map `O ⟶ r M`, cut below degree zero, is an object of the heart whose image is `M`.
This is how quotients of the structure sheaf extend from an affine open.

## Main results

* `CategoryTheory.Triangulated.exists_quotient_extension`.
-/

universe v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {L : T ⥤ B} [L.CommShift ℤ] [L.IsTriangulated] {r : B ⥤ T} [r.Full] [r.Faithful]
  (adj : L ⊣ r) {t : TStructure T} {t' : TStructure B}

omit [L.IsTriangulated] in
/-- A functor commuting with shifts respects each connective part once it respects one. -/
theorem le_map_of_le_zero (hle : ∀ X, t.le 0 X → t'.le 0 (L.obj X)) (n : ℤ) {X : T}
    (hX : t.le n X) : t'.le n (L.obj X) := by
  have : t.IsLE X n := ⟨hX⟩
  have := t.isLE_shift X n n 0 (by omega)
  have : t'.IsLE (L.obj (X⟦n⟧)) 0 := ⟨hle _ (t.le_of_isLE _ 0)⟩
  have : t'.IsLE ((L.obj X)⟦n⟧) 0 :=
    t'.isLE_of_iso (show L.obj (X⟦n⟧) ≅ (L.obj X)⟦n⟧ from (L.commShiftIso n).app X) 0
  exact (t'.isLE_of_shift (L.obj X) n n 0 (by omega)).le

omit [L.IsTriangulated] in
/-- A functor commuting with shifts respects each coconnective part once it respects one. -/
theorem ge_map_of_ge_zero (hge : ∀ X, t.ge 0 X → t'.ge 0 (L.obj X)) (n : ℤ) {X : T}
    (hX : t.ge n X) : t'.ge n (L.obj X) := by
  have : t.IsGE X n := ⟨hX⟩
  have := t.isGE_shift X n n 0 (by omega)
  have : t'.IsGE (L.obj (X⟦n⟧)) 0 := ⟨hge _ (t.ge_of_isGE _ 0)⟩
  have : t'.IsGE ((L.obj X)⟦n⟧) 0 :=
    t'.isGE_of_iso (show L.obj (X⟦n⟧) ≅ (L.obj X)⟦n⟧ from (L.commShiftIso n).app X) 0
  exact (t'.isGE_of_shift (L.obj X) n n 0 (by omega)).ge

include adj in
/-- **Quotients extend along a t-exact localisation.** -/
theorem exists_quotient_extension (hle : ∀ X, t.le 0 X → t'.le 0 (L.obj X))
    (hge : ∀ X, t.ge 0 X → t'.ge 0 (L.obj X)) {O : T} (hO : t.le 0 O) {P M : B}
    (hP : t'.le 0 P) (hM : t'.ge 0 M) {f : P ⟶ L.obj O} {u : L.obj O ⟶ M} {δ : M ⟶ P⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f u δ ∈ distTriang B) :
    ∃ (K C X S : T) (a : K ⟶ O) (b : O ⟶ C) (c : C ⟶ K⟦(1 : ℤ)⟧) (a' : X ⟶ C) (b' : C ⟶ S)
      (c' : S ⟶ X⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang T ∧
        Triangle.mk a' b' c' ∈ distTriang T ∧ t.le 0 K ∧ t.le (-1) X ∧ t.le 0 S ∧ t.ge 0 S ∧
          Nonempty (L.obj S ≅ M) := by
  -- the fibre of the adjoint map and its connective part
  obtain ⟨F, g₁, g₃, hF⟩ := distinguished_cocone_triangle₁ ((adj.homEquiv O M) u)
  have := adj.counit_isIso_of_R_fully_faithful
  have hε : IsIso (adj.counit.app M) := NatIso.isIso_app_of_isIso adj.counit M
  have comm : L.map ((adj.homEquiv O M) u) ≫ adj.counit.app M = 𝟙 _ ≫ u := by
    rw [id_comp, Adjunction.homEquiv_unit]
    simp
  -- the image of the fibre is the given fibre, so connective
  let e₂₃ := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ (L.map_distinguished _ hF))
    (rot_of_distTriang _ hT) (Iso.refl _) (@asIso _ _ _ _ (adj.counit.app M) hε) comm
  have hP1 : t'.IsLE (P⟦(1 : ℤ)⟧) (-1) := ⟨t'.le_shift 0 1 (-1) (by omega) P hP⟩
  have hLF : t'.IsLE (L.obj F) 0 := by
    have : t'.IsLE ((L.obj F)⟦(1 : ℤ)⟧) (-1) := @TStructure.isLE_of_iso _ _ _ _ _ _ _ t' _ _
      (Triangle.π₃.mapIso e₂₃).symm (-1) hP1
    exact t'.isLE_of_shift (L.obj F) 0 1 (-1) (by omega)
  obtain ⟨K, Y, hK, hY, k₁, k₂, k₃, hKY⟩ := t.exists_triangle_zero_one F
  have hLY : IsZero (L.obj Y) := by
    have : t'.IsGE (L.obj Y) 1 := ⟨ge_map_of_ge_zero hge 1 hY⟩
    have hLK : t'.IsLE ((L.obj K)⟦(1 : ℤ)⟧) (-1) :=
      ⟨t'.le_shift 0 1 (-1) (by omega) _ (hle _ hK)⟩
    have : t'.IsLE (L.obj Y) 0 := t'.isLE₂ _ (rot_of_distTriang _ (L.map_distinguished _ hKY)) 0
      hLF ⟨t'.le_monotone (show (-1 : ℤ) ≤ 0 by omega) _ hLK.le⟩
    exact t'.isZero _ 0 1
  have hiso : IsIso (L.map k₁) :=
    (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hKY)).1 hLY
  -- the quotient of `O` by it, and its part in degree zero
  obtain ⟨C, b, c, hC⟩ := distinguished_cocone_triangle (k₁ ≫ g₁)
  have comm' : L.map (k₁ ≫ g₁) ≫ 𝟙 _ = L.map k₁ ≫ L.map g₁ := by rw [comp_id, L.map_comp]
  let eC := isoTriangleOfIso₁₂ _ _ (L.map_distinguished _ hC) (L.map_distinguished _ hF)
    (@asIso _ _ _ _ (L.map k₁) hiso) (Iso.refl _) comm'
  have eM : L.obj C ≅ M := Triangle.π₃.mapIso eC ≪≫ @asIso _ _ _ _ (adj.counit.app M) hε
  obtain ⟨X, S, hX, hS, a', b', c', hS'⟩ := t.exists_triangle C (-1) 0 (by omega)
  have hLS : t'.IsGE (L.obj S) 0 := ⟨hge _ hS⟩
  have hLX : t'.IsLE ((L.obj X)⟦(1 : ℤ)⟧) (-2) :=
    ⟨t'.le_shift (-1) 1 (-2) (by omega) _ (le_map_of_le_zero hle (-1) hX)⟩
  let T' := L.mapTriangle.obj (Triangle.mk a' b' c')
  have hT' : T' ∈ distTriang B := L.map_distinguished _ hS'
  have ha' : T'.mor₁ = 0 := by
    have h₁ : t'.IsLE T'.obj₁ (-1) := ⟨le_map_of_le_zero hle (-1) hX⟩
    have h₂ : t'.IsGE T'.obj₂ 0 := @TStructure.isGE_of_iso _ _ _ _ _ _ _ t' _ _ eM.symm 0 ⟨hM⟩
    exact t'.zero_of_isLE_of_isGE _ (-1) 0 (by omega) h₁ h₂
  have hX0 : IsZero T'.obj₁ := by
    obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₁ _ hT' (𝟙 (T'.obj₁⟦(1 : ℤ)⟧)) (by
      rw [id_comp, ha', Functor.map_zero])
    have h0 : h = 0 := t'.zero_of_isLE_of_isGE h (-2) 0 (by omega) hLX hLS
    rw [h0, zero_comp] at hh
    exact IsZero.of_full_of_faithful_of_isZero (shiftFunctor B (1 : ℤ)) _
      ((IsZero.iff_id_eq_zero _).2 hh)
  have : IsIso T'.mor₂ := (Triangle.isZero₁_iff_isIso₂ _ hT').1 hX0
  have hC0 : t.IsLE C 0 := t.isLE₂ _ (rot_of_distTriang _ hC) 0 ⟨hO⟩
    ⟨t.le_monotone (show (-1 : ℤ) ≤ 0 by omega) _ (t.le_shift 0 1 (-1) (by omega) K hK)⟩
  have hS0 : t.IsLE S 0 := t.isLE₂ _ (rot_of_distTriang _ hS') 0 hC0
    ⟨t.le_monotone (show (-2 : ℤ) ≤ 0 by omega) _ (t.le_shift (-1) 1 (-2) (by omega) X hX)⟩
  exact ⟨K, C, X, S, _, b, c, a', b', c', hC, hS', hK, hX, hS0.le, hS,
    ⟨(asIso T'.mor₂).symm ≪≫ eM⟩⟩

end CategoryTheory.Triangulated
