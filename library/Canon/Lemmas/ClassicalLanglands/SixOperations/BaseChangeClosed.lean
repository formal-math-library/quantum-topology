import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Base change along a closed immersion, formally

For a closed immersion `g : S → W`, its inverse image `g' : S' → Y` under `f : Y → W` and the
complementary opens, base change `g^! f_* ≅ f'_* g'^!` follows formally from three facts: `g'_*`
is fully faithful with essential image the objects vanishing off `S'` (Kashiwara), direct images
compose, and `g^!` kills the direct images from the complement of `S`. Indeed the cone of
`g'_* g'^! M ⟶ M` is the direct image of its restriction to the complement of `S'`, so `g^! f_*`
inverts that map.

Below, `i, i'` stand for `g'_*, g_*` with right adjoints `r, r'`, and `p, p'` for restriction to
the complements with right adjoints `q, q'`.

## Main results

* `CategoryTheory.Adjunction.isIso_mate`
* `CategoryTheory.Adjunction.isIso_map_map_counit_of_supports`
* `CategoryTheory.Adjunction.isIso_unit_app_of_kernel_le_essImage`
* `CategoryTheory.Adjunction.nonempty_baseChange_iso_of_supports`
-/

namespace CategoryTheory.Adjunction

open Limits Pretriangulated

variable {A B D A' B' D' : Type*} [Category* A] [Category* B] [Category* D] [Category* A']
  [Category* B'] [Category* D'] {i : A ⥤ B} {r : B ⥤ A} {p : B ⥤ D} {q : D ⥤ B}
  {i' : A' ⥤ B'} {r' : B' ⥤ A'} {p' : B' ⥤ D'} {q' : D' ⥤ B'}

/-- The mate of an isomorphism `i' G ≅ F i` is invertible if `i'` is fully faithful and `r'`
inverts the image under `F` of the counit of `i ⊣ r`. -/
theorem isIso_mate (adj : i ⊣ r) (adj' : i' ⊣ r') [IsIso adj'.unit] {F : B ⥤ B'}
    {G : A ⥤ A'} (e : G ⋙ i' ≅ i ⋙ F)
    (h : ∀ M, IsIso (r'.map (F.map (adj.counit.app M)))) :
    IsIso (mateEquiv adj adj' (TwoSquare.mk G i i' F e.hom)).natTrans := by
  have (M : B) : IsIso ((mateEquiv adj adj' (TwoSquare.mk G i i' F e.hom)).natTrans.app M) := by
    have := h M
    have hc : (mateEquiv adj adj' (TwoSquare.mk G i i' F e.hom)).natTrans.app M =
        adj'.unit.app (G.obj (r.obj M)) ≫ r'.map (e.hom.app (r.obj M)) ≫
          r'.map (F.map (adj.counit.app M)) := by
      dsimp [mateEquiv]
      simp only [Category.id_comp, Category.comp_id]
    rw [hc]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Maps from objects killed by `p` to the values of its right adjoint vanish, so a right adjoint
of a functor with such values kills them. -/
theorem isZero_rightAdjoint_obj [Preadditive A'] (adj' : i' ⊣ r') (adjP' : p' ⊣ q')
    (hi' : ∀ X, IsZero (p'.obj (i'.obj X))) (Y : D') : IsZero (r'.obj (q'.obj Y)) := by
  rw [IsZero.iff_id_eq_zero]
  exact (adj'.homEquiv _ _).symm.injective
    ((adjP'.homEquiv _ _).symm.injective ((hi' _).eq_of_src _ _))

variable [Preadditive A] [Preadditive B] [Preadditive D] [HasZeroObject A] [HasZeroObject B]
  [HasZeroObject D] [HasShift A ℤ] [HasShift B ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated A] [Pretriangulated B]
  [Pretriangulated D] [r.CommShift ℤ] [r.IsTriangulated] [p.CommShift ℤ] [p.IsTriangulated]

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [p.CommShift ℤ] [p.IsTriangulated] [Preadditive D] in
/-- The cone of the counit of a fully faithful left adjoint is killed by the right adjoint. -/
theorem isZero_obj_cone_counit (adj : i ⊣ r) [IsIso adj.unit] {M C : B} {a : M ⟶ C}
    {b : C ⟶ (i.obj (r.obj M))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.counit.app M) a b ∈ distTriang B) : IsZero (r.obj C) := by
  have : IsIso (r.map (adj.counit.app M)) := by
    have := adj.right_triangle_components M
    exact IsIso.of_isIso_fac_left this
  exact Triangle.isZero₃_of_isIso₁ _ (r.map_distinguished _ hT) this

omit [HasZeroObject A] [Pretriangulated A] [r.IsTriangulated] in
/-- When the objects killed by `p` are values of `i`, an object killed by `r` is the value of `q`
at its image under `p`. -/
theorem isIso_unit_app_of_kernel_le_essImage (adj : i ⊣ r) (adjP : p ⊣ q) [IsIso adjP.counit]
    (hi : ∀ X, IsZero (p.obj (i.obj X))) (hker : ∀ M, IsZero (p.obj M) → i.essImage M) {C : B}
    (hC : IsZero (r.obj C)) : IsIso (adjP.unit.app C) := by
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle (adjP.unit.app C)
  have : IsIso (p.map (adjP.unit.app C)) :=
    ⟨adjP.counit.app (p.obj C), adjP.left_triangle_components C, by
      rw [← cancel_mono (adjP.counit.app (p.obj C))]
      erw [Category.assoc, adjP.left_triangle_components C, Category.comp_id, Category.id_comp]⟩
  obtain ⟨X, ⟨eX⟩⟩ := hker Z (Triangle.isZero₃_of_isIso₁ _ (p.map_distinguished _ hT) this)
  have hb : b = 0 := by
    rw [← cancel_epi eX.hom, comp_zero]
    exact (adj.homEquiv _ _).injective
      ((((shiftFunctor A (1 : ℤ)).map_isZero hC).of_iso ((r.commShiftIso (1 : ℤ)).app C)).eq_of_tgt
        _ _)
  have hZ : IsZero Z := by
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hT eX.hom
      ((congrArg (eX.hom ≫ ·) hb).trans comp_zero)
    have h0 : s = 0 := (adjP.homEquiv _ _).symm.injective ((hi X).eq_of_src _ _)
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) eX.symm
    rw [← cancel_mono eX.hom, Category.id_comp, zero_comp]
    exact hs.trans ((congrArg (· ≫ _) h0).trans zero_comp)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ

variable [Preadditive A'] [Preadditive B'] [HasZeroObject A'] [HasZeroObject B'] [HasShift A' ℤ]
  [HasShift B' ℤ] [∀ n : ℤ, (shiftFunctor A' n).Additive]
  [∀ n : ℤ, (shiftFunctor B' n).Additive] [Pretriangulated A'] [Pretriangulated B']
  [r'.CommShift ℤ] [r'.IsTriangulated]

/-- If the objects killed by `p` are the values of the fully faithful `i` and `F` commutes with
the right adjoint `q` of `p`, then `r'` inverts the image under `F` of the counit of `i ⊣ r`. -/
theorem isIso_map_map_counit_of_supports (adj : i ⊣ r) [IsIso adj.unit] (adjP : p ⊣ q)
    [IsIso adjP.counit] (hi : ∀ X, IsZero (p.obj (i.obj X)))
    (hker : ∀ M, IsZero (p.obj M) → i.essImage M) (adj' : i' ⊣ r')
    (adjP' : p' ⊣ q') (hi' : ∀ X, IsZero (p'.obj (i'.obj X))) {F : B ⥤ B'} [F.CommShift ℤ]
    [F.IsTriangulated] {H : D ⥤ D'} (eU : H ⋙ q' ≅ q ⋙ F) (M : B) :
    IsIso (r'.map (F.map (adj.counit.app M))) := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle (adj.counit.app M)
  have := adj.isIso_unit_app_of_kernel_le_essImage adjP hi hker (adj.isZero_obj_cone_counit hT)
  have hC : IsZero ((F ⋙ r').obj C) :=
    ((isZero_rightAdjoint_obj adj' adjP' hi' (H.obj (p.obj C))).of_iso
      (r'.mapIso (eU.app (p.obj C)).symm)).of_iso ((F ⋙ r').mapIso (asIso (adjP.unit.app C)))
  exact (Triangle.isZero₃_iff_isIso₁ _ ((F ⋙ r').map_distinguished _ hT)).1 hC

/-- **Base change along a closed immersion**: if the objects killed by `p` are the values of the
fully faithful `i` and `F` commutes with `i` and with the right adjoint `q` of `p`, then the mate
is invertible, so `r' F ≅ G r`. -/
theorem nonempty_baseChange_iso_of_supports (adj : i ⊣ r) [IsIso adj.unit] (adjP : p ⊣ q)
    [IsIso adjP.counit] (hi : ∀ X, IsZero (p.obj (i.obj X)))
    (hker : ∀ M, IsZero (p.obj M) → i.essImage M) (adj' : i' ⊣ r') [IsIso adj'.unit]
    (adjP' : p' ⊣ q') (hi' : ∀ X, IsZero (p'.obj (i'.obj X))) {F : B ⥤ B'} [F.CommShift ℤ]
    [F.IsTriangulated] {G : A ⥤ A'} {H : D ⥤ D'} (e : G ⋙ i' ≅ i ⋙ F)
    (eU : H ⋙ q' ≅ q ⋙ F) : Nonempty (F ⋙ r' ≅ r ⋙ G) :=
  have := isIso_mate adj adj' e
    fun M => isIso_map_map_counit_of_supports adj adjP hi hker adj' adjP' hi' eU M
  ⟨(asIso (mateEquiv adj adj' (TwoSquare.mk G i i' F e.hom)).natTrans).symm⟩

end CategoryTheory.Adjunction
