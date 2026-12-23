/-
Tests for cones of adjunction morphisms between kernels.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TwistKernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.UnitCone
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.KernelConvolutions

/-!
# Tests for cones of adjunction morphisms between kernels

Both cones are defined up to isomorphism.  The counit of the zero kernel has the diagonal as its
cone and the unit the shifted diagonal, and for the identity both cones vanish.  At a cap both cones
are kernels of crossings, up to shifts and twists.  The transforms of the kernels form the triangles
that say how a twist acts.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open FurtherTheory EquivariantSheaf FurtherNotions.CautisKamnitzer ZeroObject

namespace CautisKamnitzer.TwistKernelsSanity

attribute [local instance] wordOrder

variable {d : ℤ} {w : Fin 2 → ℤ} {N a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
  {P : BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w))}
  {C C' : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram hb d w))}

/-- **The cone of the counit is defined up to isomorphism.** -/
theorem isCounitCone_iff_nonempty_iso (h : IsCounitCone P C) :
    IsCounitCone P C' ↔ Nonempty (C ≅ C') := by
  obtain ⟨R, γ, g, h, hT⟩ := h
  refine ⟨?_, fun ⟨i⟩ => ⟨R, γ, exists_distTriang_of_iso_third hT i⟩⟩
  rintro ⟨R', γ', g', h', hT'⟩
  obtain ⟨i, hi⟩ := exists_iso_counit γ γ' (Iso.refl _) (diagonal hb d w)
  exact ⟨Triangle.π₃.mapIso
    (isoTriangleOfIso₁₂ _ _ hT hT' i (Iso.refl _) ((Category.comp_id _).trans hi.symm))⟩

/-- **The cone of the unit is defined up to isomorphism.** -/
theorem isUnitCone_iff_nonempty_iso (h : IsUnitCone P C) :
    IsUnitCone P C' ↔ Nonempty (C ≅ C') := by
  obtain ⟨L, τ, g, h, hT⟩ := h
  refine ⟨?_, fun ⟨i⟩ => ⟨L, τ, exists_distTriang_of_iso_third hT i⟩⟩
  rintro ⟨L', τ', g', h', hT'⟩
  obtain ⟨i, hi⟩ := exists_iso_unit τ τ' (Iso.refl _) (diagonal hb d w)
  exact ⟨Triangle.π₃.mapIso
    (isoTriangleOfIso₁₂ _ _ hT hT' (Iso.refl _) i (hi.trans (Category.id_comp _).symm))⟩

/-- **The counit of the zero kernel has the diagonal as its cone**, so its twist is the identity. -/
theorem isCounitCone_zero_iff : IsCounitCone (ha := ha) 0 C ↔ Nonempty (diagonal hb d w ≅ C) := by
  have hK := isZero_convolve (X := chartDiagram hb d w)
    (isZero_zero (BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w))))
  have hR := isZero_convolve (X := chartDiagram hb d w)
    (isZero_zero (BoundedDerived ((chartDiagram hb d w).prod (chartDiagram ha d w))))
  obtain ⟨T, g, h, hT⟩ := distinguished_cocone_triangle
    ((zeroAdjunction hK hR).counit.app (diagonal hb d w))
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 (hK.obj _)
  exact (isCounitCone_iff_nonempty_iso ⟨0, _, g, h, hT⟩).trans
    ⟨fun ⟨i⟩ => ⟨asIso g ≪≫ i⟩, fun ⟨i⟩ => ⟨(asIso g).symm ≪≫ i⟩⟩

/-- **The unit of the zero kernel has the shifted diagonal as its cone.** -/
theorem isUnitCone_zero_iff :
    IsUnitCone (ha := ha) 0 C ↔ Nonempty ((diagonal hb d w)⟦(1 : ℤ)⟧ ≅ C) := by
  have hK := isZero_convolve (X := chartDiagram hb d w)
    (isZero_zero (BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w))))
  have hL := isZero_convolve (X := chartDiagram hb d w)
    (isZero_zero (BoundedDerived ((chartDiagram hb d w).prod (chartDiagram ha d w))))
  obtain ⟨T, g, h, hT⟩ := distinguished_cocone_triangle
    ((zeroAdjunction hL hK).unit.app (diagonal hb d w))
  have : IsIso h := (Triangle.isZero₂_iff_isIso₃ _ hT).1 (hK.obj _)
  exact (isUnitCone_iff_nonempty_iso ⟨0, _, g, h, hT⟩).trans
    ⟨fun ⟨i⟩ => ⟨(asIso h).symm ≪≫ i⟩, fun ⟨i⟩ => ⟨asIso h ≪≫ i⟩⟩

/-- **The counit of the identity has only zero as its cone.** -/
theorem isCounitCone_diagonal_iff : IsCounitCone (diagonal hb d w) C ↔ IsZero C := by
  obtain ⟨e⟩ : Nonempty (convolve (diagonal hb d w) ≅ 𝟭 _) := ⟨convolveDiagonalIso hb hb d w⟩
  obtain ⟨T, g, h, hT⟩ := distinguished_cocone_triangle
    ((identityAdjunction e).counit.app (diagonal hb d w))
  have hz := (Triangle.isZero₃_iff_isIso₁ _ hT).2
    (isIso_counit_app (identityAdjunction e) e (diagonal hb d w))
  exact (isCounitCone_iff_nonempty_iso ⟨_, identityAdjunction e, g, h, hT⟩).trans
    ⟨fun ⟨i⟩ => hz.of_iso i.symm, fun hC => ⟨hz.iso hC⟩⟩

/-- **The unit of the identity has only zero as its cone.** -/
theorem isUnitCone_diagonal_iff : IsUnitCone (diagonal hb d w) C ↔ IsZero C := by
  obtain ⟨e⟩ : Nonempty (convolve (diagonal hb d w) ≅ 𝟭 _) := ⟨convolveDiagonalIso hb hb d w⟩
  obtain ⟨T, g, h, hT⟩ := distinguished_cocone_triangle
    ((identityAdjunction e).unit.app (diagonal hb d w))
  have hz := (Triangle.isZero₃_iff_isIso₁ _ hT).2
    (isIso_unit_app (identityAdjunction e) e (diagonal hb d w))
  exact (isUnitCone_iff_nonempty_iso ⟨_, identityAdjunction e, g, h, hT⟩).trans
    ⟨fun ⟨i⟩ => hz.of_iso i.symm, fun hC => ⟨hz.iso hC⟩⟩

section Cap

variable {n : ℕ} {hn : n + 2 ≤ N} {hn' : n ≤ N} {i : Fin (n + 1)}
  {C : BoundedDerived ((chartDiagram hn (-2 * -1) w).prod (chartDiagram hn (-2 * -1) w))}

/-- **At a cap the cone of the counit is the kernel of a crossing** of the type 2, up to a shift and
a twist: it is `𝒯(2)[1]{-1}`. -/
theorem isCounitCone_capKernel_iff :
    IsCounitCone (TangleKernel.capKernel (-1) w hn' hn rfl i) C ↔ Nonempty ((twist (-1 * -1)).obj
      ((TangleKernel.crossingKernel (-1) w hn hn rfl rfl 1 i)⟦(1 : ℤ)⟧) ≅ C) :=
  isCounitCone_iff_nonempty_iso isCounitCone_capKernel

/-- **At a cap the cone of the unit is the kernel of a crossing** of the type 1, up to a twist: it is
`𝒯(1){1}`. -/
theorem isUnitCone_capKernel_iff :
    IsUnitCone (TangleKernel.capKernel (-1) w hn' hn rfl i) C ↔ Nonempty ((twist (-1 * 1)).obj
      (TangleKernel.crossingKernel (-1) w hn hn rfl rfl 0 i) ≅ C) :=
  isUnitCone_iff_nonempty_iso isUnitCone_capKernel

end Cap

/-- **The twist of a kernel `P`** sends each `F` to the third vertex of a triangle
`Φ_P (Φ_R F) ⟶ F ⟶ Φ_C F`, where convolution with `R` is right adjoint to that with `P`. -/
theorem exists_distTriang_of_isCounitCone (hC : IsCounitCone P C) :
    ∃ R, Nonempty (convolve (X := chartDiagram hb d w) P ⊣ convolve R) ∧ ∀ F, ∃ f g h,
      Triangle.mk (f : (transform P).obj ((transform R).obj F) ⟶ F) (g : F ⟶ (transform C).obj F)
        h ∈ distTriang _ := by
  obtain ⟨R, γ, g, h, hT⟩ := hC
  refine ⟨R, ⟨γ⟩, fun F => ?_⟩
  obtain ⟨f', g', h', hT'⟩ := exists_distTriang_transform_obj hT F
  exact exists_distTriang_of_iso hT'
    ((transformConvolveIso _ P ≪≫ Functor.isoWhiskerRight (transformConvolveIso _ R ≪≫
      Functor.isoWhiskerRight (transformDiagonalIso hb d w) _) _).app F)
    ((transformDiagonalIso hb d w).app F) (Iso.refl _)

/-- **The cone of the unit** sends each `F` to the third vertex of a triangle
`F ⟶ Φ_P (Φ_L F) ⟶ Φ_C F`, where convolution with `L` is left adjoint to that with `P`. -/
theorem exists_distTriang_of_isUnitCone (hC : IsUnitCone P C) :
    ∃ L, Nonempty (convolve (X := chartDiagram hb d w) L ⊣ convolve P) ∧ ∀ F, ∃ f g h,
      Triangle.mk (f : F ⟶ (transform P).obj ((transform L).obj F)) (g : _ ⟶ (transform C).obj F)
        h ∈ distTriang _ := by
  obtain ⟨L, τ, g, h, hT⟩ := hC
  refine ⟨L, ⟨τ⟩, fun F => ?_⟩
  obtain ⟨f', g', h', hT'⟩ := exists_distTriang_transform_obj hT F
  exact exists_distTriang_of_iso hT' ((transformDiagonalIso hb d w).app F)
    ((transformConvolveIso _ P ≪≫ Functor.isoWhiskerRight (transformConvolveIso _ L ≪≫
      Functor.isoWhiskerRight (transformDiagonalIso hb d w) _) _).app F) (Iso.refl _)

end CautisKamnitzer.TwistKernelsSanity

end
