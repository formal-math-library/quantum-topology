import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.EndsLift

/-!
# Invertible strings

A string of length `1` is invertible, that is, fits into two triangles with degenerate long
edges, exactly when all functors of its edge are equivalences. On one point of a diagram of the
Morita 3-category with canonical units it is enough to ask this of the collage of that point, the
functors on unit data being equivalences always.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Rezk,
*A model for the homotopy theory of homotopy theory*, Section 5.5.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

/-- A functor with an equivalence composed before it and an equivalence composed after it is an
equivalence. -/
theorem isEquivalence_of_comp_left_of_comp_right {A B C D : Type*} [Category A] [Category B]
    [Category C] [Category D] (G' : A ⥤ B) (F : B ⥤ C) (G : C ⥤ D) [(G' ⋙ F).IsEquivalence]
    [(F ⋙ G).IsEquivalence] : F.IsEquivalence := by
  let L := (G' ⋙ F).inv ⋙ G'
  let R := G ⋙ (F ⋙ G).inv
  let a : F ⋙ R ≅ 𝟭 B := (F ⋙ G).asEquivalence.unitIso.symm
  let b : L ⋙ F ≅ 𝟭 C := (G' ⋙ F).asEquivalence.counitIso
  let c : R ≅ L :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight b.symm R ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L a ≪≫ Functor.rightUnitor _
  exact (CategoryTheory.Equivalence.mk F R a.symm
    (Functor.isoWhiskerRight c _ ≪≫ b)).isEquivalence_functor

variable {k : Type w} [Field k] {C : LevelCondition k} {m : ℕ} {P R : Type} [Preorder P]
    [Preorder R]

namespace LevelCondition

/-- Isomorphic strings have equivalences at the same edges. -/
theorem isEquivalence_map_of_iso {a b : C.StringCat m P R} (e : a ≅ b) {β γ : R} (h : β ≤ γ)
    (S : Fin m → Bool) {i j : P} (hij : i ≤ j)
    (ha : (((a.2.map h).hom S).app i j hij).IsEquivalence) :
    (((b.2.map h).hom S).app i j hij).IsEquivalence := by
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : V = W := fst_eq e.hom
  exact Functor.isEquivalence_of_iso
    (LevelString.cellIso (LevelString.appIso ((C.stringIncl V).preimageIso e) h) S hij)

/-- The edges from a vertex of a string to itself consist of equivalences. -/
theorem isEquivalence_map_refl (a : C.StringCat m P R) (β : R) (S : Fin m → Bool) {i j : P}
    (hij : i ≤ j) : (((a.2.map (le_refl β)).hom S).app i j hij).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := 𝟭 _) (LevelString.cellIso (a.2.idIso β) S hij)

/-- The two short edges of a triangle with degenerate long edge compose to an equivalence. -/
theorem isEquivalence_comp_of_triangle (r : C.StringCat m P (Fin 3)) (v : C.StringCat m P (Fin 1))
    (e : (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj r ≅
      (restrictVertices (C := C) (SimplexCategory.σ 0).toOrderHom).obj v)
    (S : Fin m → Bool) (i j : P) (hij : i ≤ j) :
    (((r.2.map (Fin.zero_le (1 : Fin 3))).hom S).app i j hij ⋙
      ((r.2.map (Fin.le_last (1 : Fin 3))).hom S).app i j hij).IsEquivalence := by
  have : (((r.2.map (Fin.zero_le (2 : Fin 3))).hom S).app i j hij).IsEquivalence :=
    isEquivalence_map_of_iso e.symm (Fin.zero_le (1 : Fin 2)) S hij
      (isEquivalence_map_refl v (0 : Fin 1) S hij)
  exact Functor.isEquivalence_of_iso
    (LevelString.cellIso (r.2.compIso (Fin.zero_le (1 : Fin 3)) (Fin.le_last (1 : Fin 3))) S
      hij).symm

/-- The first edge of a triangle with degenerate long edge has a functor composing with it on the
right to an equivalence. -/
theorem exists_comp_isEquivalence_right {f : C.StringCat m P (Fin 2)}
    {s : C.StringCat m P (Fin 3)} {z : C.StringCat m P (Fin 1)}
    (hs : (restrictVertices (C := C) (SimplexCategory.δ 2).toOrderHom).obj s ≅ f)
    (hz : (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj s ≅
      (restrictVertices (C := C) (SimplexCategory.σ 0).toOrderHom).obj z)
    (S : Fin m → Bool) (i j : P) (hij : i ≤ j) :
    ∃ (L : LevelData k m P)
      (G : ((f.1 1).1.collage S).Cell i j hij ⥤ (L.collage S).Cell i j hij),
      (((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).app i j hij ⋙ G).IsEquivalence := by
  have := isEquivalence_comp_of_triangle s z hz S i j hij
  obtain ⟨V, x⟩ := f
  obtain rfl : _ = V := fst_eq hs.hom
  exact ⟨_, ((s.2.map (Fin.le_last (1 : Fin 3))).hom S).app i j hij,
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (Functor.isoWhiskerRight
      (LevelString.cellIso (LevelString.appIso ((C.stringIncl _).preimageIso hs)
        (Fin.zero_le (1 : Fin 2))) S hij) _) this⟩

/-- The second edge of a triangle with degenerate long edge has a functor composing with it on
the left to an equivalence. -/
theorem exists_comp_isEquivalence_left {f : C.StringCat m P (Fin 2)}
    {t : C.StringCat m P (Fin 3)} {w : C.StringCat m P (Fin 1)}
    (ht : (restrictVertices (C := C) (SimplexCategory.δ 0).toOrderHom).obj t ≅ f)
    (hw : (restrictVertices (C := C) (SimplexCategory.δ 1).toOrderHom).obj t ≅
      (restrictVertices (C := C) (SimplexCategory.σ 0).toOrderHom).obj w)
    (S : Fin m → Bool) (i j : P) (hij : i ≤ j) :
    ∃ (L : LevelData k m P)
      (G : (L.collage S).Cell i j hij ⥤ ((f.1 0).1.collage S).Cell i j hij),
      (G ⋙ ((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).app i j hij).IsEquivalence := by
  have := isEquivalence_comp_of_triangle t w hw S i j hij
  obtain ⟨V, x⟩ := f
  obtain rfl : _ = V := fst_eq ht.hom
  exact ⟨_, ((t.2.map (Fin.zero_le (1 : Fin 3))).hom S).app i j hij,
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (Functor.isoWhiskerLeft _
      (LevelString.cellIso (LevelString.appIso ((C.stringIncl _).preimageIso ht)
        (Fin.zero_le (1 : Fin 2))) S hij)) this⟩

/-- A string of length `1` is invertible exactly when all functors of its edge are equivalences. -/
theorem isInvertibleString_iff {γ : SegalGamma} {a : SimplexCategoryᵒᵖ}
    (f : (C.stringDiagram.column γ a).obj (op ⦋1⦌)) :
    IsInvertibleString (C.stringDiagram.column γ a) f ↔
      ∀ S i j h, (((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).app i j h).IsEquivalence := by
  refine ⟨?_, fun hf ↦ ⟨exists_right_inverse (C := C) f hf, exists_left_inverse (C := C) f hf⟩⟩
  rintro ⟨⟨s, z, ⟨hs⟩, ⟨hz⟩⟩, t, w, ⟨ht⟩, ⟨hw⟩⟩
  intro S i j h
  obtain ⟨_, G, _⟩ := exists_comp_isEquivalence_right (C := C) hs hz S i j h
  obtain ⟨_, G', _⟩ := exists_comp_isEquivalence_left (C := C) ht hw S i j h
  exact isEquivalence_of_comp_left_of_comp_right G' _ G

end LevelCondition

namespace moritaCondition

/-- A string of length `1` over one point is invertible exactly when the functors of its edge at
that point are equivalences. -/
theorem isInvertibleString_iff {a : SimplexCategoryᵒᵖ}
    (f : ((moritaCondition k).stringDiagram.column (SegalGamma.mk 1) a).obj (op ⦋1⦌)) :
    IsInvertibleString ((moritaCondition k).stringDiagram.column (SegalGamma.mk 1) a) f ↔
      ∀ i j h,
        (((f.2.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)).app i j h).IsEquivalence :=
  (LevelCondition.isInvertibleString_iff f).trans
    ⟨fun h ↦ h _, fun h ↦ isEquivalence_app _ h⟩

end moritaCondition

end Canon

end
