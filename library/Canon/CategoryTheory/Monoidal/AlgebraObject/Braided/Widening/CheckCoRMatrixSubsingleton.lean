import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided

universe v u w

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {k : Type w} [CommRing k] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- Uniqueness of the co-R-matrix: if `F(F̄) ⊗ F(F̄)`, with the maps `F ι_V ⊗ F ι_W`, is universal
among families `g_{V,W} : F(V ⊗ ᘁV) ⊗ F(W ⊗ ᘁW) → M` dinatural in `V` and in `W`, for every
module `M` (that is, `F` carries `F̄ ⊗ F̄` to the coend over pairs), then any two co-R-matrices of
`H = F(F̄)` agree. The hypothesis is the universal property itself, not the conclusion. -/
theorem LyubashenkoCoend.CoRMatrix.subsingleton_of_universal (A : LyubashenkoCoend C)
    (hF : ∀ (M : ModuleCat.{w} k)
      (g : ∀ (V W : C) [HasLeftDual V] [HasLeftDual W],
        F.obj (V ⊗ (ᘁV)) ⊗ F.obj (W ⊗ (ᘁW)) ⟶ M),
      (∀ (V V' W : C) [HasLeftDual V] [HasLeftDual V'] [HasLeftDual W] (f : V ⟶ V'),
        F.map (V ◁ leftAdjointMate f) ▷ F.obj (W ⊗ (ᘁW)) ≫ g V W =
          F.map (f ▷ (ᘁV')) ▷ F.obj (W ⊗ (ᘁW)) ≫ g V' W) →
      (∀ (V W W' : C) [HasLeftDual V] [HasLeftDual W] [HasLeftDual W'] (f : W ⟶ W'),
        F.obj (V ⊗ (ᘁV)) ◁ F.map (W ◁ leftAdjointMate f) ≫ g V W =
          F.obj (V ⊗ (ᘁV)) ◁ F.map (f ▷ (ᘁW')) ≫ g V W') →
      ∃! h : F.obj A.X ⊗ F.obj A.X ⟶ M, ∀ (V W : C) [HasLeftDual V] [HasLeftDual W],
        (F.map (A.ι V) ⊗ₘ F.map (A.ι W)) ≫ h = g V W) :
    Subsingleton (A.CoRMatrix F) := by
  constructor
  rintro ⟨r, hr⟩ ⟨r', hr'⟩
  have d1 : ∀ (V V' W : C) [HasLeftDual V] [HasLeftDual V'] [HasLeftDual W] (f : V ⟶ V'),
      F.map (V ◁ leftAdjointMate f) ▷ F.obj (W ⊗ (ᘁW)) ≫ (F.map (A.ι V) ⊗ₘ F.map (A.ι W)) ≫ r =
        F.map (f ▷ (ᘁV')) ▷ F.obj (W ⊗ (ᘁW)) ≫ (F.map (A.ι V') ⊗ₘ F.map (A.ι W)) ≫ r := by
    intro V V' W _ _ _ f
    simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, ← F.map_comp,
      A.dinatural]
  have d2 : ∀ (V W W' : C) [HasLeftDual V] [HasLeftDual W] [HasLeftDual W'] (f : W ⟶ W'),
      F.obj (V ⊗ (ᘁV)) ◁ F.map (W ◁ leftAdjointMate f) ≫ (F.map (A.ι V) ⊗ₘ F.map (A.ι W)) ≫ r =
        F.obj (V ⊗ (ᘁV)) ◁ F.map (f ▷ (ᘁW')) ≫ (F.map (A.ι V) ⊗ₘ F.map (A.ι W')) ≫ r := by
    intro V W W' _ _ _ f
    simp only [tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← F.map_comp, A.dinatural]
  obtain ⟨h, -, huniq⟩ :=
    hF _ (fun V W _ _ => (F.map (A.ι V) ⊗ₘ F.map (A.ι W)) ≫ r) d1 d2
  have e1 : r = h := huniq r fun _ _ _ _ => rfl
  have e2 : r' = h := huniq r' fun V W _ _ => by rw [hr', hr]
  subst e1
  subst e2
  rfl

end CategoryTheory.BraidedCategory
