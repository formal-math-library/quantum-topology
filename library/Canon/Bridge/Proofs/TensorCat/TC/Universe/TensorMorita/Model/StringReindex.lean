import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringDiagram

/-!
# Restriction of strings along maps of points

Restriction of strings along the identities of the subsets and of the diagrams is restriction along
the map of points alone, which leaves the vertices, the edges and the icons as they are.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory

namespace Canon.LevelCondition

variable {k : Type w} [Field k] {C : LevelCondition k} {m : ℕ} {P R R' : Type} [Preorder P]
  [Preorder R] [Preorder R']

/-- Restriction of strings with any vertices along a map of points. -/
def reindexStrings (g : R' →o R) : C.StringCat m P R ⥤ C.StringCat m P R' :=
  CategoryTheory.Sigma.desc fun V ↦ LevelString.reindexFunctor g ⋙ C.stringIncl fun β ↦ V (g β)

/-- Restriction along identities and a map of points is restriction along the latter. -/
theorem restrictStrings_id_eq_reindexStrings (g : R' →o R) :
    restrictStrings (C := C) (ColourMap.id m) (OrderHom.id : P →o P) g = reindexStrings g := by
  refine stringCat_functor_ext fun V ↦ ?_
  have h : C.stringIncl V ⋙ reindexStrings (C := C) g =
      LevelString.reindexFunctor g ⋙ C.stringIncl fun β ↦ V (g β) :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  rw [stringIncl_comp_restrictStrings, h]
  exact comp_stringIncl_congr (A := C.StringsWith V)
    (W := fun β ↦ (V (g β)).pullback (ColourMap.id m) OrderHom.id) (W' := fun β ↦ V (g β))
    (F := LevelString.pullbackFunctor (ColourMap.id m) OrderHom.id g)
    (G := LevelString.reindexFunctor g) (funext fun β ↦ (V (g β)).pullback_id)
    (fun x ↦ LevelString.heq_pullback_id x g)
    fun {x y} (u : x ⟶ y) ↦ LevelString.heq_pullbackFunctor_map_id u g

end Canon.LevelCondition

end
