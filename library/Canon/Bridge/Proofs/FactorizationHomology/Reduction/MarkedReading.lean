/-
The functor on families of marked surfaces read from a map out of the marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.DiskFunctor
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Indices
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringClass
import Canon.FactorizationHomology.MarkedPointModule

/-!
# The reading of a map on marked surfaces

A map from the marked surfaces to presentable linear categories over pointed finite sets is read
at all families of marked surfaces, covering morphisms and paths.

* `FactorizationHomology.Bridge.coveringPart`: the marked surfaces as a part of the nerve.
* `markedData`, `markedReading`: the data and the functor on families, whose values are the
  products of the categories; `isStrictId_markedReading`, `index_markedData`.
* `arr_markedData`: the readings of edges with known values, and
  `arr_markedData_chart` for the pushforward along a chart.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

universe w

theorem exists_face_edge (a b : Fin 4) (h : a ≤ b) :
    ∃ (l : Fin 4) (a' b' : Fin 3), a' ≤ b' ∧ l.succAbove a' = a ∧ l.succAbove b' = b := by
  revert h a b
  decide

theorem eq_or_exists_face (a b : Fin 3) (h : a ≤ b) :
    a = b ∨ ∃ l : Fin 3, l.succAbove 0 = a ∧ l.succAbove 1 = b := by
  revert h a b
  decide

theorem simplexHom_ext_one {n : ℕ} {e e' : ⦋1⦌ ⟶ ⦋n⦌} (h₀ : e.toOrderHom 0 = e'.toOrderHom 0)
    (h₁ : e.toOrderHom 1 = e'.toOrderHom 1) : e = e' :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    fin_cases i
    · exact h₀
    · exact h₁))

/-- The marked surfaces as a part of the nerve of families: the covering morphisms. -/
abbrev coveringPart : NervePart MarkedPointSurface.forget.{w + 1}
    MarkedPointSurface.continuous_comp.{w + 1} coveringClass.{w + 1}.Wide where
  toFam :=
    { obj := fun X => X.fam
      map := fun F => F.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  continuous_map _ _ := continuous_induced_dom
  continuous_comp := coveringClass.continuous_comp
  mem _ := True
  sub := Mkd2Op.coveringSubcomplex
  vertex_mem _ := Mkd2Op.mem_zero _
  edge_mem _ _ f := Mkd2Op.edge_mem _ f.2
  triangle_mem {X Y Z} _ _ _ f g h γ e := by
    rcases eq_or_exists_face (e.toOrderHom 0) (e.toOrderHom 1)
      (e.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))) with he | ⟨l, h₀, h₁⟩
    · rw [show e = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ (e.toOrderHom 0)
        from simplexHom_ext_one rfl he.symm, op_comp, Functor.map_comp_apply]
      exact Mkd2Op.edgeCovers_degenerate _ _
    · rw [show e = SimplexCategory.δ l from simplexHom_ext_one h₀.symm h₁.symm,
        ← SimplicialObject.δ_def]
      fin_cases l
      · exact Eq.mpr (congrArg Mkd2Op.EdgeCovers (OperadicNerve.δ_zero_triangle f.1 g.1 γ))
          ((Mkd2Op.edgeCovers_edge_iff g.1).2 g.2)
      · exact Eq.mpr (congrArg Mkd2Op.EdgeCovers (OperadicNerve.δ_one_triangle f.1 g.1 γ))
          ((Mkd2Op.edgeCovers_edge_iff h.1).2 h.2)
      · exact Eq.mpr (congrArg Mkd2Op.EdgeCovers (OperadicNerve.δ_two_triangle f.1 g.1 γ))
          ((Mkd2Op.edgeCovers_edge_iff f.1).2 f.2)
  tetrahedron_mem s hs e := by
    obtain ⟨l, a, b, hab, ha, hb⟩ := exists_face_edge (e.toOrderHom 0) (e.toOrderHom 1)
      (e.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))
    have he : SimplexCategory.mkHom
        ⟨![a, b], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact hab⟩ ≫
          SimplexCategory.δ l = e :=
      simplexHom_ext_one ha hb
    rw [← he, op_comp, Functor.map_comp_apply, ← SimplicialObject.δ_def]
    exact hs l _

variable {k : Type w} [CommRing k] (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)

/-- The data of a map on marked surfaces. -/
abbrev markedData : CellMap k (coveringPart.{w}.sub : SSet.{w + 2}) :=
  CellMap.ofHom 𝔾

/-- The functor on families of marked surfaces read from a map on marked surfaces: the products
of the categories, the functors of covering morphisms and the isomorphisms of their paths. -/
def markedReading :
    DiskFunctor.{w, w + 1} (C := coveringClass.{w + 1}.Wide) coveringClass.continuous_comp
      (fun _ => True) :=
  readFunctor (markedData 𝔾)

theorem isStrictId_markedReading : (markedReading 𝔾).IsStrictId :=
  ⟨readFunctor_map_id (markedData 𝔾), readFunctor_mapId (markedData 𝔾)⟩

variable {𝔾}

theorem markedData_proj (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2) :
    (markedData 𝔾).toHom ≫ PrOp.proj k =
      coveringPart.{w}.sub.ι ≫ OperadicNerve.proj _ _ :=
  (congrArg (· ≫ PrOp.proj k) (CellMap.toHom_ofHom 𝔾)).trans h

/-- A family of categories has as many members as the family of marked surfaces. -/
theorem card_markedData (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (X : {_X : coveringClass.{w + 1}.Wide // True}) :
    (readObj (markedData 𝔾) X).1 = X.1.fam.1 :=
  card_readObj (markedData_proj h) X

/-- The index map of the functor of a covering morphism is that of the morphism. -/
theorem index_markedData (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    {X Y : {_X : coveringClass.{w + 1}.Wide // True}} (f : X.1 ⟶ Y.1) (i : Fin X.1.fam.1) :
    (PrOp.Fam.Hom.index (readHom (markedData 𝔾) f) (Fin.cast (card_markedData h X).symm i)).map
        (Fin.cast (card_markedData h Y)) = OperadicNerve.Fam.Hom.index f.1 i :=
  index_readHom (markedData_proj h) f i

/-- The reading of an edge with a known value. -/
theorem arr_markedData {X Y : {_X : coveringClass.{w + 1}.Wide // True}} (f : X.1 ⟶ Y.1)
    {A B : PrOp.Fam.{w} k} (g : A ⟶ B)
    (h : 𝔾.app (op ⦋1⦌) ⟨OperadicNerve.edge f.1, Mkd2Op.edge_mem _ f.2⟩ = PrOp.edge g) :
    (⟨readObj (markedData 𝔾) X, readObj (markedData 𝔾) Y, readHom (markedData 𝔾) f⟩ : Arr k) =
      ⟨A, B, g⟩ :=
  CellMap.arr_eq_of_app_edge 𝔾 (partEdge (P := coveringPart.{w}) f) g h

/-- The morphism of one-member families of a chart, among the covering morphisms. -/
def chartMorphism {S : Surface.{w + 1} false} (e : Surface.plane.{w + 1} false ⟶ S) :
    (⟨Fam.singleObj _ _ markedPlane⟩ : coveringClass.{w + 1}.Wide) ⟶
      ⟨Fam.singleObj _ _ (ofChart e)⟩ :=
  ⟨MarkedPointSurface.singleHom (chartHom e), coversMarks_chartHom e⟩

/-- The reading of a chart is the pushforward. -/
theorem arr_markedData_chart {S : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S}
    {M D : CategoryTheory.Pr.{w, w, w + 1} k} {i : M.carrier ⥤ D.carrier}
    (hi : IsPointPushforward 𝔾 e M D i) :
    ∃ hi', (⟨_, _, readHom (markedData 𝔾) (X := ⟨⟨Fam.singleObj _ _ markedPlane⟩, trivial⟩)
        (Y := ⟨⟨Fam.singleObj _ _ (ofChart e)⟩, trivial⟩) (chartMorphism e)⟩ : Arr k) =
      ⟨single M, single D, Hom.ofFunctor i hi'⟩ :=
  hi.imp fun _ h => arr_markedData (X := ⟨⟨Fam.singleObj _ _ markedPlane⟩, trivial⟩)
    (Y := ⟨⟨Fam.singleObj _ _ (ofChart e)⟩, trivial⟩) (chartMorphism e) _ h

end FactorizationHomology.Bridge

end
