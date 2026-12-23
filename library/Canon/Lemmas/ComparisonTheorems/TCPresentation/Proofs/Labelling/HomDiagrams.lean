/-
The diagrams of the cells between two 1-morphisms.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomFamilies

/-!
# The diagrams of the cells between two 1-morphisms

The cells between two 1-morphisms of a space of algebras are diagrams of chains over a cylinder,
constant at the ends and with given restrictions to the source and the target.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.homDiagram`: the diagram of a cell.
* `ComparisonTheorems.TCPresentation.homDiagram_comap_endMap`: it is constant at the ends.
* `ComparisonTheorems.TCPresentation.homDiagram_comap_ι₀`, `homDiagram_comap_ι₁`: its source and target.
-/

universe w u v

noncomputable section

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open Canon Canon.MultiSimplicialSpace InfinityCat HigherCat HigherCat.Bridge
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]
  {Y T : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {i : T ⟶ Y}

/-- The diagram of a point is natural in the multi-index. -/
theorem partDiagram_map {K K' : Fin (1 + 1 + 1) → SimplexCategory} (w : K' ⟶ K)
    (y : (((toGammaSpace T).level 1).obj (op K)) _⦋0⦌) :
    partDiagram ι i ((((toGammaSpace T).level 1).map w.op).app _ y) =
      Chains.reindex (w 2) ((partDiagram ι i (K := K) y).comap (cellShapeMap w)) := by
  refine Eq.trans ?_ (cellDiagram_map w _)
  refine congrArg cellDiagram ?_
  refine (congrArg (fun φ => (((i ≫ ι).app (1 : ℕ)).app (op K')).app _ (φ.app _ y))
    (toGammaSpace_level_map 1 w.op)).trans ?_
  exact congrArg (fun φ => φ.app (op ⦋0⦌) y) (((i ≫ ι).app (1 : ℕ)).naturality w.op)

/-- The diagram of a face that is degenerate. -/
theorem reindex_comap_eq {K K' K₀ : Fin (1 + 1 + 1) → SimplexCategory} (w : K' ⟶ K) (u : K' ⟶ K₀)
    {y : (((toGammaSpace T).level 1).obj (op K)) _⦋0⦌}
    {x : (((toGammaSpace T).level 1).obj (op K₀)) _⦋0⦌}
    (h : (((toGammaSpace T).level 1).map w.op).app _ y =
      (((toGammaSpace T).level 1).map u.op).app _ x) {L : Diagram (cellShape K₀) (RexOp.{w} k)}
    (hx : partDiagram ι i (K := K₀) x = Chains.constDiagram (K₀ 2) L) :
    Chains.reindex (w 2) ((partDiagram ι i (K := K) y).comap (cellShapeMap w)) =
      Chains.constDiagram (K' 2) (L.comap (cellShapeMap u)) :=
  (partDiagram_map w y).symm.trans ((congrArg (partDiagram ι i) h).trans
    ((partDiagram_map u x).trans (congrArg (fun D => Chains.reindex (u 2)
      (Diagram.comap (cellShapeMap u) D)) hx)))

variable {x y : ((toGammaSpace T).level 1).Object} {f g : (Hom x y).Object} {l : MultiSimplex 1}
  (z : ((Hom f g).obj (op l)) _⦋0⦌)

/-- The ends of a morphism. -/
theorem map_hom_eq {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object}
    {m : MultiSimplex n} (z : ((Hom x y).obj (op m)) _⦋0⦌) (e : Fin 2) :
    (X.map ((MultiSimplex.cons n).map (X := (⦋0⦌, m)) (Y := (⦋1⦌, m))
      (SimplexCategory.δ e, 𝟙 m)).op).app _ z.1 = objectSimplex (![y, x] e) m := by
  refine ((mem_homSubcomplex_iff_ends _).1 z.2 e).trans ?_
  exact congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => ((X.slice.obj (op ⦋0⦌)).obj (op m)).map f.op
    (objectSimplex (![y, x] e) m)) (Subsingleton.elim _ (𝟙 _)) |>.trans
      (Functor.map_id_apply ((X.slice.obj (op ⦋0⦌)).obj (op m)) _ _)

/-- The multi-index of the cells between two 1-morphisms. -/
abbrev cellIndex (l : MultiSimplex 1) : Fin (1 + 1 + 1) → SimplexCategory :=
  (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))

/-- The diagram of a cell between two 1-morphisms. -/
abbrev homDiagram (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : T ⟶ Y)
    (z : ((Hom f g).obj (op l)) _⦋0⦌) :
    Diagram (MonoidalCategoryStruct.tensorObj (chainShape.{w + 2} 1) Δ[1])
      (Chains (RexOp.{w} k) (l 0)) :=
  partDiagram ι i (K := cellIndex l) z.1.1

/-- The multi-index of the ends of the cells. -/
abbrev endIndex (l : MultiSimplex 1) : Fin (1 + 1 + 1) → SimplexCategory :=
  (MultiSimplex.cons 2).obj (⦋0⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))

/-- The inclusion of an end. -/
abbrev endIndexMap (l : MultiSimplex 1) (e : Fin 2) : endIndex l ⟶ cellIndex l :=
  (MultiSimplex.cons 2).map (X := (⦋0⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l)))
    (Y := (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))) (SimplexCategory.δ e, 𝟙 _)

/-- The inclusion of the shapes of the ends. -/
theorem cellShapeMap_endIndexMap (l : MultiSimplex 1) (e : Fin 2) :
    cellShapeMap.{u} (endIndexMap l e) = endMap e ▷ Δ[1] := by
  refine Eq.trans (congrArg (endMap e ⊗ₘ ·)
    (CategoryTheory.Functor.map_id SSet.stdSimplex.{u} ⦋1⦌)) ?_
  exact MonoidalCategory.tensorHom_id _ _

/-- The shape of the degeneration of an object. -/
theorem cellShapeMap_toZero_comp_fst (l : MultiSimplex 1) :
    cellShapeMap.{u} (MultiSimplex.toZero (endIndex l)) ≫ fst _ _ = fst _ _ := by
  refine (CartesianMonoidalCategory.tensorHom_fst _ _).trans ?_
  have h : (fun _ => MultiSimplex.toZero (endIndex l) 0 : (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ => ⦋0⦌) =
      𝟙 (fun _ : Fin 1 => (⦋0⦌ : SimplexCategory)) := funext fun _ => Subsingleton.elim _ _
  exact (congrArg (fun f => fst (chainShape.{u} 0) Δ[1] ≫ (NDelta.overFunctor.{u} 1).map f) h).trans
    ((congrArg (fst _ _ ≫ ·) ((NDelta.overFunctor.{u} 1).map_id _)).trans (Category.comp_id _))

/-- The ends of a cell are degenerate. -/
theorem map_endIndexMap (e : Fin 2) :
    (((toGammaSpace T).level 1).map (endIndexMap l e).op).app _ z.1.1 =
      (((toGammaSpace T).level 1).map (MultiSimplex.toZero (endIndex l)).op).app _ (![y, x] e) :=
  map_hom_eq z.1 e

/-- Reindexing along the identity. -/
theorem reindex_id {B : Type v} [Bicategory.{w, u} B] {K : SSet.{v}} {l : SimplexCategory}
    (X : Diagram K (Chains B l)) : Chains.reindex (𝟙 l) X = X := rfl

/-- The diagram of a cell is constant at the ends. -/
theorem homDiagram_comap_endMap (e : Fin 2) {L : Diagram (chainShape.{w + 2} 0) (RexOp.{w} k)}
    (hx : partDiagram ι i (K := MultiSimplex.zero 3) (![y, x] e) =
      Chains.constDiagram ⦋0⦌ (L.comap (fst _ _))) :
    (homDiagram ι i z).comap (endMap e ▷ Δ[1]) = Chains.constDiagram (l 0) (L.comap (fst _ _)) := by
  have h := reindex_comap_eq (ι := ι) (i := i) (endIndexMap l e) (MultiSimplex.toZero (endIndex l))
    (map_endIndexMap z e) hx
  rw [cellShapeMap_endIndexMap] at h
  have h' : Chains.reindex (𝟙 (l 0)) ((homDiagram ι i z).comap (endMap e ▷ Δ[1])) = _ := h
  refine (reindex_id _).symm.trans (h'.trans ?_)
  exact congrArg (fun a => Chains.constDiagram (l 0) (Diagram.comap a L))
    (cellShapeMap_toZero_comp_fst l)

/-- The multi-index of the 1-morphisms at the ends of the cells. -/
abbrev sideIndex (l : MultiSimplex 1) : Fin (1 + 1 + 1) → SimplexCategory :=
  (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋0⦌, l))

/-- The inclusion of a 1-morphism. -/
abbrev sideIndexMap (l : MultiSimplex 1) (e : Fin 2) : sideIndex l ⟶ cellIndex l :=
  (MultiSimplex.cons 2).map (X := (⦋1⦌, (MultiSimplex.cons 1).obj (⦋0⦌, l)))
    (Y := (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))) (𝟙 _, (MultiSimplex.cons 1).map
      (X := (⦋0⦌, l)) (Y := (⦋1⦌, l)) (SimplexCategory.δ e, 𝟙 l))

/-- The degeneration of a 1-morphism. -/
abbrev sideToEdge (l : MultiSimplex 1) :
    sideIndex l ⟶ (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2) :=
  (MultiSimplex.cons 2).map (X := (⦋1⦌, (MultiSimplex.cons 1).obj (⦋0⦌, l)))
    (Y := (⦋1⦌, MultiSimplex.zero 2)) (𝟙 _, MultiSimplex.toZero _)

/-- The source and the target of a cell are degenerate. -/
theorem map_sideIndexMap (e : Fin 2) :
    (((toGammaSpace T).level 1).map (sideIndexMap l e).op).app _ z.1.1 =
      (((toGammaSpace T).level 1).map (sideToEdge l).op).app _ (![g, f] e).1 :=
  congrArg Subtype.val (map_hom_eq z e)

/-- The inclusion of the shapes of the source and the target. -/
theorem cellShapeMap_sideIndexMap (l : MultiSimplex 1) (e : Fin 2) :
    cellShapeMap.{u} (sideIndexMap l e) = chainShape 1 ◁ SSet.stdSimplex.δ e := by
  refine Eq.trans (congrArg (· ⊗ₘ SSet.stdSimplex.δ e) ((NDelta.overFunctor.{u} 1).map_id _)) ?_
  exact MonoidalCategory.id_tensorHom _ _

/-- The shape of the degeneration of a 1-morphism. -/
theorem cellShapeMap_sideToEdge_comp_fst (l : MultiSimplex 1) :
    cellShapeMap.{u} (sideToEdge l) ≫ fst _ _ = fst _ _ := by
  refine (CartesianMonoidalCategory.tensorHom_fst _ _).trans ?_
  exact (congrArg (fst _ _ ≫ ·) ((NDelta.overFunctor.{u} 1).map_id _)).trans (Category.comp_id _)

/-- The restriction of the diagram of a cell to its source or its target. -/
theorem homDiagram_comap_δ (e : Fin 2) {L : Diagram (chainShape.{w + 2} 1) (RexOp.{w} k)}
    (hf : partDiagram ι i (K := (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2))
      (![g, f] e).1 = Chains.constDiagram ⦋0⦌ (L.comap (fst _ _))) :
    (homDiagram ι i z).comap (chainShape 1 ◁ SSet.stdSimplex.δ e) =
      Chains.constDiagram (l 0) (L.comap (fst _ _)) := by
  have h := reindex_comap_eq (ι := ι) (i := i) (sideIndexMap l e) (sideToEdge l)
    (map_sideIndexMap z e) hf
  rw [cellShapeMap_sideIndexMap] at h
  have h' : Chains.reindex (𝟙 (l 0))
    ((homDiagram ι i z).comap (chainShape 1 ◁ SSet.stdSimplex.δ e)) = _ := h
  refine (reindex_id _).symm.trans (h'.trans ?_)
  exact congrArg (fun a => Chains.constDiagram (l 0) (Diagram.comap a L))
    (cellShapeMap_sideToEdge_comp_fst l)

/-- Diagrams that are constant in a direction are determined by one value. -/
theorem eq_of_comap_fst_eq {B : Type v} [Bicategory.{w, u} B] {K L : SSet.{v}} {X X' : Diagram K B}
    (t : L _⦋0⦌) (h : X.comap (fst K L) = X'.comap (fst K L)) : X = X' :=
  congrArg (Diagram.comap (inclAt K t)) h

/-- The ends of a cylinder. -/
theorem whiskerLeft_δ_eq (K : SSet.{u}) :
    K ◁ SSet.stdSimplex.{u}.δ (n := 0) 1 = fst K Δ[0] ≫ SSet.ι₀ ∧
      K ◁ SSet.stdSimplex.{u}.δ (n := 0) 0 = fst K Δ[0] ≫ SSet.ι₁ := by
  simpa using whiskerLeft_δ_comp (𝟙 (K ⊗ Δ[1]))

/-- The ends of a diagram over a cylinder of constant chains. -/
theorem comap_ι_eq_constDiagram {B : Type v} [Bicategory.{w, u} B] {K : SSet.{v}}
    {l : SimplexCategory} {D : Diagram (MonoidalCategoryStruct.tensorObj K Δ[1]) (Chains B l)}
    {L : Diagram K B} :
    (D.comap (K ◁ SSet.stdSimplex.{v}.δ (n := 0) 1) =
        Chains.constDiagram l (L.comap (fst K Δ[0])) → D.comap SSet.ι₀ = Chains.constDiagram l L) ∧
      (D.comap (K ◁ SSet.stdSimplex.{v}.δ (n := 0) 0) =
        Chains.constDiagram l (L.comap (fst K Δ[0])) →
          D.comap SSet.ι₁ = Chains.constDiagram l L) := by
  rw [(whiskerLeft_δ_eq K).1, (whiskerLeft_δ_eq K).2]
  exact ⟨fun h => eq_of_comap_fst_eq (SSet.stdSimplex.obj₀Equiv.symm 0) h,
    fun h => eq_of_comap_fst_eq (SSet.stdSimplex.obj₀Equiv.symm 0) h⟩

/-- The source of the diagram of a cell. -/
theorem homDiagram_comap_ι₀ {L : Diagram (chainShape.{w + 2} 1) (RexOp.{w} k)}
    (hf : partDiagram ι i (K := (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)) f.1 =
      Chains.constDiagram ⦋0⦌ (L.comap (fst _ _))) :
    (homDiagram ι i z).comap SSet.ι₀ = Chains.constDiagram (l 0) L :=
  comap_ι_eq_constDiagram.1 (homDiagram_comap_δ z 1 (L := L) hf)

/-- The target of the diagram of a cell. -/
theorem homDiagram_comap_ι₁ {L : Diagram (chainShape.{w + 2} 1) (RexOp.{w} k)}
    (hf : partDiagram ι i (K := (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)) g.1 =
      Chains.constDiagram ⦋0⦌ (L.comap (fst _ _))) :
    (homDiagram ι i z).comap SSet.ι₁ = Chains.constDiagram (l 0) L :=
  comap_ι_eq_constDiagram.2 (homDiagram_comap_δ z 0 (L := L) hf)

end ComparisonTheorems.TCPresentation
