import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.DiskComponents
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardEdges
import Canon.FactorizationHomology.Coefficient

/-!
# The map from the disks to the nerve of families of sets of components

A simplex of the disks gives the chain of the families of sets of planes of its vertices, and
the chain does not depend on the paths of the simplex.

* `FactorizationHomology.Bridge.diskTag`: the map;
* `diskTag_embeddingEdge`, `diskTag_compositeSimplex`, `diskTag_homotopySimplex`: its values at
  the standard simplices of at most three planes.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

/-- A simplex of the disks, as a simplicial functor. -/
abbrev diskSimplex {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌) :
    EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin (n + 1))))
      (Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)) :=
  σ.1

theorem mem_diskSimplex {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌)
    (i : SimplicialThickening (ULift.{w + 1} (Fin (n + 1)))) (l : Fin ((diskSimplex σ).obj i).1) :
    (((diskSimplex σ).obj i).2 l).IsDiskUnion false :=
  σ.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down) l

/-- The family of a vertex of a simplex. -/
abbrev diskVertex {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌)
    (i : ULift.{w + 1} (Fin (n + 1))) : PlaneFam.{w} :=
  FamPseudo.vertexFam (diskSimplex σ) (mem_diskSimplex σ) i

/-- The morphism of a pair of vertices of a simplex. -/
def diskArrow {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌)
    {i j : ULift.{w + 1} (Fin (n + 1))} (h : i ≤ j) :
    tagOf (diskVertex σ i) ⟶ tagOf (diskVertex σ j) :=
  tagMap (X := diskVertex σ i) (Y := diskVertex σ j)
    (pointHom (diskSimplex σ) (CoherentNerve.edgePath i j h))

theorem diskArrow_refl {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌)
    (i : ULift.{w + 1} (Fin (n + 1))) : diskArrow σ (le_refl i) = 𝟙 _ := by
  have e : pointHom (diskSimplex σ) (CoherentNerve.edgePath i i le_rfl) = 𝟙 (diskVertex σ i).1 :=
    FamPseudo.pointHom_edgePath_self (diskSimplex σ) i
  unfold diskArrow
  rw [e]
  exact tagMap_id _

theorem diskArrow_trans {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌)
    {i j l : ULift.{w + 1} (Fin (n + 1))} (h : i ≤ j) (h' : j ≤ l) :
    diskArrow σ (h.trans h') = diskArrow σ h ≫ diskArrow σ h' := by
  obtain ⟨γ, -⟩ := Quotient.exists_rep (FamPseudo.triangleClass (diskSimplex σ) h h')
  exact (tagMap_eq_of_joined (X := diskVertex σ i) (Y := diskVertex σ l) ⟨γ⟩).trans
    (tagMap_comp (X := diskVertex σ i) (Y := diskVertex σ j) (Z := diskVertex σ l) _ _)

/-- The chain of a simplex. -/
def diskChain {n : ℕ} (σ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋n⦌) :
    ComposableArrows Tagged.{w} n where
  obj i := tagOf (diskVertex σ (ULift.up i))
  map {i j} h := diskArrow σ (i := ULift.up i) (j := ULift.up j) (show i ≤ j from leOfHom h)
  map_id i := diskArrow_refl σ (ULift.up i)
  map_comp {i j l} h h' :=
    diskArrow_trans σ (i := ULift.up i) (j := ULift.up j) (l := ULift.up l)
      (show i ≤ j from leOfHom h) (show j ≤ l from leOfHom h')

theorem tagMap_congr {X Y X' Y' : PlaneFam.{w}} (hX : X = X') (hY : Y = Y') {f : X.1 ⟶ Y.1}
    {f' : X'.1 ⟶ Y'.1} (h : HEq f f') : HEq (tagMap f) (tagMap f') := by
  subst hX hY
  obtain rfl := eq_of_heq h
  rfl

/-- The map from the disks to the nerve of the completed category. -/
def diskTag : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ nerve Tagged.{w} where
  app d := ↾fun σ => diskChain (n := d.unop.len) σ
  naturality d d' g := by
    ext σ
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => ?_
    exact tagMap_congr rfl rfl (heq_of_eq (FamPseudo.pointHom_edgePath_comap (diskSimplex σ)
      g.unop.toOrderHom.uliftMap (i := ⟨i⟩) (j := ⟨j⟩) (show i ≤ j from leOfHom h)))

/-- A family of planes with at most three members is standard. -/
theorem isStandard_planes {n : ℕ} (hn : n < 4)
    (h : ∀ i, (((Disk2Op.planes.{w + 1} n)).2 i).IsDiskUnion false) :
    IsStandard ⟨Disk2Op.planes.{w + 1} n, h⟩ :=
  ⟨hn, fun _ => DiskCover.card_eq_one _⟩

theorem tagOf_planes (n : Fin 4)
    (h : ∀ i, (((Disk2Op.planes.{w + 1} n.1)).2 i).IsDiskUnion false) :
    tagOf ⟨Disk2Op.planes.{w + 1} n.1, h⟩ = stdTag n :=
  tagOf_of_isStandard (isStandard_planes n.2 h)

theorem index_eqToHom_tagged {a b : Tagged.{w}} (e : a = b) (i : Fin (tagComp a).card) :
    (eqToHom e).hom.index i =
      some (Fin.cast (congrArg (fun a => (tagComp a).card) e) i) := by
  subst e
  rfl

/-- A morphism of planes gives the standard morphism of its map of indices. -/
theorem tagMap_planes {n m : Fin 4}
    (f : Disk2Op.planes.{w + 1} n.1 ⟶ Disk2Op.planes.{w + 1} m.1)
    {α : Fin n.1 → Option (Fin m.1)} (hα : Fam.Hom.index f = α)
    (hn : ∀ i, (((Disk2Op.planes.{w + 1} n.1)).2 i).IsDiskUnion false)
    (hm : ∀ i, (((Disk2Op.planes.{w + 1} m.1)).2 i).IsDiskUnion false) :
    tagMap (X := ⟨_, hn⟩) (Y := ⟨_, hm⟩) f =
      eqToHom (tagOf_planes n hn) ≫ stdMor α ≫ eqToHom (tagOf_planes m hm).symm := by
  have h1 : eqToHom (tagOf_planes n hn).symm ≫ tagMap (X := ⟨_, hn⟩) (Y := ⟨_, hm⟩) f ≫
      eqToHom (tagOf_planes m hm) = stdMor α := by
    refine (eq_stdMor _).trans (congrArg stdMor (funext fun i => ?_))
    change ((eqToHom (tagOf_planes n hn).symm).hom.index i).bind
      (fun a => ((tagMap (X := ⟨_, hn⟩) (Y := ⟨_, hm⟩) f).hom.index a).bind
        (eqToHom (tagOf_planes m hm)).hom.index) = α i
    refine (congrArg (Option.bind · _) (index_eqToHom_tagged _ i)).trans ?_
    change ((tagMap (X := ⟨_, hn⟩) (Y := ⟨_, hm⟩) f).hom.index _).bind _ = _
    refine (congrArg (Option.bind · _) (index_tagMap _ _)).trans ?_
    rw [hα]
    cases hi : α i with
    | none => exact (congrArg (fun o => (Option.map _ o).bind _) hi)
    | some j =>
      exact (congrArg (fun o => (Option.map _ o).bind _) hi).trans (index_eqToHom_tagged _ _)
  rw [← h1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The value at the edge of an embedding of planes. -/
theorem diskTag_embeddingEdge {n m : Fin 4} (f : Disk2Op.PlanesEmbedding n.1 m.1) :
    diskTag.{w}.app (op ⦋1⦌) (Disk2Op.embeddingEdge f) =
      ComposableArrows.mk₁ (stdMor fun i => some (f.index i)) := by
  refine ComposableArrows.ext₁ (tagOf_planes n _) (tagOf_planes m _) ?_
  refine Eq.trans ?_ (tagMap_planes f.toHom (α := fun i => some (f.index i)) rfl _ _)
  exact congrArg tagMap (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{w + 1} 1 ⋙ ComposableArrows.mk₁ f.toHom) ⟨0⟩ ⟨1⟩ (Fin.zero_le _))

/-- The value at a simplex with given first and second edge. -/
theorem diskTag_of_faces {a b c : Fin 4} (s : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋2⦌)
    {f : Disk2Op.PlanesEmbedding a.1 b.1} {g : Disk2Op.PlanesEmbedding b.1 c.1}
    (h₂ : (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ 2 s = Disk2Op.embeddingEdge f)
    (h₀ : (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ 0 s = Disk2Op.embeddingEdge g) :
    diskTag.{w}.app (op ⦋2⦌) s = ComposableArrows.mk₂ (stdMor fun i => some (f.index i))
      (stdMor fun i => some (g.index i)) := by
  let x : ComposableArrows Tagged.{w} 2 := diskTag.{w}.app (op ⦋2⦌) s
  have e₂ : (nerve Tagged.{w}).δ 2 x = ComposableArrows.mk₁ (stdMor fun i => some (f.index i)) :=
    ((SSet.δ_naturality_apply diskTag 2 s).symm.trans (congrArg _ h₂)).trans
      (diskTag_embeddingEdge f)
  have e₀ : (nerve Tagged.{w}).δ 0 x = ComposableArrows.mk₁ (stdMor fun i => some (g.index i)) :=
    ((SSet.δ_naturality_apply diskTag 0 s).symm.trans (congrArg _ h₀)).trans
      (diskTag_embeddingEdge g)
  refine ComposableArrows.ext₂
    (congrArg (fun y : ComposableArrows Tagged.{w} 1 => y.obj 0) e₂)
    (congrArg (fun y : ComposableArrows Tagged.{w} 1 => y.obj 1) e₂)
    (congrArg (fun y : ComposableArrows Tagged.{w} 1 => y.obj 1) e₀) ?_ ?_
  · exact Functor.congr_hom e₂ (homOfLE (Fin.zero_le (1 : Fin 2)))
  · exact Functor.congr_hom e₀ (homOfLE (Fin.zero_le (1 : Fin 2)))

/-- The value at the simplex of two composable embeddings. -/
theorem diskTag_compositeSimplex {a b c : Fin 4} (f : Disk2Op.PlanesEmbedding a.1 b.1)
    (g : Disk2Op.PlanesEmbedding b.1 c.1) :
    diskTag.{w}.app (op ⦋2⦌) (Disk2Op.compositeSimplex f g) = ComposableArrows.mk₂
      (stdMor fun i => some (f.index i)) (stdMor fun i => some (g.index i)) :=
  diskTag_of_faces _ (Subtype.ext (δ_two_triangle _ _ _)) (Subtype.ext (δ_zero_triangle _ _ _))

/-- The value at the simplex of an isotopy. -/
theorem diskTag_homotopySimplex {a b : Fin 4}
    (H : unitInterval → Disk2Op.PlanesEmbedding a.1 b.1)
    (hindex : ∀ t, (H t).index = (H 1).index)
    (hcont : ∀ i, Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      (H q.1).map i q.2) :
    diskTag.{w}.app (op ⦋2⦌) (Disk2Op.homotopySimplex H hindex hcont) = ComposableArrows.mk₂
      (stdMor fun i => some ((H 1).index i)) (𝟙 (stdTag b)) :=
  (diskTag_of_faces (Disk2Op.homotopySimplex H hindex hcont) (f := H 1)
    (g := Disk2Op.PlanesEmbedding.refl b.1)
    (Subtype.ext (δ_two_triangle _ _ _)) (Subtype.ext (δ_zero_triangle _ _ _))).trans
    (congrArg (ComposableArrows.mk₂ _) (eq_stdMor (𝟙 (stdTag b))).symm)

end FactorizationHomology.Bridge

end
