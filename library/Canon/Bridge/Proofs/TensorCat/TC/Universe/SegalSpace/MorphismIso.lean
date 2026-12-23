import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.InvertibleClass
import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.MorphismClass

/-!
# Components of objects and invertible morphisms

In an injectively fibrant multi-simplicial space every class of the line along the first index is
that of a morphism. If that line is complete, two objects lie in one component exactly when some
pair of morphisms between them has inverse classes.

See more: Calaque, Scheimbauer, *A note on the (∞,n)-category of cobordisms*, Sections 1.2-1.3.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace Canon.MultiSimplicialSpace

open SimplicialSpace PathGroupoid

variable {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object}

/-- Every class between two objects is that of a morphism. -/
theorem morphismClass_surjective' (hX : IsInjectivelyFibrant X) :
    Function.Surjective (morphismClass' (x := x) (y := y)) := by
  intro c
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  let k := MultiSimplex.zero n
  have : ∀ a, SSet.KanComplex ((firstLine' X).obj a) :=
    fun a ↦ IsInjectivelyFibrant.kanComplex_obj hX _
  have := fibration_source_target hX k
  let p := lift (X.sourceMap.app (op k)) (X.targetMap.app (op k))
  let b : ((X.slice.obj (op ⦋0⦌)).obj (op k) ⊗ (X.slice.obj (op ⦋0⦌)).obj (op k)) _⦋1⦌ :=
    ((VertexFibreSimplex'.edge s 0).edge, (VertexFibreSimplex'.edge s 1).edge)
  have hδ₁ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
  have hδ₀ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have hsrc : ∀ {l : SimplexCategoryᵒᵖ} (σ : ((firstLine' X) _⦋1⦌).obj l),
      (X.sourceMap.app (op k)).app l σ = ((firstLine' X).vertexMap' ⦋1⦌ 0).app l σ := fun σ ↦
    congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
      ((X.slice.map θ.op).app (op k)).app _ σ) hδ₁
  have htgt : ∀ {l : SimplexCategoryᵒᵖ} (σ : ((firstLine' X) _⦋1⦌).obj l),
      (X.targetMap.app (op k)).app l σ = ((firstLine' X).vertexMap' ⦋1⦌ 1).app l σ := fun σ ↦
    congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
      ((X.slice.map θ.op).app (op k)).app _ σ) hδ₀
  obtain ⟨e, he, hp⟩ := exists_lift_edge p s.simplex 0 b (Prod.ext
    ((VertexFibreSimplex'.edge s 0).tgt_eq.trans (hsrc s.simplex).symm)
    ((VertexFibreSimplex'.edge s 1).tgt_eq.trans (htgt s.simplex).symm))
  have hb : p.app _ (SimplicialObject.δ ((firstLine' X) _⦋1⦌) 1 e) =
      ((lineObject' x, lineObject' y) : _ × _) := by
    refine (SSet.δ_naturality_apply p 1 e).trans ?_
    rw [hp]
    exact Prod.ext (VertexFibreSimplex'.edge s 0).src_eq (VertexFibreSimplex'.edge s 1).src_eq
  have mem : ∀ (z : X.Object) (τ : ((firstLine' X) _⦋0⦌) _⦋0⦌), τ = lineObject' z →
      τ ∈ (SSet.Subcomplex.ofSimplex (objectSimplex z k)).obj _ := fun z τ h ↦
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨𝟙 _, (CategoryTheory.Functor.map_id_apply _ _ _).trans h.symm⟩
  refine ⟨⟨((firstLine' X) _⦋1⦌).δ 1 e, mem x _ (congrArg Prod.fst hb),
    mem y _ (congrArg Prod.snd hb)⟩, ?_⟩
  refine π₀_mk_eq_of_related' ⟨SSet.Edge.mk e rfl he, fun i ↦ ?_⟩
  refine triangle_congr' (a := SSet.Edge.id _) (b := VertexFibreSimplex'.edge s i)
    (c := VertexFibreSimplex'.edge s i) (by rw [cls_id, Category.id_comp])
    (ofSimplex_edge' _ _ i).symm ?_ rfl
  fin_cases i
  · exact ((congrArg Prod.fst hp).symm.trans (hsrc e)).trans rfl
  · exact ((congrArg Prod.snd hp).symm.trans (htgt e)).trans rfl

/-- Objects that lie in one component of the line along the first index do so among the objects. -/
theorem π₀_mk_eq_of_lineObject' {x y : X.Object}
    (h : SSet.π₀.mk (lineObject' x) = SSet.π₀.mk (lineObject' y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  let q : MultiSimplex.zero (n + 1) ⟶
      (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n) :=
    fun i ↦ Fin.cases (𝟙 _) (fun _ ↦ 𝟙 _) i
  have key : ∀ z : X.Object, (X.map q.op).app _ (lineObject' z) = z := fun z ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ q.op).symm _) z).trans ?_
    refine (congrArg (fun u ↦ (X.map u).app _ z) (Quiver.Hom.unop_inj (funext fun j ↦
      Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ (𝟙 _)) : _ = 𝟙 _)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) _) z
  exact (congrArg SSet.π₀.mk (key x)).symm.trans
    ((SSet.mapπ₀_mk (X.map q.op) (lineObject' x)).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans
      ((SSet.mapπ₀_mk (X.map q.op) (lineObject' y)).trans (congrArg SSet.π₀.mk (key y)))))

/-- The objects of the line along the first index of two objects in one component lie in one
component. -/
theorem π₀_mk_lineObject' (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (lineObject' x) = SSet.π₀.mk (lineObject' y) :=
  (SSet.mapπ₀_mk (X.map (MultiSimplex.toZero
      ((MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n))).op) x).symm.trans
    ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ y))

/-- In an injectively fibrant multi-simplicial space whose line along the first index is complete,
objects lie in one component exactly when some morphisms between them have inverse classes. -/
theorem π₀_mk_eq_iff_exists_inverse' (hX : IsInjectivelyFibrant X)
    (hc : (firstLine' X).IsCompleteSegalSpace) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ ∃ (f : (Hom x y).Object) (g : (Hom y x).Object),
      HomClass'.comp hc.toIsSegalSpace (morphismClass' f) (morphismClass' g) =
          HomClass'.id (lineObject' x) ∧
        HomClass'.comp hc.toIsSegalSpace (morphismClass' g) (morphismClass' f) =
          HomClass'.id (lineObject' y) := by
  have hS := hc.toIsSegalSpace
  have := hS.isKan
  constructor
  · intro h
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (π₀_mk_lineObject' h)
    have hv : ∀ i, ((firstLine' X).vertexMap' ⦋1⦌ i).app (op ⦋0⦌)
        (((firstLine' X).σ 0).app _ (lineObject' y)) = lineObject' y := fun i ↦ by
      rw [SimplicialObject.σ_def, vertexFibre'.const_map_apply (SimplexCategory.σ 0) i,
        Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _), op_id,
        (firstLine' X).map_id]
      rfl
    let s : ((firstLine' X).vertexFibre' (a := ⦋1⦌) ![lineObject' x, lineObject' y]) _⦋0⦌ :=
      { simplex := ((firstLine' X).σ 0).app _ (lineObject' y)
        path := ![edgePath' e, edgePath' (SSet.Edge.id (lineObject' y))]
        path_zero := Fin.forall_fin_two.2 ⟨edgePath_zero' _, edgePath_zero' _⟩
        path_one := Fin.forall_fin_two.2
          ⟨(edgePath_one' _).trans (congrArg _ (hv 0).symm),
            (edgePath_one' _).trans (congrArg _ (hv 1).symm)⟩ }
    obtain ⟨d, hd, hd'⟩ := (HomotopyCategory'.isIso_of_degenerate hS (a := ⟨lineObject' x⟩)
      (b := ⟨lineObject' y⟩) s (lineObject' y) rfl).out
    obtain ⟨f, hf⟩ := morphismClass_surjective' hX (SSet.π₀.mk s)
    obtain ⟨g, hg⟩ := morphismClass_surjective' hX d
    refine ⟨f, g, ?_, ?_⟩
    · rw [hf, hg]; exact hd
    · rw [hf, hg]; exact hd'
  · rintro ⟨f, g, hfg, hgf⟩
    let a : HomotopyCategory' (firstLine' X) hS := ⟨lineObject' x⟩
    let b : HomotopyCategory' (firstLine' X) hS := ⟨lineObject' y⟩
    have hiso : IsIso (show a ⟶ b from morphismClass' f) := ⟨morphismClass' g, hfg, hgf⟩
    obtain ⟨p, q, hp, hq, hpq⟩ := HomotopyCategory'.exists_conj hS (a := a) (b := b)
      (vertexFibre'.ofSimplex (b := ⦋1⦌) f.1 (vertexMap_hom' f))
    have he : IsIso (HomotopyCategory'.edgeClass hS f.1) := by
      have h₁ : IsIso (p ≫ HomotopyCategory'.edgeClass hS f.1 ≫ q) :=
        (MorphismProperty.isomorphisms.iff _).1 (hpq ▸ (MorphismProperty.isomorphisms.iff _).2 hiso)
      have h₂ := @IsIso.of_isIso_comp_left _ _ _ _ _ p _ hp h₁
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ q hq h₂
    have hmem : f.1 ∈ ((firstLine' X).invertibleEdges).obj (op ⦋0⦌) := fun i ↦ by
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ _ i) (𝟙 _)]
      refine ⟨f.1, ?_, (HomotopyCategory'.isInvertibleEdge_iff_isIso hS f.1).2 he⟩
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    obtain ⟨z, hz⟩ := hc.complete.bijective_mapπ₀.2 (SSet.π₀.mk ⟨f.1, hmem⟩)
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk] at hz
    replace hz : SSet.π₀.mk (((firstLine' X).σ 0).app _ z) = SSet.π₀.mk f.1 :=
      (SSet.mapπ₀_mk ((firstLine' X).invertibleEdges).ι _).symm.trans
        ((congrArg (SSet.mapπ₀ _) hz).trans (SSet.mapπ₀_mk _ _))
    have hend : ∀ i : Fin 2, SSet.π₀.mk z = SSet.π₀.mk (![lineObject' x, lineObject' y] i) :=
      fun i ↦ by
        refine Eq.trans ?_ (congrArg SSet.π₀.mk (vertexMap_hom' f i).symm)
        refine Eq.trans ?_ ((SSet.mapπ₀_mk ((firstLine' X).vertexMap' ⦋1⦌ i) _).symm.trans
          ((congrArg (SSet.mapπ₀ _) hz).trans (SSet.mapπ₀_mk _ _)))
        refine congrArg SSet.π₀.mk (Eq.symm ?_)
        rw [SimplicialObject.σ_def, vertexFibre'.const_map_apply (SimplexCategory.σ 0) i,
          Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _), op_id,
          (firstLine' X).map_id]
        rfl
    exact π₀_mk_eq_of_lineObject' ((hend 0).symm.trans (hend 1))

end Canon.MultiSimplicialSpace
