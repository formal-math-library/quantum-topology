import Canon.Bridge.Proofs.IntegralTransform.Surface.ChainDiagrams
import Canon.Bordism.Higher.CircleObject
import Canon.Lemmas.Bordism.Higher.IntervalFibre
import Canon.Lemmas.InfinityCat.GammaDiagonalTransformation
import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictInverse
import Canon.Lemmas.InfinityCat.RigidifiedFibre
import Canon.Lemmas.IntegralTransform.Surface.Proofs.CircleStacks
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The stacks at a circle and at a closed surface

An object of the bordisms of surfaces gives a vertex of the diagonal bordisms and a morphism an
edge, their value cells.  For a map of stacks `X ⟶ S`, the chain of the vertex of a circle has as
its only stack one equivalent over `S` to the loop stack; the chain from the edge of a closed
morphism to its last vertex has `S` itself at both ends and, between them, the mapping stack over
`S` out of the surface.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `DerivedGeometry.SurfaceTFT.valueCell`: the value cell of a vertex of the bordisms.
* `DerivedGeometry.SurfaceTFT.vertexChain`, `DerivedGeometry.SurfaceTFT.edgeChain`: the chains
  of simplices of the value cells of an object and of a morphism.

## Main results

* `DerivedGeometry.SurfaceTFT.exists_isEquivalenceOver_vertexChain_circle`
* `DerivedGeometry.SurfaceTFT.isEquivalenceOver_edgeChain_end`
* `DerivedGeometry.SurfaceTFT.exists_isEquivalenceOver_edgeChain_closed`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bundle HigherBord IntegralTransform.Surface
open CobordismGeneral.FirstVertex Set DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

variable {K : (Fin (0 + 1) → SimplexCategory)ᵒᵖ}

/-- The value cell of a vertex of the bordisms of surfaces. -/
abbrev valueCell (p : (((bordisms.{u} E).obj (1 : ℕ)).obj K) _⦋0⦌) :
    DiagonalCell.{u} E (op (K.unop 0)) :=
  (gammaDiagonal.ofUnderlying (bordisms.{u} E)).app _ (diagonalOfVertex p)

variable {E} (p : (((bordisms.{u} E).obj (1 : ℕ)).obj K) _⦋0⦌)
  {N : ℕ} {cells : Fin (N + 1) ⥤ SimplexCategoryᵒᵖ}
  (ψ : (Functor.const _).obj (op (K.unop 0)) ⟶ cells)

/-- The bordisms of a value cell, in terms of those of the vertex. -/
theorem mem_piece_valueCell (i j : Fin ((K.unop 0).len + 1))
    (Q : Set (Fin ((valueCell E p).1.obj 0).card)) (hQ : Q.Nonempty)
    (z : TotalInf 1 (K.unop 0).len) :
    z ∈ piece (cellTuple E (valueCell E p).2) Q i j ↔
      TotalInf.map (fun _ => (0 : Fin (0 + 1))) z ∈
        piece (StableStrTuple.forget (ULift.down p)) univ i j := by
  have e : cellTuple E (valueCell E p).2 = StableStrTuple.forget _ := rfl
  rw [e]
  erw [StableStrTuple.forget_gamma, piece_gamma, StableStrTuple.forget_reindex, piece_reindex,
    StableStrTuple.forget_spatial, piece_spatial]
  obtain ⟨β, hβ⟩ := hQ
  refine iff_of_eq (congrArg (fun S => z ∈ TotalInf.map (fun _ => (0 : Fin (0 + 1))) ⁻¹'
    piece (StableStrTuple.forget (ULift.down p)) S i j) (eq_univ_of_forall fun γ => ⟨β, hβ, ?_⟩))
  exact congrArg Fin.succ (Subsingleton.elim (α := Fin 1) γ β)

/-- The subspace at an entry of a chain out of a value cell. -/
theorem mem_subset_valueChain (e : ChainEntry (cellVertices (valueCell E p) ψ))
    (z : TotalInf 1 (cells.obj e.first).unop.len) :
    z ∈ (cellChain (valueCell E p) ψ).subset e ↔
      TotalInf.map (fun _ => (0 : Fin (0 + 1))) z ∈
        piece (StableStrTuple.forget (ULift.down p)) univ
          ((ψ.app e.first).unop.toOrderHom 0) ((ψ.app e.last).unop.toOrderHom 0) := by
  refine (BordChain.mem_subset _).trans ?_
  show z ∈ piece (cellTuple E ((valueCell E p).map (ψ.app e.first)).2) e.sel _ _ ↔ _
  refine (iff_of_eq (congrArg (fun t => z ∈ piece t e.sel _ _) (cellTuple_map E _ _ _))).trans ?_
  erw [piece_gamma, piece_spatial, mem_preimage, piece_reindex]
  have hn : ψ.app e.last = ψ.app e.first ≫ cells.map (homOfLE e.le) :=
    (Category.id_comp _).symm.trans (ψ.naturality (homOfLE e.le))
  refine (mem_piece_valueCell p _ _ _ ⟨(0 : Fin 1), ?_⟩ _).trans (iff_of_eq ?_)
  · refine ⟨(0 : Fin 1), ?_, ?_⟩
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    · rfl
  · refine congrArg₂ (fun w j => w ∈ piece (StableStrTuple.forget (ULift.down p)) univ
      ((ψ.app e.first).unop.toOrderHom 0) j) ?_ ?_
    · exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
    · rw [hn]
      rfl

variable (E)

/-- The chain of the value cell of an object. -/
def vertexChain (p : (bordisms.{u} E).obj (1 : ℕ) |>.Obj) :
    (nerve (diagonalBordisms.{u} E).Elements).obj (op ⦋0⦌) :=
  ComposableArrows.mk₀ ⟨op ⦋0⦌, valueCell E (K := op (HigherCat.zeroIndex 1)) p⟩

/-- The chain from the value cell of a morphism to its last vertex. -/
def edgeChain (p : ULift.{u + 2} (PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)) :
    (nerve (diagonalBordisms.{u} E).Elements).obj (op ⦋1⦌) :=
  ComposableArrows.mk₁
    (CategoryOfElements.homMk
      (F := diagonalBordisms.{u} E)
      ⟨op ⦋1⦌, valueCell E (K := op (HigherCat.NUpleSimplicialSpace.loopIndex 1
        (HigherCat.zeroIndex 0))) p⟩
      ⟨op ⦋0⦌, (diagonalBordisms.{u} E).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        (valueCell E (K := op (HigherCat.NUpleSimplicialSpace.loopIndex 1
          (HigherCat.zeroIndex 0))) p)⟩
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op rfl)

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  (hS : IsPerfectQC S)

variable {E}

/-- **The circle.** The only stack of the chain of a circle is the loop stack, over `S`. -/
theorem exists_isEquivalenceOver_vertexChain_circle
    (p : HigherCat.NUpleSimplicialSpace.Obj
      ((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1)).obj (1 : ℕ)))
    (hp : IsCircleObject p) (z : SpanShape.{u + 1} 0)
    (r : Fin ((elementsDiagram f hX hS E (vertexChain E (ULift.up p))).obj z).index.card) :
    ∃ φ : Over.mk (loopStackOver.proj f) ⟶
        (((elementsDiagram f hX hS E (vertexChain E (ULift.up p))).obj z).obj r).obj,
      IsEquivalenceOver (loopStackOver f).obj.hom
        ((((elementsDiagram f hX hS E (vertexChain E (ULift.up p))).obj z).obj r).obj).left.obj.hom
        φ.left.hom.left := by
  obtain ⟨C, j, ⟨d⟩, r₀, j', hj', hinj, -, hjj', hrange⟩ := hp
  let q := StableStrTuple.forget p
  obtain ⟨r₁, hr₁⟩ := q.2.1
  obtain ⟨σ, hI, hM⟩ := hr₁ 0
  -- the space at the entry is the manifold of `p`
  let c := vertexChain.{u} E (ULift.up p)
  let A := (cellChain (c.obj 0).2 (elementsOperators E c)).subset (ChainEntry.ofShape z r)
  have hA : A = Total.toInf '' σ.M := by
    ext y
    refine (mem_subset_valueChain (ULift.up p) (elementsOperators E c)
      (ChainEntry.ofShape z r) y).trans ?_
    have hy : TotalInf.map (fun _ => (0 : Fin (0 + 1))) y = y :=
      Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
    have h1 : ∀ i i' : Fin 1, piece q univ i i' = ⋃ β, q.1.2 β := fun i i' => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim i' 0
      exact piece_univ_full q
    refine (iff_of_eq (congrArg₂ (fun (w : TotalInf 1 0) (S : Set (TotalInf 1 0)) => w ∈ S)
      hy (h1 _ _))).trans ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim β 0] at hβ
      exact hM ▸ hβ
    · exact mem_iUnion_of_mem 0 (hM ▸ h)
  -- the fibre over the midpoint is a circle
  have hj : Continuous j := by
    rw [show j = fun x => Total.toInf ((j' x).1, (j' x).2, ExtSimplex.vertex 0) from funext hjj']
    exact continuous_toInf.comp (hj'.continuous.fst.prodMk (hj'.continuous.snd.prodMk
      continuous_const))
  have hji : Function.Injective j := fun x x' h => by
    rw [hjj', hjj'] at h
    have := congrArg (restrictInf r₀) h
    rw [restrictInf_toInf, restrictInf_toInf] at this
    exact hinj (Prod.ext (congrArg (fun y : Total r₀ 1 0 => y.1) this)
      (congrArg (fun y : Total r₀ 1 0 => y.2.1) this))
  let mid := ((σ.I 0).a 0 (ExtSimplex.vertex 0) + (σ.I 0).b 0 (ExtSimplex.vertex 0)) / 2
  have hF : range j = Total.toInf '' σ.M ∩ {y | y.2.1 0 = mid} := by
    rw [hrange, hM]
    simp only [mid, hI]
    rfl
  let F : TopCat.{0} := TopCat.of ↥(Total.toInf '' σ.M ∩ {y | y.2.1 0 = mid})
  let eF : F ≃ₜ UnitAddCircle :=
    ((Homeomorph.setCongr hF.symm).trans
      (hj.isClosedEmbedding hji).isEmbedding.toHomeomorph.symm).trans
        (d.toHomeomorph.trans (AddCircle.homeomorphCircle one_ne_zero).symm)
  obtain ⟨G, gG, a, b, ha, hb, hae, hbe⟩ :=
    exists_isEquivalenceOver_loopStackOver_of_circle f F eF
  -- the manifold retracts to that fibre
  have hmid : mid ∈ Ioo ((σ.I 0).a 0 (ExtSimplex.vertex 0))
      ((σ.I 0).b 0 (ExtSimplex.vertex 0)) := by
    have := (σ.I 0).lt 0 (ExtSimplex.vertex 0)
    constructor <;> simp only [mid] <;> linarith
  let g : C(↥A, ↥(Total.toInf '' σ.M)) := ⟨Set.inclusion hA.le, continuous_inclusion _⟩
  let ι : C(F, ↥(Total.toInf '' σ.M)) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  have hι := σ.isHomotopyEquiv_inclusion_fibre rfl hmid ι fun _ => rfl
  let η : F ⟶ TopCat.of A := TopCat.ofHom ((⟨Set.inclusion hA.ge, continuous_inclusion _⟩ :
    C(↥(Total.toInf '' σ.M), ↥A)).comp ι)
  have hη : η.hom.IsHomotopyEquiv := by
    obtain ⟨ι', h₁, h₂⟩ := hι
    exact ⟨ι'.comp g, h₁, (ContinuousMap.Homotopic.refl
      (⟨Set.inclusion hA.ge, continuous_inclusion _⟩ : C(↥(Total.toInf '' σ.M), ↥A))).comp
        (h₂.comp (ContinuousMap.Homotopic.refl g))⟩
  have hw : HigherCat.IsWeakEquivalence (singular.{u}.map η) := isWeakEquivalence_singular_map
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv η hη)
  have := animatedAlgebras.quasicategory k
  obtain ⟨e', he', heq'⟩ := pathFibreProduct.exists_strict_inverse
    (mappingStackOver (singular.{u}.obj (TopCat.of A)) f).property G.property S.property
    (mappingStackOver.proj (singular.{u}.obj (TopCat.of A)) f).hom
    (pathFibreProduct.leftFibrations_snd_of_leftFibrations _ _
      (mappingStack (singular.{u}.obj (TopCat.of A)) X).property
      (mappingStack (singular.{u}.obj (TopCat.of A)) S).property)
    ((mappingMap f (singular.{u}.map η)).hom ≫ a.hom)
    ((isEquivalenceOver_mappingMap f hw).trans (mappingStackOver _ f).property G.property hae)
    gG.hom
    (congrArg InducedCategory.Hom.hom
      ((Category.assoc (mappingMap f (singular.{u}.map η)) a gG).trans
        ((congrArg (mappingMap f _ ≫ ·) ha).trans (mappingMap_proj f _))))
  exact ⟨Over.homMk (b ≫ ObjectProperty.homMk e') ((Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (ObjectProperty.hom_ext _ he')).trans hb)),
    hbe.trans (loopStackOver f).property (mappingStackOver _ f).property heq'⟩

/-- **The ends of a closed morphism.** The stacks at the two ends of the chain of a closed
morphism are `S`. -/
theorem isEquivalenceOver_edgeChain_end
    (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)
    (hp : PBordStrGamma.IsClosedMorphism p) (z : SpanShape.{u + 1} 1) (hz : z.first = z.last)
    (r : Fin ((elementsDiagram f hX hS E (edgeChain E (ULift.up p))).obj z).index.card) :
    IsEquivalenceOver ((((elementsDiagram f hX hS E (edgeChain E (ULift.up p))).obj z).obj r).obj).left.obj.hom
      S.obj.hom ((((elementsDiagram f hX hS E (edgeChain E (ULift.up p))).obj z).obj r).obj).hom.hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨i, i', hii⟩ := z
  obtain rfl : i = i' := hz
  let c := edgeChain.{u} E (ULift.up p)
  let e := ChainEntry.ofShape (V := elementsVertices E c) (⟨i, i, hii⟩ : SpanShape.{u + 1} 1) r
  have hempty : ∀ y, y ∉ (cellChain (c.obj 0).2 (elementsOperators E c)).subset e := by
    intro y hy
    replace hy := (mem_subset_valueChain (ULift.up p) (elementsOperators E c) e y).1 hy
    let q := StableStrTuple.forget p
    let iθ : Fin ((HigherCat.NUpleSimplicialSpace.loopIndex 1
        (HigherCat.zeroIndex 0) 0).len + 1) :=
      ((elementsOperators E c).app e.first).unop.toOrderHom 0
    obtain ⟨w, hw⟩ : ∃ w : TotalInf 1 0, w = TotalInf.map (fun _ => (0 : Fin (0 + 1))) y :=
      ⟨_, rfl⟩
    have hq : w ∈ piece q univ iθ iθ := hw ▸ hy
    obtain ⟨hy₁, hy₂, hy₃⟩ := hq
    obtain ⟨β, -, hβ⟩ := mem_iUnion₂.1 hy₁
    rw [Subsingleton.elim (α := Fin 1) β 0] at hβ
    obtain ⟨hb, ha⟩ := hp w hβ
    rw [Subsingleton.elim w.2.2 (ExtSimplex.vertex 0)] at hy₂ hy₃
    have h2 : ∀ i : Fin 2, i = 0 ∨ i = Fin.last 1 := by decide
    rcases h2 iθ with h | h
    · rw [h] at hy₃
      exact lt_asymm hb hy₃
    · rw [h] at hy₂
      exact lt_asymm ha hy₂
  refine isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver _ f).property S.property
    _ fun s => isWeakEquivalence_proj_fibre_of_isEmpty f s fun n => ⟨fun σ => ?_⟩
  obtain ⟨y, hy⟩ := (TopCat.of ↥((cellChain (c.obj 0).2 (elementsOperators E c)).subset e))
    |>.toSSetObjEquiv n σ.down (Classical.arbitrary _)
  exact hempty y hy

/-- **A closed surface.** The stack between the ends of the chain of a closed morphism is the
mapping stack over `S` out of its surface. -/
theorem exists_isEquivalenceOver_edgeChain_closed
    (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)
    (z : SpanShape.{u + 1} 1) (hz : z.first = 0 ∧ z.last = 1)
    (r : Fin ((elementsDiagram f hX hS E (edgeChain E (ULift.up p))).obj z).index.card) :
    ∃ φ : Over.mk (mappingStackOver.proj (SSet.uliftFunctor.{u + 1, 0}.obj
        (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f) ⟶
        (((elementsDiagram f hX hS E (edgeChain E (ULift.up p))).obj z).obj r).obj,
      IsEquivalenceOver (mappingStackOver (SSet.uliftFunctor.{u + 1, 0}.obj
          (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f).obj.hom
        ((((elementsDiagram f hX hS E (edgeChain E (ULift.up p))).obj z).obj r).obj).left.obj.hom
        φ.left.hom.left := by
  obtain ⟨i, j, hij⟩ := z
  obtain ⟨rfl, rfl⟩ := hz
  let q := StableStrTuple.forget p
  let c := edgeChain.{u} E (ULift.up p)
  let g : Fin (1 + 1) → Fin (0 + 1) := fun _ => 0
  let A : Set (TotalInf 1 1) := (cellChain (c.obj 0).2 (elementsOperators E c)).subset
    (ChainEntry.ofShape (⟨0, 1, hij⟩ : SpanShape.{u + 1} 1) r)
  have hA : A = piece (q.spatial g) univ (0 : Fin 2) (1 : Fin 2) := by
    ext y
    refine (mem_subset_valueChain (ULift.up p) (elementsOperators E c)
      (ChainEntry.ofShape (⟨0, 1, hij⟩ : SpanShape.{u + 1} 1) r) y).trans ?_
    exact (Set.ext_iff.1 (piece_spatial g q univ (0 : Fin 2) (1 : Fin 2)) y).symm
  have hB : (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) : Set (TotalInf 1 0)) =
      piece q univ (0 : Fin 2) (1 : Fin 2) := by
    refine Eq.trans ?_ (piece_univ_full q).symm
    refine subset_antisymm (subset_iUnion (fun β => q.1.2 β) 0) (iUnion_subset fun β => ?_)
    rw [Subsingleton.elim (α := Fin 1) β 0]
    rfl
  have hg : Continuous (TotalInf.map g : TotalInf 1 1 → TotalInf 1 0) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((ExtSimplex.continuous_map g).comp (continuous_snd.comp continuous_snd)))
  have hmem : ∀ y : ↥A, TotalInf.map g y.1 ∈
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) := fun y => by
    have hy : TotalInf.map g y.1 ∈ piece q univ (0 : Fin 2) (1 : Fin 2) :=
      (Set.ext_iff.1 (piece_spatial g q univ (0 : Fin 2) (1 : Fin 2)) y.1).1
        ((Set.ext_iff.1 hA y.1).1 y.2)
    exact hB ▸ hy
  let η : TopCat.of A ⟶ PBordStrGamma.morphismSpace p :=
    TopCat.ofHom ⟨fun y => ⟨TotalInf.map g y.1, hmem y⟩,
      (hg.comp continuous_subtype_val).subtype_mk hmem⟩
  have general : ∀ {A : Set (TotalInf 1 1)} {B : Set (TotalInf 1 0)}
      (_ : A = piece (q.spatial g) univ (0 : Fin 2) (1 : Fin 2))
      (_ : B = piece q univ (0 : Fin 2) (1 : Fin 2))
      (η : C(↥A, ↥B)) (_ : ∀ y, (η y).1 = TotalInf.map g y.1), η.IsHomotopyEquiv := by
    rintro A B rfl rfl η hη
    exact isHomotopyEquiv_pieceMap q univ (Fin.zero_le _) g η hη
  have hw : HigherCat.IsWeakEquivalence (singular.{u}.map η) := isWeakEquivalence_singular_map
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv η
      (general hA hB η.hom fun _ => rfl))
  exact ⟨Over.homMk (mappingMap f (singular.{u}.map η)) (mappingMap_proj f _),
    isEquivalenceOver_mappingMap f hw⟩

end DerivedGeometry.SurfaceTFT
