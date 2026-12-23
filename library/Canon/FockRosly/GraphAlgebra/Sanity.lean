import Canon.FurtherTheory.PowerDatum.Sanity
import Canon.FockRosly.Bracket.Sanity
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.FurtherTheory.FockRosly.Covariance
import Canon.Lemmas.FurtherTheory.FockRosly.HandleExchange
import Canon.Lemmas.FurtherTheory.FockRosly.InverseEntries
import Canon.Lemmas.FurtherTheory.FockRosly.LineEntries
import Canon.Lemmas.FurtherTheory.FockRosly.Subdivision
import Canon.Lemmas.FurtherTheory.FockRosly.TensorPower
import Canon.Lemmas.FurtherTheory.HadicRepAlgebra.CrossedProduct
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Supplements.FockRosly.TurnedPower
import Canon.Lemmas.FurtherNotions.FockRosly.Orientation
import Canon.Models.FurtherTheory.FockRosly.PatternAlgebra
import Canon.Models.FurtherTheory.FockRosly.Sl2Entries
import Canon.Models.FurtherNotions.FockRosly.BackwardsPattern

/-!
# Tests for the graph algebra

Some tests speak of the entries `holonomyEntry` of the holonomy of an edge `e` in a representation
`W` as a linear map `entry` on the object `W ⊗ W*` of the two legs of `e`, the source leg first.

* `graphAlgebra_eq`: any braided structure with the braidings of the R-matrix gives the same graph
  algebra.
* Relations, for every ciliated graph: `product_unlinked`, `product_nested` and `product_linked`
  give the exchange of the entries of two handles by the braidings of unlinked, nested and linked
  handles, `product_fork` that for edges that only leave one vertex together,
  `holonomyEntry_commute` that for edges without a common vertex, and `product_loop` and
  `product_edge` are the products of the entries of one edge. The entries generate the algebra.
* `exists_algEquiv_orientation`: it does not depend on the orientation of the edges.
* `isUnit_holonomyEntry`: the matrix of a holonomy is invertible.
* `exists_subdivision`: the product of the matrices of two holonomies along a path satisfies
  precisely the relations of the matrix of the holonomy of one edge.
* Action of the quantum group: on a loop it is that on `W ⊗ W*`, on an edge between two vertices
  that on `W` at the source and on `W*` at the target, and an edge is not acted on elsewhere.
* `exists_tensorPower`: the graph algebra is the tensor power of the coend of the entries with one
  factor for each edge, `exists_tensorPowMul`: with the product of Definition 5.11, and
  `toCompletion_injective`: it embeds in its h-adic completion.
* `exists_coendMap`: the entries of an edge form a copy of the coend, which is the direct sum of the
  spaces `W* ⊗ W` of the simple representations `W` (`exists_directSum_entries`).
* `exists_algEquiv_pattern`: for the graph with one vertex of a gluing pattern it is the algebra
  `GluingPattern.algebra` of the pattern, for the inverse braiding, and
  `exists_algEquiv_graphAlgebra`: for the standard graph of a surface it is `AGS.graphAlgebra`.
* `exists_algEquiv_backwards`: with the feet of the gluing pattern in decreasing order it is the
  algebra of the pattern for the braiding itself, and `footProduct_crossing`: two handles are
  exchanged by the linked crossing, the nested crossing (`footProduct_exchange`) or the braiding
  (`footProduct_braiding`).
* `exists_latticeAlgebra`: the lattice algebra, which also contains the quantum group of the gauge
  group, is the crossed product of the graph algebra with it.
* Examples for quantum `sl₂`: the quantised functions on `SL₂` on an edge between two vertices, the
  reflection equation on a loop, and the exchange relations of two linked loops.
* Examples for the quantum group of the line: `exists_algHom_line` gives the representations, with
  the quantum torus for two linked loops and, for the zero form, points of the torus on the edges.
-/

namespace Combinatorics.CiliatedGraph.GraphAlgebraSanity

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep BracketSanity DefectTQFT.FockRosly FurtherTheory
  FurtherTheory.FockRosly FurtherTheory.PowerDatumSanity FurtherNotions

noncomputable section

section Braiding

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **A given braiding**: the graph algebra formed with any braided structure that has the values of
the R-matrix is the graph algebra. -/
theorem graphAlgebra_eq {S : Set H} (hS : Γ.IsOrientation S)
    [b : BraidedCategory (HadicWeightRep Λ B α)]
    (hR : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom) :
    Γ.GraphAlgebra hS hR = graphAlgebra Γ hS Λ B α := by
  obtain rfl := (existsUnique_braidedCategory Λ B α).unique hR (isRMatrixBraiding_braiding Λ B α)
  rfl

end Braiding

attribute [local instance] rMatrixBraided

section Graphs

/-- Two loops at one vertex, with half-edges `0`, `2` and `1`, `3`, met in the order of the
numbers: the ends alternate. -/
def twoLoops : CiliatedGraph Unit (Fin 4) where
  vert _ := ()
  flip h := h + 2
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

/-- One edge between two vertices. -/
def edgeGraph : CiliatedGraph (Fin 2) (Fin 2) where
  vert h := h
  flip h := h + 1
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

theorem sources_isOrientation : twoLoops.IsOrientation sources := by
  intro h
  fin_cases h <;> simp [twoLoops, sources]

theorem twoLoops_before_iff (h h' : Fin 4) : twoLoops.Before h h' ↔ h < h' :=
  ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ⟨rfl, hlt⟩⟩

theorem edgeGraph_not_before (h h' : Fin 2) : ¬ edgeGraph.Before h h' := by
  rintro ⟨hv, hlt⟩
  have : h = h' := hv
  subst this
  exact lt_irrefl (α := {k : Fin 2 // edgeGraph.vert k = edgeGraph.vert h}) ⟨h, rfl⟩ hlt

/-- One loop at one vertex, leaving first. -/
def singleLoop : CiliatedGraph Unit (Fin 2) where
  vert _ := ()
  flip h := h + 1
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

theorem isOrientation_zero : edgeGraph.IsOrientation {0} ∧ singleLoop.IsOrientation {0} := by
  constructor <;> intro h <;> fin_cases h <;> simp [edgeGraph, singleLoop]

theorem singleLoop_before_iff (h h' : Fin 2) : singleLoop.Before h h' ↔ h < h' :=
  ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ⟨rfl, hlt⟩⟩

/-- A loop that leaves first: its target legs cross, then the source leg crosses the target
leg of the other factor. -/
theorem crossingList_singleLoop :
    singleLoop.crossingList 0 0 = [(true, true), (true, false)] := by
  simp [crossingList, singleLoop_before_iff, edgeEnd, show singleLoop.flip 0 = 1 from rfl]

/-- On an edge between two vertices only the target legs cross. -/
theorem crossingList_segment : edgeGraph.crossingList 0 0 = [(true, true)] := by
  simp [crossingList, edgeGraph_not_before, edgeEnd,
    show edgeGraph.flip 0 = 1 from rfl]

theorem crossingList_linkedLoops :
    twoLoops.crossingList 0 1 = [(true, false)] ∧
      twoLoops.crossingList 1 0 = [(true, true), (false, false), (true, false)] := by
  constructor <;>
    simp [crossingList, twoLoops_before_iff, edgeEnd, show twoLoops.flip 0 = 2 from rfl,
      show twoLoops.flip 1 = 3 from rfl]

end Graphs

section Handles

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (S : Set H)

/-- The half-edges `a`, `b`, `c`, `d` lie at one vertex, in this order. -/
def InOrder (a b c d : H) : Prop :=
  Γ.Before a b ∧ Γ.Before b c ∧ Γ.Before c d

variable {S : Set H} {Γ}

/-- The comparisons of four half-edges in an order. -/
theorem InOrder.all {a b c d : H} : InOrder Γ a b c d → Γ.Before a b ∧ Γ.Before a c ∧
    Γ.Before a d ∧ Γ.Before b c ∧ Γ.Before b d ∧ Γ.Before c d :=
  fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, before_trans h₁ h₂, before_trans h₁ (before_trans h₂ h₃), h₂,
    before_trans h₂ h₃, h₃⟩

variable (hS : Γ.IsOrientation S)

variable (Γ) in
/-- The entries `Γ.holonomyEntry hS e W φ v` of the holonomy of `e` in `W` as a linear map on the
legs `v ⊗ φ`, with the source leg first. -/
def entry (e : S) (W : HadicWeightRep Λ B α) : (W ⊗ dual W).M →ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α :=
  TensorProduct.lift (Γ.holonomyEntry hS e W).flip

theorem entry_eq (e : S) (W : HadicWeightRep Λ B α) :
    entry Γ hS e W = (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W ∘ₗ
      (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

variable (Γ) in
/-- The products of an entry of `e` and one of `f`. -/
def product (e f : S) (W W' : HadicWeightRep Λ B α) :
    ((W ⊗ dual W) ⊗ (W' ⊗ dual W')).M →ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α :=
  LinearMap.mul' ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) ∘ₗ
    TensorProduct.map (entry Γ hS e W) (entry Γ hS f W')

theorem product_eq (e f : S) (W W' : HadicWeightRep Λ B α) :
    product Γ hS e f W W' = legProduct Γ false false e f W W' := by
  rw [product, entry_eq, entry_eq]
  exact TensorProduct.ext' fun _ _ => (map_mul (RelationAlgebra.mk Γ S) _ _).symm

/-- The entries generate the graph algebra. -/
theorem adjoin_entry : Algebra.adjoin ℂ⟦X⟧ {a : graphAlgebra Γ hS Λ B α |
    ∃ (e : S) (W : HadicWeightRep Λ B α) (z : (W ⊗ dual W).M), entry Γ hS e W z = a} = ⊤ := by
  refine eq_top_iff.2 ((adjoin_entries (Γ := Γ) (S := S)).ge.trans (Algebra.adjoin_mono ?_))
  rintro _ ⟨e, W, z, rfl⟩
  refine ⟨e, W, (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M).symm z, ?_⟩
  rw [entry_eq]
  exact congrArg ((RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W)
    ((TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M).apply_symm_apply z)

/-- **The exchange of two handles** that leave first, at the levels `s` and `t` of a vertex. -/
theorem product_exchange {e f : S} {s t : Bool → ℕ} (h : IsLevel Γ e.1 f.1 s t)
    (he : Γ.Before e.1 (Γ.flip e.1)) (hf : Γ.Before f.1 (Γ.flip f.1)) (hs : s false < s true)
    (ht : t false < t true) (W W' : HadicWeightRep Λ B α) :
    product Γ hS e f W W' = product Γ hS f e W' W ∘ₗ
      exchangeMap (s false, s true) (t false, t true) W (dual W) W' (dual W') := by
  rw [product_eq, product_eq]
  exact legProduct_exchange h (if_pos he) (if_pos hf) hs ht W W'

/-- **Unlinked handles**: their entries are exchanged by the braiding. -/
theorem product_unlinked {e f : S} (h : InOrder Γ e.1 (Γ.flip e.1) f.1 (Γ.flip f.1))
    (W W' : HadicWeightRep Λ B α) :
    product Γ hS e f W W' =
      product Γ hS f e W' W ∘ₗ (β_ (W ⊗ dual W) (W' ⊗ dual W')).hom.hom := by
  have hl : IsLevel Γ e.1 f.1 (fun x => cond x 1 0) fun x => cond x 3 2 := by
    rintro (_ | _) (_ | _) <;> simp [edgeEnd, h.all]
  rw [← inversePairCrossing_unlinked W (dual W) W' (dual W') (p := (0, 1)) (q := (2, 3)) (by decide)
    (by decide) (by decide)]
  exact product_exchange hS hl h.all.1 h.all.2.2.2.2.2 (by decide) (by decide) W W'

/-- **Nested handles**: their entries are exchanged by the nested crossing. -/
theorem product_nested {e f : S} (h : InOrder Γ e.1 f.1 (Γ.flip f.1) (Γ.flip e.1))
    (W W' : HadicWeightRep Λ B α) :
    product Γ hS e f W W' =
      product Γ hS f e W' W ∘ₗ (nestedCrossing W (dual W) W' (dual W')).hom := by
  have hl : IsLevel Γ e.1 f.1 (fun x => cond x 3 0) fun x => cond x 2 1 := by
    rintro (_ | _) (_ | _) <;> simp [edgeEnd, h.all]
  rw [← inversePairCrossing_nested W (dual W) W' (dual W') (p := (0, 3)) (q := (1, 2)) (by decide)
    (by decide) (by decide)]
  exact product_exchange hS hl h.all.2.2.1 h.all.2.2.2.1 (by decide) (by decide) W W'

/-- **Linked handles**: their entries are exchanged by the linked crossing. -/
theorem product_linked {e f : S} (h : InOrder Γ e.1 f.1 (Γ.flip e.1) (Γ.flip f.1))
    (W W' : HadicWeightRep Λ B α) :
    product Γ hS e f W W' =
      product Γ hS f e W' W ∘ₗ (linkedCrossing W (dual W) W' (dual W')).hom := by
  have hl : IsLevel Γ e.1 f.1 (fun x => cond x 2 0) fun x => cond x 3 1 := by
    rintro (_ | _) (_ | _) <;> simp [edgeEnd, h.all]
  rw [← inversePairCrossing_linked W (dual W) W' (dual W') (p := (0, 2)) (q := (1, 3)) (by decide)
    (by decide) (by decide)]
  exact product_exchange hS hl h.all.2.1 h.all.2.2.2.2.1 (by decide) (by decide) W W'

/-- The entries are natural in the representation. -/
theorem entry_natural (e : S) {W W' : HadicWeightRep Λ B α} (g : W ⟶ W')
    (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    entry Γ hS e W (v ⊗ₜ LinearMap.dualMap g.hom φ) = entry Γ hS e W' (g.hom v ⊗ₜ φ) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inl ⟨e, W, W', g, φ, v, rfl, rfl⟩)

/-- The entries of the trivial representation are scalars. -/
theorem entry_trivial (e : S) (φ : Module.Dual ℂ⟦X⟧ (trivial Λ B α).M) (v : (trivial Λ B α).M) :
    entry Γ hS e (trivial Λ B α) (v ⊗ₜ φ) = algebraMap ℂ⟦X⟧ _ (φ v) :=
  (RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inr (.inl ⟨e, φ, v, rfl, rfl⟩))).trans (AlgHom.commutes _ _)

/-- The product of a loop that leaves first: both legs of the second entry pass the target leg of
the first. -/
def loopProduct (W W' : HadicWeightRep Λ B α) :
    ((W ⊗ dual W) ⊗ (W' ⊗ dual W')).M →ₗ[ℂ⟦X⟧] ((W ⊗ W') ⊗ dual (W ⊗ W')).M :=
  TensorProduct.map LinearMap.id (tensorForm W' W) ∘ₗ (loopCrossing W (dual W) W' (dual W')).hom

/-- The product of an edge between two vertices: the target legs pass each other. -/
def edgeProduct (W W' : HadicWeightRep Λ B α) :
    ((W ⊗ dual W) ⊗ (W' ⊗ dual W')).M →ₗ[ℂ⟦X⟧] ((W ⊗ W') ⊗ dual (W ⊗ W')).M :=
  TensorProduct.map LinearMap.id (tensorForm W' W ∘ₗ (β_ (dual W') (dual W)).inv.hom) ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ W.M (dual W).M W'.M (dual W').M).toLinearMap

/-- **A loop that leaves first**: the product of two entries is an entry of the tensor product. -/
theorem product_loop {e : S} (h : Γ.Before e.1 (Γ.flip e.1)) (W W' : HadicWeightRep Λ B α) :
    product Γ hS e e W W' = entry Γ hS e (W ⊗ W') ∘ₗ loopProduct W W' := by
  rw [product_eq, entry_eq]
  exact legProduct_self_leaving h W W'

/-- **An edge between two vertices**: the product of two entries is an entry of the tensor
product. -/
theorem product_edge {e : S} (h : Γ.vert (Γ.flip e.1) ≠ Γ.vert e.1) (W W' : HadicWeightRep Λ B α) :
    product Γ hS e e W W' = entry Γ hS e (W ⊗ W') ∘ₗ edgeProduct W W' := by
  have n (x : H) : ¬Γ.Before x x := fun i => before_asymm Γ i i
  have hb : ¬Γ.Before e.1 (Γ.flip e.1) := fun i => h i.1.symm
  have hb' : ¬Γ.Before (Γ.flip e.1) e.1 := fun i => h i.1
  have hr : Γ.reorder e.1 e.1 W W' = legCrossing W W' true true := by
    simp [reorder, crossingList, edgeEnd, hb, hb', n, Γ.flip_ne e.1]
  have hs : Function.Surjective (slot22 (crossingOp (dual W') (dual W)) :
      Module.End ℂ⟦X⟧ ((W.M ⊗[ℂ⟦X⟧] (dual W).M) ⊗[ℂ⟦X⟧] (W'.M ⊗[ℂ⟦X⟧] (dual W').M))) :=
    surjective_conj _ (LinearMap.lTensor_surjective _
      fun z => ⟨_, crossingOp_crossInv (dual W') (dual W) z⟩)
  refine (LinearMap.cancel_right hs).1 (TensorProduct.ext_fourfold' fun v φ w ψ => ?_)
  have h₁ := LinearMap.congr_fun (legCrossing_slot22 W W' false false)
    ((v ⊗ₜ[ℂ⟦X⟧] φ) ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] ψ))
  have h₂ := LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom
    (β_ (dual W') (dual W)).hom_inv_id) (ψ ⊗ₜ[ℂ⟦X⟧] φ)
  have h₃ := (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ W.M (dual W).M W'.M (dual W').M
    ).apply_symm_apply ((v ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] crossingOp (dual W') (dual W) (φ ⊗ₜ[ℂ⟦X⟧] ψ))
  rw [product_eq]
  refine (congrArg (fun x => RelationAlgebra.mk Γ S (freeProduct S e e W W' x)) h₁.symm).trans ?_
  refine (congrArg (fun T : Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') =>
    RelationAlgebra.mk Γ S (freeProduct S e e W W' (T ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w))))) hr.symm).trans ?_
  refine (mk_freeProduct_self e W W' φ v ψ w).trans ?_
  exact congrArg (entry Γ hS e (W ⊗ W')) ((congrArg (TensorProduct.map LinearMap.id
    (tensorForm W' W ∘ₗ (β_ (dual W') (dual W)).inv.hom)) h₃).trans
      (congrArg (fun x => (v ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] tensorForm W' W x) h₂)).symm

/-- **Edges without a common vertex**: the entries of their holonomies commute. -/
theorem holonomyEntry_commute {e f : S}
    (h : ∀ a b, Γ.vert (Γ.edgeEnd e.1 a) ≠ Γ.vert (Γ.edgeEnd f.1 b)) (W W' : HadicWeightRep Λ B α)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    Commute (Γ.holonomyEntry hS e W φ v) (Γ.holonomyEntry hS f W' ψ w) := by
  have hne : e ≠ f := by
    rintro rfl
    exact h true true rfl
  have hl {e f : S} (h : ∀ a b, Γ.vert (Γ.edgeEnd e.1 a) ≠ Γ.vert (Γ.edgeEnd f.1 b))
      (W W' : HadicWeightRep Λ B α) : Γ.reorder e.1 f.1 W W' = 1 := by
    have h₁ (a b) : ¬Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd e.1 a) := fun i => h a b i.1.symm
    have h₂ (a b) : Γ.edgeEnd f.1 b ≠ Γ.edgeEnd e.1 a := fun i => h a b (congrArg Γ.vert i.symm)
    have h₃ : Γ.crossingList e.1 f.1 = [] := by simp [crossingList, h₁, h₂]
    simp [reorder, h₃]
  have key := mk_freeProduct_reorder (Γ := Γ) hne W W' ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w))
  rw [hl h, hl fun a b => (h b a).symm] at key
  exact (map_mul (RelationAlgebra.mk Γ S) _ _).symm.trans (key.trans (map_mul _ _ _))

/-- **A fork**: edges that have only the vertex of their sources in common, with `e` first there.
The braiding exchanges the source legs. -/
theorem product_fork {e f : S} (h : Γ.Before e.1 f.1)
    (h' : ∀ a b, Γ.vert (Γ.edgeEnd e.1 a) = Γ.vert (Γ.edgeEnd f.1 b) → a = false ∧ b = false)
    (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) :
    LinearMap.mul' ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) ∘ₗ
        TensorProduct.map (Γ.holonomyEntry hS e W φ) (Γ.holonomyEntry hS f W' ψ) =
      LinearMap.mul' ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) ∘ₗ
        TensorProduct.map (Γ.holonomyEntry hS f W' ψ) (Γ.holonomyEntry hS e W φ) ∘ₗ
          (β_ W W').hom.hom := by
  have hne : e ≠ f := by
    rintro rfl
    exact before_asymm Γ h h
  have h₁ (a b : Bool) : ¬Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd e.1 a) := fun i => by
    obtain ⟨rfl, rfl⟩ := h' a b i.1.symm
    exact before_asymm Γ h i
  have h₂ (a b : Bool) : Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b) ↔ a = false ∧ b = false :=
    ⟨fun i => h' a b i.1, by rintro ⟨rfl, rfl⟩; exact h⟩
  have h₃ (a b : Bool) : Γ.edgeEnd e.1 a ≠ Γ.edgeEnd f.1 b := fun i => by
    obtain ⟨rfl, rfl⟩ := h' a b (congrArg Γ.vert i)
    exact hne (Subtype.ext i)
  have hl : Γ.crossingList e.1 f.1 = [] := by
    simp [crossingList, h₁, fun a b => (h₃ a b).symm]
  have hl' : Γ.crossingList f.1 e.1 = [(false, false)] := by
    rw [crossingList]
    split_ifs <;> simp [h₂, h₃]
  have hr : Γ.reorder e.1 f.1 W W' = 1 := by simp [reorder, hl]
  have hr' : Γ.reorder f.1 e.1 W' W = legCrossing W' W false false := by simp [reorder, hl']
  refine TensorProduct.ext' fun v w => ?_
  have key := mk_freeProduct_reorder (Γ := Γ) hne W W' ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w))
  rw [hr, hr'] at key
  refine ((map_mul (RelationAlgebra.mk Γ S) _ _).symm.trans key).trans ?_
  exact LinearMap.congr_fun (f := (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeProduct S f e W' W ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W').M (dual W).M W'.M W.M).toLinearMap ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ _ _ (ψ ⊗ₜ φ))
    (g := LinearMap.mul' ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) ∘ₗ
        TensorProduct.map (Γ.holonomyEntry hS f W' ψ) (Γ.holonomyEntry hS e W φ))
    (TensorProduct.ext' fun _ _ => map_mul (RelationAlgebra.mk Γ S) _ _)
    ((β_ W W').hom.hom (v ⊗ₜ w))

/-! ### The action of the quantum group -/

section Action

open Classical in
variable (Γ) in
/-- The generator `g` of the quantum group at the vertex `u`, on the graph algebra. -/
def vertexOp (u : V) (g : 𝔥 ⊕ ι ⊕ ι) : Module.End ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) :=
  (graphAlgebra Γ hS Λ B α).op (atFactor u g)

theorem vertexOp_eq_gaugeOp [d : DecidableEq V] (u : V) (g : 𝔥 ⊕ ι ⊕ ι) :
    vertexOp Γ hS (Λ := Λ) (B := B) (α := α) u g = gaugeOp hS (atFactor u g) := by
  rw [Subsingleton.elim d (Classical.decEq V)]
  rfl

theorem vertexOp_eq (u : V) (g : 𝔥 ⊕ ι ⊕ ι) :
    vertexOp Γ hS (Λ := Λ) (B := B) (α := α) u g = corner (gaugeMatrix hS u g) := by
  classical
  exact powerOp_atFactor (op := fun u g => corner (gaugeMatrix hS u g))
    (isPowerGenerated_gaugeMatrix hS).corner_zero u g

theorem vertexOp_entry (e : S) (W : HadicWeightRep Λ B α) (u : V) (g : 𝔥 ⊕ ι ⊕ ι)
    (z : (W ⊗ dual W).M) :
    vertexOp Γ hS u g (entry Γ hS e W z) =
      RelationAlgebra.mk Γ S (freeEntry S e W (entryMatrix Γ u e.1 W g 0 1
        (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M z))) := by
  rw [vertexOp_eq, entry_eq]
  exact congrFun₂ (gaugeMatrix_entry hS u g e (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M z)) 0 1

/-- A loop that leaves first: the quantum group acts on its entries as on `W ⊗ W*`. -/
theorem isEquivariant_loop {e : S} (h : Γ.Before e.1 (Γ.flip e.1)) (W : HadicWeightRep Λ B α) :
    IsEquivariant (vertexOp Γ hS (Γ.vert e.1)) (W ⊗ dual W) (entry Γ hS e W) := by
  intro g
  have hv : Γ.vert (Γ.flip e.1) = Γ.vert e.1 := h.1.symm
  have he : endsAt Γ (Γ.vert e.1) e.1 = [false, true] := by
    simp [endsAt, endOrder, edgeEnd, h, hv]
  refine LinearMap.ext fun z => ((vertexOp_entry hS e W _ g z).trans ?_).symm
  have k : (legMatrix (dual W) W g false * legMatrix (dual W) W g true) 0 1
      (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M z) =
        TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M (generatorOp (W ⊗ dual W) g z) := by
    refine (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).injective ?_
    refine (LinearMap.congr_fun (intertwines_comm W (dual W) g 0 1)
      (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M z)).trans ?_
    rw [generatorMatrix_zero_one]
    exact (congrArg (generatorOp (W ⊗ dual W) g) (TensorProduct.comm_comm _ _ _ z)).trans
      (TensorProduct.comm_comm _ _ _ _).symm
  rw [entryMatrix, he, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton]
  rw [entry_eq]
  exact congrArg (fun y => RelationAlgebra.mk Γ S (freeEntry S e W y)) k

/-- At its source the holonomy of an edge between two vertices is acted on through the vector. -/
theorem op_source {e : S} (h : Γ.vert (Γ.flip e.1) ≠ Γ.vert e.1) (W : HadicWeightRep Λ B α)
    (g : 𝔥 ⊕ ι ⊕ ι) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    vertexOp Γ hS (Γ.vert e.1) g (Γ.holonomyEntry hS e W φ v) =
      Γ.holonomyEntry hS e W φ (generatorOp W g v) := by
  have hb : ¬Γ.Before e.1 (Γ.flip e.1) := fun i => h i.1.symm
  have he : endsAt Γ (Γ.vert e.1) e.1 = [false] := by
    simp [endsAt, endOrder, edgeEnd, hb, h]
  refine (vertexOp_entry hS e W _ g (v ⊗ₜ φ)).trans ?_
  rw [entryMatrix, he, List.map_singleton, List.prod_singleton, ← generatorMatrix_zero_one]
  rfl

/-- At its target the holonomy of an edge between two vertices is acted on through the form. -/
theorem op_target {e : S} (h : Γ.vert (Γ.flip e.1) ≠ Γ.vert e.1) (W : HadicWeightRep Λ B α)
    (g : 𝔥 ⊕ ι ⊕ ι) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    vertexOp Γ hS (Γ.vert (Γ.flip e.1)) g (Γ.holonomyEntry hS e W φ v) =
      Γ.holonomyEntry hS e W (generatorOp (dual W) g φ) v := by
  have hb : ¬Γ.Before e.1 (Γ.flip e.1) := fun i => h i.1.symm
  have he : endsAt Γ (Γ.vert (Γ.flip e.1)) e.1 = [true] := by
    simp [endsAt, endOrder, edgeEnd, hb, h.symm]
  refine (vertexOp_entry hS e W _ g (v ⊗ₜ φ)).trans ?_
  rw [entryMatrix, he, List.map_singleton, List.prod_singleton, ← generatorMatrix_zero_one]
  rfl

/-- Away from its ends an edge is not acted on. -/
theorem op_away {e : S} {u : V} (h : Γ.vert e.1 ≠ u) (h' : Γ.vert (Γ.flip e.1) ≠ u)
    (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (z : (W ⊗ dual W).M) :
    vertexOp Γ hS u g (entry Γ hS e W z) = 0 := by
  have he : endsAt Γ u e.1 = [] := by
    unfold endsAt endOrder
    split_ifs <;> simp [edgeEnd, h, h']
  rw [vertexOp_entry, entryMatrix, he, List.map_nil, List.prod_nil, Matrix.one_apply_ne (by decide),
    LinearMap.zero_apply, map_zero, map_zero]
  rfl

end Action

end Handles

section Inverse

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **Orientation**: the graph algebras of two orientations of the edges are isomorphic, with the
same action of the quantum group at each vertex. -/
theorem exists_algEquiv_orientation {S S' : Set H} (hS : Γ.IsOrientation S)
    (hS' : Γ.IsOrientation S') :
    ∃ Φ : graphAlgebra Γ hS Λ B α ≃ₐ[ℂ⟦X⟧] graphAlgebra Γ hS' Λ B α,
      ∀ u g a, Φ (vertexOp Γ hS u g a) = vertexOp Γ hS' u g (Φ a) :=
  (exists_graphAlgebra_algEquiv Λ B α hS hS').imp fun _ h _ _ => h _

/-- **Inverse holonomies**: in every basis of a representation the matrix of the holonomy of an edge
is invertible over the completed graph algebra. -/
theorem isUnit_holonomyEntry {S : Set H} (hS : Γ.IsOrientation S) (e : S)
    (W : HadicWeightRep Λ B α) {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℂ⟦X⟧ W.M) : IsUnit (Matrix.of fun i j =>
      Hadic.toCompletion ℂ (graphAlgebra Γ hS Λ B α) (Γ.holonomyEntry hS e W (b.coord i) (b j))) :=
  isUnit_entryArray (fun X Y z => (crossingOp_sub_mem (isRMatrixBraiding_braiding Λ B α X Y) z).imp
    fun _ hw => eq_add_of_sub_eq' hw.symm) e W b

/-- **The subdivision of a link**: let the edge `f` leave the vertex at which `e` arrives, before
`e` in the order of this vertex, and let the path of the two run through three vertices. The product
of the matrices of their holonomies satisfies precisely the relations of the matrix of the holonomy
of one edge between two vertices. -/
theorem exists_subdivision {S : Set H} (hS : Γ.IsOrientation S) {e f : S}
    (h : Γ.Before f.1 (Γ.flip e.1)) (he : Γ.vert e.1 ≠ Γ.vert f.1)
    (hf : Γ.vert (Γ.flip f.1) ≠ Γ.vert f.1) (hef : Γ.vert (Γ.flip f.1) ≠ Γ.vert e.1) :
    ∃ Φ : graphAlgebra edgeGraph isOrientation_zero.1 Λ B α →ₐ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α,
      Function.Injective Φ ∧ ∀ (W : HadicWeightRep Λ B α) {n : ℕ}
        (b : Module.Basis (Fin n) ℂ⟦X⟧ W.M),
        (Matrix.of fun i j => Φ (edgeGraph.holonomyEntry isOrientation_zero.1 ⟨0, rfl⟩ W
            (b.coord i) (b j))) =
          (Matrix.of fun i j => Γ.holonomyEntry hS f W (b.coord i) (b j)) *
            Matrix.of fun i j => Γ.holonomyEntry hS e W (b.coord i) (b j) := by
  obtain ⟨Φ, hi, hΦ⟩ := exists_algHom_path (Λ := Λ) (B := B) (α := α) hS
    (isRMatrixBraiding_braiding Λ B α) h he hf hef isOrientation_zero.1
    (fun a b => Subtype.ext (a.2.trans b.2.symm)) ⟨0, rfl⟩ (by decide)
  refine ⟨Φ, fun x y hxy => FurtherTheory.FockRosly.toCompletion_injective edgeGraph
    isOrientation_zero.1 (isRMatrixBraiding_braiding Λ B α) (hi ?_), fun W n b =>
      Matrix.ext fun i j => ?_⟩
  · exact (Hadic.completionMap_toCompletion ℂ Φ x).trans
      ((congrArg _ hxy).trans (Hadic.completionMap_toCompletion ℂ Φ y).symm)
  · rw [Matrix.mul_apply]
    exact (hΦ W (b.coord i ⊗ₜ b j)).trans (pathEntry_tmul b (b.coord i) (b j))

/-- **Each vertex**: with the action at one vertex the graph algebra is an algebra in the category
of representations of the quantum group itself. That of a graph with a single vertex, such as that
of a gluing pattern, has no other action. -/
theorem exists_atVertex {S : Set H} (hS : Γ.IsOrientation S) (u : V) :
    ∃ (A : HadicRepAlgebra.{0, 0, 1} Λ B α) (e : graphAlgebra Γ hS Λ B α ≃ₐ[ℂ⟦X⟧] A),
      ∀ g a, e (vertexOp Γ hS u g a) = A.op g (e a) := by
  classical
  exact ⟨factorAlgebra (graphAlgebra Γ hS Λ B α) u, AlgEquiv.refl, fun _ _ => rfl⟩

/-- **Different vertices**: the actions of the quantum group at two vertices commute. -/
theorem commute_vertexOp {S : Set H} (hS : Γ.IsOrientation S) {u v : V} (huv : u ≠ v)
    (g g' : 𝔥 ⊕ ι ⊕ ι) :
    Commute (vertexOp Γ hS (Λ := Λ) (B := B) (α := α) u g) (vertexOp Γ hS v g') := by
  classical
  exact commute_op (graphAlgebra Γ hS Λ B α).iSup_range huv g g'

end Inverse

section TensorPower

variable {V H : Type} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {S : Set H}
  (hS : Γ.IsOrientation S)
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **The graph algebra is the tensor power** of `F_A`, the coend of the entries, with one factor
for each edge, by ordered products of entries. -/
theorem exists_tensorPower {m : ℕ} (σ : Fin m ≃ S) :
    ∃ Ψ : (⨂[ℂ⟦X⟧] _ : Fin m, EntryCoend Λ B α) ≃ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α, ∀ c,
      Ψ (PiTensorProduct.tprod ℂ⟦X⟧ c) = (List.ofFn fun i => coendEntry Γ S (σ i) (c i)).prod :=
  exists_linearEquiv_coend Γ hS (isRMatrixBraiding_braiding Λ B α) σ

open GluingPattern Supplements.FockRosly in
variable (Λ B α) in
/-- The factor `i` of the tensor power of `F_A`, with units in the other factors. -/
def factorMap (m : ℕ) (i : Fin m) :
    EntryCoend Λ B α →ₗ[ℂ⟦X⟧] (tensorPow (coendModule Λ B α) m : ModuleCat ℂ⟦X⟧) :=
  (AGS.factorIncl (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ⟦X⟧ _ coendOne)) m i).hom

open GluingPattern Supplements.FockRosly in
variable (Λ B α) in
/-- The product of Definition 5.11 on the tensor power of `F_A` for the edges `e 0, …, e (m - 1)`:
two entries of one edge are multiplied in its factor, and those of two edges cross as the half-edges
of these do. -/
def powerMul (e : ℕ → H) (m : ℕ) :
    tensorPow (coendModule Λ B α) m ⊗ tensorPow (coendModule Λ B α) m ⟶
      tensorPow (coendModule Λ B α) m :=
  tensorPowMul (fun i => ModuleCat.ofHom (edgeMul Γ (e i)))
    (fun i j => ModuleCat.ofHom (edgeSwap Γ (e j) (e i))) m

open GluingPattern Supplements.FockRosly Classical in
/-- **The product of the tensor power**: for every ciliated graph and every numbering `e` of its
edges the graph algebra is the tensor power of `F_A` with the product of Definition 5.11. The
quantum group acts on it as on the tensor product of the spaces `W* ⊗ W` at the ends of the edges.
The factor of an edge maps to its entries, with the legs turned by a twist `θ`. -/
theorem exists_tensorPowMul {θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)}
    (hθ : TensorCat.IsTwist θ) {m : ℕ} (σ : Fin m ≃ S) {e : ℕ → H} (he : ∀ i : Fin m, e i = σ i) :
    ∃ Ψ : (tensorPow (coendModule Λ B α) m : ModuleCat ℂ⟦X⟧) ≃ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α,
      (∀ x y, Ψ ((powerMul Γ Λ B α e m).hom (x ⊗ₜ y)) = Ψ x * Ψ y) ∧
      (∀ W : ℕ → HadicWeightRep Λ B α, IsEquivariant (graphAlgebra Γ hS Λ B α).op
        (entryPower Γ e W m) (Ψ.toLinearMap ∘ₗ entryPowerIncl Γ e W m)) ∧
      ∀ (i : Fin m) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Ψ (factorMap Λ B α m i (EntryCoend.incl W z)) =
          TensorProduct.lift (Γ.holonomyEntry hS (σ i) W) (unturn Γ θ (σ i) W z) := by
  obtain ⟨Ψ, hΨ, hA, h⟩ :=
    exists_equivariantEquiv_tensorPow hS (isRMatrixBraiding_braiding Λ B α) hθ σ he
  refine ⟨Ψ, hΨ, hA, fun i W z => (h i W z).trans ?_⟩
  exact LinearMap.congr_fun (TensorProduct.ext' fun _ _ => rfl :
    (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S (σ i) W =
      TensorProduct.lift (Γ.holonomyEntry hS (σ i) W)) _

/-- The graph algebra embeds in its h-adic completion. -/
theorem toCompletion_injective :
    Function.Injective (Hadic.toCompletion ℂ (graphAlgebra Γ hS Λ B α)) :=
  FurtherTheory.FockRosly.toCompletion_injective Γ hS (isRMatrixBraiding_braiding Λ B α)

/-- The entries of the holonomy of an edge form a copy of `F_A` in the graph algebra. -/
theorem exists_coendMap (e : S) :
    ∃ T : EntryCoend Λ B α →ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α,
      Function.Injective T ∧ ∀ (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
        T (EntryCoend.incl W (φ ⊗ₜ v)) = Γ.holonomyEntry hS e W φ v :=
  ⟨coendEntry Γ S e, coendEntry_injective Γ hS (isRMatrixBraiding_braiding Λ B α) e, fun _ φ v =>
    coendEntry_incl Γ S e (φ ⊗ₜ v)⟩

/-- The span of the entries of the holonomy of `e`. -/
def entrySpan (e : S) : Submodule ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) :=
  Submodule.span ℂ⟦X⟧ {x | ∃ (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
    Γ.holonomyEntry hS e W φ v = x}

open DirectSum in
/-- **The decomposition of `F_A`**: there are representations `L j`, with no maps between them but
the scalars on each, such that the entries of the holonomy of an edge in all representations span
the direct sum of the spaces `(L j)* ⊗ L j` of the entries in these. -/
theorem exists_directSum_entries (e : S) :
    ∃ (J : Type) (_ : DecidableEq J) (L : J → HadicWeightRep Λ B α),
      (∀ i j, i ≠ j → ∀ f : L i ⟶ L j, f = 0) ∧
      (∀ j (f : L j ⟶ L j), ∃ c : ℂ⟦X⟧, f = c • 𝟙 (L j)) ∧
      ∃ T : (⨁ j, Module.Dual ℂ⟦X⟧ (L j).M ⊗[ℂ⟦X⟧] (L j).M) ≃ₗ[ℂ⟦X⟧] entrySpan Γ hS e,
        ∀ j φ v, (T (DirectSum.lof ℂ⟦X⟧ J _ j (φ ⊗ₜ v))).1 = Γ.holonomyEntry hS e (L j) φ v := by
  classical
  obtain ⟨T, hT, hW⟩ := exists_coendMap (Λ := Λ) (B := B) (α := α) Γ hS e
  have hμ (μ : HighestWeight Λ B α) (φ : Module.Dual ℂ⟦X⟧ (highestRep μ).M)
      (v : (highestRep μ).M) :
      T (EntryCoend.lof μ (φ ⊗ₜ v)) = Γ.holonomyEntry hS e (highestRep μ) φ v := by
    rw [← hW, EntryCoend.incl_highestRep]
  have hr : LinearMap.range T = entrySpan Γ hS e := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨c, rfl⟩
      induction c using DirectSum.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add c d hc hd => rw [map_add]; exact add_mem hc hd
      | of μ z =>
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]; exact zero_mem _
        | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
        | tmul φ v => exact Submodule.subset_span ⟨_, φ, v, (hμ μ φ v).symm⟩
    · rintro _ ⟨W, φ, v, rfl⟩
      exact ⟨_, hW W φ v⟩
  exact ⟨HighestWeight Λ B α, inferInstance, highestRep, fun _ _ => hom_highestRep_eq_zero,
    fun _ => exists_hom_highestRep_eq_smul,
    (LinearEquiv.ofInjective T hT).trans (LinearEquiv.ofEq _ _ hr), hμ⟩

end TensorPower

section Backwards

open BraidedCategory HadicRep FurtherNotions.FockRosly

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  (θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)) {n : ℕ} (P : GluingPattern n)

/-- The entries of a handle, with the feet in decreasing order, on `W* ⊗ W`, the legs at its first
and at its second foot: the legs cross, and the second is twisted by `θ`. -/
def footEntry (i : Fin n) (W : HadicWeightRep Λ B α) :
    (dual W ⊗ W).M →ₗ[ℂ⟦X⟧] graphAlgebra (backwardsGraph P) (isOrientation_backwards P) Λ B α :=
  entry (backwardsGraph P) (isOrientation_backwards P) (handleEdge P i) W ∘ₗ (turn θ W).inv.hom

/-- The products of the entries of two handles. -/
def footProduct (i j : Fin n) (W W' : HadicWeightRep Λ B α) :
    ((dual W ⊗ W) ⊗ (dual W' ⊗ W')).M →ₗ[ℂ⟦X⟧]
      graphAlgebra (backwardsGraph P) (isOrientation_backwards P) Λ B α :=
  LinearMap.mul' ℂ⟦X⟧ _ ∘ₗ TensorProduct.map (footEntry θ P i W) (footEntry θ P j W')

variable {θ} (hθ : TensorCat.IsTwist θ)
include hθ

/-- **Gluing patterns, for the braiding itself**: for the graph with one vertex of a gluing pattern
`P`, with the feet of the handles in decreasing order, the graph algebra is the algebra of `P`, for
every coend algebra `F` of the category of representations and every twist `θ`. The entries of a
handle are the map of its factor `F`, and the action of the quantum group is that of the
category. -/
theorem exists_algEquiv_backwards (F : CoendAlgebra (HadicRep Λ B α)) :
    ∃ Φ : graphAlgebra (backwardsGraph P) (isOrientation_backwards P) Λ B α ≃ₐ[ℂ⟦X⟧]
        HadicRepAlgebra.ofMon (P.algebra F),
      (∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : (dual W ⊗ W).M),
        Φ (footEntry θ P i W z) = (F.ι (ofRep W) ≫ AGS.factorIncl F.one n i).hom z) ∧
      ∀ (g : 𝔥 ⊕ ι ⊕ ι) a,
        Φ (vertexOp (backwardsGraph P) (isOrientation_backwards P) () g a) =
          (P.algebra F).X.op g (Φ a) := by
  refine (FurtherNotions.FockRosly.exists_algEquiv_backwards P F hθ
    (isRMatrixBraiding_braiding Λ B α)).imp fun Φ h => ⟨fun i W z => ?_, fun g a =>
      (congrArg (fun T : Module.End _ _ => Φ (T a)) (vertexOp_eq_gaugeOp _ () g)).trans (h.2 g a)⟩
  have k := LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom (turn θ W).inv_hom_id) z
  rw [footEntry, entry_eq]
  refine (h.1 i W _).trans (congrArg (loopEntry P F i W) (Eq.trans ?_ k))
  exact congrArg (turn θ W).hom.hom (TensorProduct.comm_comm _ _ _ _)

/-- With the feet of a gluing pattern in decreasing order, an entry of the handle `j` times one of
another handle `i` is the product in the other order after the crossing of the two handles. -/
theorem footProduct_crossing {i j : Fin n} (h : i ≠ j) (W W' : HadicWeightRep Λ B α) :
    footProduct θ P j i W' W = footProduct θ P i j W W' ∘ₗ
      (pairCrossing (P.feet j) (P.feet i) (dual W') W' (dual W) W).hom.hom := by
  obtain ⟨F⟩ := nonempty_coendAlgebra (Λ := Λ) (B := B) (α := α)
  obtain ⟨Φ, hΦ, -⟩ := exists_algEquiv_backwards P hθ F
  have e (i j : Fin n) (W W' : HadicWeightRep Λ B α) :
      Φ.toLinearMap ∘ₗ footProduct θ P i j W W' = loopMul P F i j W W' :=
    TensorProduct.ext' fun z z' => (map_mul Φ _ _).trans (congrArg₂ _ (hΦ i W z) (hΦ j W' z'))
  refine LinearMap.ext fun z => Φ.injective ?_
  refine (LinearMap.congr_fun (e j i W' W) z).trans ?_
  rw [loopMul_exchange h.symm]
  exact (LinearMap.congr_fun (e i j W W') _).symm

/-- **The crossings of Definition 5.11**: the crossing for the product of two handles `i` and `j` is
the linked one if they are positively linked and the nested one if they are positively nested. -/
theorem footProduct_exchange (i j : Fin n) (W W' : HadicWeightRep Λ B α) :
    (P.foot (.inl i) < P.foot (.inl j) → P.foot (.inl j) < P.foot (.inr i) →
      P.foot (.inr i) < P.foot (.inr j) → footProduct θ P j i W' W =
        footProduct θ P i j W W' ∘ₗ (linkedBraid (dual W') W' (dual W) W).hom.hom) ∧
    (P.foot (.inl i) < P.foot (.inl j) → P.foot (.inr j) < P.foot (.inr i) →
      footProduct θ P j i W' W =
        footProduct θ P i j W W' ∘ₗ (nestedBraid (dual W') W' (dual W) W).hom.hom) := by
  refine ⟨fun h₁ h₂ h₃ => ?_, fun h₁ h₂ => ?_⟩
  · rw [footProduct_crossing P hθ (by rintro rfl; exact h₁.false),
      pairCrossing_eq_linkedBraid (p := P.feet j) (q := P.feet i) h₁ h₂ h₃]
  · rw [footProduct_crossing P hθ (by rintro rfl; exact h₁.false),
      pairCrossing_eq_nestedBraid (p := P.feet j) (q := P.feet i) h₁ (P.lt j) h₂]

/-- **Positively unlinked handles** of a gluing pattern are exchanged by the braiding. -/
theorem footProduct_braiding {i j : Fin n} (h : P.foot (.inr i) < P.foot (.inl j))
    (W W' : HadicWeightRep Λ B α) : footProduct θ P j i W' W =
      footProduct θ P i j W W' ∘ₗ (β_ (dual W' ⊗ W') (dual W ⊗ W)).hom.hom := by
  rw [footProduct_crossing P hθ (by rintro rfl; exact (h.trans (P.lt i)).false),
    pairCrossing_eq_braiding (p := P.feet j) (q := P.feet i) (P.lt i) h (P.lt j)]

end Backwards

section GluingPattern

open HadicRep

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

attribute [local instance 2000] inverseBraided

/-- **Gluing patterns**: for the graph with one vertex of a gluing pattern `P` the graph algebra is
the algebra of `P`, for every coend algebra `F` of the category of representations with the inverse
braiding. The entries of a handle are the map of its factor `F`, and the action of the quantum group
is that of the category. -/
theorem exists_algEquiv_pattern {n : ℕ} (P : GluingPattern n)
    (F : BraidedCategory.CoendAlgebra (HadicRep Λ B α)) :
    ∃ Φ : graphAlgebra (patternGraph P) isOrientation_secondFeet Λ B α ≃ₐ[ℂ⟦X⟧]
        HadicRepAlgebra.ofMon (P.algebra F),
      (∀ (i : Fin n) (W : HadicWeightRep Λ B α) (φ : (dual W).M) (v : W.M),
        Φ ((patternGraph P).holonomyEntry isOrientation_secondFeet (handleEdge P i) W φ v) =
          (F.ι (ofRep W) ≫ AGS.factorIncl F.one n i).hom (φ ⊗ₜ v)) ∧
      ∀ (g : 𝔥 ⊕ ι ⊕ ι) a,
        Φ (vertexOp (patternGraph P) isOrientation_secondFeet () g a) =
          (P.algebra F).X.op g (Φ a) :=
  (FurtherTheory.FockRosly.exists_algEquiv_pattern P F (isRMatrixBraiding_braiding Λ B α)).imp
    fun Φ h => ⟨fun i W φ v => h.1 i W (φ ⊗ₜ v), fun g a =>
      (congrArg (fun T : Module.End _ _ => Φ (T a)) (vertexOp_eq_gaugeOp _ () g)).trans (h.2 g a)⟩

/-- For the standard graph of genus `g` with `m` marked points it is the graph algebra of Alekseev,
Grosse and Schomerus. -/
theorem exists_algEquiv_graphAlgebra (g m : ℕ)
    (F : BraidedCategory.CoendAlgebra (HadicRep Λ B α)) :
    Nonempty (graphAlgebra (patternGraph (AGS.graphPattern g m)) isOrientation_secondFeet Λ B α
      ≃ₐ[ℂ⟦X⟧] HadicRepAlgebra.ofMon (AGS.graphAlgebra F g m)) :=
  (exists_algEquiv_pattern (AGS.graphPattern g m) F).nonempty

end GluingPattern

section LatticeAlgebra

open HadicRepAlgebra

variable {V H : Type} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {S : Set H}
  (hS : Γ.IsOrientation S)
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

open Classical in
/-- The covariance relation of the lattice algebra, for maps `f` of the graph algebra and `q` of the
quantum group of the gauge group to an algebra: the quantum group at each vertex passes the entries
of the holonomies by its action on the legs there. -/
def HaveCovariance {D : Type*} [Semiring D] [Algebra ℂ⟦X⟧ D]
    (f : graphAlgebra Γ hS Λ B α →ₐ[ℂ⟦X⟧] D)
    (q : quantumAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α) →ₐ[ℂ⟦X⟧] D) : Prop :=
  ∀ (u : V) (g : 𝔥 ⊕ ι ⊕ ι) (k l : Fin 2) (e : S) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
    q (quantumEntry (atFactor u g) k l) * f (RelationAlgebra.mk Γ S (freeEntry S e W z)) =
      ∑ m, f (RelationAlgebra.mk Γ S (freeEntry S e W (entryMatrix Γ u e W g k m z))) *
        q (quantumEntry (atFactor u g) m l)

open Classical in
/-- At the source of an edge between two vertices the quantum group passes the entries in `W` by its
action on `W`. -/
theorem covariance_source {D : Type*} [Semiring D] [Algebra ℂ⟦X⟧ D]
    {f : graphAlgebra Γ hS Λ B α →ₐ[ℂ⟦X⟧] D}
    {q : quantumAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α) →ₐ[ℂ⟦X⟧] D}
    (h : HaveCovariance Γ hS f q) {e : S} {u : V} (hu : Γ.vert e.1 = u)
    (hu' : Γ.vert (Γ.flip e.1) ≠ u) (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (k l : Fin 2)
    (v : W.M) (φ : (dual W).M) :
    q (quantumEntry (atFactor u g) k l) * f (entry Γ hS e W (v ⊗ₜ φ)) =
      ∑ m, f (entry Γ hS e W (generatorMatrix W g k m v ⊗ₜ φ)) *
        q (quantumEntry (atFactor u g) m l) := by
  subst hu
  have hb : ¬Γ.Before e.1 (Γ.flip e.1) := fun i => hu' i.1.symm
  have he : endsAt Γ (Γ.vert e.1) e.1 = [false] := by
    simp [endsAt, endOrder, edgeEnd, hb, hu']
  refine (h _ g k l e W (φ ⊗ₜ v)).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [entryMatrix, he, List.map_singleton, List.prod_singleton]
  rfl

open Classical in
/-- **The lattice algebra** of Alekseev, Grosse and Schomerus is the crossed product of the graph
algebra with the quantum group of the gauge group. The entries of the holonomies and the quantum
group generate it, with the relations of the graph algebra and covariance, and every element is a
sum of products of an element of the graph algebra and one of the quantum group in exactly one way.
-/
theorem exists_latticeAlgebra :
    ∃ (D : Type 1) (_ : Semiring D) (_ : Algebra ℂ⟦X⟧ D) (i : graphAlgebra Γ hS Λ B α →ₐ[ℂ⟦X⟧] D)
      (q : quantumAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α) →ₐ[ℂ⟦X⟧] D),
      HaveCovariance Γ hS i q ∧ Function.Bijective (normalForm i q) ∧
      ∀ {D' : Type 1} [Ring D'] [Algebra ℂ⟦X⟧ D'] {f : _ →ₐ[ℂ⟦X⟧] D'} {φ : _ →ₐ[ℂ⟦X⟧] D'},
        HaveCovariance Γ hS f φ → ∃! F : D →ₐ[ℂ⟦X⟧] D', F.comp i = f ∧ F.comp q = φ := by
  have : Module.Free ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) :=
    free_relationAlgebra Γ hS (isRMatrixBraiding_braiding Λ B α)
  have : Module.IsTorsionFree ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) := inferInstance
  let X := graphAlgebra Γ hS Λ B α
  exact ⟨X.crossedProduct, inferInstance, inferInstance, X.toCrossedProduct,
    X.quantumToCrossedProduct,
    (isCovariant_iff Γ hS (isRMatrixBraiding_braiding Λ B α)).1 X.isCovariant_crossedProduct,
    X.normalForm_bijective, fun h => X.isCovariant_crossedProduct.existsUnique_lift
      X.normalForm_bijective ((isCovariant_iff Γ hS (isRMatrixBraiding_braiding Λ B α)).2 h)⟩

open Classical in
/-- In the lattice algebra the elements of the graph algebra that commute with the quantum group are
the invariant ones. -/
theorem forall_commute_iff {D : Type*} [Semiring D] [Algebra ℂ⟦X⟧ D]
    {i : graphAlgebra Γ hS Λ B α →ₐ[ℂ⟦X⟧] D}
    {q : quantumAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α) →ₐ[ℂ⟦X⟧] D}
    (h : HaveCovariance Γ hS i q) (hb : Function.Bijective (normalForm i q))
    (a : graphAlgebra Γ hS Λ B α) :
    (∀ ξ, Commute (q ξ) (i a)) ↔ ∀ g, (graphAlgebra Γ hS Λ B α).op g a = 0 := by
  have : Module.Free ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) :=
    free_relationAlgebra Γ hS (isRMatrixBraiding_braiding Λ B α)
  have : Module.IsTorsionFree ℂ⟦X⟧ (graphAlgebra Γ hS Λ B α) := inferInstance
  let X := graphAlgebra Γ hS Λ B α
  obtain ⟨F, ⟨hi, hq⟩, -⟩ :=
    ((isCovariant_iff Γ hS (isRMatrixBraiding_braiding Λ B α)).2 h).existsUnique_lift hb
      X.isCovariant_crossedProduct
  have hF : F.toLinearMap ∘ₗ normalForm i q =
      normalForm X.toCrossedProduct X.quantumToCrossedProduct := by
    rw [← hi, ← hq]
    exact TensorProduct.ext' fun a u => map_mul F (i a) (q u)
  have hF' : Function.Injective F :=
    (Function.Injective.of_comp_iff' F hb).1 (by
      have hX := X.normalForm_bijective.injective
      rwa [← hF] at hX)
  rw [← X.commute_quantum_iff, ← hi, ← hq]
  exact forall_congr' fun ξ => ⟨fun hc => hc.map F, fun hc => hF'
    ((map_mul F _ _).trans (hc.eq.trans (map_mul F _ _).symm))⟩

end LatticeAlgebra

section Sl2

section Relations

variable {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A]

/-- The relations of the coordinates `u` of quantum `SL₂`, the columns in the order `1`, `0`: those
of a quantum matrix and the value of the quantum determinant. -/
def IsQuantumMatrix (u : Fin 2 → Fin 2 → A) : Prop :=
  u 0 1 * u 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (u 0 0 * u 0 1) ∧
    u 1 1 * u 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (u 1 0 * u 1 1) ∧
    u 0 0 * u 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (u 1 0 * u 0 0) ∧
    u 0 1 * u 1 1 = (hadicPow 1 : ℂ⟦X⟧) • (u 1 1 * u 0 1) ∧
    u 0 0 * u 1 1 = u 1 1 * u 0 0 ∧
    u 0 1 * u 1 0 = u 1 0 * u 0 1 +
      ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (u 0 0 * u 1 1) ∧
    (hadicPow 1 : ℂ⟦X⟧) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 = (hadicPow (3 / 2) : ℂ⟦X⟧) • 1

/-- The relations of the reflection equation: the trace is central, and the determinant has a
value. -/
def IsReflectionMatrix (u : Fin 2 → Fin 2 → A) : Prop :=
  u 0 1 * u 0 0 = (hadicPow 2 : ℂ⟦X⟧) • (u 0 0 * u 0 1) ∧
    u 0 0 * u 1 0 = (hadicPow 2 : ℂ⟦X⟧) • (u 1 0 * u 0 0) ∧
    (∀ i j, (u 0 0 + u 1 1) * u i j = u i j * (u 0 0 + u 1 1)) ∧
    u 0 1 * u 1 0 = u 1 0 * u 0 1 + ((hadicPow 2 : ℂ⟦X⟧) - 1) • (u 0 0 * u 1 1) -
      (1 - (hadicPow (-2) : ℂ⟦X⟧)) • (u 0 0 * u 0 0) ∧
    (hadicPow 2 : ℂ⟦X⟧) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 = (hadicPow 2 : ℂ⟦X⟧) • 1

/-- Exchange relations of the coordinates of two linked loops. -/
def AreLinkedMatrices (x y : Fin 2 → Fin 2 → A) : Prop :=
  x 0 0 * y 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (y 0 0 * x 0 0) ∧
    x 0 1 * y 0 1 = (hadicPow 1 : ℂ⟦X⟧) • (y 0 1 * x 0 1) ∧
    y 0 1 * x 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (x 0 0 * y 0 1) ∧
    y 0 0 * x 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (x 1 0 * y 0 0) ∧
    x 0 1 * y 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (y 0 0 * x 0 1) +
      ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (y 0 1 * x 0 0) ∧
    y 0 1 * x 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (x 1 0 * y 0 1) -
      ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (x 0 0 * y 0 0)

end Relations

/-- The matrix of the holonomy of the edge `e` in the fundamental representation of quantum
`sl₂`. -/
def sl2Matrix {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {S : Set H}
    (hS : Γ.IsOrientation S) (e : S) (i j : Fin 2) :
    graphAlgebra Γ hS sl2Lattice sl2Form sl2Root :=
  Γ.holonomyEntry hS e sl2Fund (fundForm i) (fundVec j)

/-- **Quantum matrices**: the matrix of the holonomy of an edge between two vertices satisfies the
relations of the quantised functions on `SL₂`, with its quantum determinant, and its entries do not
commute. -/
theorem isQuantumMatrix_edgeGraph {S : Set (Fin 2)} (hS : edgeGraph.IsOrientation S) (e : S)
    (he : e.1 = 0) : IsQuantumMatrix (sl2Matrix edgeGraph hS e) ∧
      ¬Commute (sl2Matrix edgeGraph hS e 0 1) (sl2Matrix edgeGraph hS e 1 0) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    sl2Entries_segment (hS := hS) (by rw [he, crossingList_segment]) fun _ _ => rfl
  exact ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈⟩

/-- **Reflection equation**: the matrix of the holonomy of one loop satisfies the relations of the
reflection equation, and its entries do not commute. -/
theorem isReflectionMatrix_singleLoop {S : Set (Fin 2)} (hS : singleLoop.IsOrientation S) (e : S)
    (he : e.1 = 0) : IsReflectionMatrix (sl2Matrix singleLoop hS e) ∧
      ¬Commute (sl2Matrix singleLoop hS e 0 1) (sl2Matrix singleLoop hS e 1 0) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    sl2Entries_loop (hS := hS) (by rw [he, crossingList_singleLoop]) fun _ _ => rfl
  exact ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩

/-- **Linked loops**: exchange relations of the matrices of the holonomies of two linked loops, also
at vectors that are not of highest weight. -/
theorem areLinkedMatrices_twoLoops :
    AreLinkedMatrices (sl2Matrix twoLoops sources_isOrientation loopX)
        (sl2Matrix twoLoops sources_isOrientation loopY) ∧
      ¬Commute (sl2Matrix twoLoops sources_isOrientation loopX 0 0)
        (sl2Matrix twoLoops sources_isOrientation loopY 0 0) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := sl2Entries_linked (hS := sources_isOrientation)
    (e := loopX) (f := loopY) (by decide) crossingList_linkedLoops.1 crossingList_linkedLoops.2
    (fun _ _ => rfl) fun _ _ => rfl
  exact ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇⟩

end Sl2

section Line

variable {k : ℂ}

/-- The graph algebra of the quantum group of the line with the form `(l, m) ↦ k l m`. -/
abbrev lineAlgebra (k : ℂ) {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {S : Set H}
    (hS : Γ.IsOrientation S) :=
  graphAlgebra Γ hS ⊤ (lineForm k) fun i : Empty => i.elim

/-- The sign of the crossings of two edges: legs at equal ends count `1`, at different ends `-1`. -/
def crossingSign {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) (e f : H) : ℤ :=
  ((Γ.crossingList e f).map fun p => if p.1 = p.2 then 1 else -1).sum

theorem crossingOp_line {X' Y : LineRep k} {l m : Module.Dual ℂ ℂ} {x : X'.M} {y : Y.M}
    (hx : x ∈ weightSpace X'.H l) (hy : y ∈ weightSpace Y.H m) :
    crossingOp X' Y (y ⊗ₜ x) = (hadicPow (k * (l 1 * m 1)) : ℂ⟦X⟧) • (y ⊗ₜ x) := by
  rw [← pairing_line]
  exact (isRMatrixBraiding_braiding ⊤ (lineForm k) (fun i : Empty => i.elim) X' Y).1 l m x y hx
    (fun i => i.elim) hy

section

variable {W W' : LineRep k} {l l' m m' : Module.Dual ℂ ℂ} {φ : (dual W).M} {v : W.M}
  {ψ : (dual W').M} {w : W'.M} (hφ : φ ∈ weightSpace (dual W).H l') (hv : v ∈ weightSpace W.H l)
  (hψ : ψ ∈ weightSpace (dual W').H m') (hw : w ∈ weightSpace W'.H m)
include hφ hv hψ hw

theorem legCrossing_line (a b : Bool) : legCrossing W W' a b ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)) =
    (hadicPow (k * (cond b m' m 1 * cond a l' l 1)) : ℂ⟦X⟧) • ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)) := by
  cases a <;> cases b
  · simp [legCrossing, crossingOp_line hw hv, TensorProduct.tmul_smul]
  · simp [legCrossing, crossingOp_line hψ hv, TensorProduct.smul_tmul']
  · simp [legCrossing, crossingOp_line hw hφ, TensorProduct.smul_tmul']
  · simp [legCrossing, crossingOp_line hψ hφ, TensorProduct.smul_tmul']

theorem reorder_line {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) (e f : H) :
    Γ.reorder e f W W' ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)) =
      (hadicPow ((Γ.crossingList e f).map fun p =>
        k * (cond p.2 m' m 1 * cond p.1 l' l 1)).sum : ℂ⟦X⟧) • ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)) := by
  rw [reorder]
  induction Γ.crossingList e f with
  | nil => simp [hadicPow_zero]
  | cons p L ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Module.End.mul_apply, legCrossing_line hφ hv hψ hw, map_smul, ih, smul_smul,
      ← Units.val_mul, ← hadicPow_add, List.map_cons, List.sum_cons]

end

theorem sum_crossingList {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) (e f : H)
    (l m : Module.Dual ℂ ℂ) : ((Γ.crossingList e f).map fun p =>
      k * (cond p.2 (-m) m 1 * cond p.1 (-l) l 1)).sum =
        k * crossingSign Γ e f * (l 1 * m 1) := by
  rw [crossingSign]
  induction Γ.crossingList e f with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    obtain ⟨_ | _, _ | _⟩ := p <;>
      simp only [cond_true, cond_false, LinearMap.neg_apply, if_true, reduceCtorEq, if_false,
        Int.cast_add, Int.cast_neg, Int.cast_one] <;> ring

/-- **Quantum tori**: over the quantum group of the line, elements `c e l` of an algebra for the
edges `e` and the weights `l` that satisfy the exchange relations give a representation of the
graph algebra. -/
theorem exists_algHom_line {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {S : Set H}
    (hS : Γ.IsOrientation S) {R : Type*} [Ring R] [Algebra ℂ⟦X⟧ R] (c : S → ℂ → R)
    (h₀ : ∀ e, c e 0 = 1)
    (hc : ∀ e l m, (hadicPow (k * crossingSign Γ e.1 e.1 * (l * m)) : ℂ⟦X⟧) • (c e l * c e m) =
      c e (l + m))
    (hcc : ∀ e f, e ≠ f → ∀ l m,
      (hadicPow (k * crossingSign Γ e.1 f.1 * (l * m)) : ℂ⟦X⟧) • (c e l * c f m) =
        (hadicPow (k * crossingSign Γ f.1 e.1 * (l * m)) : ℂ⟦X⟧) • (c f m * c e l)) :
    ∃ Φ : lineAlgebra k Γ hS →ₐ[ℂ⟦X⟧] R, ∀ (e : S) (W : LineRep k) (l : Module.Dual ℂ ℂ)
      (v : W.M) (φ : Module.Dual ℂ⟦X⟧ W.M), v ∈ weightSpace W.H l →
        Φ (Γ.holonomyEntry hS e W φ v) = φ v • c e (l 1) := by
  classical
  let t (e : S) (W : LineRep k) : EntrySpace W →ₗ[ℂ⟦X⟧] R := weightEntry (fun l => c e (l 1)) W
  let Ψ : TensorAlgebra ℂ⟦X⟧ (EntryModule (Λ := (⊤ : AddSubgroup (Module.Dual ℂ ℂ)))
      (B := lineForm k) (α := fun i : Empty => i.elim) S) →ₐ[ℂ⟦X⟧] R :=
    TensorAlgebra.lift ℂ⟦X⟧ (DirectSum.toModule ℂ⟦X⟧ _ _ fun p => t p.1 p.2)
  have hΨ (e : S) (W : LineRep k) (z : EntrySpace W) : Ψ (freeEntry S e W z) = t e W z := by
    simp only [Ψ, freeEntry, LinearMap.comp_apply, TensorAlgebra.lift_ι_apply]
    erw [DirectSum.toModule_lof]
  have hP (e f : S) (W W' : LineRep k) (z : EntrySpace W) (z' : EntrySpace W') :
      Ψ (freeProduct S e f W W' (z ⊗ₜ z')) = t e W z * t f W' z' := by
    rw [← hΨ, ← hΨ, ← map_mul]
    rfl
  let value (W : LineRep k) (φ : (dual W).M) (v : W.M) : ℂ⟦X⟧ :=
    (show Module.Dual ℂ⟦X⟧ W.M from φ) v
  have ht (e : S) {W : LineRep k} {l : Module.Dual ℂ ℂ} {v : W.M} (hv : v ∈ weightSpace W.H l)
      (φ : (dual W).M) : t e W (φ ⊗ₜ v) = value W φ v • c e (l 1) := weightEntry_tmul hv φ
  have hz {W W' : LineRep k} {l l' m m' : Module.Dual ℂ ℂ} {φ : (dual W).M} {v : W.M}
      {ψ : (dual W').M} {w : W'.M} (hφ : φ ∈ weightSpace (dual W).H l')
      (hv : v ∈ weightSpace W.H l) (hψ : ψ ∈ weightSpace (dual W').H m')
      (hw : w ∈ weightSpace W'.H m) : value W φ v * value W' ψ w = 0 ∨ l' = -l ∧ m' = -m :=
    or_iff_not_imp_left.2 fun h => ⟨eq_neg_of_apply_ne_zero hφ hv (left_ne_zero_of_mul h),
      eq_neg_of_apply_ne_zero hψ hw (right_ne_zero_of_mul h)⟩
  refine ⟨RingQuot.liftAlgHom ℂ⟦X⟧ ⟨Ψ, ?_⟩, fun e W l v φ hv =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
      ((hΨ e W (φ ⊗ₜ v)).trans (weightEntry_tmul hv φ))⟩
  rintro x y (⟨e, W, W', g, φ, v, rfl, rfl⟩ | ⟨e, φ, v, rfl, rfl⟩ |
    ⟨e, W, W', φ₀, v₀, ψ₀, w₀, rfl, rfl⟩ | ⟨e, f, hne, W, W', z, z', rfl, rfl⟩)
  · rw [hΨ, hΨ]
    exact weightEntry_natural g φ v
  · rw [hΨ, AlgHom.commutes]
    exact weightEntry_trivial (h₀ e) φ v
  · refine LinearMap.congr_fun (f := Ψ.toLinearMap ∘ₗ freeProduct S e e W W' ∘ₗ
        Γ.reorder e.1 e.1 W W')
      (g := Ψ.toLinearMap ∘ₗ freeEntry S e (W ⊗ W') ∘ₗ
        (TensorProduct.map (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M) LinearMap.id) ∘ₗ
          (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M
            (Module.Dual ℂ⟦X⟧ W'.M) W'.M).toLinearMap)
      (entryPair_ext fun l' l m' m φ v ψ w hφ hv hψ hw => ?_) ((φ₀ ⊗ₜ v₀) ⊗ₜ (ψ₀ ⊗ₜ w₀))
    change Ψ (freeProduct S e e W W' (Γ.reorder e.1 e.1 W W' ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)))) =
      Ψ (freeEntry S e (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ ψ) ⊗ₜ (v ⊗ₜ w)))
    rw [reorder_line hφ hv hψ hw, map_smul, map_smul, hP, hΨ]
    refine Eq.trans ?_ (weightEntry_tensor hv hw φ ψ).symm
    rw [ht e hv, ht e hw, smul_mul_smul_comm, smul_comm]
    obtain h | ⟨rfl, rfl⟩ := hz hφ hv hψ hw
    · exact (congrArg (· • _) h).trans ((zero_smul _ _).trans
        ((zero_smul _ _).symm.trans (congrArg (· • _) h.symm)))
    rw [sum_crossingList, hc]
    rfl
  · refine LinearMap.congr_fun (f := Ψ.toLinearMap ∘ₗ freeProduct S e f W W' ∘ₗ
        Γ.reorder e.1 f.1 W W')
      (g := Ψ.toLinearMap ∘ₗ freeProduct S f e W' W ∘ₗ Γ.reorder f.1 e.1 W' W ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ (EntrySpace W) (EntrySpace W')).toLinearMap)
      (entryPair_ext fun l' l m' m φ v ψ w hφ hv hψ hw => ?_) (z ⊗ₜ z')
    change Ψ (freeProduct S e f W W' (Γ.reorder e.1 f.1 W W' ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)))) =
      Ψ (freeProduct S f e W' W (Γ.reorder f.1 e.1 W' W ((ψ ⊗ₜ w) ⊗ₜ (φ ⊗ₜ v))))
    rw [reorder_line hφ hv hψ hw, reorder_line hψ hw hφ hv, map_smul, map_smul, map_smul,
      map_smul, hP, hP, ht e hv, ht f hw, smul_mul_smul_comm, smul_mul_smul_comm, smul_comm,
      smul_comm (hadicPow _ : ℂ⟦X⟧) (value W' ψ w * _), mul_comm (value W' ψ w)]
    obtain h | ⟨rfl, rfl⟩ := hz hφ hv hψ hw
    · rw [h, zero_smul, zero_smul]
    rw [sum_crossingList, sum_crossingList, hcc e f hne, mul_comm (m 1)]

variable (k) in
/-- **Two linked loops**: over the quantum group of the line the graph algebra acts on the
functions on `ℂ`, the holonomy of one loop by multiplication by powers of `q` and that of the other
by shifts. -/
theorem exists_algHom_torus :
    ∃ Φ : lineAlgebra k twoLoops sources_isOrientation →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (ℂ → ℂ⟦X⟧),
      ∀ (W : LineRep k) (l : Module.Dual ℂ ℂ) (v : W.M) (φ : Module.Dual ℂ⟦X⟧ W.M),
        v ∈ weightSpace W.H l → ∀ (F : ℂ → ℂ⟦X⟧) (x : ℂ),
          Φ (twoLoops.holonomyEntry sources_isOrientation loopX W φ v) F x =
              φ v * ((hadicPow (2 * k * (l 1 * x)) : ℂ⟦X⟧) * F x) ∧
            Φ (twoLoops.holonomyEntry sources_isOrientation loopY W φ v) F x =
              φ v * F (x - l 1) := by
  classical
  let c (e : sources) (l : ℂ) : Module.End ℂ⟦X⟧ (ℂ → ℂ⟦X⟧) :=
    if e = loopX then
      LinearMap.pi fun x => (hadicPow (2 * k * (l * x)) : ℂ⟦X⟧) • LinearMap.proj x
    else LinearMap.funLeft ℂ⟦X⟧ ℂ⟦X⟧ fun x => x - l
  have hne : loopY ≠ loopX := fun h => absurd (congrArg Subtype.val h) (by decide)
  have hX (l : ℂ) (F : ℂ → ℂ⟦X⟧) (x : ℂ) :
      c loopX l F x = (hadicPow (2 * k * (l * x)) : ℂ⟦X⟧) * F x := by simp [c]
  have hY (l : ℂ) (F : ℂ → ℂ⟦X⟧) (x : ℂ) : c loopY l F x = F (x - l) := by simp [c, hne]
  have hs : crossingSign twoLoops 0 0 = 0 ∧ crossingSign twoLoops 1 1 = 0 ∧
      crossingSign twoLoops 0 1 = -1 ∧ crossingSign twoLoops 1 0 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [crossingSign, crossingList, twoLoops_before_iff, edgeEnd,
        show twoLoops.flip 0 = 2 from rfl, show twoLoops.flip 1 = 3 from rfl]
  have hXY (l m : ℂ) : (hadicPow (-(k * (l * m))) : ℂ⟦X⟧) • (c loopX l * c loopY m) =
      (hadicPow (k * (l * m)) : ℂ⟦X⟧) • (c loopY m * c loopX l) := by
    refine LinearMap.ext fun F => funext fun x => ?_
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply, hX, hY]
    rw [← mul_assoc (_ : ℂ⟦X⟧), ← mul_assoc (_ : ℂ⟦X⟧), ← Units.val_mul, ← Units.val_mul,
      ← hadicPow_add, ← hadicPow_add]
    ring_nf
  have h₀ (e : sources) : c e 0 = 1 := by
    refine LinearMap.ext fun F => funext fun x => ?_
    rcases eq_loopX_or_eq_loopY e with rfl | rfl
    · simp [hX, hadicPow_zero]
    · simp [hY]
  have hc (e : sources) (l m : ℂ) : c e l * c e m = c e (l + m) := by
    refine LinearMap.ext fun F => funext fun x => ?_
    rcases eq_loopX_or_eq_loopY e with rfl | rfl
    · rw [Module.End.mul_apply, hX, hX, hX, ← mul_assoc (_ : ℂ⟦X⟧), ← Units.val_mul, ← hadicPow_add]
      ring_nf
    · rw [Module.End.mul_apply, hY, hY, hY, sub_sub]
  have hcc (e f : sources) (hef : e ≠ f) (l m : ℂ) :
      (hadicPow (k * crossingSign twoLoops e.1 f.1 * (l * m)) : ℂ⟦X⟧) • (c e l * c f m) =
        (hadicPow (k * crossingSign twoLoops f.1 e.1 * (l * m)) : ℂ⟦X⟧) • (c f m * c e l) := by
    rcases eq_loopX_or_eq_loopY e with rfl | rfl <;>
      rcases eq_loopX_or_eq_loopY f with rfl | rfl
    · exact absurd rfl hef
    · convert hXY l m using 4 <;> simp [loopX, loopY, hs]
    · convert (hXY m l).symm using 4 <;> simp [loopX, loopY, hs, mul_comm l]
    · exact absurd rfl hef
  obtain ⟨Φ, hΦ⟩ := exists_algHom_line (k := k) twoLoops sources_isOrientation c h₀ (fun e l m => by
    have h : crossingSign twoLoops e.1 e.1 = 0 := by
      rcases eq_loopX_or_eq_loopY e with rfl | rfl
      exacts [hs.1, hs.2.1]
    rw [h, Int.cast_zero, mul_zero, zero_mul, hadicPow_zero, Units.val_one, one_smul, hc]) hcc
  refine ⟨Φ, fun W l v φ hv F x => ?_⟩
  rw [hΦ loopX W l v φ hv, hΦ loopY W l v φ hv]
  exact ⟨congrArg (φ v * ·) (hX _ F x), congrArg (φ v * ·) (hY _ F x)⟩

end Line

section Points

/-- **Flat connections**: for the zero form a point `t e` of the torus for each edge `e` is a
character of the graph algebra, whose value at the entry of the holonomy at `φ` and `v` is `φ` at
the point applied to `v`. -/
theorem exists_algHom_point {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {S : Set H}
    (hS : Γ.IsOrientation S) (t : S → ℂ) :
    ∃ χ : lineAlgebra 0 Γ hS →ₐ[ℂ⟦X⟧] ℂ⟦X⟧, ∀ (e : S) (W : LineRep 0) (l : Module.Dual ℂ ℂ)
      (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M), v ∈ weightSpace W.H l →
        χ (Γ.holonomyEntry hS e W φ v) = (hadicPow (t e * l 1) : ℂ⟦X⟧) * φ v := by
  obtain ⟨χ, hχ⟩ := exists_algHom_line (k := 0) Γ hS (fun e l => (hadicPow (t e * l) : ℂ⟦X⟧))
    (fun e => by simp [hadicPow_zero])
    (fun e l m => by
      rw [zero_mul, zero_mul, hadicPow_zero, Units.val_one, one_smul, ← Units.val_mul,
        ← hadicPow_add, mul_add])
    (fun e f _ l m => by rw [zero_mul, zero_mul, zero_mul, zero_mul, mul_comm])
  exact ⟨χ, fun e W l φ v hv => (hχ e W l v φ hv).trans (mul_comm _ _)⟩

end Points

end

end Combinatorics.CiliatedGraph.GraphAlgebraSanity
