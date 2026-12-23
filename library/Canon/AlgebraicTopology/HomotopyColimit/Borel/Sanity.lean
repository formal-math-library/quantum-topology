import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Mathlib.RepresentationTheory.Rep.Basic
import Canon.Aliases.CategoryG
import Canon.Models.TranslationLine
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected

universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TopCat

namespace Action.Sanity

/-- `ULift (Fin n)` is order isomorphic to `Fin n`. -/
def finULift (n : ℕ) : ULift.{u} (Fin n) ≃o Fin n :=
  { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }

noncomputable instance (n : ℕ) : SuccOrder (ULift.{u} (Fin n)) :=
  SuccOrder.ofOrderIso (finULift n).symm

instance : Subsingleton (TopCat.disk.{u} 0) := ⟨by
  rintro ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩
  obtain rfl : a = b := PiLp.ext fun i => i.elim0
  rfl⟩

instance : Inhabited (TopCat.disk.{u} 0) := ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩⟩

noncomputable instance : Unique (TopCat.disk.{u} 0) := Unique.mk' _

instance : IsEmpty (TopCat.diskBoundary.{u} 0) := ⟨by
  rintro ⟨⟨p, hp⟩⟩
  simp [EuclideanSpace.norm_eq] at hp⟩

instance (S : Type u) : IsEmpty (Σ _ : S, TopCat.diskBoundary.{u} 0) :=
  isEmpty_sigma.2 fun _ => inferInstance

variable {G : Type u} [Group G]

/-- The points of a copower `S ⊗ X` of spaces are the pairs `(s, x)`. -/
noncomputable def copowerEquiv (S : Type u) [MulAction G S] (X : TopCat.{u}) :
    (copower (G := G) S X).V ≃ Σ _ : S, X :=
  (TopCat.homeoOfIso (TopCat.sigmaIsoSigma fun _ : S => X)).toEquiv

/-- A `G`-space with empty underlying space is initial. -/
def isInitialOfIsEmpty (Y : Action TopCat.{u} G) [IsEmpty Y.V] : IsInitial Y :=
  IsInitial.ofUniqueHom
    (fun Z => Action.Hom.mk (M := Y) (N := Z)
      (TopCat.ofHom ⟨fun y => isEmptyElim y, continuous_def.2 fun s _ => by
        convert isOpen_empty (X := Y.V)
        exact Set.ext fun y => isEmptyElim y⟩)
      (fun _ => TopCat.ext fun y => isEmptyElim y))
    (fun _ _ => Action.hom_ext _ _ (TopCat.ext fun y => isEmptyElim y))

/-- Attaching the single cell `g i : A i ⟶ B i`, with `A i` empty, to `∅` gives `B i`. -/
noncomputable def oneCell {α : Type*} {A B : α → Action TopCat.{u} G} (g : (i : α) → A i ⟶ B i)
    (i : α) [IsEmpty (A i).V] :
    RelativeCellComplex.{u} (fun (_ : ULift.{u} (Fin 2)) => g) (initial.to (B i)) :=
  have hf : (MorphismProperty.coproducts.{u} (MorphismProperty.ofHoms g)).pushouts
      (initial.to (B i)) :=
    (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
      ((isInitialOfIsEmpty (A i)).uniqueUpToIso initialIsInitial) (Iso.refl _)
      ((isInitialOfIsEmpty (A i)).hom_ext _ _))).1
      (MorphismProperty.le_pushouts _ _ (MorphismProperty.le_coproducts _ _
        (MorphismProperty.ofHoms.mk i)))
  let t := (MorphismProperty.TransfiniteCompositionOfShape.ofMem _ hf).ofOrderIso (finULift 2)
  { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
    attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }

/-- The empty `G`-space with its empty cell structure. -/
noncomputable def emptyCells {α : Type*} {A B : α → Action TopCat.{u} G}
    (g : (i : α) → A i ⟶ B i) :
    RelativeCellComplex.{u} (fun (_ : ULift.{u} (Fin 1)) => g) (initial.to (⊥_ _)) :=
  (initial.hom_ext (𝟙 _) (initial.to (⊥_ (Action TopCat.{u} G)))) ▸
    { toTransfiniteCompositionOfShape :=
        ((MorphismProperty.TransfiniteCompositionOfShape.id (W := ⊤) _).ofOrderIso
          (finULift 1)).toTransfiniteCompositionOfShape
      attachCells := fun j hj => (hj fun b _ => (Subsingleton.elim b j).le).elim }

/-- `G` acting on itself by left multiplication, `G` discrete. -/
def regular (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    Action TopCat.{u} G where
  V := TopCat.of G
  ρ := { toFun g := TopCat.ofHom ⟨fun x => g * x, continuous_of_discreteTopology⟩
         map_one' := TopCat.ext fun x => one_mul x
         map_mul' g h := TopCat.ext fun x => mul_assoc g h x }

/-- The one-point `G`-space. -/
def point (G : Type u) [Group G] : Action TopCat.{u} G :=
  Action.trivial G (TopCat.of PUnit.{u + 1})

lemma ρ_mul_apply (X : Action TopCat.{u} G) (a b : G) (x : X.V) :
    TopCat.Hom.hom (X.ρ (a * b)) x = TopCat.Hom.hom (X.ρ a) (TopCat.Hom.hom (X.ρ b) x) := by
  rw [map_mul]; rfl

lemma ρ_one_apply (X : Action TopCat.{u} G) (x : X.V) : TopCat.Hom.hom (X.ρ 1) x = x := by
  rw [Action.ρ_one]; rfl

/-- `B1` has a single arrow, the identity. -/
theorem singleObj_punit_hom_eq_id
    (f : SingleObj.star PUnit.{u + 1} ⟶ SingleObj.star PUnit.{u + 1}) : f = 𝟙 _ :=
  rfl

/-- Representations of the trivial group are just `k`-modules. -/
theorem nonempty_rep_punit_equivalence (k : Type u) [Ring k] :
    Nonempty (Rep.{u} k PUnit.{u + 1} ≌ ModuleCat.{u} k) :=
  ⟨(Rep.repIsoAction k PUnit.{u + 1}).trans Action.actionPUnitEquivalence⟩

/-- The action of `F(X)` is free on generators: `g · (1, x) = (1, x)` forces `g = 1`. -/
theorem free_eq_one_of_smul_generator (X : TopCat.{u}) (x : X) (g : G)
    (h : TopCat.Hom.hom ((free G X).ρ g) (Sigma.ι (fun _ : G => X) 1 x) =
      Sigma.ι (fun _ : G => X) 1 x) : g = 1 := by
  have e : TopCat.Hom.hom ((free G X).ρ g) (Sigma.ι (fun _ : G => X) 1 x) =
      Sigma.ι (fun _ : G => X) g x :=
    (ConcreteCategory.congr_hom
      (Sigma.ι_desc (fun s : G => Sigma.ι (fun _ : G => X) (g • s)) 1) x).trans
      (congrArg (fun k => Sigma.ι (fun _ : G => X) k x) (mul_one g))
  have a1 := TopCat.sigmaIsoSigma_hom_ι_apply (fun _ : G => X) g x
  have a2 := TopCat.sigmaIsoSigma_hom_ι_apply (fun _ : G => X) 1 x
  have h3 := congrArg (fun p => (TopCat.sigmaIsoSigma (fun _ : G => X)).hom p) (e.symm.trans h)
  exact congrArg Sigma.fst (a1.symm.trans (h3.trans a2))

/-- The free diagram on a point is `G` itself. -/
theorem nonempty_free_point_equiv : Nonempty ((free G (TopCat.of PUnit.{u + 1})).V ≃ G) :=
  ⟨(copowerEquiv G _).trans (Equiv.sigmaUnique G fun _ => PUnit.{u + 1})⟩

/-- The free `0`-cell is a free orbit `G × D⁰ ≅ G`, attached along `G × ∂D⁰ = ∅`. -/
theorem free_zero_cell :
    IsEmpty (free G (TopCat.diskBoundary.{u} 0)).V ∧
      Nonempty ((free G (TopCat.disk.{u} 0)).V ≃ G) :=
  ⟨(copowerEquiv G _).isEmpty, ⟨(copowerEquiv G _).trans (Equiv.sigmaUnique G _)⟩⟩

/-- Degenerate case: the empty `G`-space is a `G`-cell complex. -/
theorem nonempty_cellComplex_initial : Nonempty (CellComplex (⊥_ (Action TopCat.{u} G))) :=
  ⟨{ J := ULift.{u} (Fin 1), cells := emptyCells fun p : Subgroup G × ℕ =>
      copowerMap (G := G) (G ⧸ p.1) (diskBoundaryInclusion.{u} p.2) }⟩

/-- Degenerate case: a point with the trivial action (one cell `G/G × D⁰`) is a `G`-cell complex. -/
theorem exists_cellComplex_trivial_point :
    ∃ X : Action TopCat.{u} G, Nonempty (CellComplex X) ∧ Nonempty X.V ∧
      ∀ (g : G) (x : X.V), TopCat.Hom.hom (X.ρ g) x = x := by
  let e := (copowerEquiv (G := G) (G ⧸ (⊤ : Subgroup G)) (TopCat.disk.{u} 0)).trans
    (Equiv.sigmaUnique _ _)
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : IsEmpty (copower (G := G) (G ⧸ (⊤ : Subgroup G)) (TopCat.diskBoundary.{u} 0)).V :=
    (copowerEquiv _ _).isEmpty
  have : Subsingleton (copower (G := G) (G ⧸ (⊤ : Subgroup G)) (TopCat.disk.{u} 0)).V :=
    e.subsingleton
  let c := oneCell (fun p : Subgroup G × ℕ =>
    copowerMap (G := G) (G ⧸ p.1) (diskBoundaryInclusion.{u} p.2)) (⊤, 0)
  exact ⟨_, ⟨{ J := ULift.{u} (Fin 2), cells := c }⟩, e.nonempty,
    fun _ _ => Subsingleton.elim _ _⟩

/-- The orbit space `X/G` is Mathlib's orbit space of the induced `MulAction` (with the quotient
topology). -/
noncomputable def orbitSpaceHomeomorph (X : Action TopCat.{u} G) :
    orbitSpace.obj X ≃ₜ MulAction.orbitRel.Quotient G (ToType X) where
  toFun := Quot.lift (fun x => (Quotient.mk (MulAction.orbitRel G (ToType X)) x))
    fun (x y : ToType X) ⟨g, h⟩ =>
      (Quotient.sound (show y ∈ MulAction.orbit G x from ⟨g, h⟩)).symm
  invFun := Quotient.lift (fun x => Quot.mk _ x) fun x y (hxy : x ∈ MulAction.orbit G y) => by
    obtain ⟨g, h⟩ := hxy
    exact (Quot.sound ⟨g, h⟩).symm
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- The fixed-point space `X^G` is Mathlib's `MulAction.fixedPoints` of the induced action. -/
def fixedPointsHomeomorph (X : Action TopCat.{u} G) :
    fixedPoints X ≃ₜ MulAction.fixedPoints G (ToType X) :=
  Homeomorph.setCongr rfl

/-- `orbitSpace` agrees with Mathlib's `MulAction.orbitRel.Quotient`. -/
theorem nonempty_orbitSpace_homeomorph (X : Action TopCat.{u} G) :
    Nonempty (orbitSpace.obj X ≃ₜ MulAction.orbitRel.Quotient G (ToType X)) :=
  ⟨orbitSpaceHomeomorph X⟩

/-- `fixedPoints` agrees with Mathlib's `MulAction.fixedPoints`. -/
theorem nonempty_fixedPoints_homeomorph (X : Action TopCat.{u} G) :
    Nonempty (fixedPoints X ≃ₜ MulAction.fixedPoints G (ToType X)) :=
  ⟨fixedPointsHomeomorph X⟩

/-- Davis–Kirk's `P ×_G F = (P × F)/∼`, `(x, f) ∼ (x g, g⁻¹ f)`, for a space `P` with a right
`G`-action and a left `G`-space `F`, is the balanced product of `F` with `P` made a left
`G`-space by `g · x := x g⁻¹`. -/
noncomputable def balancedProductRightFormHomeomorph (P : Action TopCat.{u} Gᵐᵒᵖ)
    (F : Action TopCat.{u} G) :
    balancedProduct ((Action.res TopCat.{u} (MulEquiv.inv' G).toMonoidHom).obj P) F ≃ₜ
      Quot fun a b : P.V × F.V => ∃ g : G,
        b = (TopCat.Hom.hom (P.ρ (MulOpposite.op g)) a.1, TopCat.Hom.hom (F.ρ g⁻¹) a.2) where
  toFun := Quot.lift (Quot.mk _) fun a b ⟨g, h⟩ => Quot.sound ⟨g⁻¹, by
    rw [← h, inv_inv]
    rfl⟩
  invFun := Quot.lift (Quot.mk _) fun a b ⟨g, h⟩ => Quot.sound ⟨g⁻¹, by
    rw [h]
    show (TopCat.Hom.hom (P.ρ (MulOpposite.op g⁻¹⁻¹)) a.1, TopCat.Hom.hom (F.ρ g⁻¹) a.2) = _
    rw [inv_inv]⟩
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quot.ind fun _ => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- Dictionary: the right-action form `(x, f) ∼ (x g, g⁻¹ f)` of `P ×_G F` is the diagonal
balanced product, `P` acted on the left by `g · x := x g⁻¹`. -/
theorem balancedProduct_rightForm_homeomorph (P : Action TopCat.{u} Gᵐᵒᵖ)
    (F : Action TopCat.{u} G) :
    Nonempty (balancedProduct ((Action.res TopCat.{u} (MulEquiv.inv' G).toMonoidHom).obj P) F ≃ₜ
      Quot fun a b : P.V × F.V => ∃ g : G,
        b = (TopCat.Hom.hom (P.ρ (MulOpposite.op g)) a.1, TopCat.Hom.hom (F.ρ g⁻¹) a.2)) :=
  ⟨balancedProductRightFormHomeomorph P F⟩

variable [TopologicalSpace G] [DiscreteTopology G]

/-- `G ×_G * = *`: the quotient by the diagonal action is taken. -/
theorem subsingleton_balancedProduct_regular_point :
    Subsingleton (balancedProduct (regular G) (point G)) := ⟨by
  rintro ⟨x⟩ ⟨y⟩
  exact Quot.sound ⟨@id G y.1 * (@id G x.1)⁻¹,
    Prod.ext (inv_mul_cancel_right (@id G y.1) (@id G x.1))
      (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩

/-- `* ×_G G = *`: `G` acts on both factors. -/
theorem subsingleton_balancedProduct_point_regular :
    Subsingleton (balancedProduct (point G) (regular G)) := ⟨by
  rintro ⟨x⟩ ⟨y⟩
  exact Quot.sound ⟨@id G y.2 * (@id G x.2)⁻¹,
    Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
      (inv_mul_cancel_right (@id G y.2) (@id G x.2))⟩⟩

/-- Non-instance of `X^G`: `G` acting on itself has equivariant maps from a free `G`-space but,
for `G ≠ 1`, no fixed points. -/
theorem equivariantMaps_regular_nonempty_fixedPoints_isEmpty [Nontrivial G] :
    Nonempty (equivariantMaps (regular G) (regular G)) ∧ IsEmpty (fixedPoints (regular G)) := by
  refine ⟨⟨⟨ContinuousMap.id _, fun _ => ContinuousMap.ext fun _ => rfl⟩⟩, ⟨fun ⟨x, hx⟩ => ?_⟩⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : g * @id G x = @id G x := hx g
  exact hg (by simpa using congrArg (· * (@id G x)⁻¹) h1)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Equivariant maps out of a point are the fixed points. -/
theorem nonempty_equivariantMaps_point_equiv (X : Action TopCat.{u} G) :
    Nonempty (equivariantMaps (point G) X ≃ fixedPoints X) :=
  ⟨{ toFun := fun f => ⟨f.1 PUnit.unit, fun g =>
        (congrArg (fun h => h PUnit.unit) (f.2 g)).symm⟩
     invFun := fun x => ⟨ContinuousMap.const _ x.1, fun g =>
        ContinuousMap.ext fun _ => (x.2 g).symm⟩
     left_inv := fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
     right_inv := fun _ => rfl }⟩

end Action.Sanity

namespace Action.Sanity.Topological

open Action.Sanity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `B₀(*, G, X) = (G × X)/G ≅ X`: the bar construction starts at `G¹ × X`, divided by `G`. -/
theorem nonempty_orbitSpace_homogeneousBar_zero_equiv (X : Action TopCat.{u} G) :
    Nonempty (orbitSpace.obj ((homogeneousBar G X).obj (Opposite.op (SimplexCategory.mk 0))) ≃
      X.V) :=
  ⟨{ toFun := Quot.lift (fun p => TopCat.Hom.hom (X.ρ (p.1 0)⁻¹) p.2) (fun a b ⟨g, h⟩ => by
        rw [← h]
        show _ = TopCat.Hom.hom (X.ρ (g * a.1 0)⁻¹) (TopCat.Hom.hom (X.ρ g) a.2)
        rw [← ρ_mul_apply, mul_inv_rev, inv_mul_cancel_right])
     invFun := fun x => Quot.mk _ (fun _ => 1, x)
     left_inv := Quot.ind fun p => Quot.sound ⟨p.1 0, Prod.ext
        (funext fun i => show p.1 0 * 1 = p.1 i by
          rw [mul_one]; exact congrArg p.1 (Fin.ext (Nat.lt_one_iff.mp i.isLt).symm))
        (show TopCat.Hom.hom (X.ρ (p.1 0)) (TopCat.Hom.hom (X.ρ (p.1 0)⁻¹) p.2) = p.2 by
          rw [← ρ_mul_apply, mul_inv_cancel, ρ_one_apply])⟩
     right_inv := fun x => show TopCat.Hom.hom (X.ρ (1 : G)⁻¹) x = x by
        rw [inv_one, ρ_one_apply] }⟩

/-- `G` acts freely on every level `Gⁿ⁺¹ × X` of `B(G, G, X)`. -/
theorem homogeneousBar_eq_one_of_smul_eq (X : Action TopCat.{u} G) (n : SimplexCategoryᵒᵖ)
    (g : G) (p : ((homogeneousBar G X).obj n).V)
    (h : TopCat.Hom.hom (((homogeneousBar G X).obj n).ρ g) p = p) : g = 1 := by
  have h1 : g * p.1 0 = p.1 0 := congrArg (fun q => q.1 0) h
  simpa using h1

open Opposite SimplexCategory Simplicial

/-- Finitely supported probability measures on `G`, with the indiscrete topology. -/
def VertexMeasure (G : Type u) : Type u := {μ : G →₀ ℝ // μ.sum (fun _ r => r) = 1}

instance (G : Type u) : TopologicalSpace (VertexMeasure G) := ⊤

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Left translation of a measure on `G` by `g`. -/
noncomputable def VertexMeasure.translate (g : G) (μ : VertexMeasure G) : VertexMeasure G :=
  ⟨Finsupp.mapDomain (g * ·) μ.1, by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]; exact μ.2⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The measure `∑ uᵢ δ_{xᵢ}` of a point `u` of a simplex with vertices labelled by `x`. -/
noncomputable def vertexMeasureOf {k : ℕ} (x : Fin k → G) (u : stdSimplex ℝ (Fin k)) :
    VertexMeasure G :=
  ⟨∑ i, Finsupp.single (x i) (u i), by
    rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    exact stdSimplex.sum_eq_one u⟩

/-- The point `((g₀, …, gₙ), u)` of level `n` of `|[n] ↦ Gⁿ⁺¹|` goes to `∑ uᵢ δ_{gᵢ}`. -/
noncomputable def vertexMeasureApp (n : SimplexCategory) :
    ((homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _).obj (op n) ⊗
      toTop.{u}.obj n : TopCat.{u}) → VertexMeasure G :=
  fun p => vertexMeasureOf (k := n.len + 1) p.1.1 p.2.down

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The vertex measure respects the identifications `(θ^* x, u) ~ (x, θ_* u)`. -/
lemma vertexMeasureOf_map {i j : SimplexCategory} (g : i ⟶ j)
    (x : Fin (j.len + 1) → G) (u : stdSimplex ℝ (Fin (i.len + 1))) :
    vertexMeasureOf (x ∘ g) u = vertexMeasureOf x (stdSimplex.map g u) := by
  classical
  refine Subtype.ext ?_
  simp only [vertexMeasureOf, Function.comp_apply, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply, Finsupp.single_finsetSum]
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

variable (G) in
/-- The vertex measure `|B(G, G, *)| ⟶ {finitely supported probability measures on G}`. -/
noncomputable def vertexMeasure : (barEG G).V ⟶ TopCat.of (VertexMeasure G) :=
  coend.desc (F := (realizationBifunctor (𝟭 SimplexCategory)).obj
      (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _))
    (fun n => TopCat.ofHom ⟨vertexMeasureApp n, continuous_top⟩)
    (fun i j g => by
      ext p
      exact vertexMeasureOf_map g p.1.1 p.2.down)

/-- The vertex measure is equivariant: `μ(g · p) = g · μ(p)`. -/
lemma vertexMeasure_ρ (g : G) (p : (barEG G).V) :
    vertexMeasure G (TopCat.Hom.hom ((barEG G).ρ g) p) = (vertexMeasure G p).translate g := by
  have h : (barEG G).ρ g ≫ vertexMeasure G =
      vertexMeasure G ≫ TopCat.ofHom ⟨VertexMeasure.translate g, continuous_top⟩ := by
    refine coend.hom_ext fun n => ?_
    erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
    ext q
    refine Subtype.ext ?_
    change ∑ i, Finsupp.single (g * q.1.1 i) _ = Finsupp.mapDomain (g * ·) (∑ i, _)
    rw [Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single]
    rfl
  exact ConcreteCategory.congr_hom h p

/-- No point of `|B(G, G, *)|` is fixed by all of `G` when `G` is infinite (so the realization
keeps the action; with `|ρ g| = 𝟙` every point would be fixed). -/
theorem isEmpty_fixedPoints_barEG [Infinite G] : IsEmpty (fixedPoints (barEG G)) := by
  refine ⟨fun ⟨p, hp⟩ => ?_⟩
  set μ := (vertexMeasure G p).1 with hμdef
  have hμ (g : G) : Finsupp.mapDomain (g * ·) μ = μ :=
    (congrArg Subtype.val ((vertexMeasure_ρ g p).symm.trans (by rw [hp g]))).trans rfl
  have hne : μ ≠ 0 := fun h => by
    have h1 := (vertexMeasure G p).2
    rw [← hμdef, h] at h1
    simp at h1
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hne
  have hmem (g : G) : g * a ∈ μ.support := by
    rw [Finsupp.mem_support_iff, ← hμ g, Finsupp.mapDomain_apply (mul_right_injective g)]
    exact ha
  have : Finite G := Finite.of_injective (fun g => (⟨g * a, hmem g⟩ : μ.support))
    fun g h e => mul_right_cancel (congrArg Subtype.val e)
  exact not_finite G

/-- `G ≠ 1` acts nontrivially on `|B(G, G, *)|`: some `g` moves the vertex `(1)`. -/
theorem exists_ρ_ne_barEG [Nontrivial G] : ∃ (g : G) (p : (barEG G).V),
    TopCat.Hom.hom ((barEG G).ρ g) p ≠ p := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let F := (realizationBifunctor (𝟭 SimplexCategory)).obj
    (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _)
  let u : toTop.{u}.obj ⦋0⦌ := Classical.arbitrary _
  let q : ((F.obj (op ⦋0⦌)).obj ⦋0⦌ : TopCat.{u}) := ((fun _ => 1, PUnit.unit), u)
  refine ⟨g, coend.ι F ⦋0⦌ q, fun h => ?_⟩
  have hv : vertexMeasure G (coend.ι F ⦋0⦌ q) = vertexMeasureApp ⦋0⦌ q :=
    ConcreteCategory.congr_hom (coend.ι_desc _ _ ⦋0⦌) q
  have hμ : Finsupp.mapDomain (g * ·) (vertexMeasureApp ⦋0⦌ q).1 =
      (vertexMeasureApp ⦋0⦌ q).1 := by
    rw [← hv]
    exact (congrArg Subtype.val ((vertexMeasure_ρ g _).symm.trans (by rw [h])))
  have e := Finsupp.mapDomain_apply (mul_right_injective g) (vertexMeasureApp ⦋0⦌ q).1 1
  rw [hμ, mul_one] at e
  have hs := stdSimplex.sum_eq_one (u.down : stdSimplex ℝ (Fin 1))
  change (∑ i : Fin 1, Finsupp.single (1 : G) (Subtype.val (u.down : stdSimplex ℝ (Fin 1)) i))
      g = (∑ i : Fin 1, Finsupp.single (1 : G)
        (Subtype.val (u.down : stdSimplex ℝ (Fin 1)) i)) 1 at e
  simp only [Finsupp.finsetSum_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hg, Finset.sum_const_zero] at e
  exact zero_ne_one (e.trans hs)

end Action.Sanity.Topological

namespace AliasAgreement.CategoryG
universe w v
open CategoryTheory Limits MonoidalCategory Simplicial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-classifying-category-of-a-group-g-action. -/
theorem singleObj_action_agreement (G : Type u) [Group G] (M : Type w) [Category.{v} M] :
    Nonempty (G ≃* End (SingleObj.star G)) ∧
    Nonempty (Action M G ≌ (SingleObj G ⥤ M)) ∧
    (∀ F : SingleObj G ⥤ M,
      ((Action.functorCategoryEquivalence M G).inverse.obj F).V = F.obj (SingleObj.star G) ∧
      ∀ g : G, ((Action.functorCategoryEquivalence M G).inverse.obj F).ρ g =
        F.map (SingleObj.toEnd G g)) ∧
    (∀ (A : Action M G) (g : G),
      ((Action.functorCategoryEquivalence M G).functor.obj A).map (SingleObj.toEnd G g) =
        A.ρ g) := by
  first
  | exact Aliases.CategoryG.singleObj_action_agreement
      (G := G)
      (M := M)
  | exact Aliases.CategoryG.singleObj_action_agreement
      (G := G)
      (M := M) ..
  | (apply Aliases.CategoryG.singleObj_action_agreement <;> assumption)

end AliasAgreement.CategoryG

namespace Action.Sanity

open Models.TranslationLine (line lineHomeomorph vertexPt edgePt)

/-! ### Plumbing: the copower, the copower map and the free cells of `Models.TranslationLine` are
those of the library, by definition -/

/-- The copower of `Models.TranslationLine` is `Action.copower`, by definition. -/
theorem models_copower_eq {H : Type} [Monoid H] (S : Type) [MulAction H S] (X : TopCat.{0}) :
    Models.TranslationLine.copower (G := H) S X = copower (G := H) S X :=
  rfl

/-- The copower map of `Models.TranslationLine` is `Action.copowerMap`, by definition. -/
theorem models_copowerMap_eq {H : Type} [Monoid H] (S : Type) [MulAction H S]
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Models.TranslationLine.copowerMap (G := H) S f = copowerMap (G := H) S f :=
  rfl

/-- The free cells of `Models.TranslationLine` are the cells `ℤ × ∂Dⁿ ⟶ ℤ × Dⁿ` of a free
`ℤ`-cell complex, by definition. -/
theorem models_freeCell_eq (n : ℕ) :
    Models.TranslationLine.freeCell n =
      copowerMap (G := Multiplicative ℤ) (Multiplicative ℤ) (diskBoundaryInclusion.{0} n) :=
  rfl

/-! ### Examples and values: free cell complexes, classifying spaces, the levels of the bar
construction, copowers -/

/-- Degenerate case (every cell has `H = ⊥`; no orbit type but the free one occurs).
The real line as a `ℤ`-cell complex: two orbits of cells, each cell `ℤ × Dⁿ` written as a cell
`ℤ/H × Dⁿ` of orbit type `H = ⊥`. This instantiates Dugger's definition of a `G`-cell complex,
whose cells have the form `G/H × Dⁿ`.
See more: Dugger, A primer on homotopy colimits, §14.12-14.13, prose after Proposition 14.13
(printed p. 63, pdf p. 63). -/
noncomputable def lineCellComplex : CellComplex line where
  J := ULift.{0} (Fin 3)
  succOrder := Models.TranslationLine.succOrderULift 3
  cells := Models.TranslationLine.orbitCells

/-- The three-point orbit `S₃/S₂ × D⁰`: the permutations of `Fin 3` acting on the cosets of the
stabilizer of `0`. -/
noncomputable abbrev orbitS3 : Action TopCat.{0} (Equiv.Perm (Fin 3)) :=
  copower (G := Equiv.Perm (Fin 3))
      (Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))
      (TopCat.disk.{0} 0)

/-- The three-point orbit `S₃/S₂` (the cosets of the stabilizer of `0` in `S₃`), the `S₃`-cell
complex with one `0`-cell of orbit type `S₃/S₂`, a cell that is not free, attached to `∅`, so
no attaching map occurs. This instantiates Dugger's definition of a `G`-cell complex, whose
cells have the form `G/H × Dⁿ`.
See more: Dugger, A primer on homotopy colimits, §14.12-14.13, prose after Proposition 14.13
(printed p. 63, pdf p. 63). -/
noncomputable def threePointOrbit :
    CellComplex orbitS3 :=
  have : IsEmpty (copower (G := Equiv.Perm (Fin 3))
      (Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))
      (TopCat.diskBoundary.{0} 0)).V := (copowerEquiv _ _).isEmpty
  { J := ULift.{0} (Fin 2)
    cells := oneCell (fun p : Subgroup (Equiv.Perm (Fin 3)) × ℕ =>
      copowerMap (G := Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3) ⧸ p.1)
        (diskBoundaryInclusion.{0} p.2)) (MulAction.stabilizer (Equiv.Perm (Fin 3)) 0, 0) }

/-- Identification: the space of `line` is homeomorphic to `ℝ`. -/
theorem realLineEZ_homeomorph : Nonempty (line.V ≃ₜ ℝ) := ⟨lineHomeomorph⟩

/-- Identification: under `lineHomeomorph`, `n ∈ ℤ` acts by the translation `t ↦ n + t`. -/
theorem realLineEZ_ρ (g : Multiplicative ℤ) (y : line.V) :
    lineHomeomorph (TopCat.Hom.hom (line.ρ g) y) =
      ((g.toAdd : ℤ) : ℝ) + lineHomeomorph y :=
  Models.TranslationLine.lineHomeomorph_ρ g y

/-- Identification: the vertex `vertexPt n` of the line is the point `n ∈ ℝ`. -/
theorem lineCells_vertex (n : Multiplicative ℤ) : lineHomeomorph (vertexPt n) = (n.toAdd : ℝ) :=
  Models.TranslationLine.lineHomeomorph_vertexPt n

/-- Identification: the point `r ∈ [-1, 1]` of the edge `n` of the line is the point
`n + (r + 1)/2` of `[n, n + 1] ⊆ ℝ`. -/
theorem lineCells_edge (n : Multiplicative ℤ) {r : ℝ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) :
    lineHomeomorph (edgePt n r) = (n.toAdd : ℝ) + (r + 1) / 2 :=
  Models.TranslationLine.lineHomeomorph_edgePt n h₁ h₂

/-- The action of `ℤ` on the line is free: `g y = y` forces `g = 1` (proved from
`lineHomeomorph`, not from the cells). -/
theorem lineCells_free (g : Multiplicative ℤ) (y : line.V)
    (h : TopCat.Hom.hom (line.ρ g) y = y) : g = 1 :=
  Models.TranslationLine.free g y h

/-- Corollary of `lineCells_free` by projection to the second factor (`X` plays no part; true
with any free `ℤ`-space for `EZ`): the diagonal action on pairs is free. It is not Dugger's
assertion, which is about an induced cell structure on the product and is not proved here.
See more: Dugger, A primer on homotopy colimits, §14.12-14.13, prose after Proposition 14.13
(printed p. 63, pdf p. 63). -/
theorem realLineEZ_prod_free (X : Action TopCat.{0} (Multiplicative ℤ)) (g : Multiplicative ℤ)
    (x : X.V) (e : line.V)
    (h : (TopCat.Hom.hom (X.ρ g) x, TopCat.Hom.hom (line.ρ g) e) = (x, e)) : g = 1 :=
  Models.TranslationLine.free g e (congrArg Prod.snd h)

/-- Separation from the empty `G`-cell complex `nonempty_cellComplex_initial`: the
line is not empty. -/
theorem lineCells_nonempty : Nonempty line.V := ⟨vertexPt 1⟩

/-- Separation from every 0-dimensional free complex of a nontrivial group: the edges are really
glued. -/
theorem lineCells_connected : ConnectedSpace line.V :=
  lineHomeomorph.symm.surjective.connectedSpace lineHomeomorph.symm.continuous

/-- `BZ = S¹`: the classifying space of `line`, the orbit space `ℝ/ℤ`, is homeomorphic to
the circle `AddCircle 1`, the orbit of `y` going to the class of `lineHomeomorph y`. -/
noncomputable def realLineEZ_orbitSpaceHomeomorph :
    orbitSpace.obj line ≃ₜ AddCircle (1 : ℝ) where
  toFun := Quot.lift (fun y : line.V => ((lineHomeomorph y : ℝ) : AddCircle (1 : ℝ)))
    fun y z ⟨g, h⟩ => by
      rw [← h]
      show ((lineHomeomorph y : ℝ) : AddCircle (1 : ℝ)) =
        ((lineHomeomorph (TopCat.Hom.hom (line.ρ g) y) : ℝ) : AddCircle (1 : ℝ))
      rw [realLineEZ_ρ]
      exact QuotientAddGroup.eq.2 ⟨g.toAdd, by simp only [zsmul_eq_mul, mul_one]; ring⟩
  invFun := Quotient.lift (fun t : ℝ => (Quot.mk _ (lineHomeomorph.symm t) :
      orbitSpace.obj line)) fun a b hab => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 hab)
    refine Quot.sound ⟨Multiplicative.ofAdd k, lineHomeomorph.injective ?_⟩
    refine (Models.TranslationLine.lineHomeomorph_ρ _ _).trans ?_
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, toAdd_ofAdd]
    rw [zsmul_eq_mul, mul_one] at hk
    linarith
  left_inv := Quot.ind fun y => congrArg (Quot.mk _) (lineHomeomorph.symm_apply_apply y)
  right_inv := Quotient.ind fun t => show ((lineHomeomorph (lineHomeomorph.symm t) : ℝ) :
      AddCircle (1 : ℝ)) = t by rw [Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp lineHomeomorph.continuous)
  continuous_invFun :=
    (continuous_quot_mk.comp lineHomeomorph.symm.continuous).quotient_lift _

/-- `BZ = S¹`: the classifying space of `line` is homeomorphic to the circle. -/
theorem realLineEZ_orbitSpace_homeomorph :
    Nonempty (orbitSpace.obj line ≃ₜ AddCircle (1 : ℝ)) :=
  ⟨realLineEZ_orbitSpaceHomeomorph⟩

/-- Separation from a one-point space:
the space of `line` has more than one point, and the generator of `ℤ` moves every point. -/
theorem realLineEZ_separation :
    ¬ Subsingleton line.V ∧
      ∀ y : line.V, TopCat.Hom.hom (line.ρ (Multiplicative.ofAdd 1)) y ≠ y :=
  ⟨fun h => Models.TranslationLine.ρ_ofAdd_one_ne (vertexPt 1) (h.elim _ _),
    Models.TranslationLine.ρ_ofAdd_one_ne⟩

/-- The point of `threePointOrbit` over the coset of `σ`. -/
noncomputable def orbitPt (σ : Equiv.Perm (Fin 3)) : orbitS3.V :=
  Sigma.ι (fun _ : Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) =>
    TopCat.disk.{0} 0) (QuotientGroup.mk σ) default

/-- Identification: `τ ∈ S₃` sends the point over the coset of `σ` to the point over the coset
of `τ σ`. -/
theorem threePointOrbit_ρ (τ σ : Equiv.Perm (Fin 3)) :
    TopCat.Hom.hom (orbitS3.ρ τ) (orbitPt σ) = orbitPt (τ * σ) :=
  ConcreteCategory.congr_hom (Sigma.ι_desc (fun s => Sigma.ι (fun _ : Equiv.Perm (Fin 3) ⧸
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) => TopCat.disk.{0} 0) (τ • s))
    (QuotientGroup.mk σ)) default

/-- The points over the cosets of `σ` and `σ'` agree exactly when `σ 0 = σ' 0`. -/
theorem orbitPt_eq_iff (σ σ' : Equiv.Perm (Fin 3)) : orbitPt σ = orbitPt σ' ↔ σ 0 = σ' 0 := by
  have e (ρ : Equiv.Perm (Fin 3)) : copowerEquiv (G := Equiv.Perm (Fin 3)) _ _ (orbitPt ρ) =
      ⟨QuotientGroup.mk ρ, default⟩ :=
    TopCat.sigmaIsoSigma_hom_ι_apply (fun _ : Equiv.Perm (Fin 3) ⧸
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) => TopCat.disk.{0} 0) _ default
  rw [← (copowerEquiv (G := Equiv.Perm (Fin 3)) _ _).injective.eq_iff, e, e]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := QuotientGroup.eq.1 (congrArg Sigma.fst h)
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] at h1
    exact h1.symm
  · have h1 : σ⁻¹ * σ' ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_eq_iff_eq]
      exact h.symm
    rw [QuotientGroup.eq.2 h1]

/-- Helper, true of every `G`-space `X` (Dugger states it for `X = G/H`), on points only (no
topology): `G × X` with its diagonal action is in equivariant bijection with copies of `G`,
`(g, x) ↦ (g⁻¹ x, g)` being an equivariant bijection `G × X ≃ X × G` onto copies of `G` indexed
by `X`. -/
theorem prod_diagonal_equiv {G : Type u} [Group G] (X : Action TopCat.{u} G) :
    ∃ e : G × X.V ≃ X.V × G, ∀ (τ : G) p,
      e (τ * p.1, TopCat.Hom.hom (X.ρ τ) p.2) = ((e p).1, τ * (e p).2) :=
  ⟨{ toFun p := (TopCat.Hom.hom (X.ρ p.1⁻¹) p.2, p.1)
     invFun q := (q.2, TopCat.Hom.hom (X.ρ q.2) q.1)
     left_inv p := by
       simp only [← ρ_mul_apply, mul_inv_cancel, ρ_one_apply]
     right_inv q := by
       simp only [← ρ_mul_apply, inv_mul_cancel, ρ_one_apply] },
    fun τ p => by
      simp only [Equiv.coe_fn_mk, ← ρ_mul_apply, mul_inv_rev, inv_mul_cancel_right]⟩

/-- Instance of `prod_diagonal_equiv` (true of every `G`-space; a bijection of sets) at
`G/H = S₃/S₂`; Dugger's parenthesis, not his assertion: `G × X` with its diagonal action is in
equivariant bijection with copies of `G`, `(g, x) ↦ (g⁻¹ x, g)` being an equivariant bijection
`G × X ≃ X × G` onto copies of `G` indexed by `X`. This corresponds to a parenthetical remark of
Dugger's in the passage cited below.
See more: Dugger, A primer on homotopy colimits, §14.12-14.13, prose after Proposition 14.13
(printed p. 63, pdf p. 63). -/
theorem threePointOrbit_prod_free :
    ∃ e : Equiv.Perm (Fin 3) × orbitS3.V ≃ orbitS3.V × Equiv.Perm (Fin 3),
      ∀ (τ : Equiv.Perm (Fin 3)) p,
        e (τ * p.1, TopCat.Hom.hom (orbitS3.ρ τ) p.2) = ((e p).1, τ * (e p).2) :=
  prod_diagonal_equiv orbitS3

/-- Separation from the one-point `G`-cell complex `exists_cellComplex_trivial_point`: the
transposition `(0 1)` moves the point over the trivial coset. -/
theorem threePointOrbit_moves :
    TopCat.Hom.hom (orbitS3.ρ (Equiv.swap 0 1)) (orbitPt 1) ≠ orbitPt 1 := by
  rw [threePointOrbit_ρ, mul_one, Ne, orbitPt_eq_iff]
  decide

/-- The action on `orbitS3` is not free (so it is no free cell complex):
the transposition `(1 2) ≠ 1` fixes the point over the trivial coset. -/
theorem threePointOrbit_not_free :
    Equiv.swap (1 : Fin 3) 2 ≠ 1 ∧
      TopCat.Hom.hom (orbitS3.ρ (Equiv.swap 1 2)) (orbitPt 1) = orbitPt 1 := by
  refine ⟨by decide, ?_⟩
  rw [threePointOrbit_ρ, mul_one, orbitPt_eq_iff]
  decide

/-- The group `C₂ = ℤ/2`, written multiplicatively. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The cells `C₂/H × ∂Dⁿ ⟶ C₂/H × Dⁿ` of a `C₂`-cell complex, indexed by `(H, n)`. -/
noncomputable abbrev c2Cell (p : Subgroup C2 × ℕ) :=
  copowerMap (G := C2) (C2 ⧸ p.1) (diskBoundaryInclusion.{0} p.2)

/-- The fixed vertex `C₂/C₂ × D⁰`, the point `0` of `[-1, 1]`. -/
noncomputable abbrev signCentre : Action TopCat.{0} C2 :=
  copower (G := C2) (C2 ⧸ (⊤ : Subgroup C2)) (TopCat.disk.{0} 0)

/-- The attaching map of the free orbit of vertices `C₂ × D⁰`, out of the empty `C₂ × ∂D⁰`. -/
noncomputable def signAttach0 :
    copower (G := C2) (C2 ⧸ (⊥ : Subgroup C2)) (TopCat.diskBoundary.{0} 0) ⟶ signCentre :=
  have : IsEmpty (copower (G := C2) (C2 ⧸ (⊥ : Subgroup C2)) (TopCat.diskBoundary.{0} 0)).V :=
    (copowerEquiv _ _).isEmpty
  (isInitialOfIsEmpty _).to _

/-- The vertices of `[-1, 1]`: the fixed vertex `0` and the free orbit of vertices `{-1, 1}`. -/
noncomputable abbrev signVertices : Action TopCat.{0} C2 := pushout signAttach0 (c2Cell (⊥, 0))

/-- The vertex `0` of `[-1, 1]`, fixed by `C₂`. -/
noncomputable def signZero : signVertices.V :=
  (pushout.inl signAttach0 (c2Cell (⊥, 0))).hom
    (Sigma.ι (fun _ : C2 ⧸ (⊤ : Subgroup C2) => TopCat.disk.{0} 0) (QuotientGroup.mk 1) default)

/-- The vertex of `[-1, 1]` over the element `s` of `C₂`. -/
noncomputable def signEnd (s : C2 ⧸ (⊥ : Subgroup C2)) : signVertices.V :=
  (pushout.inr signAttach0 (c2Cell (⊥, 0))).hom
    (Sigma.ι (fun _ : C2 ⧸ (⊥ : Subgroup C2) => TopCat.disk.{0} 0) s default)

/-- A map out of a copower `S ⊗ X`, from an equivariant family of maps out of `X`. -/
noncomputable def copowerDesc {H : Type} [Monoid H] {S : Type} [MulAction H S] {X : TopCat.{0}}
    {Y : Action TopCat.{0} H} (φ : S → (X ⟶ Y.V)) (hφ : ∀ g s, φ (g • s) = φ s ≫ Y.ρ g) :
    copower (G := H) S X ⟶ Y where
  hom := Sigma.desc φ
  comm g := Sigma.hom_ext _ _ fun s => by
    change Sigma.ι _ s ≫ Sigma.desc (fun t => Sigma.ι (fun _ : S => X) (g • t)) ≫
      Sigma.desc φ = Sigma.ι _ s ≫ Sigma.desc φ ≫ Y.ρ g
    simp [hφ]

/-- `g` sends the point `x` of the copy `s` of `S ⊗ X` to `x` in the copy `g • s`. -/
theorem copower_ρ_apply {H : Type} [Monoid H] {S : Type} [MulAction H S] (X : TopCat.{0})
    (g : H) (s : S) (x : X) :
    TopCat.Hom.hom ((copower (G := H) S X).ρ g) (Sigma.ι (fun _ : S => X) s x) =
      Sigma.ι (fun _ : S => X) (g • s) x :=
  Models.TranslationLine.sigmaDesc_apply _ s x

/-- An equivariant map commutes with the actions, at a point. -/
theorem hom_ρ_apply {H : Type} [Monoid H] {A B : Action TopCat.{0} H} (f : A ⟶ B) (g : H)
    (a : A.V) : f.hom (TopCat.Hom.hom (A.ρ g) a) = TopCat.Hom.hom (B.ρ g) (f.hom a) :=
  ConcreteCategory.congr_hom (f.comm g) a

/-- The copower map `S ⊗ f` is equivariant for the permutation actions, at a point: `g` sends the
image of the point `x` of the copy `s` of `S ⊗ X` to `f x` in the copy `g • s` of `S ⊗ Y`. -/
theorem copowerMap_ρ_apply {H : Type} [Monoid H] {S : Type} [MulAction H S] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (g : H) (s : S) (x : X) :
    TopCat.Hom.hom ((copower (G := H) S Y).ρ g)
        ((copowerMap (G := H) S f).hom (Sigma.ι (fun _ : S => X) s x)) =
      Sigma.ι (fun _ : S => Y) (g • s) (f x) := by
  have h₀ : Sigma.ι (fun _ : S => X) s ≫ (copowerMap (G := H) S f).hom =
      f ≫ Sigma.ι (fun _ : S => Y) s := ι_colimMap _ _
  have h : (copowerMap (G := H) S f).hom (Sigma.ι (fun _ : S => X) s x) =
      Sigma.ι (fun _ : S => Y) s (f x) := ConcreteCategory.congr_hom h₀ x
  rw [h, copower_ρ_apply]

/-- `C₂` fixes the vertex `0`. -/
theorem signZero_fixed (g : C2) : TopCat.Hom.hom (signVertices.ρ g) signZero = signZero :=
  have : Subsingleton (C2 ⧸ (⊤ : Subgroup C2)) := QuotientGroup.subsingleton_quotient_top
  (hom_ρ_apply (pushout.inl signAttach0 (c2Cell (⊥, 0))) g _).symm.trans
    (congrArg (fun y => (pushout.inl signAttach0 (c2Cell (⊥, 0))).hom y)
      ((copower_ρ_apply _ g _ default).trans
        (congrArg (fun q => Sigma.ι (fun _ : C2 ⧸ (⊤ : Subgroup C2) => TopCat.disk.{0} 0) q
          default) (Subsingleton.elim _ _))))

/-- `g` sends the vertex over `s` to the vertex over `g s`. -/
theorem signEnd_ρ (g : C2) (s : C2 ⧸ (⊥ : Subgroup C2)) :
    TopCat.Hom.hom (signVertices.ρ g) (signEnd s) = signEnd (g • s) :=
  (hom_ρ_apply (pushout.inr signAttach0 (c2Cell (⊥, 0))) g _).symm.trans
    (congrArg (fun y => (pushout.inr signAttach0 (c2Cell (⊥, 0))).hom y)
      (copower_ρ_apply _ g s default))

/-- The boundary `∂D¹` is discrete: it is finite, with the two points `-1` and `1`, and
Hausdorff. -/
theorem discreteTopology_diskBoundary_one : DiscreteTopology (TopCat.diskBoundary.{0} 1) :=
  have : Finite (TopCat.diskBoundary.{0} 1) :=
    Finite.of_injective (fun x => decide (0 < x.down.1 0)) fun x y hxy => by
      obtain ⟨⟨a, ha⟩⟩ := x
      obtain ⟨⟨b, hb⟩⟩ := y
      have key : a 0 = b 0 := by
        have hxy' : (0 < a 0) ↔ (0 < b 0) := by simpa only [decide_eq_decide] using hxy
        rcases Models.TranslationLine.bdry_cases ⟨⟨a, ha⟩⟩ with h1 | h1 <;>
          rcases Models.TranslationLine.bdry_cases ⟨⟨b, hb⟩⟩ with h2 | h2 <;>
          change a 0 = _ at h1 <;> change b 0 = _ at h2 <;> rw [h1, h2] at hxy' ⊢ <;>
          norm_num at hxy'
      have : a = b := PiLp.ext fun i => by fin_cases i; exact key
      subst this
      rfl
  have : T1Space (TopCat.diskBoundary.{0} 1) :=
    (inferInstance : T1Space (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)))
  Finite.instDiscreteTopology

/-- The end `x` of the edge over `s`: the end `-1` goes to `0`, the end `1` to the vertex over
`s`. -/
noncomputable def signAttachFun (s : C2 ⧸ (⊥ : Subgroup C2)) (x : TopCat.diskBoundary.{0} 1) :
    signVertices.V :=
  if 0 < x.down.1 0 then signEnd s else signZero

/-- The attaching map of the edges `C₂ × ∂D¹ ⟶ {0} ∪ C₂ × D⁰`: the edge over `s` runs from `0`
to the vertex over `s`. -/
noncomputable def signAttach1 :
    copower (G := C2) (C2 ⧸ (⊥ : Subgroup C2)) (TopCat.diskBoundary.{0} 1) ⟶ signVertices :=
  have : DiscreteTopology (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
    discreteTopology_diskBoundary_one
  copowerDesc (fun s => TopCat.ofHom ⟨signAttachFun s, continuous_of_discreteTopology⟩)
    fun g s => TopCat.ext fun x => by
      change signAttachFun (g • s) x = TopCat.Hom.hom (signVertices.ρ g) (signAttachFun s x)
      unfold signAttachFun
      split_ifs
      · exact (signEnd_ρ g s).symm
      · exact (signZero_fixed g).symm

/-- `[-1, 1]` with `C₂` acting by sign: the edges `C₂ × D¹` glued to the vertices. -/
noncomputable abbrev signInterval : Action TopCat.{0} C2 := pushout signAttach1 (c2Cell (⊥, 1))

/-- The cell structure of `[-1, 1]`: the fixed vertex `C₂/C₂ × D⁰`, then the free vertices
`C₂ × D⁰`, then the free edges `C₂ × D¹`. -/
noncomputable def signCells :
    RelativeCellComplex.{0} (fun (_ : ULift.{0} (Fin 4)) => c2Cell) (initial.to signInterval) :=
  have : IsEmpty (copower (G := C2) (C2 ⧸ (⊤ : Subgroup C2)) (TopCat.diskBoundary.{0} 0)).V :=
    (copowerEquiv _ _).isEmpty
  have h0 := Models.TranslationLine.mem_initial_to c2Cell (⊤, 0)
  have h1 : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms c2Cell)).pushouts
      (pushout.inl signAttach0 (c2Cell (⊥, 0))) :=
    ⟨_, _, c2Cell (⊥, 0), signAttach0, pushout.inr _ _,
      MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk _),
      IsPushout.of_hasPushout _ _⟩
  have h2 : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms c2Cell)).pushouts
      (pushout.inl signAttach1 (c2Cell (⊥, 1))) :=
    ⟨_, _, c2Cell (⊥, 1), signAttach1, pushout.inr _ _,
      MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk _),
      IsPushout.of_hasPushout _ _⟩
  let F := ComposableArrows.mk₃ (initial.to signCentre) (pushout.inl signAttach0 (c2Cell (⊥, 0)))
    (pushout.inl signAttach1 (c2Cell (⊥, 1)))
  let t := (MorphismProperty.TransfiniteCompositionOfShape.ofComposableArrows _ F
    (fun i => by fin_cases i <;> assumption)).ofOrderIso (finULift.{0} 4)
  let c : RelativeCellComplex.{0} (fun (_ : ULift.{0} (Fin 4)) => c2Cell) F.hom :=
    { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
      attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }
  (initial.hom_ext F.hom (initial.to signInterval)) ▸ c

/-- Two edges glued at a fixed vertex, meant as `C₂` acting on `[-1, 1]` by sign (no homeomorphism
with `[-1, 1]` and no equivariance of `signIntervalToReal` is proved here), as a `C₂`-cell complex
with both a cell that is not free and an edge: the fixed vertex `0` (a cell `C₂/C₂ × D⁰`), the
free orbit of vertices `{-1, 1}` (`C₂ × D⁰`), then one free orbit of edges `C₂ × D¹`, the edge
over `s` glued at its end `-1` to `0` and at its end `1` to the vertex over `s`. This
instantiates Dugger's definition of a `G`-cell complex, whose cells have the form `G/H × Dⁿ`.
See more: Dugger, A primer on homotopy colimits, §14.12-14.13, prose after Proposition 14.13
(printed p. 63, pdf p. 63). -/
noncomputable def signCellComplex : CellComplex signInterval where
  J := ULift.{0} (Fin 4)
  cells := signCells

/-- The point `0` of `[-1, 1]`. -/
noncomputable def signIntervalZero : signInterval.V :=
  (pushout.inl signAttach1 (c2Cell (⊥, 1))).hom signZero

/-- The point `r ∈ [-1, 1]` of the edge over `s`. -/
noncomputable def signEdgePt (s : C2 ⧸ (⊥ : Subgroup C2)) (x : TopCat.disk.{0} 1) :
    signInterval.V :=
  (pushout.inr signAttach1 (c2Cell (⊥, 1))).hom
    (Sigma.ι (fun _ : C2 ⧸ (⊥ : Subgroup C2) => TopCat.disk.{0} 1) s x)

/-- The action is not free (so it is no free cell complex): the
generator `g ≠ 1` of `C₂` fixes the point `0` of `signCellComplex`. -/
theorem signCellComplex_not_free :
    (Multiplicative.ofAdd 1 : C2) ≠ 1 ∧
      TopCat.Hom.hom (signInterval.ρ (Multiplicative.ofAdd 1)) signIntervalZero =
        signIntervalZero := by
  refine ⟨by decide, ?_⟩
  rw [signIntervalZero, ← hom_ρ_apply, signZero_fixed]

/-- The pushout square of `signInterval` at a point (true of any attaching map): the end `x` of
the edge over `s` is the image of `signAttachFun s x`, which by definition is `0` at the end `-1`
and the vertex over `s` at the end `1`. -/
theorem signEdgePt_boundary (s : C2 ⧸ (⊥ : Subgroup C2)) (x : TopCat.diskBoundary.{0} 1) :
    signEdgePt s (diskBoundaryInclusion.{0} 1 x) =
      (pushout.inl signAttach1 (c2Cell (⊥, 1))).hom (signAttachFun s x) := by
  have h := ConcreteCategory.congr_hom (congrArg Action.Hom.hom (pushout.condition
    (f := signAttach1) (g := c2Cell (⊥, 1))))
    (Sigma.ι (fun _ : C2 ⧸ (⊥ : Subgroup C2) => TopCat.diskBoundary.{0} 1) s x)
  refine (Eq.trans ?_ h.symm).trans ?_
  · exact congrArg (pushout.inr signAttach1 (c2Cell (⊥, 1))).hom.hom
      (ConcreteCategory.congr_hom (Limits.Sigma.ι_map (fun _ => diskBoundaryInclusion.{0} 1) s)
        x).symm
  · exact congrArg (pushout.inl signAttach1 (c2Cell (⊥, 1))).hom.hom
      (Models.TranslationLine.sigmaDesc_apply _ s x)

open Classical in
/-- The sign `1` of the trivial coset and `-1` of the other one. -/
noncomputable def signOf (s : C2 ⧸ (⊥ : Subgroup C2)) : ℝ :=
  if s = QuotientGroup.mk 1 then 1 else -1

/-- The vertices of `[-1, 1]` as the pushout of their underlying spaces. -/
theorem signVertices_isPushout :
    IsPushout ((Action.forget TopCat C2).map signAttach0)
      ((Action.forget TopCat C2).map (c2Cell (⊥, 0)))
      ((Action.forget TopCat C2).map (pushout.inl signAttach0 (c2Cell (⊥, 0))))
      ((Action.forget TopCat C2).map (pushout.inr signAttach0 (c2Cell (⊥, 0)))) :=
  (IsPushout.of_hasPushout signAttach0 (c2Cell (⊥, 0))).map (Action.forget TopCat C2)

/-- The space `[-1, 1]` as the pushout of the underlying spaces. -/
theorem signInterval_isPushout :
    IsPushout ((Action.forget TopCat C2).map signAttach1)
      ((Action.forget TopCat C2).map (c2Cell (⊥, 1)))
      ((Action.forget TopCat C2).map (pushout.inl signAttach1 (c2Cell (⊥, 1))))
      ((Action.forget TopCat C2).map (pushout.inr signAttach1 (c2Cell (⊥, 1)))) :=
  (IsPushout.of_hasPushout signAttach1 (c2Cell (⊥, 1))).map (Action.forget TopCat C2)

/-- The vertices of `[-1, 1]` in `ℝ`: `0` goes to `0`, the vertex over `s` to `signOf s`. -/
noncomputable def signVerticesToReal : signVertices.V ⟶ TopCat.of ℝ :=
  have : IsEmpty (copower (G := C2) (C2 ⧸ (⊥ : Subgroup C2)) (TopCat.diskBoundary.{0} 0)).V :=
    (copowerEquiv _ _).isEmpty
  signVertices_isPushout.desc (TopCat.ofHom (ContinuousMap.const _ 0))
    (Sigma.desc fun s => TopCat.ofHom (ContinuousMap.const _ (signOf s)))
    (TopCat.ext fun x => (IsEmpty.false (α := (copower (G := C2) (C2 ⧸ (⊥ : Subgroup C2))
      (TopCat.diskBoundary.{0} 0)).V) x).elim)

/-- The map of the vertices to `ℝ` at `0`. -/
theorem signVerticesToReal_zero : signVerticesToReal signZero = 0 :=
  ConcreteCategory.congr_hom (signVertices_isPushout.inl_desc _ _ _) _

/-- The map of the vertices to `ℝ` at the vertex over `s`. -/
theorem signVerticesToReal_end (s : C2 ⧸ (⊥ : Subgroup C2)) :
    signVerticesToReal (signEnd s) = signOf s :=
  (ConcreteCategory.congr_hom (signVertices_isPushout.inr_desc _ _ _) _).trans
    (Models.TranslationLine.sigmaDesc_apply (X := TopCat.disk.{0} 0) _ s
      (default : TopCat.disk.{0} 0))

/-- The map of the vertices to `ℝ` at the end `x` of the edge over `s`. -/
theorem signVerticesToReal_attach (s : C2 ⧸ (⊥ : Subgroup C2)) (x : TopCat.diskBoundary.{0} 1) :
    signVerticesToReal (signAttachFun s x) = signOf s * (x.down.1 0 + 1) / 2 := by
  unfold signAttachFun
  rcases Models.TranslationLine.bdry_cases x with h | h <;> rw [h]
  · rw [if_pos one_pos, signVerticesToReal_end]
    ring
  · rw [if_neg (by norm_num), signVerticesToReal_zero]
    ring

/-- The edges of `[-1, 1]` in `ℝ`: the point `x` of the edge over `s` goes to
`signOf s * (x + 1) / 2`. -/
noncomputable def signEdgesToReal :
    (copower (G := C2) (C2 ⧸ (⊥ : Subgroup C2)) (TopCat.disk.{0} 1)).V ⟶ TopCat.of ℝ :=
  Sigma.desc fun s => TopCat.ofHom ⟨fun x => signOf s * (Models.TranslationLine.coord x + 1) / 2,
    (continuous_const.mul (Models.TranslationLine.continuous_coord.add continuous_const)).div_const
      2⟩

/-- The map of the edges to `ℝ` at the end `x` of the edge over `s`. -/
theorem signEdgesToReal_boundary (s : C2 ⧸ (⊥ : Subgroup C2)) (x : TopCat.diskBoundary.{0} 1) :
    signEdgesToReal ((c2Cell (⊥, 1)).hom
      (Sigma.ι (fun _ : C2 ⧸ (⊥ : Subgroup C2) => TopCat.diskBoundary.{0} 1) s x)) =
      signOf s * (x.down.1 0 + 1) / 2 :=
  (congrArg signEdgesToReal (ConcreteCategory.congr_hom
    (Limits.Sigma.ι_map (fun _ => diskBoundaryInclusion.{0} 1) s) x)).trans
    (Models.TranslationLine.sigmaDesc_apply _ s _)

/-- The space `[-1, 1]` in `ℝ`: `0` goes to `0`, the vertex over `s` to `signOf s`. -/
noncomputable def signIntervalToReal : signInterval.V ⟶ TopCat.of ℝ :=
  signInterval_isPushout.desc signVerticesToReal signEdgesToReal
    (Sigma.hom_ext _ _ fun s => TopCat.ext fun x =>
      ((congrArg signVerticesToReal (Models.TranslationLine.sigmaDesc_apply _ s x)).trans
        (signVerticesToReal_attach s x)).trans (signEdgesToReal_boundary s x).symm)

/-- The vertex of `[-1, 1]` over `s`. -/
noncomputable def signIntervalEnd (s : C2 ⧸ (⊥ : Subgroup C2)) : signInterval.V :=
  (pushout.inl signAttach1 (c2Cell (⊥, 1))).hom (signEnd s)

/-- The map of `[-1, 1]` to `ℝ` at the vertex over `s`. -/
theorem signIntervalToReal_end (s : C2 ⧸ (⊥ : Subgroup C2)) :
    signIntervalToReal (signIntervalEnd s) = signOf s :=
  (ConcreteCategory.congr_hom (signInterval_isPushout.inl_desc _ _ _) _).trans
    (signVerticesToReal_end s)

/-- Separation from the one-point `G`-cell complex `exists_cellComplex_trivial_point`: the
generator of `C₂` moves the vertex `1` of `[-1, 1]`. -/
theorem signCellComplex_moves :
    TopCat.Hom.hom (signInterval.ρ (Multiplicative.ofAdd 1)) (signIntervalEnd 1) ≠
      signIntervalEnd 1 := fun h => by
  have e : TopCat.Hom.hom (signInterval.ρ (Multiplicative.ofAdd 1)) (signIntervalEnd 1) =
      signIntervalEnd ((Multiplicative.ofAdd (1 : ZMod 2) : C2) • (1 : C2 ⧸ (⊥ : Subgroup C2))) :=
    (hom_ρ_apply (pushout.inl signAttach1 (c2Cell (⊥, 1))) _ _).symm.trans
      (congrArg (fun y => (pushout.inl signAttach1 (c2Cell (⊥, 1))).hom y) (signEnd_ρ _ _))
  have h2 := congrArg signIntervalToReal (e.symm.trans h)
  rw [signIntervalToReal_end, signIntervalToReal_end] at h2
  have hne : ((Multiplicative.ofAdd (1 : ZMod 2) : C2) • (1 : C2 ⧸ (⊥ : Subgroup C2))) ≠
      QuotientGroup.mk 1 :=
    fun h3 => by
      have h4 := QuotientGroup.eq.1 h3
      rw [Subgroup.mem_bot] at h4
      exact absurd h4 (by decide)
  have h1 : (1 : C2 ⧸ (⊥ : Subgroup C2)) = QuotientGroup.mk 1 := rfl
  rw [signOf, signOf, if_neg hne, if_pos h1] at h2
  norm_num at h2

end Action.Sanity

namespace Action.Sanity

open Models.TranslationLine (line)

/-- `E ×_G * ≅ E/G`: the Borel construction on the one-point `G`-space (the monoidal unit) is the
classifying space, by the right unitor `E ⊗ 𝟙 ≅ E`. -/
noncomputable def balancedProductUnitIso {G : Type u} [Group G] (E : Action TopCat.{u} G) :
    balancedProduct E (𝟙_ (Action TopCat.{u} G)) ≅ orbitSpace.obj E :=
  orbitSpace.mapIso (ρ_ E)

/-- The Borel construction on a point is `EG/G = BG`, for a model `E`
of `EG`; here for every `G`-space `E`. -/
theorem nonempty_balancedProduct_unit_iso_orbitSpace {G : Type u} [Group G]
    (E : Action TopCat.{u} G) :
    Nonempty (balancedProduct E (𝟙_ (Action TopCat.{u} G)) ≅ orbitSpace.obj E) :=
  ⟨balancedProductUnitIso E⟩

/-- For the trivial group, the orbit space of `E` is the space of `E` itself. -/
noncomputable def orbitSpacePUnitHomeomorph (E : Action TopCat.{u} PUnit.{u + 1}) :
    orbitSpace.obj E ≃ₜ E.V where
  toFun := Quot.lift id fun x y ⟨g, h⟩ => by
    rw [← h, Subsingleton.elim g 1, ρ_one_apply]
  invFun := Quot.mk _
  left_inv := Quot.ind fun _ => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- For the trivial group nothing is identified in the orbit space. -/
theorem orbitSpace_punit_homeomorph (E : Action TopCat.{u} PUnit.{u + 1}) :
    Nonempty (orbitSpace.obj E ≃ₜ E.V) :=
  ⟨orbitSpacePUnitHomeomorph E⟩

/-- `BZ = S¹` through the Borel construction on a point: `ℝ ×_ℤ * ≅ ℝ/ℤ`. -/
theorem realLineEZ_balancedProduct_unit_homeomorph :
    Nonempty (balancedProduct line (𝟙_ (Action TopCat.{0} (Multiplicative ℤ))) ≃ₜ
      AddCircle (1 : ℝ)) :=
  ⟨(TopCat.homeoOfIso (balancedProductUnitIso line)).trans realLineEZ_orbitSpaceHomeomorph⟩

end Action.Sanity

namespace Action.Sanity.Topological

open Opposite SimplexCategory

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Level `n` of Riehl's `B(*, G, G)`: `* × Gⁿ × G`, `G` acting on the last factor on the right,
made a left action by `g · (*, h, k) := (*, h, k g⁻¹)`. -/
def inhomBarLevel (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    Action TopCat.{u} G where
  V := TopCat.of ((𝟙_ (Action TopCat.{u} G)).V × (Fin n → G) × G)
  ρ :=
    { toFun g := TopCat.ofHom ⟨fun p => (p.1, p.2.1, p.2.2 * g⁻¹),
        continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.prodMk
          ((continuous_mul_const g⁻¹).comp (continuous_snd.comp continuous_snd)))⟩
      map_one' := TopCat.ext fun p => Prod.ext rfl (Prod.ext rfl (by
        show p.2.2 * (1 : G)⁻¹ = p.2.2
        rw [inv_one, mul_one]))
      map_mul' g h := TopCat.ext fun p => Prod.ext rfl (Prod.ext rfl (by
        show p.2.2 * (g * h)⁻¹ = p.2.2 * h⁻¹ * g⁻¹
        rw [mul_inv_rev, mul_assoc])) }

/-- The shear `(g₀, …, gₙ) ↦ (g₁⁻¹ g₀, …, gₙ⁻¹ gₙ₋₁; g₀⁻¹)`, a homeomorphism of level `n`;
its inverse sends `(h₁, …, hₙ; k)` to `gⱼ = k⁻¹ h₁⁻¹ ⋯ hⱼ⁻¹`. -/
def shearHomeomorph (n : ℕ) :
    ((Fin (n + 1) → G) × (𝟙_ (Action TopCat.{u} G)).V) ≃ₜ
      ((𝟙_ (Action TopCat.{u} G)).V × (Fin n → G) × G) where
  toFun p := (p.2, fun i => (p.1 i.succ)⁻¹ * p.1 i.castSucc, (p.1 0)⁻¹)
  invFun q := (fun j => q.2.2⁻¹ * Fin.partialProd (fun i => (q.2.1 i)⁻¹) j, q.1)
  left_inv p := by
    have key : ∀ j : Fin (n + 1), Fin.partialProd
        (fun i : Fin n => ((p.1 i.succ)⁻¹ * p.1 i.castSucc)⁻¹) j = (p.1 0)⁻¹ * p.1 j := by
      intro j
      induction j using Fin.induction with
      | zero => rw [Fin.partialProd_zero, inv_mul_cancel]
      | succ i ih => rw [Fin.partialProd_succ, ih, mul_inv_rev, inv_inv, mul_assoc,
          mul_inv_cancel_left]
    refine Prod.ext (funext fun j => ?_) rfl
    show ((p.1 0)⁻¹)⁻¹ * Fin.partialProd _ j = p.1 j
    rw [key, inv_inv, mul_inv_cancel_left]
  right_inv q := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
    · show (q.2.2⁻¹ * Fin.partialProd (fun i => (q.2.1 i)⁻¹) i.succ)⁻¹ *
        (q.2.2⁻¹ * Fin.partialProd (fun i => (q.2.1 i)⁻¹) i.castSucc) = q.2.1 i
      rw [Fin.partialProd_succ, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
        inv_mul_cancel_left, inv_mul_cancel, mul_one]
    · show (q.2.2⁻¹ * Fin.partialProd (fun i => (q.2.1 i)⁻¹) 0)⁻¹ = q.2.2
      rw [Fin.partialProd_zero, mul_one, inv_inv]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hpp : ∀ j : Fin (n + 1), Continuous fun h : Fin n → G => Fin.partialProd h j := by
      intro j
      induction j using Fin.induction with
      | zero => exact (funext fun h => Fin.partialProd_zero h :
          (fun h : Fin n → G => Fin.partialProd h 0) = fun _ => 1) ▸ continuous_const
      | succ i ih => exact (funext fun h => (Fin.partialProd_succ h i).symm :
          (fun h : Fin n → G => Fin.partialProd h i.castSucc * h i) =
            fun h => Fin.partialProd h i.succ) ▸ ih.mul (continuous_apply i)
    exact (continuous_pi fun j => (continuous_snd.comp continuous_snd).inv.mul
      ((hpp j).comp ((continuous_pi fun i => (continuous_apply i).inv).comp
        (continuous_fst.comp continuous_snd)))).prodMk continuous_fst

/-- The shear at level `n`, an isomorphism of `G`-spaces from `Gⁿ⁺¹ × *` (diagonal action) to
`* × Gⁿ × G` (`g` acting by `k ↦ k g⁻¹` on the last factor). -/
def shearIso (n : SimplexCategoryᵒᵖ) :
    (homogeneousBar G (𝟙_ (Action TopCat.{u} G))).obj n ≅ inhomBarLevel G n.unop.len :=
  Action.mkIso (TopCat.isoOfHomeo (shearHomeomorph n.unop.len)) fun g => TopCat.ext fun p =>
    Prod.ext rfl (Prod.ext (funext fun i => by
      show (g * p.1 i.succ)⁻¹ * (g * p.1 i.castSucc) = (p.1 i.succ)⁻¹ * p.1 i.castSucc
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]) (mul_inv_rev g _))

/-- Riehl's `B(*, G, G)` (Definition 4.2.1 with `D = G`, weight `*`, `F = G`) as a simplicial
`G`-space, its structure maps carried over from `B(G, G, *)` by the shear. Its faces are Riehl's:
`d₀` applies `F` to the first arrow, inner faces compose adjacent arrows, the last face forgets the
last arrow (`inhomBar_face_zero`, `inhomBar_face_one`, `inhomBar_face_two`). -/
def inhomBar : SimplicialObject (Action TopCat.{u} G) where
  obj n := inhomBarLevel G n.unop.len
  map {m n} f := (shearIso m).inv ≫ (homogeneousBar G (𝟙_ (Action TopCat.{u} G))).map f ≫
    (shearIso n).hom
  map_id n := by rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The shear, an isomorphism of simplicial `G`-spaces `B(G, G, *) ≅ B(*, G, G)`. -/
def shearNatIso : homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ≅ inhomBar (G := G) :=
  NatIso.ofComponents shearIso fun _ => (Iso.hom_inv_id_assoc (shearIso _) _).symm

/-- Realization carries isomorphisms of simplicial `G`-spaces to isomorphisms of `G`-spaces. -/
noncomputable def realizationIso {S T : SimplicialObject (Action TopCat.{u} G)} (e : S ≅ T) :
    simplicialRealization S ≅ simplicialRealization T :=
  Action.mkIso (SimplicialObject.geometricRealization.mapIso
    (Functor.isoWhiskerRight e (Action.forget _ _))) fun g => by
    show SimplicialObject.geometricRealization.map _ ≫ SimplicialObject.geometricRealization.map _ =
      SimplicialObject.geometricRealization.map _ ≫ SimplicialObject.geometricRealization.map _
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    exact NatTrans.ext (funext fun n => (e.hom.app n).comm g)

/-- Dictionary: `barEG G = |B(G, G, *)|` is isomorphic, as a `G`-space, to the realization of
Riehl's `B(*, G, G)`, `[n] ↦ * × Gⁿ × G`, the right action on the last factor made left. -/
noncomputable def barEGIsoInhomBar : barEG G ≅ simplicialRealization (inhomBar (G := G)) :=
  realizationIso shearNatIso

/-- Dictionary row: `barEG G` and Riehl's `|B(*, G, G)|` are isomorphic `G`-spaces. -/
theorem nonempty_barEG_iso_inhomBar :
    Nonempty (barEG G ≅ simplicialRealization (inhomBar (G := G))) :=
  ⟨barEGIsoInhomBar⟩

/-- The structure maps of `inhomBar`, read through the shear. -/
lemma inhomBar_map_apply {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (q : (𝟙_ (Action TopCat.{u} G)).V × (Fin m.unop.len → G) × G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map f).hom q =
      shearHomeomorph n.unop.len (((shearHomeomorph m.unop.len).symm q).1 ∘ f.unop.toOrderHom,
        q.1) :=
  rfl

/-- Riehl's face `d₀` of `B(*, G, G)`: `(*, h₁, h₂, k) ↦ (*, h₂, h₁ k)`, `F = G` applied to the
first arrow. -/
theorem inhomBar_face_zero (u : (𝟙_ (Action TopCat.{u} G)).V) (h₁ h₂ k : G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map (SimplexCategory.δ (0 : Fin 3)).op).hom
      (u, ![h₁, h₂], k) = (u, ![h₂], h₁ * k) := by
  have h21 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
  rw [inhomBar_map_apply]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  · fin_cases i
    simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
      List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
      Fin.succAboveOrderEmb_apply, Fin.zero_succAbove, Fin.val_succ, Fin.val_eq_zero, zero_add,
      List.take_succ_cons, List.take_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev,
      inv_inv, Fin.val_castSucc, List.take_zero, mul_mul_inv_mul_cancel, mul_inv_cancel_right,
      Fin.coe_ofNat_eq_mod, Nat.one_mod, Fin.zero_eta]
  · simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
      List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
      Fin.succAboveOrderEmb_apply, Fin.zero_succAbove, Fin.val_succ, Fin.val_eq_zero, zero_add,
      List.take_succ_cons, List.take_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev,
      inv_inv, Fin.val_castSucc, List.take_zero, mul_mul_inv_mul_cancel, mul_inv_cancel_right,
      Fin.coe_ofNat_eq_mod, Nat.one_mod]

/-- Riehl's inner face `d₁` of `B(*, G, G)`: `(*, h₁, h₂, k) ↦ (*, h₂ h₁, k)`, the composite
arrow. -/
theorem inhomBar_face_one (u : (𝟙_ (Action TopCat.{u} G)).V) (h₁ h₂ k : G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map (SimplexCategory.δ (1 : Fin 3)).op).hom
      (u, ![h₁, h₂], k) = (u, ![h₂ * h₁], k) := by
  have h21 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
  rw [inhomBar_map_apply]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  · fin_cases i
    simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
      List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
      Fin.succAboveOrderEmb_apply, Fin.one_succAbove_succ, Fin.val_succ, Fin.val_eq_zero, zero_add,
      List.take_succ_cons, List.take_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev,
      inv_inv, mul_mul_inv_mul_cancel, ne_eq, one_ne_zero, not_false_eq_true,
      Fin.succAbove_ne_zero_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.take_zero, Fin.zero_eta,
      Fin.castSucc_zero]
  · simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
      List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
      Fin.succAboveOrderEmb_apply, Fin.one_succAbove_succ, Fin.val_succ, Fin.val_eq_zero, zero_add,
      List.take_succ_cons, List.take_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev,
      inv_inv, mul_mul_inv_mul_cancel, ne_eq, one_ne_zero, not_false_eq_true,
      Fin.succAbove_ne_zero_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.take_zero]

/-- Riehl's last face `d₂` of `B(*, G, G)`: `(*, h₁, h₂, k) ↦ (*, h₁, k)`, `h₂` absorbed by `*`. -/
theorem inhomBar_face_two (u : (𝟙_ (Action TopCat.{u} G)).V) (h₁ h₂ k : G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map (SimplexCategory.δ (2 : Fin 3)).op).hom
      (u, ![h₁, h₂], k) = (u, ![h₁], k) := by
  have h21 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
  rw [inhomBar_map_apply]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  · fin_cases i
    simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
      List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
      Fin.succAboveOrderEmb_apply, mul_inv_rev, inv_inv, mul_mul_inv_mul_cancel, ne_eq,
      Fin.reduceEq, not_false_eq_true, Fin.succAbove_ne_zero_zero, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, List.take_zero, List.prod_nil, mul_one, Fin.zero_eta, h21, Nat.one_mod,
      List.take_succ_cons, List.prod_cons, Fin.castSucc_zero]
  · simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
      List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
      Fin.succAboveOrderEmb_apply, mul_inv_rev, inv_inv, mul_mul_inv_mul_cancel, ne_eq,
      Fin.reduceEq, not_false_eq_true, Fin.succAbove_ne_zero_zero, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, List.take_zero, List.prod_nil, mul_one]

/-- Edge of the dictionary, level 1: Riehl's face `d₀` sends `(*, h, k)` to `(*, h k)`. -/
theorem inhomBar_face_zero_level_one (u : (𝟙_ (Action TopCat.{u} G)).V) (h k : G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map (SimplexCategory.δ (0 : Fin 2)).op).hom
      (u, ![h], k) = (u, ![], h * k) := by
  rw [inhomBar_map_apply]
  refine Prod.ext rfl (Prod.ext (funext fun i => i.elim0) ?_)
  simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
    Fin.val_eq_zero, List.ofFn_zero, List.take_nil, List.prod_nil, mul_one, zero_add,
    List.ofFn_succ, Fin.cast_eq_self, Homeomorph.homeomorph_mk_coe_symm, Equiv.symm_mk,
    Equiv.coe_fn_mk,
    Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
    Fin.succAboveOrderEmb_apply, Fin.zero_succAbove, Fin.val_succ, List.take_succ_cons,
    List.prod_cons, mul_inv_rev, inv_inv, mul_mul_inv_mul_cancel, mul_inv_cancel,
    Fin.succ_zero_eq_one, Fin.coe_ofNat_eq_mod, Nat.mod_succ]

/-- Edge of the dictionary, level 1: Riehl's last face `d₁` sends `(*, h, k)` to `(*, k)`. -/
theorem inhomBar_face_one_level_one (u : (𝟙_ (Action TopCat.{u} G)).V) (h k : G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map (SimplexCategory.δ (1 : Fin 2)).op).hom
      (u, ![h], k) = (u, ![], k) := by
  rw [inhomBar_map_apply]
  refine Prod.ext rfl (Prod.ext (funext fun i => i.elim0) ?_)
  simp only [tensorUnit_V, Nat.reduceAdd, shearHomeomorph, Fin.isValue, Fin.partialProd,
    Fin.val_eq_zero, List.ofFn_zero, List.take_nil, List.prod_nil, mul_one, zero_add,
    List.ofFn_succ, Fin.cast_eq_self, Homeomorph.homeomorph_mk_coe_symm, Equiv.symm_mk,
    Equiv.coe_fn_mk,
    Matrix.cons_val_fin_one, δ, mkHom, Quiver.Hom.unop_op, Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Homeomorph.homeomorph_mk_coe, Function.comp_apply,
    Fin.succAboveOrderEmb_apply, Fin.one_succAbove_succ, Fin.val_succ, List.take_succ_cons,
    List.prod_cons, mul_inv_rev, inv_inv, mul_mul_inv_mul_cancel, ne_eq, one_ne_zero,
    not_false_eq_true, Fin.succAbove_ne_zero_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    List.take_zero]

/-- Equivariant maps out of isomorphic `G`-spaces: `Top^G(E, X) ≃ₜ Top^G(E', X)` for `E ≅ E'`,
by precomposition with the inverse. -/
def equivariantMapsHomeomorphOfIso {E E' : Action TopCat.{u} G} (e : E ≅ E')
    (X : Action TopCat.{u} G) : equivariantMaps E X ≃ₜ equivariantMaps E' X where
  toFun f := ⟨f.1.comp (TopCat.Hom.hom e.inv.hom), fun g => ContinuousMap.ext fun x =>
    (congrArg f.1 (ConcreteCategory.congr_hom (e.inv.comm g) x)).trans
      (ContinuousMap.congr_fun (f.2 g) _)⟩
  invFun f := ⟨f.1.comp (TopCat.Hom.hom e.hom.hom), fun g => ContinuousMap.ext fun x =>
    (congrArg f.1 (ConcreteCategory.congr_hom (e.hom.comm g) x)).trans
      (ContinuousMap.congr_fun (f.2 g) _)⟩
  left_inv f := Subtype.ext (ContinuousMap.ext fun x =>
    congrArg f.1 (ConcreteCategory.congr_hom (congrArg Action.Hom.hom e.hom_inv_id) x))
  right_inv f := Subtype.ext (ContinuousMap.ext fun x =>
    congrArg f.1 (ConcreteCategory.congr_hom (congrArg Action.Hom.hom e.inv_hom_id) x))
  continuous_toFun := ((ContinuousMap.continuous_precomp _).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ContinuousMap.continuous_precomp _).comp
    continuous_subtype_val).subtype_mk _

/-- Riehl's third form: `X^{hG} = Top^G(|B(G, G, *)|, X)` is `Top^G(|B(*, G, G)|, X)`. -/
theorem nonempty_barHomotopyFixedPoints_homeomorph_inhomBar (X : Action TopCat.{u} G) :
    Nonempty (barHomotopyFixedPoints G X ≃ₜ equivariantMaps (simplicialRealization (inhomBar (G := G))) X) :=
  ⟨equivariantMapsHomeomorphOfIso barEGIsoInhomBar X⟩

end Action.Sanity.Topological

namespace Action.Sanity

variable {G : Type u} [Group G]

/-- The factor swap `E ×_G X ≅ X ×_G E` of balanced products, induced on orbit spaces by the
braiding `β_ E X` of `Action TopCat G`. Lurie (Elliptic cohomology III, §1.1, p. 5) and
Schommer-Pries (§13, p. 28) print the Borel construction with the factors in the other order,
`(X × EG)/G`; this isomorphism identifies the two quotients.
See more: Lurie, Elliptic cohomology III, §1.1, unnumbered (p. 5, prose).
Catalogue: ht-def-borel-construction-homotopy-quotient. -/
noncomputable def balancedProduct_swap (E X : Action TopCat.{u} G) :
    balancedProduct E X ≅ balancedProduct X E :=
  orbitSpace.mapIso (β_ E X)

/-- The factor swap sends the class of `(e, x)` in `E ×_G X` to the class of `(x, e)` in
`X ×_G E`: it is the braiding on representatives, not merely some isomorphism of the quotients.
Catalogue: ht-def-borel-construction-homotopy-quotient. -/
theorem balancedProduct_swap_hom_mk (E X : Action TopCat.{u} G) (e : E.V) (x : X.V) :
    (balancedProduct_swap E X).hom (Quot.mk _ (e, x) : balancedProduct E X) =
      (Quot.mk _ (x, e) : balancedProduct X E) :=
  rfl

/-- Lurie's `(X × EG)/G` and the library's `(EG × X)/G` are homeomorphic: for every pair of
`G`-spaces the balanced products in the two factor orders are homeomorphic.
Catalogue: ht-def-borel-construction-homotopy-quotient. -/
theorem nonempty_balancedProduct_swap_homeomorph (E X : Action TopCat.{u} G) :
    Nonempty (balancedProduct E X ≃ₜ balancedProduct X E) :=
  ⟨TopCat.homeoOfIso (balancedProduct_swap E X)⟩

end Action.Sanity

namespace Action.Sanity.Topological

open Opposite SimplexCategory

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The structure maps of `inhomBar` on a sheared point: `f` acts on `shear (p, u)` as
`shear (p ∘ f, u)`, `f` acting on the homogeneous coordinates by precomposition. -/
theorem inhomBar_map_shear {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (p : Fin (m.unop.len + 1) → G) (u : (𝟙_ (Action TopCat.{u} G)).V) :
    TopCat.Hom.hom ((inhomBar (G := G)).map f).hom (shearHomeomorph m.unop.len (p, u)) =
      shearHomeomorph n.unop.len (p ∘ f.unop.toOrderHom, u) := by
  rw [inhomBar_map_apply, Homeomorph.symm_apply_apply]
  rfl

/-- The face deleting `g₀` shifts the arrows: the arrow `k` of the face is the arrow `k + 1` of
the point. -/
theorem shear_face_zero (n : ℕ) (p : Fin (n + 2) → G) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (k : Fin n) :
    (shearHomeomorph n (p ∘ Fin.succAbove 0, u)).2.1 k =
      (shearHomeomorph (n + 1) (p, u)).2.1 k.succ := by
  show (p (Fin.succAbove 0 k.succ))⁻¹ * p (Fin.succAbove 0 k.castSucc) =
    (p k.succ.succ)⁻¹ * p k.succ.castSucc
  rw [Fin.zero_succAbove, Fin.zero_succAbove, Fin.succ_castSucc]

/-- The face deleting `gₙ₊₁` drops the last arrow and keeps the other arrows and the last slot. -/
theorem shear_face_last (n : ℕ) (p : Fin (n + 2) → G) (u : (𝟙_ (Action TopCat.{u} G)).V) :
    shearHomeomorph n (p ∘ (Fin.last (n + 1)).succAbove, u) =
      ((shearHomeomorph (n + 1) (p, u)).1,
        fun k => (shearHomeomorph (n + 1) (p, u)).2.1 k.castSucc,
        (shearHomeomorph (n + 1) (p, u)).2.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
  · show (p ((Fin.last (n + 1)).succAbove k.succ))⁻¹ *
        p ((Fin.last (n + 1)).succAbove k.castSucc) =
      (p k.castSucc.succ)⁻¹ * p k.castSucc.castSucc
    rw [Fin.succAbove_last, Fin.succ_castSucc]
  · show (p ((Fin.last (n + 1)).succAbove 0))⁻¹ = (p 0)⁻¹
    rw [Fin.succAbove_last, Fin.castSucc_zero]

/-- An inner face, away from the composed pair: the arrow `i ≠ k` of the face deleting `gₖ₊₁` is
an arrow of the point, reindexed by `Fin.succAbove`. -/
theorem shear_inner_off (n : ℕ) (p : Fin (n + 2) → G) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (k i : Fin n) (hi : i ≠ k) :
    (shearHomeomorph n (p ∘ k.succ.castSucc.succAbove, u)).2.1 i =
      (shearHomeomorph (n + 1) (p, u)).2.1 (k.succ.succAbove i) := by
  show (p (k.succ.castSucc.succAbove i.succ))⁻¹ * p (k.succ.castSucc.succAbove i.castSucc) =
    (p (k.succ.succAbove i).succ)⁻¹ * p (k.succ.succAbove i).castSucc
  rcases lt_or_gt_of_ne hi with h | h
  · have h1 : i.castSucc < k.succ := Fin.castSucc_lt_succ_iff.mpr h.le
    have h2 : i.succ.castSucc < k.succ.castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h)
    have h3 : i.castSucc.castSucc < k.succ.castSucc :=
      Fin.castSucc_lt_castSucc_iff.mpr h1
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succ_castSucc]
  · have h1 : k.succ ≤ i.castSucc := by
      rw [Fin.le_def]; exact h
    have h2 : k.succ.castSucc ≤ i.succ.castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr h.le)
    have h3 : k.succ.castSucc ≤ i.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr h1
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2,
      Fin.succAbove_of_le_castSucc _ _ h3, Fin.succ_castSucc]

/-- An inner face keeps the last slot `g₀⁻¹`. -/
theorem shear_inner_end (n : ℕ) (p : Fin (n + 2) → G) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (k : Fin n) :
    (shearHomeomorph n (p ∘ k.succ.castSucc.succAbove, u)).2.2 =
      (shearHomeomorph (n + 1) (p, u)).2.2 := by
  show (p (k.succ.castSucc.succAbove 0))⁻¹ = (p 0)⁻¹
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr
    (Fin.succ_pos k)), Fin.castSucc_zero]

/-- A degeneracy, repeating `gᵢ`, inserts the identity arrow at place `i` and keeps the last
slot. -/
theorem shear_degeneracy (n : ℕ) (p : Fin (n + 1) → G) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (i : Fin (n + 1)) :
    shearHomeomorph (n + 1) (p ∘ i.predAbove, u) =
      ((shearHomeomorph n (p, u)).1, Fin.insertNth i 1 (shearHomeomorph n (p, u)).2.1,
        (shearHomeomorph n (p, u)).2.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) ?_)
  · show (p (i.predAbove j.succ))⁻¹ * p (i.predAbove j.castSucc) =
      Fin.insertNth (α := fun _ => G) i 1 (fun m : Fin n => (p m.succ)⁻¹ * p m.castSucc) j
    induction j using Fin.succAboveCases i with
    | x =>
      rw [Fin.insertNth_apply_same, Fin.predAbove_succ_of_le _ _ le_rfl,
        Fin.predAbove_castSucc_of_le _ _ le_rfl, inv_mul_cancel]
    | p m =>
      rw [Fin.insertNth_apply_succAbove]
      rcases lt_or_ge m.castSucc i with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succ_castSucc,
          Fin.predAbove_castSucc_of_le _ _ (Fin.castSucc_lt_iff_succ_le.mp h),
          Fin.predAbove_castSucc_of_le _ _ h.le]
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_succ_of_le _ _
          (h.trans (Fin.castSucc_lt_succ : m.castSucc < m.succ).le), ← Fin.succ_castSucc,
          Fin.predAbove_succ_of_le _ _ h]
  · show (p (i.predAbove (Fin.castSucc 0)))⁻¹ = (p 0)⁻¹
    rw [Fin.predAbove_castSucc_of_le _ _ (Fin.zero_le i)]

/-- An inner face composes adjacent arrows: deleting `gₖ₊₁` from `(g₀, …, gₙ₊₁)` gives, at place
`k`, the product of the sheared arrows `k + 1` and `k` of the point, at every level.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem shear_inner (n : ℕ) (p : Fin (n + 2) → G) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (k : Fin n) :
    (shearHomeomorph n (p ∘ k.succ.castSucc.succAbove, u)).2.1 k =
      (shearHomeomorph (n + 1) (p, u)).2.1 k.succ *
        (shearHomeomorph (n + 1) (p, u)).2.1 k.castSucc := by
  show (p (k.succ.castSucc.succAbove k.succ))⁻¹ * p (k.succ.castSucc.succAbove k.castSucc) =
    ((p k.succ.succ)⁻¹ * p k.succ.castSucc) * ((p k.castSucc.succ)⁻¹ * p k.castSucc.castSucc)
  rw [Fin.succAbove_castSucc_self, Fin.succAbove_of_castSucc_lt _ _
    (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_succ : k.castSucc < k.succ)),
    Fin.succ_castSucc, mul_assoc, mul_inv_cancel_left]

/-- The last slot abuts the first arrow: deleting `g₀` sends the slot to `g₁⁻¹`, the first
sheared arrow `g₁⁻¹ g₀` times the slot `g₀⁻¹`, at every level.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem shear_end (n : ℕ) (p : Fin (n + 2) → G) (u : (𝟙_ (Action TopCat.{u} G)).V) :
    (shearHomeomorph n (p ∘ Fin.succAbove 0, u)).2.2 =
      (shearHomeomorph (n + 1) (p, u)).2.1 0 * (shearHomeomorph (n + 1) (p, u)).2.2 := by
  show (p (Fin.succAbove 0 0))⁻¹ =
    ((p (0 : Fin (n + 1)).succ)⁻¹ * p (0 : Fin (n + 1)).castSucc) * (p 0)⁻¹
  rw [Fin.zero_succAbove, Fin.castSucc_zero, mul_inv_cancel_right]

/-- Riehl's face `d₀` of `B(*, G, G)` at every level: `(*, h₁, …, hₙ₊₁, k)` goes to
`(*, h₂, …, hₙ₊₁, h₁ k)`, `F = G` applied to the first arrow.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem inhomBar_face_zero_succ (n : ℕ) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (h : Fin (n + 1) → G) (c : G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map (SimplexCategory.δ (0 : Fin (n + 2))).op).hom
      (u, h, c) = (u, fun i => h i.succ, h 0 * c) := by
  obtain ⟨⟨q, v⟩, hp⟩ := (shearHomeomorph (G := G) (n + 1)).surjective (u, h, c)
  have hu : u = v := (congrArg Prod.fst hp).symm
  have hh : h = fun i => (q i.succ)⁻¹ * q i.castSucc := (congrArg (fun x => x.2.1) hp).symm
  have hc : c = (q 0)⁻¹ := (congrArg (fun x => x.2.2) hp).symm
  subst hu hh hc
  refine (inhomBar_map_shear (SimplexCategory.δ (0 : Fin (n + 2))).op q u).trans ?_
  exact Prod.ext rfl (Prod.ext (funext fun k => shear_face_zero n q u k) (shear_end n q u))

/-- Riehl's last face of `B(*, G, G)` at every level: `(*, h₁, …, hₙ₊₁, k)` goes to
`(*, h₁, …, hₙ, k)`, the last arrow absorbed by the weight `*`.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem inhomBar_face_last_succ (n : ℕ) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (h : Fin (n + 1) → G) (c : G) :
    TopCat.Hom.hom
      ((inhomBar (G := G)).map (SimplexCategory.δ (Fin.last (n + 1))).op).hom (u, h, c) =
      (u, fun i => h i.castSucc, c) := by
  obtain ⟨⟨q, v⟩, hp⟩ := (shearHomeomorph (G := G) (n + 1)).surjective (u, h, c)
  have hu : u = v := (congrArg Prod.fst hp).symm
  have hh : h = fun i => (q i.succ)⁻¹ * q i.castSucc := (congrArg (fun x => x.2.1) hp).symm
  have hc : c = (q 0)⁻¹ := (congrArg (fun x => x.2.2) hp).symm
  subst hu hh hc
  refine (inhomBar_map_shear (SimplexCategory.δ (Fin.last (n + 1))).op q u).trans ?_
  exact shear_face_last n q u

/-- Riehl's inner face `dₖ₊₁` of `B(*, G, G)` at every level: the arrows `hₖ₊₁`, `hₖ₊₂` (places
`k`, `k + 1`) are composed to `hₖ₊₂ hₖ₊₁`, the other arrows and the last slot are kept.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem inhomBar_face_inner (n : ℕ) (k : Fin n) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (h : Fin (n + 1) → G) (c : G) :
    TopCat.Hom.hom
      ((inhomBar (G := G)).map (SimplexCategory.δ k.succ.castSucc).op).hom (u, h, c) =
      (u, fun i => if i = k then h k.succ * h k.castSucc else h (k.succ.succAbove i), c) := by
  obtain ⟨⟨q, v⟩, hp⟩ := (shearHomeomorph (G := G) (n + 1)).surjective (u, h, c)
  have hu : u = v := (congrArg Prod.fst hp).symm
  have hh : h = fun i => (q i.succ)⁻¹ * q i.castSucc := (congrArg (fun x => x.2.1) hp).symm
  have hc : c = (q 0)⁻¹ := (congrArg (fun x => x.2.2) hp).symm
  subst hu hh hc
  refine (inhomBar_map_shear (SimplexCategory.δ k.succ.castSucc).op q u).trans ?_
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (shear_inner_end n q u k))
  by_cases hi : i = k
  · subst hi
    exact (shear_inner n q u i).trans (if_pos rfl).symm
  · exact (shear_inner_off n q u k i hi).trans (if_neg hi).symm

/-- Riehl's degeneracy `sᵢ` of `B(*, G, G)` at every level: an identity arrow is inserted at
place `i`, the last slot kept.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem inhomBar_degeneracy (n : ℕ) (i : Fin (n + 1)) (u : (𝟙_ (Action TopCat.{u} G)).V)
    (h : Fin n → G) (c : G) :
    TopCat.Hom.hom ((inhomBar (G := G)).map (SimplexCategory.σ i).op).hom (u, h, c) =
      (u, Fin.insertNth i 1 h, c) := by
  obtain ⟨⟨q, v⟩, hp⟩ := (shearHomeomorph (G := G) n).surjective (u, h, c)
  have hu : u = v := (congrArg Prod.fst hp).symm
  have hh : h = fun i => (q i.succ)⁻¹ * q i.castSucc := (congrArg (fun x => x.2.1) hp).symm
  have hc : c = (q 0)⁻¹ := (congrArg (fun x => x.2.2) hp).symm
  subst hu hh hc
  refine (inhomBar_map_shear (SimplexCategory.σ i).op q u).trans ?_
  exact shear_degeneracy n q u i

end Action.Sanity.Topological

namespace Action.Sanity.Copower

universe w' v' u'

open CategoryTheory Limits

variable {M : Type u'} [Category.{v'} M] {H : Type w'} [Monoid H]

section CopowerMap

variable (S : Type w') [MulAction H S]

/-- The element `g` sends the copy of `X` indexed by `s` to the copy indexed by `g • s`, through
the identity of `X`. -/
theorem ι_copower_ρ (X : M) [HasCoproduct fun _ : S => X] (g : H) (s : S) :
    Sigma.ι (fun _ : S => X) s ≫ (copower (G := H) S X).ρ g = Sigma.ι (fun _ : S => X) (g • s) :=
  Sigma.ι_desc _ s

/-- On the copy indexed by `s`, the map `S ⊗ f` is `f` into the copy indexed by `s`. -/
theorem ι_copowerMap_hom {X Y : M} (f : X ⟶ Y) [HasCoproduct fun _ : S => X]
    [HasCoproduct fun _ : S => Y] (s : S) :
    Sigma.ι (fun _ : S => X) s ≫ (copowerMap (G := H) S f).hom =
      f ≫ Sigma.ι (fun _ : S => Y) s :=
  ι_colimMap _ _

/-- The copower map of an identity is the identity. -/
theorem copowerMap_id (X : M) [HasCoproduct fun _ : S => X] :
    copowerMap (G := H) S (𝟙 X) = 𝟙 (copower S X) := by
  refine Action.Hom.ext (Sigma.hom_ext _ _ fun s => ?_)
  change Sigma.ι (fun _ : S => X) s ≫ Limits.Sigma.map (fun _ => 𝟙 X) =
    Sigma.ι (fun _ : S => X) s ≫ 𝟙 _
  simp

/-- The copower map of a composite is the composite of the copower maps. -/
theorem copowerMap_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) [HasCoproduct fun _ : S => X]
    [HasCoproduct fun _ : S => Y] [HasCoproduct fun _ : S => Z] :
    copowerMap (G := H) S (f ≫ g) = copowerMap S f ≫ copowerMap S g := by
  refine Action.Hom.ext (Sigma.hom_ext _ _ fun s => ?_)
  change Sigma.ι (fun _ : S => X) s ≫ Limits.Sigma.map (fun _ => f ≫ g) =
    Sigma.ι (fun _ : S => X) s ≫ Limits.Sigma.map (fun _ => f) ≫ Limits.Sigma.map (fun _ => g)
  simp

end CopowerMap

section Naturality

variable {S T : Type w'} [MulAction H S] [MulAction H T]

/-- The map `S ⊗ X ⟶ T ⊗ X` induced by an equivariant map `φ : S → T`, sending the copy indexed
by `s` to the copy indexed by `φ s`. -/
noncomputable def copowerSetMap (φ : S →[H] T) (X : M) [HasCoproduct fun _ : S => X]
    [HasCoproduct fun _ : T => X] : copower (G := H) S X ⟶ copower T X where
  hom := Sigma.desc fun s => Sigma.ι (fun _ : T => X) (φ s)
  comm g := Sigma.hom_ext _ _ fun s => by
    change Sigma.ι (fun _ : S => X) s ≫ Sigma.desc (fun t => Sigma.ι (fun _ : S => X) (g • t)) ≫
        Sigma.desc (fun s => Sigma.ι (fun _ : T => X) (φ s)) =
      Sigma.ι (fun _ : S => X) s ≫ Sigma.desc (fun s => Sigma.ι (fun _ : T => X) (φ s)) ≫
        Sigma.desc (fun t => Sigma.ι (fun _ : T => X) (g • t))
    simp

/-- The copower maps are natural in the `H`-set: they commute with the maps induced by an
equivariant map of `H`-sets. -/
theorem copowerSetMap_comp_copowerMap (φ : S →[H] T) {X Y : M} (f : X ⟶ Y)
    [HasCoproduct fun _ : S => X] [HasCoproduct fun _ : T => X] [HasCoproduct fun _ : S => Y]
    [HasCoproduct fun _ : T => Y] :
    copowerSetMap φ X ≫ copowerMap T f = copowerMap S f ≫ copowerSetMap φ Y := by
  refine Action.Hom.ext (Sigma.hom_ext _ _ fun s => ?_)
  change Sigma.ι (fun _ : S => X) s ≫ Sigma.desc (fun s => Sigma.ι (fun _ : T => X) (φ s)) ≫
      Limits.Sigma.map (fun _ => f) =
    Sigma.ι (fun _ : S => X) s ≫ Limits.Sigma.map (fun _ => f) ≫
      Sigma.desc (fun s => Sigma.ι (fun _ : T => Y) (φ s))
  simp

end Naturality

section Free

/-- The free `BG`-diagram on `X` is free: maps of `BG`-diagrams from `F(X)` to a `BG`-diagram
`A` correspond to maps from `X` to the underlying object of `A`, by restriction to the copy of
`X` indexed by `1`. -/
theorem bijective_ι_one_comp_hom (X : M) [HasCoproduct fun _ : H => X] (A : Action M H) :
    Function.Bijective fun φ : free H X ⟶ A => Sigma.ι (fun _ : H => X) 1 ≫ φ.hom := by
  have key : ∀ (φ : free H X ⟶ A) (g : H),
      Sigma.ι (fun _ : H => X) g ≫ φ.hom = (Sigma.ι (fun _ : H => X) 1 ≫ φ.hom) ≫ A.ρ g := by
    intro φ g
    have h1 : Sigma.ι (fun _ : H => X) 1 ≫ (free H X).ρ g = Sigma.ι (fun _ : H => X) g :=
      (ι_copower_ρ H X g 1).trans (by rw [smul_eq_mul, mul_one])
    calc Sigma.ι (fun _ : H => X) g ≫ φ.hom
        = (Sigma.ι (fun _ : H => X) 1 ≫ (free H X).ρ g) ≫ φ.hom :=
          congrArg (· ≫ φ.hom) h1.symm
      _ = Sigma.ι (fun _ : H => X) 1 ≫ (free H X).ρ g ≫ φ.hom := Category.assoc _ _ _
      _ = Sigma.ι (fun _ : H => X) 1 ≫ φ.hom ≫ A.ρ g :=
          congrArg (Sigma.ι (fun _ : H => X) 1 ≫ ·) (φ.comm g)
      _ = (Sigma.ι (fun _ : H => X) 1 ≫ φ.hom) ≫ A.ρ g := (Category.assoc _ _ _).symm
  constructor
  · intro φ ψ h
    refine Action.Hom.ext (Sigma.hom_ext _ _ fun g => ?_)
    exact (key φ g).trans ((congrArg (· ≫ A.ρ g) h).trans (key ψ g).symm)
  · intro f
    refine ⟨⟨Sigma.desc fun g => f ≫ A.ρ g, fun g => Sigma.hom_ext _ _ fun h => ?_⟩, ?_⟩
    · change Sigma.ι (fun _ : H => X) h ≫ Sigma.desc (fun t => Sigma.ι (fun _ : H => X) (g • t)) ≫
          Sigma.desc (fun g => f ≫ A.ρ g) =
        Sigma.ι (fun _ : H => X) h ≫ Sigma.desc (fun g => f ≫ A.ρ g) ≫ A.ρ g
      simp [End.mul_def]
    · change Sigma.ι (fun _ : H => X) 1 ≫ Sigma.desc (fun g => f ≫ A.ρ g) = f
      simp [End.one_def]

end Free

end Action.Sanity.Copower

namespace Action.Sanity

/-! ### The free diagram on spaces: the action on the copies, maps out of it, and the copower map
among them -/

/-- In the free diagram `F(X)`, `g` sends the point `x` of the copy indexed by `h` to the point
`x` of the copy indexed by `g * h`. -/
theorem free_ρ_apply {H : Type} [Monoid H] (X : TopCat.{0}) (g h : H) (x : X) :
    TopCat.Hom.hom ((free H X).ρ g) (Sigma.ι (fun _ : H => X) h x) =
      Sigma.ι (fun _ : H => X) (g * h) x :=
  copower_ρ_apply X g h x

/-- A map of diagrams out of the free diagram `F(X)` is known from its restriction to the copy
indexed by `1`: on the copy indexed by `g` it is that restriction followed by the action of
`g`. -/
theorem free_hom_ι_apply {H : Type} [Monoid H] {X : TopCat.{0}} {A : Action TopCat.{0} H}
    (φ : free H X ⟶ A) (g : H) (x : X) :
    φ.hom (Sigma.ι (fun _ : H => X) g x) =
      TopCat.Hom.hom (A.ρ g) (φ.hom (Sigma.ι (fun _ : H => X) 1 x)) :=
  (congrArg (fun p => φ.hom p) ((free_ρ_apply X g 1 x).trans
    (congrArg (fun k => Sigma.ι (fun _ : H => X) k x) (mul_one g)))).symm.trans
    (hom_ρ_apply φ g (Sigma.ι (fun _ : H => X) 1 x))

/-- The copower map `F(f) : F(X) ⟶ F(Y)` between free diagrams is the only map of diagrams that
restricts to `f` from the copy of `X` indexed by `1` to the copy of `Y` indexed by `1`. -/
theorem eq_copowerMap_of_ι_one {H : Type} [Monoid H] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (φ : free H X ⟶ free H Y)
    (h : Sigma.ι (fun _ : H => X) 1 ≫ φ.hom = f ≫ Sigma.ι (fun _ : H => Y) 1) :
    φ = copowerMap H f :=
  (Copower.bijective_ι_one_comp_hom X (free H Y)).1
    (h.trans (Copower.ι_copowerMap_hom H f 1).symm)

end Action.Sanity

namespace Action.Sanity.Topological

/-! ### Homotopy orbits: augmentation to the orbits, the trivial group, and `BG` -/

open Opposite SimplexCategory Simplicial

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The projection `Gⁿ⁺¹ × X ⟶ X` of a level of `B(G, G, X)`, a map of `G`-spaces. -/
def barProj (X : Action TopCat.{u} G) (n : SimplexCategoryᵒᵖ) :
    (homogeneousBar G X).obj n ⟶ X where
  hom := TopCat.ofHom ⟨fun p => p.2, continuous_snd⟩
  comm _ := rfl

/-- The diagram `(m, n) ↦ Bₘ(*, G, X) × Δⁿ` whose coend is `X_{hG}`. -/
noncomputable abbrev orbitsDiagram (X : Action TopCat.{u} G) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} :=
  (realizationBifunctor (𝟭 SimplexCategory)).obj (homogeneousBar G X ⋙ orbitSpace)

/-- The augmentation `X_{hG} ⟶ X/G`: the point of the realization given by a class
`[(g₀, …, gₙ; x)]` and a point of the `n`-simplex goes to the orbit of `x`. -/
noncomputable def orbitsAugmentation (X : Action TopCat.{u} G) :
    homotopyOrbits G X ⟶ orbitSpace.obj X :=
  coend.desc (F := orbitsDiagram X)
    (fun n => TopCat.ofHom ⟨fun p => orbitSpace.map (barProj X (op n)) p.1,
      (TopCat.Hom.hom (orbitSpace.map (barProj X (op n)))).continuous.comp continuous_fst⟩)
    (fun i j g => by
      ext p
      obtain ⟨q, u⟩ := p
      induction q using Quot.ind
      rfl)

/-- The class `[(1; x)]` in `B₀(*, G, X) = (G × X)/G`, continuous in `x`. -/
def orbitsVertexClass (X : Action TopCat.{u} G) :
    X.V ⟶ orbitSpace.obj ((homogeneousBar G X).obj (op ⦋0⦌)) :=
  TopCat.ofHom ⟨fun x => Quot.mk _ ((fun _ => 1, x) : (Fin (0 + 1) → G) × X.V),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

/-- The point `([(1; x)], *)` of `B₀(*, G, X) × Δ⁰`. -/
noncomputable def orbitsVertexPt (X : Action TopCat.{u} G) (x : X.V) :
    (((orbitsDiagram X).obj (op ⦋0⦌)).obj ⦋0⦌ : TopCat.{u}) :=
  (orbitsVertexClass X x, (default : toTop.{u}.obj ⦋0⦌))

/-- The vertex `[(1; x)]` of `X_{hG}` over a point `x` of `X`, continuous in `x`. -/
noncomputable def orbitsVertex (X : Action TopCat.{u} G) : X.V ⟶ homotopyOrbits G X :=
  TopCat.ofHom ⟨orbitsVertexPt X,
      ((TopCat.Hom.hom (orbitsVertexClass X)).continuous).prodMk continuous_const⟩ ≫
    coend.ι (orbitsDiagram X) ⦋0⦌

/-- The augmentation sends the vertex over `x` to the orbit of `x`. -/
theorem orbitsAugmentation_vertex (X : Action TopCat.{u} G) (x : X.V) :
    orbitsAugmentation X (orbitsVertex X x) = Quot.mk _ x :=
  ConcreteCategory.congr_hom (coend.ι_desc _ _ ⦋0⦌) (orbitsVertexPt X x)

/-- The augmentation `X_{hG} ⟶ X/G` is onto. -/
theorem orbitsAugmentation_surjective (X : Action TopCat.{u} G) :
    Function.Surjective (orbitsAugmentation X) :=
  fun y => Quot.inductionOn y fun x => ⟨orbitsVertex X x, orbitsAugmentation_vertex X x⟩

/-- The homotopy orbits of the empty `G`-space are empty (`B(*, G, ∅)` has empty levels; with
`X` forgotten, `B(*, G, *) = BG` would have a point). -/
theorem isEmpty_homotopyOrbits (X : Action TopCat.{u} G) [IsEmpty X.V] :
    IsEmpty (homotopyOrbits G X) :=
  ⟨fun p => Quot.inductionOn (orbitsAugmentation X p) fun x => isEmptyElim x⟩

/-- The homotopy orbits of a nonempty `G`-space have a point. -/
theorem nonempty_homotopyOrbits (X : Action TopCat.{u} G) [Nonempty X.V] :
    Nonempty (homotopyOrbits G X) :=
  ‹Nonempty X.V›.map (orbitsVertex X)

/-- For the trivial group every point of `X_{hG}` is a vertex: the point given by
`[(g₀, …, gₙ; x)]` and a point of the `n`-simplex is the vertex over `x`, the simplex being
degenerate. -/
theorem ι_eq_orbitsVertex [Subsingleton G] (X : Action TopCat.{u} G) (n : SimplexCategory)
    (a : ((homogeneousBar G X).obj (op n)).V) (t : toTop.{u}.obj n) :
    coend.ι (orbitsDiagram X) n
        ((Quot.mk _ a, t) : (((orbitsDiagram X).obj (op n)).obj n : TopCat.{u})) =
      orbitsVertex X a.2 := by
  have h := ConcreteCategory.congr_hom
    (coend.condition (orbitsDiagram X) (SimplexCategory.const n ⦋0⦌ 0))
    ((orbitsVertexClass X a.2, t) : (((orbitsDiagram X).obj (op ⦋0⦌)).obj n : TopCat.{u}))
  have ha : a = ((fun _ => 1, a.2) : (Fin (n.len + 1) → G) × X.V) :=
    Prod.ext (funext fun _ => Subsingleton.elim _ _) rfl
  rw [ha]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact congrArg (fun p => coend.ι (orbitsDiagram X) ⦋0⦌ p)
      (show (_ : (((orbitsDiagram X).obj (op ⦋0⦌)).obj ⦋0⦌ : TopCat.{u})) = orbitsVertexPt X a.2
        from Prod.ext rfl (Subsingleton.elim (α := toTop.{u}.obj ⦋0⦌) _ _))

/-- `X_{h1} ≅ X`: for the trivial group the homotopy orbits are `X` itself. -/
noncomputable def homotopyOrbitsIsoOfSubsingleton [Subsingleton G] (X : Action TopCat.{u} G) :
    homotopyOrbits G X ≅ X.V where
  hom := orbitsAugmentation X ≫ TopCat.ofHom ⟨Quot.lift id fun x y ⟨g, h⟩ => by
      rw [← h, Subsingleton.elim g 1, ρ_one_apply],
    continuous_quot_lift _ continuous_id⟩
  inv := orbitsVertex X
  hom_inv_id := by
    refine coend.hom_ext fun n => ?_
    ext p
    obtain ⟨q, t⟩ := p
    induction q using Quot.ind with | _ a => ?_
    have h1 : orbitsAugmentation X (coend.ι (orbitsDiagram X) n
        ((Quot.mk _ a, t) : (((orbitsDiagram X).obj (op n)).obj n : TopCat.{u}))) =
        Quot.mk _ a.2 :=
      ConcreteCategory.congr_hom (coend.ι_desc (F := orbitsDiagram X) _ _ n)
        ((Quot.mk _ a, t) : (((orbitsDiagram X).obj (op n)).obj n : TopCat.{u}))
    exact (congrArg (fun y => orbitsVertex X (Quot.lift id _ y)) h1).trans
      (ι_eq_orbitsVertex X n a t).symm
  inv_hom_id := by
    ext x
    exact congrArg (Quot.lift id _) (orbitsAugmentation_vertex X x)

/-- `X_{h1} ≅ X` for the trivial group. -/
theorem nonempty_homotopyOrbits_iso_of_subsingleton [Subsingleton G] (X : Action TopCat.{u} G) :
    Nonempty (homotopyOrbits G X ≅ X.V) :=
  ⟨homotopyOrbitsIsoOfSubsingleton X⟩

/-- Finitely supported probability measures on `G` up to left translation, with the indiscrete
topology. -/
def OrbitMeasure (G : Type u) [Group G] : Type u :=
  Quot fun μ ν : VertexMeasure G => ∃ g : G, μ.translate g = ν

instance (G : Type u) [Group G] : TopologicalSpace (OrbitMeasure G) := ⊤

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Translating the labels of the vertices translates the vertex measure. -/
lemma vertexMeasureOf_mul {k : ℕ} (g : G) (x : Fin k → G) (t : stdSimplex ℝ (Fin k)) :
    vertexMeasureOf (fun i => g * x i) t = (vertexMeasureOf x t).translate g := by
  refine Subtype.ext ?_
  change ∑ i, Finsupp.single (g * x i) _ = Finsupp.mapDomain (g * ·) (∑ i, _)
  rw [Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]

/-- The orbit measure `X_{hG} ⟶ {measures on G}/G`: the point given by `[(g₀, …, gₙ; x)]` and
a point `t` of the `n`-simplex goes to the class of `∑ tᵢ δ_{gᵢ}`. -/
noncomputable def orbitMeasure (X : Action TopCat.{u} G) :
    homotopyOrbits G X ⟶ TopCat.of (OrbitMeasure G) :=
  coend.desc (F := orbitsDiagram X)
    (fun n => TopCat.ofHom ⟨fun p => Quot.lift
        (fun a : ((homogeneousBar G X).obj (op n)).V =>
          (Quot.mk _ (vertexMeasureOf (k := n.len + 1) a.1 p.2.down) : OrbitMeasure G))
        (fun a b ⟨g, h⟩ => by
          rw [← h]
          exact Quot.sound ⟨g, (vertexMeasureOf_mul g a.1 p.2.down).symm⟩) p.1,
      continuous_top⟩)
    (fun i j g => by
      ext p
      obtain ⟨q, t⟩ := p
      induction q using Quot.ind with | _ a => ?_
      exact congrArg (Quot.mk _) (vertexMeasureOf_map g a.1 t.down))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A class of measures is Dirac when its measures are point masses. -/
def OrbitMeasure.IsDirac : OrbitMeasure G → Prop :=
  Quot.lift (fun μ => ∃ a, μ.1 a = 1) fun μ ν ⟨g, h⟩ => by
    subst h
    refine propext ⟨fun ⟨a, ha⟩ => ⟨g * a, ?_⟩, fun ⟨b, hb⟩ => ⟨g⁻¹ * b, ?_⟩⟩
    · exact (Finsupp.mapDomain_apply (mul_right_injective g) μ.1 a).trans ha
    · have e := Finsupp.mapDomain_apply (mul_right_injective g) μ.1 (g⁻¹ * b)
      rw [mul_inv_cancel_left] at e
      exact e.symm.trans hb

/-- The orbit measure of the point given by `[(g₀, …, gₙ; x)]` and `t`. -/
theorem orbitMeasure_ι (X : Action TopCat.{u} G) (n : SimplexCategory)
    (a : ((homogeneousBar G X).obj (op n)).V) (t : toTop.{u}.obj n) :
    orbitMeasure X (coend.ι (orbitsDiagram X) n
        ((Quot.mk _ a, t) : (((orbitsDiagram X).obj (op n)).obj n : TopCat.{u}))) =
      Quot.mk _ (vertexMeasureOf (k := n.len + 1) a.1 t.down) :=
  ConcreteCategory.congr_hom (coend.ι_desc (F := orbitsDiagram X) _ _ n)
    ((Quot.mk _ a, t) : (((orbitsDiagram X).obj (op n)).obj n : TopCat.{u}))

/-- `BG = *_{hG}` is not a point when `G ≠ 1`, though `*/G` is: the midpoint of the edge
`[(1, g)]`, `g ≠ 1`, is not the vertex. -/
theorem nontrivial_homotopyOrbits_unit [Nontrivial G] :
    Nontrivial (homotopyOrbits G (𝟙_ (Action TopCat.{u} G))) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let X : Action TopCat.{u} G := 𝟙_ (Action TopCat.{u} G)
  let mid : stdSimplex ℝ (Fin 2) := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
  let a₀ : ((homogeneousBar G X).obj (op ⦋0⦌)).V := (fun _ => 1, PUnit.unit)
  let a₁ : ((homogeneousBar G X).obj (op ⦋1⦌)).V := (![1, g], PUnit.unit)
  let t₀ : toTop.{u}.obj ⦋0⦌ := default
  let t₁ : toTop.{u}.obj ⦋1⦌ := ULift.up mid
  refine ⟨⟨coend.ι (orbitsDiagram X) ⦋0⦌ (Quot.mk _ a₀, t₀),
    coend.ι (orbitsDiagram X) ⦋1⦌ (Quot.mk _ a₁, t₁), fun h => ?_⟩⟩
  have h1 : OrbitMeasure.IsDirac (orbitMeasure X (coend.ι (orbitsDiagram X) ⦋0⦌
      ((Quot.mk _ a₀, t₀) : (((orbitsDiagram X).obj (op ⦋0⦌)).obj ⦋0⦌ : TopCat.{u})))) := by
    rw [orbitMeasure_ι X ⦋0⦌ a₀ t₀]
    refine ⟨1, ?_⟩
    have hs := stdSimplex.sum_eq_one (t₀.down : stdSimplex ℝ (Fin 1))
    change (∑ i : Fin 1, Finsupp.single (1 : G) _) 1 = 1
    simp only [Finsupp.finsetSum_apply, Finsupp.single_eq_same]
    exact hs
  rw [h, orbitMeasure_ι X ⦋1⦌ a₁ t₁] at h1
  obtain ⟨a, ha⟩ := h1
  change (∑ i : Fin 2, Finsupp.single (![1, g] i) ((1 : ℝ) / 2)) a = 1 at ha
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finsupp.add_apply] at ha
  by_cases h1a : a = 1
  · subst h1a
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hg.symm] at ha
    norm_num at ha
  · rw [Finsupp.single_eq_of_ne h1a] at ha
    by_cases hga : a = g
    · subst hga
      rw [Finsupp.single_eq_same] at ha
      norm_num at ha
    · rw [Finsupp.single_eq_of_ne hga] at ha
      norm_num at ha

/-! ### Homotopy fixed points: the empty space, constants, the identity of `EG`, the trivial
group -/

/-- The diagram `(m, n) ↦ Gᵐ⁺¹ × Δⁿ` whose coend is `|B(G, G, *)|`. -/
noncomputable abbrev barEGDiagram (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} :=
  (realizationBifunctor (𝟭 SimplexCategory)).obj
    (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _)

variable (G) in
/-- The vertex `(1)` of `|B(G, G, *)|`. -/
noncomputable def barEGVertex : (barEG G).V :=
  coend.ι (barEGDiagram G) ⦋0⦌
    (((fun _ => 1, PUnit.unit), (default : toTop.{u}.obj ⦋0⦌)) :
      (((barEGDiagram G).obj (op ⦋0⦌)).obj ⦋0⦌ : TopCat.{u}))

/-- `∅^{hG} = ∅`: `|B(G, G, *)|` has a point, so no map leaves it for the empty space (maps
the other way, `∅ ⟶ |B(G, G, *)|`, there are). -/
theorem isEmpty_barHomotopyFixedPoints (X : Action TopCat.{u} G) [IsEmpty X.V] :
    IsEmpty (barHomotopyFixedPoints G X) :=
  ⟨fun f => isEmptyElim (f.1 (barEGVertex G))⟩

/-- A fixed point gives a homotopy fixed point, the constant map at it. -/
theorem nonempty_barHomotopyFixedPoints_of_fixedPoints (X : Action TopCat.{u} G)
    (h : Nonempty (fixedPoints X)) : Nonempty (barHomotopyFixedPoints G X) :=
  h.map fun x => ⟨ContinuousMap.const _ x.1, fun g => ContinuousMap.ext fun _ => (x.2 g).symm⟩

/-- `|B(G, G, *)|` has a homotopy fixed point, its identity, though no fixed point when `G` is
infinite (`isEmpty_fixedPoints_barEG`): homotopy fixed points are not fixed points. -/
theorem nonempty_barHomotopyFixedPoints_barEG :
    Nonempty (barHomotopyFixedPoints G (barEG G)) :=
  ⟨⟨ContinuousMap.id _, fun _ => ContinuousMap.ext fun _ => rfl⟩⟩

/-- For the trivial group `|B(G, G, *)|` is a point, the vertex. -/
theorem eq_barEGVertex [Subsingleton G] (p : (barEG G).V) : p = barEGVertex G := by
  have h : 𝟙 (barEG G).V = TopCat.ofHom (ContinuousMap.const _ (barEGVertex G)) := by
    refine coend.hom_ext (F := barEGDiagram G) fun n => ?_
    ext q
    obtain ⟨⟨x, v⟩, t⟩ := q
    have hc := ConcreteCategory.congr_hom
      (coend.condition (barEGDiagram G) (SimplexCategory.const n ⦋0⦌ 0))
      ((((fun _ => 1, PUnit.unit), t)) :
        (((barEGDiagram G).obj (op ⦋0⦌)).obj n : TopCat.{u}))
    have hx : x = fun _ => 1 := funext fun _ => Subsingleton.elim _ _
    subst hx
    refine Eq.trans ?_ (hc.trans ?_)
    · rfl
    · exact congrArg (fun p => coend.ι (barEGDiagram G) ⦋0⦌ p)
        (show (_ : (((barEGDiagram G).obj (op ⦋0⦌)).obj ⦋0⦌ : TopCat.{u})) =
            ((fun _ => 1, PUnit.unit), (default : toTop.{u}.obj ⦋0⦌))
          from Prod.ext rfl (Subsingleton.elim (α := toTop.{u}.obj ⦋0⦌) _ _))
  exact ConcreteCategory.congr_hom h p

/-- `X^{h1} ≅ X` as spaces: for the trivial group, evaluation at the vertex is a homeomorphism of
the homotopy fixed points onto `X`, so the mapping space carries the topology of `X`. -/
theorem nonempty_barHomotopyFixedPoints_homeomorph_of_subsingleton [Subsingleton G]
    (X : Action TopCat.{u} G) : Nonempty (barHomotopyFixedPoints G X ≃ₜ X.V) :=
  ⟨{ toFun := fun f => f.1 (barEGVertex G)
     invFun := fun x => ⟨ContinuousMap.const _ x, fun g => ContinuousMap.ext fun _ => by
       change x = TopCat.Hom.hom (X.ρ g) x
       rw [Subsingleton.elim g 1, ρ_one_apply]⟩
     left_inv := fun f => Subtype.ext (ContinuousMap.ext fun p => by
       change f.1 (barEGVertex G) = f.1 p
       rw [eq_barEGVertex p])
     right_inv := fun _ => rfl
     continuous_toFun :=
       (continuous_eval_const (F := C((barEG G).V, X.V)) (barEGVertex G)).comp
         continuous_subtype_val
     continuous_invFun := ContinuousMap.continuous_const'.subtype_mk _ }⟩

/-- The comparison `X^G → X^{hG}`, a fixed point to the constant map at it, is a topological
embedding for every `G`: on the constant maps the topology of the mapping space is that of
`X`. -/
theorem exists_isEmbedding_fixedPoints_barHomotopyFixedPoints (X : Action TopCat.{u} G) :
    ∃ c : C(fixedPoints X, barHomotopyFixedPoints G X),
      Topology.IsEmbedding c ∧ ∀ x p, (c x).1 p = x.1 := by
  refine ⟨⟨fun x => ⟨ContinuousMap.const _ x.1,
      fun g => ContinuousMap.ext fun _ => (x.2 g).symm⟩,
    (ContinuousMap.continuous_const'.comp continuous_subtype_val).subtype_mk _⟩, ?_,
    fun _ _ => rfl⟩
  exact Topology.IsEmbedding.of_comp (ContinuousMap.continuous _)
    ((continuous_eval_const (F := C((barEG G).V, X.V)) (barEGVertex G)).comp
      continuous_subtype_val) Topology.IsEmbedding.subtypeVal

/-- The group `G` with the indiscrete topology, the target of the first-vertex map. -/
def FirstVertex (G : Type u) : Type u := G

instance (G : Type u) : TopologicalSpace (FirstVertex G) := ⊤

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Some vertex of a point of a simplex has positive weight. -/
lemma filter_pos_nonempty {k : ℕ} (u : stdSimplex ℝ (Fin k)) :
    (Finset.univ.filter fun i => 0 < u i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
  have h0 : ∑ i, u i = 0 :=
    Finset.sum_eq_zero fun i _ =>
      le_antisymm (not_lt.1 (h (Finset.mem_univ i))) (stdSimplex.zero_le u i)
  exact zero_ne_one (h0.symm.trans (stdSimplex.sum_eq_one u))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The label `xᵢ` of the first vertex `i` of positive weight `uᵢ` of a point `u` of a simplex
with vertices labelled by `x`. -/
noncomputable def firstVertexOf {k : ℕ} (x : Fin k → G) (u : stdSimplex ℝ (Fin k)) :
    FirstVertex G :=
  x ((Finset.univ.filter fun i => 0 < u i).min' (filter_pos_nonempty u))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The first vertex respects the identifications `(θ^* x, u) ~ (x, θ_* u)`. -/
lemma firstVertexOf_map {i j : SimplexCategory} (g : i ⟶ j)
    (x : Fin (j.len + 1) → G) (u : stdSimplex ℝ (Fin (i.len + 1))) :
    firstVertexOf (x ∘ g) u = firstVertexOf x (stdSimplex.map g u) := by
  classical
  unfold firstVertexOf
  rw [Function.comp_apply]
  congr 1
  set a := (Finset.univ.filter fun i => 0 < u i).min' (filter_pos_nonempty u) with ha
  have ha1 : 0 < u a := (Finset.mem_filter.1 (Finset.min'_mem _ (filter_pos_nonempty u))).2
  have hval (l : Fin (j.len + 1)) : (stdSimplex.map g u) l = ∑ k with g k = l, u k := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine le_antisymm (Finset.le_min' _ _ _ fun l hl => ?_) (Finset.min'_le _ _ ?_)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 : (stdSimplex.map g u) l = 0 := by
      rw [hval]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : g k = l := (Finset.mem_filter.1 hk).2
      have hka : k < a := by
        by_contra hge
        rw [not_lt] at hge
        exact absurd (hk1 ▸ g.toOrderHom.monotone hge) (not_le.2 hlt)
      refine le_antisymm (not_lt.1 fun hpos => ?_) (stdSimplex.zero_le u k)
      exact absurd (Finset.min'_le _ k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hpos⟩))
        (not_le.2 hka)
    exact absurd (Finset.mem_filter.1 hl).2 (by rw [h0]; exact lt_irrefl 0)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hval]
    exact lt_of_lt_of_le ha1 (Finset.single_le_sum (f := fun k => (u k : ℝ))
      (fun k _ => stdSimplex.zero_le u k) (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩))

/-- The point `((g₀, …, gₙ), u)` of level `n` of `|[n] ↦ Gⁿ⁺¹|` goes to the first `gᵢ` with
`uᵢ > 0`. -/
noncomputable def firstVertexApp (n : SimplexCategory) :
    ((homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _).obj (op n) ⊗
      toTop.{u}.obj n : TopCat.{u}) → FirstVertex G :=
  fun p => firstVertexOf (k := n.len + 1) p.1.1 p.2.down

variable (G) in
/-- The first vertex `|B(G, G, *)| ⟶ G` of the smallest simplex through a point (not continuous
for the topology of `G`: the target carries the indiscrete topology). -/
noncomputable def firstVertex : (barEG G).V ⟶ TopCat.of (FirstVertex G) :=
  coend.desc (F := (realizationBifunctor (𝟭 SimplexCategory)).obj
      (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _))
    (fun n => TopCat.ofHom ⟨firstVertexApp n, continuous_top⟩)
    (fun i j g => by
      ext p
      exact firstVertexOf_map g p.1.1 p.2.down)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Left translation of a first vertex by `g`. -/
def FirstVertex.translate (g : G) (a : FirstVertex G) : FirstVertex G :=
  show G from g * (show G from a)

/-- The first vertex is equivariant: the first vertex of `g · p` is `g` times that of `p`. -/
lemma firstVertex_ρ (g : G) (p : (barEG G).V) :
    firstVertex G (TopCat.Hom.hom ((barEG G).ρ g) p) = (firstVertex G p).translate g := by
  have h : (barEG G).ρ g ≫ firstVertex G =
      firstVertex G ≫ TopCat.ofHom ⟨FirstVertex.translate g, continuous_top⟩ := by
    refine coend.hom_ext fun n => ?_
    erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
    rfl
  exact ConcreteCategory.congr_hom h p

/-- The action of `G` on `|B(G, G, *)|` is free: an element of `G` that fixes a point is `1`
(the smallest simplex through the point has a first vertex, which `g` moves unless `g = 1`). -/
theorem barEG_free (g : G) (p : (barEG G).V) (h : TopCat.Hom.hom ((barEG G).ρ g) p = p) :
    g = 1 := by
  have h1 : firstVertex G p = (firstVertex G p).translate g := by
    rw [← firstVertex_ρ, h]
  have h2 : g * (show G from firstVertex G p) = 1 * (show G from firstVertex G p) :=
    h1.symm.trans (one_mul (show G from firstVertex G p)).symm
  exact mul_right_cancel h2

/-! ### `|B(G, G, *)|` is contractible: the cone construction -/

/-- The point `(s, (1 - s) u)` of the cone on a simplex: the join of the new vertex `0`, with
weight `s`, and the point `u` of the face opposite to it. -/
noncomputable def coneSimplex {k : ℕ} (s : unitInterval) (u : stdSimplex ℝ (Fin k)) :
    stdSimplex ℝ (Fin (k + 1)) :=
  ⟨Fin.cons (s : ℝ) fun i => (1 - (s : ℝ)) * u i,
    Fin.cases s.2.1 fun i => mul_nonneg (sub_nonneg.2 s.2.2) (stdSimplex.zero_le u i), by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one, add_sub_cancel]⟩

lemma coneSimplex_zero {k : ℕ} (s : unitInterval) (u : stdSimplex ℝ (Fin k)) :
    coneSimplex s u 0 = s := rfl

lemma coneSimplex_succ {k : ℕ} (s : unitInterval) (u : stdSimplex ℝ (Fin k)) (i : Fin k) :
    coneSimplex s u i.succ = (1 - (s : ℝ)) * u i := rfl

lemma continuous_coneSimplex {k : ℕ} :
    Continuous fun p : unitInterval × stdSimplex ℝ (Fin k) => coneSimplex p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun i => ?_)) _
  · exact continuous_subtype_val.comp continuous_fst
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The map `[m + 1] ⟶ [n + 1]` that fixes the new first vertex and is `θ` on the others. -/
def coneHom {i j : SimplexCategory} (θ : i ⟶ j) : ⦋i.len + 1⦌ ⟶ ⦋j.len + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 fun k => (θ k).succ, fun a b => by
      refine Fin.cases (fun _ => Fin.zero_le _) (fun a' => ?_) a
      refine Fin.cases (fun h => absurd h (by simp)) (fun b' h => ?_) b
      exact Fin.succ_le_succ_iff.2 (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))⟩

lemma coneHom_zero {i j : SimplexCategory} (θ : i ⟶ j) : coneHom θ 0 = 0 := rfl

lemma coneHom_succ {i j : SimplexCategory} (θ : i ⟶ j) (k : Fin (i.len + 1)) :
    coneHom θ k.succ = (θ k).succ := rfl

lemma map_coneHom_coneSimplex {i j : SimplexCategory} (θ : i ⟶ j) (s : unitInterval)
    (u : stdSimplex ℝ (Fin (i.len + 1))) :
    stdSimplex.map (coneHom θ) (coneSimplex s u) = coneSimplex s (stdSimplex.map θ u) := by
  classical
  ext l
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun l' => ?_) l
  · simp [coneHom_zero, coneHom_succ, coneSimplex_zero, Fin.succ_ne_zero]
  · have h0 : ¬ ((0 : Fin (j.len + 1 + 1)) = l'.succ) := (Fin.succ_ne_zero l').symm
    simp only [coneHom_zero, coneHom_succ, coneSimplex_succ, Fin.succ_inj, h0, if_false,
      zero_add]
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The cone on level `n`: at time `s` the point `((g₀, …, gₙ), u)` goes to the point
`((1, g₀, …, gₙ), (s, (1 - s) u))` of level `n + 1`. -/
noncomputable def coneLevelFun (n : SimplexCategory)
    (p : (((barEGDiagram G).obj (op n)).obj n : TopCat.{u}) × unitInterval) :
    (((barEGDiagram G).obj (op ⦋n.len + 1⦌)).obj ⦋n.len + 1⦌ : TopCat.{u}) :=
  ((Fin.cons 1 p.1.1.1, p.1.1.2), ULift.up (coneSimplex p.2 p.1.2.down))

lemma continuous_coneLevelFun (n : SimplexCategory) : Continuous (coneLevelFun (G := G) n) :=
  ((continuous_pi (Fin.cases continuous_const fun i =>
    (continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
    (continuous_uliftUp.comp (continuous_coneSimplex.comp
      (continuous_snd.prodMk (continuous_uliftDown.comp (continuous_snd.comp continuous_fst)))))

/-- The cone on level `n`, as a map to the paths of `|B(G, G, *)|`. -/
noncomputable def coneLevel (n : SimplexCategory) :
    ((barEGDiagram G).obj (op n)).obj n ⟶ TopCat.of C(unitInterval, (barEG G).V) :=
  TopCat.ofHom (ContinuousMap.curry
    ((TopCat.Hom.hom (coend.ι (barEGDiagram G) ⦋n.len + 1⦌)).comp
      ⟨coneLevelFun n, continuous_coneLevelFun n⟩))

variable (G) in
/-- The contraction of `|B(G, G, *)|` to its vertex `(1)`, as a map to the space of paths: the
point `[(g₀, …, gₙ), u]` moves along `s ↦ [(1, g₀, …, gₙ), (s, (1 - s) u)]`. -/
noncomputable def contraction : (barEG G).V ⟶ TopCat.of C(unitInterval, (barEG G).V) :=
  coend.desc (F := barEGDiagram G) (fun n => coneLevel n) (fun i j θ => by
    ext p s
    have hc := ConcreteCategory.congr_hom (coend.condition (barEGDiagram G) (coneHom θ))
      (((Fin.cons 1 p.1.1, p.1.2), ULift.up (coneSimplex s p.2.down)) :
        (((barEGDiagram G).obj (op ⦋j.len + 1⦌)).obj ⦋i.len + 1⦌ : TopCat.{u}))
    refine Eq.trans ?_ (hc.trans ?_)
    · exact congrArg (fun q => coend.ι (barEGDiagram G) ⦋i.len + 1⦌ q)
        (show (_ : (((barEGDiagram G).obj (op ⦋i.len + 1⦌)).obj ⦋i.len + 1⦌ : TopCat.{u})) = _
          from Prod.ext (Prod.ext (funext (Fin.cases rfl fun k => rfl)) rfl) rfl)
    · exact congrArg (fun q => coend.ι (barEGDiagram G) ⦋j.len + 1⦌ q)
        (show (_ : (((barEGDiagram G).obj (op ⦋j.len + 1⦌)).obj ⦋j.len + 1⦌ : TopCat.{u})) = _
          from Prod.ext rfl (congrArg ULift.up (map_coneHom_coneSimplex θ s p.2.down))))

/-- The inclusion `[n] ⟶ [n + 1]` of the face opposite to the new first vertex. -/
def succHom (n : SimplexCategory) : n ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

lemma map_succHom_eq_coneSimplex_zero (n : SimplexCategory)
    (u : stdSimplex ℝ (Fin (n.len + 1))) :
    stdSimplex.map (succHom n) u = coneSimplex 0 u := by
  classical
  ext l
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Fin.cases ?_ (fun l' => ?_) l
  · rw [coneSimplex_zero]
    exact Finset.sum_eq_zero fun k _ => if_neg (Fin.succ_ne_zero k)
  · rw [coneSimplex_succ]
    have h (k : Fin (n.len + 1)) : (succHom n k = l'.succ) ↔ k = l' := Fin.succ_inj
    simp [h]

lemma map_const_eq_coneSimplex_one (n : SimplexCategory) (v : stdSimplex ℝ (Fin 1))
    (u : stdSimplex ℝ (Fin (n.len + 1))) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0) v = coneSimplex 1 u := by
  classical
  have hv : v 0 = 1 := by
    have h := stdSimplex.sum_eq_one v
    rwa [Fin.sum_univ_one] at h
  ext l
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_one]
  have hc0 : (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0) (0 : Fin 1) = 0 := rfl
  rw [hc0]
  refine Fin.cases ?_ (fun l' => ?_) l
  · rw [coneSimplex_zero, if_pos rfl, hv]
    rfl
  · rw [coneSimplex_succ, if_neg (Fin.succ_ne_zero l').symm]
    simp

/-- The contraction starts at the identity. -/
lemma contraction_zero (p : (barEG G).V) :
    (contraction G p : C(unitInterval, (barEG G).V)) 0 = p := by
  have h : contraction G ≫ TopCat.ofHom ⟨fun f : C(unitInterval, (barEG G).V) => f 0,
      continuous_eval_const 0⟩ = 𝟙 _ := by
    refine coend.hom_ext (F := barEGDiagram G) fun n => ?_
    have h1 : coend.ι (barEGDiagram G) n ≫ contraction G = coneLevel n := coend.ι_desc _ _ n
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
    ext q
    have hc := ConcreteCategory.congr_hom (coend.condition (barEGDiagram G) (succHom n))
      (((Fin.cons 1 q.1.1, q.1.2), q.2) :
        (((barEGDiagram G).obj (op ⦋n.len + 1⦌)).obj n : TopCat.{u}))
    have e : coneLevelFun n (q, 0) = (((Fin.cons 1 q.1.1, q.1.2),
        ULift.up (stdSimplex.map (succHom n) q.2.down)) :
        (((barEGDiagram G).obj (op ⦋n.len + 1⦌)).obj ⦋n.len + 1⦌ : TopCat.{u})) :=
      Prod.ext rfl (congrArg ULift.up (map_succHom_eq_coneSimplex_zero n q.2.down).symm)
    refine Eq.trans ?_ (hc.symm.trans ?_)
    · exact congrArg (fun q => coend.ι (barEGDiagram G) ⦋n.len + 1⦌ q) e
    · rfl
  exact ConcreteCategory.congr_hom h p

/-- The contraction ends at the vertex `(1)`. -/
lemma contraction_one (p : (barEG G).V) :
    (contraction G p : C(unitInterval, (barEG G).V)) 1 = barEGVertex G := by
  have h : contraction G ≫ TopCat.ofHom ⟨fun f : C(unitInterval, (barEG G).V) => f 1,
      continuous_eval_const 1⟩ =
      TopCat.ofHom (ContinuousMap.const _ (barEGVertex G)) := by
    refine coend.hom_ext (F := barEGDiagram G) fun n => ?_
    have h1 : coend.ι (barEGDiagram G) n ≫ contraction G = coneLevel n := coend.ι_desc _ _ n
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
    ext q
    have hc := ConcreteCategory.congr_hom
      (coend.condition (barEGDiagram G) (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0))
      (((Fin.cons 1 q.1.1, q.1.2), (default : toTop.{u}.obj ⦋0⦌)) :
        (((barEGDiagram G).obj (op ⦋n.len + 1⦌)).obj ⦋0⦌ : TopCat.{u}))
    have e : coneLevelFun n (q, 1) = (((Fin.cons 1 q.1.1, q.1.2),
        ULift.up (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0)
          (default : toTop.{u}.obj ⦋0⦌).down)) :
        (((barEGDiagram G).obj (op ⦋n.len + 1⦌)).obj ⦋n.len + 1⦌ : TopCat.{u})) :=
      Prod.ext rfl (congrArg ULift.up (map_const_eq_coneSimplex_one n _ q.2.down).symm)
    refine Eq.trans ?_ (hc.symm.trans ?_)
    · exact congrArg (fun q => coend.ι (barEGDiagram G) ⦋n.len + 1⦌ q) e
    · rfl
  exact ConcreteCategory.congr_hom h p

/-- `|B(G, G, *)|` is contractible: the cone construction `[(g₀, …, gₙ), u] ↦
[(1, g₀, …, gₙ), (s, (1 - s) u)]` is a homotopy from the identity to the constant map at the
vertex `(1)`. -/
theorem contractibleSpace_barEG : ContractibleSpace (barEG G).V := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨barEGVertex G, ⟨?_⟩⟩
  exact
    { toContinuousMap :=
        (ContinuousMap.uncurry (TopCat.Hom.hom (contraction G))).comp ContinuousMap.prodSwap
      map_zero_left := fun p => contraction_zero p
      map_one_left := fun p => contraction_one p }

/-! ### Consequences and further values: `G^{hG} = ∅`, the action on a realization, the levels
`Gⁿ × X` of the homotopy orbits -/

/-- `G^{hG} = ∅` for a discrete group `G ≠ 1` acting on itself by translations: an equivariant
map from the connected space `|B(G, G, *)|` to the discrete space `G` would be constant, and no
point of `G` is fixed. -/
theorem isEmpty_barHomotopyFixedPoints_regular [DiscreteTopology G] [Nontrivial G] :
    IsEmpty (barHomotopyFixedPoints G (regular G)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := contractibleSpace_barEG (G := G)
  have hd : DiscreteTopology (regular G).V := ‹DiscreteTopology G›
  have hconst : f.1 (TopCat.Hom.hom ((barEG G).ρ g) (barEGVertex G)) = f.1 (barEGVertex G) :=
    PreconnectedSpace.constant inferInstance f.1.continuous
  have heq : @id G (f.1 (TopCat.Hom.hom ((barEG G).ρ g) (barEGVertex G))) =
      g * @id G (f.1 (barEGVertex G)) := congrArg (fun h => h (barEGVertex G)) (f.2 g)
  have h1 : g * @id G (f.1 (barEGVertex G)) = 1 * @id G (f.1 (barEGVertex G)) :=
    (heq.symm.trans hconst).trans (one_mul _).symm
  exact hg (mul_right_cancel h1)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The action on a realization, on representatives: `g` sends the class of `(s, t)`, `s` in
level `n` and `t` in the `n`-simplex, to the class of `(g s, t)`. -/
theorem realization_ρ_ι (S : SimplicialObject (Action TopCat.{u} G)) (g : G)
    (n : SimplexCategory)
    (q : ((((realizationBifunctor (𝟭 SimplexCategory)).obj (S ⋙ Action.forget _ _)).obj
      (op n)).obj n : TopCat.{u})) :
    TopCat.Hom.hom ((simplicialRealization S).ρ g)
        (coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (S ⋙ Action.forget _ _)) n q) =
      coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (S ⋙ Action.forget _ _)) n
        ((TopCat.Hom.hom ((S.obj (op n)).ρ g) q.1, q.2) :
          ((((realizationBifunctor (𝟭 SimplexCategory)).obj (S ⋙ Action.forget _ _)).obj
            (op n)).obj n : TopCat.{u})) := by
  have h : coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj (S ⋙ Action.forget _ _)) n ≫
      (simplicialRealization S).ρ g = _ := coend.ι_map _ n
  exact ConcreteCategory.congr_hom h q

/-- The orbit `(g₀⁻¹ g₁, …, g₀⁻¹ gₙ; g₀⁻¹ x)` in `Gⁿ × X` of a point `((g₀, …, gₙ), x)` of level
`n` of `B(G, G, X)`. -/
def orbitLevelFun (X : Action TopCat.{u} G) (n : ℕ)
    (p : ((homogeneousBar G X).obj (op ⦋n⦌)).V) : (Fin n → G) × X.V :=
  (fun i => (p.1 0)⁻¹ * p.1 i.succ, TopCat.Hom.hom (X.ρ (p.1 0)⁻¹) p.2)

/-- `Bₙ(*, G, X) = (Gⁿ⁺¹ × X)/G ≅ Gⁿ × X` as sets: the orbit of `((g₀, …, gₙ), x)` corresponds
to `(g₀⁻¹ g₁, …, g₀⁻¹ gₙ; g₀⁻¹ x)`, and `(h₁, …, hₙ; x)` to the orbit of `((1, h₁, …, hₙ), x)`. -/
def orbitLevelEquiv (X : Action TopCat.{u} G) (n : ℕ) :
    orbitSpace.obj ((homogeneousBar G X).obj (op ⦋n⦌)) ≃ (Fin n → G) × X.V where
  toFun := Quot.lift (orbitLevelFun X n) (fun a b ⟨g, h⟩ => by
    rw [← h]
    refine Prod.ext (funext fun i => ?_) ?_
    · show (a.1 0)⁻¹ * a.1 i.succ = (g * a.1 0)⁻¹ * (g * a.1 i.succ)
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · show _ = TopCat.Hom.hom (X.ρ (g * a.1 0)⁻¹) (TopCat.Hom.hom (X.ρ g) a.2)
      rw [← ρ_mul_apply, mul_inv_rev, inv_mul_cancel_right]
      rfl)
  invFun q := Quot.mk _ (Fin.cons 1 q.1, q.2)
  left_inv := Quot.ind fun p => Quot.sound ⟨p.1 0, Prod.ext
    (funext (Fin.cases (mul_one (p.1 0)) fun i => mul_inv_cancel_left (p.1 0) (p.1 i.succ)))
    (show TopCat.Hom.hom (X.ρ (p.1 0)) (TopCat.Hom.hom (X.ρ (p.1 0)⁻¹) p.2) = p.2 by
      rw [← ρ_mul_apply, mul_inv_cancel, ρ_one_apply])⟩
  right_inv q := Prod.ext (funext fun i => show (1 : G)⁻¹ * q.1 i = q.1 i by
      rw [inv_one, one_mul])
    (show TopCat.Hom.hom (X.ρ (1 : G)⁻¹) q.2 = q.2 by rw [inv_one, ρ_one_apply])

/-- The levels of the homotopy orbits: `Bₙ(*, G, X) = (Gⁿ⁺¹ × X)/G` is `Gⁿ × X`, the orbit of
`((g₀, …, gₙ), x)` corresponding to `(g₀⁻¹ g₁, …, g₀⁻¹ gₙ; g₀⁻¹ x)`. -/
theorem exists_orbitSpace_homogeneousBar_equiv (X : Action TopCat.{u} G) (n : ℕ) :
    ∃ e : orbitSpace.obj ((homogeneousBar G X).obj (op ⦋n⦌)) ≃ (Fin n → G) × X.V,
      ∀ p : ((homogeneousBar G X).obj (op ⦋n⦌)).V,
        e (Quot.mk _ p) = (fun i => (p.1 0)⁻¹ * p.1 i.succ, TopCat.Hom.hom (X.ρ (p.1 0)⁻¹) p.2) :=
  ⟨orbitLevelEquiv X n, fun _ => rfl⟩

/-- For a continuous action `G × X → X` the levels of the homotopy orbits are the spaces
`Gⁿ × X`: the bijection of `exists_orbitSpace_homogeneousBar_equiv` is a homeomorphism from the
quotient `(Gⁿ⁺¹ × X)/G` to the product. -/
theorem exists_orbitSpace_homogeneousBar_homeomorph (X : Action TopCat.{u} G)
    (hX : Continuous fun q : G × X.V => TopCat.Hom.hom (X.ρ q.1) q.2) (n : ℕ) :
    ∃ e : orbitSpace.obj ((homogeneousBar G X).obj (op ⦋n⦌)) ≃ₜ (Fin n → G) × X.V,
      ∀ p : ((homogeneousBar G X).obj (op ⦋n⦌)).V,
        e (Quot.mk _ p) =
          (fun i => (p.1 0)⁻¹ * p.1 i.succ, TopCat.Hom.hom (X.ρ (p.1 0)⁻¹) p.2) := by
  have h0 : Continuous fun p : ((homogeneousBar G X).obj (op ⦋n⦌)).V => (p.1 0)⁻¹ :=
    ((continuous_apply 0).comp continuous_fst).inv
  refine ⟨{ orbitLevelEquiv X n with
    continuous_toFun := continuous_quot_lift _ ((continuous_pi fun i : Fin n =>
      h0.mul ((continuous_apply i.succ).comp continuous_fst)).prodMk
        (hX.comp (h0.prodMk continuous_snd)))
    continuous_invFun := continuous_quot_mk.comp ((continuous_pi
      (Fin.cases continuous_const fun i => (continuous_apply i).comp continuous_fst)).prodMk
        continuous_snd) }, fun _ => rfl⟩

/-! ### Realization commutes with orbits: `|S/G| ≅ |S|/G`, so `B(*, G, X) ≅ colim_G B(G, G, X)` -/

instance instLocallyCompactSpaceToTop (n : SimplexCategory) :
    LocallyCompactSpace (toTop.{u}.obj n) :=
  inferInstanceAs (LocallyCompactSpace (ULift (stdSimplex ℝ (Fin (n.len + 1)))))

section RealizationOrbits

omit [TopologicalSpace G] [IsTopologicalGroup G]

variable (S : SimplicialObject (Action TopCat.{u} G))

/-- The diagram `(m, n) ↦ Sₘ × Δⁿ` whose coend is `|S|`. -/
noncomputable abbrev realizationDiagram : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} :=
  (realizationBifunctor (𝟭 SimplexCategory)).obj (S ⋙ Action.forget _ _)

/-- The diagram `(m, n) ↦ Sₘ/G × Δⁿ` whose coend is `|S/G|`. -/
noncomputable abbrev realizationOrbitsDiagram :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} :=
  (realizationBifunctor (𝟭 SimplexCategory)).obj (S ⋙ orbitSpace)

/-- The quotient maps `Sₙ ⟶ Sₙ/G`, natural in `n`. -/
def orbitQuotient : S ⋙ Action.forget _ _ ⟶ S ⋙ orbitSpace where
  app _ := TopCat.ofHom ⟨Quot.mk _, continuous_quot_mk⟩
  naturality _ _ _ := rfl

/-- The map `|S| ⟶ |S/G|` induced by the quotient maps of the levels. -/
noncomputable def realizationQuotient :
    (simplicialRealization S).V ⟶ SimplicialObject.geometricRealization.obj (S ⋙ orbitSpace) :=
  SimplicialObject.geometricRealization.map (orbitQuotient S)

/-- The map `|S| ⟶ |S/G|` on representatives: the class of `(s, t)` goes to that of `([s], t)`. -/
lemma realizationQuotient_ι (n : SimplexCategory)
    (q : (((realizationDiagram S).obj (op n)).obj n : TopCat.{u})) :
    realizationQuotient S (coend.ι (realizationDiagram S) n q) =
      coend.ι (realizationOrbitsDiagram S) n
        ((Quot.mk _ q.1, q.2) :
          (((realizationOrbitsDiagram S).obj (op n)).obj n : TopCat.{u})) := by
  have h : coend.ι (realizationDiagram S) n ≫ realizationQuotient S = _ := coend.ι_map _ n
  exact ConcreteCategory.congr_hom h q

/-- The map `|S| ⟶ |S/G|` is constant on the orbits of `G`. -/
lemma realizationQuotient_ρ (g : G) (p : (simplicialRealization S).V) :
    realizationQuotient S (TopCat.Hom.hom ((simplicialRealization S).ρ g) p) = realizationQuotient S p := by
  have h : (simplicialRealization S).ρ g ≫ realizationQuotient S = realizationQuotient S := by
    refine coend.hom_ext (F := realizationDiagram S) fun n => ?_
    ext q
    have h1 := realization_ρ_ι S g n q
    refine (congrArg (fun p => realizationQuotient S p) h1).trans
      ((realizationQuotient_ι S n _).trans ((realizationQuotient_ι S n q).trans ?_).symm)
    exact congrArg (fun a => coend.ι (realizationOrbitsDiagram S) n a)
      (show (_ : (((realizationOrbitsDiagram S).obj (op n)).obj n : TopCat.{u})) = _ from
        Prod.ext (Quot.sound ⟨g, rfl⟩) rfl)
  exact ConcreteCategory.congr_hom h p

/-- The map `|S|/G ⟶ |S/G|`: the orbit of the class of `(s, t)` goes to the class of
`([s], t)`. -/
noncomputable def orbitsToRealization :
    orbitSpace.obj (simplicialRealization S) ⟶
      SimplicialObject.geometricRealization.obj (S ⋙ orbitSpace) :=
  TopCat.ofHom ⟨Quot.lift (realizationQuotient S) fun p q ⟨g, h⟩ => by
      rw [← h]; exact (realizationQuotient_ρ S g p).symm,
    continuous_quot_lift _ (TopCat.Hom.hom (realizationQuotient S)).continuous⟩

/-- The orbit of the class of `(s, t)` in `|S|/G`, continuous in `s` as a map to the functions
of `t`. -/
noncomputable def orbitOfLevel (n : SimplexCategory) :
    C((S.obj (op n)).V, C(toTop.{u}.obj n, orbitSpace.obj (simplicialRealization S))) :=
  ContinuousMap.curry ((⟨Quot.mk _, continuous_quot_mk⟩ :
      C((simplicialRealization S).V, orbitSpace.obj (simplicialRealization S))).comp
    (TopCat.Hom.hom (coend.ι (realizationDiagram S) n)))

/-- The orbit of the class of `(s, t)` depends only on the orbit of `s`. -/
lemma orbitOfLevel_ρ (n : SimplexCategory) (g : G) (s : (S.obj (op n)).V) :
    orbitOfLevel S n (TopCat.Hom.hom ((S.obj (op n)).ρ g) s) = orbitOfLevel S n s :=
  ContinuousMap.ext fun t => (Quot.sound ⟨g, realization_ρ_ι S g n (s, t)⟩).symm

/-- The map `Sₙ/G × Δⁿ → |S|/G` sending `([s], t)` to the orbit of the class of `(s, t)`. -/
noncomputable def realizationOrbitsLevelMap (n : SimplexCategory) :
    C(orbitSpace.obj (S.obj (op n)) × toTop.{u}.obj n, orbitSpace.obj (simplicialRealization S)) :=
  ContinuousMap.uncurry
    ⟨Quot.lift (orbitOfLevel S n) fun a b ⟨g, h⟩ => by
        rw [← h]; exact (orbitOfLevel_ρ S n g a).symm,
      continuous_quot_lift _ (orbitOfLevel S n).continuous⟩

/-- The map `Sₙ/G × Δⁿ ⟶ |S|/G` sending `([s], t)` to the orbit of the class of `(s, t)`. -/
noncomputable def realizationOrbitsLevel (n : SimplexCategory) :
    ((realizationOrbitsDiagram S).obj (op n)).obj n ⟶ orbitSpace.obj (simplicialRealization S) :=
  TopCat.ofHom (realizationOrbitsLevelMap S n)

/-- The map `|S/G| ⟶ |S|/G`: the class of `([s], t)` goes to the orbit of the class of
`(s, t)`. -/
noncomputable def realizationToOrbits :
    SimplicialObject.geometricRealization.obj (S ⋙ orbitSpace) ⟶
      orbitSpace.obj (simplicialRealization S) :=
  coend.desc (F := realizationOrbitsDiagram S) (fun n => realizationOrbitsLevel S n)
    (fun i j θ => by
      ext p
      obtain ⟨q, t⟩ := p
      induction q using Quot.ind with | _ s => ?_
      have hc := ConcreteCategory.congr_hom (coend.condition (realizationDiagram S) θ)
        ((s, t) : (((realizationDiagram S).obj (op j)).obj i : TopCat.{u}))
      refine Eq.trans ?_ ((congrArg (Quot.mk (fun x y : (simplicialRealization S).V =>
        ∃ g : G, TopCat.Hom.hom ((simplicialRealization S).ρ g) x = y)) hc).trans ?_) <;> rfl)

/-- The map `|S/G| ⟶ |S|/G` on representatives. -/
lemma realizationToOrbits_ι (n : SimplexCategory) (s : (S.obj (op n)).V)
    (t : toTop.{u}.obj n) :
    realizationToOrbits S (coend.ι (realizationOrbitsDiagram S) n
        ((Quot.mk _ s, t) : (((realizationOrbitsDiagram S).obj (op n)).obj n : TopCat.{u}))) =
      Quot.mk _ (coend.ι (realizationDiagram S) n
        ((s, t) : (((realizationDiagram S).obj (op n)).obj n : TopCat.{u}))) := by
  have h : coend.ι (realizationOrbitsDiagram S) n ≫ realizationToOrbits S =
      realizationOrbitsLevel S n := coend.ι_desc _ _ n
  exact (ConcreteCategory.congr_hom h
    ((Quot.mk _ s, t) : (((realizationOrbitsDiagram S).obj (op n)).obj n : TopCat.{u}))).trans rfl

/-- Realization commutes with orbits: `|S/G| ≅ |S|/G`. -/
noncomputable def realizationOrbitsIso :
    SimplicialObject.geometricRealization.obj (S ⋙ orbitSpace) ≅
      orbitSpace.obj (simplicialRealization S) where
  hom := realizationToOrbits S
  inv := orbitsToRealization S
  hom_inv_id := by
    refine coend.hom_ext (F := realizationOrbitsDiagram S) fun n => ?_
    ext p
    obtain ⟨q, t⟩ := p
    induction q using Quot.ind with | _ s => ?_
    exact (congrArg (fun y => orbitsToRealization S y) (realizationToOrbits_ι S n s t)).trans
      (realizationQuotient_ι S n (s, t))
  inv_hom_id := by
    ext y
    induction y using Quot.ind with | _ p => ?_
    have h : realizationQuotient S ≫ realizationToOrbits S =
        (TopCat.ofHom ⟨Quot.mk _, continuous_quot_mk⟩ :
          (simplicialRealization S).V ⟶ orbitSpace.obj (simplicialRealization S)) := by
      refine coend.hom_ext (F := realizationDiagram S) fun n => ?_
      ext q
      exact (congrArg (fun y => realizationToOrbits S y) (realizationQuotient_ι S n q)).trans
        (realizationToOrbits_ι S n q.1 q.2)
    exact ConcreteCategory.congr_hom h p

/-- Realization commutes with orbits: the space `|S/G|` is the orbit space `|S|/G` of the
realization, the class of `([s], t)` corresponding to the orbit of the class of `(s, t)`. So the
action of `simplicialRealization` is the one whose orbits are taken levelwise. -/
theorem exists_geometricRealization_orbitSpace_iso :
    ∃ e : SimplicialObject.geometricRealization.obj (S ⋙ orbitSpace) ≅
        orbitSpace.obj (simplicialRealization S),
      ∀ (n : SimplexCategory) (s : (S.obj (op n)).V) (t : toTop.{u}.obj n),
        e.hom (coend.ι (realizationOrbitsDiagram S) n
          ((Quot.mk _ s, t) : (((realizationOrbitsDiagram S).obj (op n)).obj n : TopCat.{u}))) =
        Quot.mk _ (coend.ι (realizationDiagram S) n
          ((s, t) : (((realizationDiagram S).obj (op n)).obj n : TopCat.{u}))) :=
  ⟨realizationOrbitsIso S, realizationToOrbits_ι S⟩

end RealizationOrbits

/-- `B(*, G, X) ≅ colim_G B(G, G, X)`: the homotopy orbits of `X` are the orbit space of the
realization `|B(G, G, X)|` of the homogeneous bar construction. -/
theorem nonempty_homotopyOrbits_iso_orbitSpace_realization (X : Action TopCat.{u} G) :
    Nonempty (homotopyOrbits G X ≅ orbitSpace.obj (realization X)) :=
  ⟨realizationOrbitsIso (homogeneousBar G X)⟩

/-- `B(*, G, X) ≅ colim_G B(G, G, X)`: the homotopy orbits of `X` are the orbit space of the
realization `|B(G, G, X)|` of the homogeneous bar construction, the class of `([s], t)`
corresponding to the orbit of the class of `(s, t)`. -/
theorem exists_homotopyOrbits_iso_orbitSpace_realization (X : Action TopCat.{u} G) :
    ∃ e : homotopyOrbits G X ≅ orbitSpace.obj (realization X),
      ∀ (n : SimplexCategory) (s : ((homogeneousBar G X).obj (op n)).V) (t : toTop.{u}.obj n),
        e.hom (coend.ι (orbitsDiagram X) n
          ((Quot.mk _ s, t) : (((orbitsDiagram X).obj (op n)).obj n : TopCat.{u}))) =
        Quot.mk _ (coend.ι (realizationDiagram (homogeneousBar G X)) n
          ((s, t) : (((realizationDiagram (homogeneousBar G X)).obj (op n)).obj n :
            TopCat.{u}))) :=
  ⟨realizationOrbitsIso (homogeneousBar G X), realizationToOrbits_ι (homogeneousBar G X)⟩

/-! ### The projection `|B(G, G, X)| ⟶ X` -/

/-- The realization of a point is the free contractible `G`-space `|B(G, G, *)|`. -/
theorem realization_unit : realization (𝟙_ (Action TopCat.{u} G)) = barEG G :=
  rfl

/-- The projection `|B(G, G, X)| ⟶ X` on the underlying spaces. -/
noncomputable def realizationProjHom (X : Action TopCat.{u} G) : (realization X).V ⟶ X.V :=
  coend.desc (F := realizationDiagram (homogeneousBar G X))
    (fun n => TopCat.ofHom ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩)
    (fun i j g => by ext p; rfl)

/-- The projection on representatives: the class of `((g₀, …, gₙ), x)` and a point of the
`n`-simplex goes to `x`. -/
theorem realizationProjHom_ι (X : Action TopCat.{u} G) (n : SimplexCategory)
    (q : (((realizationDiagram (homogeneousBar G X)).obj (op n)).obj n : TopCat.{u})) :
    realizationProjHom X (coend.ι (realizationDiagram (homogeneousBar G X)) n q) = q.1.2 :=
  ConcreteCategory.congr_hom (coend.ι_desc _ _ n) q

/-- `|B(G, G, X)|` maps to `X` equivariantly, through the diagonal action on `Gⁿ⁺¹ × X`. -/
theorem nonempty_realization_hom (X : Action TopCat.{u} G) : Nonempty (realization X ⟶ X) := by
  refine ⟨{ hom := realizationProjHom X, comm := fun g => ?_ }⟩
  refine coend.hom_ext (F := realizationDiagram (homogeneousBar G X)) fun n => ?_
  ext q
  exact (congrArg (fun p => realizationProjHom X p)
    (realization_ρ_ι (homogeneousBar G X) g n q)).trans
      ((realizationProjHom_ι X n _).trans
        (congrArg (fun x => TopCat.Hom.hom (X.ρ g) x) (realizationProjHom_ι X n q).symm))

/-- `|B(G, G, ∅)|` is empty. -/
theorem isEmpty_realization (X : Action TopCat.{u} G) [IsEmpty X.V] : IsEmpty (realization X).V :=
  Function.isEmpty (realizationProjHom X)

/-- The face `d₀` of `B(*, G, X)` uses the action on `X`: on the levels `Gⁿ × X` of the orbits
(`exists_orbitSpace_homogeneousBar_equiv`) it sends `(k₁, …, kₙ₊₁; y)` to
`(k₁⁻¹ k₂, …, k₁⁻¹ kₙ₊₁; k₁⁻¹ y)`. -/
theorem orbitLevelEquiv_face_zero (X : Action TopCat.{u} G) (n : ℕ)
    (q : (Fin (n + 1) → G) × X.V) :
    orbitLevelEquiv X n (orbitSpace.map ((homogeneousBar G X).δ 0)
        ((orbitLevelEquiv X (n + 1)).symm q)) =
      (fun i => (q.1 0)⁻¹ * q.1 i.succ, TopCat.Hom.hom (X.ρ (q.1 0)⁻¹) q.2) :=
  rfl

/-- The other faces of `B(*, G, X)` delete a coordinate: on the levels `Gⁿ × X` of the orbits,
`dᵢ₊₁` sends `(k₁, …, kₙ₊₁; y)` to `(k₁, …, kᵢ, kᵢ₊₂, …, kₙ₊₁; y)`. -/
theorem orbitLevelEquiv_face_succ (X : Action TopCat.{u} G) (n : ℕ) (i : Fin (n + 1))
    (q : (Fin (n + 1) → G) × X.V) :
    orbitLevelEquiv X n (orbitSpace.map ((homogeneousBar G X).δ i.succ)
        ((orbitLevelEquiv X (n + 1)).symm q)) = (q.1 ∘ i.succAbove, q.2) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · show (1 : G)⁻¹ * (Fin.cons 1 q.1 : Fin (n + 2) → G) (i.succ.succAbove j.succ) = _
    rw [inv_one, one_mul, Fin.succ_succAbove_succ, Fin.cons_succ]
    rfl
  · show TopCat.Hom.hom (X.ρ (1 : G)⁻¹) q.2 = q.2
    rw [inv_one, ρ_one_apply]

/-! ### `G` acting on itself by translations: `G_{hG}` is contractible -/

variable (G) in
/-- The level `G × *` of `B(G, G, *)`: the group acting on itself by left translations. -/
abbrev translationSpace : Action TopCat.{u} G :=
  (homogeneousBar G (𝟙_ (Action TopCat.{u} G))).obj (op ⦋0⦌)

/-- Level `n` of `B(*, G, G) ≅ B(G, G, *)`: the orbit of `((g₀, …, gₙ), a)` corresponds to
`(a⁻¹ g₀, …, a⁻¹ gₙ)`, and `(h₀, …, hₙ)` to the orbit of `((h₀, …, hₙ), 1)`. -/
def translationLevelHomeo (n : SimplexCategoryᵒᵖ) :
    orbitSpace.obj ((homogeneousBar G (translationSpace G)).obj n) ≃ₜ
      ((homogeneousBar G (𝟙_ (Action TopCat.{u} G))).obj n).V where
  toFun := Quot.lift
    (fun p : ((homogeneousBar G (translationSpace G)).obj n).V =>
      ((fun i => (p.2.1 0)⁻¹ * p.1 i, p.2.2) :
        ((homogeneousBar G (𝟙_ (Action TopCat.{u} G))).obj n).V))
    (fun a b ⟨g, h⟩ => by
      rw [← h]
      refine Prod.ext (funext fun i => ?_) rfl
      show (a.2.1 0)⁻¹ * a.1 i = (g * a.2.1 0)⁻¹ * (g * a.1 i)
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left])
  invFun q := Quot.mk _ (q.1, ((fun _ => 1, q.2) : (translationSpace G).V))
  left_inv := Quot.ind fun p => Quot.sound ⟨p.2.1 0, Prod.ext
    (funext fun i => mul_inv_cancel_left (p.2.1 0) (p.1 i))
    (Prod.ext (funext fun i => by
      show p.2.1 0 * 1 = p.2.1 i
      rw [mul_one]
      exact congrArg p.2.1 (Subsingleton.elim (α := Fin 1) 0 i)) rfl)⟩
  right_inv q := Prod.ext (funext fun i => show (1 : G)⁻¹ * q.1 i = q.1 i by
    rw [inv_one, one_mul]) rfl
  continuous_toFun := continuous_quot_lift _ ((continuous_pi fun i =>
    (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).inv).mul
      ((continuous_apply i).comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun := continuous_quot_mk.comp (continuous_fst.prodMk
    ((continuous_pi fun _ => continuous_const).prodMk continuous_snd))

variable (G) in
/-- `B(*, G, G) ≅ B(G, G, *)` as simplicial spaces. -/
noncomputable def translationBarIso :
    homogeneousBar G (translationSpace G) ⋙ orbitSpace ≅
      homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _ :=
  NatIso.ofComponents (fun n => TopCat.isoOfHomeo (translationLevelHomeo n))
    (fun _ => TopCat.ext (Quot.ind fun _ => rfl))

/-- `G_{hG} ≃ *`: the homotopy orbits of `G` acting on itself by left translations (the level
`G × *` of the bar construction) are contractible; they are `|B(*, G, G)| ≅ |B(G, G, *)|`. -/
theorem contractibleSpace_homotopyOrbits_translation :
    ContractibleSpace (homotopyOrbits G
      ((homogeneousBar G (𝟙_ (Action TopCat.{u} G))).obj (op ⦋0⦌))) := by
  have h : ContractibleSpace (SimplicialObject.geometricRealization.obj
      (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _)) :=
    contractibleSpace_barEG (G := G)
  exact (TopCat.homeoOfIso
    (SimplicialObject.geometricRealization.mapIso (translationBarIso G))).contractibleSpace

end Action.Sanity.Topological

/-! ### A space with no cell structure -/

namespace Action.Sanity.Cantor

open CategoryTheory Limits HomotopicalAlgebra TopCat

/-- The Cantor set `ℕ → Bool`, with the action of the trivial group. -/
noncomputable def cantor : Action TopCat.{0} (Equiv.Perm (Fin 1)) :=
  Action.trivial _ (TopCat.of (ℕ → Bool))

/-- The same set, discrete. -/
noncomputable def cantorDiscrete : Action TopCat.{0} (Equiv.Perm (Fin 1)) :=
  Action.trivial _ (TopCat.discrete.obj (ℕ → Bool))

/-- The identity from the discrete set. -/
noncomputable def cantorProj : cantorDiscrete ⟶ cantor where
  hom := TopCat.ofHom (X := TopCat.discrete.obj (ℕ → Bool))
    ⟨fun x => x, continuous_bot⟩
  comm _ := rfl

/-- Cells lift along `cantorProj`, since disks are connected. -/
theorem hasLiftingProperty_cell (S : Type) [MulAction (Equiv.Perm (Fin 1)) S] (n : ℕ) :
    HasLiftingProperty (copowerMap (G := (Equiv.Perm (Fin 1))) S (diskBoundaryInclusion.{0} n))
      cantorProj := by
  refine ⟨fun {f g} sq => ?_⟩
  have hc : PreconnectedSpace (TopCat.disk.{0} n) := by
    have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    exact Homeomorph.ulift.symm.surjective.denseRange.preconnectedSpace
      Homeomorph.ulift.symm.continuous
  let z : TopCat.disk.{0} n := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let j := fun s : S => Sigma.ι (fun _ : S => TopCat.disk.{0} n) s
  let v : S → (TopCat.disk.{0} n → (ℕ → Bool)) := fun s x =>
    TopCat.Hom.hom (j s ≫ g.hom) x
  have hv : ∀ s x, v s x = v s z := fun s x =>
    let φ : TopCat.disk.{0} n ⟶ TopCat.of (ℕ → Bool) := j s ≫ g.hom
    (isPreconnected_range (TopCat.Hom.hom φ).continuous).subsingleton ⟨x, rfl⟩ ⟨z, rfl⟩
  let c : S → (TopCat.disk.{0} n ⟶ TopCat.discrete.obj (ℕ → Bool)) := fun s =>
    TopCat.ofHom (Y := TopCat.discrete.obj (ℕ → Bool))
      (ContinuousMap.const _ (show TopCat.discrete.obj (ℕ → Bool) from v s z))
  let l : (∐ fun _ : S => TopCat.disk.{0} n) ⟶ TopCat.discrete.obj (ℕ → Bool) :=
    Limits.Sigma.desc c
  have hm : ∀ {Z : TopCat.{0}} (k : (∐ fun _ : S => TopCat.disk.{0} n) ⟶ Z) (s : S),
      Sigma.ι (fun _ : S => TopCat.diskBoundary.{0} n) s ≫
        (copowerMap (G := (Equiv.Perm (Fin 1))) S (diskBoundaryInclusion.{0} n)).hom ≫ k =
      diskBoundaryInclusion.{0} n ≫ Sigma.ι (fun _ : S => TopCat.disk.{0} n) s ≫ k := fun k s =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ k) (Limits.Sigma.ι_map _ _)).trans (Category.assoc _ _ _))
  have hfac : ∀ (a : TopCat.diskBoundary.{0} n) (s : S),
      TopCat.Hom.hom f.hom (TopCat.Hom.hom (Sigma.ι (fun _ : S => TopCat.diskBoundary.{0} n) s) a) =
        v s z := by
    intro a s
    have h := congrArg (fun k => TopCat.Hom.hom (Sigma.ι (fun _ : S => TopCat.diskBoundary.{0} n) s
      ≫ k.hom) a) sq.w
    exact h.trans ((congrArg (fun k => TopCat.Hom.hom k a) (hm g.hom s)).trans (hv s _))
  exact ⟨⟨{
    l := { hom := l, comm := fun x => by
            rw [Subsingleton.elim x 1, map_one, map_one]
            exact (Category.id_comp _).trans (Category.comp_id _).symm }
    fac_left := Action.hom_ext _ _ (Sigma.hom_ext _ _ fun s => TopCat.ext fun a =>
      (congrArg (fun k => TopCat.Hom.hom k a) (hm l s)).trans
        ((congrArg (fun k => TopCat.Hom.hom k (TopCat.Hom.hom (diskBoundaryInclusion.{0} n) a))
          (Limits.Sigma.ι_desc c s)).trans (hfac a s).symm))
    fac_right := Action.hom_ext _ _ (Sigma.hom_ext _ _ fun s => TopCat.ext fun x =>
      (congrArg (fun k => TopCat.Hom.hom (k ≫ cantorProj.hom) x)
        (Limits.Sigma.ι_desc c s)).trans
        (hv s x).symm) }⟩⟩

/-- No transfinite composition of such cells is the Cantor set. -/
theorem false_of_cells {α : Type} {A B : α → Action TopCat.{0} (Equiv.Perm (Fin 1))}
    (g : ∀ i, A i ⟶ B i) (hg : ∀ i, HasLiftingProperty (g i) cantorProj)
    {J : Type} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (c : RelativeCellComplex.{0} (fun _ : J => g) (initial.to cantor)) : False := by
  have hp : (MorphismProperty.ofHoms g).rlp cantorProj := by
    rintro _ _ _ ⟨i⟩
    exact hg i
  have := MorphismProperty.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{0}
    (MorphismProperty.ofHoms g) J _ (RelativeCellComplex.transfiniteCompositionOfShape g c).mem
    _ hp
  have sq : CommSq (initial.to cantorDiscrete) (initial.to cantor) cantorProj (𝟙 cantor) :=
    ⟨initial.hom_ext _ _⟩
  let r : TopCat.of (ℕ → Bool) ⟶ TopCat.discrete.obj (ℕ → Bool) := sq.lift.hom
  have hr : ∀ x, TopCat.Hom.hom r x = x := fun x =>
    congrArg (fun k => TopCat.Hom.hom k.hom x) sq.fac_right
  have hd : DiscreteTopology (ℕ → Bool) := discreteTopology_iff_isOpen_singleton.2 fun x => by
    have h : @IsOpen (ℕ → Bool) ⊥ {x} := True.intro
    have := h.preimage (TopCat.Hom.hom r).continuous
    have e : (TopCat.Hom.hom r) ⁻¹' ({x} : Set (ℕ → Bool)) = ({x} : Set (ℕ → Bool)) :=
      Set.ext fun y => (iff_of_eq (congrArg (fun w : ℕ → Bool => w = x) (hr y)))
    exact e ▸ this
  have := finite_of_compact_of_discrete (X := ℕ → Bool)
  exact not_finite (ℕ → Bool)

/-- The Cantor set is not a cell complex: it is totally disconnected and not discrete. -/
theorem isEmpty_cellComplex_cantor :
    IsEmpty (CellComplex (Action.trivial (Equiv.Perm (Fin 1)) (TopCat.of (ℕ → Bool)))) :=
  ⟨fun c => @false_of_cells _ _ _ _ (fun p => @hasLiftingProperty_cell ((Equiv.Perm (Fin 1)) ⧸ p.1) _ p.2) c.J c.linearOrder
    c.orderBot c.succOrder c.wellFoundedLT c.cells⟩

end Action.Sanity.Cantor
