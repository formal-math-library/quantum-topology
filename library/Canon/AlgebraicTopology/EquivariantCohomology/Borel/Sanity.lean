import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Canon.Topology.FiberBundle.Principal
import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.LocallyConstant.Algebra
import Canon.AlgebraicTopology.HomotopyColimit.Borel.Sanity
import Canon.AlgebraicTopology.SingularCohomology.Functor
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

universe u

open CategoryTheory Limits MonoidalCategory TopCat Opposite SimplexCategory Simplicial

namespace Action.Sanity.EquivariantBorel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
/-- The empty `G`-space. -/
def empty : Action TopCat.{u} G := trivial G (TopCat.of PEmpty.{u + 1})

instance : IsEmpty (empty G).V := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty (TopCat.diskBoundary.{u} 0) := ⟨by
  rintro ⟨⟨p, hp⟩⟩
  simp [EuclideanSpace.norm_eq] at hp⟩

instance (H : Subgroup G) : IsEmpty (orbit G H ⊗ trivial G (diskBoundary.{u} 0)).V :=
  ⟨fun x => isEmptyElim (α := TopCat.diskBoundary.{u} 0) x.2⟩

variable (G) in
/-- `G` acting on itself by left translation, with its own topology. -/
def regular : Action TopCat.{u} G where
  V := TopCat.of G
  ρ :=
    { toFun g := TopCat.ofHom ⟨(g * ·), continuous_const_mul g⟩
      map_one' := TopCat.ext fun x => one_mul x
      map_mul' g h := TopCat.ext fun x => mul_assoc g h x }

variable (G) in
/-- The Borel construction `A ↦ (EG × A)/G` on the bar model `EG = |B(G, G, *)|`. -/
noncomputable def borelSpace : Action TopCat.{u} G ⥤ TopCat.{u} :=
  tensorLeft (barEG G) ⋙ orbitSpace

/-- The test functor `X ↦ (X → ℤ/2)`, contravariant by precomposition. -/
def zmodFunctions : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (X.unop → ZMod 2)
  map f := AddCommGrpCat.ofHom
    { toFun φ := φ ∘ TopCat.Hom.hom f.unop, map_zero' := rfl, map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Degenerate case: the empty `G`-space is a finite `G`-CW complex (no cells).
Catalogue: ht-def-finite-g-cw-complex-sanity-1. -/
theorem nonempty_finiteCellComplex_empty : Nonempty (FiniteCellComplex (empty G)) :=
  ⟨{ cells := 0
     skeleton := fun _ => empty G
     isEmpty_skeleton_zero := inferInstanceAs (IsEmpty (empty G).V)
     isotropy := Fin.elim0
     isClosed_isotropy := fun i => i.elim0
     dim := Fin.elim0
     attach := fun i => i.elim0
     incl := fun i => i.elim0
     characteristic := fun i => i.elim0
     isPushout := fun i => i.elim0
     iso := Iso.refl _
     continuous_action := continuous_def.2 fun _ _ => by
       convert isOpen_empty
       exact Set.eq_empty_of_isEmpty _ }⟩

/-- Degenerate case: a `G`-space with a finite `G`-CW structure with no cells is empty (the
filtration starts at `∅`, not at a point).
Catalogue: ht-def-finite-g-cw-complex-sanity-2. -/
theorem isEmpty_of_cells_eq_zero {X : Action TopCat.{u} G} (C : FiniteCellComplex X)
    (h : C.cells = 0) : IsEmpty X.V := by
  rcases C with ⟨n, skel, h0, _, _, _, _, _, _, _, iso, _⟩
  dsimp only at h
  subst h
  exact ⟨fun x => h0.false (TopCat.Hom.hom iso.inv.hom x)⟩

/-- Characterisation: for a closed subgroup `H`, the orbit cell `G/H × D⁰` is a finite `G`-CW
complex with exactly one cell (attached along `∂D⁰ = ∅`).
Catalogue: ht-def-finite-g-cw-complex-sanity-3. -/
theorem exists_finiteCellComplex_orbit (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ C : FiniteCellComplex (orbit G H ⊗ trivial G (disk.{u} 0)), C.cells = 1 :=
  ⟨{ cells := 1
     skeleton := Fin.cons (orbit G H ⊗ trivial G (diskBoundary.{u} 0))
       fun _ => orbit G H ⊗ trivial G (disk.{u} 0)
     isEmpty_skeleton_zero := inferInstanceAs (IsEmpty (orbit G H ⊗ trivial G (diskBoundary 0)).V)
     isotropy := fun _ => H
     isClosed_isotropy := fun _ => hH
     dim := fun _ => 0
     attach := fun i => match i with
       | ⟨0, _⟩ => 𝟙 _
       | ⟨_ + 1, h⟩ => absurd h (by omega)
     incl := fun i => match i with
       | ⟨0, _⟩ => orbitCellInclusion H 0
       | ⟨_ + 1, h⟩ => absurd h (by omega)
     characteristic := fun _ => 𝟙 _
     isPushout := fun i => match i with
       | ⟨0, _⟩ => IsPushout.of_id_fst
       | ⟨_ + 1, h⟩ => absurd h (by omega)
     iso := Iso.refl _
     continuous_action := by
       change Continuous fun p : G × ((G ⧸ H) × (disk.{u} 0 : Type u)) => (p.1 • p.2.1, p.2.2)
       exact (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
         (continuous_snd.comp continuous_snd) }, rfl⟩

/-- Agreement: `G/H` carries the quotient topology of `G` (not the discrete one), so `G ⟶ G/H` is
Mathlib's quotient map `QuotientGroup.mk`.
Catalogue: ht-def-finite-g-cw-complex-sanity-4. -/
theorem isQuotientMap_mk_orbit (H : Subgroup G) :
    @Topology.IsQuotientMap G (orbit G H).V _ _ (QuotientGroup.mk (s := H)) :=
  QuotientGroup.isQuotientMap_mk H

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

variable (G) in
/-- The simplicial-cosimplicial diagram whose coend is `|B(G, G, *)|`. -/
noncomputable abbrev barDiagram :=
  (realizationBifunctor (𝟭 SimplexCategory)).obj
    (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _)

/-- The point `((g₀, …, gₙ), u)` of level `n` of `|[n] ↦ Gⁿ⁺¹|` goes to `∑ uᵢ δ_{gᵢ}`. -/
noncomputable def vertexMeasureApp (n : SimplexCategory) :
    ((barDiagram G).obj (op n)).obj n → VertexMeasure G :=
  fun p => vertexMeasureOf (k := n.len + 1) p.1.1 p.2.down

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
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
  coend.desc (F := barDiagram G)
    (fun n => TopCat.ofHom ⟨vertexMeasureApp n, continuous_top⟩)
    (fun i j g => by
      ext p
      exact vertexMeasureOf_map g p.1.1 p.2.down)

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

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Being a Dirac measure is invariant under translation. -/
lemma isDirac_translate (g : G) (μ : VertexMeasure G) :
    (∃ x, (μ.translate g).1 = Finsupp.single x 1) ↔ ∃ x, μ.1 = Finsupp.single x 1 := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨g⁻¹ * x, Finsupp.ext fun y => ?_⟩
    rw [← Finsupp.mapDomain_apply (mul_right_injective g) μ.1 y]
    change (μ.translate g).1 (g * y) = _
    rw [hx, Finsupp.single_apply, Finsupp.single_apply]
    simp only [inv_mul_eq_iff_eq_mul]
  · rintro ⟨x, hx⟩
    exact ⟨g * x, by
      change Finsupp.mapDomain (g * ·) μ.1 = _
      rw [hx, Finsupp.mapDomain_single]⟩

variable (G) in
/-- The `G`-invariant predicate on `EG ×_G *` saying that the vertex measure of a point is a
Dirac measure (a single vertex with weight `1`); it is well defined on the quotient because
translation by `G` preserves being Dirac. -/
def borelIsDirac : (borelSpace G).obj (𝟙_ (Action TopCat.{u} G)) → Prop :=
  Quot.lift (fun q => ∃ x, (vertexMeasure G q.1).1 = Finsupp.single x 1) (by
    rintro a _ ⟨g, rfl⟩
    change _ = ∃ x, (vertexMeasure G (TopCat.Hom.hom ((barEG G).ρ g) a.1)).1 = _
    rw [vertexMeasure_ρ, isDirac_translate])

/-- The midpoint of the `1`-simplex. -/
noncomputable def edgeMid : toTop.{u}.obj ⦋1⦌ :=
  ULift.up (⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩ :
    stdSimplex ℝ (Fin 2))

/-- Degenerate case: `EG ×_G ∅ = ∅` (the Borel construction sees `A`, not only `BG`).
Catalogue: ht-con-borel-equivariant-cohomology-sanity-1. -/
theorem isEmpty_borelSpace_empty : IsEmpty ((borelSpace G).obj (empty G)) :=
  ⟨fun x => by
    obtain ⟨p⟩ := x
    exact isEmptyElim p.2⟩

/-- Test (`EG ×_G * = BG`): for `G ≠ 1` the Borel construction on a point is not a point; the
vertex `[1]` and the midpoint of the edge `[1, g]` of `|B(G, G, *)|` stay distinct in `BG`.
Catalogue: ht-con-borel-equivariant-cohomology-sanity-2. -/
theorem nontrivial_borelSpace_point [Nontrivial G] :
    Nontrivial ((borelSpace G).obj (𝟙_ (Action TopCat.{u} G))) := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let u : toTop.{u}.obj ⦋0⦌ := Classical.arbitrary _
  let q0 : ((barDiagram G).obj (op ⦋0⦌)).obj ⦋0⦌ := ((fun _ => 1, PUnit.unit), u)
  let q1 : ((barDiagram G).obj (op ⦋1⦌)).obj ⦋1⦌ :=
    (((![1, g] : Fin 2 → G), PUnit.unit), edgeMid)
  have h0 : vertexMeasure G (coend.ι (barDiagram G) ⦋0⦌ q0) = vertexMeasureApp ⦋0⦌ q0 :=
    ConcreteCategory.congr_hom (coend.ι_desc _ _ ⦋0⦌) q0
  have h1 : vertexMeasure G (coend.ι (barDiagram G) ⦋1⦌ q1) = vertexMeasureApp ⦋1⦌ q1 :=
    ConcreteCategory.congr_hom (coend.ι_desc _ _ ⦋1⦌) q1
  refine ⟨⟨TopCat.Hom.hom (orbitProjection _) (coend.ι (barDiagram G) ⦋0⦌ q0, PUnit.unit),
    TopCat.Hom.hom (orbitProjection _) (coend.ι (barDiagram G) ⦋1⦌ q1, PUnit.unit),
    fun h => ?_⟩⟩
  have e : (∃ x, (vertexMeasureApp ⦋0⦌ q0).1 = Finsupp.single x 1) =
      ∃ x, (vertexMeasureApp ⦋1⦌ q1).1 = Finsupp.single x 1 := by
    rw [← h0, ← h1]
    exact congrArg (borelIsDirac G) h
  have hv : ∃ x, (vertexMeasureApp ⦋0⦌ q0).1 = Finsupp.single x 1 := by
    refine ⟨1, ?_⟩
    have hs := stdSimplex.sum_eq_one (u.down : stdSimplex ℝ (Fin 1))
    rw [Fin.sum_univ_one] at hs
    change (∑ i : Fin 1, Finsupp.single (1 : G)
      (Subtype.val (u.down : stdSimplex ℝ (Fin 1)) i)) = _
    rw [Fin.sum_univ_one]
    exact congrArg (Finsupp.single 1) hs
  obtain ⟨x, hx⟩ := e ▸ hv
  have hx1 := congrArg (fun μ : G →₀ ℝ => μ 1) hx
  change (∑ i : Fin 2, Finsupp.single ((![1, g] : Fin 2 → G) i) (1 / 2 : ℝ)) 1 = _ at hx1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.coe_add,
    Pi.add_apply] at hx1
  simp [Finsupp.single_apply, hg] at hx1
  split_ifs at hx1 <;> norm_num at hx1

/-- `ℤˣ = {1, -1}` is not the trivial group. -/
theorem nontrivial_intUnits : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩

/-- Non-instance: the Borel construction is not the orbit-space functor. For `G = ℤˣ = {±1}`
the space `EG ×_G * = BG` has more than one point, while `*/G` is a point.
Catalogue: ht-con-borel-equivariant-cohomology-sanity-2. -/
theorem borelSpace_intUnits_ne_orbitSpace :
    borelSpace ℤˣ ≠ (orbitSpace : Action TopCat.{0} ℤˣ ⥤ TopCat.{0}) := by
  intro h
  have := nontrivial_intUnits
  have hn := nontrivial_borelSpace_point (G := ℤˣ)
  rw [h] at hn
  have hs : Subsingleton (orbitSpace.obj (𝟙_ (Action TopCat.{0} ℤˣ))) :=
    ⟨fun x y => Quot.induction_on₂ x y fun (p q : PUnit.{1}) => congrArg _ (Subsingleton.elim p q)⟩
  exact not_subsingleton_iff_nontrivial.2 hn hs

/-- `G` acting on itself is a principal `G`-bundle over its orbit space (a point).
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f-sanity-1. -/
theorem isPrincipal_regular : IsPrincipal (regular G) := by
  have hproj (x : G) (v : orbitSpace.obj (regular G)) :
      TopCat.Hom.hom (orbitProjection (regular G)) x = v := by
    obtain ⟨z⟩ := v
    exact Quot.sound ⟨@id G z * x⁻¹, inv_mul_cancel_right (@id G z) x⟩
  intro _
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _,
    { toFun := fun p => ⟨p.1, Set.mem_univ _⟩
      invFun := fun x => (x.1, ⟨TopCat.Hom.hom (orbitProjection _) x.1, Set.mem_univ _⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (hproj p.1 p.2))
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.subtype_mk _
      continuous_invFun := continuous_subtype_val.prodMk
        (((orbitProjection (regular G)).hom.continuous.comp continuous_subtype_val).subtype_mk _) },
    fun g h v => ⟨rfl, hproj h v⟩⟩

/-- The left action of `X` read as a right action, `op g • x = ρ(g⁻¹) x`. -/
abbrev rightAction (X : Action TopCat.{u} G) : MulAction Gᵐᵒᵖ X.V where
  smul g x := TopCat.Hom.hom (X.ρ g.unop⁻¹) x
  one_smul x := by
    change TopCat.Hom.hom (X.ρ (1 : G)⁻¹) x = x
    rw [inv_one, ρ_one]
    rfl
  mul_smul g h x := by
    change TopCat.Hom.hom (X.ρ (h.unop * g.unop)⁻¹) x = _
    rw [mul_inv_rev, map_mul, End.mul_def]
    rfl

/-- A principal `G`-space has a jointly continuous action. -/
lemma continuous_action_of_isPrincipal {X : Action TopCat.{u} G} (hX : IsPrincipal X) :
    Continuous fun p : G × X.V => TopCat.Hom.hom (X.ρ p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g, x⟩ => ?_
  obtain ⟨U, hU, hx, φ, hφ⟩ := hX (orbitProjection X x)
  have hW : IsOpen (orbitProjection X ⁻¹' U) := hU.preimage (orbitProjection X).hom.continuous
  let j : G × (orbitProjection X ⁻¹' U : Set X.V) → G × X.V := Prod.map id Subtype.val
  have hj : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.id.prodMap hW.isOpenEmbedding_subtypeVal
  have hc : (fun p : G × X.V => TopCat.Hom.hom (X.ρ p.1) p.2) ∘ j =
      fun p => (φ (p.1 * (φ.symm p.2).1, (φ.symm p.2).2) : X.V) := by
    funext ⟨k, w⟩
    simp only [Function.comp_apply, j, Prod.map_apply, id_eq]
    rw [(hφ _ _ _).1, Prod.mk.eta, φ.apply_symm_apply]
  refine (hj.isInducing.continuousAt_iff' (x := (g, ⟨x, hx⟩))
    (hj.isOpen_range.mem_nhds (Set.mem_range_self _))).1 ?_
  rw [hc]
  exact (continuous_subtype_val.comp (φ.continuous.comp ((continuous_fst.mul
    (continuous_fst.comp (φ.symm.continuous.comp continuous_snd))).prodMk
    (continuous_snd.comp (φ.symm.continuous.comp continuous_snd))))).continuousAt

open Topology in
/-- A principal `G`-space is a `PrincipalBundle` over its orbit space, with total space `X.V`, the
right action `x · g = g⁻¹ · x` and projection `orbitProjection X`. -/
theorem exists_principalBundle_of_isPrincipal {X : Action TopCat.{u} G} (hX : IsPrincipal X) :
    ∃ P : PrincipalBundle.{u} G (orbitSpace.obj X), ∃ e : P.E ≃ₜ X.V,
      (∀ p, orbitProjection X (e p) = P.proj p) ∧
        ∀ (g : G) (p : P.E), e (MulOpposite.op g • p) = TopCat.Hom.hom (X.ρ g⁻¹) (e p) := by
  let := rightAction X
  have : ContinuousSMul Gᵐᵒᵖ X.V := ⟨(continuous_action_of_isPrincipal hX).comp
    ((continuous_inv.comp (MulOpposite.continuous_unop.comp continuous_fst)).prodMk continuous_snd)⟩
  refine ⟨{ E := X.V
            proj := orbitProjection X
            proj_smul := fun g p => ?_
            exists_trivialization := fun y => ?_ },
    Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩
  · exact (Quot.sound ⟨g.unop⁻¹, rfl⟩).symm
  obtain ⟨U, hU, hy, φ, hφ⟩ := hX y
  have hW : IsOpen (orbitProjection X ⁻¹' U) := hU.preimage (orbitProjection X).hom.continuous
  have : Nonempty (U × G) := ⟨(⟨y, hy⟩, 1)⟩
  let Φ : U × G ≃ₜ (orbitProjection X ⁻¹' U : Set X.V) :=
    ((Homeomorph.prodComm U G).trans ((Homeomorph.inv G).prodCongr (Homeomorph.refl U))).trans φ
  let σ : U × G → X.V := Subtype.val ∘ Φ
  have hσ : IsOpenEmbedding σ := hW.isOpenEmbedding_subtypeVal.comp Φ.isOpenEmbedding
  let τ : U × G → orbitSpace.obj X × G := Prod.map Subtype.val id
  have hτ : IsOpenEmbedding τ := hU.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let e := (hσ.toOpenPartialHomeomorph σ).symm.trans (hτ.toOpenPartialHomeomorph τ)
  have he (q : U × G) : e (σ q) = τ q := by
    change τ ((hσ.toOpenPartialHomeomorph σ).symm (σ q)) = τ q
    rw [hσ.toOpenPartialHomeomorph_left_inv]
  have hrange : Set.range σ = orbitProjection X ⁻¹' U := by
    rw [Set.range_comp, Φ.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  have hs : e.source = Set.range σ := by
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]
  refine ⟨{ e with
    baseSet := U
    open_baseSet := hU
    source_eq := by rw [← hrange]; exact hs
    target_eq := by
      simp only [e, τ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.range_prodMap, Subtype.range_coe,
        Set.range_id, IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ,
        Set.inter_univ]
    proj_toFun := fun p hp => ?_ }, hy, fun p hp g => ?_⟩
  · obtain ⟨q, rfl⟩ := hs ▸ hp
    rw [he]
    exact ((hφ 1 q.2⁻¹ q.1).2).symm
  · obtain ⟨⟨v, k⟩, rfl⟩ := hs ▸ hp
    have hg : MulOpposite.op g • σ (v, k) = σ (v, k * g) := by
      change TopCat.Hom.hom (X.ρ g⁻¹) (φ (k⁻¹, v) : X.V) = (φ ((k * g)⁻¹, v) : X.V)
      rw [mul_inv_rev, (hφ g⁻¹ k⁻¹ v).1]
    change (e _).2 = (e (σ (v, k))).2 * g
    rw [hg, he, he]
    rfl

/-- Conversely, a `PrincipalBundle` over `X/G` whose total space is `X.V` with the right action
`x · g = g⁻¹ · x` and projection `orbitProjection X` makes `X` principal. -/
theorem isPrincipal_of_principalBundle {X : Action TopCat.{u} G}
    (P : PrincipalBundle.{u} G (orbitSpace.obj X)) (e : P.E ≃ₜ X.V)
    (hp : ∀ p, orbitProjection X (e p) = P.proj p)
    (hρ : ∀ (g : G) (p : P.E), e (MulOpposite.op g • p) = TopCat.Hom.hom (X.ρ g⁻¹) (e p)) :
    IsPrincipal X := by
  intro y
  obtain ⟨t, hy, ht⟩ := P.exists_trivialization y
  let Ψ := t.preimageHomeomorph subset_rfl
  let E' : (P.proj ⁻¹' t.baseSet : Set P.E) ≃ₜ (orbitProjection X ⁻¹' t.baseSet : Set X.V) :=
    e.subtype fun q => by rw [Set.mem_preimage, Set.mem_preimage, hp]
  have hΨ (v : t.baseSet) (k : G) : P.proj (Ψ.symm (v, k)) = v ∧ (t (Ψ.symm (v, k))).2 = k := by
    have h := Ψ.apply_symm_apply (v, k)
    rw [Bundle.Trivialization.preimageHomeomorph_apply] at h
    exact ⟨congrArg Subtype.val (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩
  refine ⟨t.baseSet, t.open_baseSet, hy,
    ((((Homeomorph.inv G).prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodComm _ _)).trans
      Ψ.symm).trans E', fun g h v => ⟨?_, ?_⟩⟩
  · change e (Ψ.symm (v, (g * h)⁻¹)) = TopCat.Hom.hom (X.ρ g) (e (Ψ.symm (v, h⁻¹)))
    have hq : P.proj (MulOpposite.op g⁻¹ • (Ψ.symm (v, h⁻¹) : P.E)) ∈ t.baseSet := by
      rw [P.proj_smul, (hΨ v h⁻¹).1]
      exact v.2
    have h1 : Ψ.symm (v, (g * h)⁻¹) = ⟨MulOpposite.op g⁻¹ • (Ψ.symm (v, h⁻¹) : P.E), hq⟩ := by
      rw [Homeomorph.symm_apply_eq, Bundle.Trivialization.preimageHomeomorph_apply]
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (v : orbitSpace.obj X) = P.proj (MulOpposite.op g⁻¹ • (Ψ.symm (v, h⁻¹) : P.E))
        rw [P.proj_smul, (hΨ v h⁻¹).1]
      · change (g * h)⁻¹ = (t (MulOpposite.op g⁻¹ • (Ψ.symm (v, h⁻¹) : P.E))).2
        rw [ht _ (t.mem_source.2 (by rw [(hΨ v h⁻¹).1]; exact v.2)), (hΨ v h⁻¹).2, mul_inv_rev]
    rw [h1, hρ, inv_inv]
  · change orbitProjection X (e (Ψ.symm (v, h⁻¹))) = v
    rw [hp, (hΨ v h⁻¹).1]

/-- Agreement with `PrincipalBundle` (`Canon.Topology.FiberBundle.Principal`): `X` is principal iff
`X.V`, with the right action `x · g = g⁻¹ · x` and projection `orbitProjection X`, underlies a
principal `G`-bundle over `X/G` (the fibre coordinate is inverted: `G × U ≅ U × G`,
`(h, v) ↦ (v, h⁻¹)`).
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f-sanity-4. -/
theorem isPrincipal_iff_exists_principalBundle {X : Action TopCat.{u} G} :
    IsPrincipal X ↔ ∃ P : PrincipalBundle.{u} G (orbitSpace.obj X), ∃ e : P.E ≃ₜ X.V,
      (∀ p, orbitProjection X (e p) = P.proj p) ∧
        ∀ (g : G) (p : P.E), e (MulOpposite.op g • p) = TopCat.Hom.hom (X.ρ g⁻¹) (e p) :=
  ⟨exists_principalBundle_of_isPrincipal, fun ⟨P, e, hp, hρ⟩ =>
    isPrincipal_of_principalBundle P e hp hρ⟩

omit [IsTopologicalGroup G] in
/-- Degenerate case: the empty `G`-space is principal (over the empty orbit space).
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f-sanity-5. -/
theorem isPrincipal_empty : IsPrincipal (empty G) := by
  rintro ⟨x⟩
  exact isEmptyElim x

omit [IsTopologicalGroup G] in
/-- A principal `G`-space has a free action. -/
theorem eq_one_of_isPrincipal {X : Action TopCat.{u} G} (hX : IsPrincipal X) {g : G} {x : X.V}
    (h : TopCat.Hom.hom (X.ρ g) x = x) : g = 1 := by
  obtain ⟨U, -, hx, φ, hφ⟩ := hX (orbitProjection X x)
  set q := φ.symm ⟨x, hx⟩ with hq
  have h1 : φ (g * q.1, q.2) = φ q := Subtype.ext <| by
    rw [(hφ g q.1 q.2).1, Prod.mk.eta, hq, φ.apply_symm_apply]
    exact h
  exact mul_eq_right.1 (Prod.ext_iff.1 (φ.injective h1)).1

omit [IsTopologicalGroup G] in
/-- Non-instance: for `G ≠ 1` a point with the trivial action is not principal (principal actions
are free).
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f-sanity-6. -/
theorem not_isPrincipal_point [Nontrivial G] :
    ¬ IsPrincipal (trivial G (TopCat.of PUnit.{u + 1})) := fun hX => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (eq_one_of_isPrincipal hX (x := PUnit.unit) (Subsingleton.elim (α := PUnit.{u + 1}) _ _))

omit [IsTopologicalGroup G] in
/-- Agreement: the naive theory `A_Gⁿ(X) = Aⁿ(X/G)` has the expected naturality (the comparison is
with `A` of the orbit space, not of the total space).
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f-sanity-2. -/
theorem nonempty_freeActionNaturality_orbitSpace (A : ℤ → TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Nonempty (FreeActionNaturality (G := G) A fun n => orbitSpace.op ⋙ A n) :=
  ⟨⟨fun _ => Iso.refl _⟩⟩

/-- Non-instance: the zero theory does not have the expected naturality against `X ↦ (X → ℤ/2)`,
since `G` acting on itself is principal and `(G/G → ℤ/2) ≠ 0`.
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f-sanity-3. -/
theorem isEmpty_freeActionNaturality_zero :
    IsEmpty (FreeActionNaturality (G := G) (fun _ => zmodFunctions)
      fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})) := by
  refine ⟨fun N => ?_⟩
  let P : ObjectProperty.FullSubcategory (IsPrincipal (G := G)) := ⟨regular G, isPrincipal_regular⟩
  let e := (N.iso 0).app (op P)
  have key (f : orbitSpace.obj (regular G) → ZMod 2) : e.hom.hom (e.inv.hom f) = f :=
    congrArg (fun k => k.hom f) e.inv_hom_id
  have h01 : (fun _ => 0 : orbitSpace.obj (regular G) → ZMod 2) = fun _ => 1 :=
    (key _).symm.trans ((congrArg e.hom.hom
      (Subsingleton.elim (α := PUnit.{u + 1}) (e.inv.hom fun _ => 0) (e.inv.hom fun _ => 1))).trans
      (key _))
  exact absurd (congrFun h01 (TopCat.Hom.hom (orbitProjection (regular G)) (1 : G))) (by decide)

namespace Prep

/-- The map out of an empty `G`-space. -/
def fromEmpty {X Y : Action TopCat.{u} G} [IsEmpty X.V] : X ⟶ Y where
  hom := TopCat.ofHom ⟨isEmptyElim, continuous_of_discreteTopology⟩
  comm _ := TopCat.ext fun x => isEmptyElim x

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma fromEmpty_ext {X Y : Action TopCat.{u} G} [IsEmpty X.V] (f g : X ⟶ Y) : f = g :=
  Action.Hom.ext (TopCat.ext fun x => isEmptyElim x)

instance epi_of_isEmpty {X Y : Action TopCat.{u} G} [IsEmpty Y.V] (f : X ⟶ Y) : Epi f :=
  ⟨fun _ _ _ => fromEmpty_ext _ _⟩

variable (G) in
/-- The bifunctor `([m], [n]) ↦ Gᵐ⁺¹ × Δⁿ` whose coend is `|B(G, G, *)|`. -/
noncomputable abbrev barBifunctor :=
  (realizationBifunctor (𝟭 SimplexCategory)).obj
    (homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _)

/-- The point `|(g₀, …, gₙ), t|` of `|B(G, G, *)|`. -/
noncomputable def barPoint {n : SimplexCategory} (x : Fin (n.len + 1) → G)
    (t : toTop.{u}.obj n) : (barEG G).V :=
  coend.ι (barBifunctor G) n ((x, PUnit.unit), t)

lemma continuous_barPoint {n : SimplexCategory} (x : Fin (n.len + 1) → G) :
    Continuous (barPoint (n := n) x) :=
  (coend.ι (barBifunctor G) n).hom.continuous.comp (continuous_const.prodMk continuous_id)

/-- The face identification `|θ^* x, t| = |x, θ_* t|`. -/
lemma barPoint_comp {m n : SimplexCategory} (θ : m ⟶ n) (x : Fin (n.len + 1) → G)
    (t : toTop.{u}.obj m) : barPoint (x ∘ θ.toOrderHom) t = barPoint x (toTop.map θ t) :=
  ConcreteCategory.congr_hom (coend.condition (barBifunctor G) θ) ((x, PUnit.unit), t)

/-- A continuous `Bool`-valued function takes the same value at `|x, t|` and at the vertex
`|x ∘ θ, *|`, for any vertex `θ : [0] ⟶ [n]`. -/
lemma barPoint_vertex {h : (barEG G).V → Bool} (hh : Continuous h) {n : SimplexCategory}
    (x : Fin (n.len + 1) → G) (t : toTop.{u}.obj n) (θ : ⦋0⦌ ⟶ n) :
    h (barPoint x t) = h (barPoint (x ∘ θ.toOrderHom) default) := by
  rw [barPoint_comp]
  exact PreconnectedSpace.constant inferInstance (hh.comp (continuous_barPoint x))

/-- `|B(G, G, *)|` is connected: every simplex is, and the edge `(g, 1)` joins each vertex `(g)`
to the vertex `(1)`. -/
instance preconnectedSpace_barEG : PreconnectedSpace (barEG G).V := by
  refine preconnectedSpace_of_forall_constant fun h hh => ?_
  let c := h (barPoint (n := ⦋0⦌) (fun _ => (1 : G)) default)
  have hv (g : G) : h (barPoint (n := ⦋0⦌) (fun _ => g) default) = c := by
    let x : Fin 2 → G := ![g, 1]
    have h0 := barPoint_vertex hh (n := ⦋1⦌) x (Classical.arbitrary _) (SimplexCategory.const _ _ 0)
    have h1 := barPoint_vertex hh (n := ⦋1⦌) x (Classical.arbitrary _) (SimplexCategory.const _ _ 1)
    exact h0.symm.trans h1
  have key : TopCat.ofHom ⟨fun p => ULift.up.{u} (h p), continuous_uliftUp.comp hh⟩ =
      (TopCat.ofHom ⟨fun _ => ULift.up.{u} c, continuous_const⟩ :
        (barEG G).V ⟶ TopCat.of (ULift.{u} Bool)) := by
    refine coend.hom_ext fun n => ?_
    ext ⟨⟨x, ⟨⟩⟩, t⟩
    change h (barPoint x t) = c
    rw [barPoint_vertex hh x t (SimplexCategory.const _ _ 0)]
    exact hv (x 0)
  intro p q
  have hp := congrArg ULift.down (ConcreteCategory.congr_hom key p)
  have hq := congrArg ULift.down (ConcreteCategory.congr_hom key q)
  exact hp.trans hq.symm

/-- `H⁰(−; ℤ)` as locally constant `ℤ`-valued functions, contravariant by pullback. -/
noncomputable def locallyConstantInt : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (LocallyConstant X.unop ℤ)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

end Prep

namespace Prep

/-- The one-cell `G`-space `G/H × D⁰`. -/
noncomputable abbrev orbitCell (H : Subgroup G) : Action TopCat.{u} G :=
  orbit G H ⊗ trivial G (disk.{u} 0)

/-- The two-stage filtration `∅ ⟶ G/H × D⁰`. -/
noncomputable def orbitSkeleton (H : Subgroup G) : Fin 2 → Action TopCat.{u} G := fun i =>
  match i with
  | 0 => empty G
  | 1 => orbitCell H

instance isEmpty_orbitSkeleton_zero (H : Subgroup G) :
    IsEmpty (orbitSkeleton H (Fin.castSucc (0 : Fin 1))).V :=
  inferInstanceAs (IsEmpty (empty G).V)

/-- `G/H × D⁰`, one equivariant `0`-cell of isotropy `H` attached to `∅`, as a finite `G`-CW
complex. -/
noncomputable def orbitCellComplex (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    FiniteCellComplex (orbitCell H) where
  cells := 1
  skeleton := orbitSkeleton H
  isEmpty_skeleton_zero := inferInstanceAs (IsEmpty (empty G).V)
  isotropy _ := H
  isClosed_isotropy _ := hH
  dim _ := 0
  attach := fun i => match i with
    | 0 => fromEmpty
  incl := fun i => match i with
    | 0 => fromEmpty
  characteristic := fun i => match i with
    | 0 => 𝟙 _
  isPushout := fun i => match i with
    | 0 => (@IsPushout.of_horiz_isIso_epi _ _ _ _ _ _ _ _ _ _ inferInstance
      (IsIso.id (orbitCell H)) ⟨fromEmpty_ext _ _⟩)
  iso := Iso.refl _
  continuous_action := by
    change Continuous fun p : G × ((G ⧸ H) × disk.{u} 0) => (p.1 • p.2.1, p.2.2)
    exact (continuous_smul.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)

/-- The projection `EG × A ⟶ A`. -/
noncomputable def barSnd (A : Action TopCat.{u} G) : barEG G ⊗ A ⟶ A where
  hom := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  comm _ := rfl

/-- The comparison `EG ×_G A ⟶ A/G`, `[e, a] ↦ [a]`. -/
noncomputable def borelToOrbit (A : Action TopCat.{u} G) :
    (borelSpace G).obj A ⟶ orbitSpace.obj A :=
  orbitSpace.map (barSnd A)

/-- The base vertex `|(1), *|` of `EG`. -/
noncomputable def barBase : (barEG G).V := barPoint (n := SimplexCategory.mk 0) (fun _ => 1) default

/-- A locally constant function on `EG ×_G A` does not see the `EG` coordinate. -/
lemma locallyConstant_borel_apply {A : Action TopCat.{u} G}
    (f : LocallyConstant ((borelSpace G).obj A) ℤ) (e e' : (barEG G).V) (a : A.V) :
    f (Quot.mk _ (e, a)) = f (Quot.mk _ (e', a)) :=
  (f.comap (⟨fun e => Quot.mk _ (e, a), continuous_quot_mk.comp
    (continuous_id.prodMk continuous_const)⟩ : C((barEG G).V, (borelSpace G).obj A))
    ).apply_eq_of_preconnectedSpace e e'

/-- A locally constant function on `EG ×_G A` descends to `A/G`. -/
noncomputable def descend {A : Action TopCat.{u} G}
    (f : LocallyConstant ((borelSpace G).obj A) ℤ) : LocallyConstant (orbitSpace.obj A) ℤ where
  toFun := Quot.lift (fun a => f (Quot.mk _ (barBase, a))) fun a b ⟨g, hg⟩ => by
    subst hg
    exact (congrArg f (Quot.sound ⟨g, rfl⟩)).trans (locallyConstant_borel_apply f
      (TopCat.Hom.hom ((barEG G).ρ g) barBase) barBase _)
  isLocallyConstant := (IsLocallyConstant.iff_continuous _).2 <|
    continuous_quot_lift _ (f.continuous.comp
      (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)))

/-- Pullback along `EG ×_G A ⟶ A/G` is an isomorphism on locally constant functions. -/
noncomputable def borelToOrbitEquiv (A : Action TopCat.{u} G) :
    LocallyConstant (orbitSpace.obj A) ℤ ≃+ LocallyConstant ((borelSpace G).obj A) ℤ where
  __ := LocallyConstant.comapAddMonoidHom (borelToOrbit A).hom
  invFun := descend
  left_inv _ := LocallyConstant.ext <| Quot.ind fun _ => rfl
  right_inv f := LocallyConstant.ext <| Quot.ind fun ⟨e, a⟩ =>
    locallyConstant_borel_apply f barBase e a

variable (G) in
/-- `H⁰(EG ×_G A) ≅ H⁰(A/G)`, natural in the `G`-space `A`. -/
noncomputable def borelH0Iso :
    (borelSpace G).op ⋙ locallyConstantInt.{u} ≅ orbitSpace.op ⋙ locallyConstantInt.{u} :=
  (NatIso.ofComponents (fun A => (borelToOrbitEquiv A.unop).toAddCommGrpIso) fun _ => by
    ext φ : 2
    exact LocallyConstant.ext <| Quot.ind fun _ => rfl).symm

variable (G) in
/-- The comparison for the zero functor. -/
noncomputable def borelZeroIso :
    (borelSpace G).op ⋙ (Functor.const TopCat.{u}ᵒᵖ).obj (AddCommGrpCat.of PUnit.{u + 1}) ≅
      orbitSpace.op ⋙ (Functor.const TopCat.{u}ᵒᵖ).obj (AddCommGrpCat.of PUnit.{u + 1}) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- `H⁰(−; ℤ)` in degree `0` and zero in every other degree: the degree-`0` part of ordinary
cohomology `Hⁿ(−; ℤ)`. -/
noncomputable def degreeZeroH : ℤ → TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} := fun n =>
  if n = 0 then locallyConstantInt else (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})

variable (G) in
/-- `E_Gⁿ(A) ≅ Eⁿ(A/G)` for `E = degreeZeroH`, natural in the `G`-space `A`. -/
noncomputable def borelDegreeZeroIso (n : ℤ) :
    (borelSpace G).op ⋙ degreeZeroH.{u} n ≅ orbitSpace.op ⋙ degreeZeroH.{u} n :=
  if h : n = 0 then
    eqToIso (by rw [degreeZeroH, if_pos h]) ≪≫ borelH0Iso G ≪≫
      eqToIso (by rw [degreeZeroH, if_pos h])
  else
    eqToIso (by rw [degreeZeroH, if_neg h]) ≪≫ borelZeroIso G ≪≫
      eqToIso (by rw [degreeZeroH, if_neg h])

variable (G) in
/-- Borel equivariant cohomology of `degreeZeroH` (`H⁰(−; ℤ)` in degree `0`) has the expected
naturality for free actions: `H⁰(EG ×_G X) ≅ H⁰(X/G)`, natural in principal `G`-spaces `X`. -/
noncomputable def borelFreeActionNaturality :
    FreeActionNaturality (G := G) degreeZeroH.{u}
      (fun n => (borelSpace G).op ⋙ degreeZeroH.{u} n) where
  iso n := Functor.isoWhiskerLeft (ObjectProperty.ι (IsPrincipal (G := G))).op
    (borelDegreeZeroIso G n)

end Prep

section ClassifyingSpace

variable (G) in
/-- The classifying space `BG = EG/G`, `EG = |B(G, G, *)|` the bar model. -/
noncomputable abbrev barBG : TopCat.{u} := orbitSpace.obj (barEG G)

/-- The Borel construction on a one-point `G`-space is `BG`: `[e, x] ↦ [e]`. -/
noncomputable def borelPointHomeo (X : Action TopCat.{u} G) [Subsingleton X.V] (x₀ : X.V) :
    (borelSpace G).obj X ≃ₜ barBG G where
  toFun := Quot.lift (fun p : (barEG G ⊗ X).V => (Quot.mk _ p.1 : barBG G))
    fun _ _ ⟨g, hg⟩ => Quot.sound ⟨g, congrArg Prod.fst hg⟩
  invFun := Quot.lift (fun e : (barEG G).V =>
      (Quot.mk _ ((e, x₀) : (barEG G ⊗ X).V) : (borelSpace G).obj X))
    fun _ _ ⟨g, hg⟩ => Quot.sound ⟨g, Prod.ext hg (Subsingleton.elim _ _)⟩
  left_inv := Quot.ind fun _ => congrArg (Quot.mk _) (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv := Quot.ind fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_fst)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_id.prodMk continuous_const))

end ClassifyingSpace

/-- The circle `T = S¹` acting on itself by rotation, as one free `T`-cell `T/1 × D⁰`: a
nonempty finite `T`-CW complex (Lurie, A survey of elliptic cohomology, §3.4, finite `T`-space).
Catalogue: ht-def-finite-g-cw-complex. -/
noncomputable def circleCell_prepWitness :
    FiniteCellComplex (Prep.orbitCell (⊥ : Subgroup Circle)) :=
  Prep.orbitCellComplex ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)

/-- Borel equivariant cohomology for the circle group `T` acting on principal `T`-spaces `X`:
`H⁰_T(X) = H⁰(ET ×_T X) ≅ H⁰(X/T)` (locally constant `ℤ`-valued functions), naturally in `X`, the
other degrees being zero (Lurie, §2: the expected naturality of `A_T` for free actions).
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f. -/
noncomputable def borelH0_prepWitness :
    FreeActionNaturality (G := Circle) Prep.degreeZeroH.{0}
      (fun n => (borelSpace Circle).op ⋙ Prep.degreeZeroH.{0} n) :=
  Prep.borelFreeActionNaturality Circle

end Action.Sanity.EquivariantBorel

open CategoryTheory Limits MonoidalCategory TopCat

namespace EquivariantCohomologyBorelRouteModels

open Action Action.Sanity.EquivariantBorel

/-- A commuting square of `G`-spaces is a pushout when `X ⊔ B → Y` is a continuous surjection from
a compact space onto a Hausdorff one whose only identifications are those forced by `A`. -/
theorem isPushout_of_compact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A X B Y : Action TopCat.{0} G} (f : A ⟶ X) (j : A ⟶ B) (i : X ⟶ Y) (c : B ⟶ Y)
    (w : f ≫ i = j ≫ c) [CompactSpace X.V] [CompactSpace B.V] [T2Space Y.V]
    (hsurj : ∀ y, (∃ x, i.hom.hom x = y) ∨ ∃ b, c.hom.hom b = y)
    (hi : Function.Injective i.hom.hom)
    (hc : ∀ b b', c.hom.hom b = c.hom.hom b' →
      b = b' ∨ (b ∈ Set.range j.hom.hom ∧ b' ∈ Set.range j.hom.hom))
    (hic : ∀ x b, i.hom.hom x = c.hom.hom b → b ∈ Set.range j.hom.hom) :
    IsPushout f j i c := by
  have hw : ∀ a, i.hom.hom (f.hom.hom a) = c.hom.hom (j.hom.hom a) := fun a =>
    ConcreteCategory.congr_hom (congrArg Action.Hom.hom w) a
  let π : C(X.V ⊕ B.V, Y.V) :=
    ⟨Sum.elim i.hom.hom c.hom.hom, i.hom.hom.continuous.sumElim c.hom.hom.continuous⟩
  have hπs : Function.Surjective π := fun y => by
    rcases hsurj y with ⟨x, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr b, rfl⟩]
  have hq : Topology.IsQuotientMap π := .of_surjective_continuous hπs π.continuous
  let g (s : PushoutCocone f j) : C(X.V ⊕ B.V, s.pt.V) :=
    ⟨Sum.elim s.inl.hom.hom s.inr.hom.hom,
      s.inl.hom.hom.continuous.sumElim s.inr.hom.hom.continuous⟩
  have hs (s : PushoutCocone f j) (a : A.V) :
      s.inl.hom.hom (f.hom.hom a) = s.inr.hom.hom (j.hom.hom a) :=
    ConcreteCategory.congr_hom (congrArg Action.Hom.hom s.condition) a
  have hfac (s : PushoutCocone f j) : Function.FactorsThrough (g s) π := by
    have key : ∀ x b, i.hom.hom x = c.hom.hom b → s.inl.hom.hom x = s.inr.hom.hom b := by
      intro x b h
      obtain ⟨a, rfl⟩ := hic x b h
      rw [← hw] at h
      rw [hi h, hs]
    rintro (x | b) (x' | b') h
    · rw [hi h]
    · exact key x b' h
    · exact (key x' b h.symm).symm
    · rcases hc b b' h with rfl | ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩
      · rfl
      · change s.inr.hom.hom _ = s.inr.hom.hom _
        have h' : i.hom.hom (f.hom.hom a) = i.hom.hom (f.hom.hom a') := by rw [hw, hw]; exact h
        rw [← hs, ← hs, hi h']
  have hlift (s : PushoutCocone f j) (p : X.V ⊕ B.V) : hq.lift (g s) (hfac s) (π p) = g s p :=
    DFunLike.congr_fun (hq.lift_comp (g s) (hfac s)) p
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk _ (fun s =>
    { hom := TopCat.ofHom (hq.lift (g s) (hfac s))
      comm := fun k => TopCat.ext fun y => ?_ }) (fun s => ?_) (fun s => ?_) ?_)
  · obtain ⟨p, rfl⟩ := hπs y
    have e : (Y.ρ k).hom (π p) = π (Sum.map (X.ρ k).hom (B.ρ k).hom p) := by
      rcases p with x | b
      · exact (ConcreteCategory.congr_hom (i.comm k) x).symm
      · exact (ConcreteCategory.congr_hom (c.comm k) b).symm
    change hq.lift (g s) (hfac s) ((Y.ρ k).hom (π p)) =
      (s.pt.ρ k).hom (hq.lift (g s) (hfac s) (π p))
    rw [e, hlift, hlift]
    rcases p with x | b
    · exact ConcreteCategory.congr_hom (s.inl.comm k) x
    · exact ConcreteCategory.congr_hom (s.inr.comm k) b
  · exact Action.Hom.ext (TopCat.ext fun x => hlift s (Sum.inl x))
  · exact Action.Hom.ext (TopCat.ext fun b => hlift s (Sum.inr b))
  · intro s m h1 h2
    refine Action.Hom.ext (TopCat.ext fun y => ?_)
    obtain ⟨p, rfl⟩ := hπs y
    change m.hom.hom (π p) = hq.lift (g s) (hfac s) (π p)
    rw [hlift]
    rcases p with x | b
    · exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom h1) x
    · exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom h2) b

/-- The unit sphere `S² = {(w, t) ∈ ℂ × ℝ : ‖w‖² + t² = 1}`. -/
abbrev S2 : Type := {p : ℂ × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}

/-- Rotation of `S²` about its vertical axis: `z · (w, t) = (zw, t)`. -/
def rotate (z : Circle) (p : S2) : S2 :=
  ⟨((z : ℂ) * p.1.1, p.1.2), by rw [norm_mul, Circle.norm_coe, one_mul]; exact p.2⟩

/-- Rotation is jointly continuous in the angle and the point. -/
theorem continuous_rotate : Continuous fun p : Circle × S2 => rotate p.1 p.2 :=
  (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The circle group `T` acting on `S²` by rotation about the vertical axis: the representation
sphere of the weight-one character of `T`. -/
noncomputable def rotS2 : Action TopCat.{0} Circle where
  V := TopCat.of S2
  ρ :=
    { toFun z := TopCat.ofHom ⟨rotate z, continuous_rotate.comp (continuous_const.prodMk
        continuous_id)⟩
      map_one' := TopCat.ext fun p => Subtype.ext (by simp [rotate])
      map_mul' g h := TopCat.ext fun p => Subtype.ext (by
        change ((g * h : Circle) * p.1.1, p.1.2) = ((g : ℂ) * ((h : ℂ) * p.1.1), p.1.2)
        rw [Circle.coe_mul, mul_assoc]) }

/-- The two poles `{t ∈ ℝ : |t| = 1}`. -/
abbrev Poles : Type := Metric.sphere (0 : ℝ) 1

/-- `|t| = 1` on the poles. -/
theorem abs_poles (t : Poles) : |(t : ℝ)| = 1 := by
  have := mem_sphere_zero_iff_norm.1 t.2
  rwa [Real.norm_eq_abs] at this

/-- On `ℝ¹` the norm is the absolute value of the coordinate. -/
theorem norm_eq_abs_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The coordinate of a point of `D¹`. -/
noncomputable def coord (d : disk.{0} 1) : ℝ := d.down.1 0

/-- The coordinate of a point of `D¹` is continuous. -/
theorem continuous_coord : Continuous coord :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtype_val.comp continuous_uliftDown)

/-- `|s| ≤ 1` on `D¹`. -/
theorem abs_coord_le (d : disk.{0} 1) : |coord d| ≤ 1 := by
  have := mem_closedBall_zero_iff.1 d.down.2
  rwa [norm_eq_abs_fin1] at this

/-- `s² ≤ 1` on `D¹`. -/
theorem coord_sq_le (d : disk.{0} 1) : coord d ^ 2 ≤ 1 := by
  rw [← sq_abs]; nlinarith [abs_coord_le d, abs_nonneg (coord d)]

/-- A point of `D¹` is determined by its coordinate. -/
theorem coord_injective : Function.Injective coord := by
  intro d d' h
  obtain ⟨⟨x, hx⟩⟩ := d
  obtain ⟨⟨y, hy⟩⟩ := d'
  congr
  ext k
  fin_cases k
  exact h

/-- A point of `D¹` with coordinate `±1` lies on `∂D¹`. -/
theorem mem_sphere_of_abs_coord (d : disk.{0} 1) (h : |coord d| = 1) :
    d.down.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_abs_fin1]; exact h

/-- The point of `D¹` with coordinate `t`, `|t| ≤ 1`. -/
noncomputable def diskPt (t : ℝ) (ht : |t| ≤ 1) : disk.{0} 1 :=
  ⟨⟨EuclideanSpace.single 0 t, by
    rw [mem_closedBall_zero_iff, norm_eq_abs_fin1]; simpa using ht⟩⟩

/-- The coordinate of `diskPt t`. -/
theorem coord_diskPt (t : ℝ) (ht : |t| ≤ 1) : coord (diskPt t ht) = t := by
  simp [coord, diskPt]

/-- The embedding `T/1 → ℂ`, `[z] ↦ z`. -/
noncomputable def chi : Circle ⧸ (⊥ : Subgroup Circle) → ℂ :=
  Quotient.lift (fun z : Circle => (z : ℂ)) fun a b h => by
    have h' : a⁻¹ * b ∈ (⊥ : Subgroup Circle) := QuotientGroup.leftRel_apply.1 h
    rw [Subgroup.mem_bot, inv_mul_eq_one] at h'
    rw [h']

/-- `chi` on a coset. -/
theorem chi_mk (z : Circle) : chi (z : Circle ⧸ (⊥ : Subgroup Circle)) = z := rfl

/-- `chi` is continuous. -/
theorem continuous_chi : Continuous chi :=
  continuous_quot_lift _ continuous_subtype_val

/-- `chi` is injective. -/
theorem chi_injective : Function.Injective chi := by
  intro q q' h
  induction q using QuotientGroup.induction_on
  induction q' using QuotientGroup.induction_on
  rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]
  exact Subtype.ext h

/-- `chi` is equivariant. -/
theorem chi_smul (z : Circle) (q : Circle ⧸ (⊥ : Subgroup Circle)) : chi (z • q) = z * chi q := by
  induction q using QuotientGroup.induction_on
  rfl

/-- The characteristic map of the free `1`-cell, `([z], s) ↦ (√(1 − s²) z, s)`. -/
noncomputable def charFun (p : (Circle ⧸ (⊥ : Subgroup Circle)) × disk.{0} 1) : S2 :=
  ⟨(((√(1 - coord p.2 ^ 2) : ℝ) : ℂ) * chi p.1, coord p.2), by
    have hq : ‖chi p.1‖ = 1 := by
      induction p.1 using QuotientGroup.induction_on with
      | H z => exact Circle.norm_coe z
    rw [norm_mul, hq, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith [coord_sq_le p.2])]
    ring⟩

/-- `charFun` is continuous. -/
theorem continuous_charFun : Continuous charFun :=
  (((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
    ((continuous_coord.comp continuous_snd).pow 2)))).mul (continuous_chi.comp
      continuous_fst)).prodMk (continuous_coord.comp continuous_snd)).subtype_mk _

/-- A point with the trivial action. -/
noncomputable abbrev pt : Action TopCat.{0} Circle := trivial Circle (TopCat.of PUnit.{1})

/-- The two poles with the trivial action. -/
noncomputable abbrev poles : Action TopCat.{0} Circle := trivial Circle (TopCat.of Poles)

/-- The north pole `t = 1`. -/
def north : Poles := ⟨1, by simp⟩

/-- The south pole `t = −1`. -/
def south : Poles := ⟨-1, by simp⟩

/-- The filtration `∅ ⊆ {N} ⊆ {N, S} ⊆ S²`. -/
noncomputable def skel : Fin 4 → Action TopCat.{0} Circle := fun i =>
  match i with
  | 0 => empty Circle
  | 1 => pt
  | 2 => poles
  | 3 => rotS2

/-- The constant map of `G`-spaces onto a fixed point. -/
def constHom {X : Action TopCat.{0} Circle} {Y : TopCat.{0}} (y : Y) : X ⟶ trivial Circle Y where
  hom := TopCat.ofHom ⟨fun _ => y, continuous_const⟩
  comm _ := rfl

/-- The end point `±1` of a point of `∂D¹`. -/
noncomputable def attachFun (p : (Circle ⧸ (⊥ : Subgroup Circle)) × diskBoundary.{0} 1) : Poles :=
  ⟨p.2.down.1 0, by
    rw [mem_sphere_zero_iff_norm, Real.norm_eq_abs, ← norm_eq_abs_fin1]
    exact mem_sphere_zero_iff_norm.1 p.2.down.2⟩

/-- `attachFun` is continuous. -/
theorem continuous_attachFun : Continuous attachFun :=
  ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp
      (continuous_uliftDown.comp continuous_snd))).subtype_mk _

/-- The attaching map of the free `1`-cell, `([z], ±1) ↦ ±1`. -/
noncomputable def attach2 : orbit Circle ⊥ ⊗ trivial Circle (diskBoundary.{0} 1) ⟶ poles where
  hom := TopCat.ofHom ⟨attachFun, continuous_attachFun⟩
  comm _ := rfl

/-- The pole `(0, t)` of `S²`. -/
noncomputable def inclFun (t : Poles) : S2 :=
  ⟨(0, t.1), by rw [norm_zero, ← sq_abs (t.1 : ℝ), abs_poles]; norm_num⟩

/-- `inclFun` is continuous. -/
theorem continuous_inclFun : Continuous inclFun :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The inclusion of the poles in `S²`, `t ↦ (0, t)`. -/
noncomputable def incl2 : poles ⟶ rotS2 where
  hom := TopCat.ofHom ⟨inclFun, continuous_inclFun⟩
  comm z := TopCat.ext fun t => Subtype.ext (by
    change ((0 : ℂ), (t.1 : ℝ)) = ((z : ℂ) * 0, t.1)
    rw [mul_zero])

/-- The characteristic map of the free `1`-cell, `([z], s) ↦ (√(1 − s²) z, s)`. -/
noncomputable def char2 : orbit Circle ⊥ ⊗ trivial Circle (disk.{0} 1) ⟶ rotS2 where
  hom := TopCat.ofHom ⟨charFun, continuous_charFun⟩
  comm z := TopCat.ext fun (p : (Circle ⧸ (⊥ : Subgroup Circle)) × disk.{0} 1) =>
    Subtype.ext (by
    change ((((√(1 - coord p.2 ^ 2) : ℝ) : ℂ) * chi (z • p.1)), coord p.2) =
      ((z : ℂ) * (((√(1 - coord p.2 ^ 2) : ℝ) : ℂ) * chi p.1), coord p.2)
    rw [chi_smul]; ring_nf)

/-- The cells `G/H × Dⁿ` of the circle group are compact. -/
local instance compactSpace_cell (H : Subgroup Circle) (n : ℕ) :
    CompactSpace (orbit Circle H ⊗ trivial Circle (disk.{0} n)).V :=
  inferInstanceAs (CompactSpace ((Circle ⧸ H) × ULift (Metric.closedBall
    (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- The empty `T`-space is compact. -/
local instance compactSpace_empty : CompactSpace (empty Circle).V :=
  inferInstanceAs (CompactSpace PEmpty)

/-- The fixed `0`-cell `T/T × D⁰` is a single point. -/
local instance subsingleton_topCell :
    Subsingleton (orbit Circle ⊤ ⊗ trivial Circle (disk.{0} 0)).V :=
  ⟨fun (a b : (Circle ⧸ (⊤ : Subgroup Circle)) × disk.{0} 0) => Prod.ext (by
    induction a.1 using QuotientGroup.induction_on with | H x =>
    induction b.1 using QuotientGroup.induction_on with | H y =>
    exact QuotientGroup.eq.2 (Subgroup.mem_top _))
    (ULift.ext _ _ (Subtype.ext (by ext k; exact k.elim0)))⟩

/-- The fixed `0`-cell `T/T × D⁰` is nonempty. -/
local instance nonempty_topCell : Nonempty (orbit Circle ⊤ ⊗ trivial Circle (disk.{0} 0)).V :=
  ⟨(QuotientGroup.mk (1 : Circle), ⟨⟨0, by simp⟩⟩)⟩

/-- The point is compact. -/
local instance compactSpace_pt : CompactSpace pt.V := inferInstanceAs (CompactSpace PUnit)

/-- The point is Hausdorff. -/
local instance t2Space_pt : T2Space pt.V := inferInstanceAs (T2Space PUnit)

/-- The point is a subsingleton. -/
local instance subsingleton_pt : Subsingleton pt.V := inferInstanceAs (Subsingleton PUnit)

/-- The poles are compact. -/
local instance compactSpace_poles : CompactSpace poles.V := inferInstanceAs (CompactSpace Poles)

/-- The poles are Hausdorff. -/
local instance t2Space_poles : T2Space poles.V := inferInstanceAs (T2Space Poles)

/-- `S²` is Hausdorff. -/
local instance t2Space_rotS2 : T2Space rotS2.V := inferInstanceAs (T2Space S2)

/-- The first square: the north pole, a fixed `0`-cell `T/T × D⁰`, attached to `∅`. -/
theorem isPushout_cell0 :
    IsPushout (Prep.fromEmpty : orbit Circle ⊤ ⊗ trivial Circle (diskBoundary.{0} 0) ⟶
      empty Circle) (orbitCellInclusion ⊤ 0) (Prep.fromEmpty : empty Circle ⟶ pt)
      (constHom PUnit.unit) :=
  isPushout_of_compact _ _ _ _ (Prep.fromEmpty_ext _ _)
    (fun _ => Or.inr ⟨Classical.arbitrary _, rfl⟩) (fun x => isEmptyElim x)
    (fun _ _ _ => Or.inl (Subsingleton.elim _ _)) (fun x => isEmptyElim x)

/-- The second square: the south pole, a fixed `0`-cell `T/T × D⁰`, attached to `∅`. -/
theorem isPushout_cell1 :
    IsPushout (Prep.fromEmpty : orbit Circle ⊤ ⊗ trivial Circle (diskBoundary.{0} 0) ⟶ pt)
      (orbitCellInclusion ⊤ 0) (constHom north : pt ⟶ poles) (constHom south) := by
  refine isPushout_of_compact _ _ _ _ (Prep.fromEmpty_ext _ _) (fun y => ?_)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Or.inl (Subsingleton.elim _ _))
    (fun _ _ h => ?_)
  · rcases (abs_eq zero_le_one).1 (abs_poles y) with h | h
    · exact Or.inl ⟨PUnit.unit, Subtype.ext h.symm⟩
    · exact Or.inr ⟨Classical.arbitrary _, Subtype.ext h.symm⟩
  · have h' : (1 : ℝ) = -1 := congrArg Subtype.val h
    norm_num at h'

/-- A point of the free `1`-cell with coordinate `±1` lies on `T/1 × ∂D¹`. -/
theorem mem_range_cellInclusion (q : Circle ⧸ (⊥ : Subgroup Circle)) (d : disk.{0} 1)
    (h : |coord d| = 1) :
    ((q, d) : (orbit Circle ⊥ ⊗ trivial Circle (disk.{0} 1)).V) ∈
      Set.range (orbitCellInclusion (⊥ : Subgroup Circle) 1).hom.hom := by
  obtain ⟨⟨x, hx⟩⟩ := d
  exact ⟨(q, ⟨⟨x, mem_sphere_of_abs_coord ⟨⟨x, hx⟩⟩ h⟩⟩), rfl⟩

/-- `√(1 − s²) = 0` at `s = ±1`. -/
theorem sqrt_one_sub_sq_of_abs {s : ℝ} (h : |s| = 1) : √(1 - s ^ 2) = 0 := by
  rw [← sq_abs, h]; norm_num

/-- The third square: the free `1`-cell `T/1 × D¹` attached to the poles along `T/1 × ∂D¹`. -/
theorem isPushout_cell2 :
    IsPushout attach2 (orbitCellInclusion (⊥ : Subgroup Circle) 1) incl2 char2 := by
  refine isPushout_of_compact _ _ _ _ ?_ (fun y => Or.inr ?_) (fun t t' h => ?_) ?_ ?_
  · refine Action.Hom.ext (TopCat.ext fun (p : (Circle ⧸ (⊥ : Subgroup Circle)) ×
      diskBoundary.{0} 1) => Subtype.ext ?_)
    obtain ⟨q, ⟨⟨x, hx⟩⟩⟩ := p
    have hs : |x 0| = 1 := by rw [← norm_eq_abs_fin1]; exact mem_sphere_zero_iff_norm.1 hx
    change ((0 : ℂ), x 0) = ((((√(1 - x 0 ^ 2) : ℝ) : ℂ) * chi q), x 0)
    rw [sqrt_one_sub_sq_of_abs hs]; simp
  · obtain ⟨⟨w, t⟩, h⟩ := y
    have ht : |t| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg ‖w‖]
    refine ⟨(QuotientGroup.mk (Circle.exp (Complex.arg w)), diskPt t ht), Subtype.ext ?_⟩
    change ((((√(1 - coord (diskPt t ht) ^ 2) : ℝ) : ℂ) * (Circle.exp (Complex.arg w) : ℂ)),
      coord (diskPt t ht)) = (w, t)
    have hw : 1 - t ^ 2 = ‖w‖ ^ 2 := by simp only at h; linarith
    rw [coord_diskPt, hw, Real.sqrt_sq (norm_nonneg w), Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]
  · exact Subtype.ext (congrArg (fun p : S2 => p.1.2) h)
  · rintro ⟨q, d⟩ ⟨q', d'⟩ h
    have h1 := congrArg (fun p : S2 => p.1.1) h
    have h2 : coord d = coord d' := congrArg (fun p : S2 => p.1.2) h
    change (((√(1 - coord d ^ 2) : ℝ) : ℂ) * chi q) = (((√(1 - coord d' ^ 2) : ℝ) : ℂ) * chi q')
      at h1
    by_cases hs : |coord d| = 1
    · exact Or.inr ⟨mem_range_cellInclusion q d hs, mem_range_cellInclusion q' d' (h2 ▸ hs)⟩
    · left
      have hlt : coord d ^ 2 < 1 := by
        rw [← sq_abs]
        have := abs_coord_le d
        have h0 := abs_nonneg (coord d)
        have : |coord d| < 1 := lt_of_le_of_ne this hs
        nlinarith
      have hpos : (0 : ℝ) < √(1 - coord d ^ 2) := Real.sqrt_pos.2 (by linarith)
      rw [← h2] at h1
      have hq := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') h1
      rw [chi_injective hq, coord_injective h2]
  · rintro x ⟨q, d⟩ h
    have h2 : (show Poles from x).1 = coord d := congrArg (fun p : S2 => p.1.2) h
    exact mem_range_cellInclusion q d (h2 ▸ abs_poles x)

/-- The isotropy of the three cells: `T`, `T`, `1`. -/
noncomputable def cellIsotropy : Fin 3 → Subgroup Circle := fun i =>
  match i with
  | 0 => ⊤
  | 1 => ⊤
  | 2 => ⊥

/-- The dimensions of the three cells: `0`, `0`, `1`. -/
def cellDim : Fin 3 → ℕ := fun i =>
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- The isotropy groups are closed. -/
theorem isClosed_cellIsotropy (i : Fin 3) : IsClosed (cellIsotropy i : Set Circle) := by
  match i with
  | 0 => rw [cellIsotropy, Subgroup.coe_top]; exact isClosed_univ
  | 1 => rw [cellIsotropy, Subgroup.coe_top]; exact isClosed_univ
  | 2 => rw [cellIsotropy, Subgroup.coe_bot]; exact isClosed_singleton

/-- The rotation sphere of the circle group `T`, `z · (w, t) = (zw, t)` on
`S² = {(w, t) ∈ ℂ × ℝ : ‖w‖² + t² = 1}`, as a finite `T`-space with three cells: the poles
`N = (0, 1)` and `S = (0, −1)`, two fixed `0`-cells `T/T × D⁰`, and one free `1`-cell `T/1 × D¹`
attached along `([z], ±1) ↦ N, S` with characteristic map `([z], s) ↦ (√(1 − s²) z, s)`.
See more: Lurie, A survey of elliptic cohomology, §3.4, p. 24, the definition of a finite
`T`-space. The source gives no example there. This is the representation sphere `S^ρ`
of the weight-one character of `T`, with isotropy of both kinds, as in Gepner and Meier, On
equivariant topological modular forms, §9, p. 34, which gives a cell structure on such
representation spheres, with Lemma 9.1; at `n = 1` this is the cell structure here, `S⁰` the
poles and `T/T[1] = T/1` the free cell. -/
noncomputable def rotS2Complex : FiniteCellComplex rotS2 where
  cells := 3
  skeleton := skel
  isEmpty_skeleton_zero := inferInstanceAs (IsEmpty (empty Circle).V)
  isotropy := cellIsotropy
  isClosed_isotropy := isClosed_cellIsotropy
  dim := cellDim
  attach := fun i => match i with
    | 0 => (Prep.fromEmpty : orbit Circle ⊤ ⊗ trivial Circle (diskBoundary.{0} 0) ⟶ empty Circle)
    | 1 => (Prep.fromEmpty : orbit Circle ⊤ ⊗ trivial Circle (diskBoundary.{0} 0) ⟶ pt)
    | 2 => attach2
  incl := fun i => match i with
    | 0 => (Prep.fromEmpty : empty Circle ⟶ pt)
    | 1 => constHom north
    | 2 => incl2
  characteristic := fun i => match i with
    | 0 => constHom PUnit.unit
    | 1 => constHom south
    | 2 => char2
  isPushout := fun i => match i with
    | 0 => isPushout_cell0
    | 1 => isPushout_cell1
    | 2 => isPushout_cell2
  iso := Iso.refl _
  continuous_action := continuous_rotate

/-- The characteristic map of the free `1`-cell is onto `S²`. -/
theorem exists_charFun (y : S2) : ∃ (z : Circle) (d : disk.{0} 1),
    charFun (QuotientGroup.mk z, d) = y := by
  obtain ⟨⟨w, t⟩, h⟩ := y
  have ht : |t| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg ‖w‖]
  refine ⟨Circle.exp (Complex.arg w), diskPt t ht, Subtype.ext ?_⟩
  change ((((√(1 - coord (diskPt t ht) ^ 2) : ℝ) : ℂ) * (Circle.exp (Complex.arg w) : ℂ)),
    coord (diskPt t ht)) = (w, t)
  have hw : 1 - t ^ 2 = ‖w‖ ^ 2 := by simp only at h; linarith
  rw [coord_diskPt, hw, Real.sqrt_sq (norm_nonneg w), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

/-- Rotating the image of a point of the free cell rotates the cell coordinate. -/
theorem rotate_charFun (g : Circle) (q : Circle ⧸ (⊥ : Subgroup Circle)) (d : disk.{0} 1) :
    rotate g (charFun (q, d)) = charFun (g • q, d) := Subtype.ext (by
  change ((g : ℂ) * (((√(1 - coord d ^ 2) : ℝ) : ℂ) * chi q), coord d) =
    ((((√(1 - coord d ^ 2) : ℝ) : ℂ) * chi (g • q)), coord d)
  rw [chi_smul]; ring_nf)

/-- `S²` is compact. -/
local instance compactSpace_rotS2 : CompactSpace rotS2.V := by
  have : CompactSpace ((Circle ⧸ (⊥ : Subgroup Circle)) × disk.{0} 1) := compactSpace_cell ⊥ 1
  refine (show Function.Surjective charFun from fun y => ?_).compactSpace continuous_charFun
  obtain ⟨z, d, h⟩ := exists_charFun y
  exact ⟨_, h⟩

/-- The height `t ∈ [−1, 1]` of a point `(w, t)` of `S²`. -/
def height (p : S2) : Set.Icc (-1 : ℝ) 1 :=
  ⟨p.1.2, abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [p.2, sq_nonneg ‖p.1.1‖]))⟩

/-- The height on the orbit space `S²/T`. -/
noncomputable def orbitHeight : orbitSpace.obj rotS2 → Set.Icc (-1 : ℝ) 1 :=
  Quot.lift height fun a b ⟨g, hg⟩ => by subst hg; rfl

/-- The height on `S²/T` is a bijection onto `[−1, 1]`. -/
theorem orbitHeight_bijective : Function.Bijective orbitHeight := by
  constructor
  · refine Quot.ind fun a => Quot.ind fun b h => ?_
    obtain ⟨z, d, rfl⟩ := exists_charFun a
    obtain ⟨z', d', rfl⟩ := exists_charFun b
    have hd : d = d' := coord_injective (congrArg Subtype.val h)
    subst hd
    refine Quot.sound ⟨z' * z⁻¹, ?_⟩
    change rotate (z' * z⁻¹) (charFun (QuotientGroup.mk z, d)) = _
    rw [rotate_charFun]
    change charFun (QuotientGroup.mk (z' * z⁻¹ * z), d) = _
    rw [inv_mul_cancel_right]
  · intro t
    exact ⟨Quot.mk _ (charFun (QuotientGroup.mk 1, diskPt t (abs_le.2 t.2))),
      Subtype.ext (coord_diskPt t.1 (abs_le.2 t.2))⟩

/-- The height is continuous on `S²/T`. -/
theorem continuous_orbitHeight : Continuous orbitHeight :=
  continuous_quot_lift _ ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

/-- The orbit space `S²/T` is homeomorphic to `[−1, 1]` by the height. -/
noncomputable def orbitSpaceHomeoIcc : orbitSpace.obj rotS2 ≃ₜ Set.Icc (-1 : ℝ) 1 :=
  haveI : CompactSpace (orbitSpace.obj rotS2) := Quot.compactSpace
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ orbitHeight_bijective)
    continuous_orbitHeight

/-- The orbit space `S²/T` of `rotS2Complex` is homeomorphic to `[−1, 1]` by the height. -/
theorem rotS2Complex_orbitSpace : Nonempty (orbitSpace.obj rotS2 ≃ₜ Set.Icc (-1 : ℝ) 1) :=
  ⟨orbitSpaceHomeoIcc⟩

/-- Borel `H⁰` of the rotation sphere, the locally constant
`ℤ`-valued functions on `ET ×_T S²`, consists of constants. -/
theorem rotS2Complex_borelH0 (f : LocallyConstant ((borelSpace Circle).obj rotS2) ℤ)
    (a b : (borelSpace Circle).obj rotS2) : f a = f b := by
  obtain ⟨f', rfl⟩ := (Prep.borelToOrbitEquiv rotS2).surjective f
  change f' ((Prep.borelToOrbit rotS2).hom a) = f' ((Prep.borelToOrbit rotS2).hom b)
  have : PreconnectedSpace (Set.Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h := (f'.comap (orbitSpaceHomeoIcc.symm : C(Set.Icc (-1 : ℝ) 1, orbitSpace.obj rotS2))
    ).apply_eq_of_preconnectedSpace (orbitSpaceHomeoIcc ((Prep.borelToOrbit rotS2).hom a))
    (orbitSpaceHomeoIcc ((Prep.borelToOrbit rotS2).hom b))
  simpa using h

/-- The north pole `(0, 1)`. -/
noncomputable def northPt : S2 := ⟨(0, 1), by norm_num⟩

/-- The point `(1, 0)` on the equator. -/
noncomputable def equatorPt : S2 := ⟨(1, 0), by norm_num⟩

/-- Separation: the north pole is fixed by the whole circle. -/
theorem rotS2Complex_sep_fixed (g : Circle) : (rotS2.ρ g).hom northPt = northPt :=
  Subtype.ext (by change ((g : ℂ) * 0, (1 : ℝ)) = (0, 1); rw [mul_zero])

/-- Separation: the equator point `(1, 0)` has trivial stabiliser. -/
theorem rotS2Complex_sep_free {g : Circle} (h : (rotS2.ρ g).hom equatorPt = equatorPt) :
    g = 1 := by
  have h1 := congrArg (fun p : S2 => p.1.1) h
  change (g : ℂ) * 1 = 1 at h1
  exact Subtype.ext (by simpa using h1)

/-- Separation: the rotation sphere is not a principal `T`-space (the poles are fixed). -/
theorem rotS2Complex_sep_not_isPrincipal : ¬ IsPrincipal rotS2 := fun hX =>
  Circle.exp_pi_ne_one (eq_one_of_isPrincipal hX (rotS2Complex_sep_fixed _))

/-- Separation: the rotation sphere is not a single orbit cell `T/H × D⁰` for any `H`: all
stabilisers in `T/H` equal `H` (`T` is abelian), while `S²` has both a fixed and a free point. -/
theorem rotS2Complex_sep_not_iso_orbitCell (H : Subgroup Circle) :
    IsEmpty (rotS2 ≅ Prep.orbitCell H) := by
  refine ⟨fun e => ?_⟩
  let φ : S2 → (Circle ⧸ H) × disk.{0} 0 := fun x => e.hom.hom.hom x
  have key (k : Circle) (x : S2) : φ ((rotS2.ρ k).hom x) = (k • (φ x).1, (φ x).2) :=
    ConcreteCategory.congr_hom (e.hom.comm k) x
  let ψ : (Circle ⧸ H) × disk.{0} 0 → S2 := fun y => e.inv.hom.hom y
  have hinv (x : S2) : ψ (φ x) = x :=
    ConcreteCategory.congr_hom (congrArg Action.Hom.hom e.hom_inv_id) x
  have hinj : Function.Injective φ := fun a b h =>
    (hinv a).symm.trans ((congrArg ψ h).trans (hinv b))
  let g := Circle.exp Real.pi
  have hcomm (a : Circle) : (g * a)⁻¹ * a = g⁻¹ := by
    rw [mul_inv_rev, mul_comm a⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hgH : g ∈ H := by
    have h0 := congrArg Prod.fst ((key g northPt).symm.trans
      (congrArg φ (rotS2Complex_sep_fixed g)))
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ northPt).1
    change g • (φ northPt).1 = (φ northPt).1 at h0
    rw [← ha] at h0
    change ((g * a : Circle) : Circle ⧸ H) = a at h0
    have h1 := QuotientGroup.eq.1 h0
    rwa [hcomm, H.inv_mem_iff] at h1
  apply Circle.exp_pi_ne_one
  refine rotS2Complex_sep_free ?_
  apply hinj
  rw [key]
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (φ equatorPt).1
  refine Prod.ext ?_ rfl
  change g • (φ equatorPt).1 = (φ equatorPt).1
  rw [← hb]
  change ((g * b : Circle) : Circle ⧸ H) = b
  rw [QuotientGroup.eq, hcomm]
  exact H.inv_mem hgH

/-- Separation: the cells of `rotS2Complex` have both isotropies, `T` (the poles) and `1` (the
free `1`-cell), and the free cell has dimension `1`, so its attaching map is exercised. -/
theorem rotS2Complex_sep_cells : rotS2Complex.isotropy (0 : Fin 3) = ⊤ ∧
    rotS2Complex.isotropy (2 : Fin 3) = ⊥ ∧ rotS2Complex.dim (2 : Fin 3) = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- A commuting square of spaces is a pushout when `X ⊔ B → Y` is a quotient map whose only
identifications are those forced by `A`. -/
theorem isPushout_top_of_quotient {A X B Y : TopCat.{0}} (f : A ⟶ X) (j : A ⟶ B) (i : X ⟶ Y)
    (c : B ⟶ Y) (w : f ≫ i = j ≫ c)
    (hq : Topology.IsQuotientMap (Sum.elim i.hom c.hom))
    (hi : Function.Injective i.hom)
    (hc : ∀ b b', c.hom b = c.hom b' → b = b' ∨ (b ∈ Set.range j.hom ∧ b' ∈ Set.range j.hom))
    (hic : ∀ x b, i.hom x = c.hom b → b ∈ Set.range j.hom) :
    IsPushout f j i c := by
  have hw : ∀ a, i.hom (f.hom a) = c.hom (j.hom a) := fun a => ConcreteCategory.congr_hom w a
  let π : C(X ⊕ B, Y) := ⟨Sum.elim i.hom c.hom, hq.continuous⟩
  have hπs : Function.Surjective π := hq.surjective
  let g (s : PushoutCocone f j) : C(X ⊕ B, s.pt) :=
    ⟨Sum.elim s.inl.hom s.inr.hom, s.inl.hom.continuous.sumElim s.inr.hom.continuous⟩
  have hs (s : PushoutCocone f j) (a : A) : s.inl.hom (f.hom a) = s.inr.hom (j.hom a) :=
    ConcreteCategory.congr_hom s.condition a
  have hfac (s : PushoutCocone f j) : Function.FactorsThrough (g s) π := by
    have key : ∀ x b, i.hom x = c.hom b → s.inl.hom x = s.inr.hom b := by
      intro x b h
      obtain ⟨a, rfl⟩ := hic x b h
      rw [← hw] at h
      rw [hi h, hs]
    rintro (x | b) (x' | b') h
    · rw [hi h]
    · exact key x b' h
    · exact (key x' b h.symm).symm
    · rcases hc b b' h with rfl | ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩
      · rfl
      · change s.inr.hom _ = s.inr.hom _
        have h' : i.hom (f.hom a) = i.hom (f.hom a') := by rw [hw, hw]; exact h
        rw [← hs, ← hs, hi h']
  have hlift (s : PushoutCocone f j) (p : X ⊕ B) : hq.lift (g s) (hfac s) (π p) = g s p :=
    DFunLike.congr_fun (hq.lift_comp (g s) (hfac s)) p
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom (hq.lift (g s) (hfac s))) (fun s => ?_) (fun s => ?_) ?_)
  · exact TopCat.ext fun x => hlift s (Sum.inl x)
  · exact TopCat.ext fun b => hlift s (Sum.inr b)
  · intro s m h1 h2
    refine TopCat.ext fun y => ?_
    obtain ⟨p, rfl⟩ := hπs y
    change m.hom (π p) = hq.lift (g s) (hfac s) (π p)
    rw [hlift]
    rcases p with x | b
    · exact ConcreteCategory.congr_hom h1 x
    · exact ConcreteCategory.congr_hom h2 b

/-- Two points of a `G`-space with the same orbit differ by a group element. -/
theorem exists_of_orbit_eq {X : Action TopCat.{0} Circle} {x y : X.V}
    (h : (Quot.mk _ x : orbitSpace.obj X) = Quot.mk _ y) :
    ∃ g : Circle, (X.ρ g).hom x = y := by
  have e : Equivalence fun x y : X.V => ∃ g : Circle, (X.ρ g).hom x = y := by
    refine ⟨fun x => ⟨1, by rw [X.ρ.map_one]; rfl⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, ?_⟩,
      fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, ?_⟩⟩
    · rw [← hg]
      change (X.ρ g⁻¹ * X.ρ g).hom _ = _
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    · rw [← hg', ← hg, map_mul]; rfl
  exact e.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The characteristic map of the free cell is injective away from `T/1 × ∂D¹`. -/
theorem charFun_eq {q q' : Circle ⧸ (⊥ : Subgroup Circle)} {d d' : disk.{0} 1}
    (h : charFun (q, d) = charFun (q', d')) :
    (q, d) = (q', d') ∨ (|coord d| = 1 ∧ |coord d'| = 1) := by
  have h1 := congrArg (fun p : S2 => p.1.1) h
  have h2 : coord d = coord d' := congrArg (fun p : S2 => p.1.2) h
  change (((√(1 - coord d ^ 2) : ℝ) : ℂ) * chi q) = (((√(1 - coord d' ^ 2) : ℝ) : ℂ) * chi q')
    at h1
  by_cases hs : |coord d| = 1
  · exact Or.inr ⟨hs, h2 ▸ hs⟩
  · left
    have hlt : coord d ^ 2 < 1 := by
      rw [← sq_abs]
      have : |coord d| < 1 := lt_of_le_of_ne (abs_coord_le d) hs
      nlinarith [abs_nonneg (coord d)]
    have hpos : (0 : ℝ) < √(1 - coord d ^ 2) := Real.sqrt_pos.2 (by linarith)
    rw [← h2] at h1
    have hq := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') h1
    rw [chi_injective hq, coord_injective h2]

/-- The poles are fixed by rotation. -/
theorem rotate_inclFun (g : Circle) (t : Poles) : rotate g (inclFun t) = inclFun t :=
  Subtype.ext (by
    change ((g : ℂ) * 0, (t.1 : ℝ)) = ((0 : ℂ), t.1)
    rw [mul_zero])

/-- A point `[e, b]` of `ET ×_T B` lies in the image of `ET ×_T A` as soon as some translate of
`b` lies in the image of `A`. -/
theorem mem_range_borelMap {A B : Action TopCat.{0} Circle} (j : A ⟶ B) (e : (barEG Circle).V)
    (b : B.V) (g : Circle) (h : (B.ρ g).hom b ∈ Set.range j.hom.hom) :
    (Quot.mk _ ((e, b) : (barEG Circle ⊗ B).V) : (borelSpace Circle).obj B) ∈
      Set.range ((borelSpace Circle).map j).hom := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Quot.mk _ ((((barEG Circle).ρ g).hom e, a) : (barEG Circle ⊗ A).V), ?_⟩
  change Quot.mk _ ((((barEG Circle).ρ g).hom e, j.hom.hom a) : (barEG Circle ⊗ B).V) = _
  rw [ha]
  exact (Quot.sound ⟨g, rfl⟩).symm

/-- The Borel construction `ET ×_T −` carries a square of `T`-spaces of the kind of
`isPushout_of_compact` to a pushout of spaces. -/
theorem isPushout_borel_of_compact {A X B Y : Action TopCat.{0} Circle} (f : A ⟶ X) (j : A ⟶ B)
    (i : X ⟶ Y) (c : B ⟶ Y) (w : f ≫ i = j ≫ c) [CompactSpace X.V] [CompactSpace B.V]
    [T2Space Y.V]
    (hsurj : ∀ y, (∃ x, i.hom.hom x = y) ∨ ∃ b, c.hom.hom b = y)
    (hi : Function.Injective i.hom.hom)
    (hc : ∀ b b', c.hom.hom b = c.hom.hom b' →
      b = b' ∨ (b ∈ Set.range j.hom.hom ∧ b' ∈ Set.range j.hom.hom))
    (hic : ∀ x b, i.hom.hom x = c.hom.hom b → b ∈ Set.range j.hom.hom) :
    IsPushout ((borelSpace Circle).map f) ((borelSpace Circle).map j)
      ((borelSpace Circle).map i) ((borelSpace Circle).map c) := by
  have hq : Topology.IsQuotientMap (Sum.elim ((borelSpace Circle).map i).hom
      ((borelSpace Circle).map c).hom) := by
    let σ := Sum.elim i.hom.hom c.hom.hom
    have hσs : Function.Surjective σ := fun y => by
      rcases hsurj y with ⟨x, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr b, rfl⟩]
    have hσ : IsProperMap σ := (i.hom.hom.continuous.sumElim c.hom.hom.continuous).isProperMap
    have hP : IsProperMap (Prod.map (id : (barEG Circle).V → (barEG Circle).V) σ) :=
      isProperMap_id.prodMap hσ
    have hQ1 : Topology.IsQuotientMap (Prod.map (id : (barEG Circle).V → (barEG Circle).V) σ) :=
      hP.isClosedMap.isQuotientMap hP.continuous (Function.surjective_id.prodMap hσs)
    have hQ : Topology.IsQuotientMap
        ((Quot.mk _ : (barEG Circle ⊗ Y).V → (borelSpace Circle).obj Y) ∘
          Prod.map (id : (barEG Circle).V → (barEG Circle).V) σ) :=
      isQuotientMap_quot_mk.comp hQ1
    let F : (barEG Circle).V × (X.V ⊕ B.V) →
        (borelSpace Circle).obj X ⊕ (borelSpace Circle).obj B :=
      Sum.map (Quot.mk _) (Quot.mk _) ∘ Homeomorph.prodSumDistrib
    have hF : Continuous F :=
      (continuous_quot_mk.sumMap continuous_quot_mk).comp Homeomorph.prodSumDistrib.continuous
    have e : Sum.elim ((borelSpace Circle).map i).hom ((borelSpace Circle).map c).hom ∘ F =
        (Quot.mk _ : (barEG Circle ⊗ Y).V → (borelSpace Circle).obj Y) ∘
          Prod.map (id : (barEG Circle).V → (barEG Circle).V) σ := by
      funext x
      obtain ⟨e, p | b⟩ := x <;> rfl
    refine Topology.IsQuotientMap.of_comp hF (((borelSpace Circle).map i).hom.continuous.sumElim
      ((borelSpace Circle).map c).hom.continuous) ?_
    rw [e]
    exact hQ
  refine isPushout_top_of_quotient _ _ _ _
    (by rw [← Functor.map_comp, ← Functor.map_comp, w]) hq ?_ ?_ ?_
  · refine Quot.ind fun ⟨e, x⟩ => Quot.ind fun ⟨e', x'⟩ h => ?_
    change Quot.mk _ ((e, i.hom.hom x) : (barEG Circle ⊗ Y).V) =
      Quot.mk _ ((e', i.hom.hom x') : (barEG Circle ⊗ Y).V) at h
    obtain ⟨g, hg⟩ := exists_of_orbit_eq h
    have h1 : ((barEG Circle).ρ g).hom e = e' := congrArg Prod.fst hg
    have h2 : (Y.ρ g).hom (i.hom.hom x) = i.hom.hom x' := congrArg Prod.snd hg
    have h3 := hi ((ConcreteCategory.congr_hom (i.comm g) x).trans h2)
    exact Quot.sound ⟨g, Prod.ext h1 h3⟩
  · refine Quot.ind fun ⟨e, b⟩ => Quot.ind fun ⟨e', b'⟩ h => ?_
    change Quot.mk _ ((e, c.hom.hom b) : (barEG Circle ⊗ Y).V) =
      Quot.mk _ ((e', c.hom.hom b') : (barEG Circle ⊗ Y).V) at h
    obtain ⟨g, hg⟩ := exists_of_orbit_eq h
    have h1 : ((barEG Circle).ρ g).hom e = e' := congrArg Prod.fst hg
    have h2 : (Y.ρ g).hom (c.hom.hom b) = c.hom.hom b' := congrArg Prod.snd hg
    rcases hc _ _ ((ConcreteCategory.congr_hom (c.comm g) b).trans h2) with h3 | ⟨h3, h4⟩
    · exact Or.inl (Quot.sound ⟨g, Prod.ext h1 h3⟩)
    · refine Or.inr ⟨mem_range_borelMap j e b g h3, mem_range_borelMap j e' b' 1 ?_⟩
      rw [map_one]
      exact h4
  · refine Quot.ind fun ⟨e, x⟩ => Quot.ind fun ⟨e', b⟩ h => ?_
    change Quot.mk _ ((e, i.hom.hom x) : (barEG Circle ⊗ Y).V) =
      Quot.mk _ ((e', c.hom.hom b) : (barEG Circle ⊗ Y).V) at h
    obtain ⟨g, hg⟩ := exists_of_orbit_eq h
    have h2 : (Y.ρ g).hom (i.hom.hom x) = c.hom.hom b := congrArg Prod.snd hg
    refine mem_range_borelMap j e' b 1 ?_
    rw [map_one]
    exact hic _ _ ((ConcreteCategory.congr_hom (i.comm g) x).trans h2)

/-- The Borel construction of the first square of `rotS2Complex` is a pushout. -/
theorem isPushout_borel_cell0 :
    IsPushout ((borelSpace Circle).map (Prep.fromEmpty :
        orbit Circle ⊤ ⊗ trivial Circle (diskBoundary.{0} 0) ⟶ empty Circle))
      ((borelSpace Circle).map (orbitCellInclusion ⊤ 0))
      ((borelSpace Circle).map (Prep.fromEmpty : empty Circle ⟶ pt))
      ((borelSpace Circle).map (constHom PUnit.unit)) :=
  isPushout_borel_of_compact _ _ _ _ (Prep.fromEmpty_ext _ _)
    (fun _ => Or.inr ⟨Classical.arbitrary _, rfl⟩) (fun x => isEmptyElim x)
    (fun _ _ _ => Or.inl (Subsingleton.elim _ _)) (fun x => isEmptyElim x)

/-- The Borel construction of the second square of `rotS2Complex` is a pushout. -/
theorem isPushout_borel_cell1 :
    IsPushout ((borelSpace Circle).map (Prep.fromEmpty :
        orbit Circle ⊤ ⊗ trivial Circle (diskBoundary.{0} 0) ⟶ pt))
      ((borelSpace Circle).map (orbitCellInclusion ⊤ 0))
      ((borelSpace Circle).map (constHom north : pt ⟶ poles))
      ((borelSpace Circle).map (constHom south)) := by
  refine isPushout_borel_of_compact _ _ _ _ (Prep.fromEmpty_ext _ _) (fun y => ?_)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Or.inl (Subsingleton.elim _ _))
    (fun _ _ h => ?_)
  · rcases (abs_eq zero_le_one).1 (abs_poles y) with h | h
    · exact Or.inl ⟨PUnit.unit, Subtype.ext h.symm⟩
    · exact Or.inr ⟨Classical.arbitrary _, Subtype.ext h.symm⟩
  · have h' : (1 : ℝ) = -1 := congrArg Subtype.val h
    norm_num at h'

/-- The Borel construction of the free-cell square of `rotS2Complex` is a pushout. -/
theorem isPushout_borel_cell2 :
    IsPushout ((borelSpace Circle).map attach2)
      ((borelSpace Circle).map (orbitCellInclusion (⊥ : Subgroup Circle) 1))
      ((borelSpace Circle).map incl2) ((borelSpace Circle).map char2) := by
  refine isPushout_borel_of_compact _ _ _ _ isPushout_cell2.w
    (fun y => Or.inr ?_) (fun t t' h => ?_) ?_ ?_
  · obtain ⟨z, d, h⟩ := exists_charFun y
    exact ⟨(QuotientGroup.mk z, d), h⟩
  · exact Subtype.ext (congrArg (fun p : S2 => p.1.2) h)
  · rintro ⟨q, d⟩ ⟨q', d'⟩ h
    rcases charFun_eq h with h' | ⟨hs, hs'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨mem_range_cellInclusion q d hs, mem_range_cellInclusion q' d' hs'⟩
  · rintro x ⟨q, d⟩ h
    have h2 : (show Poles from x).1 = coord d := congrArg (fun p : S2 => p.1.2) h
    exact mem_range_cellInclusion q d (h2 ▸ abs_poles x)

/-- First theorem, in Borel form: the Borel construction `ET ×_T −` carries each cell-attaching
pushout `X_{i+1} = X_i ⊔_{T/T0 × ∂Dⁿ} (T/T0 × Dⁿ)` of `rotS2Complex` to a pushout of spaces, so
that `ET ×_T S²` is assembled from `ET ×_T (T/T0 × Dⁿ)` over the orbits `T/T` and `T/1`. This is
the cell-by-cell step of the proof of Lurie, A survey of elliptic cohomology, §3.4, Theorem 3.2
(p. 24), the step that uses clause (2) of that theorem. It is stated here for the Borel
construction because the sheaves `F_T` live on derived schemes `M_T`, which are not available.
The pushouts here are strict. -/
theorem rotS2Complex_first_borelPushout (i : Fin 3) :
    IsPushout ((borelSpace Circle).map (rotS2Complex.attach i))
      ((borelSpace Circle).map
        (orbitCellInclusion (rotS2Complex.isotropy i) (rotS2Complex.dim i)))
      ((borelSpace Circle).map (rotS2Complex.incl i))
      ((borelSpace Circle).map (rotS2Complex.characteristic i)) :=
  match i with
  | 0 => isPushout_borel_cell0
  | 1 => isPushout_borel_cell1
  | 2 => isPushout_borel_cell2

/-- The classifying space `BT = ET/T` of the circle, `ET = |B(T, T, *)|` the bar model. -/
noncomputable abbrev barBT : TopCat.{0} := orbitSpace.obj (barEG Circle)

/-- The Borel construction on a one-point `T`-space is `BT`: `[e, x] ↦ [e]`. -/
noncomputable def borelHomeoBT (X : Action TopCat.{0} Circle) [Subsingleton X.V] (x₀ : X.V) :
    (borelSpace Circle).obj X ≃ₜ barBT :=
  borelPointHomeo X x₀

/-- Corner of the Borel squares: `ET ×_T pt ≅ BT` (the north pole, `X₁`). -/
noncomputable def borelPtHomeoBT : (borelSpace Circle).obj pt ≃ₜ barBT :=
  borelHomeoBT pt PUnit.unit

/-- Corner of the Borel squares: `ET ×_T (T/T × D⁰) ≅ BT` (the fixed `0`-cells). -/
noncomputable def borelTopCellHomeoBT :
    (borelSpace Circle).obj (orbit Circle ⊤ ⊗ trivial Circle (disk.{0} 0)) ≃ₜ barBT :=
  borelHomeoBT _ (Classical.arbitrary _)

/-- The map `ET × D¹ → ET ×_T (T/1 × D¹)`, `(e, s) ↦ [e, ([1], s)]`. -/
noncomputable def freeCellBorelMap (p : (barEG Circle).V × disk.{0} 1) :
    (borelSpace Circle).obj (orbit Circle ⊥ ⊗ trivial Circle (disk.{0} 1)) :=
  Quot.mk _ ((p.1, ((QuotientGroup.mk 1 : Circle ⧸ (⊥ : Subgroup Circle)), p.2)) :
    (barEG Circle ⊗ (orbit Circle ⊥ ⊗ trivial Circle (disk.{0} 1))).V)

/-- Corner of the free-cell Borel square: `(e, s) ↦ [e, ([1], s)]` is a continuous bijection
`ET × D¹ → ET ×_T (T/1 × D¹)`. -/
theorem freeCellBorelMap_continuous_bijective :
    Continuous freeCellBorelMap ∧ Function.Bijective freeCellBorelMap := by
  refine ⟨continuous_quot_mk.comp (continuous_fst.prodMk (continuous_const.prodMk
    continuous_snd)), ?_, ?_⟩
  · rintro ⟨e, d⟩ ⟨e', d'⟩ h
    obtain ⟨g, hg⟩ := exists_of_orbit_eq h
    have h1 : ((barEG Circle).ρ g).hom e = e' := congrArg Prod.fst hg
    have h2 : g • (QuotientGroup.mk 1 : Circle ⧸ (⊥ : Subgroup Circle)) = QuotientGroup.mk 1 :=
      congrArg (fun p => p.2.1) hg
    have h3 : d = d' := congrArg (fun p => p.2.2) hg
    have hg1 : g = 1 := by
      have := congrArg chi h2
      rw [chi_smul, chi_mk] at this
      exact Subtype.ext (by simpa using this)
    subst hg1 h3
    rw [Action.ρ_one] at h1
    exact Prod.ext h1 rfl
  · refine Quot.ind fun ⟨e, q, d⟩ => ?_
    induction q using QuotientGroup.induction_on with | H z =>
    refine ⟨(((barEG Circle).ρ z⁻¹).hom e, d), Quot.sound ⟨z, Prod.ext ?_ (Prod.ext ?_ rfl)⟩⟩
    · change ((barEG Circle).ρ z * (barEG Circle).ρ z⁻¹).hom e = e
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    · change ((z * 1 : Circle) : Circle ⧸ (⊥ : Subgroup Circle)) = z
      rw [mul_one]

/-- Corner of the Borel squares: `ET ×_T {N, S} ≅ BT × {N, S}` (the poles, `X₂`, fixed). -/
noncomputable def borelPolesHomeo : (borelSpace Circle).obj poles ≃ₜ barBT × Poles where
  toFun := Quot.lift (fun p : (barEG Circle ⊗ poles).V => ((Quot.mk _ p.1 : barBT), p.2))
    fun _ _ ⟨g, hg⟩ => by subst hg; exact Prod.ext (Quot.sound ⟨g, rfl⟩) rfl
  invFun p := Quot.lift (fun e : (barEG Circle).V =>
      (Quot.mk _ ((e, p.2) : (barEG Circle ⊗ poles).V) : (borelSpace Circle).obj poles))
    (fun _ _ ⟨g, hg⟩ => Quot.sound ⟨g, Prod.ext hg rfl⟩) p.1
  left_inv := Quot.ind fun _ => rfl
  right_inv := fun ⟨q, _⟩ => by induction q using Quot.ind; rfl
  continuous_toFun := continuous_quot_lift _
    ((continuous_quot_mk.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (continuous_fst.prodMk continuous_snd))

/-- The map `ET × S⁰ → ET ×_T (T/1 × S⁰)`, `(e, s) ↦ [e, ([1], s)]`, `S⁰ = ∂D¹`. -/
noncomputable def freeBdryBorelMap (p : (barEG Circle).V × diskBoundary.{0} 1) :
    (borelSpace Circle).obj (orbit Circle ⊥ ⊗ trivial Circle (diskBoundary.{0} 1)) :=
  Quot.mk _ ((p.1, ((QuotientGroup.mk 1 : Circle ⧸ (⊥ : Subgroup Circle)), p.2)) :
    (barEG Circle ⊗ (orbit Circle ⊥ ⊗ trivial Circle (diskBoundary.{0} 1))).V)

/-- Corner of the free-cell Borel square: `(e, s) ↦ [e, ([1], s)]` is a continuous bijection
`ET × S⁰ → ET ×_T (T/1 × S⁰)`. -/
theorem freeBdryBorelMap_continuous_bijective :
    Continuous freeBdryBorelMap ∧ Function.Bijective freeBdryBorelMap := by
  refine ⟨continuous_quot_mk.comp (continuous_fst.prodMk (continuous_const.prodMk
    continuous_snd)), ?_, ?_⟩
  · rintro ⟨e, d⟩ ⟨e', d'⟩ h
    obtain ⟨g, hg⟩ := exists_of_orbit_eq h
    have h1 : ((barEG Circle).ρ g).hom e = e' := congrArg Prod.fst hg
    have h2 : g • (QuotientGroup.mk 1 : Circle ⧸ (⊥ : Subgroup Circle)) = QuotientGroup.mk 1 :=
      congrArg (fun p => p.2.1) hg
    have h3 : d = d' := congrArg (fun p => p.2.2) hg
    have hg1 : g = 1 := by
      have := congrArg chi h2
      rw [chi_smul, chi_mk] at this
      exact Subtype.ext (by simpa using this)
    subst hg1 h3
    rw [Action.ρ_one] at h1
    exact Prod.ext h1 rfl
  · refine Quot.ind fun ⟨e, q, d⟩ => ?_
    induction q using QuotientGroup.induction_on with | H z =>
    refine ⟨(((barEG Circle).ρ z⁻¹).hom e, d), Quot.sound ⟨z, Prod.ext ?_ (Prod.ext ?_ rfl)⟩⟩
    · change ((barEG Circle).ρ z * (barEG Circle).ρ z⁻¹).hom e = e
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    · change ((z * 1 : Circle) : Circle ⧸ (⊥ : Subgroup Circle)) = z
      rw [mul_one]

/-- Under `freeBdryBorelMap` and `borelPolesHomeo`, the Borel attaching map of the free `1`-cell
of `rotS2Complex` is `(e, ±1) ↦ ([e], ±1)`: `attachFun ([1], s)` is the end point `±1` of `s`. -/
theorem borelAttach_free (e : (barEG Circle).V) (s : diskBoundary.{0} 1) :
    borelPolesHomeo (((borelSpace Circle).map (rotS2Complex.attach (2 : Fin 3))).hom
      (freeBdryBorelMap (e, s))) = (Quot.mk _ e, attachFun (QuotientGroup.mk 1, s)) :=
  rfl

/-- Under `freeBdryBorelMap` and `freeCellBorelMap`, the Borel cell inclusion of the free
`1`-cell of `rotS2Complex` is `id × (S⁰ ⊆ D¹)`. -/
theorem borelCellInclusion_free (e : (barEG Circle).V) (s : diskBoundary.{0} 1) :
    ((borelSpace Circle).map (orbitCellInclusion (rotS2Complex.isotropy (2 : Fin 3))
      (rotS2Complex.dim (2 : Fin 3)))).hom (freeBdryBorelMap (e, s)) =
      freeCellBorelMap (e, diskBoundaryInclusion.{0} 1 s) :=
  rfl

/-- `ET = |B(T, T, *)|` is not a point and its action is not trivial: some `g` moves some `e`
(`Action.Sanity.Topological.exists_ρ_ne_barEG`, at `T = Circle`). -/
theorem barEG_exists_moved : ∃ (g : Circle) (e : (barEG Circle).V),
    ((barEG Circle).ρ g).hom e ≠ e :=
  haveI : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, Circle.exp_pi_ne_one⟩⟩
  Action.Sanity.Topological.exists_ρ_ne_barEG

/-- The Borel attaching map `ET ×_T (T/1 × S⁰) → ET ×_T {N, S}` of the free `1`-cell of
`rotS2Complex` is not injective: `[e, ([1], s)]` and `[g e, ([1], s)]` are distinct and have the
same image, for `g`, `e` as in `barEG_exists_moved`. With a one-point `E` in place of `ET` this
map would be a bijection, so this uses the bar model. -/
theorem borelAttach_free_not_injective :
    ¬ Function.Injective
      ((borelSpace Circle).map (rotS2Complex.attach (2 : Fin 3))).hom := by
  intro hinj
  obtain ⟨g, e, hg⟩ := barEG_exists_moved
  let s : diskBoundary.{0} 1 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have h : freeBdryBorelMap (e, s) = freeBdryBorelMap (((barEG Circle).ρ g).hom e, s) := by
    refine hinj (borelPolesHomeo.injective ?_)
    rw [borelAttach_free, borelAttach_free]
    exact Prod.ext (Quot.sound ⟨g, rfl⟩) rfl
  exact hg (congrArg Prod.fst (freeBdryBorelMap_continuous_bijective.2.1 h)).symm

/-- First theorem at the corners: the Borel squares of `rotS2Complex_first_borelPushout`, with
their corners named.

* `borelPtHomeoBT : ET ×_T X₁ ≃ₜ BT` (the north pole) is `[e, x] ↦ [e]`.
* `borelPolesHomeo : ET ×_T X₂ ≃ₜ BT × {N, S}` (the two poles) is `[e, t] ↦ ([e], t)`.
* `borelTopCellHomeoBT : ET ×_T (T/T × D⁰) ≃ₜ BT` at both fixed `0`-cells is `[e, x] ↦ [e]`.
* At the free `1`-cell, `freeCellBorelMap : ET × D¹ → ET ×_T (T/1 × D¹)` and
  `freeBdryBorelMap : ET × S⁰ → ET ×_T (T/1 × S⁰)` are both `(e, s) ↦ [e, ([1], s)]`. They are
  continuous bijections. Under them the Borel attaching map is `(e, ±1) ↦ ([e], ±1)` and the
  Borel cell inclusion is `id × (S⁰ ⊆ D¹)`.

The Borel attaching map `(e, ±1) ↦ ([e], ±1)` is not injective
(`borelAttach_free_not_injective`, from `barEG_exists_moved`). So these corners are not those of
a one-point `E`. This is a Borel stand-in for the cell reduction in the proof of Lurie,
A survey of elliptic cohomology, Theorem 3.2 (p. 24). -/
theorem rotS2Complex_first_corners :
    (∀ e : (barEG Circle).V, borelPtHomeoBT
      (Quot.mk _ ((e, PUnit.unit) : (barEG Circle ⊗ rotS2Complex.skeleton 1).V)) =
        Quot.mk _ e) ∧
    (∀ (e : (barEG Circle).V) (t : Poles), borelPolesHomeo
      (Quot.mk _ ((e, t) : (barEG Circle ⊗ rotS2Complex.skeleton 2).V)) = (Quot.mk _ e, t)) ∧
    (∀ (e : (barEG Circle).V) (x : (orbit Circle ⊤ ⊗ trivial Circle (disk.{0} 0)).V),
      borelTopCellHomeoBT (Quot.mk _ ((e, x) : (barEG Circle ⊗ (orbit Circle
        (rotS2Complex.isotropy (0 : Fin 3)) ⊗ trivial Circle
        (disk.{0} (rotS2Complex.dim (0 : Fin 3))))).V)) = Quot.mk _ e ∧
      borelTopCellHomeoBT (Quot.mk _ ((e, x) : (barEG Circle ⊗ (orbit Circle
        (rotS2Complex.isotropy (1 : Fin 3)) ⊗ trivial Circle
        (disk.{0} (rotS2Complex.dim (1 : Fin 3))))).V)) = Quot.mk _ e) ∧
    (Continuous freeCellBorelMap ∧ Function.Bijective freeCellBorelMap) ∧
    (Continuous freeBdryBorelMap ∧ Function.Bijective freeBdryBorelMap) ∧
    (∀ (e : (barEG Circle).V) (s : diskBoundary.{0} 1),
      borelPolesHomeo (((borelSpace Circle).map (rotS2Complex.attach (2 : Fin 3))).hom
        (freeBdryBorelMap (e, s))) = (Quot.mk _ e, attachFun (QuotientGroup.mk 1, s))) ∧
    (∀ (e : (barEG Circle).V) (s : diskBoundary.{0} 1),
      ((borelSpace Circle).map (orbitCellInclusion (rotS2Complex.isotropy (2 : Fin 3))
        (rotS2Complex.dim (2 : Fin 3)))).hom (freeBdryBorelMap (e, s)) =
        freeCellBorelMap (e, diskBoundaryInclusion.{0} 1 s)) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, freeCellBorelMap_continuous_bijective,
    freeBdryBorelMap_continuous_bijective, borelAttach_free, borelCellInclusion_free⟩

end EquivariantCohomologyBorelRouteModels

namespace Action.Sanity.EquivariantBorel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- In a pushout square of `G`-spaces, every point of the corner comes from one of the two
legs. -/
theorem exists_of_isPushout {A X B Y : Action TopCat.{u} G} {f : A ⟶ X} {j : A ⟶ B}
    {i : X ⟶ Y} {c : B ⟶ Y} (h : IsPushout f j i c) (y : Y.V) :
    (∃ x, i.hom.hom x = y) ∨ ∃ b, c.hom.hom b = y :=
  Limits.Types.eq_or_eq_of_isPushout
    (h.map (Action.forget TopCat.{u} G ⋙ CategoryTheory.forget TopCat.{u})) y

/-- Over a compact group, every stage of the filtration of a finite `G`-CW complex is compact:
it is covered by the stage before it and one cell `G/H × Dⁿ`. -/
theorem compactSpace_skeleton [CompactSpace G] {X : Action TopCat.{u} G}
    (C : FiniteCellComplex X) (i : Fin (C.cells + 1)) : CompactSpace (C.skeleton i).V := by
  induction i using Fin.induction with
  | zero =>
    have := C.isEmpty_skeleton_zero
    exact Finite.compactSpace
  | succ i ih =>
    have hB : CompactSpace (orbit G (C.isotropy i) ⊗ trivial G (disk.{u} (C.dim i))).V :=
      inferInstanceAs (CompactSpace ((G ⧸ C.isotropy i) × (disk.{u} (C.dim i) : Type u)))
    refine isCompact_univ_iff.1 ?_
    have hu : Set.range (C.incl i).hom.hom ∪ Set.range (C.characteristic i).hom.hom =
        (Set.univ : Set (C.skeleton i.succ).V) := by
      refine Set.eq_univ_of_forall fun y => ?_
      rcases exists_of_isPushout (C.isPushout i) y with ⟨x, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨b, rfl⟩
    rw [← hu]
    exact (isCompact_range (C.incl i).hom.hom.continuous).union
      (isCompact_range (C.characteristic i).hom.hom.continuous)

/-- Over a compact group, such as a compact abelian Lie group `T`, a space with a finite `G`-CW
structure is compact. -/
theorem compactSpace_of_finiteCellComplex [CompactSpace G] {X : Action TopCat.{u} G}
    (C : FiniteCellComplex X) : CompactSpace X.V :=
  have : CompactSpace ((Action.forget TopCat.{u} G).obj (C.skeleton (Fin.last C.cells))) :=
    compactSpace_skeleton C (Fin.last C.cells)
  (TopCat.homeoOfIso ((Action.forget TopCat.{u} G).mapIso C.iso)).compactSpace

/-- Over a compact group, a space that is not compact, with the trivial action, has no finite
`G`-CW structure. -/
theorem isEmpty_finiteCellComplex_trivial [CompactSpace G] (Y : TopCat.{u})
    (hY : ¬ CompactSpace Y) : IsEmpty (FiniteCellComplex (trivial G Y)) :=
  ⟨fun C => hY (compactSpace_of_finiteCellComplex C)⟩

/-- Non-example: the real line, with the trivial action of the circle group, is not a finite
`T`-space. -/
theorem isEmpty_finiteCellComplex_real :
    IsEmpty (FiniteCellComplex (trivial Circle (TopCat.of ℝ))) :=
  isEmpty_finiteCellComplex_trivial _
    (not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace ℝ)))

/-- Non-example: an infinite discrete space, with the trivial action of the circle group, is not
a finite `T`-space. -/
theorem isEmpty_finiteCellComplex_nat :
    IsEmpty (FiniteCellComplex (trivial Circle (TopCat.of ℕ))) :=
  isEmpty_finiteCellComplex_trivial _
    (not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace ℕ)))

end Action.Sanity.EquivariantBorel
