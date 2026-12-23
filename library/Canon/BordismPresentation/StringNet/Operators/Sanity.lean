/-
Tests for the maps and operators of the comparison of string nets with the state space.
-/
import Canon.BordismPresentation.StringNet.Operators
import Canon.BordismPresentation.StringNet.Witnesses.RimValue
import Canon.BordismPresentation.StringNet.Witnesses.TorusDual
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Chain
import Canon.Lemmas.BordismPresentation.StringNet.Closed.FixedVectors
import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteExists
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Projectors
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Comparison
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Empty
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Invariant
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realisation
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Space
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Sphere
import Canon.Lemmas.Checks.StringNet.GaugeAverage
import Canon.Lemmas.Checks.StringNet.LuneCells
import Canon.Lemmas.StringNet.CylinderNotIdVecG
import Canon.Lemmas.StringNet.TransitionCompose
import Canon.Lemmas.StringNet.VecGWeights
import Canon.StringNet.Cylinder.Sanity
import Canon.StringNet.Transition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for `IsDualGraphMap`, `IsLoopAddition`, `IsPlaquette` and `IsCylinderOperator`

In the plane without a point the square loop is a loop around the point added to the empty graph,
the empty graph is none, and a loop around a point puts the colour on an edge of the new graph. The
operator of the point sends the empty graph to a combination that becomes the empty graph once
points are filled in: the weights are the dimensions over the sum of their squares. For graded
vector spaces of a finite group it is the average over the colours. Over a fusion category there is
exactly one operator of each puncture, it is idempotent, commutes with that of any other and becomes
the identity once the punctures are filled in, and the string nets that all of them fix are those of
the surface with the punctures filled in. On the sphere with one puncture it is the identity, with
two punctures it is not.

There is exactly one dual-graph map, it is bijective, on the square torus it carries the factor of
both edges, and another choice of the square roots changes signs only.

Between any two decompositions of a surface, whatever their cells, there is exactly one operator of
the cylinder, so it does not depend on how the cylinder is cut, and the operators compose. It is one
of `StringNet.IsTransition` and absorbs the product cylinders on both sides, and that of a
decomposition to itself is the idempotent `A`. The dual-graph map carries `A` to the product of the
operators of the vertices, and the operators to the identity of the surface. On the sphere every
operator has rank one, that of one loop is the identity, and for graded vector spaces of a finite
group `A` is the average over the group.
-/

namespace BordismPresentation.StringNet.OperatorsSanity

open CategoryTheory MonoidalCategory TensorCat Set
open scoped Manifold

universe w s v u t

section Abbreviations

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The choices of square roots of the dimensions of the simple objects, equal on dual objects. -/
abbrev DimRoots [IsFusion k C] : Type (max u w) :=
  {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}

/-- The square roots of the sum of the squares of the dimensions. -/
abbrev GlobalRoots : Type w :=
  {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}

variable {C} {D V E F : Type t} [Finite D]

/-- For labels of the edges, a morphism from the unit to the word around every face. -/
abbrev FaceColours (M : CombinatorialMapB D V E F) (o : _root_.StringNet.Orientation M)
    (base : F → D) (l : E → SimpleClass C) : Type (max t v) :=
  ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base (fun e => (l e).out) f

variable {M : CombinatorialMapB D V E F} {o : _root_.StringNet.Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The tensor product of morphisms for all faces, as a vector of the state space. -/
noncomputable abbrev vector {l : E → SimpleClass C} (ψ : FaceColours M o base.1 l) :
    _root_.StringNet.stateSpace k C M o base :=
  _root_.StringNet.labelIncl k C M o base.1 l
    (PiTensorProduct.tprod k ψ : _root_.StringNet.labelSpace k C M o base.1 l)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

variable (C) in
/-- The string nets of a surface without the vertices of a decomposition. -/
abbrev PuncturedNets (Δ : CellDecomposition σ M base) : Type (max u v w s) :=
  NetSpace k C σ (range Δ.point)ᶜ

variable {k}

/-- A map into the string nets without the vertices, followed by the inclusion in the surface and
divided by the root of the global dimension for every vertex. -/
noncomputable abbrev normalised (Dg : GlobalRoots k C) {Δ : CellDecomposition σ M base}
    (π : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ) :
    _root_.StringNet.stateSpace k C M o base →ₗ[k] NetSpace k C σ univ :=
  Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π)

end Abbreviations

/-- The square around the unit square, three times as wide. -/
abbrev wideSquare : Set ℂ := Icc (-1) 2 ×ℂ Icc (-1) 2

section Loops

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The loop on the rim is a loop around the centre added to the empty graph. -/
theorem isLoopAround_rim (X : C) :
    IsLoopAround RimLoop.centre X (ColouredGraph.empty planeOrientation {RimLoop.centre}ᶜ)
      (RimLoop.graph X subset_rfl) := by
  have hmem : RimLoop.centre ∈ unitSquare :=
    ⟨⟨by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩,
      by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩
  have hsub : (RimLoop.graph X (subset_rfl (a := {RimLoop.centre}ᶜ))).support ⊆
      rim '' Icc (0 : ℝ) 1 := by
    rintro x (⟨v, rfl⟩ | hx)
    · exact ⟨0, by simp, RimLoop.rim_zero⟩
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact ⟨t, ht, rfl⟩
  have hout : ∀ x ∈ rim '' Icc (0 : ℝ) 1, x ∈ id '' unitSquare := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, RimLoop.rim_mem ht, rfl⟩
  refine ⟨id, isEmbeddedDisc_affine (AffineMap.id ℝ ℂ) (by simp) (mapsTo_univ _ _), rfl,
    ?_, ?_, ⟨⟨fun e => e.elim0, fun v => v.elim0⟩, fun e a ha b hb hab h => ?_, fun v h => ?_⟩,
    ?_, (0 : Fin 1), (0 : Fin 1), ?_, fun _ _ => rfl, rfl, rfl, rfl, ?_⟩
  · rw [image_id]
    exact inter_eq_right.2 (singleton_subset_iff.2 hmem)
  · refine Set.disjoint_left.2 fun x hx _ => ?_
    rcases hx with ⟨v, -⟩ | hx
    · exact v.elim0
    · exact (mem_iUnion.1 hx).choose.elim0
  · exact absurd (hout _ (hsub (Or.inr (mem_iUnion.2 ⟨e, a, ha, rfl⟩))))
      (h a (left_mem_Icc.2 hab.le))
  · exact absurd (hout _ (hsub (Or.inl ⟨v, rfl⟩))) h
  · rw [image_id, image_id]
    exact inter_subset_left.trans hsub
  · exact RimLoop.rim_zero.symm
  · exact (Category.comp_id _).symm

/-- The empty graph has no loop around a point. -/
theorem not_isLoopAround_empty {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} (p : S) (X : C)
    (G : ColouredGraph C σ Pᶜ) : ¬ IsLoopAround p X G (ColouredGraph.empty σ Pᶜ) := by
  rintro ⟨h, -, -, -, -, -, -, v, -⟩
  exact v.elim0

/-- A loop addition puts the colour on an edge of the new graph and misses the old one. -/
theorem exists_colour {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} {p : S} {X : C}
    {G G' : ColouredGraph C σ Pᶜ} (h : IsLoopAround p X G G') :
    p ∈ P ∧ p ∉ G.support ∧ ∃ e, G'.colour e = X ∧ G'.source e = G'.target e := by
  obtain ⟨h', -, hp, hP, hd, -, -, v, e, -, -, hc, hl, -⟩ := h
  have hmem : p ∈ h' '' unitSquare ∩ P := by rw [hP]; rfl
  refine ⟨hmem.2, fun hG => Set.disjoint_left.1 hd hG hmem.1, e, hc, ?_⟩
  have h1 := (G'.mem_halfEdges v (e, true)).1 (by rw [hl]; simp)
  have h2 := (G'.mem_halfEdges v (e, false)).1 (by rw [hl]; simp)
  exact h1.trans h2.symm

end Loops

section Plaquette

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Operators that add a loop around the same point to the same graph agree on its class. -/
theorem isLoopAddition_unique {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} {p : S}
    {B B' : Module.End k (NetSpace k C σ Pᶜ)} {G : ColouredGraph C σ Pᶜ}
    (h : IsLoopAddition k P p B G) (h' : IsLoopAddition k P p B' G) :
    B (netClass k σ (Finsupp.single G 1)) = B' (netClass k σ (Finsupp.single G 1)) := by
  choose G' hG' using h.1
  rw [h.2 G' hG', h'.2 G' hG']

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A loop is added around a puncture only. -/
theorem mem_of_isLoopAddition [Nonempty (SimpleClass C)] {S : Type s} [TopologicalSpace S]
    [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    {P : Set S} {p : S} {B : Module.End k (NetSpace k C σ Pᶜ)} {G : ColouredGraph C σ Pᶜ}
    (h : IsLoopAddition k P p B G) : p ∈ P :=
  (exists_colour (h.1 (Classical.arbitrary _)).choose_spec).1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- There is at most one operator of a puncture. -/
theorem isPlaquette_unique {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} {p : S}
    {B B' : Module.End k (NetSpace k C σ Pᶜ)} (h : IsPlaquette k P p B)
    (h' : IsPlaquette k P p B') : B = B' := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_)
  have : Finsupp.single G a = a • Finsupp.single G 1 := by simp
  rw [this, map_smul, map_smul]
  exact congrArg (a • ·) (isLoopAddition_unique (h G) (h' G))

/-- For the graded vector spaces of a finite group the loop of Figure 6 is the average of the loops
coloured by the elements of the group. -/
theorem isLoopAddition_vecG {k : Type u} [Field k] {Γ : Type v} [Group Γ] [Finite Γ]
    {ω : groupCohomology.mulCocycles₃ Γ kˣ} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} {p : S}
    {B : Module.End k (NetSpace k (VecG k ω) σ Pᶜ)} {G : ColouredGraph (VecG k ω) σ Pᶜ}
    (h : IsLoopAddition k P p B G) {L : Γ → ColouredGraph (VecG k ω) σ Pᶜ}
    (hL : ∀ g, IsLoopAround p (VecG.simpleClassEquiv k ω g).out G (L g)) :
    B (netClass k σ (Finsupp.single G 1)) =
      (Nat.card Γ : k)⁻¹ • ∑ᶠ g, netClass k σ (Finsupp.single (L g) 1) := by
  have hcard : ∑ᶠ _ : SimpleClass (VecG k ω), (1 : k) = Nat.card Γ := by
    have := Fintype.ofFinite Γ
    rw [← finsum_comp_equiv (VecG.simpleClassEquiv k ω), finsum_eq_sum_of_fintype]
    simp
  rw [h.2 (L ∘ (VecG.simpleClassEquiv k ω).symm) fun i => by
    simpa using hL ((VecG.simpleClassEquiv k ω).symm i)]
  simp only [VecG.scalarDim_simpleClass_out, one_pow, one_smul, hcard]
  rw [← finsum_comp_equiv (VecG.simpleClassEquiv k ω)]
  simp

end Plaquette

/-- Round a puncture of the plane with a square of points beside it the loop added to the empty
graph disappears when points are filled in, if the endomorphisms of the unit are scalars and the
sum of the squares of the dimensions is finite and not zero. -/
theorem inclusion_loopAddition_empty : ∀ (k : Type) [Field k] (C : Type) [Category.{0} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [Finite (SimpleClass C)] (σ : SurfaceOrientation ℂ),
    σ.charts = {OpenPartialHomeomorph.refl ℂ} → ∀ (P U : Set ℂ) (hPU : Pᶜ ⊆ U),
    wideSquare ⊆ U → wideSquare ∩ P = {RimLoop.centre} →
    ∀ B : Module.End k (NetSpace k C σ Pᶜ),
    IsLoopAddition k P RimLoop.centre B (ColouredGraph.empty σ Pᶜ) →
    (∀ i : SimpleClass C,
      PivotalCategoryB.rightTrace (𝟙 i.out) = PivotalCategoryB.scalarDim k i.out • 𝟙 (𝟙_ C)) →
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 →
      inclusion k σ hPU (B (netClass k σ (Finsupp.single (ColouredGraph.empty σ Pᶜ) 1))) =
        netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1) := by
  intro k _ C _ _ _ _ _ _ _ _ _ σ hσ P U hPU hbigU hP B hB hd hD
  obtain rfl : σ = planeOrientation := by
    cases σ
    subst hσ
    rfl
  have := Fintype.ofFinite (SimpleClass C)
  have hin : ∀ z ∈ unitSquare, z ∈ Icc (-1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 2 := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hoff : ∀ z ∈ Icc (-1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 2, z ≠ RimLoop.centre → z ∈ Pᶜ :=
    fun z hz hne hzP => hne (hP.subset ⟨hz, hzP⟩)
  -- the loop on the rim as a graph off `P`
  let L : ∀ i : SimpleClass C, ColouredGraph C planeOrientation Pᶜ := fun i =>
    { RimLoop.graph i.out (subset_rfl (a := ({RimLoop.centre} : Set ℂ)ᶜ)) with
      vertex_mem := fun _ => hoff 0 (hin _ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩) fun h => by
        have := congrArg Complex.re h
        norm_num [RimLoop.centre] at this
      edge_mem := fun e t ht =>
        ⟨hoff _ (hin _ (RimLoop.rim_mem (Ioo_subset_Icc_self ht))) (RimLoop.rim_ne_centre t),
          ((RimLoop.graph i.out (subset_rfl (a := ({RimLoop.centre} : Set ℂ)ᶜ))).edge_mem e t ht).2⟩
      star := fun v => by
        obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        refine ⟨RimLoop.starDisc, isEmbeddedDisc_affine RimLoop.starDisc RimLoop.det_starDisc
          fun z hz => hoff _ ?_ fun h => ?_, ?_⟩
        · rw [RimLoop.starDisc_apply]
          exact ⟨⟨by linarith [hz.1.2, hz.2.2], by linarith [hz.1.1, hz.2.1]⟩,
            by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1]⟩
        · rw [RimLoop.starDisc_apply] at h
          have := congrArg Complex.re h
          simp only [RimLoop.centre] at this
          linarith [hz.1.1, hz.2.1]
        · have hl : (List.range ((RimLoop.data i.out).halfEdges (0 : Fin 1)).length).map (fun j =>
              (⟨(j + 1 : ℝ) / (((RimLoop.data i.out).halfEdges (0 : Fin 1)).length + 1), 0⟩ : ℂ)) =
                RimLoop.starLegs := by
            simp only [RimLoop.data, List.length_cons, List.length_nil, RimLoop.starLegs]
            norm_num [List.range_succ]
          exact hl.symm ▸ RimLoop.isStar_data i.out }
  have hadd : ∀ i : SimpleClass C,
      IsLoopAround RimLoop.centre i.out (ColouredGraph.empty planeOrientation Pᶜ) (L i) := by
    intro i
    refine ⟨id, isEmbeddedDisc_affine (AffineMap.id ℝ ℂ) (by simp) (mapsTo_univ _ _), rfl, ?_,
      ?_, ⟨⟨fun e => e.elim0, fun v => v.elim0⟩, fun e a ha b hb hab h => ?_, fun v h => ?_⟩,
      ?_, (0 : Fin 1), (0 : Fin 1), RimLoop.rim_zero.symm, fun _ _ => rfl, rfl, rfl, rfl,
      (Category.comp_id _).symm⟩
    · rw [image_id]
      refine subset_antisymm (fun z hz => hP.subset ⟨hin z hz.1, hz.2⟩) ?_
      rintro _ rfl
      refine ⟨?_, ((Eq.symm hP).subset rfl).2⟩
      exact ⟨⟨by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩,
        by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩
    · refine Set.disjoint_left.2 fun x hx _ => ?_
      rcases hx with ⟨v, -⟩ | hx
      · exact v.elim0
      · exact (mem_iUnion.1 hx).choose.elim0
    · exact absurd (mem_image_of_mem id (RimLoop.rim_mem ha)) (h a (left_mem_Icc.2 hab.le))
    · exact absurd (mem_image_of_mem id (show (0 : ℂ) ∈ unitSquare from
        ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)) h
    · rintro x ⟨⟨v, rfl⟩ | hx, -⟩
      · exact ⟨_, ⟨0, by simp, rfl⟩, RimLoop.rim_zero⟩
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  rw [hB.2 L hadd, map_smul, finsum_eq_sum_of_fintype (fun i : SimpleClass C =>
      PivotalCategoryB.scalarDim k i.out • netClass k planeOrientation (Finsupp.single (L i) 1)),
          map_sum]
  have hi : ∀ i : SimpleClass C, inclusion k planeOrientation hPU
      (PivotalCategoryB.scalarDim k i.out • netClass k planeOrientation (Finsupp.single (L i) 1)) =
      (PivotalCategoryB.scalarDim k i.out ^ 2) •
        netClass k planeOrientation (Finsupp.single (ColouredGraph.empty planeOrientation U) 1) :=
            fun i => by
    rw [map_smul]
    have hin' : inclusion k planeOrientation hPU
        (netClass k planeOrientation (Finsupp.single (L i) 1)) =
        netClass k planeOrientation (Finsupp.single ((L i).ofSubset hPU) 1) := by
      refine (Submodule.mapQ_apply _ _ _ _).trans ?_
      simp [netClass, Finsupp.lmapDomain_apply]
    rw [hin', StringNets.netClass_eq_smul_of_hasValue (h := RimLoop.bigDisc)
      (isEmbeddedDisc_affine RimLoop.bigDisc ?_ fun z hz => hbigU ?_) _ ?_ _
      (RimLoop.hasValue_square i.out) (hd i), smul_smul, sq]
    · have hl : RimLoop.bigDisc.linear = (3 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
        simp [RimLoop.bigDisc]
      rw [hl, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
      norm_num
    · have hbig : ∀ x ∈ unitSquare, x ∈ RimLoop.bigDisc '' unitSquare := fun x hx => by
        obtain ⟨⟨a, b⟩, c, d⟩ := hx
        refine ⟨⟨(x.re + 1) / 3, (x.im + 1) / 3⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
        iterate 4 (simp only; linarith)
        rw [RimLoop.bigDisc_apply]
        apply Complex.ext <;> simp <;> ring
      rintro x (⟨v, rfl⟩ | hx)
      · exact hbig _ (show (0 : ℂ) ∈ unitSquare from ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        exact hbig _ (RimLoop.rim_mem ht)
    · rw [RimLoop.bigDisc_apply]
      obtain ⟨⟨a, b⟩, c, d⟩ := hz
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
    smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- So the operator of such a puncture, followed by filling points in, keeps the empty graph. -/
theorem inclusion_plaquette_empty : ∀ (k : Type) [Field k] (C : Type) [Category.{0} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [Finite (SimpleClass C)] (σ : SurfaceOrientation ℂ),
    σ.charts = {OpenPartialHomeomorph.refl ℂ} → ∀ (P U : Set ℂ) (hPU : Pᶜ ⊆ U),
    wideSquare ⊆ U → wideSquare ∩ P = {RimLoop.centre} →
    ∀ B : Module.End k (NetSpace k C σ Pᶜ), IsPlaquette k P RimLoop.centre B →
    (∀ i : SimpleClass C,
      PivotalCategoryB.rightTrace (𝟙 i.out) = PivotalCategoryB.scalarDim k i.out • 𝟙 (𝟙_ C)) →
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 →
      inclusion k σ hPU (B (netClass k σ (Finsupp.single (ColouredGraph.empty σ Pᶜ) 1))) =
        netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1) :=
  fun k _ C _ _ _ _ _ _ _ _ _ σ hσ P U hPU hU hP B hB =>
    inclusion_loopAddition_empty k C σ hσ P U hPU hU hP B (hB _)

section Maps

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : DimRoots k C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- There is at most one dual-graph map. -/
theorem isDualGraphMap_unique {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t}
    [Finite D] {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}
    {π π' : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ}
    (h : IsDualGraphMap k Δ o r π) (h' : IsDualGraphMap k Δ o r π') : π = π' := by
  classical
  refine DirectSum.linearMap_ext k fun l => ?_
  change π ∘ₗ _root_.StringNet.labelIncl k C M o base.1 l =
    π' ∘ₗ _root_.StringNet.labelIncl k C M o base.1 l
  refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  obtain ⟨⟨G, hG⟩, hπ⟩ := h l ψ
  exact (hπ G hG).trans ((h' l ψ).2 G hG).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On the square torus a labelled vector goes to the product of the two square roots times the
class of the cross. -/
theorem isDualGraphMap_torus
    {π : _root_.StringNet.stateSpace k C Torus.map Torus.mapOrientation Torus.base →ₗ[k]
      NetSpace k C Torus.orientation (range Torus.decomposition.point)ᶜ}
    (h : IsDualGraphMap k Torus.decomposition Torus.mapOrientation r π)
    (l : Fin 2 → SimpleClass C) (ψ : FaceColours Torus.map Torus.mapOrientation Torus.base.1 l) :
    π (vector k ψ) =
      (r.1 (l 0) * r.1 (l 1)) • netClass k Torus.orientation
        (Finsupp.single (Torus.dualGraph (fun e => (l e).out)
          (ψ 0 ≫ eqToHom (Torus.lineObj_dualEnds fun e => (l e).out).symm)) 1) := by
  rw [(h l ψ).2 _ (Torus.isDualGraph_dualGraph _ ψ (Torus.lineObj_dualEnds _)),
    finprod_eq_prod_of_fintype, Fin.prod_univ_two]

/-- Round each of finitely many punctures of a surface there is an operator, and it is
idempotent. -/
theorem exists_isPlaquette {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S}
    (hP : P.Finite) {p : S} (hp : p ∈ P) :
    ∃ B : Module.End k (NetSpace k C σ Pᶜ), IsPlaquette k P p B ∧ IsIdempotentElem B := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨B, hB⟩ := StringNets.exists_isPlaquette (k := k) (σ := σ)
    (StringNets.isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective)
    hP hp
  exact ⟨B, hB, StringNets.isIdempotentElem_plaquette hP hp hB⟩

/-- Once the punctures are filled in, the operator of each of them is the identity. -/
theorem inclusion_comp_plaquette {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S}
    (hP : P.Finite) {p : S} (hp : p ∈ P) {B : Module.End k (NetSpace k C σ Pᶜ)}
    (hB : IsPlaquette k P p B) :
    inclusion k σ (subset_univ Pᶜ) ∘ₗ B = inclusion k σ (subset_univ Pᶜ) :=
  StringNets.inclusion_comp_plaquette (StringNets.isUnitCentral_of_surjective k
    (IsFusion.unit_end (k := k) (C := C)).surjective) hP hp hB

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The operators of two punctures commute. -/
theorem commute_isPlaquette {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S}
    (hP : P.Finite) {p q : S} (hp : p ∈ P) (hq : q ∈ P)
    {B B' : Module.End k (NetSpace k C σ Pᶜ)} (hB : IsPlaquette k P p B)
    (hB' : IsPlaquette k P q B') : Commute B B' := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  exact StringNets.commute_plaquette hP hp hq hB hB'

/-- Theorem 3.9 (3): filling the punctures in is an isomorphism from the string nets that all the
operators fix to the string nets of the whole surface. -/
theorem bijective_inclusion_fixed {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S}
    (hP : P.Finite) {B : P → Module.End k (NetSpace k C σ Pᶜ)}
    (hB : ∀ p : P, IsPlaquette k P (p : S) (B p)) :
    Function.Bijective
      (inclusion k σ (subset_univ Pᶜ) ∘ₗ (⨅ p : P, LinearMap.ker (B p - 1)).subtype) := by
  have : IsSphericalFusion k C := {}
  obtain ⟨B', hB', -, -, h⟩ := StringNets.exists_projectors (k := k) (C := C) (σ := σ) hP
  rwa [show B = B' from funext fun p => isPlaquette_unique (hB p) (hB' p)]

/-- Every decomposition has a dual-graph map. -/
theorem exists_isDualGraphMap {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t}
    [Finite D] {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M) :
    ∃ π, IsDualGraphMap k Δ o r π := by
  have hC := StringNets.isUnitCentral_of_surjective k
    (IsFusion.unit_end (k := k) (C := C)).surjective
  obtain ⟨χ, hχ⟩ := StringNets.exists_invariant (k := k) hC Δ o
  obtain ⟨Φ, hΦ⟩ := StringNets.exists_isRealisation_equiv hC χ hχ
  exact ⟨_, hΦ.isDualGraphMap (r := r)⟩

/-- Lemma 5.3: the map from the state space to the string nets of the surface without the vertices
is bijective. -/
theorem bijective_dualGraphMap {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t}
    [Finite D] {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}
    {π : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ}
    (h : IsDualGraphMap k Δ o r π) : Function.Bijective π := by
  have hC := StringNets.isUnitCentral_of_surjective k
    (IsFusion.unit_end (k := k) (C := C)).surjective
  obtain ⟨χ, hχ⟩ := StringNets.exists_invariant (k := k) hC Δ o
  obtain ⟨Φ, hΦ⟩ := StringNets.exists_isRealisation_equiv hC χ hχ
  rw [hΦ.eq_of_isDualGraphMap h]
  exact Φ.bijective.comp (_root_.StringNet.bijective_weightedDualGraphMap k M o base.1 base.2 r.1
    fun i => _root_.StringNet.ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The choice of the square roots is harmless: the maps of two choices differ on every labelling by
the sign between the products of the roots. -/
theorem smul_dualGraphMap {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t}
    [Finite D] {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}
    {π π' : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ}
    (r' : DimRoots k C) (h : IsDualGraphMap k Δ o r π) (h' : IsDualGraphMap k Δ o r' π')
    (l : E → SimpleClass C) (ψ : FaceColours M o base.1 l) :
    (∏ᶠ e, r.1 (l e)) • π' (vector k ψ) = (∏ᶠ e, r'.1 (l e)) • π (vector k ψ) := by
  obtain ⟨⟨G, hG⟩, hπ⟩ := h l ψ
  rw [hπ G hG, (h' l ψ).2 G hG, smul_smul, smul_smul, mul_comm]

variable (Dg : GlobalRoots k C)

/-- The product cylinder of the torus is an operator of the cylinder. -/
theorem isCylinderOperator_torus :
    IsCylinderOperator k r Dg Torus.decomposition Torus.mapOrientation Torus.decomposition
      Torus.mapOrientation
      (_root_.StringNet.cylinderStateSum k Torus.map Torus.mapOrientation Torus.base r) :=
  .product _ _

/-- Between any two decompositions of a surface, whatever their cells, orientations of edges and
first sides, there is an operator of the cylinder. -/
theorem exists_isCylinderOperator {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (Δ' : CellDecomposition σ M' base') (o : _root_.StringNet.Orientation M)
    (o' : _root_.StringNet.Orientation M') :
    ∃ f, IsCylinderOperator k r Dg Δ o Δ' o' f :=
  StringNets.exists_isCylinderOperator k r Dg Δ o Δ' o'

/-- On a surface with points the operators of the cylinder are operators of sequences of moves. -/
theorem exists_isTransition {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} [Nonempty S]
    {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {Δ' : CellDecomposition σ M' base'} {o : _root_.StringNet.Orientation M}
    {o' : _root_.StringNet.Orientation M'}
    {f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
      _root_.StringNet.stateSpace k C M' o' base'}
    (h : IsCylinderOperator k r Dg Δ o Δ' o' f) :
    ∃ R, _root_.StringNet.IsTransition k r Dg M o base M' o' base' f R := by
  induction h with
  | product => exact ⟨_, .refl⟩
  | glue _ _ ih ih' => exact ⟨_, ih.choose_spec.trans k r Dg _ _ _ ih'.choose_spec⟩
  | eraseVertex h ho hb => exact ⟨_, _root_.StringNet.isTransition_eraseVertexStateSum h ho hb⟩
  | addVertex h ho hb => exact ⟨_, _root_.StringNet.isTransition_addVertexStateSum h ho hb⟩
  | eraseEdge h ho hd hd' hb =>
    exact ⟨_, _root_.StringNet.isTransition_eraseEdgeStateSum hd hd' h ho hb⟩
  | addEdge h ho hd hd' hb =>
    exact ⟨_, _root_.StringNet.isTransition_addEdgeStateSum hd hd' h ho hb⟩
  | empty _ _ _ _ _ hS => exact (hS.false (Classical.arbitrary S)).elim

/-- The operators of the cylinder absorb the product cylinders over both decompositions: they
carry the Turaev–Viro space of the first into that of the second and factor through it. -/
theorem comp_cylinderStateSum {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} [Nonempty S]
    {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {Δ' : CellDecomposition σ M' base'} {o : _root_.StringNet.Orientation M}
    {o' : _root_.StringNet.Orientation M'}
    {f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
      _root_.StringNet.stateSpace k C M' o' base'}
    (h : IsCylinderOperator k r Dg Δ o Δ' o' f) :
    f ∘ₗ _root_.StringNet.cylinderStateSum k M o base r = f ∧
      _root_.StringNet.cylinderStateSum k M' o' base' r ∘ₗ f = f := by
  obtain ⟨R, hR⟩ := exists_isTransition r Dg h
  exact ⟨_root_.StringNet.IsTransition.comp_cylinderStateSum k r Dg M o base hR,
    _root_.StringNet.IsTransition.cylinderStateSum_comp k r Dg M o base hR⟩

include Dg in
/-- The operator of no move is idempotent: `A² = A`. -/
theorem isIdempotentElem_cylinder {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} [Nonempty S]
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) :
    IsIdempotentElem (_root_.StringNet.cylinderStateSum k M o base r :
      Module.End k (_root_.StringNet.stateSpace k C M o base)) :=
  (comp_cylinderStateSum r Dg (.product Δ o)).1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On the empty surface the map sends the empty tensor product to the class of the empty
graph. -/
theorem isDualGraphMap_of_isEmpty {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [IsEmpty S] {σ : SurfaceOrientation S}
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {o : _root_.StringNet.Orientation M}
    {π : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ}
    (h : IsDualGraphMap k Δ o r π) (l : E → SimpleClass C) (ψ : FaceColours M o base.1 l) :
    π (vector k ψ) =
      netClass k σ (Finsupp.single (ColouredGraph.empty σ (range Δ.point)ᶜ) 1) := by
  obtain ⟨⟨G, hG⟩, hπ⟩ := h l ψ
  have := (StringNets.isEmpty_cells Δ).2.2.1
  rw [hπ G hG, finprod_of_isEmpty, one_smul, StringNets.eq_of_isEmpty G]

/-- On the empty surface an operator of the cylinder is the identity of the ground field: it
keeps the empty tensor product. -/
theorem isCylinderOperator_of_isEmpty {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [IsEmpty S] {σ : SurfaceOrientation S}
    {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {Δ' : CellDecomposition σ M' base'} {o : _root_.StringNet.Orientation M}
    {o' : _root_.StringNet.Orientation M'}
    {f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
      _root_.StringNet.stateSpace k C M' o' base'}
    (h : IsCylinderOperator k r Dg Δ o Δ' o' f) (l : E → SimpleClass C)
    (ψ : FaceColours M o base.1 l) (l' : E' → SimpleClass C) (ψ' : FaceColours M' o' base'.1 l') :
    f (vector k ψ) = vector k ψ' := by
  induction h with
  | @product _ _ _ _ _ M base Δ o =>
    obtain ⟨-, hV, hE, hF⟩ := StringNets.isEmpty_cells Δ
    obtain rfl : l' = l := Subsingleton.elim _ _
    obtain rfl : ψ' = ψ := Subsingleton.elim _ _
    rw [_root_.StringNet.CylinderSanity.cylinderStateSum_of_isEmpty k M o base.1 base.2 r,
      LinearMap.id_apply]
  | @glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Δ₁ _ _ _ _ _ ih ih' =>
    obtain ⟨-, -, hE, hF⟩ := StringNets.isEmpty_cells Δ₁
    exact (congrArg _ (ih l ψ hE.elim hF.elim)).trans (ih' _ _ l' ψ')
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Δ _ _ d => exact isEmptyElim (Δ.arc d 0)
  | @addVertex _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Δ _ _ d => exact isEmptyElim (Δ.arc d 0)
  | @eraseEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Δ _ _ d => exact isEmptyElim (Δ.arc d 0)
  | @addEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Δ _ _ d => exact isEmptyElim (Δ.arc d 0)
  | empty _ _ _ _ _ _ hf => exact hf l ψ l' ψ'

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- (5.1): followed by the inclusion in the surface, the map of dual graphs sends a labelled
vector to the product of the square roots times the class of the dual graph in the surface. -/
theorem inclusion_comp_dualGraphMap {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t}
    [Finite D] {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}
    {π : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ}
    (h : IsDualGraphMap k Δ o r π) (l : E → SimpleClass C) (ψ : FaceColours M o base.1 l)
    {G : ColouredGraph C σ (range Δ.point)ᶜ}
    (hG : IsDualGraph Δ o (fun e => (l e).out) ψ G) :
    inclusion k σ (subset_univ (range Δ.point)ᶜ) (π (vector k ψ)) =
      (∏ᶠ e : E, r.1 (l e)) •
        netClass k σ (Finsupp.single (G.ofSubset (subset_univ _)) 1) := by
  rw [(h l ψ).2 G hG, map_smul, StringNets.inclusion_netClass]

/-- The operator of the cylinder does not depend on the sequence of moves: between two
decompositions there is exactly one. -/
theorem existsUnique_isCylinderOperator {S : Type s} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (Δ' : CellDecomposition σ M' base') (o : _root_.StringNet.Orientation M)
    (o' : _root_.StringNet.Orientation M') :
    ∃! f, IsCylinderOperator k r Dg Δ o Δ' o' f := by
  have : IsSphericalFusion k C := {}
  obtain ⟨π, B, -, -, -, -, -, -, h⟩ := StringNets.groundSpace_cellDecomposition r Dg Δ o
  exact (h M' o' base' Δ').1

/-- The composition law: from the first decomposition to the second and on to the third is the one
operator from the first to the third. -/
theorem comp_isCylinderOperator {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {M'' : CombinatorialMapB D'' V'' E'' F''} {β : {b : F → D // ∀ f, M.face (b f) = f}}
    {β' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {β'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}} {Δ : CellDecomposition σ M β}
    {Δ' : CellDecomposition σ M' β'} {Δ'' : CellDecomposition σ M'' β''}
    {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}
    {o'' : _root_.StringNet.Orientation M''}
    {f : _root_.StringNet.stateSpace k C M o β →ₗ[k] _root_.StringNet.stateSpace k C M' o' β'}
    {g : _root_.StringNet.stateSpace k C M' o' β' →ₗ[k] _root_.StringNet.stateSpace k C M'' o'' β''}
    (hf : IsCylinderOperator k r Dg Δ o Δ' o' f) (hg : IsCylinderOperator k r Dg Δ' o' Δ'' o'' g) :
    ofPred (IsCylinderOperator k r Dg Δ o Δ'' o'') = {g ∘ₗ f} :=
  subset_antisymm (fun _ he => (existsUnique_isCylinderOperator r Dg Δ Δ'' o o'').unique he
    (hf.glue hg)) (singleton_subset_iff.2 (hf.glue hg))

/-- Lemma 5.2: followed by the normalised maps into the string nets of the surface, an operator
of the cylinder is the normalised map of the first decomposition. -/
theorem normalised_comp_isCylinderOperator {S : Type s} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {Δ' : CellDecomposition σ M' base'} {o : _root_.StringNet.Orientation M}
    {o' : _root_.StringNet.Orientation M'}
    {π : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ}
    {π' : _root_.StringNet.stateSpace k C M' o' base' →ₗ[k] PuncturedNets k C Δ'}
    (hπ : IsDualGraphMap k Δ o r π) (hπ' : IsDualGraphMap k Δ' o' r π')
    {f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
      _root_.StringNet.stateSpace k C M' o' base'}
    (hf : IsCylinderOperator k r Dg Δ o Δ' o' f) :
    normalised Dg π' ∘ₗ f = normalised Dg π := by
  have : IsSphericalFusion k C := {}
  obtain ⟨π₀, B, hπ₀, -, -, -, -, -, h⟩ := StringNets.groundSpace_cellDecomposition r Dg Δ o
  rw [isDualGraphMap_unique r hπ hπ₀]
  exact (h M' o' base' Δ').2 f hf π' hπ'

include Dg in
/-- Lemma 5.4: the map of dual graphs carries the product cylinder `A` to the product of the
operators of all the vertices, in any order. -/
theorem dualGraphMap_comp_cylinder {S : Type s} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {o : _root_.StringNet.Orientation M}
    {π : _root_.StringNet.stateSpace k C M o base →ₗ[k] PuncturedNets k C Δ}
    (hπ : IsDualGraphMap k Δ o r π) {B : V → Module.End k (PuncturedNets k C Δ)}
    (hB : ∀ p, IsPlaquette k (range Δ.point) (Δ.point p) (B p)) (L : List V) (hL : L.Nodup)
    (hmem : ∀ p, p ∈ L) :
    π ∘ₗ _root_.StringNet.cylinderStateSum k M o base r = (L.map B).prod ∘ₗ π := by
  have : IsSphericalFusion k C := {}
  obtain ⟨π₀, B₀, hπ₀, hB₀, -, ⟨-, -, hA, -⟩, -⟩ :=
    StringNets.groundSpace_cellDecomposition r Dg Δ o
  rw [isDualGraphMap_unique r hπ hπ₀,
    show B = B₀ from funext fun p => isPlaquette_unique (hB p) (hB₀ p)]
  exact hA L hL hmem

open StringNets.Octahedron in
/-- `Z(S²) = k`: between any two decompositions of the sphere the operator has rank one. -/
theorem finrank_range_sphere {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition orientation M base}
    {Δ' : CellDecomposition orientation M' base'} {o : _root_.StringNet.Orientation M}
    {o' : _root_.StringNet.Orientation M'}
    {f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
      _root_.StringNet.stateSpace k C M' o' base'}
    (h : IsCylinderOperator k r Dg Δ o Δ' o' f) :
    Module.finrank k (LinearMap.range f) = 1 := by
  have : IsSphericalFusion k C := {}
  have : Nonempty StringNets.Octahedron := ⟨north⟩
  obtain ⟨R, hR⟩ := exists_isTransition r Dg h
  have hf : LinearMap.range f =
      LinearMap.range (_root_.StringNet.cylinderStateSum k M' o' base' r) := by
    refine le_antisymm ?_ fun x hx => ?_
    · rw [← (comp_cylinderStateSum r Dg h).2]
      exact LinearMap.range_comp_le_range _ _
    · obtain ⟨y, -, rfl⟩ := hR.bijOn.surjOn hx
      exact ⟨y, rfl⟩
  obtain ⟨π, B, -, -, hbij, ⟨-, -, -, hfix⟩, hincl, -⟩ :=
    StringNets.groundSpace_cellDecomposition r Dg Δ' o'
  obtain ⟨E, -⟩ := StringNets.exists_netSpace_sphere_equiv (k := k) (C := C)
  rw [hf]
  exact (LinearEquiv.finrank_eq ((Submodule.equivMapOfInjective π hbij.injective _).trans
    ((LinearEquiv.ofEq _ _ hfix.symm).trans ((LinearEquiv.ofBijective _ hincl).trans E)))).trans
      (Module.finrank_self k)

open StringNets.Octahedron CombinatorialMapB in
/-- Example 4.6 of Balsam and Kirillov: on the sphere cut along one loop the operator is the
identity. -/
theorem isCylinderOperator_sphere_id :
    IsCylinderOperator k r Dg loopCells _root_.StringNet.loopSphereOrientation loopCells
      _root_.StringNet.loopSphereOrientation LinearMap.id := by
  have h := IsCylinderOperator.product (k := k) (r := r) (Dg := Dg) loopCells
    _root_.StringNet.loopSphereOrientation
  have e := _root_.StringNet.CylinderSanity.cylinderStateSum_loopSphere k r
  exact e ▸ h

open StringNets.Octahedron CombinatorialMapB in
include r Dg in
/-- On the sphere with one puncture the operator is the identity: a loop round the puncture can be
pulled over the sphere and contracted. -/
theorem isPlaquette_sphere_one (p) :
    IsPlaquette k (range loopCells.point) (loopCells.point p)
      (1 : Module.End k (NetSpace k C orientation (range loopCells.point)ᶜ)) := by
  obtain ⟨B, hB, -⟩ := exists_isPlaquette (k := k) (C := C) (σ := orientation)
    (finite_range loopCells.point) ⟨p, rfl⟩
  obtain ⟨π, hπ⟩ := exists_isDualGraphMap (k := k) (C := C) r loopCells
    _root_.StringNet.loopSphereOrientation
  have h := dualGraphMap_comp_cylinder r Dg hπ (B := fun _ => B)
    (fun q => Subsingleton.elim p q ▸ hB) [p] (List.nodup_singleton p)
    fun q => List.mem_singleton.2 (Subsingleton.elim q p)
  have e : _root_.StringNet.cylinderStateSum k _ _ loopBase r = LinearMap.id :=
    _root_.StringNet.CylinderSanity.cylinderStateSum_loopSphere k r
  rw [e] at h
  convert hB
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (bijective_dualGraphMap r hπ).surjective x
  simpa using LinearMap.congr_fun h y

open StringNets.Octahedron CombinatorialMapB in
/-- One move on the sphere: from one loop to two edges from pole to pole the operator is that of the
cylinder that adds a vertex. -/
theorem isCylinderOperator_sphere_addVertex {o : _root_.StringNet.Orientation bigonSphere}
    {o' : _root_.StringNet.Orientation loopSphere}
    (ho : ∀ x, o'.1 x = o.1 ((![0, 1] : Fin 2 → Fin 4) x))
    (hb : ∀ f, luneBase.1 (bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) (loopBase.1 f))) =
      (![0, 1] : Fin 2 → Fin 4) (loopBase.1 f)) :
    IsCylinderOperator k r Dg loopCells o' luneCells o (_root_.StringNet.addVertexStateSum k
      bigonSphere_isVertexErasure_loopSphere ho hb loopBase.2 r Dg) :=
  .addVertex _ ho hb loopCells_arc

end Maps

open StringNets.Octahedron CombinatorialMapB in
/-- The gauge average: for the graded vector spaces of a finite group `G` and the sphere cut along
two meridians there is a basis, its vectors labelled by an element of `G` and its inverse, in which
the operator sends each vector to the average of all. -/
theorem exists_basis_sphere_vecG {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v}
    [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
    (r : DimRoots k (VecG k ω)) (Dg : GlobalRoots k (VecG k ω))
    {o : _root_.StringNet.Orientation bigonSphere} (ho₀ : o.1 0 = true) (ho₃ : o.1 3 = true)
    {f : Module.End k (_root_.StringNet.stateSpace k (VecG k ω) bigonSphere o luneBase)}
    (h : IsCylinderOperator k r Dg luneCells o luneCells o f) :
    ∃ b : Module.Basis G k (_root_.StringNet.stateSpace k (VecG k ω) bigonSphere o luneBase),
      (∀ g, b g ∈ LinearMap.range (_root_.StringNet.labelIncl k (VecG k ω) bigonSphere o luneBase.1
        ![VecG.simpleClassEquiv k ω g, VecG.simpleClassEquiv k ω g⁻¹])) ∧
      ∀ g, f (b g) = (Nat.card G : k)⁻¹ • ∑ᶠ h, b h := by
  rw [(existsUnique_isCylinderOperator r Dg luneCells luneCells o o).unique h (.product _ _)]
  exact _root_.StringNet.exists_basis_weightedCylinderSum_bigonSphere o ho₀ ho₃ ⟨r.1, r.2.1⟩

open StringNets.Octahedron CombinatorialMapB in
/-- On this decomposition the identity is no operator of the cylinder, unless the group is
trivial. -/
theorem not_isCylinderOperator_id {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v}
    [Group G] [Finite G] [Nontrivial G] {ω : groupCohomology.mulCocycles₃ G kˣ}
    (r : DimRoots k (VecG k ω)) (Dg : GlobalRoots k (VecG k ω))
    {o : _root_.StringNet.Orientation bigonSphere} (ho₀ : o.1 0 = true) (ho₃ : o.1 3 = true) :
    ¬ IsCylinderOperator k r Dg luneCells o luneCells o LinearMap.id := fun h =>
  _root_.StringNet.weightedCylinderSum_bigonSphere_vecG_ne_id ω o ho₀ ho₃ r.1
    (fun i => _root_.StringNet.sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i))
    ((existsUnique_isCylinderOperator r Dg luneCells luneCells o o).unique (.product _ _) h)

open StringNets.Octahedron CombinatorialMapB in
/-- The identity is not the operator of both poles of the sphere for the graded vector spaces of a
group with at least two elements: round one of two punctures the loops are seen. -/
theorem not_forall_isPlaquette_one {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v}
    [Group G] [Finite G] [Nontrivial G] {ω : groupCohomology.mulCocycles₃ G kˣ}
    (r : DimRoots k (VecG k ω)) (Dg : GlobalRoots k (VecG k ω))
    {o : _root_.StringNet.Orientation bigonSphere} (ho₀ : o.1 0 = true) (ho₃ : o.1 3 = true) :
    ¬ ∀ p, IsPlaquette k (range luneCells.point) (luneCells.point p)
      (1 : Module.End k (NetSpace k (VecG k ω) orientation (range luneCells.point)ᶜ)) := by
  intro h
  obtain ⟨π, hπ⟩ := exists_isDualGraphMap (k := k) (C := VecG k ω) r luneCells o
  have e := dualGraphMap_comp_cylinder r Dg hπ (B := fun _ => 1) h (List.finRange 2)
    (List.nodup_finRange 2) List.mem_finRange
  refine not_isCylinderOperator_id r Dg ho₀ ho₃ ?_
  convert IsCylinderOperator.product (k := k) (r := r) (Dg := Dg) luneCells o
  refine LinearMap.ext fun x => (bijective_dualGraphMap r hπ).injective ?_
  simpa using (LinearMap.congr_fun e x).symm

end BordismPresentation.StringNet.OperatorsSanity
