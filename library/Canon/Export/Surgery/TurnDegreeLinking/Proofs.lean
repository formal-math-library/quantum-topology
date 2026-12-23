import Canon.Export.Surgery.TurnDegreeLinking.Statements
import Canon.Bridge.Proofs.Export.Surgery.CycleLinking
import Canon.Bridge.Proofs.Export.Surgery.TurnDegree
import Canon.Bridge.Proofs.Manifold.SingularChain

/-!
# Proof that the degree of a turn is minus a total linking number
-/

open scoped Manifold
open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Export

/-- A sum of morphisms of modules is applied term by term. -/
private theorem hom_sum_apply {M N : ModuleCat.{0} ℤ} {k : ℕ} (g : Fin k → (M ⟶ N)) (z : M) :
    (∑ i, g i).hom z = ∑ i, (g i).hom z := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- The boundary of the complex of finitely supported functions on singular simplices is the
alternating sum of the faces. -/
private theorem hom_d_two_one (X : Type) [TopologicalSpace X]
    (z : AlgebraicTopology.singularChain X 2) :
    (((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d 2 1).hom z =
      singularChainBoundary X 2 z := by
  have key : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d 2 1 =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom
        (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).δ i)) :=
    AlternatingFaceMapComplex.obj_d_eq _ 1
  rw [key]
  simp only [singularChainBoundary, LinearMap.sum_apply]
  exact hom_sum_apply (M := ModuleCat.of ℤ (AlgebraicTopology.singularChain X 2))
    (N := ModuleCat.of ℤ (AlgebraicTopology.singularChain X 1))
    (fun i => (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom
      (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.obj (TopCat.of X)).δ i))) z

/-- The prism along a composite is the image of the prism. -/
private theorem prismOperator_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (H : C(unitInterval × X, Y)) (k : ℕ)
    (c : AlgebraicTopology.singularChain X k) :
    prismOperator (f.comp H) k c = singularChainPush (k + 1) f (prismOperator H k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single σ a =>
    simp only [prismOperator_single, map_smul, map_sum, singularChainPush_single,
      singularSimplexMap_eq_ofMap, prismSimplex, SingularSimplex.toMap_ofMap,
      ContinuousMap.comp_assoc]

/-- A chain of the image of a chain under the inclusion of `E` avoids a set when the chain does. -/
private theorem mem_singularChainsIn_of_image {E A : Set (EuclideanSpace ℝ (Fin 3))}
    {c : AlgebraicTopology.singularChain ↥E 1}
    (h : Canon.pushChain (Canon.subtypeInclusion E) 1 (otherChainEquiv ↥E 1 c) ∈
      Canon.chainsWithin A 1) :
    c ∈ singularChainsIn ↥E ((↑) ⁻¹' A) 1 := by
  have := Canon.chainRestriction_mem_preimage (U := E) h
  rw [Canon.chainRestriction_pushChain] at this
  exact (otherChainEquiv_mem_chainsWithin_iff c).1 this

section

variable {n : ℕ} (C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (j : Fin n)
  {y : AlgebraicTopology.singularChain (EuclideanSpace ℝ (Fin 3)) 1}
  {y' : Canon.singularChains ↥C.toPeriodOne.complement 1}

/-- The linking numbers of a cycle of the complement with a component are the value of the
linking cocycle of that component. -/
private theorem isCycleLinkingNumber_iff
    (hy : otherChainEquiv (EuclideanSpace ℝ (Fin 3)) 1 y =
      Canon.pushChain (Canon.subtypeInclusion C.toPeriodOne.complement) 1 y')
    (hy0 : Canon.singularBoundary _ 0 y' = 0) (m : ℤ) :
    IsCycleLinkingNumber (C.component j) y m ↔ m = Canon.evalChain
      (C.toPeriodOne.linkingCocycle j) (Canon.pushChain C.toPeriodOne.complementMap 1 y') := by
  constructor
  · rintro ⟨P, l, Z, hP, h1, hl, hZ, hb⟩
    refine CycleLinking.eq_evalChain C j hP h1 hy0
      ((otherChainEquiv_mem_chainsWithin_iff Z).2 hZ) ?_
    obtain rfl : l = SingularSimplex.ofMap (CycleLinking.secondLoop P) :=
      SingularSimplex.ext_toMap fun s => by rw [SingularSimplex.toMap_ofMap]; exact hl s
    rw [← otherChainEquiv_boundary, hb, map_sub, hy, otherChainEquiv_single_ofMap]
  · rintro rfl
    obtain ⟨P, hP, h1⟩ := CycleLinking.exists_link_linkingNumber_eq_one C j
    obtain ⟨T, hT, hb⟩ := CycleLinking.exists_boundary_eq C j hP h1 hy0
    refine ⟨P, SingularSimplex.ofMap (CycleLinking.secondLoop P),
      (otherChainEquiv _ 2).symm T, hP, h1,
      fun s => congrFun (congrArg DFunLike.coe (SingularSimplex.toMap_ofMap _)) s,
      (otherChainEquiv_symm_mem_iff T).2 hT, (otherChainEquiv _ 1).injective ?_⟩
    rw [otherChainEquiv_boundary, AddEquiv.apply_symm_apply, hb, map_sub, hy,
      otherChainEquiv_single_ofMap]

end

section

variable {E A : Set (EuclideanSpace ℝ (Fin 3))}
  {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The cylinder with the time first, in the cylinder with the time last. -/
private def cylinderMap (E : Set (EuclideanSpace ℝ (Fin 3))) : C(unitInterval × ↥E, ↥E × ℝ) :=
  ⟨fun q => (q.2, (q.1 : ℝ)), by fun_prop⟩

/-- The degree of the turn is the degree read on the straight prism. -/
private theorem isTurnDegree_iff {C : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsTurn E C v w ρ)
    (h : Canon.FieldDegree.IsTurn E A v w ρ)
    {S : AlgebraicTopology.singularChain ↥E 2}
    (hS : singularChainBoundary ↥E 2 S ∈ singularChainsIn ↥E ((↑) ⁻¹' Aᶜ) 1) (d : ℤ) :
    IsTurnDegree hT S d ↔ d = h.degree (otherChainEquiv ↥E 2 S) := by
  set S' := otherChainEquiv ↥E 2 S
  set P := otherChainEquiv (↥E × ℝ) 3 (prismOperator (cylinderMap E) 2 S)
  have hS' : Canon.IsCycleAway ((↑) ⁻¹' A : Set ↥E) S' := by
    rw [Canon.isCycleAway_succ, ← otherChainEquiv_boundary, otherChainEquiv_mem_chainsWithin_iff]
    exact hS
  have hP : TurnDegree.IsCylinder A S' P := by
    rw [TurnDegree.IsCylinder, ← otherChainEquiv_boundary,
      singularChainBoundary_prismOperator_succ (cylinderMap E) 1 S, map_sub, map_sub]
    have e : ∀ t : unitInterval,
        otherChainEquiv (↥E × ℝ) 2 (singularChainPush 2 (homotopySlice (cylinderMap E) t) S) =
          Canon.pushChain (TurnDegree.slice E t) 2 S' :=
      fun t => otherChainEquiv_mapDomain _ S
    rw [e, e, Set.Icc.coe_one, Set.Icc.coe_zero, sub_sub_cancel_left]
    exact neg_mem ((otherChainEquiv_mem_chainsWithin_iff _).2
      (prismOperator_mem_singularChainsIn (cylinderMap E) 1
        (T := TurnDegree.offZeros E A) (fun x hx t => ⟨hx, Set.mem_univ _⟩) hS))
  have hτ : otherChainEquiv (EuclideanSpace ℝ (Fin 3)) 3
      (Finsupp.single positiveTetrahedron d) = d • Canon.FieldDegree.tetrahedron :=
    otherChainEquiv_single_ofMap _ d
  have hpush : otherChainEquiv (EuclideanSpace ℝ (Fin 3)) 3
      (prismOperator (h.map.comp (cylinderMap E)) 2 S) = Canon.pushChain h.map 3 P := by
    rw [prismOperator_comp]
    exact otherChainEquiv_mapDomain h.map _
  rw [← TurnDegree.isNullAway_iff h hS' hP d]
  constructor
  · rintro ⟨q, u, hu, hq⟩
    rw [show hT.homotopy = h.map.comp (cylinderMap E) from ContinuousMap.ext fun _ => rfl] at hq
    refine ⟨otherChainEquiv _ 4 q, ?_⟩
    rw [← otherChainEquiv_boundary, hq, map_sub, map_sub, hτ, hpush, sub_sub_cancel]
    exact (otherChainEquiv_mem_chainsWithin_iff u).2 hu
  · rintro ⟨a, ha⟩
    rw [IsTurnDegree, IsHomotopyDegree,
      show hT.homotopy = h.map.comp (cylinderMap E) from ContinuousMap.ext fun _ => rfl]
    refine ⟨(otherChainEquiv _ 4).symm a,
      (otherChainEquiv _ 3).symm (Canon.pushChain h.map 3 P -
        d • Canon.FieldDegree.tetrahedron - Canon.singularBoundary _ 3 a),
      (otherChainEquiv_symm_mem_iff _).2 ha, (otherChainEquiv _ 3).injective ?_⟩
    rw [otherChainEquiv_boundary, AddEquiv.apply_symm_apply, map_sub, map_sub, hτ, hpush,
      AddEquiv.apply_symm_apply, sub_sub_cancel]

end

/-- The degree of a turn is minus the sum of the linking numbers, and these exist.

Route: the degree on the straight prism is `Canon.FieldDegree.IsTurn.degree`, as every cylinder
over the chain gives it (`Export.TurnDegree.isNullAway_iff`); the linking numbers are the values
of the linking cocycles, by `Export.CycleLinking.eq_evalChain`; and the equality of the two is
`Canon.FieldDegree.IsTurn.degree_eq_neg_sum_linkingCocycle`, proved there on normal discs of the
components. -/
theorem turnDegree_eq_neg_sum_linking_proved {n : ℕ}
    (C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (E : Set (EuclideanSpace ℝ (Fin 3))) (hE : IsOpen E) (hCE : C.carrier ⊆ E)
    (v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (hturn : IsTurn E C.carrier v w ρ)
    (hw : ∀ x ∈ C.carrier, w x = 0)
    (hnd : ∀ (j : Fin n) (t : ℝ),
      ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivAt w D (C j t) ∧
        ∀ a b : EuclideanSpace ℝ (Fin 3),
          0 < (Matrix.of ![(deriv (C j) t).ofLp, a.ofLp, b.ofLp]).det →
            0 < (Matrix.of ![(v (C j t)).ofLp, (D a).ofLp, (D b).ofLp]).det)
    (S : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌ →₀ ℤ)
    (y : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋1⦌ →₀ ℤ)
    (hy : y = Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(E, EuclideanSpace ℝ (Fin 3))))).app (op ⦋1⦌))
      ((((TopCat.singularChainComplexOver ℤ).obj (TopCat.of E)).d 2 1).hom S))
    (hyC : ∀ σ ∈ y.support,
      Set.range (TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 3))) (op ⦋1⦌) σ) ⊆
        (C.carrier)ᶜ) :
    (∀ j, ∃ m : ℤ, IsCycleLinkingNumber (C.component j) y m) ∧
      ∀ m : Fin n → ℤ, (∀ j, IsCycleLinkingNumber (C.component j) y (m j)) →
        ∀ d : ℤ, IsTurnDegree hturn S d ↔ d = -∑ j, m j := by
  have hA : C.toPeriodOne.image = C.carrier := C.image_toPeriodOne
  have h : Canon.FieldDegree.IsTurn E C.toPeriodOne.image v w ρ := by
    rw [hA]
    exact ⟨hturn.continuousOn_field, hturn.continuousOn_target, hturn.continuousOn_weight,
      hturn.field_ne_zero, hturn.linearIndependent, hturn.weight_eq_one⟩
  have hy1 : otherChainEquiv (EuclideanSpace ℝ (Fin 3)) 1 y = Canon.pushChain
      (Canon.subtypeInclusion E) 1 (Canon.singularBoundary ↥E 1 (otherChainEquiv ↥E 2 S)) := by
    rw [hy, ← otherChainEquiv_boundary]
    exact (otherChainEquiv_mapDomain (Canon.subtypeInclusion E) _).trans
      (congrArg (fun z => Canon.pushChain (Canon.subtypeInclusion E) 1 (otherChainEquiv ↥E 1 z))
        (hom_d_two_one ↥E S))
  have hmem : otherChainEquiv (EuclideanSpace ℝ (Fin 3)) 1 y ∈
      Canon.chainsWithin C.toPeriodOne.complement 1 := by
    refine (otherChainEquiv_mem_chainsWithin_iff y).2 ((mem_singularChainsIn_iff y).2
      fun σ hσ t => ?_)
    show SingularSimplex.toMap σ t ∉ C.toPeriodOne.image
    rw [hA]
    exact hyC σ hσ ⟨t, rfl⟩
  obtain ⟨y', hy'⟩ := Canon.exists_pushChain_eq hmem
  have hy0 := TurnDegree.boundary_cycle (hy'.trans hy1)
  have hlink := fun j => isCycleLinkingNumber_iff C j hy'.symm hy0
  have hS : singularChainBoundary ↥E 2 S ∈
      singularChainsIn ↥E ((↑) ⁻¹' C.toPeriodOne.imageᶜ) 1 :=
    mem_singularChainsIn_of_image (by
      rw [otherChainEquiv_boundary, ← hy1]
      exact hmem)
  refine ⟨fun j => ⟨_, (hlink j _).2 rfl⟩, fun m hm d => ?_⟩
  rw [isTurnDegree_iff hturn h hS, TurnDegree.degree_eq_neg_sum h hE hCE
    (fun j t => hw _ (Set.mem_iUnion.2 ⟨j, t, rfl⟩)) hnd _ (hy'.trans hy1)]
  simp only [fun j => (hlink j _).1 (hm j)]

end Export

end
