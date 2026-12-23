/-
The factorization homology of surfaces with coefficients in a commutative monoid.
-/
import Canon.FactorizationHomology.Models.ComponentsProductKan
import Canon.FactorizationHomology.Models.OperadicTypes
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Canon.Lemmas.FactorizationHomology.SurfaceDisksOver
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.InfinityCat.OperadicNerveKanTypes

/-!
# A commutative monoid as a disk algebra on surfaces

A commutative monoid `A` is a disk algebra with values in sets with the cartesian product: a
disjoint union `D` of `k` planes goes to `A^k`, and an embedding of disks adds the labels of
the planes that land in the same plane.  Its factorization homology sends a surface `M` to the
finitely supported functions to `A` on the components of the points of `M` covered by planes,
one copy of `A` for each component.

The universal property is proved by moving labelled points: a compatible family on the disks
over `M` gives a function of the finite configurations of labelled points covered by planes,
which does not change when a point moves inside its component.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.ofMonoid s A`: the map `M ↦ (π₀ M →₀ A)` on surfaces.
* `FactorizationHomology.isDiskAlgebra_ofMonoid`: its restriction to disks is a disk algebra.
* `FactorizationHomology.isLeftKanExtendedFromDisk2_ofMonoid`: it is a left Kan extension from
  disks.
* `FactorizationHomology.isSurfaceFactorizationHomology_ofMonoid`: it is the factorization
  homology of this algebra.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Topology

namespace FactorizationHomology

variable {s : Bool}

/-- The underlying map of a morphism of surfaces depends continuously on the morphism. -/
theorem Surface.continuous_toContinuousMap_hom (M N : Surface.{0} s) :
    Continuous (Surface.Hom.toContinuousMap : (M ⟶ N) → C(M, N)) :=
  match s, M, N with
  | true, M, N => Surface.FramedEmbedding.continuous_toContinuousMap M N
  | false, _, _ => continuous_subtype_val

/-- The functor of components of the points covered by planes is constant along paths of
morphisms. -/
theorem Surface.planeComponents_map_eq_of_path ⦃M N : Surface.{0} s⦄
    (γ : C(stdSimplex ℝ (Fin 2), M ⟶ N)) (t t' : stdSimplex ℝ (Fin 2)) :
    (Surface.planeComponents s).map (γ t) = (Surface.planeComponents s).map (γ t') := by
  refine ConcreteCategory.hom_ext _ _ fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h : Continuous fun t =>
      (ConnectedComponents.mk (Surface.planePointsMap (γ t) x) :
        ConnectedComponents N.planePoints) :=
    ConnectedComponents.continuous_coe.comp (((continuous_eval_const x.1).comp
      ((Surface.continuous_toContinuousMap_hom M N).comp γ.continuous)).subtype_mk _)
  exact (isPreconnected_range h).subsingleton ⟨t, rfl⟩ ⟨t', rfl⟩

variable (s) in
/-- The functor of components on families of surfaces is constant on edges. -/
theorem isConstantOnEdges_planeComponents :
    CoherentNerve.IsConstantOnEdges
      (OperadicNerve.Fam.typeFunctor (U := Surface.forget.{0} s)
        (hC := Surface.continuous_comp.{0} s) (Surface.planeComponents s)) :=
  OperadicNerve.Fam.isConstantOnEdges_typeFunctor _ Surface.planeComponents_map_eq_of_path

variable (s) in
/-- The map from the surfaces to sets with the cartesian product of a commutative monoid `A`:
a family `(M_i)` goes to the family of the sets of finitely supported functions to `A` on the
components of the points of `M_i` covered by planes. -/
noncomputable def Mfld2Op.ofMonoid (A : Type) [AddCommMonoid A] :
    (Mfld2Op.{0} s).1 ⟶ nerve TypeProd :=
  OperadicNerve.toNerve (isConstantOnEdges_planeComponents s) ≫ nerveMap (TypeProd.free A)

variable (A : Type) [AddCommMonoid A]

/-- The map of a commutative monoid lies over the nerve of pointed finite sets. -/
theorem Mfld2Op.ofMonoid_comp_proj :
    Mfld2Op.ofMonoid s A ≫ TypeProd.proj = (Mfld2Op.{0} s).2 :=
  rfl

/-- The value of the map of a commutative monoid at a surface. -/
theorem Mfld2Op.ofMonoid_app_pt (M : Surface.{0} s) :
    (Mfld2Op.ofMonoid s A).app _ (Mfld2Op.pt M) =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M.planePoints →₀ A)) :=
  (congrArg (fun x => (nerveMap (TypeProd.free A)).app (op ⦋0⦌) x)
    (OperadicNerve.toNerve_app_vertex (isConstantOnEdges_planeComponents s) _)).trans
      (ComposableArrows.ext₀ rfl)

/-- The value of the map of a commutative monoid at a morphism of surfaces: the pushforward,
which adds the labels of the components that land in the same component. -/
theorem Mfld2Op.ofMonoid_app_edge {N N' : Surface.{0} s} (g : N ⟶ N') :
    (Mfld2Op.ofMonoid s A).app _
        ((OperadicNerve.ofNerveUnderlying (U := Surface.forget.{0} s)
          (hC := Surface.continuous_comp.{0} s) fun _ _ f => Surface.Hom.injective f).app
            (op ⦋1⦌) (ComposableArrows.mk₁ g)).1 =
      (underlying TypeProd.proj).ι.app _ (TypeProd.underlyingIso.hom.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Surface.planeComponents s ⋙ finsuppFunctor A).map g))) := by
  have h1 := OperadicNerve.ofNerveUnderlying_app_mk₁ (U := Surface.forget.{0} s)
    (hC := Surface.continuous_comp.{0} s) (fun _ _ f => Surface.Hom.injective f) g
  refine (congrArg ((Mfld2Op.ofMonoid s A).app (op ⦋1⦌)) h1).trans ?_
  refine (congrArg ((nerveMap (TypeProd.free A)).app (op ⦋1⦌))
    (OperadicNerve.toNerve_app_edge (isConstantOnEdges_planeComponents s) _)).trans ?_
  refine (nerveMap_app_mk₁ _ _).trans ?_
  refine Eq.trans ?_ (nerveMap_app_mk₁ TypeProd.single _).symm
  refine congrArg ComposableArrows.mk₁ ((congrArg (TypeProd.free A).map
    (?_ : _ = TypeFam.single.map ((Surface.planeComponents s).map g))).trans
      (TypeProd.free_map_single_map A _))
  refine TypeFam.hom_ext ?_ ?_ <;> rfl

/-- The restriction to disks of the map of a commutative monoid is a disk algebra: a disjoint
union of disks goes to the product of the values at the members. -/
theorem isDiskAlgebra_ofMonoid (b : Bool) :
    IsDiskAlgebra s b TypeProd.proj ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) := by
  refine ⟨TypeProd.isSymmetricMonoidal_proj, ?_, fun e he => ?_⟩
  · rw [Category.assoc, Mfld2Op.ofMonoid_comp_proj]
  · exact (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
      (OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor (Surface.planeComponents s)
        (isConstantOnEdges_planeComponents s) (Surface.IsDiskUnion b)
        (Surface.exists_empty s b) Surface.exists_sum_of_isDiskUnion
        (fun _ _ _ _ hS => Surface.bijective_planeComponents_of_isDisjointUnion hS) e he)

section Desc

variable {b : Bool} {M : Surface.{0} s} {T : Type} {A}
  (γ : ∀ D : Surface.{0} s, D.IsDiskUnion b → (D ⟶ M) →
    (ConnectedComponents D.planePoints →₀ A) → T)

/-- The components of the pushforward of labelled points are the pushforward of their
components. -/
theorem mapDomain_planeComponents_map_mk {D' D : Surface.{0} s} (j : D' ⟶ D)
    (ν : D'.planePoints →₀ A) :
    Finsupp.mapDomain ((Surface.planeComponents s).map j)
        (Finsupp.mapDomain (ConnectedComponents.mk : D'.planePoints → _) ν) =
      Finsupp.mapDomain (ConnectedComponents.mk : D.planePoints → _)
        (Finsupp.mapDomain (Surface.planePointsMap j) ν) := by
  have h1 : ((Surface.planeComponents s).map j ∘ ConnectedComponents.mk :
      D'.planePoints → ConnectedComponents D.planePoints) =
        ConnectedComponents.mk ∘ Surface.planePointsMap j := rfl
  exact Finsupp.mapDomain_comp.symm.trans
    ((congrArg (fun f => Finsupp.mapDomain f ν) h1).trans Finsupp.mapDomain_comp)

variable
  (hγ : ∀ (D' D : Surface.{0} s) (j : D' ⟶ D) (φ : D ⟶ M) (hD' : D'.IsDiskUnion b)
    (hD : D.IsDiskUnion b) (c : ConnectedComponents D'.planePoints →₀ A),
    γ D' hD' (j ≫ φ) c = γ D hD φ (Finsupp.mapDomain ((Surface.planeComponents s).map j) c))

include hγ in
/-- For a compatible family on the disks over a surface, the value at a labelled configuration
of points of a disk only depends on the image of the configuration in the surface. -/
theorem planeDesc_mapDomain_mk_eq {D : Surface.{0} s} (hD : D.IsDiskUnion b) (φ : D ⟶ M)
    (ν : D.planePoints →₀ A) {D₁ : Surface.{0} s} (hD₁ : D₁.IsDiskUnion b) (κ : D₁ ⟶ M)
    (μ : D₁.planePoints →₀ A)
    (h : Finsupp.mapDomain (Surface.planePointsMap φ) ν =
      Finsupp.mapDomain (Surface.planePointsMap κ) μ) :
    γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν) =
      γ D₁ hD₁ κ (Finsupp.mapDomain ConnectedComponents.mk μ) := by
  classical
  have hφ := (Surface.isOpenEmbedding_planePointsMap φ).injective
  have hsupp : (ν.support : Set D.planePoints) ⊆
      Surface.planePointsMap φ ⁻¹' Set.range (Surface.planePointsMap κ) := by
    intro x hx
    have h1 : Finsupp.mapDomain (Surface.planePointsMap φ) ν (Surface.planePointsMap φ x) = ν x :=
      Finsupp.mapDomain_apply hφ ν x
    have h2 : Surface.planePointsMap φ x ∈
        (Finsupp.mapDomain (Surface.planePointsMap κ) μ).support := by
      rw [← h, Finsupp.mem_support_iff, h1]
      exact Finsupp.mem_support_iff.1 hx
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h2)
    exact ⟨y, hy⟩
  obtain ⟨D₂, r, hD₂, hP₂, hrO, hrP⟩ := Surface.exists_isDiskUnion_range_subset b
    ((Surface.isOpenEmbedding_planePointsMap κ).isOpen_range.preimage
      (Surface.planePointsMap φ).continuous) ν.support hsupp
  obtain ⟨j', hj'⟩ := Surface.exists_comp_eq_of_range_subset κ (r ≫ φ) (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hrO ⟨⟨x, hP₂ x⟩, rfl⟩
    refine ⟨y.1, (congrArg Subtype.val hy).trans ?_⟩
    rw [Surface.Hom.toContinuousMap_comp]
    rfl)
  have hrP' : (ν.support : Set D.planePoints) ⊆ Set.range (Surface.planePointsMap r) := by
    intro x hx
    obtain ⟨ψ, z, hz⟩ := hrP x hx
    exact ⟨Surface.planePointsMap ψ z, (Surface.planePointsMap_comp ψ r z).symm.trans hz⟩
  let ν₂ : D₂.planePoints →₀ A := Finsupp.comapDomain (Surface.planePointsMap r) ν
    (Surface.isOpenEmbedding_planePointsMap r).injective.injOn
  have hν₂ : Finsupp.mapDomain (Surface.planePointsMap r) ν₂ = ν :=
    Finsupp.mapDomain_comapDomain _ (Surface.isOpenEmbedding_planePointsMap r).injective ν hrP'
  have hμ : Finsupp.mapDomain (Surface.planePointsMap j') ν₂ = μ := by
    apply Finsupp.mapDomain_injective (Surface.isOpenEmbedding_planePointsMap κ).injective
    rw [← h, ← hν₂, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    refine congrArg (fun f => Finsupp.mapDomain f ν₂) (funext fun x => ?_)
    change Surface.planePointsMap κ (Surface.planePointsMap j' x) =
      Surface.planePointsMap φ (Surface.planePointsMap r x)
    rw [← Surface.planePointsMap_comp j' κ, ← Surface.planePointsMap_comp r φ, hj']
  calc γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν)
      = γ D hD φ (Finsupp.mapDomain ((Surface.planeComponents s).map r)
          (Finsupp.mapDomain ConnectedComponents.mk ν₂)) :=
        congrArg (γ D hD φ) ((congrArg (Finsupp.mapDomain ConnectedComponents.mk) hν₂.symm).trans
          (mapDomain_planeComponents_map_mk r ν₂).symm)
    _ = γ D₂ hD₂ (r ≫ φ) (Finsupp.mapDomain ConnectedComponents.mk ν₂) :=
        (hγ D₂ D r φ hD₂ hD _).symm
    _ = γ D₂ hD₂ (j' ≫ κ) (Finsupp.mapDomain ConnectedComponents.mk ν₂) := by rw [hj']
    _ = γ D₁ hD₁ κ (Finsupp.mapDomain ((Surface.planeComponents s).map j')
          (Finsupp.mapDomain ConnectedComponents.mk ν₂)) := hγ D₂ D₁ j' κ hD₂ hD₁ _
    _ = γ D₁ hD₁ κ (Finsupp.mapDomain ConnectedComponents.mk μ) :=
        congrArg (γ D₁ hD₁ κ) ((mapDomain_planeComponents_map_mk j' ν₂).trans
          (congrArg (Finsupp.mapDomain ConnectedComponents.mk) hμ))

include hγ in
/-- A compatible family on the disks over a surface gives a function of the labelled
configurations of its points covered by planes. -/
theorem exists_planeDesc :
    ∃ Λ : (M.planePoints →₀ A) → T, ∀ (D : Surface.{0} s) (hD : D.IsDiskUnion b) (φ : D ⟶ M)
      (ν : D.planePoints →₀ A),
      γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν) =
        Λ (Finsupp.mapDomain (Surface.planePointsMap φ) ν) := by
  have key : ∀ ω : M.planePoints →₀ A, ∃ (D : Surface.{0} s) (_ : D.IsDiskUnion b) (κ : D ⟶ M)
      (μ : D.planePoints →₀ A), Finsupp.mapDomain (Surface.planePointsMap κ) μ = ω := by
    intro ω
    obtain ⟨D, κ, hD, -, -, hP⟩ := Surface.exists_isDiskUnion_range_subset b isOpen_univ ω.support
      (Set.subset_univ _)
    refine ⟨D, hD, κ, Finsupp.comapDomain _ ω
      (Surface.isOpenEmbedding_planePointsMap κ).injective.injOn,
      Finsupp.mapDomain_comapDomain _ (Surface.isOpenEmbedding_planePointsMap κ).injective ω ?_⟩
    intro x hx
    obtain ⟨ψ, y, hy⟩ := hP x hx
    exact ⟨Surface.planePointsMap ψ y, (Surface.planePointsMap_comp ψ κ y).symm.trans hy⟩
  choose D₀ hD₀ κ₀ μ₀ heq using key
  exact ⟨fun ω => γ (D₀ ω) (hD₀ ω) (κ₀ ω) (Finsupp.mapDomain ConnectedComponents.mk (μ₀ ω)),
    fun D hD φ ν => planeDesc_mapDomain_mk_eq γ hγ hD φ ν (hD₀ _) (κ₀ _) (μ₀ _) (heq _).symm⟩

/-- The function on labelled configurations does not change when one point moves inside its
component. -/
theorem planeDesc_add_single_eq (Λ : (M.planePoints →₀ A) → T)
    (hΛ : ∀ (D : Surface.{0} s) (hD : D.IsDiskUnion b) (φ : D ⟶ M) (ν : D.planePoints →₀ A),
      γ D hD φ (Finsupp.mapDomain ConnectedComponents.mk ν) =
        Λ (Finsupp.mapDomain (Surface.planePointsMap φ) ν))
    (u : M.planePoints →₀ A) (a : A) {x y : M.planePoints}
    (hxy : (ConnectedComponents.mk x : ConnectedComponents M.planePoints) =
      ConnectedComponents.mk y) :
    Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
  classical
  have hloc : ∀ x : M.planePoints, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ a : A,
      Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
    intro x
    obtain ⟨D, κ, hD, -, -, hP⟩ := Surface.exists_isDiskUnion_range_subset b isOpen_univ
      (insert x u.support) (Set.subset_univ _)
    obtain ⟨ψ, hψ⟩ := hP x (Finset.mem_insert_self _ _)
    refine ⟨_, (Surface.isOpenEmbedding_planePointsMap (ψ ≫ κ)).isOpen_range.mem_nhds hψ,
      fun y hy a => ?_⟩
    obtain ⟨x', hx'⟩ := hψ
    obtain ⟨y', hy'⟩ := hy
    have hκ := (Surface.isOpenEmbedding_planePointsMap κ).injective
    have hsupp : (u.support : Set M.planePoints) ⊆ Set.range (Surface.planePointsMap κ) := by
      intro z hz
      obtain ⟨ψ', z', hz'⟩ := hP z (Finset.mem_insert_of_mem hz)
      exact ⟨Surface.planePointsMap ψ' z', (Surface.planePointsMap_comp ψ' κ z').symm.trans hz'⟩
    have e1 : ∀ (z : M.planePoints) (z' : (Surface.plane.{0} s).planePoints),
        Surface.planePointsMap (ψ ≫ κ) z' = z → Λ (u + Finsupp.single z a) =
          γ D hD κ (Finsupp.mapDomain ConnectedComponents.mk
            (Finsupp.comapDomain _ u hκ.injOn) +
              Finsupp.single (ConnectedComponents.mk (Surface.planePointsMap ψ z')) a) := by
      intro z z' hz
      have h1 : Finsupp.mapDomain (Surface.planePointsMap κ) (Finsupp.comapDomain _ u hκ.injOn +
          Finsupp.single (Surface.planePointsMap ψ z') a) = u + Finsupp.single z a := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
          Finsupp.mapDomain_comapDomain _ hκ u hsupp, ← Surface.planePointsMap_comp, hz]
      have h2 : Finsupp.mapDomain (ConnectedComponents.mk : D.planePoints → _)
          (Finsupp.comapDomain _ u hκ.injOn +
            Finsupp.single (Surface.planePointsMap ψ z') a) =
          Finsupp.mapDomain ConnectedComponents.mk (Finsupp.comapDomain _ u hκ.injOn) +
            Finsupp.single (ConnectedComponents.mk (Surface.planePointsMap ψ z')) a := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      exact (congrArg Λ h1).symm.trans ((hΛ D hD κ _).symm.trans (congrArg (γ D hD κ) h2))
    rw [e1 x x' hx', e1 y y' hy', Surface.planeComponents_mk_eq_of_mem_range ψ
      (x := Surface.planePointsMap ψ x') (y := Surface.planePointsMap ψ y') ⟨x', rfl⟩ ⟨y', rfl⟩]
  have hy : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.1 hxy.symm
  exact (isPreconnected_connectedComponent (x := x)).induction₂'
    (fun p q => ∀ a : A, Λ (u + Finsupp.single p a) = Λ (u + Finsupp.single q a))
    (fun p _ => by
      obtain ⟨N, hN, hNq⟩ := hloc p
      exact Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hN) fun q hq =>
        ⟨fun a => hNq q hq a, fun a => (hNq q hq a).symm⟩)
    (fun p q r _ _ _ h1 h2 a => (h1 a).trans (h2 a)) mem_connectedComponent hy a

include hγ in
/-- The finitely supported functions on the components of the points covered by planes have
the universal property of a colimit over the disks over the surface. -/
theorem existsUnique_planeDesc :
    ∃! f : (ConnectedComponents M.planePoints →₀ A) → T, ∀ (D : Surface.{0} s)
      (hD : D.IsDiskUnion b) (φ : D ⟶ M) (c : ConnectedComponents D.planePoints →₀ A),
      f (Finsupp.mapDomain ((Surface.planeComponents s).map φ) c) = γ D hD φ c := by
  obtain ⟨Λ, hΛ⟩ := exists_planeDesc γ hγ
  have hsurj : ∀ N : Surface.{0} s, Function.Surjective
      (ConnectedComponents.mk : N.planePoints → ConnectedComponents N.planePoints) :=
    fun N => ConnectedComponents.surjective_coe
  have hσ : ∀ (N : Surface.{0} s) (c : ConnectedComponents N.planePoints →₀ A),
      Finsupp.mapDomain (ConnectedComponents.mk : N.planePoints → _)
        (Finsupp.mapDomain (Function.surjInv (hsurj N)) c) = c := by
    intro N c
    have h1 : (ConnectedComponents.mk : N.planePoints → _) ∘ Function.surjInv (hsurj N) = id :=
      funext fun c => Function.surjInv_eq (hsurj N) c
    exact Finsupp.mapDomain_comp.symm.trans
      ((congrArg (fun f => Finsupp.mapDomain f c) h1).trans Finsupp.mapDomain_id)
  have hker : ∀ ω ω' : M.planePoints →₀ A,
      Finsupp.mapDomain (ConnectedComponents.mk : M.planePoints → _) ω =
        Finsupp.mapDomain ConnectedComponents.mk ω' → Λ ω = Λ ω' := fun ω ω' h =>
    finsupp_apply_eq_of_mapDomain_eq ConnectedComponents.mk (hsurj M) Λ
      (fun u a p q hpq => planeDesc_add_single_eq γ Λ hΛ u a hpq) h
  refine ⟨fun x => Λ (Finsupp.mapDomain (Function.surjInv (hsurj M)) x), fun D hD φ c => ?_,
    fun f hf => ?_⟩
  · have h1 : γ D hD φ c = Λ (Finsupp.mapDomain (Surface.planePointsMap φ)
        (Finsupp.mapDomain (Function.surjInv (hsurj D)) c)) :=
      (congrArg (γ D hD φ) (hσ D c).symm).trans (hΛ D hD φ _)
    rw [h1]
    refine hker _ _ ((hσ M _).trans ?_)
    exact (congrArg (Finsupp.mapDomain ((Surface.planeComponents s).map φ)) (hσ D c).symm).trans
      (mapDomain_planeComponents_map_mk φ _)
  · funext x
    obtain ⟨D, κ, hD, -, -, hP⟩ := Surface.exists_isDiskUnion_range_subset b isOpen_univ
      (Finsupp.mapDomain (Function.surjInv (hsurj M)) x).support (Set.subset_univ _)
    have hκ := (Surface.isOpenEmbedding_planePointsMap κ).injective
    have hμ := Finsupp.mapDomain_comapDomain _ hκ
      (Finsupp.mapDomain (Function.surjInv (hsurj M)) x) (fun z hz => by
        obtain ⟨ψ, z', hz'⟩ := hP z hz
        exact ⟨Surface.planePointsMap ψ z',
          (Surface.planePointsMap_comp ψ κ z').symm.trans hz'⟩)
    have h1 : Finsupp.mapDomain ((Surface.planeComponents s).map κ)
        (Finsupp.mapDomain ConnectedComponents.mk (Finsupp.comapDomain _
          (Finsupp.mapDomain (Function.surjInv (hsurj M)) x) hκ.injOn)) = x :=
      (mapDomain_planeComponents_map_mk κ _).trans
        ((congrArg (Finsupp.mapDomain ConnectedComponents.mk) hμ).trans (hσ M x))
    exact (congrArg f h1).symm.trans ((hf D hD κ _).trans
      ((hΛ D hD κ _).trans (congrArg Λ hμ)))

end Desc

/-- The map of a commutative monoid is a left Kan extension of its restriction to disks. -/
theorem isLeftKanExtendedFromDisk2_ofMonoid (b : Bool) :
    IsLeftKanExtendedFromDisk2.{0, v} s b TypeProd.proj (Mfld2Op.ofMonoid s A) := by
  intro M _
  have hdisk : ∀ N : Surface.{0} s, Mfld2Op.pt N ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) →
      N.IsDiskUnion b := fun N hN => (vertex_mem_fullSubcomplex_iff _).1 hN (0 : Fin 1)
  have hmem : ∀ N : Surface.{0} s, N.IsDiskUnion b →
      Mfld2Op.pt N ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) := fun N hN =>
    (vertex_mem_fullSubcomplex_iff _).2 fun _ => hN
  refine OperadicNerve.isLeftKanExtendedAt_of_existsUnique_desc
    (fun _ _ f => Surface.Hom.injective f) TypeProd.proj TypeProd.underlyingIso
    (Mfld2Op.ofMonoid s A) (Mfld2Op.ofMonoid_comp_proj A)
    (Surface.planeComponents s ⋙ finsuppFunctor A) (Disk2Op.{0} s b)
    (fun x h₁ h₀ => edge_mem_fullSubcomplex x ((vertex_mem_fullSubcomplex_iff _).1 h₁)
      ((vertex_mem_fullSubcomplex_iff _).1 h₀))
    (Mfld2Op.vertex M) rfl
    ((Mfld2Op.ofMonoid_app_pt A M).trans
      (congrArg (fun φ : nerve Type ⟶ nerve TypeProd =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (ConnectedComponents M.planePoints →₀ A)))
        TypeProd.underlyingIso_hom_ι.symm))
    (fun g => Mfld2Op.ofMonoid_app_edge A g) ?_
  intro T γ hγ
  obtain ⟨f, hf, huniq⟩ := existsUnique_planeDesc
    (fun D hD => γ D (hmem D hD))
    (fun D' D j φ hD' hD c => hγ D' D j φ (hmem D' hD') (hmem D hD) c)
  exact ⟨f, fun N hN g c => hf N (hdisk N hN) g c,
    fun f' hf' => huniq f' fun D hD φ c => hf' D (hmem D hD) φ c⟩

/-- **The factorization homology of a commutative monoid.**  The map `M ↦ (π₀ M →₀ A)`, on the
components of the points covered by planes, is the factorization homology with coefficients in
the disk algebra of the commutative monoid `A`. -/
theorem isSurfaceFactorizationHomology_ofMonoid (b : Bool) :
    IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A)
      (underlyingMap (Mfld2Op.ofMonoid s A) (Mfld2Op.ofMonoid_comp_proj A)) :=
  ⟨isDiskAlgebra_ofMonoid A b, preimage_ι_comp_underlyingMap _ _,
    (isLeftKanExtendedFromDisk2_iff b _ (Mfld2Op.ofMonoid_comp_proj A)).1
      (isLeftKanExtendedFromDisk2_ofMonoid A b)⟩

end FactorizationHomology
