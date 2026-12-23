/-
Values of the factorization homology of surfaces with coefficients in a commutative monoid.
-/
import Canon.FactorizationHomology.Models.SurfaceMonoid
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.FactorizationHomology.DiskUnit
import Canon.Lemmas.FactorizationHomology.Strips

/-!
# Values of the factorization homology of a commutative monoid

* a connected non-empty open subset of the plane has the value `A`
  (`nonempty_equiv_of_preconnected_opens_plane`);
* two planes have the value `A × A`, and an embedding of two planes in a plane adds
  (`exists_two_planes_add`);
* the strips, which have infinitely many components, have an infinite value when `A` is not
  trivial (`infinite_planeComponents_strips`);
* every factorization homology with coefficients in `A` has these values
  (`exists_equiv_of_isSurfaceFactorizationHomology_ofMonoid`);
* the two commutative monoid structures on the booleans give maps with the same values that
  differ on the embedding of two planes in a plane (`not_forall_ofMonoid_bool_app_edge_eq`).
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Topology

namespace FactorizationHomology

variable {s : Bool} (A : Type) [AddCommMonoid A]

/-- All points of an open subset of the plane are covered by planes. -/
theorem Surface.planePoints_restrict_plane (U : TopologicalSpace.Opens (Surface.plane.{0} s)) :
    ((Surface.plane.{0} s).restrict U).planePoints = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  have hpl : ∀ z : Surface.plane.{0} s, z ∈ (Surface.plane.{0} s).planePoints := fun z =>
    Surface.mem_planePoints_iff.2 ⟨𝟙 _, z, by rw [Surface.Hom.toContinuousMap_id]; rfl⟩
  obtain ⟨φ, ⟨y, hy⟩, hφ⟩ := Surface.exists_hom_plane_mem_range_subset
    (x := ⟨x.1, hpl x.1⟩) (U.isOpen.preimage continuous_subtype_val) x.2
  obtain ⟨ψ, hψ⟩ := Surface.exists_comp_eq_of_range_subset
    ((Surface.plane.{0} s).ofRestrict U) φ (by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, hφ ⟨⟨z, hpl z⟩, rfl⟩⟩, Surface.toContinuousMap_ofRestrict _ _ _⟩)
  refine Surface.mem_planePoints_iff.2 ⟨ψ, y.1, Subtype.ext ?_⟩
  have h1 : Surface.Hom.toContinuousMap φ y.1 = x.1 := congrArg Subtype.val hy
  rw [← hψ, Surface.Hom.toContinuousMap_comp] at h1
  exact ((Surface.toContinuousMap_ofRestrict _ _ _).symm.trans h1)

/-- Value at a connected non-empty open subset of the plane: one copy of `A`. -/
theorem nonempty_equiv_of_preconnected_opens_plane
    (U : TopologicalSpace.Opens (Surface.plane.{0} s))
    (hne : (U : Set (Surface.plane.{0} s)).Nonempty)
    (hU : _root_.IsPreconnected (U : Set (Surface.plane.{0} s))) :
    Nonempty ((ConnectedComponents ((Surface.plane.{0} s).restrict U).planePoints →₀ A) ≃ A) := by
  have : PreconnectedSpace ((Surface.plane.{0} s).restrict U) :=
    Subtype.preconnectedSpace (s := (U : Set (Surface.plane.{0} s))) hU
  have : PreconnectedSpace ((Surface.plane.{0} s).restrict U).planePoints := by
    refine Subtype.preconnectedSpace ?_
    rw [Surface.planePoints_restrict_plane]
    exact isPreconnected_univ
  obtain ⟨x, hx⟩ := hne
  exact ⟨Finsupp.uniqueEquiv (ConnectedComponents.mk
    (⟨⟨x, hx⟩, by rw [Surface.planePoints_restrict_plane]; trivial⟩ :
      ((Surface.plane.{0} s).restrict U).planePoints))⟩

/-- A disjoint union of two planes has two components, and it embeds in a plane, which has
one. -/
theorem exists_two_planes (s b : Bool) :
    ∃ (S : Surface.{0} s) (_ : S.IsDiskUnion b) (_ : S ⟶ Surface.plane s)
      (a : Fin 2 → ConnectedComponents S.planePoints), Function.Bijective a := by
  obtain ⟨S, inc, hS, hU⟩ := InfinityCat.exists_isDisjointUnion (U := Surface.forget.{0} s)
    (Surface.continuous_comp.{0} s) (Surface.IsDiskUnion b) (Surface.exists_empty s b)
    Surface.exists_sum_of_isDiskUnion (Fin 2) (fun _ => Surface.plane s)
    (fun _ => Surface.IsDiskUnion.of_mem_models (by cases b <;> decide))
  obtain ⟨j₁, j₂, hd⟩ := Surface.exists_hom_plane_disjoint (𝟙 (Surface.plane.{0} s))
    (𝟙 (Surface.plane.{0} s))
  obtain ⟨g, -⟩ := hU.2.2.2.2 (Surface.plane s) ![j₁ ≫ 𝟙 _, j₂ ≫ 𝟙 _]
    (fun i => Surface.Hom.injective _) (by
      intro i i' h
      fin_cases i <;> fin_cases i'
      · exact absurd rfl h
      · exact hd
      · exact hd.symm
      · exact absurd rfl h)
  let t₀ : ConnectedComponents (Surface.plane.{0} s).planePoints :=
    ConnectedComponents.mk ⟨ModelDisk.ofPlane 0, Surface.mem_planePoints_iff.2
      ⟨𝟙 _, ModelDisk.ofPlane 0, by rw [Surface.Hom.toContinuousMap_id]; rfl⟩⟩
  have hbij := Surface.bijective_planeComponents_of_isDisjointUnion hU
  refine ⟨S, hS, g, fun i => (Surface.planeComponents s).map (inc i) t₀,
    fun i i' h => congrArg Sigma.fst (hbij.1 (a₁ := ⟨i, t₀⟩) (a₂ := ⟨i', t₀⟩) h), fun c => ?_⟩
  obtain ⟨⟨i, t⟩, rfl⟩ := hbij.2 c
  exact ⟨i, congrArg ((Surface.planeComponents s).map (inc i)) (Subsingleton.elim t₀ t)⟩

/-- The pushforward of a function on two points to a point adds its two values. -/
theorem mapDomain_two_apply {X Y A : Type} [AddCommMonoid A] [Subsingleton Y] {a : Fin 2 → X}
    (ha : Function.Bijective a) (f : X → Y) (c : X →₀ A) (t : Y) :
    Finsupp.mapDomain f c t = c (a 0) + c (a 1) := by
  classical
  have hc : c = Finsupp.single (a 0) (c (a 0)) + Finsupp.single (a 1) (c (a 1)) := by
    refine Finsupp.ext fun x => ?_
    obtain ⟨i, rfl⟩ := ha.2 x
    fin_cases i <;> simp [ha.1.eq_iff]
  conv_lhs => rw [hc]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Subsingleton.elim (f (a 0)) t, Subsingleton.elim (f (a 1)) t, Finsupp.single_eq_same,
    Finsupp.single_eq_same]

/-- Two planes have the value `A × A`, the plane has the value `A`, and an embedding of two
planes in a plane adds the two labels. -/
theorem exists_two_planes_add (b : Bool) :
    ∃ (S : Surface.{0} s) (_ : S.IsDiskUnion b) (g : S ⟶ Surface.plane s)
      (e : (ConnectedComponents S.planePoints →₀ A) ≃ A × A)
      (e' : (ConnectedComponents (Surface.plane.{0} s).planePoints →₀ A) ≃ A),
      ∀ c, e' (Finsupp.mapDomain (Surface.planePointsMap g).continuous.connectedComponentsMap c) =
        (e c).1 + (e c).2 := by
  obtain ⟨S, hS, g, a, ha⟩ := exists_two_planes s b
  let t₀ : ConnectedComponents (Surface.plane.{0} s).planePoints :=
    ConnectedComponents.mk ⟨ModelDisk.ofPlane 0, Surface.mem_planePoints_iff.2
      ⟨𝟙 _, ModelDisk.ofPlane 0, by rw [Surface.Hom.toContinuousMap_id]; rfl⟩⟩
  exact ⟨S, hS, g, ((Finsupp.domCongr (Equiv.ofBijective a ha).symm).toEquiv.trans
    Finsupp.equivFunOnFinite).trans (piFinTwoEquiv fun _ => A), Finsupp.uniqueEquiv t₀,
    fun c => mapDomain_two_apply ha _ c t₀⟩

/-- The strips have infinitely many components, so an infinite value when `A` is not
trivial. -/
theorem infinite_planeComponents_strips [Nontrivial A] :
    Infinite (ConnectedComponents ((Surface.plane.{0} s).restrict (Surface.strips s)).planePoints
      →₀ A) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hc : Continuous fun p : ((Surface.plane.{0} s).restrict (Surface.strips s)).planePoints =>
      ⌊(Surface.planeHomeo s p.1.1).1⌋ :=
    (Surface.continuous_floor_strips s).comp continuous_subtype_val
  have hs : Function.Surjective hc.connectedComponentsLift := fun k => by
    obtain ⟨p, hp⟩ := (Surface.range_floor_strips.{0} s).symm ▸ Set.mem_univ k
    exact ⟨ConnectedComponents.mk ⟨p, by rw [Surface.planePoints_restrict_plane]; trivial⟩, hp⟩
  have : Infinite
      (ConnectedComponents ((Surface.plane.{0} s).restrict (Surface.strips s)).planePoints) :=
    Infinite.of_surjective _ hs
  exact Infinite.of_injective (fun c => Finsupp.single c a) (Finsupp.single_left_injective ha)

/-- Every factorization homology with coefficients in the algebra of `A` has, at a surface with
a small set of points, a value in bijection with that of `M ↦ (π₀ M →₀ A)`. -/
theorem exists_equiv_of_isSurfaceFactorizationHomology_ofMonoid {b : Bool}
    {F : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (hF : IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) F) (M : Surface.{0} s) [hM : Small.{v} M] :
    ∃ T : Type, (F.app _ (Mfld2Op.vertex M)).1 = nerveEquiv.symm (TypeProd.single.obj T) ∧
      Nonempty (T ≃ (ConnectedComponents M.planePoints →₀ A)) := by
  have hG := isSurfaceFactorizationHomology_ofMonoid.{v} (s := s) A b
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone
    (Mfld2Op.vertex M) hF.2.1 hG.2.1 (hF.2.2 M hM) (hG.2.2 M hM)
  have he' := he.map (underlying TypeProd.proj).ι
  exact TypeProd.exists_eq_single_of_isInvertibleEdge
    (Edge.mk (e.map (underlying TypeProd.proj).ι).edge
      (e.map (underlying TypeProd.proj).ι).src_eq
      ((e.map (underlying TypeProd.proj).ι).tgt_eq.trans (Mfld2Op.ofMonoid_app_pt A M)))
    (isInvertibleEdge_of_edge_eq (f := e.map (underlying TypeProd.proj).ι) rfl he')

end FactorizationHomology

namespace InfinityCat.TypeProd

/-- Two functions with the same edge in the finite families of types are equal. -/
theorem eq_of_mk₁_single_map_eq {S T : Type} (φ ψ : S ⟶ T)
    (h : ComposableArrows.mk₁ (single.map φ) = ComposableArrows.mk₁ (single.map ψ)) : φ = ψ := by
  obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h'
  exact single.map_injective h'

end InfinityCat.TypeProd

namespace FactorizationHomology

/-- The exclusive disjunction makes the booleans a commutative monoid, the group with two
elements. -/
@[instance_reducible]
def boolXorMonoid : AddCommMonoid Bool where
  add := xor
  zero := false
  add_assoc := Bool.xor_assoc
  zero_add := Bool.false_xor
  add_zero := Bool.xor_false
  add_comm := Bool.xor_comm
  nsmul := @nsmulRec Bool ⟨false⟩ ⟨xor⟩

/-- The disjunction makes the booleans a commutative monoid. -/
@[instance_reducible]
def boolOrMonoid : AddCommMonoid Bool where
  add := or
  zero := false
  add_assoc := Bool.or_assoc
  zero_add := Bool.false_or
  add_zero := Bool.or_false
  add_comm := Bool.or_comm
  nsmul := @nsmulRec Bool ⟨false⟩ ⟨or⟩

/-- The maps of the two monoid structures on the booleans have the same value at every
surface. -/
theorem ofMonoid_bool_app_pt_eq {s : Bool} (M : Surface.{0} s) :
    (@Mfld2Op.ofMonoid s Bool boolXorMonoid).app _ (Mfld2Op.pt M) =
      (@Mfld2Op.ofMonoid s Bool boolOrMonoid).app _ (Mfld2Op.pt M) :=
  (@Mfld2Op.ofMonoid_app_pt s Bool boolXorMonoid M).trans
    (@Mfld2Op.ofMonoid_app_pt s Bool boolOrMonoid M).symm

/-- The maps of the two monoid structures on the booleans differ on an edge between disks, an
embedding of two planes in a plane: `true + true` is false for the one and true for the
other. -/
theorem not_forall_ofMonoid_bool_app_edge_eq (s b : Bool) :
    ¬ ∀ ε : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) _⦋1⦌,
      ε.1 ∈ (Disk2Op.{0} s b).obj (op ⦋1⦌) →
        (@Mfld2Op.ofMonoid s Bool boolXorMonoid).app _ ε.1 =
          (@Mfld2Op.ofMonoid s Bool boolOrMonoid).app _ ε.1 := fun h => by
  obtain ⟨S, hS, g, a, ha⟩ := exists_two_planes s b
  have hpl : (Surface.plane.{0} s).IsDiskUnion b :=
    Surface.IsDiskUnion.of_mem_models (by cases b <;> decide)
  let ε := (OperadicNerve.ofNerveUnderlying (U := Surface.forget.{0} s)
    (hC := Surface.continuous_comp.{0} s) fun _ _ f => Surface.Hom.injective f).app
      (op ⦋1⦌) (ComposableArrows.mk₁ g)
  have hε : ε.1 ∈ (Disk2Op.{0} s b).obj (op ⦋1⦌) := by
    have h1 : ε.1 = OperadicNerve.edge _ := OperadicNerve.ofNerveUnderlying_app_mk₁
      (U := Surface.forget.{0} s) (hC := Surface.continuous_comp.{0} s)
      (fun _ _ f => Surface.Hom.injective f) g
    exact h1 ▸ edge_mem_disk2Op _ (fun _ => hS) fun _ => hpl
  have h1 := ((@Mfld2Op.ofMonoid_app_edge s Bool boolXorMonoid _ _ g).symm.trans (h ε hε)).trans
    (@Mfld2Op.ofMonoid_app_edge s Bool boolOrMonoid _ _ g)
  have h2 := TypeProd.eq_of_mk₁_single_map_eq _ _
    ((nerveMap_app_mk₁ _ _).symm.trans (h1.trans (nerveMap_app_mk₁ _ _)))
  have hfin : Finite (ConnectedComponents S.planePoints) :=
    Finite.of_surjective a ha.2
  let c : @Finsupp (ConnectedComponents S.planePoints) Bool boolXorMonoid.toZero :=
    (@Finsupp.equivFunOnFinite _ _ boolXorMonoid.toZero hfin).symm fun _ => true
  let t₀ : ConnectedComponents (Surface.plane.{0} s).planePoints :=
    (Surface.planePointsMap g).continuous.connectedComponentsMap (a 0)
  let f := (Surface.planePointsMap g).continuous.connectedComponentsMap
  have e : @Finsupp.mapDomain _ _ Bool boolXorMonoid f c t₀ =
      @Finsupp.mapDomain _ _ Bool boolOrMonoid f c t₀ :=
    congrArg (fun u : @Finsupp (ConnectedComponents (Surface.plane.{0} s).planePoints) Bool
      boolXorMonoid.toZero => u t₀)
      (congrArg (fun φ => (ConcreteCategory.hom φ) c) h2)
  have e1 := @mapDomain_two_apply _ _ Bool boolXorMonoid _ _ ha
    (Surface.planePointsMap g).continuous.connectedComponentsMap c t₀
  have e2 := @mapDomain_two_apply _ _ Bool boolOrMonoid _ _ ha
    (Surface.planePointsMap g).continuous.connectedComponentsMap c t₀
  exact Bool.noConfusion ((e1.symm.trans e).trans e2 : (false : Bool) = true)

end FactorizationHomology
