/-
Tests for the action of the mapping classes on the quantum spaces of a surface.
-/
import Canon.Cluster.FeedXVariety
import Canon.Cluster.MTriangulationQuiver.Sanity
import Canon.Cluster.QuantumDouble.Sanity
import Canon.Cluster.XMutationRun
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem.Sanity
import Canon.GarsideBaxter.GroupImage.Sanity
import Canon.GarsideBaxter.SeedQuiver.Sanity
import Canon.Lemmas.Cluster.QuantumClassicalLimit
import Canon.Lemmas.Cluster.QuantumXTorus
import Canon.Lemmas.GarsideBaxter.GroupImage.Congruence
import Canon.Lemmas.GarsideBaxter.GroupImage.Isotopy
import Canon.Lemmas.FurtherTheorems.QuantumDouble.ClassicalLimit
import Canon.Lemmas.FurtherTheorems.QuantumDouble.MutationRelations
import Canon.FurtherTheorems.QuantumModularAction
import Canon.FurtherTheorems.QuantumModularAction.Witnesses.XInclusion
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Surface.MarkedMappingClassGroup.Sanity

/-!
# Tests for the action of the mapping classes on the quantum spaces of a surface

* Quantum mutations: every mutation of feeds has exactly one (`exists_isQuantumMutation`,
  `eq_of_isQuantumMutation`).  The mutation back undoes it (`isQuantumMutation_comp_self`), it
  commutes with the projection of the double (`exists_projection`), and the identity is none
  (`not_isQuantumMutation_id`).  Quantum mutations are the values of the functors that define the
  quantum `X`-variety and the quantum double (`isQuantumMutation_map`), through which the
  automorphisms of a feed act (`exists_aut_hom`).  On the double they are conjugations by quantum
  dilogarithms after a monomial map (`pullbackD_eq_doubleMutation`).
* Composites: they are determined by the directions and the permutation
  (`eq_of_isClusterTransformationMap`), a permutation alone renames the generators
  (`pullback_of_nil`), and pullbacks of a product are composed in the order of its factors
  (`pullback_mul`).
* The feed of type `A₂`: the values of its quantum mutation (`pullback_a2`), the pentagon relation
  (`pentagon_a2`), and a composite that is not the identity (`not_isClusterTransformationMap_a2`).
* The feed of type `B₂`, with the multipliers `1` and `2`: the values of its quantum mutations
  (`pullback_b2_one`, `pullback_b2_zero`).
* At `q = 1` composites and quantum mutations become those of the cluster `X`-variety and of the
  symplectic double (`exists_hasValue_of_isClusterTransformationMap`,
  `exists_hasValue_of_isQuantumMutation`).
* Triangulations: the pentagon has the quiver `A₂` (`triangulationFeed_pentagon`), and on the torus
  with one puncture the arrows of the two faces add up, for `m = 2` and for `m = 3`
  (`triangulationFeed_torus`, `triangulationFeed_torus_three`); the square has the two points of its
  diagonal and the centres of its faces (`triangulationFeed_square`).  Without boundary the indices
  are the vertices of the `m`-triangulation on the surface (`exists_equiv_smallVertices`), and none
  lies at a puncture.  A vertex is on one edge (`eq_of_isOnEdge`).
* Flips: the exchange of a diagonal of the pentagon has a quantum mutation, which is not one for the
  other diagonal (`exists_isQuantumFlip_pentagon_not_other`).  It is determined by the flip
  (`eq_of_isQuantumFlip`) and inverts the generator of the diagonal (`pullbackX_of_isQuantumFlip`).
  A triangulation is not a flip of itself (`not_isQuantumFlip_self`).
* Pentagons: the two diagonals of the pentagon are those of an ideal pentagon
  (`isPentagon_pentagon`).  That the diagonals are different follows from the rest
  (`isPentagon_iff`), and two faces are not enough (`not_isPentagon_threeSphere`).
* Mapping classes: the image of a framed local system exists and is unique up to isomorphism
  (`exists_isMappingClassImage`, `isIsomorphic_of_isMappingClassImage`), and classes are composed as
  maps (`isMappingClassImage_mul`).  A quarter turn moves a flag from `1` to `i`
  (`isMappingClassImage_quarterTurn`).  The larger group of Goncharov and Shen acts in the same way
  (`isMappingClassImage_iff_isGroupImage`).
-/

namespace FurtherTheorems.QuantumModularAction.Sanity

open CategoryTheory Opposite Cluster Cluster.IsQuantumXVariety Cluster.IsQuantumDouble
open Feed.SkewField (qRoot)
open QuantumTorusCatSanity (a2 a2')

section Mutation

variable {I J : Type} [Finite I] [Finite J]

/-- Two maps of pairs of quantum tori are equal when their pullbacks agree on the generators and on
`q ^ (1 / N)`. -/
theorem hom_ext {f : Feed I} {g : Feed J} {φ ψ : quantumTori f ⟶ quantumTori g}
    (hq : pullbackX φ (qRoot g) = pullbackX ψ (qRoot g))
    (hq' : pullbackD φ (qRoot (doubleFeed g)) = pullbackD ψ (qRoot (doubleFeed g)))
    (h : ∀ j, pullbackX φ (Feed.SkewField.X g j) = pullbackX ψ (Feed.SkewField.X g j) ∧
      pullbackD φ (IsQuantumDouble.X g j) = pullbackD ψ (IsQuantumDouble.X g j) ∧
      pullbackD φ (B g j) = pullbackD ψ (B g j)) : φ = ψ :=
  Prod.ext (QuantumXVarietySanity.op_hom_ext (fun j => (h j).1) hq)
    (QuantumDoubleSanity.double_hom_ext (fun j => (h j).2.2) (fun j => (h j).2.1) hq')

/-- The quantum mutation is determined by the mutation of feeds. -/
theorem eq_of_isQuantumMutation {f : Feed I} {g : Feed J} {k : I} {μ : I ≃ J}
    {φ ψ : quantumTori f ⟶ quantumTori g} (hφ : IsQuantumMutation f g k μ φ)
    (hψ : IsQuantumMutation f g k μ ψ) : φ = ψ := by
  refine hom_ext (hφ.2.1.trans hψ.2.1.symm) (hφ.2.2.1.trans hψ.2.2.1.symm) fun j => ?_
  obtain ⟨j, rfl⟩ := μ.surjective j
  exact ⟨(hφ.2.2.2 j).1.trans (hψ.2.2.2 j).1.symm, (hφ.2.2.2 j).2.1.trans (hψ.2.2.2 j).2.1.symm,
    (hφ.2.2.2 j).2.2.trans (hψ.2.2.2 j).2.2.symm⟩

/-- The multipliers of a mutated feed. -/
theorem d_of_isMutation {f : Feed I} {g : Feed J} {k : I} {μ : I ≃ J}
    (h : f.toRationalFeed.IsMutation g.toRationalFeed k μ) (a : I) : g.d (μ a) = f.d a :=
  Nat.cast_injective (R := ℚ) (h.1 a)

open Classical in
/-- Every mutation of feeds has a quantum mutation, for all multipliers. -/
theorem exists_isQuantumMutation (f : Feed I) (g : Feed J) (k : I) (μ : I ≃ J)
    (h : f.toRationalFeed.IsMutation g.toRationalFeed k μ) :
    ∃ φ, IsQuantumMutation f g k μ φ := by
  have : Fintype I := Fintype.ofFinite I
  have : Fintype J := Fintype.ofFinite J
  have hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b :=
    QuantumXVarietySanity.matrixMutation_of_isMutation h
  have hd := d_of_isMutation h
  obtain ⟨φ, hq, hX⟩ := QuantumDouble.exists_xMutation f g k μ hd hε
  let ψ : QuantumTorusCat.of (doubleFeed g) ⟶ QuantumTorusCat.of (doubleFeed f) :=
    ⟨(relabelMutation f g k μ hd hε : (doubleFeed g).SkewField →+* (doubleFeed f).SkewField),
      star_relabelMutation f g k μ hd hε, mapsTo_relabelMutation f g k μ hd hε⟩
  exact ⟨(φ.op, ψ.op), h, hq, relabelMutation_qRoot f g k μ hd hε, fun j =>
    ⟨hX j, relabelMutation_X f g k μ hd hε j, relabelMutation_B f g k μ hd hε j⟩⟩

/-- The first projection of the quantum double, a map of quantum spaces: on the quantum tori of a
feed it is given by `X j ↦ X j`, and it commutes with the quantum mutations. -/
theorem exists_projection :
    ∃ π : ∀ {I : Type} [Finite I] (f : Feed I), (quantumTori f).2 ⟶ (quantumTori f).1,
      (∀ {I : Type} [Finite I] (f : Feed I),
        Function.Injective (Feed.TorusHom.toRingHom (π f).unop) ∧
          ∀ j, Feed.TorusHom.toRingHom (π f).unop (Feed.SkewField.X f j) = IsQuantumDouble.X f j) ∧
      ∀ {I J : Type} [Finite I] [Finite J] {f : Feed I} {g : Feed J} {k : I} {μ : I ≃ J}
        {φ : quantumTori f ⟶ quantumTori g}, IsQuantumMutation f g k μ φ →
          φ.2 ≫ π g = π f ≫ φ.1 := by
  choose i hq hX hi using fun (I : Type) (_ : Finite I) (f : Feed I) => QuantumDouble.exists_xHom f
  refine ⟨fun {I} hI f => (i I hI f).op, fun f => ⟨hi _ _ f, hX _ _ f⟩,
    fun {I J hI hJ f g k μ φ} h => QuantumXVarietySanity.op_hom_ext (fun j => ?_) ?_⟩
  · obtain ⟨j, rfl⟩ := μ.surjective j
    refine (congrArg (pullbackD φ) (hX J hJ g (μ j))).trans ((h.2.2.2 j).2.1.trans (Eq.symm ?_))
    refine (congrArg (Feed.TorusHom.toRingHom (i I hI f)) (h.2.2.2 j).1).trans ?_
    rw [QuantumDouble.map_mutationImage, hq, funext (hX I hI f)]
  · exact (congrArg (pullbackD φ) (hq J hJ g)).trans (h.2.2.1.trans
      ((congrArg (Feed.TorusHom.toRingHom (i I hI f)) h.2.1).trans (hq I hI f)).symm)

/-- The quantum mutation of the double, along any bijection of the index sets. -/
theorem pullbackD_eq_relabelMutation [Fintype I] [DecidableEq I] [Fintype J] {f : Feed I}
    {g : Feed J} {k : I} {μ : I ≃ J} {φ : quantumTori f ⟶ quantumTori g}
    (h : IsQuantumMutation f g k μ φ) (hd : ∀ a, g.d (μ a) = f.d a)
    (hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b) (y : (doubleFeed g).SkewField) :
    pullbackD φ y = relabelMutation f g k μ hd hε y := by
  let ν : QuantumTorusCat.of (doubleFeed g) ⟶ QuantumTorusCat.of (doubleFeed f) :=
    ⟨(relabelMutation f g k μ hd hε : (doubleFeed g).SkewField →+* (doubleFeed f).SkewField),
      star_relabelMutation f g k μ hd hε, mapsTo_relabelMutation f g k μ hd hε⟩
  have e : φ.2.unop = ν := QuantumTorusCatSanity.hom_ext (fun j => by
    rcases j with j | j <;> obtain ⟨j, rfl⟩ := μ.surjective j
    · exact (h.2.2.2 j).2.2.trans (relabelMutation_B f g k μ hd hε j).symm
    · exact (h.2.2.2 j).2.1.trans (relabelMutation_X f g k μ hd hε j).symm)
    (h.2.2.1.trans (relabelMutation_qRoot f g k μ hd hε).symm)
  exact congrArg (fun t => Feed.TorusHom.toRingHom t y) e

open Classical in
/-- **A mutation undoes itself**: the quantum mutation in the direction `k`, followed by that of the
mutated feed in the same direction, is the identity. -/
theorem isQuantumMutation_comp_self {f : Feed I} {g : Feed J} {k : I} {μ : I ≃ J}
    {φ : quantumTori f ⟶ quantumTori g} {ψ : quantumTori g ⟶ quantumTori f}
    (hφ : IsQuantumMutation f g k μ φ) (hψ : IsQuantumMutation g f (μ k) μ.symm ψ) :
    φ ≫ ψ = 𝟙 (quantumTori f) := by
  have : Fintype I := Fintype.ofFinite I
  have : Fintype J := Fintype.ofFinite J
  have hD : φ.2 ≫ ψ.2 = 𝟙 (quantumTori f).2 := by
    refine Quiver.Hom.unop_inj (Subtype.ext (RingHom.ext fun y => ?_))
    refine (congrArg (pullbackD φ) (pullbackD_eq_relabelMutation hψ (d_of_isMutation hψ.1)
      (QuantumXVarietySanity.matrixMutation_of_isMutation hψ.1) y)).trans
      ((pullbackD_eq_relabelMutation hφ (d_of_isMutation hφ.1)
        (QuantumXVarietySanity.matrixMutation_of_isMutation hφ.1) _).trans
        (relabelMutation_relabelMutation ..))
  obtain ⟨π, hπ, hcomm⟩ := exists_projection
  refine Prod.ext (Quiver.Hom.unop_inj (Subtype.ext (RingHom.ext fun y => (hπ f).1 ?_))) hD
  have h : π f ≫ φ.1 ≫ ψ.1 = π f := by
    rw [← Category.assoc, ← hcomm hφ, Category.assoc, ← hcomm hψ, ← Category.assoc, hD,
      Category.id_comp]
  exact congrArg (fun t : (quantumTori f).2 ⟶ (quantumTori f).1 =>
    Feed.TorusHom.toRingHom t.unop y) h

/-- The identity is not a quantum mutation: `X k` is inverted. -/
theorem not_isQuantumMutation_id (f : Feed I) (k : I) :
    ¬ IsQuantumMutation f f k (Equiv.refl I) (𝟙 (quantumTori f)) := fun h =>
  QuantumDoubleSanity.X_ne_inv f k ((h.2.2.2 k).2.1.trans (if_pos rfl))

open SaturatedCoordinateGroupoid in
/-- The link with the functors: the values of the quantum cluster `X`-variety and of the quantum
double of a feed at a mutation are its quantum mutation. -/
theorem isQuantumMutation_map {i : IndexedFeed.{0}}
    {F G : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ} (hF : IsQuantumXVariety i F)
    (hG : IsQuantumDouble i G) :
    ∃ (t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1)
      (hF' : ∀ c, F.obj c = (quantumTori (t c)).1) (hG' : ∀ c, G.obj c = (quantumTori (t c)).2),
      (∀ c, (t c).toRationalFeed = (representative c).2) ∧ ∀ c c' k μ h,
        IsQuantumMutation (t c) (t c') k μ
          (eqToHom (hF' c).symm ≫ F.map (mutationHom c c' k μ h) ≫ eqToHom (hF' c'),
            eqToHom (hG' c).symm ≫ G.map (mutationHom c c' k μ h) ≫ eqToHom (hG' c')) := by
  obtain ⟨t, ht, hobj, -, hmut⟩ := hF
  obtain ⟨t', ht', hobj', -, hmut'⟩ := hG
  obtain rfl : t = t' := funext fun c =>
    QuantumXVarietySanity.toRationalFeed_injective ((ht c).trans (ht' c).symm)
  refine ⟨t, hobj, hobj', ht, fun c c' k μ h => ⟨?_, (hmut c c' k μ h).1, (hmut' c c' k μ h).1,
    fun j => ⟨(hmut c c' k μ h).2 j, ((hmut' c c' k μ h).2 j).2, ((hmut' c c' k μ h).2 j).1⟩⟩⟩
  rw [ht, ht]
  exact h

open SaturatedCoordinateGroupoid in
/-- The link with the functors: the automorphisms of an object of the saturated cluster groupoid act
on the quantum spaces of its feed, through the values of the two functors. -/
theorem exists_aut_hom {i : IndexedFeed.{0}}
    {F G : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ} (hF : IsQuantumXVariety i F)
    (hG : IsQuantumDouble i G) (c : SaturatedCoordinateGroupoid i) :
    ∃ (f : Feed (representative c).1) (h : (F.prod' G).obj c = quantumTori f)
      (ρ : Aut c →* QuantumAut f), f.toRationalFeed = (representative c).2 ∧
        ∀ a, (ρ a).hom = eqToHom h.symm ≫ (F.prod' G).map a.hom ≫ eqToHom h := by
  obtain ⟨t, hF', hG', ht, -⟩ := isQuantumMutation_map hF hG
  have h : (F.prod' G).obj c = quantumTori (t c) := Prod.ext (hF' c) (hG' c)
  exact ⟨t c, h, ((eqToIso h).conjAut.toMonoidHom.comp ((F.prod' G).mapAut c)), ht c, fun a => by
    rfl⟩

end Mutation

section Composite

variable {I J K : Type} [Finite I] [Finite J] [Finite K]

/-- The pullback of a composite is the composite of the pullbacks in the other order. -/
theorem pullback_comp {f : Feed I} {g : Feed J} {h : Feed K} (φ : quantumTori f ⟶ quantumTori g)
    (ψ : quantumTori g ⟶ quantumTori h) :
    pullbackX (φ ≫ ψ) = (pullbackX φ).comp (pullbackX ψ) ∧
      pullbackD (φ ≫ ψ) = (pullbackD φ).comp (pullbackD ψ) :=
  ⟨rfl, rfl⟩

/-- The product `a * b` is `b` followed by `a`, so that its pullback is that of `a` followed by that
of `b`. -/
theorem pullback_mul {i : Feed I} (a b : QuantumAut i) :
    pullbackX (Iso.hom (a * b)) = (pullbackX (Iso.hom b)).comp (pullbackX (Iso.hom a)) ∧
      pullbackD (Iso.hom (a * b)) = (pullbackD (Iso.hom b)).comp (pullbackD (Iso.hom a)) :=
  ⟨rfl, rfl⟩

/-- The feed after a mutation is determined. -/
theorem eq_of_isMutation {f h h' : Feed I} {k : I} {μ : I ≃ I}
    (hh : f.toRationalFeed.IsMutation h.toRationalFeed k μ)
    (hh' : f.toRationalFeed.IsMutation h'.toRationalFeed k μ) : h = h' :=
  QuantumXVarietySanity.toRationalFeed_injective (QuantumXVarietySanity.isMutation_unique hh hh')

/-- A relabelling is determined by the bijection. -/
theorem eq_of_isQuantumRelabelling {f : Feed I} {g : Feed J} {σ : I ≃ J}
    {φ ψ : quantumTori f ⟶ quantumTori g} (hφ : IsQuantumRelabelling f g σ φ)
    (hψ : IsQuantumRelabelling f g σ ψ) : φ = ψ := by
  refine hom_ext (hφ.2.1.trans hψ.2.1.symm) (hφ.2.2.1.trans hψ.2.2.1.symm) fun j => ?_
  obtain ⟨j, rfl⟩ := σ.surjective j
  exact ⟨(hφ.2.2.2 j).1.trans (hψ.2.2.2 j).1.symm, (hφ.2.2.2 j).2.1.trans (hψ.2.2.2 j).2.1.symm,
    (hφ.2.2.2 j).2.2.trans (hψ.2.2.2 j).2.2.symm⟩

/-- Relabellings compose. -/
theorem isQuantumRelabelling_comp {f : Feed I} {g : Feed J} {h : Feed K} {σ : I ≃ J} {τ : J ≃ K}
    {φ : quantumTori f ⟶ quantumTori g} {ψ : quantumTori g ⟶ quantumTori h}
    (hφ : IsQuantumRelabelling f g σ φ) (hψ : IsQuantumRelabelling g h τ ψ) :
    IsQuantumRelabelling f h (σ.trans τ) (φ ≫ ψ) := by
  refine ⟨SaturatedTests.isIsomorphism_trans hφ.1 hψ.1,
    (congrArg (pullbackX φ) hψ.2.1).trans hφ.2.1,
    (congrArg (pullbackD φ) hψ.2.2.1).trans hφ.2.2.1, fun j => ⟨?_, ?_, ?_⟩⟩
  · exact (congrArg (pullbackX φ) (hψ.2.2.2 (σ j)).1).trans (hφ.2.2.2 j).1
  · exact (congrArg (pullbackD φ) (hψ.2.2.2 (σ j)).2.1).trans (hφ.2.2.2 j).2.1
  · exact (congrArg (pullbackD φ) (hψ.2.2.2 (σ j)).2.2).trans (hφ.2.2.2 j).2.2

/-- The identity is the relabelling by the identity. -/
theorem isQuantumRelabelling_id (f : Feed I) :
    IsQuantumRelabelling f f (Equiv.refl I) (𝟙 (quantumTori f)) :=
  ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The composite of quantum mutations and a relabelling is determined by the directions and the
relabelling. -/
theorem eq_of_isQuantumComposite {g : Feed I} {σ : Equiv.Perm I} (ks : List I) :
    ∀ {f : Feed I} {φ ψ : quantumTori f ⟶ quantumTori g}, IsQuantumComposite g σ f ks φ →
      IsQuantumComposite g σ f ks ψ → φ = ψ := by
  induction ks with
  | nil => exact fun hφ hψ => eq_of_isQuantumRelabelling hφ hψ
  | cons k ks ih =>
    rintro f φ ψ ⟨h, α, β, hα, hβ, rfl⟩ ⟨h', α', β', hα', hβ', rfl⟩
    obtain rfl := eq_of_isMutation hα.1 hα'.1
    rw [eq_of_isQuantumMutation hα hα', ih hβ hβ']

/-- The automorphism is determined by the directions and the relabelling. -/
theorem eq_of_isClusterTransformationMap {i : Feed I} {ks : List I} {π : Equiv.Perm I}
    {a b : QuantumAut i} (ha : IsClusterTransformationMap i ks π a)
    (hb : IsClusterTransformationMap i ks π b) : a = b :=
  Iso.ext (eq_of_isQuantumComposite ks ha hb)

/-- Without mutations the generators are renamed: `X j` is pulled back to `X (π j)`. -/
theorem pullback_of_nil {i : Feed I} {π : Equiv.Perm I} {a : QuantumAut i}
    (ha : IsClusterTransformationMap i [] π a) (j : I) :
    pullbackX (Iso.hom a) (Feed.SkewField.X i j) = Feed.SkewField.X i (π j) ∧
      pullbackD (Iso.hom a) (IsQuantumDouble.X i j) = IsQuantumDouble.X i (π j) ∧
      pullbackD (Iso.hom a) (B i j) = B i (π j) := by
  have h := ha.2.2.2 (π j)
  rwa [Equiv.symm_apply_apply] at h

/-- Without mutations and relabelling it is the identity. -/
theorem isClusterTransformationMap_nil_one_iff {i : Feed I} {a : QuantumAut i} :
    IsClusterTransformationMap i [] 1 a ↔ a = 1 := by
  have h1 : IsClusterTransformationMap i [] 1 1 :=
    ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  exact ⟨fun ha => eq_of_isClusterTransformationMap ha h1, fun ha => ha ▸ h1⟩

end Composite

section TypeA2

variable {I J : Type} [Finite I] [Finite J]

/-- A feed isomorphism between feeds with multipliers `1` relabels the generators. -/
theorem exists_isQuantumRelabelling (f : Feed I) (g : Feed J) (σ : I ≃ J) (hd : ∀ a, f.d a = 1)
    (hd' : ∀ a, g.d a = 1) (hε : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) :
    ∃ φ, IsQuantumRelabelling f g σ φ := by
  have : Fintype I := Fintype.ofFinite I
  have : Fintype J := Fintype.ofFinite J
  have hdσ : ∀ a, g.d (σ a) = f.d a := fun a => (hd' _).trans (hd a).symm
  obtain ⟨φ, hq, hX⟩ := QuantumTorusCat.exists_hom_relabel f g σ hε hdσ
  let ψ : QuantumTorusCat.of (doubleFeed g) ⟶ QuantumTorusCat.of (doubleFeed f) :=
    ⟨(relabelEquiv f g σ hε hdσ : (doubleFeed g).SkewField →+* (doubleFeed f).SkewField),
      star_relabelEquiv f g σ hε hdσ, mapsTo_relabelEquiv f g σ hε hdσ⟩
  exact ⟨(φ.op, ψ.op), ⟨hε, fun a => congrArg Nat.cast (hdσ a)⟩, hq,
    relabelEquiv_qRoot f g σ hε hdσ, fun j =>
      ⟨hX j, relabelEquiv_X f g σ hε hdσ j, relabelEquiv_B f g σ hε hdσ j⟩⟩

/-- Every symmetry `π` of the matrix gives an automorphism. -/
theorem exists_isClusterTransformationMap_nil (i : Feed I) (π : Equiv.Perm I) (hd : ∀ a, i.d a = 1)
    (hε : ∀ a b, i.ε (π a) (π b) = i.ε a b) : ∃ a, IsClusterTransformationMap i [] π a := by
  obtain ⟨φ, hφ⟩ := exists_isQuantumRelabelling i i π.symm hd hd fun a b => by
    rw [← hε, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨ψ, hψ⟩ := exists_isQuantumRelabelling i i π hd hd hε
  have h1 := isQuantumRelabelling_comp hφ hψ
  have h2 := isQuantumRelabelling_comp hψ hφ
  rw [Equiv.symm_trans_self] at h1
  rw [Equiv.self_trans_symm] at h2
  exact ⟨⟨φ, ψ, eq_of_isQuantumRelabelling h1 (isQuantumRelabelling_id i),
    eq_of_isQuantumRelabelling h2 (isQuantumRelabelling_id i)⟩, hφ⟩

/-- The quantum mutation of the double is the conjugation by a ratio of quantum dilogarithms after
a monomial map, `Cluster.IsQuantumDouble.doubleMutation`. -/
theorem pullbackD_eq_doubleMutation [Fintype I] [DecidableEq I] {f g : Feed I} {k : I}
    {φ : quantumTori f ⟶ quantumTori g} (h : IsQuantumMutation f g k (Equiv.refl I) φ)
    (hd : g.d = f.d) (hε : g.ε = matrixMutation id f.ε k) (y : (doubleFeed g).SkewField) :
    pullbackD φ y = doubleMutation f g k hd hε y := by
  let ν : QuantumTorusCat.of (doubleFeed g) ⟶ QuantumTorusCat.of (doubleFeed f) :=
    ⟨(doubleMutation f g k hd hε : (doubleFeed g).SkewField →+* (doubleFeed f).SkewField),
      star_doubleMutation f g k hd hε, mapsTo_doubleMutation f g k hd hε⟩
  have e : φ.2.unop = ν := QuantumTorusCatSanity.hom_ext (fun j => by
    rcases j with j | j
    · exact (h.2.2.2 j).2.2.trans (doubleMutation_B f g k hd hε j).symm
    · exact (h.2.2.2 j).2.1.trans (doubleMutation_X f g k hd hε j).symm)
    (h.2.2.1.trans (doubleMutation_qRoot f g k hd hε).symm)
  exact congrArg (fun t => Feed.TorusHom.toRingHom t y) e

/-- The quantum mutation in the direction `0` of the feed of type `A₂`, where
`X 0 * X 1 = q ^ 2 * (X 1 * X 0)`, on the generators. -/
theorem pullback_a2 {φ : quantumTori a2 ⟶ quantumTori a2'}
    (h : IsQuantumMutation a2 a2' 0 (Equiv.refl _) φ) :
    pullbackX φ (Feed.SkewField.X a2' 0) = (Feed.SkewField.X a2 0)⁻¹ ∧
      pullbackX φ (Feed.SkewField.X a2' 1) =
        Feed.SkewField.X a2 1 * (1 + qRoot a2 * Feed.SkewField.X a2 0) ∧
      pullbackD φ (B a2' 0) =
        (1 + qRoot (doubleFeed a2) * (IsQuantumDouble.X a2 0 * B a2 1)) *
          (1 + qRoot (doubleFeed a2) * IsQuantumDouble.X a2 0)⁻¹ * (B a2 0)⁻¹ ∧
      pullbackD φ (B a2' 1) = B a2 1 := by
  have hN : Feed.QuantumTorus.lcmD a2 / a2.d 0 = 1 :=
    QuantumXVarietySanity.lcmD_div_d_of_d_eq_one a2 QuantumXVarietySanity.a2_d 0
  have h0 : a2.ε 0 = ![0, 1] := by
    funext l
    fin_cases l <;> simp [a2]
  have h1 : (fun l => max (-a2.ε 0 l) 0) = (0 : Fin 2 → ℤ) := by
    funext l
    fin_cases l <;> simp [a2]
  refine ⟨(h.2.2.2 0).1.trans QuantumXVarietySanity.mutationImage_a2.1,
    (h.2.2.2 1).1.trans QuantumXVarietySanity.mutationImage_a2.2, (h.2.2.2 0).2.2.trans ?_,
    (h.2.2.2 1).2.2.trans ?_⟩
  · rw [QuantumDoubleSanity.mutationImageB_self a2 _ _ _ 0 (QuantumDoubleSanity.monomialB_add a2)
      (QuantumDoubleSanity.monomialB_neg a2), hN, pow_one, h1, h0,
      QuantumDoubleSanity.monomialB_fin_two, QuantumDoubleSanity.monomialB_zero,
      QuantumDoubleSanity.monomialB_single, zpow_zero, zpow_one, one_mul, mul_one]
  · rw [QuantumDoubleSanity.mutationImageB_of_ne a2 _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      QuantumDoubleSanity.monomialB_single]

/-- The mutation in the direction `0` of the feed of type `A₂`. -/
theorem isMutation_a2 : a2.toRationalFeed.IsMutation a2'.toRationalFeed 0 (Equiv.refl _) := by
  refine ⟨fun _ => rfl, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
    fin_cases a <;> fin_cases b <;> simp [a2, a2', Feed.toRationalFeed]

/-- The mutation in the direction `1` gives the feed of type `A₂` back. -/
theorem isMutation_a2' : a2'.toRationalFeed.IsMutation a2.toRationalFeed 1 (Equiv.refl _) := by
  refine ⟨fun _ => rfl, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
    fin_cases a <;> fin_cases b <;> simp [a2, a2', Feed.toRationalFeed]

/-- The pullback of a composite of six maps. -/
theorem pullback_six {f g : Feed I} (α : quantumTori f ⟶ quantumTori g)
    (β ρ : quantumTori g ⟶ quantumTori f) :
    (∀ y, pullbackX (α ≫ β ≫ α ≫ β ≫ α ≫ ρ) y =
        pullbackX α (pullbackX β (pullbackX α (pullbackX β (pullbackX α (pullbackX ρ y)))))) ∧
      ∀ y, pullbackD (α ≫ β ≫ α ≫ β ≫ α ≫ ρ) y =
        pullbackD α (pullbackD β (pullbackD α (pullbackD β (pullbackD α (pullbackD ρ y))))) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The pullbacks of the identity. -/
theorem pullback_one {i : Feed I} :
    (∀ y, pullbackX (Iso.hom (1 : QuantumAut i)) y = y) ∧
      ∀ y, pullbackD (Iso.hom (1 : QuantumAut i)) y = y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The pentagon relation** for the feed of type `A₂`: the composite of five quantum mutations, in
the two directions in turn, and of the exchange of the two names is the identity. -/
theorem pentagon_a2 : IsClusterTransformationMap a2 [0, 1, 0, 1, 0] (Equiv.swap 0 1) 1 := by
  have hε : a2'.ε = matrixMutation id a2.ε 0 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation]
  have hε' : a2.ε = matrixMutation id a2'.ε 1 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation]
  have hσ : ∀ a b, a2.ε (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) = a2'.ε a b := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [a2, a2']
  have hσ' : ∀ a b, a2'.ε (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) = a2.ε a b := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [a2, a2']
  have hd : ∀ a, a2'.d (Equiv.swap 0 1 a) = a2.d a := fun a => by
    fin_cases a <;> simp [a2, a2']
  obtain ⟨α, hα⟩ := exists_isQuantumMutation a2 a2' 0 (Equiv.refl _) isMutation_a2
  obtain ⟨β, hβ⟩ := exists_isQuantumMutation a2' a2 1 (Equiv.refl _) isMutation_a2'
  obtain ⟨ρ, hρ⟩ := exists_isQuantumRelabelling a2' a2 (Equiv.swap 0 1) QuantumXVarietySanity.a2'_d
    QuantumXVarietySanity.a2_d hσ
  have hX := QuantumXVarietySanity.mutationImage_a2_pentagon α.1.unop β.1.unop hα.2.1
    (fun j => (hα.2.2.2 j).1) hβ.2.1 fun j => (hβ.2.2.2 j).1
  have hD : ∀ y, pullbackD α (pullbackD β (pullbackD α (pullbackD β (pullbackD α y)))) =
      relabelEquiv a2 a2' (Equiv.swap 0 1) hσ' hd y := fun y => by
    rw [pullbackD_eq_doubleMutation hα rfl hε, pullbackD_eq_doubleMutation hβ rfl hε',
      pullbackD_eq_doubleMutation hα rfl hε, pullbackD_eq_doubleMutation hβ rfl hε',
      pullbackD_eq_doubleMutation hα rfl hε]
    exact QuantumDouble.doubleMutation_pentagon a2 a2' a2 a2' a2 a2' (by decide) rfl hε rfl hε' rfl
      hε rfl hε' rfl hε (by simp [a2]) (by simp [a2]) hσ' hd y
  refine ⟨a2', α, _, hα, ⟨a2, β, _, hβ, ⟨a2', α, _, hα, ⟨a2, β, _, hβ, ⟨a2', α, ρ, hα, ?_, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, ?_⟩
  · exact hρ
  · obtain ⟨h6, h6'⟩ := pullback_six α β ρ
    refine hom_ext ?_ ?_ fun j => ?_
    · rw [h6, hρ.2.1, hα.2.1, hβ.2.1, hα.2.1, hβ.2.1, hα.2.1, pullback_one.1]
    · rw [h6', hρ.2.2.1, hα.2.2.1, hβ.2.2.1, hα.2.2.1, hβ.2.2.1, hα.2.2.1, pullback_one.2]
    · obtain ⟨j, rfl⟩ := (Equiv.swap (0 : Fin 2) 1).surjective j
      refine ⟨?_, ?_, ?_⟩
      · rw [h6, (hρ.2.2.2 j).1, pullback_one.1]
        fin_cases j
        · exact hX.1
        · exact hX.2
      · rw [h6', (hρ.2.2.2 j).2.1, hD, pullback_one.2,
          ← relabelEquiv_X a2 a2' (Equiv.swap 0 1) hσ' hd, Equiv.swap_apply_self]
      · rw [h6', (hρ.2.2.2 j).2.2, hD, pullback_one.2,
          ← relabelEquiv_B a2 a2' (Equiv.swap 0 1) hσ' hd, Equiv.swap_apply_self]

/-- One quantum mutation is not undone by the exchange of the names. -/
theorem not_isClusterTransformationMap_a2 :
    ¬ IsClusterTransformationMap a2 [0] (Equiv.swap 0 1) 1 := by
  rintro ⟨g, α, ρ, hα, hρ, h⟩
  obtain rfl : g = a2' := eq_of_isMutation hα.1 isMutation_a2
  have h1 : pullbackX ρ (Feed.SkewField.X a2 1) = Feed.SkewField.X a2' 0 := (hρ.2.2.2 0).1
  have h2 : pullbackX α (pullbackX ρ (Feed.SkewField.X a2 1)) = Feed.SkewField.X a2 1 :=
    congrArg (fun φ : quantumTori a2 ⟶ quantumTori a2 => pullbackX φ (Feed.SkewField.X a2 1)) h
  rw [h1, (pullback_a2 hα).1] at h2
  have h3 := QuantumXVarietySanity.a2_X_mul_X
  rw [← h2, mul_inv_cancel₀ (QuantumTorusCatSanity.X_ne_zero a2 0),
    inv_mul_cancel₀ (QuantumTorusCatSanity.X_ne_zero a2 0), mul_one] at h3
  exact absurd (QuantumTorusCatSanity.qRoot_zpow_injective a2 ((zpow_zero _).trans h3))
    (by norm_num)

/-- The quantum mutation of the double in the direction `0` of the feed of type `A₂`, on the
generators `X`. -/
theorem pullbackD_X_a2 {φ : quantumTori a2 ⟶ quantumTori a2'}
    (h : IsQuantumMutation a2 a2' 0 (Equiv.refl _) φ) :
    pullbackD φ (IsQuantumDouble.X a2' 0) = (IsQuantumDouble.X a2 0)⁻¹ ∧
      pullbackD φ (IsQuantumDouble.X a2' 1) = IsQuantumDouble.X a2 1 *
        (1 + qRoot (doubleFeed a2) * IsQuantumDouble.X a2 0) := by
  refine ⟨(h.2.2.2 0).2.1.trans (if_pos rfl), (h.2.2.2 1).2.1.trans ?_⟩
  rw [QuantumXVarietySanity.mutationImage_of_ne a2 _ _ (by decide : (1 : Fin 2) ≠ 0),
    QuantumXVarietySanity.lcmD_div_d_of_d_eq_one a2 QuantumXVarietySanity.a2_d 0, pow_one,
    show a2.ε 1 0 = -1 from rfl, QuantumXVarietySanity.mutationFactor_neg_one]

/-- The exchange of the names turns the mutation in the direction `0` of the feed of type `A₂` into
the one in the direction `1`. -/
theorem isQuantumMutation_conj_a2 {α : quantumTori a2 ⟶ quantumTori a2'}
    {ρ : quantumTori a2' ⟶ quantumTori a2} (hα : IsQuantumMutation a2 a2' 0 (Equiv.refl _) α)
    (hρ : IsQuantumRelabelling a2' a2 (Equiv.swap 0 1) ρ) :
    IsQuantumMutation a2' a2 1 (Equiv.refl _) (ρ ≫ α ≫ ρ) := by
  have hX : ∀ y, pullbackX (ρ ≫ α ≫ ρ) y = pullbackX ρ (pullbackX α (pullbackX ρ y)) := fun _ => rfl
  have hD : ∀ y, pullbackD (ρ ≫ α ≫ ρ) y = pullbackD ρ (pullbackD α (pullbackD ρ y)) := fun _ => rfl
  have r0 := hρ.2.2.2 0
  have r1 := hρ.2.2.2 1
  rw [Equiv.swap_apply_left] at r0
  rw [Equiv.swap_apply_right] at r1
  have hN : Feed.QuantumTorus.lcmD a2' / a2'.d 1 = 1 :=
    QuantumXVarietySanity.lcmD_div_d_of_d_eq_one a2' QuantumXVarietySanity.a2'_d 1
  have h0 : a2'.ε 1 = ![1, 0] := by
    funext l
    fin_cases l <;> simp [a2']
  have h1 : (fun l => max (-a2'.ε 1 l) 0) = (0 : Fin 2 → ℤ) := by
    funext l
    fin_cases l <;> simp [a2']
  obtain ⟨p1, p2, p3, p4⟩ := pullback_a2 hα
  obtain ⟨d1, d2⟩ := pullbackD_X_a2 hα
  refine ⟨isMutation_a2', ?_, ?_, fun j => ?_⟩
  · rw [hX, hρ.2.1, hα.2.1, hρ.2.1]
  · rw [hD, hρ.2.2.1, hα.2.2.1, hρ.2.2.1]
  fin_cases j
  · refine ⟨?_, ?_, ?_⟩
    · refine (hX _).trans ?_
      rw [Equiv.refl_apply]
      change pullbackX ρ (pullbackX α (pullbackX ρ (Feed.SkewField.X a2 0))) = _
      rw [r1.1, p2, map_mul, map_add, map_one, map_mul, hρ.2.1, r0.1, r1.1]
      change _ = mutationImage a2' _ _ 1 0
      rw [QuantumXVarietySanity.mutationImage_of_ne a2' _ _ (by decide : (0 : Fin 2) ≠ 1), hN,
        pow_one, show a2'.ε 0 1 = -1 from rfl, QuantumXVarietySanity.mutationFactor_neg_one]
    · refine (hD _).trans ?_
      change pullbackD ρ (pullbackD α (pullbackD ρ (IsQuantumDouble.X a2 0))) = _
      rw [r1.2.1, d2, map_mul, map_add, map_one, map_mul, hρ.2.2.1, r0.2.1, r1.2.1]
      change _ = mutationImage a2' _ _ 1 0
      rw [QuantumXVarietySanity.mutationImage_of_ne a2' _ _ (by decide : (0 : Fin 2) ≠ 1), hN,
        pow_one, show a2'.ε 0 1 = -1 from rfl, QuantumXVarietySanity.mutationFactor_neg_one]
    · refine (hD _).trans ?_
      change pullbackD ρ (pullbackD α (pullbackD ρ (B a2 0))) = _
      rw [r1.2.2, p4, r0.2.2]
      change _ = mutationImageB a2' _ _ _ 1 0
      rw [QuantumDoubleSanity.mutationImageB_of_ne a2' _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        QuantumDoubleSanity.monomialB_single]
  · refine ⟨?_, ?_, ?_⟩
    · refine (hX _).trans ?_
      change pullbackX ρ (pullbackX α (pullbackX ρ (Feed.SkewField.X a2 1))) = _
      rw [r0.1, p1, map_inv₀, r1.1]
      exact (if_pos rfl).symm
    · refine (hD _).trans ?_
      change pullbackD ρ (pullbackD α (pullbackD ρ (IsQuantumDouble.X a2 1))) = _
      rw [r0.2.1, d1, map_inv₀, r1.2.1]
      exact (if_pos rfl).symm
    · refine (hD _).trans ?_
      change pullbackD ρ (pullbackD α (pullbackD ρ (B a2 1))) = _
      rw [r0.2.2, p3]
      simp only [map_mul, map_add, map_one, map_inv₀, hρ.2.2.1, r1.2.1, r0.2.2, r1.2.2]
      change _ = mutationImageB a2' _ _ _ 1 1
      rw [QuantumDoubleSanity.mutationImageB_self a2' _ _ _ 1
        (QuantumDoubleSanity.monomialB_add a2') (QuantumDoubleSanity.monomialB_neg a2'), hN,
        pow_one, h1, h0,
        QuantumDoubleSanity.monomialB_fin_two, QuantumDoubleSanity.monomialB_zero,
        QuantumDoubleSanity.monomialB_single, zpow_zero, zpow_one, mul_one, mul_one]

/-- The quantum mutation in the direction `0` of the feed of type `A₂`, followed by the exchange of
the two names, is an automorphism of order five. -/
theorem exists_orderOf_eq_five :
    ∃ a, IsClusterTransformationMap a2 [0] (Equiv.swap 0 1) a ∧ orderOf a = 5 := by
  obtain ⟨f₁, α, _, hα, ⟨f₂, β₁, _, hβ₁, ⟨f₃, α₁, _, hα₁, ⟨f₄, β₂, _, hβ₂, ⟨f₅, α₂, ρ, hα₂, hρ,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, e⟩ := pentagon_a2
  obtain rfl : f₁ = a2' := eq_of_isMutation hα.1 isMutation_a2
  obtain rfl : f₂ = a2 := eq_of_isMutation hβ₁.1 isMutation_a2'
  obtain rfl : f₃ = a2' := eq_of_isMutation hα₁.1 isMutation_a2
  obtain rfl : f₄ = a2 := eq_of_isMutation hβ₂.1 isMutation_a2'
  obtain rfl : f₅ = a2' := eq_of_isMutation hα₂.1 isMutation_a2
  have hβ := isQuantumMutation_conj_a2 hα hρ
  rw [eq_of_isQuantumMutation hα₁ hα, eq_of_isQuantumMutation hα₂ hα,
    eq_of_isQuantumMutation hβ₁ hβ, eq_of_isQuantumMutation hβ₂ hβ] at e
  have h5 : (α ≫ ρ) ≫ (α ≫ ρ) ≫ (α ≫ ρ) ≫ (α ≫ ρ) ≫ α ≫ ρ = 𝟙 (quantumTori a2) := by
    simp only [Category.assoc] at e ⊢
    exact e
  let a : QuantumAut a2 := ⟨α ≫ ρ, (α ≫ ρ) ≫ (α ≫ ρ) ≫ (α ≫ ρ) ≫ α ≫ ρ, h5, by
    simpa only [Category.assoc] using h5⟩
  have ha : IsClusterTransformationMap a2 [0] (Equiv.swap 0 1) a := ⟨a2', α, ρ, hα, hρ, rfl⟩
  have h1 : a * (a * (a * (a * a))) = 1 := Iso.ext (by
    simp only [Category.assoc] at h5
    refine Eq.trans ?_ h5
    change ((((α ≫ ρ) ≫ α ≫ ρ) ≫ α ≫ ρ) ≫ α ≫ ρ) ≫ α ≫ ρ = _
    simp only [Category.assoc])
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨a, ha, orderOf_eq_prime ?_ fun h => not_isClusterTransformationMap_a2 (h ▸ ha)⟩
  simpa only [pow_succ', pow_zero, mul_one] using h1

end TypeA2

section TypeB2

open Feed.QuantumTorus (b2)
open QuantumXVarietySanity (b2')

/-- The mutation in either direction of the feed of type `B₂`. -/
theorem isMutation_b2 (k : Fin 2) :
    b2.toRationalFeed.IsMutation b2'.toRationalFeed k (Equiv.refl _) := by
  refine ⟨fun _ => rfl, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
    fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [b2, b2', Feed.toRationalFeed]

/-- Multipliers other than `1`: for the feed of type `B₂` with `d = (1, 2)` the quantum mutation in
the direction `1` is made with `q_1 = q ^ (1 / 2)`, and the image of `X 0` has two factors. -/
theorem pullback_b2_one {φ : quantumTori b2 ⟶ quantumTori b2'}
    (h : IsQuantumMutation b2 b2' 1 (Equiv.refl _) φ) :
    pullbackX φ (Feed.SkewField.X b2' 0) =
        Feed.SkewField.X b2 0 * ((1 + qRoot b2 * (Feed.SkewField.X b2 1)⁻¹)⁻¹ *
          (1 + qRoot b2 ^ 3 * (Feed.SkewField.X b2 1)⁻¹)⁻¹) ∧
      pullbackD φ (B b2' 1) =
        (1 + qRoot (doubleFeed b2) * (IsQuantumDouble.X b2 1 * (B b2 0)⁻¹)) *
          (1 + qRoot (doubleFeed b2) * IsQuantumDouble.X b2 1)⁻¹ * ((B b2 1)⁻¹ * B b2 0) := by
  refine ⟨(h.2.2.2 0).1.trans QuantumXVarietySanity.mutationImage_b2_one.2,
    (h.2.2.2 1).2.2.trans ?_⟩
  have h1 : b2.ε 1 = ![-1, 0] := by
    funext l
    fin_cases l <;> simp [b2]
  have h2 : (fun l => max (-b2.ε 1 l) 0) = ![1, 0] := by
    funext l
    fin_cases l <;> simp [b2]
  rw [QuantumDoubleSanity.mutationImageB_self b2 _ _ _ 1 (QuantumDoubleSanity.monomialB_add b2)
      (QuantumDoubleSanity.monomialB_neg b2), h2, h1, QuantumDoubleSanity.monomialB_fin_two,
    QuantumDoubleSanity.monomialB_fin_two, QuantumDoubleSanity.monomialB_single,
    Feed.QuantumTorus.lcmD_b2, show 2 / b2.d 1 = 1 from rfl, pow_one, zpow_zero, zpow_one,
    zpow_neg_one, mul_one, mul_one]

/-- In the direction `0` it is made with `q_0 = q`, the square of `q ^ (1 / 2)`. -/
theorem pullback_b2_zero {φ : quantumTori b2 ⟶ quantumTori b2'}
    (h : IsQuantumMutation b2 b2' 0 (Equiv.refl _) φ) :
    pullbackX φ (Feed.SkewField.X b2' 1) =
        Feed.SkewField.X b2 1 * (1 + qRoot b2 ^ 2 * Feed.SkewField.X b2 0) ∧
      pullbackD φ (B b2' 0) =
        (1 + qRoot (doubleFeed b2) ^ 2 * (IsQuantumDouble.X b2 0 * B b2 1 ^ 2)) *
          (1 + qRoot (doubleFeed b2) ^ 2 * IsQuantumDouble.X b2 0)⁻¹ * (B b2 0)⁻¹ := by
  refine ⟨(h.2.2.2 1).1.trans QuantumXVarietySanity.mutationImage_b2_zero.2,
    (h.2.2.2 0).2.2.trans ?_⟩
  have h1 : b2.ε 0 = ![0, 2] := by
    funext l
    fin_cases l <;> simp [b2]
  have h2 : (fun l => max (-b2.ε 0 l) 0) = (0 : Fin 2 → ℤ) := by
    funext l
    fin_cases l <;> simp [b2]
  rw [QuantumDoubleSanity.mutationImageB_self b2 _ _ _ 0 (QuantumDoubleSanity.monomialB_add b2)
      (QuantumDoubleSanity.monomialB_neg b2), h2, h1, QuantumDoubleSanity.monomialB_fin_two,
    QuantumDoubleSanity.monomialB_zero, QuantumDoubleSanity.monomialB_single,
    Feed.QuantumTorus.lcmD_b2, show 2 / b2.d 0 = 2 from rfl, zpow_zero, one_mul, mul_one]
  norm_cast

end TypeB2

section ClassicalLimit

variable {I J : Type} [Finite I] [Finite J]

/-- At `q = 1`, and at a point with positive coordinates, the pullback by a composite of quantum
mutations and a relabelling has the values of the composite for the cluster `X`-variety. -/
theorem hasValue_of_isQuantumComposite [DecidableEq I] {D : Type*} [DivisionRing D]
    {S : Subring D} {θ : S →+* ℝ} (hloc : ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹)
    {g : Feed I} {σ : Equiv.Perm I} (ks : List I) :
    ∀ {f : Feed I} {φ : quantumTori f ⟶ quantumTori g} (Φ : f.SkewField →+* D) {x : I → ℝ},
      IsQuantumComposite g σ f ks φ → HasValue θ (Φ (qRoot f)) 1 → (∀ j, 0 < x j) →
        (∀ j, HasValue θ (Φ (Feed.SkewField.X f j)) (x j)) → ∀ j,
          HasValue θ (Φ (pullbackX φ (Feed.SkewField.X g (σ j)))) (xMutationRun f.ε ks x j) := by
  induction ks with
  | nil =>
    intro f φ Φ x hφ hq hx hX j
    rw [(hφ.2.2.2 j).1]
    exact hX j
  | cons k ks ih =>
    rintro f φ Φ x ⟨h, α, β, hα, hβ, rfl⟩ hq hx hX j
    have hε : h.ε = matrixMutation id f.ε k :=
      Matrix.ext (QuantumXVarietySanity.matrixMutation_of_isMutation hα.1)
    have key := ih (Φ.comp (pullbackX α)) (x := xMutationValue f.ε k x) hβ
      ((congrArg (HasValue θ · 1) (congrArg Φ hα.2.1)).mpr hq) (fun i => ?_) (fun i => ?_) j
    · rw [hε] at key
      exact key
    · unfold xMutationValue
      split_ifs
      · exact inv_pos.2 (hx k)
      · exact mul_pos (hx i) (zpow_pos (add_pos one_pos (zpow_pos (hx k) _)) _)
    · have e : Φ (pullbackX α (Feed.SkewField.X h i)) =
          mutationImage f (Φ (qRoot f)) (fun l => Φ (Feed.SkewField.X f l)) k i :=
        (congrArg Φ (hα.2.2.2 i).1).trans (QuantumDouble.map_mutationImage ..)
      exact (congrArg (HasValue θ · _) e).mpr
        (QuantumDouble.hasValue_mutationImage hloc f hq hX hx k i)

/-- **The classical limit.**  Let `x` be a point with positive coordinates.  The rational functions
on the quantum torus of `i` that are defined at `q = 1` and `x` form a local ring, and the
automorphism with the directions `ks` and the permutation `π` pulls `X j` back to one with the value
of the mutated coordinate `π j` of the cluster `X`-variety. -/
theorem exists_hasValue_of_isClusterTransformationMap [DecidableEq I] {i : Feed I} {ks : List I}
    {π : Equiv.Perm I} {a : QuantumAut i} (ha : IsClusterTransformationMap i ks π a) {x : I → ℝ}
    (hx : ∀ j, 0 < x j) :
    ∃ (S : Subring i.SkewField) (θ : S →+* ℝ),
      (∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹) ∧ HasValue θ (qRoot i) 1 ∧
        (∀ j, HasValue θ (Feed.SkewField.X i j) (x j)) ∧
          ∀ j, HasValue θ (pullbackX (Iso.hom a) (Feed.SkewField.X i j))
            (xMutationRun i.ε ks x (π j)) := by
  obtain ⟨S, θ, hq, hX, hloc⟩ := QuantumDouble.exists_hasValue i x
  refine ⟨S, θ, hloc, hq, hX, fun j => ?_⟩
  have h := hasValue_of_isQuantumComposite hloc ks (RingHom.id _) ha hq hx hX (π j)
  rwa [Equiv.symm_apply_apply] at h

/-- The classical limit of a quantum mutation of the double is the mutation of the symplectic
double. -/
theorem exists_hasValue_of_isQuantumMutation {I : Type} [Fintype I] [DecidableEq I] {f : Feed I}
    {g : Feed J} {k : I} {μ : I ≃ J} {φ : quantumTori f ⟶ quantumTori g}
    (h : IsQuantumMutation f g k μ φ) {b x : I → ℝ} (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 < x j) :
    ∃ (S : Subring (doubleFeed f).SkewField) (θ : S →+* ℝ),
      (∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹) ∧ HasValue θ (qRoot (doubleFeed f)) 1 ∧
        (∀ j, HasValue θ (B f j) (b j) ∧ HasValue θ (IsQuantumDouble.X f j) (x j)) ∧
          ∀ j, HasValue θ (pullbackD φ (B g (μ j)))
              ((Cluster.Feed.doubleMutation f.ε k (b, x)).1 j) ∧
            HasValue θ (pullbackD φ (IsQuantumDouble.X g (μ j)))
              ((Cluster.Feed.doubleMutation f.ε k (b, x)).2 j) := by
  obtain ⟨S, θ, hq, hX, hloc⟩ := QuantumDouble.exists_hasValue (doubleFeed f) (Sum.elim b x)
  have hB : ∀ j, HasValue θ (B f j) (b j) := fun j => hX (Sum.inl j)
  have hX' : ∀ j, HasValue θ (IsQuantumDouble.X f j) (x j) := fun j => hX (Sum.inr j)
  refine ⟨S, θ, hloc, hq, fun j => ⟨hB j, hX' j⟩, fun j => ?_⟩
  rw [(h.2.2.2 j).2.2, (h.2.2.2 j).2.1]
  refine ⟨?_, QuantumDouble.hasValue_mutationImage hloc f hq hX' hx k j⟩
  have hm := QuantumDouble.hasValue_monomialB hloc (fun j => (hb j).ne') hB
  rw [← QuantumDoubleSanity.mutationImageB_one f b x (fun l => (hb l).ne') k]
  change HasValue θ _ (mutationImageB f 1 (fun a => ∏ l, b l ^ a l) x k j)
  unfold mutationImageB mutationFactorB
  have hq' := hq.pow (Feed.QuantumTorus.lcmD f / f.d k)
  split_ifs
  · refine ((HasValue.one.add (hq'.mul ((hX' k).mul (hm _)))).mul
      (hloc _ _ (HasValue.one.add (hq'.mul (hX' k))) ?_)).mul (hm _)
    rw [one_pow, one_mul]
    exact (add_pos one_pos (hx k)).ne'
  · exact hm _

end ClassicalLimit

section Triangulations

open Cluster.MTriangulationQuiverSanity

/-- The label of the edge with a given vertex. -/
def label {F E : Type*} {side : F → Fin 3 → E} (v : InnerVertex side 2) : E :=
  Quot.lift (midEdge side) (midEdge_glued side) v.1

/-- An inner vertex is determined by its edge. -/
theorem label_injective {F E : Type*} {side : F → Fin 3 → E} :
    Function.Injective (label (side := side)) := by
  rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩ h
  refine Subtype.ext ?_
  rcases glued_of_midEdge side a b h with rfl | h
  · rfl
  · exact Quot.sound h

/-- The edge of an inner vertex is on two sides. -/
theorem exists_sides {F E : Type*} {side : F → Fin 3 → E} (v : InnerVertex side 2) :
    ∃ p q : F × Fin 3, p ≠ q ∧ side p.1 p.2 = label v ∧ side q.1 q.2 = label v := by
  obtain ⟨⟨⟨f, p⟩⟩, hv⟩ := v
  obtain ⟨k, hk, hw⟩ := (by decide +kernel : ∀ p : TriangleVertex 2, ∃ k : Fin 3,
    (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k ∧ faceWeight p (k + 2) = 0) p
  obtain ⟨q, hne, hs⟩ := hv (f, p) rfl k hw
  have h : side f k = midEdge side (f, p) := by rw [midEdge, hk]
  exact ⟨q, (f, k), hne, hs.trans h, h⟩

/-- The vertex on an edge has the label of this edge. -/
theorem isOnEdge_iff {S F E : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E)
    (v : InnerVertex T.side 2) (e : E) : IsOnEdge T v e ↔ label v = e := by
  have key : ∀ (p : TriangleVertex 2) (k : Fin 3), faceWeight p (k + 2) = 0 →
      (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k := by decide +kernel
  have key' : ∀ p : TriangleVertex 2,
      faceWeight p ((if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) + 2) = 0 := by
    decide +kernel
  constructor
  · rintro ⟨f, k, p, rfl, hp, hv⟩
    rw [label, hv]
    exact congrArg (T.side f) (key p k hp)
  · rintro rfl
    obtain ⟨⟨⟨f, p⟩⟩, hv⟩ := v
    exact ⟨f, _, p, rfl, key' p, rfl⟩

/-- A vertex is on one edge only. -/
theorem eq_of_isOnEdge {S F E : Type*} [TopologicalSpace S] {T : Surface.IdealTriangulation S F E}
    {v : InnerVertex T.side 2} {e e' : E} (h : IsOnEdge T v e) (h' : IsOnEdge T v e') : e = e' :=
  ((isOnEdge_iff T v e).1 h).symm.trans ((isOnEdge_iff T v e').1 h')

section Flip

variable {S E : Type*} {F : Type} [TopologicalSpace S] [Fintype F] [DecidableEq F]
  {T T' : Surface.IdealTriangulation S F E} {e : E}

/-- The quantum mutation attached to a flip is unique. -/
theorem eq_of_isQuantumFlip
    {φ ψ : quantumTori (triangulationFeed T 2) ⟶ quantumTori (triangulationFeed T' 2)}
    (hφ : IsQuantumFlip T T' e φ) (hψ : IsQuantumFlip T T' e ψ) : φ = ψ := by
  obtain ⟨-, d, μ, hd, hμ, hφ⟩ := hφ
  obtain ⟨-, d', μ', hd', hμ', hψ⟩ := hψ
  obtain rfl : d = d' :=
    label_injective (((isOnEdge_iff T d e).1 hd).trans ((isOnEdge_iff T d' e).1 hd').symm)
  obtain rfl : μ = μ' := Equiv.ext fun v => by
    have h := (isOnEdge_iff T v _).2 rfl
    exact label_injective
      (((isOnEdge_iff T' _ _).1 (hμ v _ h)).trans ((isOnEdge_iff T' _ _).1 (hμ' v _ h)).symm)
  exact eq_of_isQuantumMutation hφ hψ

/-- The generator of the new diagonal is pulled back to the inverse of that of the old one. -/
theorem pullbackX_of_isQuantumFlip
    {φ : quantumTori (triangulationFeed T 2) ⟶ quantumTori (triangulationFeed T' 2)}
    (h : IsQuantumFlip T T' e φ) {v : InnerVertex T.side 2} {v' : InnerVertex T'.side 2}
    (hv : IsOnEdge T v e) (hv' : IsOnEdge T' v' e) :
    pullbackX φ (Feed.SkewField.X (triangulationFeed T' 2) v') =
      (Feed.SkewField.X (triangulationFeed T 2) v)⁻¹ := by
  obtain ⟨-, d, μ, hd, hμ, hφ⟩ := h
  obtain rfl : v = d :=
    label_injective (((isOnEdge_iff T v e).1 hv).trans ((isOnEdge_iff T d e).1 hd).symm)
  obtain rfl : v' = μ v := label_injective
    (((isOnEdge_iff T' v' e).1 hv').trans ((isOnEdge_iff T' _ e).1 (hμ v e hv)).symm)
  exact (hφ.2.2.2 v).1.trans (if_pos rfl)

/-- A triangulation is not a flip of itself. -/
theorem not_isQuantumFlip_self
    {φ : quantumTori (triangulationFeed T 2) ⟶ quantumTori (triangulationFeed T 2)} :
    ¬ IsQuantumFlip T T e φ := by
  rintro ⟨⟨f₁, k₁, f₂, k₂, hf, -, h⟩, -⟩
  exact Surface.IdealTriangulationMovesSanity.not_isDiagonalExchange_self_of_ne T hf h

/-- A flip has a quantum mutation when the feed of the new triangulation is the mutation of the
feed of the old one in the direction of the exchanged diagonal. -/
theorem exists_isQuantumFlip_iff : (∃ φ, IsQuantumFlip T T' e φ) ↔
    (∃ f₁ k₁ f₂ k₂, f₁ ≠ f₂ ∧ T.side f₁ k₁ = e ∧ T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) ∧
      ∃ d μ, IsOnEdge T d e ∧ (∀ v c, IsOnEdge T v c → IsOnEdge T' (μ v) c) ∧
        (triangulationFeed T 2).toRationalFeed.IsMutation (triangulationFeed T' 2).toRationalFeed
          d μ := by
  constructor
  · rintro ⟨φ, h, d, μ, hd, hμ, hφ⟩
    exact ⟨h, d, μ, hd, hμ, hφ.1⟩
  · rintro ⟨h, d, μ, hd, hμ, hm⟩
    obtain ⟨φ, hφ⟩ := exists_isQuantumMutation _ _ d μ hm
    exact ⟨φ, h, d, μ, hd, hμ, hφ⟩

end Flip

/-- Two labellings of sides with the same inner edges have the same inner vertices for `m = 2`. -/
theorem exists_equiv {F E : Type*} {side side' : F → Fin 3 → E}
    (h : Set.range (label (side := side)) = Set.range (label (side := side'))) :
    ∃ μ : InnerVertex side 2 ≃ InnerVertex side' 2, ∀ v, label (μ v) = label v := by
  refine ⟨(Equiv.ofInjective _ label_injective).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective _ label_injective).symm), fun v => ?_⟩
  exact congrArg Subtype.val ((Equiv.ofInjective _ label_injective).apply_symm_apply _)

/-- The pentagon after the exchange of the diagonal `02`, with the diagonals `13` and `03`. -/
def flipped : Fin 3 → Fin 3 → Fin 7 :=
  ![![1, 2, 5], ![5, 6, 0], ![6, 3, 4]]

/-- The new diagonal `13`. -/
def newDiagonal : InnerVertex flipped 2 :=
  ⟨Quot.mk _ (0, mid 2), inner_mid 0 2 (by decide +kernel)⟩

/-- The diagonal `03`, which stays. -/
def oldDiagonal : InnerVertex flipped 2 :=
  ⟨Quot.mk _ (2, mid 0), inner_mid 2 0 (by decide +kernel)⟩

theorem label_pentagon : Set.range (label (side := pentagon)) = {5, 6} := by
  ext e
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_sides v
    generalize label v = e at hp hq
    revert p q e
    decide +kernel
  · rintro (rfl | rfl)
    · exact ⟨diagonalOne, by decide +kernel⟩
    · exact ⟨diagonalTwo, by decide +kernel⟩

theorem label_flipped : Set.range (label (side := flipped)) = {5, 6} := by
  ext e
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_sides v
    generalize label v = e at hp hq
    revert p q e
    decide +kernel
  · rintro (rfl | rfl)
    · exact ⟨newDiagonal, by decide +kernel⟩
    · exact ⟨oldDiagonal, by decide +kernel⟩

/-- A quantum mutation is attached to the exchange of the diagonal `02` of the pentagon. -/
theorem exists_isQuantumFlip_pentagon :
    ∃ T' φ, IsQuantumFlip pentagonTriangulation T' (5 : Fin 7) φ := by
  obtain ⟨T', h, -⟩ := Surface.IdealTriangulationMovesSanity.exists_isDiagonalExchange_medians
    pentagonTriangulation (f₁ := 0) (k₁ := 2) (f₂ := 1) (k₂ := 0) (by decide) rfl
  have hs : T'.side = flipped := h.2.2.1.trans (by
    change Surface.flipSide pentagon 0 2 1 0 = flipped
    decide +kernel)
  refine ⟨T', ?_⟩
  obtain ⟨side', h1, h2, h3, h4⟩ := T'
  obtain rfl : side' = flipped := hs
  set T' : Surface.IdealTriangulation (Surface.IdealRealization pentagon) (Fin 3) (Fin 7) :=
    ⟨flipped, h1, h2, h3, h4⟩
  obtain ⟨μ, hμ⟩ := exists_equiv (label_pentagon.trans label_flipped.symm)
  have e1 : μ diagonalOne = newDiagonal :=
    label_injective ((hμ _).trans (by decide +kernel))
  have e2 : μ diagonalTwo = oldDiagonal :=
    label_injective ((hμ _).trans (by decide +kernel))
  have hall : ∀ v : InnerVertex pentagon 2, v = diagonalOne ∨ v = diagonalTwo := fun v => by
    rcases (label_pentagon ▸ Set.mem_range_self v : label v ∈ ({5, 6} : Set (Fin 7))) with h | h
    · exact Or.inl (label_injective (h.trans (by decide +kernel)))
    · exact Or.inr (label_injective (h.trans (by decide +kernel)))
  have H := exchange_eq pentagonTriangulation (midEdge pentagon) (midEdge_glued _)
    (glued_of_midEdge _)
  have H' := exchange_eq T' (midEdge flipped) (midEdge_glued _) (glued_of_midEdge _)
  have f12 : mTriangulationExchange pentagonTriangulation 2 diagonalOne diagonalTwo = 1 :=
    exchange_pentagon.1
  have f21 : mTriangulationExchange pentagonTriangulation 2 diagonalTwo diagonalOne = -1 :=
    exchange_pentagon.2.1
  have f11 : mTriangulationExchange pentagonTriangulation 2 diagonalOne diagonalOne = 0 :=
    exchange_pentagon.2.2
  have f22 : mTriangulationExchange pentagonTriangulation 2 diagonalTwo diagonalTwo = 0 := by
    rw [H diagonalTwo diagonalTwo (2, mid 0) (2, mid 0) rfl rfl]
    decide +kernel
  have g12 : mTriangulationExchange T' 2 newDiagonal oldDiagonal = -1 := by
    rw [H' newDiagonal oldDiagonal (0, mid 2) (2, mid 0) rfl rfl]
    decide +kernel
  have g21 : mTriangulationExchange T' 2 oldDiagonal newDiagonal = 1 := by
    rw [H' oldDiagonal newDiagonal (2, mid 0) (0, mid 2) rfl rfl]
    decide +kernel
  have g11 : mTriangulationExchange T' 2 newDiagonal newDiagonal = 0 := by
    rw [H' newDiagonal newDiagonal (0, mid 2) (0, mid 2) rfl rfl]
    decide +kernel
  have g22 : mTriangulationExchange T' 2 oldDiagonal oldDiagonal = 0 := by
    rw [H' oldDiagonal oldDiagonal (2, mid 0) (2, mid 0) rfl rfl]
    decide +kernel
  have hne : diagonalTwo ≠ diagonalOne := fun h => by
    have h' := congrArg label h
    revert h'
    decide +kernel
  have hmut : (triangulationFeed pentagonTriangulation 2).toRationalFeed.IsMutation
      (triangulationFeed T' 2).toRationalFeed diagonalOne μ := by
    refine ⟨fun _ => rfl, fun a b hab => ?_, fun a b ha hb _ => ?_, fun a b ha hb hlt => ?_⟩
    · change mTriangulationExchange T' 2 (μ a) (μ b) =
        -mTriangulationExchange pentagonTriangulation 2 a b
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
        simp_all
    · obtain rfl := (hall a).resolve_left ha
      obtain rfl := (hall b).resolve_left hb
      change mTriangulationExchange T' 2 (μ _) (μ _) =
        mTriangulationExchange pentagonTriangulation 2 _ _
      rw [e2, g22, f22]
    · obtain rfl := (hall a).resolve_left ha
      obtain rfl := (hall b).resolve_left hb
      change 0 < mTriangulationExchange pentagonTriangulation 2 _ _ *
        mTriangulationExchange pentagonTriangulation 2 _ _ at hlt
      rw [f21, f12] at hlt
      norm_num at hlt
  obtain ⟨φ, hφ⟩ := exists_isQuantumMutation (triangulationFeed pentagonTriangulation 2)
    (triangulationFeed T' 2) diagonalOne μ hmut
  exact ⟨φ, ⟨0, 2, 1, 0, by decide, rfl, h⟩, diagonalOne, μ,
    (isOnEdge_iff _ _ _).2 (by decide +kernel),
    fun v c h => (isOnEdge_iff _ _ _).2 ((hμ v).trans ((isOnEdge_iff _ _ _).1 h)), hφ⟩

/-- The exchange of the diagonal `02` of the pentagon has a quantum mutation, and it is not a flip
of the other diagonal. -/
theorem exists_isQuantumFlip_pentagon_not_other :
    ∃ T', (∃ φ, IsQuantumFlip pentagonTriangulation T' (5 : Fin 7) φ) ∧
      ¬ ∃ φ, IsQuantumFlip pentagonTriangulation T' (6 : Fin 7) φ := by
  obtain ⟨T', φ, hφ⟩ := exists_isQuantumFlip_pentagon
  refine ⟨T', ⟨φ, hφ⟩, ?_⟩
  rintro ⟨ψ, ⟨g₁, l₁, g₂, l₂, hg, h6, h'⟩, -⟩
  obtain ⟨⟨f₁, k₁, f₂, k₂, hf, h5, h⟩, -⟩ := hφ
  have hs := h.2.2.1.symm.trans h'.2.2.1
  have h5' := h.2.1
  have h6' := h'.2.1
  change pentagon _ _ = _ at h5 h6
  change pentagon _ _ = pentagon _ _ at h5' h6'
  change Surface.flipSide pentagon _ _ _ _ = Surface.flipSide pentagon _ _ _ _ at hs
  clear h h' φ ψ T'
  have key : ∀ f k, (pentagon f k = 5 → f = 0 ∧ k = 2 ∨ f = 1 ∧ k = 0) ∧
      (pentagon f k = 6 → f = 1 ∧ k = 2 ∨ f = 2 ∧ k = 0) := by decide +kernel
  have h5'' := h5'.symm.trans h5
  have h6'' := h6'.symm.trans h6
  rcases (key _ _).1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (key _ _).1 h5'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (key _ _).2 h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (key _ _).2 h6'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact hf rfl | exact hg rfl | exact absurd hs (by decide +kernel)

/-- The vertices of a triangulation without boundary are the points of the surface at the small
vertices of the faces.  The corners of the faces, which lie at the punctures, are not among them. -/
theorem exists_equiv_smallVertices {S F E : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (m : ℕ)
    (h : ∀ f k, ∃ q : F × Fin 3, q ≠ (f, k) ∧ T.side q.1 q.2 = T.side f k) :
    ∃ e : InnerVertex T.side m ≃ T.smallVertices m, ∀ (v : InnerVertex T.side m) (a : _),
      v.1 = Quot.mk _ a → e v = T.smallVertex a.1 a.2.toSmallVertex := by
  let g : InnerVertex T.side m → T.smallVertices m := fun v =>
    Quot.lift (fun a : F × TriangleVertex m => T.smallVertex a.1 a.2.toSmallVertex)
      (fun a b hab => (smallVertex_eq_iff T a b).2 (Or.inr hab)) v.1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩ hab
      refine Subtype.ext ?_
      rcases (smallVertex_eq_iff T a b).1 hab with rfl | hab
      · rfl
      · exact Quot.sound hab
    · rintro ⟨_, ⟨f, s⟩, rfl⟩
      have hs := s.2
      refine ⟨⟨Quot.mk _ (f, .of (s.1 0) (s.1 2) (s.1 1)
        ⟨by omega, (s.1 0).2, (s.1 2).2, (s.1 1).2⟩), fun a _ k _ => h a.1 k⟩, ?_⟩
      refine congrArg (T.smallVertex f) (Subtype.ext (funext fun k => ?_))
      fin_cases k <;> rfl
  refine ⟨.ofBijective g hg, ?_⟩
  rintro ⟨v, hv⟩ a rfl
  rfl

/-- The feed of the pentagon is of type `A₂`. -/
theorem triangulationFeed_pentagon :
    (triangulationFeed pentagonTriangulation 2).ε diagonalOne diagonalTwo = 1 ∧
      (triangulationFeed pentagonTriangulation 2).ε diagonalTwo diagonalOne = -1 ∧
      ∀ v, (triangulationFeed pentagonTriangulation 2).d v = 1 :=
  ⟨exchange_pentagon.1, exchange_pentagon.2.1, fun _ => rfl⟩

/-- The two diagonals of the pentagon. -/
theorem isPentagon_pentagon : IsPentagon pentagonTriangulation diagonalOne diagonalTwo :=
  ⟨fun h => absurd (congrArg label h) (by decide +kernel), id, Function.injective_id,
    ⟨mid 2, mid 0, rfl, Quot.sound vertexGlued_pentagon⟩,
    mid 2, mid 0, (Quot.sound ⟨2, 0, by decide +kernel⟩ :
      Quot.mk (VertexGlued pentagon 2) ((1 : Fin 3), mid 2) = Quot.mk _ (2, mid 0)).symm, rfl⟩

variable {S F E : Type*} [TopologicalSpace S] {T : Surface.IdealTriangulation S F E}
  {d d' : InnerVertex T.side 2}

/-- The two diagonals play the same part. -/
theorem isPentagon_symm (h : IsPentagon T d d') : IsPentagon T d' d := by
  obtain ⟨hd, f, hf, ⟨p, r, hp, hr⟩, p', r', hp', hr'⟩ := h
  exact ⟨hd.symm, f ∘ Fin.rev, hf.comp Fin.rev_injective, ⟨r', p', hr', hp'⟩, r, p, hr, hp⟩

/-- That the two diagonals are different follows from the position of the three faces. -/
theorem isPentagon_iff : IsPentagon T d d' ↔ ∃ f : Fin 3 → F, Function.Injective f ∧
    (∃ p r, d.1 = Quot.mk _ (f 0, p) ∧ d.1 = Quot.mk _ (f 1, r)) ∧
      ∃ p r, d'.1 = Quot.mk _ (f 1, p) ∧ d'.1 = Quot.mk _ (f 2, r) := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  obtain ⟨f, hf, ⟨p, r, hp, hr⟩, -, s, -, hs⟩ := h
  have key : ∀ (g : F) (q : TriangleVertex 2), d.1 = Quot.mk _ (g, q) → ∃ k, T.side g k = label d :=
    fun g q hq => ⟨_, (congrArg (Quot.lift (midEdge T.side) (midEdge_glued T.side)) hq).symm⟩
  obtain ⟨k₀, h₀⟩ := key _ _ hp
  obtain ⟨k₁, h₁⟩ := key _ _ hr
  obtain ⟨k₂, h₂⟩ := key _ _ hs
  rcases T.side_le_two (f 0, k₀) (f 1, k₁) (f 2, k₂) (h₀.trans h₁.symm) (h₁.trans h₂.symm) with
    e | e | e <;> exact absurd (hf (congrArg Prod.fst e)) (by decide)

/-- A pentagon has three faces. -/
theorem three_le_card_of_isPentagon [Fintype F] (h : IsPentagon T d d') : 3 ≤ Fintype.card F := by
  obtain ⟨-, f, hf, -⟩ := h
  simpa using Fintype.card_le_of_injective f hf

/-- The sphere with three punctures, with two faces, has no pentagon. -/
theorem not_isPentagon_threeSphere (d d' : InnerVertex threeSphere 2) :
    ¬ IsPentagon threeSphereTriangulation d d' := fun h => by
  simpa using three_le_card_of_isPentagon h

end Triangulations

section SquareAndTorus

open Cluster.MTriangulationQuiverSanity (exchange_eq midEdge midEdge_glued glued_of_midEdge mid
  inner_mid exchange_threeSphere threeSphereTriangulation)
open GarsideBaxter.SeedQuiverSanity (square squareSurface torus torusSurface)

/-- The middle of an edge of the torus with one puncture. -/
def torusEdge (i : Fin 3) : InnerVertex torus 2 :=
  ⟨Quot.mk _ (0, mid i), inner_mid 0 i (by revert i; decide +kernel)⟩

/-- The feed of the torus with one puncture for `m = 2`: its indices are the three edges, so that
there is none at the puncture, and the arrows of the two faces add up. -/
theorem triangulationFeed_torus :
    Function.Bijective torusEdge ∧ ∀ i j,
      (triangulationFeed torusSurface 2).ε (torusEdge i) (torusEdge j) =
        !![0, -2, 2; 2, 0, -2; -2, 2, 0] i j := by
  have hl : ∀ i, label (torusEdge i) = i := by decide +kernel
  refine ⟨⟨fun i j h => (hl i).symm.trans ((congrArg label h).trans (hl j)),
    fun v => ⟨label v, label_injective (hl _)⟩⟩, fun i j => ?_⟩
  have H := exchange_eq torusSurface (midEdge torus) (midEdge_glued _) (glued_of_midEdge _)
  refine (H (torusEdge i) (torusEdge j) (0, mid i) (0, mid j) rfl rfl).trans ?_
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The feed of the sphere with three punctures for `m = 2` has no arrows: those of its two faces
cancel. -/
theorem triangulationFeed_threeSphere : (triangulationFeed threeSphereTriangulation 2).ε = 0 :=
  Matrix.ext exchange_threeSphere

/-- The label of a vertex of the `3`-triangulation of the torus: a vertex on an edge is taken in the
face `0`. -/
def torusLabel (a : Fin 2 × TriangleVertex 3) : Fin 2 × TriangleVertex 3 :=
  if a.1 = 0 then a
  else if h : a.2.y = 0 then (0, .of a.2.z 0 a.2.x (by have := a.2.valid; omega))
  else if h : a.2.x = 0 then (0, .of 0 a.2.z a.2.y (by have := a.2.valid; omega))
  else if h : a.2.z = 0 then (0, .of a.2.y a.2.x 0 (by have := a.2.valid; omega))
  else a

theorem torusLabel_glued (a b : Fin 2 × TriangleVertex 3) (h : VertexGlued torus 3 a b) :
    torusLabel a = torusLabel b := by
  revert h a b
  unfold VertexGlued
  decide +kernel

theorem glued_of_torusLabel (a b : Fin 2 × TriangleVertex 3) (h : torusLabel a = torusLabel b) :
    a = b ∨ VertexGlued torus 3 a b := by
  revert h a b
  unfold VertexGlued
  decide +kernel

/-- Two points on each edge of the torus with one puncture and the centres of its two faces. -/
def torusPoint : Fin 8 → Fin 2 × TriangleVertex 3 :=
  ![(0, .of 2 0 1 (by decide)), (0, .of 1 0 2 (by decide)), (0, .of 0 1 2 (by decide)),
    (0, .of 0 2 1 (by decide)), (0, .of 1 2 0 (by decide)), (0, .of 2 1 0 (by decide)),
    (0, .of 1 1 1 (by decide)), (1, .of 1 1 1 (by decide))]

/-- The vertices at these points. -/
def torusVertex (i : Fin 8) : InnerVertex torus 3 :=
  ⟨Quot.mk _ (torusPoint i), fun a _ k _ => ⟨(a.1 + 1, k), fun h =>
    (by decide : ∀ f : Fin 2, f + 1 ≠ f) _ (congrArg Prod.fst h), rfl⟩⟩

/-- The feed of the torus with one puncture for `m = 3`: the indices are the two points on each edge
and the centres of the two faces, `3 ^ 2 - 1` in all, and none is at the puncture. -/
theorem triangulationFeed_torus_three :
    Function.Bijective torusVertex ∧ ∀ i j,
      (triangulationFeed torusSurface 3).ε (torusVertex i) (torusVertex j) =
        !![ 0,  0,  0, -1,  0,  1, -1,  1;
            0,  0, -1,  0,  1,  0,  1, -1;
            0,  1,  0,  0,  0, -1, -1,  1;
            1,  0,  0,  0, -1,  0,  1, -1;
            0, -1,  0,  1,  0,  0, -1,  1;
           -1,  0,  1,  0,  0,  0,  1, -1;
            1, -1,  1, -1,  1, -1,  0,  0;
           -1,  1, -1,  1, -1,  1,  0,  0] i j := by
  refine ⟨⟨fun i j h => ?_, fun ⟨v, hv⟩ => ?_⟩, fun i j => ?_⟩
  · exact (by decide +kernel : ∀ i j, torusLabel (torusPoint i) = torusLabel (torusPoint j) →
      i = j) i j (congrArg (fun v => Quot.lift torusLabel torusLabel_glued v.1) h)
  · obtain ⟨a, rfl⟩ := Quot.exists_rep v
    obtain ⟨i, hi⟩ := (by decide +kernel : ∀ a, ∃ i, torusLabel (torusPoint i) = torusLabel a) a
    refine ⟨i, Subtype.ext ?_⟩
    rcases glued_of_torusLabel _ _ hi with h | h
    exacts [congrArg (Quot.mk _) h, Quot.sound h]
  · have H := exchange_eq torusSurface torusLabel torusLabel_glued glued_of_torusLabel
    refine (H (torusVertex i) (torusVertex j) (torusPoint i) (torusPoint j) rfl rfl).trans ?_
    fin_cases i <;> fin_cases j <;> decide +kernel

/-- The label of a vertex of the `3`-triangulation of the square: a vertex on the diagonal is taken
in the face `0`. -/
def squareLabel (a : Fin 2 × TriangleVertex 3) : Fin 2 × TriangleVertex 3 :=
  if h : a.1 = 1 ∧ a.2.y = 0 then (0, .of a.2.x a.2.z 0 (by have := a.2.valid; omega)) else a

theorem squareLabel_glued (a b : Fin 2 × TriangleVertex 3) (h : VertexGlued square 3 a b) :
    squareLabel a = squareLabel b := by
  revert h a b
  unfold VertexGlued
  decide +kernel

theorem glued_of_squareLabel (a b : Fin 2 × TriangleVertex 3) (h : squareLabel a = squareLabel b) :
    a = b ∨ VertexGlued square 3 a b := by
  revert h a b
  unfold VertexGlued
  decide +kernel

/-- A point of the diagonal of the square, the centre of the face `0`, the other point of the
diagonal and the centre of the face `1`. -/
def squarePoint : Fin 4 → Fin 2 × TriangleVertex 3 :=
  ![(0, .of 2 1 0 (by decide)), (0, .of 1 1 1 (by decide)), (0, .of 1 2 0 (by decide)),
    (1, .of 1 1 1 (by decide))]

/-- The vertices at these points. -/
def squareVertex (i : Fin 4) : InnerVertex square 3 :=
  ⟨Quot.mk _ (squarePoint i), fun a ha k hk => by
    have h := congrArg (Quot.lift squareLabel squareLabel_glued) ha
    change squareLabel a = squareLabel (squarePoint i) at h
    clear ha
    revert i a k
    decide +kernel⟩

/-- The feed of the square for `m = 3`: the indices are the two points of the diagonal and the
centres of the two faces, and the points of the sides are left out.  The arrows form an oriented
cycle through the four of them, with none between the two points of the diagonal. -/
theorem triangulationFeed_square :
    Function.Bijective squareVertex ∧ ∀ i j,
      (triangulationFeed squareSurface 3).ε (squareVertex i) (squareVertex j) =
        !![0, 1, 0, -1; -1, 0, 1, 0; 0, -1, 0, 1; 1, 0, -1, 0] i j := by
  refine ⟨⟨fun i j h => ?_, fun ⟨v, hv⟩ => ?_⟩, fun i j => ?_⟩
  · exact (by decide +kernel : ∀ i j, squareLabel (squarePoint i) = squareLabel (squarePoint j) →
      i = j) i j (congrArg (fun v => Quot.lift squareLabel squareLabel_glued v.1) h)
  · obtain ⟨a, rfl⟩ := Quot.exists_rep v
    obtain ⟨i, hi⟩ := (by decide +kernel : ∀ a : Fin 2 × TriangleVertex 3,
      (∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 → ∃ q : Fin 2 × Fin 3, q ≠ (a.1, k) ∧
        square q.1 q.2 = square a.1 k) → ∃ i, squareLabel (squarePoint i) = squareLabel a)
      a (hv a rfl)
    refine ⟨i, Subtype.ext ?_⟩
    rcases glued_of_squareLabel _ _ hi with h | h
    exacts [congrArg (Quot.mk _) h, Quot.sound h]
  · have H := exchange_eq squareSurface squareLabel squareLabel_glued glued_of_squareLabel
    refine (H (squareVertex i) (squareVertex j) (squarePoint i) (squarePoint j) rfl rfl).trans ?_
    fin_cases i <;> fin_cases j <;> decide +kernel

end SquareAndTorus

section Moduli

open scoped Manifold ContDiff
open FockGoncharov FockGoncharov.FramedLocalSystemSanity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Finset S} {K : Type*} [Field K] {m : ℕ}
  {L L' L'' : FramedLocalSystem K m P}

/-- The members of the group preserve the marked points. -/
theorem mem_iff_of_mem {h : S ≃ₜ S} (hh : h ∈ Surface.markedDiffeoGroup o (P : Set S)) (x : S) :
    h x ∈ P ↔ x ∈ P := by
  have h1 : h '' (P : Set S) = P := hh.2
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy, e⟩ := h1.symm ▸ (Finset.mem_coe.2 hx)
    rwa [← h.injective e]
  · exact Finset.mem_coe.1 (h1 ▸ ⟨x, hx, rfl⟩)

/-- The result does not depend on the diffeomorphism in the mapping class. -/
theorem isIsomorphic_pushforward_of_mk_eq [T1Space S] (L : FramedLocalSystem K m P)
    {h h' : Surface.markedDiffeoGroup o (P : Set S)}
    (hP : ∀ x, (h : S ≃ₜ S) x ∈ P ↔ x ∈ P) (hP' : ∀ x, (h' : S ≃ₜ S) x ∈ P ↔ x ∈ P)
    (e : (QuotientGroup.mk h : Surface.MarkedMod o (P : Set S)) = QuotientGroup.mk h') :
    (L.pushforward h hP).IsIsomorphic (L.pushforward h' hP') := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Surface.MarkedMod.mk_eq_mk_iff.1 e
  have key := GarsideBaxter.isIsomorphic_pushforward_of_isotopy (fun t : unitInterval => F t)
    (hs.continuous.comp (f := fun x : unitInterval × S => ((x.1 : ℝ), x.2)) (by fun_prop))
    (fun t => mem_iff_of_mem (hF t)) L
  convert key using 2
  · exact h0.symm
  · exact h1.symm

/-- Every framed local system has an image. -/
theorem exists_isMappingClassImage (φ : Surface.MarkedMod o (P : Set S))
    (L : FramedLocalSystem K m P) : ∃ L', IsMappingClassImage φ L L' := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective φ
  exact ⟨_, h, mem_iff_of_mem h.2, rfl, 1, isIsomorphism_one _⟩

/-- The images are isomorphic. -/
theorem isIsomorphic_of_isMappingClassImage [T1Space S] {φ : Surface.MarkedMod o (P : Set S)}
    (h' : IsMappingClassImage φ L L') (h'' : IsMappingClassImage φ L L'') :
    L'.IsIsomorphic L'' := by
  obtain ⟨f, hf, rfl, η, hη⟩ := h'
  obtain ⟨g, hg, e, ζ, hζ⟩ := h''
  obtain ⟨ξ, hξ⟩ := isIsomorphic_pushforward_of_mk_eq L hf hg e.symm
  exact ⟨_, isIsomorphism_mul (isIsomorphism_mul (isIsomorphism_inv hη) hξ) hζ⟩

/-- The trivial class does nothing, up to isomorphism. -/
theorem isMappingClassImage_one_iff [T1Space S] :
    IsMappingClassImage (1 : Surface.MarkedMod o (P : Set S)) L L' ↔ L.IsIsomorphic L' := by
  have e : L.pushforward ((1 : Surface.markedDiffeoGroup o (P : Set S)) : S ≃ₜ S)
      (fun _ => Iff.rfl) = L := GarsideBaxter.pushforward_refl_eq L
  have h1 : IsMappingClassImage (1 : Surface.MarkedMod o (P : Set S)) L L :=
    ⟨1, fun _ => Iff.rfl, rfl, e.symm ▸ ⟨1, isIsomorphism_one L⟩⟩
  refine ⟨isIsomorphic_of_isMappingClassImage h1, ?_⟩
  rintro ⟨η, hη⟩
  obtain ⟨h, hP, e, ζ, hζ⟩ := h1
  exact ⟨h, hP, e, _, isIsomorphism_mul hζ hη⟩

/-- It is an action: the classes are composed as maps. -/
theorem isMappingClassImage_mul {φ ψ : Surface.MarkedMod o (P : Set S)}
    (h : IsMappingClassImage φ L L') (h' : IsMappingClassImage ψ L' L'') :
    IsMappingClassImage (ψ * φ) L L'' := by
  obtain ⟨f, hf, rfl, hη⟩ := h
  obtain ⟨g, hg, rfl, ζ, hζ⟩ := h'
  obtain ⟨ξ, hξ⟩ := GarsideBaxter.isIsomorphic_pushforward hη g hg
  refine ⟨g * f, fun x => (hg (f.1 x)).trans (hf x), rfl, _, isIsomorphism_mul (η := ξ) ?_ hζ⟩
  have e := GarsideBaxter.pushforward_trans_eq L f g hf hg
  rw [e] at hξ
  exact hξ

/-- The link with the action of the product of three groups on framed local systems: a mapping class
acts as the trivial elements of the Weyl groups and of the outer automorphisms with it. -/
theorem isMappingClassImage_iff_isGroupImage {φ : Surface.MarkedMod o (P : Set S)} :
    IsMappingClassImage φ L L' ↔
      ∃ (h : Surface.markedDiffeoGroup o (P : Set S)) (hP : ∀ x, (h : S ≃ₜ S) x ∈ P ↔ x ∈ P)
        (L₁ : FramedLocalSystem K m P), QuotientGroup.mk h = φ ∧
          GarsideBaxter.IsGroupImage h hP 1 false L L₁ ∧ L₁.IsIsomorphic L' := by
  constructor
  · rintro ⟨h, hP, e, hL⟩
    exact ⟨h, hP, _, e, ⟨_, ⟨rfl, fun _ => .of_forall fun _ =>
      ⟨fun _ => rfl, fun _ => hasRelativePosition_self _⟩⟩, rfl⟩, hL⟩
  · rintro ⟨h, hP, L₁, e, ⟨_, hw, rfl⟩, ζ, hζ⟩
    have h1 : GarsideBaxter.IsGroupImage (Homeomorph.refl S) (fun _ => Iff.rfl) 1 false
        (L.pushforward h hP) L₁ :=
      ⟨L₁, by rwa [GarsideBaxter.pushforward_refl_eq], rfl⟩
    obtain ⟨ξ, hξ⟩ := GarsideBaxter.GroupImageSanity.identity_isIsomorphic h1
    exact ⟨h, hP, e, _, isIsomorphism_mul hξ hζ⟩

section QuarterTurn

variable (w : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))

/-- The quarter turn is a diffeomorphism of the plane that preserves the orientation and the four
marked points. -/
theorem quarterTurn_mem :
    quarterTurn ∈ Surface.markedDiffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (fourPoints : Set ℂ) := by
  rw [Surface.MarkedMappingClassGroupSanity.mem_markedDiffeoGroup_plane_iff]
  refine ⟨contDiff_const.mul contDiff_id, contDiff_const.mul contDiff_id, fun z => ?_, ?_⟩
  · have h : HasFDerivAt quarterTurn (ContinuousLinearMap.mul ℝ ℂ Complex.I) z :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt
    rw [h.fderiv]
    change 0 < LinearMap.det (Algebra.lmul ℝ ℂ Complex.I)
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply]
    simp
  · ext x
    refine ⟨?_, fun hx => ⟨quarterTurn.symm x, ?_, quarterTurn.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (quarterTurn_mem_iff y).2 hy
    · exact (quarterTurn_mem_iff _).1 (by rwa [quarterTurn.apply_symm_apply])

open Classical in
/-- The class of the quarter turn moves the marked flag from `1` to `i`: the system `oneMarked`,
with the line `0` at `1` and the line `∞` at the other three points, goes to the system with the
line `0` at `i`, and not to itself. -/
theorem isMappingClassImage_quarterTurn :
    IsMappingClassImage (o := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
        (QuotientGroup.mk ⟨quarterTurn, quarterTurn_mem w⟩) oneMarked
        (constantSystem fun p => if (p : ℂ) = Complex.I then zero else infinity) ∧
      ¬ IsMappingClassImage (o := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
        (QuotientGroup.mk ⟨quarterTurn, quarterTurn_mem w⟩) oneMarked oneMarked := by
  have h1 : IsMappingClassImage (o := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (QuotientGroup.mk ⟨quarterTurn, quarterTurn_mem w⟩) oneMarked
      (constantSystem fun p => if (p : ℂ) = Complex.I then zero else infinity) := by
    refine ⟨_, quarterTurn_mem_iff, rfl, 1, fun x y γ => ?_, fun p => .of_forall fun z => ?_⟩
    · simp only [Pi.one_apply, one_mul, inv_one, mul_one]
      rfl
    · refine Eq.trans ?_ (one_smul _ _).symm
      have e : quarterTurn.symm p = 1 ↔ (p : ℂ) = Complex.I := by
        rw [quarterTurn.symm_apply_eq]
        simp [quarterTurn]
      exact if_congr e.symm rfl rfl
  have : PathConnectedSpace ↥((fourPoints : Set ℂ)ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((fourPoints.finite_toSet.countable).isPathConnected_compl_of_one_lt_rank (by simp))
  have (p : fourPoints) :
      Filter.NeBot (Filter.comap (Subtype.val : ↥((fourPoints : Set ℂ)ᶜ) → ℂ) (nhds (p : ℂ))) :=
    mem_closure_iff_comap_neBot.1 (((fourPoints.finite_toSet.countable).dense_compl ℂ) (p : ℂ))
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨A, hA⟩ := exists_smul_of_isIsomorphic (isIsomorphic_of_isMappingClassImage h1 h)
  have e1 := hA ⟨1, by simp⟩
  have e2 := hA ⟨-1, by simp⟩
  have hI : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  have hI' : (-1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  rw [if_pos rfl, if_neg hI] at e1
  rw [if_neg (by norm_num), if_neg hI'] at e2
  exact infinity_ne_zero (e2.trans e1.symm)

end QuarterTurn

end Moduli

end FurtherTheorems.QuantumModularAction.Sanity
