/-
Oriented surfaces with one boundary circle and a base point on it.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.AlgebraicTopology.SingularChain
import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Surface.Basic
import Canon.Surface.MappingClassGroup
import Canon.TopManifold.RelativeFundamentalClass
import Canon.TopManifold.SimplicialVolume
import Canon.Topology.IsotopyClasses
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# The surface `Σ_{g,1}`

This file fixes the data of a compact connected oriented surface `Σ` of genus `g` with one
boundary circle and a base point `*` on the circle, with the groups attached to it that enter the
theory of homology cylinders: `π = π₁(Σ, *)`, `H = H₁(Σ; ℤ)` with the intersection form, the
mapping class group, and the Johnson homomorphisms of automorphisms of the nilpotent quotients
of `π`.

## Main definitions

* `Surface.OneBoundary g`: the surface with its orientation and base point.
* `Surface.OneBoundary.homeoGroup S`: those homeomorphisms.
* `Surface.OneBoundary.boundaryStabilizer S`: the automorphisms of `π` fixing the boundary loop.
* `Surface.OneBoundary.piMap S`: the action `[φ] ↦ φ_*` of mapping classes on `π`, with values in
  the automorphisms fixing the boundary loop.
* `Surface.OneBoundary.MappingClassGroup S`: isotopy classes of orientation preserving
  homeomorphisms fixing the boundary pointwise.
* `Surface.OneBoundary.mappingClass S φ`: the class of such a homeomorphism.
* `Surface.OneBoundary.InJohnsonTerm S k φ`: `φ` acts trivially on `π ⧸ Γ_{k+1} π`.
* `Surface.OneBoundary.IsJohnsonHom S k σ τ`: `τ` is the homomorphism `x ↦ σ(x) x⁻¹` of the
  automorphism `σ` of `π ⧸ Γ_{k+2} π`.
* `Surface.OneBoundary.IsIntersectionForm S ω`: `ω` is the intersection form on `H`.
* `Surface.OneBoundary.IsJohnsonTensor S b k σ t`: `t ∈ H ⊗ L` is the Johnson homomorphism of
  `σ` read by the intersection form and the canonical isomorphism with the free Lie ring.
-/

open CategoryTheory AlgebraicTopology TopManifold Opposite Simplicial
open scoped TensorProduct

noncomputable section

namespace Surface

/-- A compact connected oriented surface `Σ = Σ_{g,1}` of genus `g` with one boundary circle,
pointed at a base point `*` on the circle, at which `π = π₁(Σ, *)` is taken.  The topological type
is `Surface.IsOfType`; the orientation is given by its fundamental class in `H₂(Σ, ∂Σ; ℤ)`, a
class which restricts to a local orientation at every interior point.

See more: garoufalidis-levine-tree-level-invariants p.6
See more: garoufalidis-levine-tree-level-invariants p.7
Convention: a topological surface; the orientation is carried by the relative fundamental class in singular homology; the base point on the boundary is that of p.7, the circle being connected none matters. -/
structure OneBoundary (g : ℕ) where
  /-- The underlying space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  /-- It is a surface of genus `g` with one boundary circle and no puncture. -/
  isOfType : IsOfType carrier g 1 0
  /-- The fundamental class in `H₂(Σ, ∂Σ; ℤ)`. -/
  fundamentalClass :
    relativeHomology ℤ (Set.univ : Set carrier) (manifoldBoundary 2 carrier) (Set.subset_univ _) 2
  /-- It is the fundamental class of an orientation. -/
  exists_orientation : ∃ μ, IsRelativeFundamentalClass μ fundamentalClass
  /-- The base point. -/
  basepoint : carrier
  /-- The base point lies on the boundary circle. -/
  basepoint_mem : basepoint ∈ manifoldBoundary 2 carrier

instance {g : ℕ} (S : OneBoundary g) : TopologicalSpace S.carrier :=
  S.topologicalSpace

namespace OneBoundary

variable {g : ℕ} (S : OneBoundary g)

/-- The boundary circle `∂Σ`. -/
abbrev boundary : Set S.carrier :=
  manifoldBoundary 2 S.carrier

/-- The homology class in `H` of an element of `π`, the Hurewicz homomorphism. -/
def homologyClass (x : FundamentalGroup S.carrier S.basepoint) :
    (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint (Additive.ofMul x)

/-- The map on `H₂(Σ, ∂Σ; ℤ)` induced by a self-map of the pair `(Σ, ∂Σ)`. -/
def relMap (f : C(S.carrier, S.carrier)) (hf : Set.MapsTo f S.boundary S.boundary) :
    relativeHomology ℤ (Set.univ : Set S.carrier) S.boundary (Set.subset_univ _) 2 ⟶
      relativeHomology ℤ (Set.univ : Set S.carrier) S.boundary (Set.subset_univ _) 2 :=
  relativeHomology.map ℤ f (Set.subset_univ _) (Set.subset_univ _) (Set.mapsTo_univ _ _) hf 2

/-- The induced map of the identity is the identity. -/
theorem relMap_id (h : Set.MapsTo (ContinuousMap.id S.carrier) S.boundary S.boundary) :
    S.relMap (ContinuousMap.id S.carrier) h = 𝟙 _ :=
  relativeHomology.map_id ℤ _ _ h 2

/-- The induced map of a composite is the composite of the induced maps. -/
theorem relMap_comp (f f' : C(S.carrier, S.carrier)) (hf : Set.MapsTo f S.boundary S.boundary)
    (hf' : Set.MapsTo f' S.boundary S.boundary) :
    S.relMap (f'.comp f) (hf'.comp hf) = S.relMap f hf ≫ S.relMap f' hf' :=
  relativeHomology.map_comp ℤ f f' _ _ _ (Set.mapsTo_univ _ _) hf (Set.mapsTo_univ _ _) hf' 2

/-- A map fixing the boundary pointwise maps it into itself. -/
theorem mapsTo_boundary {f : S.carrier ≃ₜ S.carrier} (hf : f ∈ Homeomorph.fixing S.boundary) :
    Set.MapsTo (f : C(S.carrier, S.carrier)) S.boundary S.boundary := by
  intro x hx
  have h : f x = x := hf x hx
  exact (show (f : C(S.carrier, S.carrier)) x = x from h).symm ▸ hx

/-- The orientation preserving self-homeomorphisms of `Σ` which fix the boundary pointwise, as a
subgroup of the group of self-homeomorphisms: preserving the orientation is preserving the
fundamental class.

See more: garoufalidis-levine-tree-level-invariants p.6
Convention: homeomorphisms, where the source's mapping classes may also be given by diffeomorphisms; every point of ∂Σ is fixed and the fundamental class in H₂(Σ, ∂Σ; ℤ) is preserved. -/
def homeoGroup : Subgroup (S.carrier ≃ₜ S.carrier) where
  carrier := {φ | ∃ h : φ ∈ Homeomorph.fixing S.boundary,
    (S.relMap (φ : C(S.carrier, S.carrier)) (S.mapsTo_boundary h)).hom S.fundamentalClass =
      S.fundamentalClass}
  one_mem' := by
    refine ⟨one_mem _, ?_⟩
    exact congrArg (fun F => F.hom S.fundamentalClass) (S.relMap_id fun _ hx => hx)
  mul_mem' := by
    rintro f f' ⟨hf, ef⟩ ⟨hf', ef'⟩
    refine ⟨mul_mem hf hf', ?_⟩
    refine (congrArg (fun F => F.hom S.fundamentalClass)
      (S.relMap_comp (f' : C(S.carrier, S.carrier)) (f : C(S.carrier, S.carrier))
        (S.mapsTo_boundary hf') (S.mapsTo_boundary hf))).trans ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ef', ef]
  inv_mem' := by
    rintro f ⟨hf, ef⟩
    refine ⟨inv_mem hf, ?_⟩
    conv_lhs => rw [← ef]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← relMap_comp]
    have h : ((f⁻¹ : S.carrier ≃ₜ S.carrier) : C(S.carrier, S.carrier)).comp
        (f : C(S.carrier, S.carrier)) = ContinuousMap.id S.carrier := by
      ext x
      exact f.symm_apply_apply x
    simp only [h, relMap_id]
    rfl

/-- The mapping class group `Mod_{g,1}`: the orientation preserving homeomorphisms of `Σ` fixing
`∂Σ` pointwise, modulo those isotopic to the identity through such homeomorphisms.

See more: garoufalidis-levine-tree-level-invariants p.6
Convention: homeomorphisms and topological isotopy relative to the boundary, in place of diffeomorphisms and smooth isotopy (classically the same group for surfaces); the group law is composition on Mathlib's quotient group, isotopicToOne being a normal subgroup by an instance. -/
abbrev MappingClassGroup : Type :=
  S.homeoGroup ⧸ Homeomorph.isotopicToOne S.homeoGroup

/-- The class `[φ]` of a homeomorphism in the mapping class group. -/
def mappingClass (φ : S.homeoGroup) : S.MappingClassGroup :=
  QuotientGroup.mk φ

/-- The endomorphism of `π` induced by a homeomorphism fixing the boundary: the base point is
fixed. -/
def loopMap (φ : S.homeoGroup) :
    FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint :=
  FundamentalGroup.mapOfEq ((φ : S.carrier ≃ₜ S.carrier) : C(S.carrier, S.carrier))
    (φ.2.1 S.basepoint S.basepoint_mem)

/-- The image of the class of a loop is the class of the loop composed with the homeomorphism. -/
theorem loopMap_mk (φ : S.homeoGroup) (γ : Path S.basepoint S.basepoint) :
    S.loopMap φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γ.map (φ : S.carrier ≃ₜ S.carrier).continuous).cast
          (φ.2.1 S.basepoint S.basepoint_mem).symm
          (φ.2.1 S.basepoint S.basepoint_mem).symm)) := by
  rw [loopMap, FundamentalGroup.mapOfEq_apply]
  rfl

/-- The identity induces the identity. -/
theorem loopMap_one : S.loopMap 1 = MonoidHom.id _ := by
  ext x
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  exact (S.loopMap_mk 1 γ).trans (congrArg _ (congrArg _ (Path.ext rfl)))

/-- A product induces the composite. -/
theorem loopMap_mul (φ ψ : S.homeoGroup) :
    S.loopMap (φ * ψ) = (S.loopMap φ).comp (S.loopMap ψ) := by
  ext x
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  exact (S.loopMap_mk (φ * ψ) γ).trans ((congrArg _ (congrArg _ (Path.ext rfl))).trans
    ((S.loopMap_mk φ _).symm.trans (congrArg _ (S.loopMap_mk ψ γ).symm)))

/-- A homeomorphism isotopic to the identity relative to the boundary induces the identity. -/
theorem loopMap_eq_id_of_isotopic {φ : S.homeoGroup}
    (h : φ ∈ Homeomorph.isotopicToOne S.homeoGroup) : S.loopMap φ = MonoidHom.id _ := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 h)
  rw [← S.loopMap_one]
  ext x
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  refine (S.loopMap_mk φ γ).trans (Eq.trans ?_ (S.loopMap_mk 1 γ).symm)
  refine congrArg _ (Quotient.sound ?_)
  have hb : ∀ t, F (t, S.basepoint) = S.basepoint := fun t => by
    obtain ⟨k, hk, hkF⟩ := hF t
    exact (hkF _).symm.trans (hk.1 _ S.basepoint_mem)
  refine ⟨?_⟩
  exact
    { toFun := fun p => F (p.1, γ p.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
      map_zero_left := fun t => h0 _
      map_one_left := fun t => h1 _
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · simpa using hb t
        · simpa using hb t }

/-- The group `A₀(π)` of the automorphisms of `π` which fix the boundary: they fix the class of
every loop in `∂Σ`.  For a free basis in which the boundary loop is the product `ω_g` of the
commutators these are the automorphisms fixing `ω_g`.

See more: garoufalidis-levine-tree-level-invariants p.7
Convention: fixing every class of a loop in ∂Σ is fixing the boundary loop ω_g, which generates π₁(∂Σ); this needs no choice of a basis. -/
def boundaryStabilizer : Subgroup (MulAut (FundamentalGroup S.carrier S.basepoint)) :=
  fixingSubgroup (MulAut (FundamentalGroup S.carrier S.basepoint))
    (Set.range (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S.boundary, S.carrier))
      ⟨S.basepoint, S.basepoint_mem⟩))

/-- A homeomorphism fixing the boundary fixes the classes of the loops in it. -/
theorem loopMap_map_boundary (φ : S.homeoGroup)
    (y : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩) :
    S.loopMap φ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y) =
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
  refine (S.loopMap_mk φ (γ.map continuous_subtype_val)).trans (congrArg _ (congrArg _ ?_))
  exact Path.ext (funext fun t => φ.2.1 _ (γ t).2)

/-- The action `φ ↦ φ_*` of the homeomorphisms fixing the boundary. -/
def loopAut : S.homeoGroup →* S.boundaryStabilizer where
  toFun φ :=
    ⟨MonoidHom.toMulEquiv (S.loopMap φ) (S.loopMap φ⁻¹)
      (by rw [← loopMap_mul, inv_mul_cancel, loopMap_one])
      (by rw [← loopMap_mul, mul_inv_cancel, loopMap_one]),
    (mem_fixingSubgroup_iff _).2 fun _ hx => by
      obtain ⟨y, rfl⟩ := hx
      exact S.loopMap_map_boundary φ y⟩
  map_one' := Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun S.loopMap_one x)
  map_mul' φ ψ := Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (S.loopMap_mul φ ψ) x)

/-- The natural homomorphism `[φ] ↦ φ_*` from the mapping class group to the group `A₀(π)` of
automorphisms of `π` which fix the boundary loop: the base point is fixed, and homeomorphisms
isotopic relative to the boundary act alike.

See more: garoufalidis-levine-tree-level-invariants p.7
See more: garoufalidis-levine-tree-level-invariants p.6
Convention: mapping classes are those of homeomorphisms; that the map is bijective is Nielsen's theorem and no part of the definition. -/
def piMap : S.MappingClassGroup →* S.boundaryStabilizer :=
  QuotientGroup.lift _ S.loopAut fun _ hφ =>
    Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (S.loopMap_eq_id_of_isotopic hφ) x)

/-- The mapping class of `φ` lies in the `k`-th term `Mod[k]` of the Johnson filtration: `φ_*`
induces the identity of `π ⧸ Γ_{k+1} π`.

See more: habiro-claspers p.79
See more: garoufalidis-levine-tree-level-invariants p.6
Convention: stated on a representative homeomorphism; Γ_{k+1} is Mathlib's lower central series of index k, so the term with k = 1 asks φ_* to be the identity on the abelianisation of π. -/
def InJohnsonTerm (k : ℕ) (φ : S.homeoGroup) : Prop :=
  QuotientGroup.map _ _ (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom
      (Group.lowerCentralSeries_le_comap _ k) = MonoidHom.id _

/-- The additive map `τ : H → Γ_{k+1} π / Γ_{k+2} π` is the `k`-th **Johnson homomorphism** of
the automorphism `σ` of `π ⧸ Γ_{k+2} π`: `σ(x) = τ([x]) x`, that is `τ([x]) = σ(x) x⁻¹`, for every
`x`.  So `σ` acts as the identity on `π ⧸ Γ_{k+1} π`; as the piece is central, `σ(x) x⁻¹` and
`x⁻¹ σ(x)` are equal.

See more: garoufalidis-levine-tree-level-invariants p.23
See more: garoufalidis-levine-tree-level-invariants p.25
See more: garoufalidis-levine-tree-level-invariants p.6
Convention: the sign is that of p.23 (h(a) = a ψ(a)) and of Johnson, p.25 printing the inverse; k has the indexing of p.6, one less than n on pp.23, 25; any automorphism trivial one step down is allowed, those of A₀ being the ones whose τ lies in D_k(H); Γ_{k+1} is Mathlib's index k. -/
def IsJohnsonHom (k : ℕ)
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)))
    (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)) : Prop :=
  ∀ x : FundamentalGroup S.carrier S.basepoint,
    σ (QuotientGroup.mk x) = (τ (S.homologyClass x)).toMul.1 * QuotientGroup.mk x

/-- The chain `μ` represents the fundamental class of `(Σ, ∂Σ)`. -/
def IsFundamentalChain (μ : singularChain S.carrier 2) : Prop :=
  ∃ c : (singularChainComplexB ℤ (Set.univ : Set S.carrier)).X 2,
    IsCycleModulo ℤ Set.univ S.boundary (Set.subset_univ _) 2 c ∧
    relativeHomology.ofChain ℤ Set.univ S.boundary (Set.subset_univ _) 2 c = S.fundamentalClass ∧
    Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id S.carrier).restrict Set.univ))).app (op ⦋2⦌))
      (singularChainLinearEquivFinsupp ℤ (Set.univ : Set S.carrier) 2 c) = μ

/-- The bilinear form `ω` is the **intersection form** on `H = H₁(Σ; ℤ)`: two classes are the
Lefschetz duals `α ∩ [Σ]`, `β ∩ [Σ]` of classes of `H¹(Σ, ∂Σ; ℤ)`, and their intersection number
is `⟨α ∪ β, [Σ, ∂Σ]⟩`.

See more: garoufalidis-levine-tree-level-invariants p.11
See more: garoufalidis-levine-tree-level-invariants p.6
See more: andersen-ueno-rt-from-cft p.4
Convention: the symplectic form on H₁ of the bordered Σ_{g,1}; H₁ is that of the closed capped surface, whose intersection number it is; it is read through Lefschetz duality, with the cap product evaluating cocycles on back faces. -/
def IsIntersectionForm
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))) : Prop :=
  ∃ μ : singularChain S.carrier 2, S.IsFundamentalChain μ ∧
    ∀ a b : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier),
      ∃ α β : singularCochain S.carrier ℤ 1,
      α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1 ∧
      β ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1 ∧
      a = cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α μ)) ∧
      b = cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 β μ)) ∧
      ω a b = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) μ

variable {X : Type} (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))

/-- The linear map `ℤ^X → H` which sends the generator of `x` to the homology class of the
basis element `b x`. -/
def basisClass : (X →₀ ℤ) →ₗ[ℤ] (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) :=
  Finsupp.linearCombination ℤ fun x => S.homologyClass (b x)

/-- The element `t` of `H ⊗ L_{k+1}(H)` is the `k`-th Johnson homomorphism of the automorphism
`σ` of `π ⧸ Γ_{k+2} π` read under `Hom(H, L_{k+1}(H)) ≅ H ⊗ L_{k+1}(H)`: with `τ` the Johnson
homomorphism of `σ`, `ω` the intersection form and `Φ` the isomorphism of `Γ_{k+1} π / Γ_{k+2} π`
with `L_{k+1}(H)`, writing `t = ∑ a_i ⊗ u_i` one has `∑ ω(a_i, h) u_i = Φ(τ(h))` for every `h`.
Here `H` has the basis of the classes of a basis `b` of `π` and sits as `ℤ^X` in the coordinates,
and the isomorphism with `L_{k+1}(H)` sends the class of an iterated commutator of loops, composed
as paths, first factor first, to the iterated bracket.

See more: garoufalidis-levine-tree-level-invariants p.23
Convention: τ, ω and Φ are each unique; Mathlib's product of loops runs the second factor first, whence (-1)^k against IsLieClassEquiv, which uses that product; a ↦ ω(a, ·) gives p.23's coordinates x_i ⊗ ψ(y_i) - y_i ⊗ ψ(x_i). -/
def IsJohnsonTensor (k : ℕ)
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)))
    (t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X) : Prop :=
  ∃ (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)),
    S.IsJohnsonHom k σ τ ∧ S.IsIntersectionForm ω ∧ b.IsLieClassEquiv k Φ ∧
    t ∈ LinearMap.range
      (LinearMap.lTensor (X →₀ ℤ) (FreeLieAlgebra.gradedPart ℤ X (k + 1)).subtype) ∧
    ∀ h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier),
      TensorProduct.lid ℤ (FreeLieAlgebra ℤ X)
        (LinearMap.rTensor (FreeLieAlgebra ℤ X) ((ω.flip h).comp (S.basisClass b)) t) =
        (-1 : ℤ) ^ k • ((Φ (τ h) : FreeLieAlgebra.gradedPart ℤ X (k + 1)) : FreeLieAlgebra ℤ X)

end OneBoundary

end Surface
