/-
The presheaf on cartesian spaces of (X, E)-structures on trivial families of Euclidean spaces.
-/
import Canon.Bordism.Higher.LinearAction
import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.HigherCat.SingularAction
import Canon.Lemmas.Bordism.Higher.StructurePresheaf
import Canon.Lemmas.HigherCat.ExtendedSingular
import Mathlib.Topology.CompactOpen

/-!
# The presheaf of `(X, E)`-structures on trivial families

Let `E` be a real vector bundle of rank `n` over a space `X`.  An `(X, E)`-structure on a
family of `n`-manifolds `M → U` is a continuous map from `M` to `X` with an isomorphism from
the bundle of tangent vectors along the fibres to the pullback of `E`.  For the trivial family
`ℝ^n × U → U` the tangent bundle along the fibres is trivial, so a structure is a continuous map
`f` from `ℝ^n × U` to `X` with linear isomorphisms from `ℝ^n` onto the fibres of `E` over the
points `f (v, u)` that together form a homeomorphism from `(ℝ^n × U) × ℝ^n` onto the total space
of the pullback of `E` along `f`.  These structures form a space, on which the general linear
group acts through its action on the family by the diffeomorphisms `(v, u) ↦ (g v, u)`, and a
map `U' → U` pulls the structures on `ℝ^n × U` back to structures on `ℝ^n × U'`.  So the kind
of structure `(X, E)` gives a presheaf on the cartesian spaces with values in simplicial sets
with an action of the simplicial group of `GL(n, ℝ)`.

## Main definitions

* `HigherBord.structurePresheaf n E`: the presheaf on the cartesian spaces whose value at `U` is
  the simplicial set of `(X, E)`-structures on the trivial family `ℝ^n × U → U`, with the action
  of the simplicial group of `GL(n, ℝ)`.

The helpers are `HigherBord.FamilyStructure n E U`, the space of structures on `ℝ^n × U → U`
with the continuous action of `GL(n, ℝ)`, with `HigherBord.FamilyStructure.base Φ`, the map to
`X` of a structure, `HigherBord.FamilyStructure.triv Φ p`, its isomorphism at a point, and
`HigherBord.FamilyStructure.toContinuousMap Φ`, its map of total spaces;
`HigherBord.generalLinearFamily U g`, the diffeomorphism `((v, u), w) ↦ ((g v, u), g w)` of the
tangent bundle along the fibres; and `HigherBord.FamilyStructure.restrict f`, the pullback of
structures along `f : U' → U`.
-/

open CategoryTheory MonoidalCategory Opposite Bundle

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type} {U V W : Type}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]

variable (U) in
/-- The map `((v, u), w) ↦ ((g v, u), g w)` of `(ℝ^n × U) × ℝ^n` given by an invertible matrix
`g`: the diffeomorphism `(v, u) ↦ (g v, u)` of the trivial family `ℝ^n × U → U` together with
its derivative on the tangent vectors along the fibres. -/
noncomputable def generalLinearFamily (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    C((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n),
      (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) :=
  ⟨fun p => ((generalLinearEquiv g p.1.1, p.1.2), generalLinearEquiv g p.2),
    (((generalLinearEquiv g).toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)).prodMk
      ((generalLinearEquiv g).toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)⟩

/-- The map `((v, u), w) ↦ ((g v, u), g w)` depends continuously on the matrix `g` and on the
point. -/
theorem continuous_generalLinearFamily_uncurry :
    Continuous fun q : Matrix.GeneralLinearGroup (Fin n) ℝ ×
        ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) =>
      generalLinearFamily U q.1 q.2 := by
  have h1 : Continuous fun q : Matrix.GeneralLinearGroup (Fin n) ℝ ×
      ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) =>
      ((q.1 : Matrix (Fin n) (Fin n) ℝ)) := Units.continuous_val.comp continuous_fst
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
  · exact (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))))
  · exact continuous_snd.comp (continuous_fst.comp continuous_snd)
  · exact (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_snd)))

variable (U) in
/-- The map `((v, u), w) ↦ ((g v, u), g w)` is a homeomorphism onto its image: it has the map of
the inverse matrix as a continuous inverse. -/
theorem isInducing_generalLinearFamily (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    Topology.IsInducing (generalLinearFamily U g) := by
  refine Topology.IsInducing.of_comp (generalLinearFamily U g).continuous
    (generalLinearFamily U g⁻¹).continuous ?_
  have h : (generalLinearFamily U g⁻¹ : _ → _) ∘ (generalLinearFamily U g : _ → _) = id := by
    funext z
    change ((generalLinearEquiv g⁻¹ (generalLinearEquiv g z.1.1), z.1.2),
      generalLinearEquiv g⁻¹ (generalLinearEquiv g z.2)) = z
    rw [← generalLinearEquiv_mul, ← generalLinearEquiv_mul, inv_mul_cancel,
      generalLinearEquiv_one, generalLinearEquiv_one]
  rw [h]
  exact Topology.IsInducing.id

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

variable (n E U) in
/-- The space of `(X, E)`-structures on the trivial family `ℝ^n × U → U` of `n`-manifolds, for a
bundle `E` of real vector spaces over a space `X` whose total space carries a topology.  A
structure consists of a continuous map `f` from `ℝ^n × U` to `X` and, for every point `p` of
`ℝ^n × U`, a linear isomorphism from `ℝ^n`, the space of tangent vectors along the fibre at
`p`, onto the fibre of `E` over `f p`, such that the resulting map `(p, w) ↦ (p, L_p w)` from
`(ℝ^n × U) × ℝ^n`, the bundle of tangent vectors along the fibres of the family, to the product
of `ℝ^n × U` with the total space of `E` is a homeomorphism onto its image, the total space of
the pullback of `E` along `f`: a map to `X` together with an isomorphism of bundles from the
tangent bundle along the fibres to the pullback of `E`.  The structures carry the topology
induced from the compact-open topology on the maps of total spaces. -/
def FamilyStructure : Type :=
  {q : Σ f : C(EuclideanSpace ℝ (Fin n) × U, X),
      ∀ p : EuclideanSpace ℝ (Fin n) × U, EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E (f p) //
    Topology.IsInducing fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
      (z.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (q.1 z.1) (q.2 z.1 z.2))}

namespace FamilyStructure

/-- The map from the family `ℝ^n × U` to `X` of a structure. -/
def base (Φ : FamilyStructure n E U) : C(EuclideanSpace ℝ (Fin n) × U, X) :=
  Φ.1.1

/-- The linear isomorphism of a structure at a point `p` of the family, from the tangent vectors
along the fibre at `p` onto the fibre of `E` over the image of `p`. -/
def triv (Φ : FamilyStructure n E U) (p : EuclideanSpace ℝ (Fin n) × U) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E (Φ.base p) :=
  Φ.1.2 p

/-- The isomorphisms of a structure form a continuous map from the tangent vectors along the
fibres of the family to the total space of `E`. -/
theorem continuous_total (Φ : FamilyStructure n E U) :
    Continuous fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base z.1) (Φ.triv z.1 z.2) :=
  continuous_snd.comp Φ.2.continuous

/-- The continuous map from the tangent vectors along the fibres of the family to the total
space of `E` that a structure gives: the tangent vector `w` at `p` goes to its image under the
isomorphism at `p`, in the fibre over the image of `p`. -/
def toContinuousMap (Φ : FamilyStructure n E U) :
    C((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n),
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  ⟨fun z => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base z.1) (Φ.triv z.1 z.2),
    Φ.continuous_total⟩

/-- A structure is determined by its map of total spaces. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : FamilyStructure n E U → _) := by
  rintro ⟨⟨f, t⟩, hc⟩ ⟨⟨f', t'⟩, hc'⟩ h
  have hf : f = f' := ContinuousMap.ext fun p =>
    congrArg TotalSpace.proj (DFunLike.congr_fun h (p, 0))
  subst hf
  have ht : t = t' := funext fun p => LinearEquiv.ext fun w =>
    TotalSpace.mk_injective (f p) (DFunLike.congr_fun h (p, w))
  subst ht
  rfl

/-- The structures carry the topology induced from the compact-open topology on the continuous
maps from `(ℝ^n × U) × ℝ^n` to the total space of `E`. -/
instance instTopologicalSpace : TopologicalSpace (FamilyStructure n E U) :=
  TopologicalSpace.induced toContinuousMap inferInstance

/-- The pullback of a structure along the diffeomorphism of the family given by the inverse of
an invertible matrix is again a homeomorphism of the tangent bundle along the fibres onto its
image. -/
theorem isInducing_smul (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (Φ : FamilyStructure n E U) :
    Topology.IsInducing
      fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
        (z.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
          (Φ.base (generalLinearEquiv g⁻¹ z.1.1, z.1.2))
          (Φ.triv (generalLinearEquiv g⁻¹ z.1.1, z.1.2) (generalLinearEquiv g⁻¹ z.2))) :=
  Topology.IsInducing.of_comp
    (continuous_fst.prodMk
      (Φ.toContinuousMap.continuous.comp (generalLinearFamily U g⁻¹).continuous))
    (((((generalLinearEquiv g⁻¹).toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd :
      Continuous fun y : (EuclideanSpace ℝ (Fin n) × U) ×
          TotalSpace (EuclideanSpace ℝ (Fin n)) E =>
        ((generalLinearEquiv g⁻¹ y.1.1, y.1.2), y.2)))
    (Φ.2.comp (isInducing_generalLinearFamily U g⁻¹))

/-- The general linear group acts on the structures on `ℝ^n × U → U` by pulling them back along
the inverse matrices: the matrix `g` sends the structure with map `f` and isomorphisms `L` to
the structure with map `(v, u) ↦ f (g⁻¹ v, u)` and isomorphisms `w ↦ L (g⁻¹ v, u) (g⁻¹ w)`. -/
noncomputable instance instMulAction :
    MulAction (Matrix.GeneralLinearGroup (Fin n) ℝ) (FamilyStructure n E U) where
  smul g Φ :=
    ⟨⟨⟨fun p => Φ.base (generalLinearEquiv g⁻¹ p.1, p.2),
        Φ.base.continuous.comp
          (((generalLinearEquiv g⁻¹).toLinearMap.continuous_of_finiteDimensional.comp
            continuous_fst).prodMk continuous_snd)⟩,
      fun p => (generalLinearEquiv g⁻¹).trans (Φ.triv (generalLinearEquiv g⁻¹ p.1, p.2))⟩,
      isInducing_smul g Φ⟩
  one_smul Φ := toContinuousMap_injective (ContinuousMap.ext fun z => by
    change Φ.toContinuousMap
      ((generalLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℝ)⁻¹ z.1.1, z.1.2),
        generalLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℝ)⁻¹ z.2) =
      Φ.toContinuousMap z
    rw [inv_one, generalLinearEquiv_one, generalLinearEquiv_one])
  mul_smul g h Φ := toContinuousMap_injective (ContinuousMap.ext fun z => by
    change Φ.toContinuousMap
        ((generalLinearEquiv (g * h)⁻¹ z.1.1, z.1.2), generalLinearEquiv (g * h)⁻¹ z.2) =
      Φ.toContinuousMap ((generalLinearEquiv h⁻¹ (generalLinearEquiv g⁻¹ z.1.1), z.1.2),
        generalLinearEquiv h⁻¹ (generalLinearEquiv g⁻¹ z.2))
    rw [mul_inv_rev, generalLinearEquiv_mul, generalLinearEquiv_mul])

/-- The action of the general linear group on the space of structures is continuous, for a
locally compact parameter space `U`. -/
instance instContinuousSMul [LocallyCompactSpace U] :
    ContinuousSMul (Matrix.GeneralLinearGroup (Fin n) ℝ) (FamilyStructure n E U) := by
  refine ⟨continuous_induced_rng.2 ?_⟩
  have h1 : Continuous fun q : Matrix.GeneralLinearGroup (Fin n) ℝ × FamilyStructure n E U =>
      generalLinearFamily (n := n) U q.1⁻¹ :=
    (ContinuousMap.continuous_of_continuous_uncurry _
      continuous_generalLinearFamily_uncurry).comp (continuous_inv.comp continuous_fst)
  exact ContinuousMap.continuous_comp'.comp
    (h1.prodMk (continuous_induced_dom.comp continuous_snd))

/-- The pullback of a structure along a continuous map of the parameter spaces is again a
homeomorphism of the tangent bundle along the fibres onto its image. -/
theorem isInducing_restrict (f : C(U, V)) (Φ : FamilyStructure n E V) :
    Topology.IsInducing
      fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
        (z.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base (z.1.1, f z.1.2))
          (Φ.triv (z.1.1, f z.1.2) z.2)) :=
  isInducing_graph_comp Φ.2 (continuous_fst.prodMk (f.continuous.comp continuous_snd))

/-- The pullback of the structures on `ℝ^n × V → V` along a continuous map `f : U → V` of the
parameter spaces: the structure with map `h` and isomorphisms `L` goes to the structure with
map `(v, u) ↦ h (v, f u)` and isomorphisms `L (v, f u)`. -/
def restrict (f : C(U, V)) (Φ : FamilyStructure n E V) : FamilyStructure n E U :=
  ⟨⟨⟨fun p => Φ.base (p.1, f p.2),
      Φ.base.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩,
    fun p => Φ.triv (p.1, f p.2)⟩,
    isInducing_restrict f Φ⟩

/-- The pullback of structures along a continuous map of the parameter spaces is continuous. -/
theorem continuous_restrict (f : C(U, V)) :
    Continuous (restrict f : FamilyStructure n E V → FamilyStructure n E U) := by
  refine continuous_induced_rng.2 ?_
  have h : Continuous (toContinuousMap : FamilyStructure n E V → _) := continuous_induced_dom
  exact (ContinuousMap.continuous_precomp
    (⟨fun p => ((p.1.1, f p.1.2), p.2), ((continuous_fst.comp continuous_fst).prodMk
      (f.continuous.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd⟩ :
      C((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n),
        (EuclideanSpace ℝ (Fin n) × V) × EuclideanSpace ℝ (Fin n)))).comp h

end FamilyStructure

/-- A cartesian space is locally compact. -/
instance CartesianSpace.instLocallyCompactSpace (S : CartesianSpace) :
    LocallyCompactSpace S.carrier :=
  S.carrier.isOpen.locallyCompactSpace

variable (n E) in
/-- The presheaf on the cartesian spaces, with values in the simplicial sets with an action of
the simplicial group of `GL(n, ℝ)`, that the kind of structure `(X, E)` on `n`-manifolds is given
by.  Its value at a cartesian space `U` is the simplicial set of singular simplices, on extended
simplices, of the space `HigherBord.FamilyStructure n E U` of `(X, E)`-structures on the trivial
family `ℝ^n × U → U`: the maps from `ℝ^n × U` to `X` with an isomorphism from the tangent bundle
along the fibres to the pullback of `E`, a simplex being a continuous family of such structures
parametrised by the extended simplex.  A simplex of the general linear group acts on a simplex of
structures of the same dimension parameter by parameter, an invertible matrix `g` sending a
structure `Φ` to `((v, u), w) ↦ Φ ((g⁻¹ v, u), g⁻¹ w)`, its pullback along the diffeomorphism
`g⁻¹` of the family.  A smooth map `f : U' → U` of cartesian spaces induces the map that sends a
structure `Φ` on `ℝ^n × U → U` to its pullback `((v, u'), w) ↦ Φ ((v, f u'), w)`, a structure
on `ℝ^n × U' → U'`; it commutes with the actions.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
Convention: an (X, ζ)-structure on the trivial family ℝ^n × U → U is a map f : ℝ^n × U → X with an isomorphism from the trivial bundle with fibre ℝ^n, the tangent bundle along the fibres, onto the pullback of ζ along f; g in GL(n) acts by pullback along g⁻¹; simplices are continuous families over extended simplices; a kind of structure on families of n-manifolds is given by its values on the trivial families (Grady–Pavlov, Theorem 4.1.24), a presheaf on the cartesian spaces with values in simplicial sets with an action of Sing GL(n). -/
noncomputable def structurePresheaf :
    CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)) where
  obj S := ⟨ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop
    (FamilyStructure n E S.unop.carrier)⟩
  map {S T} f := Mod.Hom.mk'
    (HigherCat.extSing.map ⟨FamilyStructure.restrict ⟨f.unop, f.unop.contMDiff.continuous⟩,
      FamilyStructure.continuous_restrict _⟩)
    (HigherCat.extSing.isModHom_map (G := Matrix.GeneralLinearGroup (Fin n) ℝ)
      (⟨FamilyStructure.restrict ⟨f.unop, f.unop.contMDiff.continuous⟩,
        FamilyStructure.continuous_restrict _⟩ :
        C(FamilyStructure n E S.unop.carrier, FamilyStructure n E T.unop.carrier))
      (fun _ _ => rfl)).smul_hom
  map_id S := Mod.hom_ext _ _ (HigherCat.extSing.map_id (X := FamilyStructure n E S.unop.carrier))
  map_comp {S T R} f g := Mod.hom_ext _ _
    (HigherCat.extSing.map_comp
      (⟨FamilyStructure.restrict ⟨f.unop, f.unop.contMDiff.continuous⟩,
        FamilyStructure.continuous_restrict _⟩ :
        C(FamilyStructure n E S.unop.carrier, FamilyStructure n E T.unop.carrier))
      (⟨FamilyStructure.restrict ⟨g.unop, g.unop.contMDiff.continuous⟩,
        FamilyStructure.continuous_restrict _⟩ :
        C(FamilyStructure n E T.unop.carrier, FamilyStructure n E R.unop.carrier)))

end HigherBord
