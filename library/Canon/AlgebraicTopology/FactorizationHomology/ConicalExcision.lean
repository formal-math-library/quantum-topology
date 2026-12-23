/-
Homology theories for manifolds with a structure on their basics.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.InfinityCat.OverSliceCocone
import Canon.Topology.Stratified.Conical.Cylinder
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Homology theories for `B`-manifolds

For a category of basics `B` the `∞`-category of `B`-manifolds is the underlying `∞`-category of
`BManifold.mfldTensor B`.  Its objects are the families with one member, and a real function on
such an object is a function on its points.  A functor to a symmetric monoidal `∞`-category is
⊗-excisive when it turns collar-gluings into relative tensor products, and continuous when it
turns sequential unions into colimits; the homology theories are the symmetric monoidal functors
with both properties.

## Main definitions

* `BManifold.IsDiskColimit q A M x`: the object `x` is the factorization homology of `M` with
  coefficients in `A`, the colimit of `A` over the disks over `M`.
* `BManifold.IsLeftKanExtendedFromDisks q F`: the functor `F` is the left Kan extension of its
  restriction to disks.
* `BManifold.IsCollarGluing M f`: the real function `f` is a collar-gluing of `M`.
* `BManifold.IsCollarAlgebra M f T d`: `T` is the algebra of a collar-gluing, its two pieces and
  its collar.
* `BManifold.IsExcisive q F`, `BManifold.IsContinuous q F`: ⊗-excision and continuity.
* `BManifold.HomologyTheory B q`: the `∞`-category of homology theories.
* `BManifold.AlgDisk B q`: the `∞`-category of `Disk(B)`-algebras;
  `BManifold.IsRestriction q R`, `BManifold.RestrictsTo q F A` and
  `BManifold.IsDiskRestriction q res`: restriction to disks.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SSet Topology InfinityCat

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The family of singular manifolds under a vertex of the families of `B`-manifolds. -/
def familyOf (x : (mfldTensor B P) _⦋0⦌) : SnglrFam :=
  x.base.obj ⟨⟨0⟩⟩

/-- The points of an object of the `∞`-category of `B`-manifolds: those of the members of its
family, of which there is exactly one. -/
abbrev Points (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) : Type :=
  Σ i : Fin (familyOf M.1).card, ((familyOf M.1).mem i).space.carrier

variable (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- An object of the `∞`-category of `B`-manifolds is a family with exactly one member. -/
abbrev uniqueMember : Unique (Fin (familyOf M.1).card) :=
  have h : (familyOf M.1).card = 1 :=
    congrArg (fun x : NFin.{1} _⦋0⦌ => FinPtd.card (nerveEquiv x))
      ((vertex_mem_fibre_iff _ _ _).1 M.2)
  h ▸ inferInstanceAs (Unique (Fin 1))

/-- The edge to `M` that an object over `M` is. -/
def overEdge (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) :
    (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋1⦌ :=
  let z : (Δ[0] : SSet.{1}) _⦋1⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  s.1.1.app _ ((z, z), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- The edge of an object over `M` ends at `M`. -/
theorem δ_overEdge (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) :
    (underlying (mfldTensor.proj B P) : SSet.{1}).δ 0 (overEdge M s) = M := by
  obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌))
    (show (SSet.stdSimplex.obj ⦋0⦌ ⊗ Δ[0] : SSet.{1}) _⦋0⦌ from (u, u))).trans ?_)
  · refine (SSet.δ_naturality_apply G 0 _).symm.trans (congrArg (G.app _) ?_)
    exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
      (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  · change (SSet.yonedaEquiv.symm M).app (op ⦋0⦌) u = M
    rw [SSet.yonedaEquiv_symm_zero]
    exact InfinityCat.const_app_vertex M u

/-- The family at the end of the edge of an object over `M` is that of `M`. -/
theorem familyOf_target (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) :
    (overEdge M s).1.base.obj ⟨⟨1⟩⟩ = familyOf M.1 :=
  congrArg (fun x : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌ => familyOf x.1)
    (δ_overEdge M s)

/-- The points of `M` in the image of the embeddings that an object over `M` is. -/
def overRange (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) : Set (Points M) :=
  let g : SnglrFam.HomSimplex _ (familyOf M.1) (op ⦋0⦌) :=
    (CoherentNerve.underlying (overEdge M s).1.base).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
      eqToHom (congrArg (familyOf ∘ Subtype.val) (δ_overEdge M s))
  {p | ∃ (i : _) (h : g.index i = some p.1), p.2 ∈ Set.range fun x => (g.map i p.1 h).1 (0, x)}

/-- The disks over `M`: the objects over `M` whose source is a disk, the pullback of the slice
over `M` along the inclusion of disks. -/
def diskSlice : (altSliceOver (SSet.yonedaEquiv.symm M)).Subcomplex :=
  (Disk B P).preimage (altSliceOver.forget _ ≫ (underlying (mfldTensor.proj B P)).ι)

variable {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- The vertex `x` of the underlying `∞`-category of `V` *is the factorization homology*
`∫_M A` of the `B`-manifold `M` with coefficients in `A`: it is a colimit, formed in that
`∞`-category, of the composite of `A` with the projection from the disks over `M` to disks.  The
disks over `M` may be taken as the fibre product of `Disk(B)` and the usual slice over `M`:
`BManifold.isDiskColimit_iff_pullback`.  The left adjoint of the restriction to disks, by which the
source defines factorization homology, has these colimits as its values:
`FurtherTheorems.DiskRestriction.exists_adjunction_algDisk`. The value is unique up to equivalence:
`FurtherNotions.isDiskColimit_iff_of_isDiskColimit`.

See more: ayala-francis-primer p.45
See more: ayala-francis-tanaka-stratified p.17
Convention: a relation, as a colimit is unique up to equivalence and need not exist; the slice is the fat slice; `A` is any map out of `Disk(B)`, the source's case being a symmetric monoidal functor. -/
def IsDiskColimit (A : (Disk B P : SSet.{1}) ⟶ V)
    (x : (underlying q : SSet.{1}) _⦋0⦌) : Prop :=
  ∃ h : (diskSlice M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}),
    ι₀ ≫ h ≫ (underlying q).ι = (Disk B P).fromPreimage _ ≫ A ∧ IsColimitCocone h x

variable (B) in
/-- The functor `F` on `B`-manifolds *is the left Kan extension of its restriction to disks*: it
lies over pointed finite sets and, for every `B`-manifold `M`, the cocone that it makes on the
disks over `M`, with the maps that it assigns to their embeddings in `M`, is a colimit cocone in
the underlying `∞`-category of `V` with vertex `F(M)`.  That is, the functor that `F` gives between
the underlying `∞`-categories is the pointwise left Kan extension of its restriction to disks:
`BManifold.isLeftKanExtendedFromDisks_iff_pointwise`.

See more: ayala-francis-primer p.46
See more: lurie-htt p.289
Convention: the Kan extension along a full subcategory, for the functor of underlying ∞-categories that a map over `N(Fin_*)` gives; the slice is the fat slice. -/
def IsLeftKanExtendedFromDisks (F : mfldTensor B P ⟶ V) : Prop :=
  F ≫ q = mfldTensor.proj B P ∧ ∀ M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌,
    ∃ (h : (diskSlice M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}))
      (x : (underlying q : SSet.{1}) _⦋0⦌),
      h ≫ (underlying q).ι = ((diskSlice M).ι ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
          (underlying (mfldTensor.proj B P)).ι ≫ F ∧
        x.1 = F.app _ M.1 ∧ IsColimitCocone h x

omit [IsSymmetricMonoidal q] in
/-- A left Kan extension from disks lies over pointed finite sets. -/
theorem IsLeftKanExtendedFromDisks.comp_proj {F : mfldTensor B P ⟶ V}
    (hF : IsLeftKanExtendedFromDisks B q F) : F ≫ q = mfldTensor.proj B P :=
  hF.1

/-- The continuous function `f` on the points of the `B`-manifold `M` *is a collar-gluing*: it
takes values in `[-1, 1]`, and over the open interval it is a trivial bundle of singular
manifolds.  This is the same as being there a fibre bundle of singular manifolds:
`BManifold.isCollarGluing_iff_isFibreBundle`.

That is, there are a singular manifold `X₀` and an isomorphism `φ` of the product `ℝ × X₀` with the
open submanifold `f ⁻¹' (-1, 1)` of `M`, over a diffeomorphism of `ℝ` with `(-1, 1)` that preserves
the orientation: `φ` is an open embedding of spaces, the product of the line with each chart of `X₀`
goes to a chart of `M`, and two points lie in strata of `M` in the same order as in `X₀`.

See more: ayala-francis-primer p.46
See more: ayala-francis-tanaka-stratified p.9
Convention: the primer's form: only the bundle over the open interval is asked; in Ayala–Francis–Tanaka the map is a weakly constructible bundle with `f⁻¹(-1, 1)` the `B`-manifold `ℝ × X₀`, as here, and one that is a bundle only after refining `M`, such as a function of `x + |y|` on the plane, has no such `X₀` and is not included; a bundle over an interval is trivial, so a trivialisation is asked; no B-structure is asked on X₀, that of the collar being restricted from M; the level set may be empty. -/
def IsCollarGluing (f : C(Points M, ℝ)) : Prop :=
  letI := uniqueMember M
  IsTrivialOverInterval (fun i => ((familyOf M.1).mem i).space) f

variable (B) in
/-- The map `c` to the families of `B`-manifolds consists of embeddings: it lifts to the ordinary
category of `B`-manifolds and open embeddings (`BManifold.isByEmbeddings_iff_existsUnique_lift`).

That is, under forgetting the structures it factors through the nerve of the ordinary category of
families and embeddings, so that a composite of its embeddings is equal to the embedding of the
composite, not merely isotopic to it.

See more: ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.9
Convention: members are as for `BManifold.Disk`: all for P = ⊤, by default second countable; a diagram in the ordinary category of B-manifolds and open embeddings, read after the functor to the ∞-category and forgetting the structures, as those of the sources are fixed by those of the targets up to contractible choice. -/
def IsByEmbeddings {K : SSet.{1}} (c : K ⟶ mfldTensor B P) : Prop :=
  ∃ s : K ⟶ nerve SnglrFam,
    s ≫ CoherentNerve.ofNerve SnglrFam = c ≫ alongMembers.toBase _ _ _

/-- The morphism `g` of families is exhaustive: every point of its target is an image. -/
def IsExhaustiveHom {X Y : SnglrFam} (g : X ⟶ Y) : Prop :=
  ∀ q : Σ i : Fin Y.card, (Y.mem i).space.carrier,
    ∃ (p : Σ i : Fin X.card, (X.mem i).space.carrier)
      (h : SnglrFam.HomSimplex.index g p.1 = some q.1),
      (SnglrFam.HomSimplex.map g p.1 q.1 h).1 (0, p.2) = q.2

/-- The map `T` on the families of disc-like open subsets of `[-1, 1]`, with the objects over
`M` that `d` gives, *is the algebra `(X₀; X₊, X₋)` of the collar-gluing* `f`: `f` is a collar-gluing
(`BManifold.IsCollarGluing`), so a bundle over the open interval, and the value of `T` on a
subset is an object over `M` with image the preimage of the subset, and `T` and the inclusions
consist of embeddings.  Every collar-gluing has one (`BManifold.exists_isCollarAlgebra`), and only
one up to equivalence (`Checks.CollarAlgebra.areNaturallyEquivalentOver_of_isCollarAlgebra`).  These
maps are what one algebra over `Assoc^RL` in the `B`-manifolds gives on `[-1, 1]`, unique up to
equivalence: `Checks.CollarAlgebra.exists_isAlgebraOf_of_isCollarGluing`.  It is locally constant,
so an algebra on `[-1, 1]`: `Checks.CollarAlgebra.isAlgebra_of_isCollarAlgebra`.

Convention: f has values in [-1, 1], as collar-gluings have; a relation, as structures on the preimages are those of M up to contractible choice; the Assoc^RL-algebra is read as a functor on the disc-like opens of the closed interval; local constancy is not asked: it holds here; excision asks it after F. 

So the values on the intervals at the two ends are the two pieces, the value on an open interval is
a collar, and the inclusions of disjoint intervals give stacking along the line and the two actions.
It is an algebra: a coCartesian edge of the families of subsets, one at which each member of the
target is the union of its disjoint preimages among the members of the source, goes to an exhaustive
morphism of families of manifolds, whose embeddings cover each member of the target.  So the value
on a list is the list of the values.

See more: ayala-francis-primer p.46
See more: ayala-francis-tanaka-stratified p.34 -/
def IsCollarAlgebra (f : C(Points M, ℝ))
    (T : (FactorizationHomology.IntervalOp.{0} (Set.Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P)
    (d : nerve (FactorizationHomology.IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)) ⟶
      altSliceOver (SSet.yonedaEquiv.symm M)) : Prop :=
  IsCollarGluing M f ∧
  T ≫ mfldTensor.proj B P = (FactorizationHomology.IntervalOp (Set.Icc (-1 : ℝ) 1)).2 ∧
    d ≫ altSliceOver.forget _ ≫ (underlying (mfldTensor.proj B P)).ι =
      nerveMap (FactorizationHomology.IntervalOp.Disc.single (Set.Icc (-1 : ℝ) 1)) ≫ T ∧
    (∀ U : (nerve (FactorizationHomology.IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1))) _⦋0⦌,
      overRange M (d.app _ U) = f ⁻¹' (nerveEquiv U).down.1) ∧
    IsByEmbeddings B T ∧
    (∀ e, IsCoCartesianEdge (FactorizationHomology.IntervalOp.{0} (Set.Icc (-1 : ℝ) 1)).2 e →
      IsExhaustiveHom ((CoherentNerve.underlying (T.app (op ⦋1⦌) e).base).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)))) ∧
    IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι)

variable (B) in
/-- The functor `F` on `B`-manifolds *satisfies ⊗-excision*: it is symmetric monoidal, and for
every collar-gluing of a `B`-manifold `M` it sends the algebra of the gluing
(`BManifold.IsCollarAlgebra`) to a pair of modules over an `E₁`-algebra, the values on the two
pieces and on the collar, whose relative tensor product is `F(M)`: the canonical map from the
realisation of the two-sided bar construction to `F(M)`, given by the inclusions, is an
equivalence.  It is enough to ask this of one algebra of each collar-gluing:
`Checks.CollarAlgebra.isExcisive_iff_exists`.  In the words of the source, the canonical morphism
`F(M₋) ⊗_{F(M₀)} F(M₊) ⟶ F(M)` from the two-sided bar construction is an equivalence:
`Checks.CollarAlgebra.isExcisive_iff_isExcisionMorphism`.

See more: ayala-francis-primer p.46
See more: ayala-francis-tanaka-stratified p.34
Convention: being symmetric monoidal is part of the property; the relative tensor product is the bar construction read by gaps between disjoint subintervals in their order on the line; it is asked of every algebra of the gluing, these being alike up to equivalence. -/
def IsExcisive (F : mfldTensor B P ⟶ V) : Prop :=
  IsSymMonFunctor (mfldTensor.proj B P) q F ∧
    ∀ (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) (f : C(Points M, ℝ)),
      IsCollarGluing M f → ∀ T d, IsCollarAlgebra M f T d →
        ∃ E : (FactorizationHomology.IntervalOp.{0} Set.univ).1 ⟶ V,
          FactorizationHomology.IsRelativeTensorProduct q E (T ≫ F)
            ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F)

variable (B) in
/-- The functor `F` on `B`-manifolds *is continuous*: for every sequential union `X₀ ⊆ X₁ ⊆ ⋯` of
open submanifolds exhausting a `B`-manifold `M`, the maps `F(X_i) → F(M)` exhibit `F(M)` as the
colimit of the sequence. For a functor over pointed finite sets it is the same that `F(M)` is the
colimit along every increasing sequence of open sets that cover `M`, with the restricted structures
and the inclusions: `BManifold.isContinuous_iff_exists`.

See more: ayala-francis-tanaka-stratified p.33
See more: ayala-francis-tanaka-stratified p.34
See more: ayala-francis-tanaka-stratified p.9
Convention: a sequential union is given as a sequence of objects over M with increasing images that cover M, related by the inclusions (embeddings, not up to isotopy). -/
def IsContinuous (F : mfldTensor B P ⟶ V) : Prop :=
  ∀ (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)
    (d : nerve (ULift.{1} ℕ) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)),
    (Monotone fun k : ℕ => overRange M (d.app _ (nerveEquiv.symm (ULift.up k)))) →
    ⋃ k : ℕ, overRange M (d.app _ (nerveEquiv.symm (ULift.up k))) = Set.univ →
    IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
        (underlying (mfldTensor.proj B P)).ι) →
      ∃ (h : nerve (ULift.{1} ℕ) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}))
        (x : (underlying q : SSet.{1}) _⦋0⦌),
        h ≫ (underlying q).ι = (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
            (underlying (mfldTensor.proj B P)).ι ≫ F ∧
          x.1 = F.app _ M.1 ∧ IsColimitCocone h x

variable (B) in
/-- The `∞`-category `H(Mfld(B), V)` of *homology theories* for `B`-manifolds: the full
subcategory of the symmetric monoidal functors spanned by the ⊗-excisive continuous ones. Every
⊗-excisive continuous functor is exactly one of its objects
(`BManifold.HomologyTheory.existsUnique_toHom_eq_iff`). Without continuity the values on disks do
not determine a functor: `Checks.ExcisionAlone.exists_isExcisive`.

See more: ayala-francis-primer p.46
See more: ayala-francis-tanaka-stratified p.33
See more: ayala-francis-tanaka-stratified p.34
Convention: continuity on sequential unions is part of the notion, as in Ayala–Francis–Tanaka; without it a functor is not determined by disks on manifolds that are not finitary. -/
def HomologyTheory (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) :
    SSet.QCat.{1} :=
  ⟨(fullSubcomplex (FunTensor (mfldTensor.proj B P) q : SSet.{1})
      {F | IsExcisive B q ((homVertexEquiv (mfldTensor B P) V).symm F.1) ∧
        IsContinuous B q ((homVertexEquiv (mfldTensor B P) V).symm F.1)} : SSet.{1}),
    inferInstance⟩

variable (B) in
/-- The `∞`-category `Alg_Disk(B)(V)` of *`Disk(B)`-algebras* in `V`: the symmetric monoidal
functors to `V` from the disks under disjoint union. Its objects are these functors, each once
(`BManifold.AlgDisk.existsUnique_toHom_eq_iff`). Factorization homology is left adjoint to
restriction to disks (`FurtherTheorems.DiskRestriction.exists_adjunction_algDisk`).

See more: ayala-francis-primer p.46
See more: ayala-francis-tanaka-stratified p.17
Convention: symmetric monoidal ∞-categories are their categories of operators over pointed finite sets, that of disks being `BManifold.Disk`. -/
def AlgDisk (P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology) :
    SSet.QCat.{1} :=
  ⟨(FunTensor (Disk.proj B P) q : SSet.{1}), inferInstance⟩

/-- The functor on disks underlying a `Disk(B)`-algebra: a vertex of the `∞`-category of
algebras is a vertex of the simplicial set of maps from `Disk(B)` to `V`, which is a map. The
functors that underlie an algebra are the symmetric monoidal ones, each underlying one algebra
(`BManifold.AlgDisk.existsUnique_toHom_eq_iff`).

See more: standard textbooks -/
def AlgDisk.toHom (A : (AlgDisk B q P).obj _⦋0⦌) : (Disk B P : SSet.{1}) ⟶ V :=
  (homVertexEquiv _ V).symm A.1

/-- The functor on `B`-manifolds underlying a homology theory: a vertex of the `∞`-category of
homology theories is a vertex of the simplicial set of maps from `Mfld(B)` to `V`, which is a
map. The functors that underlie a homology theory are the ⊗-excisive continuous ones, each
underlying one theory (`BManifold.HomologyTheory.existsUnique_toHom_eq_iff`).

See more: standard textbooks -/
def HomologyTheory.toHom (F : (HomologyTheory B q P).obj _⦋0⦌) : mfldTensor B P ⟶ V :=
  (homVertexEquiv _ V).symm F.1.1

/-- The functor `R` *is the restriction `ι^*`* along the inclusion of `Disk(B)` in `Mfld(B)`: on
the whole `∞`-category of symmetric monoidal functors from `B`-manifolds to `V`, with values in
algebras, it is precomposition with the inclusion, on objects and on all simplices. There is exactly
one such functor: `BManifold.existsUnique_isRestriction`.

See more: ayala-francis-primer p.46
Convention: a property of a functor, which determines it, algebras being a simplicial subset of all maps. -/
def IsRestriction (R : (⟨(FunTensor (mfldTensor.proj B P) q : SSet.{1}), inferInstance⟩ :
    SSet.QCat.{1}) ⟶ AlgDisk B q P) : Prop :=
  R.hom ≫ (FunTensor (Disk.proj B P) q).ι =
    (FunTensor (mfldTensor.proj B P) q).ι ≫ (MonoidalClosed.pre (Disk B P).ι).app V

/-- The functor `F` on `B`-manifolds *restricts to* the `Disk(B)`-algebra `A`: it is an object of
the `∞`-category of symmetric monoidal functors, and the functor `ι^*` of precomposition with the
inclusion of disks sends it to an algebra that is equivalent to `A` in the `∞`-category of
algebras. There is exactly one functor `ι^*` on the `∞`-category of symmetric monoidal functors
(`BManifold.existsUnique_isRestriction`), and `F` restricts to `A` exactly when its value at `F` is
equivalent to `A` (`BManifold.IsRestriction.restrictsTo_iff`).

See more: ayala-francis-primer p.46
See more: ayala-francis-tanaka-stratified p.18
Convention: equivalent means joined by an invertible edge of the ∞-category of algebras; ι^* is taken on the ∞-categories of all functors, that of symmetric monoidal ones being its restriction (`BManifold.IsRestriction`). -/
def RestrictsTo (F : mfldTensor B P ⟶ V) (A : (AlgDisk B q P).obj _⦋0⦌) : Prop :=
  ∃ (G : (FunTensor (mfldTensor.proj B P) q : SSet.{1}) _⦋0⦌) (A' : (AlgDisk B q P).obj _⦋0⦌),
    (homVertexEquiv _ V).symm G.1 = F ∧
      A'.1 = ((MonoidalClosed.pre (Disk B P).ι).app V).app _ G.1 ∧
        ∃ e : Edge A' A, IsInvertibleEdge e

/-- The functor `res` from homology theories to `Disk(B)`-algebras *is the restriction to
disks*: the inclusion of homology theories in all symmetric monoidal functors followed by the
restriction `ι^*` of the latter. There is exactly one such functor when `P` is a property that
manifolds may be asked to have, such as second countability:
`BManifold.existsUnique_isDiskRestriction`. It takes a homology theory `F` to the algebra whose
functor is the composite of the inclusion of disks and `F`: `BManifold.IsDiskRestriction.toHom_app`.

See more: ayala-francis-primer p.46
Convention: the restriction in the theorem on homology theories is that of all symmetric monoidal functors (`BManifold.IsRestriction`) on the full subcategory of homology theories. -/
def IsDiskRestriction (res : HomologyTheory B q P ⟶ AlgDisk B q P) : Prop :=
  ∃ R, IsRestriction q R ∧ res.hom = (fullSubcomplex _ _).ι ≫ R.hom

end BManifold
