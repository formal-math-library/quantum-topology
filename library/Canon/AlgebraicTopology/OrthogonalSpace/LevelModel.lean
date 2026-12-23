import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily
import Canon.AlgebraicTopology.ModelCategory.Monoidal
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Category.TopCat.Sphere

universe u

open CategoryTheory Limits HomotopicalAlgebra
open scoped Matrix

/-- The category `ℒ` in coordinates: objects `ℝⁿ`, morphisms the linear isometric embeddings
`ℝⁿ → ℝᵏ`, i.e. the `k × n` real matrices `A` with `Aᵀ A = 1`, composed by matrix product.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
structure CoordLinearIsometryCat : Type where
  /-- The dimension `n` of the object `ℝⁿ`. -/
  dim : ℕ

/-- Composition of linear isometric embeddings is the matrix product `B A` of `A` then `B`.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
instance : Category CoordLinearIsometryCat where
  Hom n k := {A : Matrix (Fin k.dim) (Fin n.dim) ℝ // Aᵀ * A = 1}
  id n := ⟨1, by rw [Matrix.transpose_one, Matrix.mul_one]⟩
  comp f g := ⟨g.1 * f.1, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.1ᵀ, g.2, Matrix.one_mul, f.2]⟩
  id_comp f := Subtype.ext (Matrix.mul_one _)
  comp_id f := Subtype.ext (Matrix.one_mul _)
  assoc f g h := Subtype.ext (Matrix.mul_assoc _ _ _).symm

/-- The space `L(ℝⁿ, ℝᵏ)` of linear isometric embeddings, a subspace of the matrices.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
instance (n k : CoordLinearIsometryCat) : TopologicalSpace (n ⟶ k) :=
  inferInstanceAs (TopologicalSpace {A : Matrix (Fin k.dim) (Fin n.dim) ℝ // Aᵀ * A = 1})

namespace OrthogonalSpace

/-- A functor `Y : ℒ ⥤ TopCat` is continuous: each `ℒ(n, k) × Y(n) → Y(k)` is continuous.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
def IsContinuous (Y : CoordLinearIsometryCat ⥤ TopCat.{u}) : Prop :=
  ∀ n k : CoordLinearIsometryCat, Continuous fun p : (n ⟶ k) × Y.obj n => (Y.map p.1).hom p.2

/-- The objects `ℝⁿ` with `n ≤ m` (none when `m < 0`), spanning `ℒ_{≤m}`.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
def atMost (m : ℤ) : ObjectProperty CoordLinearIsometryCat := fun n => (n.dim : ℤ) ≤ m

/-- A functor on the full subcategory of `ℒ` on `P` is continuous (objects of `spc_m`).
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
def IsContinuousOn (P : ObjectProperty CoordLinearIsometryCat)
    (Y : P.FullSubcategory ⥤ TopCat.{u}) : Prop :=
  ∀ a b : P.FullSubcategory, Continuous fun p : (a.obj ⟶ b.obj) × Y.obj a =>
    (Y.map (ObjectProperty.homMk p.1)).hom p.2

end OrthogonalSpace

/-- The category `spc` of orthogonal spaces: continuous functors `ℒ ⥤ TopCat` and all natural
transformations.  Schwede's spaces are compactly generated and weak Hausdorff, with the products of
such spaces.  Here every topological space is allowed, with the ordinary product, so this category
is larger and its box product is not associative.  Over the compactly generated spaces `KTop` the
box product with its isomorphisms is `EnrichedCopresheaf.BoxProduct`.
Convention: the values are arbitrary topological spaces, with the ordinary product.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
abbrev OrthogonalSpace : Type (u + 1) :=
  ObjectProperty.FullSubcategory OrthogonalSpace.IsContinuous.{u}

/-- The category of `G`-spaces: actions of `G` on spaces with `G × X → X` continuous.
See more: Schwede, Global homotopy theory, p. 64-65, unnumbered (recalled definition).
Catalogue: ht-def-f-m-cofibration-of-o-m-spaces. -/
abbrev GSpaceCat (G : Type) [Monoid G] [TopologicalSpace G] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : Action TopCat.{u} G =>
    Continuous fun p : G × X.V => (X.ρ p.1).hom p.2

namespace GSpaceCat

/-- The `H`-fixed points `X^H = {x | h x = x for h ∈ H}`, a subspace of `X`.
See more: Schwede, Global homotopy theory, p. 64-65, unnumbered (recalled definition).
Catalogue: ht-def-f-m-cofibration-of-o-m-spaces. -/
def fixedPoints {G : Type} [Monoid G] [TopologicalSpace G] (H : Set G) :
    GSpaceCat.{u} G ⥤ TopCat.{u} where
  obj X := TopCat.of {x : X.obj.V // ∀ g ∈ H, (X.obj.ρ g).hom x = x}
  map f := TopCat.ofHom ⟨fun x => ⟨f.hom.hom.hom x.1, fun g hg => by
      have h := congrArg (fun φ => φ.hom x.1) (f.hom.comm g)
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at h
      rw [← h, x.2 g hg]⟩, (f.hom.hom.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The `O(m)`-space `O(m)/H × T`, `O(m)` acting on the left factor, functorial in the space `T`.
See more: Schwede, Global homotopy theory, proof of Proposition 1.4.3, p. 66 (the set I_F).
Catalogue: ht-con-generating-cofibrations-i-f-of-the-f-level-model-structure. -/
def orbitCell {m : ℕ} (H : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) :
    TopCat.{u} ⥤ GSpaceCat.{u} (Matrix.orthogonalGroup (Fin m) ℝ) where
  obj T := ⟨{ V := TopCat.of ((Matrix.orthogonalGroup (Fin m) ℝ ⧸ H) × T)
              ρ := { toFun := fun A => TopCat.ofHom ⟨fun p => (A • p.1, p.2),
                        by fun_prop⟩
                     map_one' := TopCat.ext fun p => Prod.ext (one_smul _ p.1) rfl
                     map_mul' := fun A B => TopCat.ext fun p => Prod.ext (mul_smul A B p.1) rfl } },
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)⟩
  map g := ObjectProperty.homMk
    { hom := TopCat.ofHom ⟨Prod.map id g.hom, continuous_id.prodMap g.hom.continuous⟩
      comm := fun _ => rfl }

/-- `F(m)`-cofibrations: maps with the left lifting property against every `q` of `O(m)`-spaces
with `q^H` a weak equivalence and a Serre fibration for all `H ∈ F(m)`.
See more: Schwede, Global homotopy theory, p. 64-65, unnumbered (recalled definition).
Catalogue: ht-def-f-m-cofibration-of-o-m-spaces. -/
def fmCofibrations [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]
    (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) (m : ℕ) :
    MorphismProperty (GSpaceCat.{u} (Matrix.orthogonalGroup (Fin m) ℝ)) := fun _ _ i =>
  ∀ ⦃A B⦄ (q : A ⟶ B), (∀ H ∈ GlobalFamily.orthogonal F m,
    weakEquivalences TopCat ((fixedPoints (H : Set _)).map q) ∧
      fibrations TopCat ((fixedPoints (H : Set _)).map q)) → HasLiftingProperty i q

end GSpaceCat

namespace OrthogonalSpace

/-- Restriction `Y ↦ Y_{≤m}` to the full subcategory of `ℒ` on `P`.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
def restrict (P : ObjectProperty CoordLinearIsometryCat) :
    OrthogonalSpace.{u} ⥤ ObjectProperty.FullSubcategory (IsContinuousOn.{u} P) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj P.ι)
    fun Y a b => Y.2 a.obj b.obj

/-- Evaluation `Y ↦ Y(ℝᵐ)`, an `O(m)`-space through `A ↦ Y(A)`.
See more: Schwede, Global homotopy theory, p. 33, prose.
Catalogue: ht-not-the-functor-g-m-left-adjoint-to-evaluation-at-r-m. -/
def eval (m : ℕ) : OrthogonalSpace.{u} ⥤ GSpaceCat.{u} (Matrix.orthogonalGroup (Fin m) ℝ) where
  obj Y := ⟨{ V := Y.obj.obj ⟨m⟩
              ρ := { toFun := fun A => Y.obj.map ⟨A.1, (Matrix.mem_orthogonalGroup_iff' _ _).1 A.2⟩
                     map_one' := Y.obj.map_id ⟨m⟩
                     map_mul' := fun A B => Y.obj.map_comp (X := ⟨m⟩)
                       ⟨B.1, (Matrix.mem_orthogonalGroup_iff' _ _).1 B.2⟩
                       ⟨A.1, (Matrix.mem_orthogonalGroup_iff' _ _).1 A.2⟩ } },
    (Y.2 ⟨m⟩ ⟨m⟩).comp
      ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
        continuous_snd)⟩
  map f := ObjectProperty.homMk { hom := f.hom.app ⟨m⟩, comm := fun _ => f.hom.naturality _ }

section Skeleton

variable [∀ m : ℤ, (restrict.{u} (atMost m)).IsRightAdjoint]

/-- The `m`-skeleton `sk_m Y = l_m(Y_{≤m})`, `l_m` the left adjoint of restriction to `ℒ_{≤m}`;
`sk_m Y` is the empty orthogonal space for `m < 0`.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
noncomputable def skeleton (m : ℤ) : OrthogonalSpace.{u} ⥤ OrthogonalSpace.{u} :=
  restrict (atMost m) ⋙ (restrict (atMost m)).leftAdjoint

/-- The morphism `i_m : sk_m Y → Y`, the counit of the adjunction `(l_m, (-)_{≤m})`.
See more: Schwede, Global homotopy theory, Definition 1.2.2.
Catalogue: ht-def-skeleton-skeletal-filtration. -/
noncomputable def skeletonι (m : ℤ) : skeleton.{u} m ⟶ 𝟭 _ :=
  (Adjunction.ofIsRightAdjoint (restrict (atMost m))).counit

/-- The `m`th latching space `L_m Y = (sk_{m-1} Y)(ℝᵐ)`, an `O(m)`-space; `L_0 Y` is empty.
See more: Schwede, Global homotopy theory, Definition 1.2.2 (continued).
Catalogue: ht-def-latching-object-and-latching-map. -/
noncomputable def latchingObject (m : ℕ) :
    OrthogonalSpace.{u} ⥤ GSpaceCat.{u} (Matrix.orthogonalGroup (Fin m) ℝ) :=
  skeleton ((m : ℤ) - 1) ⋙ eval m

/-- The `m`th latching map `ν_m = i_{m-1}(ℝᵐ) : L_m Y → Y(ℝᵐ)`, `O(m)`-equivariant.
See more: Schwede, Global homotopy theory, Definition 1.2.2 (continued).
Catalogue: ht-def-latching-object-and-latching-map. -/
noncomputable def latchingMap (m : ℕ) : latchingObject.{u} m ⟶ eval m :=
  Functor.whiskerRight (skeletonι _) (eval m)

/-- The relative latching map `ν_m f : X(ℝᵐ) ∪_{L_m X} L_m Y → Y(ℝᵐ)` of `f : X → Y`.
See more: Schwede, Global homotopy theory, Definition 1.4.2 (third bullet).
Catalogue: ht-def-f-cofibration-of-orthogonal-spaces. -/
noncomputable def relativeLatchingMap [∀ m : ℕ, HasPushouts (GSpaceCat.{u}
    (Matrix.orthogonalGroup (Fin m) ℝ))] (m : ℕ) {X Y : OrthogonalSpace.{u}} (f : X ⟶ Y) :
    pushout ((latchingMap m).app X) ((latchingObject m).map f) ⟶ (eval m).obj Y :=
  pushout.desc ((eval m).map f) ((latchingMap m).app Y) ((latchingMap m).naturality f).symm

variable (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)

/-- `F`-cofibrations: every relative latching map `ν_m f` is an `F(m)`-cofibration.
See more: Schwede, Global homotopy theory, Definition 1.4.2 (third bullet).
Catalogue: ht-def-f-cofibration-of-orthogonal-spaces. -/
def fCofibrations [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]
    [∀ m : ℕ, HasPushouts (GSpaceCat.{u} (Matrix.orthogonalGroup (Fin m) ℝ))] :
    MorphismProperty OrthogonalSpace.{u} := fun _ _ f =>
  ∀ m : ℕ, GSpaceCat.fmCofibrations F m (relativeLatchingMap m f)

end Skeleton

variable (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)

/-- `F`-level equivalences: `f(V)^G` is a weak equivalence for all `G ∈ F`, `G`-representations `V`.
See more: Schwede, Global homotopy theory, Definition 1.4.2 (first bullet).
Catalogue: ht-def-f-level-equivalence-of-orthogonal-spaces. -/
def fLevelEquivalences [CategoryWithWeakEquivalences TopCat.{u}] :
    MorphismProperty OrthogonalSpace.{u} := fun _ _ f =>
  ∀ (G : Type) [Group G] [TopologicalSpace G], F G → ∀ (n : ℕ)
    (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ), Continuous ρ →
      weakEquivalences TopCat ((GSpaceCat.fixedPoints (Set.range ρ)).map ((eval n).map f))

/-- `F`-level fibrations: `f(V)^G` is a Serre fibration for all `G ∈ F`, `G`-representations `V`.
See more: Schwede, Global homotopy theory, Definition 1.4.2 (second bullet).
Catalogue: ht-def-f-level-fibration-of-orthogonal-spaces. -/
def fLevelFibrations [CategoryWithFibrations TopCat.{u}] :
    MorphismProperty OrthogonalSpace.{u} := fun _ _ f =>
  ∀ (G : Type) [Group G] [TopologicalSpace G], F G → ∀ (n : ℕ)
    (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ), Continuous ρ →
      fibrations TopCat ((GSpaceCat.fixedPoints (Set.range ρ)).map ((eval n).map f))

variable [∀ m : ℕ, (eval.{u} m).IsRightAdjoint]

/-- The functor `G_m : O(m)T → spc`, the left adjoint of `Y ↦ Y(ℝᵐ)` (`G_m = L_{O(m),ℝᵐ}`).
See more: Schwede, Global homotopy theory, p. 33, prose.
Catalogue: ht-not-the-functor-g-m-left-adjoint-to-evaluation-at-r-m. -/
noncomputable def freeFunctor (m : ℕ) :
    GSpaceCat.{u} (Matrix.orthogonalGroup (Fin m) ℝ) ⥤ OrthogonalSpace.{u} :=
  (eval m).leftAdjoint

/-- `I_F`: the maps `G_m(O(m)/H × ∂Dᵏ → O(m)/H × Dᵏ)` for `m, k ≥ 0` and `H ∈ F(m)`.
See more: Schwede, Global homotopy theory, proof of Proposition 1.4.3, p. 66 (the set I_F).
Catalogue: ht-con-generating-cofibrations-i-f-of-the-f-level-model-structure. -/
noncomputable def generatingCofibrations : MorphismProperty OrthogonalSpace.{u} :=
  MorphismProperty.ofHoms fun i : Σ m : ℕ, GlobalFamily.orthogonal F m × ℕ =>
    (freeFunctor i.1).map ((GSpaceCat.orbitCell i.2.1.1).map (TopCat.diskBoundaryInclusion i.2.2))

/-- `J_F`: the maps `G_m(O(m)/H × Dᵏ × {0} → O(m)/H × Dᵏ × [0, 1])`, `m, k ≥ 0`, `H ∈ F(m)`.
See more: Schwede, Global homotopy theory, proof of Proposition 1.4.3, p. 66 (the set J_F).
Catalogue: ht-con-generating-acyclic-cofibrations-j-f-of-the-f-level-model-str. -/
noncomputable def generatingAcyclicCofibrations : MorphismProperty OrthogonalSpace.{u} :=
  MorphismProperty.ofHoms fun i : Σ m : ℕ, GlobalFamily.orthogonal F m × ℕ =>
    (freeFunctor i.1).map ((GSpaceCat.orbitCell i.2.1.1).map
      (TopCat.ofHom ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩ :
        TopCat.disk i.2.2 ⟶ TopCat.of (TopCat.disk.{u} i.2.2 × unitInterval)))

/-- `I^str`: `I_F` for `F = All`, i.e. `G_m(O(m)/H × i_k)` for every closed `H ≤ O(m)`.
See more: Schwede, Global homotopy theory, proof of Proposition 1.2.10, and p. 36 (unnumbered).
Catalogue: ht-con-generating-flat-cofibrations-i-str-of-the-strong-level-model. -/
noncomputable def strongGeneratingCofibrations : MorphismProperty OrthogonalSpace.{u} :=
  generatingCofibrations fun _ _ _ => True

/-- `J^str`: `J_F` for `F = All`, i.e. `G_m(O(m)/H × j_k)` for every closed `H ≤ O(m)`.
See more: Schwede, Global homotopy theory, proof of Proposition 1.2.10, and p. 36-37 (unnumbered).
Catalogue: ht-con-generating-acyclic-cofibrations-j-str-of-the-strong-level-mo. -/
noncomputable def strongGeneratingAcyclicCofibrations : MorphismProperty OrthogonalSpace.{u} :=
  generatingAcyclicCofibrations fun _ _ _ => True

end OrthogonalSpace
