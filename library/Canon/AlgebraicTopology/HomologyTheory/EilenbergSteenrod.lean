import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.EilenbergSteenrod
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UnitInterval
import Canon.Topology.Homotopy.NDRPair
import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.AlgebraicTopology.LoopSpace.Recognition

universe u

open CategoryTheory Limits

noncomputable section

namespace TopCat

/-- A (Hurewicz) cofibration: `i` has the homotopy extension property against every space.

See more: Ayala–Francis, Factorization homology of topological manifolds, §1, unnumbered
(introduced just before Theorem 1.1).
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
def IsCofibration {A X : TopCat.{u}} (i : A ⟶ X) : Prop :=
  ∀ (W : TopCat.{u}) (f : C(X, W)) (H : C(A × unitInterval, W)), (∀ a, H (a, 0) = f (i a)) →
    ∃ H' : C(X × unitInterval, W), (∀ x, H' (x, 0) = f x) ∧ ∀ a t, H' (i a, t) = H (a, t)

/-- `Spaces^fin`: the spaces homotopy equivalent to a finite CW complex. The finite CW complex
`Y` is Hausdorff (`T2Space Y`: Mathlib's `Topology.CWComplex` does not ask it) and carries a
finite CW structure on `Set.univ`; `X` is homotopy equivalent to `Y`.

See more: Ayala–Francis, Factorization homology of topological manifolds, §1, unnumbered
(introduced just before Theorem 1.1).
Catalogue: qt-def-generalized-homology-theory-eilenberg-steenrod-axioms. -/
def finiteCW : ObjectProperty TopCat.{u} := fun X =>
  ∃ Y : TopCat.{u}, T2Space Y ∧
    (∃ h : Topology.CWComplex (Set.univ : Set Y), letI := h;
      Topology.RelCWComplex.Finite (Set.univ : Set Y)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv X Y)

end TopCat

open unitInterval

namespace PointedTopCat

/-- The one-point based space `pt`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.27.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
def point : PointedTopCat.{u} := of PUnit.{u + 1} PUnit.unit

/-- Stand-in for Davis–Kirk's `K*`: based spaces `(X, x₀)` with `X` compactly generated in the
sense of Def. 6.1 (Hausdorff, and `CompactlyGeneratedSpace`) and `({x₀}, X)` an NDR pair (a
nondegenerate basepoint).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.27.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-def-category-of-well-pointed-compactly-generated-spaces. -/
def wellPointedCG : ObjectProperty PointedTopCat.{u} := fun X =>
  T2Space X.right ∧ CompactlyGeneratedSpace X.right ∧
    Nonempty (ContinuousMap.NDRPair ({X.pt} : Set X.right))

/-- The relation generating the reduced mapping cone of `f : X → Y`: `(x, 1) ∼ f x`, and
`X × {0} ∪ {x₀} × I` is collapsed to the basepoint `y₀`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.27.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-def-mapping-cone. -/
def MappingConeRel {X Y : PointedTopCat.{u}} (f : X ⟶ Y) (a b : X.right × I ⊕ Y.right) :
    Prop :=
  (∃ x, a = .inl (x, 1) ∧ b = .inr (f.right.hom x)) ∨
    ∃ p : X.right × I, (p.1 = X.pt ∨ p.2 = 0) ∧ a = .inl p ∧ b = .inr Y.pt

/-- The reduced mapping cone `C_f = Y ∪_f CX` of a based map `f : X → Y`, based at `y₀`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.27.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-def-mapping-cone. -/
def mappingCone {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : PointedTopCat.{u} :=
  of (Quot (MappingConeRel f)) (Quot.mk _ (.inr Y.pt))

/-- The inclusion `j : Y → C_f`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.27.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-def-mapping-cone. -/
def mappingCone.incl {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : Y ⟶ mappingCone f :=
  Under.homMk (TopCat.ofHom ⟨fun y ↦ Quot.mk _ (.inr y), continuous_quot_mk.comp continuous_inr⟩)
    (by ext ⟨⟩; rfl)

/-- The quotient `C_f → C_f / Y = SX`, `[x, t] ↦ [x, t]`, `Y ↦ ∗`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 8, §4; Chapter 14, §1 and §4; Schwede,
Global homotopy theory, arXiv:1802.09382, Construction 3.1.31; Malkiewich, Spectra and stable
homotopy theory.
Catalogue: ht-def-mapping-cone. -/
def mappingCone.toSuspension {X Y : PointedTopCat.{u}} (f : X ⟶ Y) :
    mappingCone f ⟶ suspension.obj X :=
  Under.homMk (TopCat.ofHom ⟨Quot.lift (Sum.elim (fun p ↦ Quot.mk _ p)
      fun _ ↦ Quot.mk _ (X.pt, 0)) (by
        rintro _ _ (⟨x, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩)
        · exact Quot.sound ⟨.inr (.inr rfl), .inr (.inl rfl)⟩
        · exact Quot.sound ⟨hp.imp_right .inl, .inr (.inl rfl)⟩),
      continuous_quot_lift _ (continuous_quot_mk.sumElim continuous_const)⟩)
    (by ext ⟨⟩; rfl)

/-- The wedge `⋁ⱼ Xⱼ` of a family of based spaces: `∗ ⊔ ∐ⱼ Xⱼ` with every basepoint identified
with `∗`. The wedge of the empty family is the point.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §18.7, Definition (1).
Catalogue: ht-def-wedge-sum. -/
def wedge {J : Type u} (X : J → PointedTopCat.{u}) : PointedTopCat.{u} :=
  of (Quot fun a b : PUnit.{u + 1} ⊕ Σ j, (X j).right ↦
      a = .inl ⟨⟩ ∧ ∃ j, b = .inr ⟨j, (X j).pt⟩) (Quot.mk _ (.inl ⟨⟩))

/-- The inclusion `Xⱼ → ⋁ⱼ Xⱼ`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §18.7, Definition (1).
Catalogue: ht-def-wedge-sum. -/
def wedge.ι {J : Type u} (X : J → PointedTopCat.{u}) (j : J) : X j ⟶ wedge X :=
  Under.homMk (TopCat.ofHom ⟨fun x ↦ Quot.mk _ (.inr ⟨j, x⟩),
      continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩)
    (by ext ⟨⟩; exact (Quot.sound ⟨rfl, j, rfl⟩).symm)

/-- `X ↦ X₊`: `X` with a disjoint basepoint.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 8, §4; Chapter 14, §1 and §4; Schwede,
Global homotopy theory, arXiv:1802.09382, Construction 3.1.31; Malkiewich, Spectra and stable
homotopy theory.
Catalogue: ht-not-disjoint-basepoint-construction-x. -/
def addBasepoint : TopCat.{u} ⥤ PointedTopCat.{u} where
  obj X := of (X ⊕ PUnit.{u + 1}) (.inr ⟨⟩)
  map f := Under.homMk (TopCat.ofHom ⟨Sum.map f.hom id, f.hom.continuous.sumMap continuous_id⟩)
    (by ext ⟨⟩; rfl)
  map_id _ := by ext (x | x) <;> rfl
  map_comp _ _ := by ext (x | x) <;> rfl

end PointedTopCat

namespace TopPair

open PointedTopCat

/-- Stand-in for Davis–Kirk's `K2`: pairs `(X, A)` of compactly generated spaces (Def. 6.1: `X`
Hausdorff; `A` is then Hausdorff as a subspace) that are NDR pairs.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.29.
See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-the-category-k2-of-ndr-pairs. -/
def ndrPairs : ObjectProperty TopPair.{u} := fun P =>
  T2Space P.fst ∧ CompactlyGeneratedSpace P.fst ∧ CompactlyGeneratedSpace P.snd ∧
    Nonempty (ContinuousMap.NDRPair (Set.range P.map))

/-- The subset `A₊ = A ⊔ {+}` of `X₊`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-con-unreduced-homology-functors-hn-dn-built-from-a-reduced-homol. -/
def plusSet (P : TopPair.{u}) : Set (P.fst ⊕ PUnit.{u + 1}) :=
  {x | (∃ a, x = .inl (P.map a)) ∨ x = .inr ⟨⟩}

/-- `(X, A) ↦ X₊/A₊`, based at the collapsed `A₊` (for `A = ∅` this is `X₊`).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-con-unreduced-homology-functors-hn-dn-built-from-a-reduced-homol. -/
def plusQuotient : TopPair.{u} ⥤ PointedTopCat.{u} where
  obj P := PointedTopCat.of (Quot fun a b : P.fst ⊕ PUnit.{u + 1} ↦ a ∈ plusSet P ∧ b ∈ plusSet P)
    (Quot.mk _ (.inr ⟨⟩))
  map {P Q} f :=
    have hf (x : P.fst ⊕ PUnit.{u + 1}) (hx : x ∈ plusSet P) :
        Sum.map (Hom.fst f) id x ∈ plusSet Q := by
      rcases hx with ⟨a, rfl⟩ | rfl
      · exact .inl ⟨Hom.snd f a, by rw [Hom.w_apply]; rfl⟩
      · exact .inr rfl
    Under.homMk (TopCat.ofHom ⟨Quot.map (Sum.map (Hom.fst f) id)
        fun _ _ h ↦ ⟨hf _ h.1, hf _ h.2⟩,
      continuous_quot_map _ ((Hom.fst f).hom.continuous.sumMap continuous_id)⟩)
      (by ext ⟨⟩; rfl)
  map_id _ := by ext q; induction q using Quot.ind; rename_i x; rcases x with x | x <;> rfl
  map_comp _ _ := by ext q; induction q using Quot.ind; rename_i x; rcases x with x | x <;> rfl

/-- The quotient map `X₊ → X₊/A₊`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology.
Catalogue: ht-con-unreduced-homology-functors-hn-dn-built-from-a-reduced-homol. -/
def plusQuotient.π (P : TopPair.{u}) : addBasepoint.obj P.fst ⟶ plusQuotient.obj P :=
  Under.homMk (TopCat.ofHom ⟨Quot.mk _, continuous_quot_mk⟩) (by ext ⟨⟩; rfl)

/-- The collapse `Ci → X₊/A₊` of the cone on `A₊`, for `i : A₊ → X₊`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 8, §4; Chapter 14, §1 and §4; Schwede,
Global homotopy theory, arXiv:1802.09382, Construction 3.1.31; Malkiewich, Spectra and stable
homotopy theory.
Catalogue: ht-con-unreduced-homology-functors-hn-dn-built-from-a-reduced-homol. -/
def coneCollapse (P : TopPair.{u}) :
    mappingCone (addBasepoint.map P.map) ⟶ plusQuotient.obj P :=
  Under.homMk (TopCat.ofHom ⟨Quot.lift (Sum.elim (fun _ ↦ Quot.mk _ (.inr ⟨⟩))
      fun y ↦ Quot.mk _ y) (by
        rintro _ _ (⟨x | x, rfl, rfl⟩ | ⟨p, -, rfl, rfl⟩)
        · exact Quot.sound ⟨.inr rfl, .inl ⟨x, rfl⟩⟩
        · rfl
        · rfl),
      continuous_quot_lift _ (continuous_const.sumElim continuous_quot_mk)⟩)
    (by ext ⟨⟩; rfl)

/-- The excision inclusion `(A, A ∩ B) → (X, B)` for subsets `A, B ⊆ X`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 8, §4; Chapter 14, §1 and §4; Schwede,
Global homotopy theory, arXiv:1802.09382, Construction 3.1.31; Malkiewich, Spectra and stable
homotopy theory.
Catalogue: ht-def-homology-theory-eilenberg-steenrod-axioms-generalized. -/
def excisionMap (X : TopCat.{u}) (A B : Set X) :
    ofSubset (X := TopCat.of A) {a | a.1 ∈ B} ⟶ ofSubset B :=
  ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun a ↦ ⟨a.1.1, a.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

/-- The disjoint union `(∐ⱼ Xⱼ, ∐ⱼ Aⱼ)` of a family of pairs (`∐ⱼ Aⱼ → ∐ⱼ Xⱼ` is an embedding).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 13, §1 (Additivity); Guillou,
Equivariant homotopy and cohomology.
Catalogue: ht-def-additive-homology-theory-2. -/
abbrev sigma {J : Type u} (P : J → TopPair.{u}) : TopPair.{u} :=
  have h : Topology.IsEmbedding (Sigma.map (fun j : J ↦ j) fun j (a : (P j).snd) ↦ (P j).map a) :=
    (Topology.isEmbedding_sigmaMap Function.injective_id).2 fun j ↦ (P j).isEmbedding_map
  of (X := TopCat.of (Σ j, (P j).fst)) (A := TopCat.of (Σ j, (P j).snd))
    (TopCat.ofHom ⟨_, h.continuous⟩) h

/-- The inclusion `(Xⱼ, Aⱼ) → (∐ Xⱼ, ∐ Aⱼ)`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 13, §1 (Additivity); Guillou,
Equivariant homotopy and cohomology.
Catalogue: ht-def-additive-homology-theory-2. -/
def sigma.ι {J : Type u} (P : J → TopPair.{u}) (j : J) : P j ⟶ sigma P :=
  ofHom (TopCat.ofHom ⟨Sigma.mk (β := fun k ↦ (P k).fst) j, continuous_sigmaMk⟩)
    (TopCat.ofHom ⟨Sigma.mk (β := fun k ↦ (P k).snd) j, continuous_sigmaMk⟩) (by ext; rfl)

end TopPair

/-- The based space `(X, x₀)` as the pair `(X, {x₀})`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 14, §1 and §3; Malkiewich, Spectra and
stable homotopy theory, Definition 2.5.2.
Catalogue: ht-con-reduced-homology-theory-from-an-unreduced-homology-theory. -/
def PointedTopCat.toPair : PointedTopCat.{u} ⥤ TopPair.{u} where
  obj X := TopPair.ofSubset ({X.pt} : Set X.right)
  map {X Y} f :=
    have hf (x : ({X.pt} : Set X.right)) : f.right.hom x.1 ∈ ({Y.pt} : Set Y.right) := by
      rw [Set.mem_singleton_iff.1 x.2]
      exact ConcreteCategory.congr_hom (Under.w f) PUnit.unit
    TopPair.ofHom f.right (TopCat.ofHom ⟨fun x ↦ ⟨f.right.hom x.1, hf x⟩,
      (f.right.hom.continuous.comp continuous_subtype_val).subtype_mk hf⟩) (by ext; rfl)
  map_id _ := by rfl
  map_comp _ _ := by rfl

namespace PointedTopCat

/-- The base `X ⊆ CX` of the reduced cone `CX = C_{𝟙 X}`, the image of `X × {1}`, based at `x₀`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 14, §1 and §3; Malkiewich, Spectra and
stable homotopy theory, Definition 2.5.2.
Catalogue: ht-con-reduced-homology-theory-from-an-unreduced-homology-theory. -/
def coneBase (X : PointedTopCat.{u}) : PointedTopCat.{u} :=
  of (Set.range (mappingCone.incl (𝟙 X)).right.hom) ⟨_, X.pt, rfl⟩

/-- The map `X → X ⊆ CX`, `x ↦ [x, 1]`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 14, §1 and §3; Malkiewich, Spectra and
stable homotopy theory, Definition 2.5.2.
Catalogue: ht-con-reduced-homology-theory-from-an-unreduced-homology-theory. -/
def coneBase.ι (X : PointedTopCat.{u}) : X ⟶ coneBase X :=
  Under.homMk (TopCat.ofHom ⟨fun x ↦ ⟨_, x, rfl⟩,
      (mappingCone.incl (𝟙 X)).right.hom.continuous.subtype_mk _⟩) (by ext ⟨⟩; rfl)

/-- The pair `(CX, X)`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 14, §1 and §3; Malkiewich, Spectra and
stable homotopy theory, Definition 2.5.2.
Catalogue: ht-con-reduced-homology-theory-from-an-unreduced-homology-theory. -/
abbrev conePair (X : PointedTopCat.{u}) : TopPair.{u} :=
  TopPair.ofSubset (Set.range (mappingCone.incl (𝟙 X)).right.hom)

/-- The map of pairs `(CX, X) → (SX, {∗})` collapsing the base.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.8.2.
See more: May, A Concise Course in Algebraic Topology, Chapter 14, §1 and §3; Malkiewich, Spectra and
stable homotopy theory, Definition 2.5.2.
Catalogue: ht-con-reduced-homology-theory-from-an-unreduced-homology-theory. -/
def conePair.toSuspension (X : PointedTopCat.{u}) :
    conePair X ⟶ toPair.obj (suspension.obj X) :=
  TopPair.ofHom (mappingCone.toSuspension (𝟙 X)).right
    (TopCat.ofHom ⟨fun _ ↦ ⟨(suspension.obj X).pt, rfl⟩, continuous_const⟩)
    (by ext ⟨_, x, rfl⟩; rfl)

end PointedTopCat

open PointedTopCat TopPair
