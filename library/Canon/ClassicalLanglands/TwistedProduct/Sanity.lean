/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.TwistedProduct
import Canon.ClassicalLanglands.TwistedProduct.Quotient.Sanity
import Canon.Lemmas.ClassicalLanglands.Convolution.Assembly.ReductiveOrder
import Canon.Lemmas.ClassicalLanglands.Convolution.TwistedLocus
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.FurtherNotions.LoopTests.SchubertProduct
import Canon.Lemmas.FurtherNotions.LoopTests.TwistedSubfunctor
import Mathlib.GroupTheory.DoubleCoset

/-!
# Tests for the convolution map and the parts of the twisted product

The projection and the convolution map carry `[g, x]` to the classes of `g` and `g x` and identify
`Gr ×̃ Gr` with `Gr × Gr`.  For subsheaves `A` and `B`, of which `B` is stable under the arcs,
`A ×̃ B` consists of the pairs over `A` and `B`; for the closures of two orbits it is the closure of
the pairs over the orbits.  For a reductive group the pairs over two orbits, which are those with
given relative positions, are the strata of the twisted product, and the twisted product of two
Schubert varieties consists of the strata below and is carried into the Schubert variety of the sum.
For `𝔾ₘ` the points `[1, t]` and `[t, 1]` tell the two maps and the two entries apart.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.TwistedProductTests

open LoopQuotientSheafTests TwistedQuotientTests

/-- **The two maps on classes**: `[g, x]` lies over the class of `g` and is carried to that of
`g x`. -/
theorem fst_and_mul_apply (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) :
    (twistedFst k H).app R (twistedSquarePoint k H R g x) = loopQuotientPoint k H R g ∧
      (convolutionMul k H).app R (twistedSquarePoint k H R g x) = loopQuotientPoint k H R (g * x) :=
  ⟨twistedFst_point k H R g x, convolutionMul_point k H R g x⟩

/-- Over every algebra `(pr, m)` identifies `Gr ×̃ Gr` with `Gr × Gr`. -/
theorem fst_mul_bijective (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : (twistedSquare k H).obj R =>
      ((twistedFst k H).app R p, (convolutionMul k H).app R p) :=
  bijective_twistedFst_convolutionMul R

/-- Every point of the twisted product is locally the class of a pair of loops. -/
theorem twistedSubfunctor_top (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (R : CommAlgCat.{u} k) (p : (twistedSquare k H).obj R) :
    p ∈ (twistedSubfunctor (⊤ : Subfunctor (loopQuotient k H)) ⊤).obj R := by
  obtain ⟨S, hS, h⟩ := exists_cover_pair k H R p
  refine GrothendieckTopology.superset_covering _ ?_ hS
  intro V φ hφ
  obtain ⟨g, x, hgx⟩ := h _ φ.unop hφ
  exact ⟨g, x, trivial, trivial, hgx⟩

section Stable

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Membership in a subsheaf is local. -/
theorem mem_of_isSheaf {A : Subfunctor (loopQuotient k H)}
    (hA : Presheaf.IsSheaf (affineFppfTopology (CommRingCat.of k)) (unopUnop _ ⋙ A.toFunctor))
    {R : CommAlgCat.{u} k} {p : (loopQuotient k H).obj R} {s : Sieve (op R)}
    (hs : s ∈ affineFppfTopology (CommRingCat.of k) (op R))
    (h : ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), s φ.op → (loopQuotient k H).map φ p ∈ A.obj S) :
    p ∈ A.obj R := by
  let A' : Subfunctor (loopQuotientSheaf k H).obj :=
    { obj := fun U => A.obj U.unop.unop
      map := fun φ => A.map φ.unop.unop }
  exact (A'.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).1 (loopQuotientSheaf k H).property)).1
    ((isSheaf_iff_isSheaf_of_type _ _).1 hA) (op (op R)) p
      (GrothendieckTopology.superset_covering _ (fun V φ hφ => h _ φ.unop hφ) hs)

/-- **The twisted product of two subsheaves**, of which the second is stable under the arcs,
consists of the pairs over the two: `[g, x]` lies in `A ×̃ B` exactly when `g L⁺G` lies in `A` and
`x L⁺G` in `B`. -/
theorem twistedSquarePoint_mem_iff {A B : Subfunctor (loopQuotient k H)}
    (hA : Presheaf.IsSheaf (affineFppfTopology (CommRingCat.of k)) (unopUnop _ ⋙ A.toFunctor))
    (hB : Presheaf.IsSheaf (affineFppfTopology (CommRingCat.of k)) (unopUnop _ ⋙ B.toFunctor))
    (hstable : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (x : LoopGroup k H R),
      loopQuotientPoint k H R x ∈ B.obj R →
        loopQuotientPoint k H R (ArcGroup.toLoopGroup k H R a * x) ∈ B.obj R)
    (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) :
    twistedSquarePoint k H R g x ∈ (twistedSubfunctor A B).obj R ↔
      loopQuotientPoint k H R g ∈ A.obj R ∧ loopQuotientPoint k H R x ∈ B.obj R :=
  FurtherNotions.twistedSquarePoint_mem_iff (fun _ _ hs _ h => mem_of_isSheaf hA hs h)
    (fun _ _ hs _ h => mem_of_isSheaf hB hs h) hstable R g x

end Stable

variable (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

/-- Every point over an algebraically closed field is the class of a pair of loops. -/
theorem exists_twistedPoint (p : (twistedSquare k H).obj (CommAlgCat.of k k)) :
    ∃ g x, twistedSquarePoint k H (CommAlgCat.of k k) g x = p := by
  obtain ⟨⟨c⟩, rfl⟩ := (bijective_toSheafify_app_point _).2 p
  induction c using Quotient.inductionOn with
  | h c =>
    obtain ⟨g, y⟩ := c
    induction y using QuotientGroup.induction_on with
    | H x => exact ⟨g, x, rfl⟩

/-- The twisted product of subfunctors has, over an algebraically closed field, the pairs over
their points as its points. -/
theorem mem_twistedSubfunctor_point_iff (A B : Subfunctor (loopQuotient k H))
    (p : (twistedSquare k H).obj (CommAlgCat.of k k)) :
    p ∈ (twistedSubfunctor A B).obj (CommAlgCat.of k k) ↔
      ∃ g x : LoopGroup k H k,
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ A.obj (CommAlgCat.of k k) ∧
        loopQuotientPoint k H (CommAlgCat.of k k) x ∈ B.obj (CommAlgCat.of k k) ∧
        p = twistedSquarePoint k H (CommAlgCat.of k k) g x := by
  refine ⟨fun hp => ?_, fun hp => Subfunctor.le_sheafify _ _ _ hp⟩
  have h := mem_of_mem_affineFppfTopology hp (𝟙 (op (CommAlgCat.of k k)))
  simpa [Subfunctor.sieveOfSection, twistedImage] using h

section Positions

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The points of the relative position of `g` are the classes of the loops in its double coset. -/
theorem point_mem_modificationPosition_iff {g g' : LoopGroup k H k} :
    loopQuotientPoint k H (CommAlgCat.of k k) g' ∈ modificationPosition k H g ↔
      g' ∈ DoubleCoset.doubleCoset g (ArcGroup.toLoopGroup k H k).range
        (ArcGroup.toLoopGroup k H k).range := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, -⟩ := existsUnique_arc_of_loopQuotientPoint_eq k H (CommAlgCat.of k k) ha
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb.symm⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a, (point_mul_arc k H (CommAlgCat.of k k) _ b).symm⟩

/-- **Relative positions are double cosets**: two modifications have the same one exactly when an
arc on either side carries one to the other. -/
theorem modificationPosition_eq_iff {g g' : LoopGroup k H k} :
    modificationPosition k H g' = modificationPosition k H g ↔
      g' ∈ DoubleCoset.doubleCoset g (ArcGroup.toLoopGroup k H k).range
        (ArcGroup.toLoopGroup k H k).range := by
  have key {g g' : LoopGroup k H k} (h : g' ∈ DoubleCoset.doubleCoset g
      (ArcGroup.toLoopGroup k H k).range (ArcGroup.toLoopGroup k H k).range) :
      modificationPosition k H g' ⊆ modificationPosition k H g := by
    rintro _ ⟨a, rfl⟩
    refine point_mem_modificationPosition_iff.2 ?_
    rw [← DoubleCoset.doubleCoset_eq_of_mem h]
    exact point_mem_modificationPosition_iff.1 ⟨a, rfl⟩
  refine ⟨fun h => point_mem_modificationPosition_iff.1 (h ▸ ⟨1, by simp⟩),
    fun h => (key h).antisymm (key ?_)⟩
  rw [DoubleCoset.doubleCoset_eq_of_mem h]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- **Membership does not depend on the pair of loops**: `[g, x]` lies in the stratum of `s` and `t`
exactly when `g` and `x` have these relative positions. -/
theorem mem_twistedPoints_iff [IsAlgClosed k]
    {s t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} {g x : LoopGroup k H k} :
    twistedSquarePoint k H (CommAlgCat.of k k) g x ∈ twistedPoints k H s t ↔
      modificationPosition k H g = s ∧ modificationPosition k H x = t := by
  refine ⟨?_, fun ⟨hg, hx⟩ => ⟨g, x, hg, hx, rfl⟩⟩
  rintro ⟨g', x', rfl, rfl, h⟩
  obtain ⟨a, rfl, ha⟩ := (twistedSquarePoint_eq_iff k H (CommAlgCat.of k k) g x g' x').1 h
  exact ⟨(modificationPosition_eq_iff.2 (DoubleCoset.mem_doubleCoset.2
    ⟨1, one_mem _, _, ⟨a, rfl⟩, by rw [one_mul]⟩)).symm,
    modificationPosition_eq_iff.2 (point_mem_modificationPosition_iff.1 ⟨a, ha⟩)⟩

variable {X : Type u} [IsAlgClosed k] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- **The stratum of two cocharacters** consists of the pairs of loops in the double cosets of `t^l`
and `t^m`. -/
theorem mem_twistedPoints_arcOrbit_iff {l m : X →+ ℤ} {g x : LoopGroup k H k} :
    twistedSquarePoint k H (CommAlgCat.of k k) g x ∈
        twistedPoints k H (P.arcOrbit l) (P.arcOrbit m) ↔
      g ∈ DoubleCoset.doubleCoset (P.loopPoint l) (ArcGroup.toLoopGroup k H k).range
          (ArcGroup.toLoopGroup k H k).range ∧
        x ∈ DoubleCoset.doubleCoset (P.loopPoint m) (ArcGroup.toLoopGroup k H k).range
          (ArcGroup.toLoopGroup k H k).range :=
  mem_twistedPoints_iff.trans (and_congr (modificationPosition_eq_iff (g := P.loopPoint l))
    (modificationPosition_eq_iff (g := P.loopPoint m)))

/-- **The twisted product of two Schubert varieties** is closed in `Gr ×̃ Gr`: it is the closure of
the stratum of the two orbits. -/
theorem twistedSubfunctor_closure_arcOrbit [Algebra.Smooth k H] (l m : X →+ ℤ) :
    twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit l))
        (pointsClosure (loopQuotient k H) (P.arcOrbit m)) =
      pointsClosure (twistedSquare k H) (twistedPoints k H (P.arcOrbit l) (P.arcOrbit m)) :=
  FurtherNotions.LoopTests.twistedSubfunctor_arcOrbit_eq P l m

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
include hG

/-- **The strata of the twisted product** for a reductive group: every point lies in exactly one. -/
theorem existsUnique_mem_twistedPoints_arcOrbit
    (p : (twistedSquare k H).obj (CommAlgCat.of k k)) :
    ∃! q : (X →+ ℤ) × (X →+ ℤ), (P.IsDominant q.1 ∧ P.IsDominant q.2) ∧
      p ∈ twistedPoints k H (P.arcOrbit q.1) (P.arcOrbit q.2) := by
  obtain ⟨g, x, rfl⟩ := exists_twistedPoint k H p
  obtain ⟨l, ⟨hl, hgl⟩, hl'⟩ := P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H _ g)
  obtain ⟨m, ⟨hm, hxm⟩, hm'⟩ := P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H _ x)
  simp only [mem_twistedPoints_iff, P.modificationPosition_eq_arcOrbit_iff]
  exact ⟨(l, m), ⟨⟨hl, hm⟩, hgl, hxm⟩, fun q ⟨⟨h₁, h₂⟩, h₃, h₄⟩ =>
    Prod.ext (hl' _ ⟨h₁, h₃⟩) (hm' _ ⟨h₂, h₄⟩)⟩

/-- **The twisted product of two Schubert varieties** consists of the strata below: on points,
`Gr_≤l ×̃ Gr_≤m` is the union of the `Gr_l' ×̃ Gr_m'` with `l' ≤ l` and `m' ≤ m`. -/
theorem twistedSubfunctor_arcOrbit_point {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) :
    (twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit l))
        (pointsClosure (loopQuotient k H) (P.arcOrbit m))).obj (CommAlgCat.of k k) =
      ⋃ l' ∈ {l' | P.IsDominant l' ∧ P.DominanceLE l' l},
        ⋃ m' ∈ {m' | P.IsDominant m' ∧ P.DominanceLE m' m},
          twistedPoints k H (P.arcOrbit l') (P.arcOrbit m') := by
  ext p
  simp only [mem_twistedSubfunctor_point_iff, pointsClosure_obj_eq_closure,
    P.closure_arcOrbit_eq hG hl, P.closure_arcOrbit_eq hG hm, Set.mem_iUnion₂, twistedPoints,
    Set.mem_ofPred_eq, P.modificationPosition_eq_arcOrbit_iff]
  constructor
  · rintro ⟨g, x, ⟨l', hl', hg⟩, ⟨m', hm', hx⟩, rfl⟩
    exact ⟨l', hl', m', hm', g, x, hg, hx, rfl⟩
  · rintro ⟨l', hl', m', hm', g, x, hg, hx, rfl⟩
    exact ⟨g, x, ⟨l', hl', hg⟩, ⟨m', hm', hx⟩, rfl⟩

/-- **Convolution of Schubert varieties**: on points, the convolution map carries
`Gr_≤l ×̃ Gr_≤m` into `Gr_≤l+m`. -/
theorem convolutionMul_mem_pointsClosure {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) {p : (twistedSquare k H).obj (CommAlgCat.of k k)}
    (hp : p ∈ (twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit l))
      (pointsClosure (loopQuotient k H) (P.arcOrbit m))).obj (CommAlgCat.of k k)) :
    (convolutionMul k H).app (CommAlgCat.of k k) p ∈
      (pointsClosure (loopQuotient k H) (P.arcOrbit (l + m))).obj (CommAlgCat.of k k) := by
  obtain ⟨w, O⟩ := HopfAlgebra.BorelTorus.exists_orbitOrder_of_isReductive hG P
  rw [mem_twistedSubfunctor_point_iff, pointsClosure_obj_eq_closure,
    pointsClosure_obj_eq_closure] at hp
  rw [pointsClosure_obj_eq_closure]
  exact O.image_subset_closure hl hm ⟨p, hp, rfl⟩

end Positions

omit [IsAlgClosed k] in
/-- For `𝔾ₘ` a relative position is one point of `Gr`. -/
theorem gm_modificationPosition (g : LoopGroup k (LaurentPolynomial k) k) :
    modificationPosition k _ g = {loopQuotientPoint k _ _ g} := by
  have h (a : ArcGroup k (LaurentPolynomial k) k) :
      loopQuotientPoint k (LaurentPolynomial k) (CommAlgCat.of k k)
          (ArcGroup.toLoopGroup k (LaurentPolynomial k) k a * g) =
        loopQuotientPoint k (LaurentPolynomial k) (CommAlgCat.of k k) g :=
    (congrArg _ (mul_comm _ g)).trans
      (point_mul_arc k (LaurentPolynomial k) (CommAlgCat.of k k) g a)
  exact (congrArg Set.range (funext h)).trans Set.range_const

omit [IsAlgClosed k] in
/-- For `𝔾ₘ` the class of a pair depends on the classes of the two loops alone. -/
theorem gm_point_eq {g g' x x' : LoopGroup k (LaurentPolynomial k) k}
    (hg : loopQuotientPoint k _ (CommAlgCat.of k k) g' = loopQuotientPoint k _ _ g)
    (hx : loopQuotientPoint k _ (CommAlgCat.of k k) x' = loopQuotientPoint k _ _ x) :
    twistedSquarePoint k _ (CommAlgCat.of k k) g' x' =
      twistedSquarePoint k _ (CommAlgCat.of k k) g x := by
  obtain ⟨a, ha, -⟩ := existsUnique_arc_of_loopQuotientPoint_eq k _ _ hg
  refine (twistedSquarePoint_eq_iff k _ _ _ _ _ _).2 ⟨a, ha.symm, ?_⟩
  exact (Set.mem_singleton_iff.1 (gm_modificationPosition k x ▸ ⟨a, rfl⟩)).trans hx.symm

/-- For `𝔾ₘ` the stratum of the relative positions of `g` and `x` is the one point `[g, x]`, which
lies over the class of `g` and is carried to that of `g x`. -/
theorem gm_twistedPoints (g x : LoopGroup k (LaurentPolynomial k) k) :
    twistedPoints k (LaurentPolynomial k) {loopQuotientPoint k _ _ g} {loopQuotientPoint k _ _ x} =
      {twistedSquarePoint k _ (CommAlgCat.of k k) g x} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
    ⟨g, x, gm_modificationPosition k _, gm_modificationPosition k _, rfl⟩)
  rintro _ ⟨g', x', hg, hx, rfl⟩
  rw [gm_modificationPosition, Set.singleton_eq_singleton_iff] at hg hx
  exact gm_point_eq k hg hx

omit [IsAlgClosed k] in
/-- For `GL₂` the relative position of `diag(t, 1)` is more than one point of `Gr`: the arcs move
it. -/
theorem gl_modificationPosition_nontrivial :
    (modificationPosition k (HopfPoint.GLTwo k) (FurtherNotions.LoopTests.diagLoop k)).Nontrivial := by
  refine ⟨_, ⟨1, rfl⟩, _, ⟨FurtherNotions.LoopTests.shearArc k, rfl⟩, fun h => ?_⟩
  obtain ⟨a, ha, -⟩ := existsUnique_arc_of_loopQuotientPoint_eq k _ (CommAlgCat.of k k) h
  refine FurtherNotions.LoopTests.diagLoop_conj_notMem k ⟨a, ?_⟩
  rw [mul_assoc, ← ha, map_one, one_mul, inv_mul_cancel_left]

/-- The subfunctor of `Gr` that consists of the images of one `k`-point. -/
def ofPoint {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
    (q : (loopQuotient k H).obj (CommAlgCat.of k k)) : Subfunctor (loopQuotient k H) where
  obj R := {p | ∃ φ : CommAlgCat.of k k ⟶ R, (loopQuotient k H).map φ q = p}
  map f := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ ≫ f, by simp⟩

/-- For `𝔾ₘ` the twisted product of the points `t` and `1` is the point `[t, 1]`, which is carried
to `t`, not to `1`: the second entry of a pair counts, not the product. -/
theorem gm_twistedSubfunctor :
    (twistedSubfunctor (ofPoint (loopQuotientPoint k (LaurentPolynomial k) _ (gmLoop k)))
        (ofPoint (loopQuotientPoint k _ _ 1))).obj (CommAlgCat.of k k) =
      {twistedSquarePoint k _ (CommAlgCat.of k k) (gmLoop k) 1} := by
  have hpt (q : (loopQuotient k (LaurentPolynomial k)).obj (CommAlgCat.of k k)) :
      (ofPoint q).obj (CommAlgCat.of k k) = {q} := by
    have h (φ : CommAlgCat.of k k ⟶ CommAlgCat.of k k) : φ = 𝟙 _ :=
      CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨𝟙 _, by simp⟩)
    rintro _ ⟨φ, rfl⟩
    simp [h φ]
  ext p
  rw [mem_twistedSubfunctor_point_iff, hpt, hpt]
  exact ⟨fun ⟨g, x, hg, hx, hp⟩ => hp.trans (gm_point_eq k hg hx),
    fun hp => ⟨gmLoop k, 1, rfl, rfl, hp⟩⟩

/-- For `𝔾ₘ` the point `[1, t]` lies over `1` and is carried to `t` by multiplication. -/
theorem gm_fst_ne_mul :
    (twistedFst k (LaurentPolynomial k)).app (CommAlgCat.of k k)
        (twistedSquarePoint k _ (CommAlgCat.of k k) 1 (gmLoop k)) ≠
      (convolutionMul k (LaurentPolynomial k)).app (CommAlgCat.of k k)
        (twistedSquarePoint k _ (CommAlgCat.of k k) 1 (gmLoop k)) := by
  rw [twistedFst_point, convolutionMul_point, one_mul]
  exact (gm_point_ne k).symm

/-- For `𝔾ₘ` the point `[1, t]` lies over the base point and is carried to `t`, another point. -/
theorem gm_values :
    (twistedFst k (LaurentPolynomial k)).app (CommAlgCat.of k k)
        (twistedSquarePoint k _ (CommAlgCat.of k k) 1 (gmLoop k)) = loopQuotientPoint k _ _ 1 ∧
      (convolutionMul k (LaurentPolynomial k)).app (CommAlgCat.of k k)
        (twistedSquarePoint k _ (CommAlgCat.of k k) 1 (gmLoop k)) =
          loopQuotientPoint k _ _ (gmLoop k) ∧
      loopQuotientPoint k (LaurentPolynomial k) (CommAlgCat.of k k) (gmLoop k) ≠
        loopQuotientPoint k _ _ 1 := by
  refine ⟨twistedFst_point k _ _ _ _, ?_, gm_point_ne k⟩
  rw [convolutionMul_point, one_mul]

end AlgebraicGeometry.TwistedProductTests

end
