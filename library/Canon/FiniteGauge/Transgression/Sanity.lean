/-
Tests for the transgression line bundle over the principal bundles on a surface.
-/
import Canon.FiniteGauge.Transgression
import Canon.Lemmas.FiniteGauge.SectionsColouring
import Canon.Lemmas.FiniteGauge.TransgressionIndependence
import Canon.Lemmas.FiniteGauge.TransgressionPhase
import Canon.Lemmas.FiniteGauge.TransgressionSphere
import Canon.Lemmas.FiniteGauge.TransgressionSphereCubic
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Tests for `FiniteGauge.transgressionLineBundle`

* The elements of the line of a bundle are functions on the choices of points with
  `l S' = θ(S, S') * l S`; they have constant modulus.  The inner product is
  `⟨l, l'⟩ = conj (l S) * l' S` for every choice `S`, and the norm is the constant modulus.
* A morphism of bundles acts by transport of structure, `(L f l) (f ∘ S) = l S`, and preserves
  the inner product: it is unitary.  Forgetting the inner product gives the functor
  `FiniteGauge.transgression` to the complex vector spaces.
* The line of every bundle has dimension one: evaluation at any choice of points is a bijection
  onto the complex numbers, and there are elements of norm one.  An automorphism of a bundle
  acts on its line by a phase.
* For the trivial cocycle the line consists of the constant functions, every automorphism acts
  as the identity, and a section takes one value on each isomorphism class of bundles.
* The choice of the oriented triangulation is harmless: two oriented triangulations of a space
  with the same fundamental class give line bundles that are isomorphic by a natural unitary
  isomorphism.
* The sections are the families of elements that the morphisms carry into each other.
* Reversing the orientation of the surface, or inverting the cocycle, gives the complex
  conjugate line.
* A value: for the non-trivial normalised `3`-cocycle of the group of order two, some bundle
  over the `2`-sphere has two choices of points between which every element of its line changes
  sign.
* A value that is not real, which fixes the direction of the homotopy: for the `3`-cocycle
  `ζ ^ (a * ⌊(b + c) / 3⌋)` of the group of order three, `ζ = exp (2 π i / 3)`, over the
  `2`-sphere, the elements of the line are multiplied by `ζ`, not by its inverse, from a
  continuous section to the section moved by the generator over the vertices `1` and `3`.
-/

namespace FiniteGauge

universe u v

open CategoryTheory PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {T : TriangulationB X}
  {ω : Γ → Γ → Γ → Circle}

section Line

/-- The elements of the line of a bundle: `l S' = θ(S, S') * l S` for all choices `S`, `S'` of
a point in every fibre, with the transgression phase `θ`. -/
theorem transgressionLineBundle_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X) (l : (transgressionLineBundle ω hω o).obj P)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    (l : P.transgressionLine ω o).1 S' =
      (P.transgressionPhase ω o S S' : ℂ) * (l : P.transgressionLine ω o).1 S :=
  (l : P.transgressionLine ω o).2 S S'

/-- The hermitian norm: every element of the line of a bundle has constant modulus. -/
theorem norm_transgressionLineBundle_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X) (l : (transgressionLineBundle ω hω o).obj P)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    ‖(l : P.transgressionLine ω o).1 S'‖ = ‖(l : P.transgressionLine ω o).1 S‖ := by
  rw [transgressionLineBundle_obj_apply hω o P l S S', norm_mul, Circle.norm_coe, one_mul]

/-- The hermitian inner product of the line of a bundle is `⟨l, l'⟩ = conj (l S) * l' S`, for
every choice `S` of a point in every fibre: it is conjugate-linear in the first variable and
does not depend on the choice. -/
theorem inner_transgressionLineBundle_obj (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X)
    (l l' : (transgressionLineBundle ω hω o).obj P) (S : ∀ x, P.proj ⁻¹' {x}) :
    inner ℂ l l' = (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S) *
      (l' : P.transgressionLine ω o).1 S :=
  P.inner_transgressionSpace ω o l l' S

/-- The hermitian norm of an element of the line of a bundle is its constant modulus. -/
theorem norm_transgressionLineBundle_obj (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X) (l : (transgressionLineBundle ω hω o).obj P)
    (S : ∀ x, P.proj ⁻¹' {x}) : ‖l‖ = ‖(l : P.transgressionLine ω o).1 S‖ :=
  P.norm_transgressionSpace ω o l S

/-- A morphism of bundles acts on the lines by transport of structure: the image of `l` takes
at the image of a choice of points the value of `l` at that choice. -/
theorem transgressionLineBundle_map_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (l : (transgressionLineBundle ω hω o).obj P) (S : ∀ x, P.proj ⁻¹' {x}) :
    ((transgressionLineBundle ω hω o).map f l : Q.transgressionLine ω o).1 (f.mapPoints S) =
      (l : P.transgressionLine ω o).1 S := by
  exact congrArg (l : P.transgressionLine ω o).1
    (funext fun x => Subtype.ext (inv_toFun_toFun f (S x)))

/-- A morphism of bundles acts on the lines by unitary maps: it preserves the norm. -/
theorem norm_transgressionLineBundle_map_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (l : (transgressionLineBundle ω hω o).obj P) (S : ∀ x, P.proj ⁻¹' {x})
    (S' : ∀ x, Q.proj ⁻¹' {x}) :
    ‖((transgressionLineBundle ω hω o).map f l : Q.transgressionLine ω o).1 S'‖ =
      ‖(l : P.transgressionLine ω o).1 S‖ := by
  rw [norm_transgressionLineBundle_obj_apply hω o Q _ (f.mapPoints S) S',
    transgressionLineBundle_map_apply]

/-- A morphism of bundles acts on the lines by unitary maps: it preserves the inner product. -/
theorem inner_transgressionLineBundle_map (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (l l' : (transgressionLineBundle ω hω o).obj P) :
    inner ℂ ((transgressionLineBundle ω hω o).map f l)
        ((transgressionLineBundle ω hω o).map f l') =
      inner ℂ l l' := by
  obtain ⟨S⟩ := P.nonempty_points
  rw [inner_transgressionLineBundle_obj hω o Q _ _ (f.mapPoints S),
    transgressionLineBundle_map_apply, transgressionLineBundle_map_apply,
    inner_transgressionLineBundle_obj hω o P l l' S]

/-- Forgetting the inner product gives the functor `P ↦ L_P` to the complex vector spaces. -/
theorem transgressionLineBundle_comp_forget₂ (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) :
    transgressionLineBundle ω hω o ⋙ forget₂ HermitianSpace (ModuleCat ℂ) =
      transgression (X := X) ω o :=
  rfl

/-- The sections of the line bundle are the families of elements of the lines that every
morphism of bundles carries into each other. -/
theorem mem_sectionsSubmodule_transgressionLineBundle_iff (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2)
    (s : ∀ P : PrincipalBundleB Γ X, (transgressionLineBundle ω hω o).obj P) :
    s ∈ ModuleCat.sectionsSubmodule
        (transgressionLineBundle ω hω o ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) ↔
      ∀ (P Q : PrincipalBundleB Γ X) (f : P ⟶ Q),
        (transgressionLineBundle ω hω o).map f (s P) = s Q :=
  ⟨fun h _ _ f => h f, fun h _ _ f => h _ _ f⟩

end Line

section Dimension

/-- The space attached to a bundle is a line: it has dimension one. -/
theorem finrank_transgressionLineBundle_obj (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X) :
    Module.finrank ℂ ((transgressionLineBundle ω hω o).obj P) = 1 :=
  P.finrank_transgressionLine hω o

/-- Evaluation at a choice of points identifies the line of a bundle with the complex
numbers. -/
theorem bijective_transgressionLineBundle_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) :
    Function.Bijective
      (fun l : (transgressionLineBundle ω hω o).obj P => (l : P.transgressionLine ω o).1 S) :=
  (P.transgressionLineEquiv hω o S).bijective

/-- The line of a bundle has elements of norm one. -/
theorem exists_norm_transgressionLineBundle_obj_eq_one (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X) :
    ∃ l : (transgressionLineBundle ω hω o).obj P, ‖l‖ = 1 := by
  obtain ⟨S₀⟩ := P.nonempty_points
  refine ⟨(P.transgressionLineEquiv hω o S₀).symm 1,
    (norm_transgressionLineBundle_obj hω o P _ S₀).trans ?_⟩
  rw [transgressionLineEquiv_symm_apply, mul_one, Circle.norm_coe]

/-- An automorphism `f` of a bundle acts on its line by a phase: the transgression phase
between a choice of points and its image under the inverse of `f`, which is the same for every
choice. -/
theorem transgressionLineBundle_map_aut (hω : groupCohomology.IsMulCocycle₃B ω) (o : T.Orientation 2)
    {P : PrincipalBundleB Γ X} (f : P ⟶ P) (S₀ : ∀ x, P.proj ⁻¹' {x})
    (l : (transgressionLineBundle ω hω o).obj P) :
    (transgressionLineBundle ω hω o).map f l =
      (P.transgressionPhase ω o S₀ ((inv f).mapPoints S₀) : ℂ) • l := by
  apply Subtype.ext
  funext S
  change (l : P.transgressionLine ω o).1 ((inv f).mapPoints S) =
    (P.transgressionPhase ω o S₀ ((inv f).mapPoints S₀) : ℂ) *
      (l : P.transgressionLine ω o).1 S
  have key : P.transgressionPhase ω o S ((inv f).mapPoints S) =
      P.transgressionPhase ω o S₀ ((inv f).mapPoints S₀) := by
    rw [← P.transgressionPhase_mul hω o S S₀ ((inv f).mapPoints S),
      ← P.transgressionPhase_mul hω o S₀ ((inv f).mapPoints S₀) ((inv f).mapPoints S),
      transgressionPhase_mapPoints, P.transgressionPhase_symm hω o S₀ S,
      mul_comm (P.transgressionPhase ω o S₀ ((inv f).mapPoints S₀)), inv_mul_cancel_left]
  rw [transgressionLineBundle_obj_apply hω o P l S ((inv f).mapPoints S), key]

end Dimension

section Independence

/-- The choice of the oriented triangulation is harmless.  Orientations `o`, `o'` of two
triangulations of one space with the same fundamental class give isomorphic line bundles:
there is a natural unitary isomorphism between the two functors. -/
theorem nonempty_transgressionLineBundle_iso (hω : groupCohomology.IsMulCocycle₃B ω)
    {T' : TriangulationB X} (o : T.Orientation 2) (o' : T'.Orientation 2)
    (h : T.fundamentalClass o = T'.fundamentalClass o') :
    Nonempty (transgressionLineBundle ω hω o ≅ transgressionLineBundle ω hω o') :=
  nonempty_transgressionLineBundle_iso_of_fundamentalClass_eq hω o o' h

end Independence

section Untwisted

/-- For the trivial cocycle all transgression phases are `1`. -/
theorem transgressionPhase_one (o : T.Orientation 2) (P : PrincipalBundleB Γ X)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.transgressionPhase (1 : Γ → Γ → Γ → Circle) o S S' = 1 := by
  unfold transgressionPhase prismWeight
  simp only [Pi.one_apply, inv_one, mul_one, one_zpow, finprod_one]

/-- For the trivial cocycle the line of a bundle consists of the constant functions. -/
theorem transgressionLineBundle_one_obj_apply (o : T.Orientation 2) (P : PrincipalBundleB Γ X)
    (l : (transgressionLineBundle (1 : Γ → Γ → Γ → Circle)
      groupCohomology.isMulCocycle₃_one o).obj P)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    (l : P.transgressionLine 1 o).1 S' = (l : P.transgressionLine 1 o).1 S := by
  rw [transgressionLineBundle_obj_apply _ o P l S S', transgressionPhase_one, Circle.coe_one,
    one_mul]

/-- For the trivial cocycle every constant function is in the line of a bundle. -/
theorem exists_transgressionLineBundle_one_obj_apply_eq (o : T.Orientation 2)
    (P : PrincipalBundleB Γ X) (z : ℂ) :
    ∃ l : (transgressionLineBundle (1 : Γ → Γ → Γ → Circle)
        groupCohomology.isMulCocycle₃_one o).obj P,
      ∀ S, (l : P.transgressionLine 1 o).1 S = z :=
  ⟨⟨fun _ => z, fun S S' => by rw [transgressionPhase_one, Circle.coe_one, one_mul]⟩,
    fun _ => rfl⟩

/-- For the trivial cocycle every automorphism of a bundle acts on its line as the identity. -/
theorem transgressionLineBundle_one_map_aut (o : T.Orientation 2) {P : PrincipalBundleB Γ X}
    (f : P ⟶ P)
    (l : (transgressionLineBundle (1 : Γ → Γ → Γ → Circle)
      groupCohomology.isMulCocycle₃_one o).obj P) :
    (transgressionLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one o).map
      f l = l := by
  apply Subtype.ext
  funext S
  exact transgressionLineBundle_one_obj_apply o P l S ((inv f).mapPoints S)

/-- For the trivial cocycle a section takes the same value at all points of isomorphic
bundles: the sections are the functions on the isomorphism classes of bundles. -/
theorem sections_transgressionLineBundle_one_apply (o : T.Orientation 2)
    (s : ∀ R : PrincipalBundleB Γ X,
      (transgressionLineBundle (1 : Γ → Γ → Γ → Circle)
        groupCohomology.isMulCocycle₃_one o).obj R)
    (hs : s ∈ ModuleCat.sectionsSubmodule
      (transgressionLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one o ⋙
        forget₂ HermitianSpace (ModuleCat ℂ)))
    {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (S : ∀ x, P.proj ⁻¹' {x})
    (S' : ∀ x, Q.proj ⁻¹' {x}) :
    (s Q : Q.transgressionLine 1 o).1 S' = (s P : P.transgressionLine 1 o).1 S := by
  have h1 := transgressionLineBundle_map_apply groupCohomology.isMulCocycle₃_one o f (s P) S
  have h2 : (transgressionLineBundle (1 : Γ → Γ → Γ → Circle)
      groupCohomology.isMulCocycle₃_one o).map f (s P) = s Q := hs f
  rw [h2] at h1
  rw [← h1]
  exact transgressionLineBundle_one_obj_apply o Q _ _ _

end Untwisted

section Conjugate

/-- The transgression phase for the opposite orientation is the inverse. -/
theorem transgressionPhase_neg (ω : Γ → Γ → Γ → Circle) (o : T.Orientation 2)
    (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.transgressionPhase ω o.neg S S' = (P.transgressionPhase ω o S S')⁻¹ := by
  unfold transgressionPhase
  rw [← finprod_inv_distrib]
  refine finprod_congr fun s => ?_
  rw [TriangulationB.Orientation.neg_sign, Units.val_neg, zpow_neg]

/-- The transgression phase for the inverse cocycle is the inverse. -/
theorem transgressionPhase_inv (ω : Γ → Γ → Γ → Circle) (o : T.Orientation 2)
    (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.transgressionPhase ω⁻¹ o S S' = (P.transgressionPhase ω o S S')⁻¹ := by
  unfold transgressionPhase
  rw [← finprod_inv_distrib]
  refine finprod_congr fun s => ?_
  rw [← inv_zpow]
  congr 1
  unfold prismWeight
  simp only [Pi.inv_apply]
  rw [mul_inv, mul_inv]

/-- Reversing the orientation of the surface gives the complex conjugate line: the conjugate of
an element of the line of a bundle is an element of its line for the opposite orientation. -/
theorem exists_transgressionLineBundle_neg_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X)
    (l : (transgressionLineBundle ω hω o).obj P) :
    ∃ l' : (transgressionLineBundle ω hω o.neg).obj P,
      ∀ S, (l' : P.transgressionLine ω o.neg).1 S =
        (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S) :=
  ⟨⟨fun S => (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S), fun S S' => by
    change (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S') =
      _ * (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S)
    rw [transgressionLineBundle_obj_apply hω o P l S S', map_mul, transgressionPhase_neg,
      Circle.coe_inv_eq_conj]⟩, fun _ => rfl⟩

/-- Inverting the cocycle gives the complex conjugate line. -/
theorem exists_transgressionLineBundle_inv_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X)
    (l : (transgressionLineBundle ω hω o).obj P) :
    ∃ l' : (transgressionLineBundle ω⁻¹ hω.inv o).obj P,
      ∀ S, (l' : P.transgressionLine ω⁻¹ o).1 S =
        (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S) :=
  ⟨⟨fun S => (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S), fun S S' => by
    change (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S') =
      _ * (starRingEnd ℂ) ((l : P.transgressionLine ω o).1 S)
    rw [transgressionLineBundle_obj_apply hω o P l S S', map_mul, transgressionPhase_inv,
      Circle.coe_inv_eq_conj]⟩, fun _ => rfl⟩

end Conjugate

section Values

open TriangulationB.simplexBoundaryB

/-- Every space carries a principal bundle with a continuous choice of a point in every fibre:
the product with the group, with the unit section. -/
theorem exists_continuous_points (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] :
    ∃ (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}),
      Continuous fun x => (S x : P.TotalSpace) := by
  let _ : TopologicalSpace Γ := ⊥
  exact ⟨@PrincipalBundleB.mk Γ _ X _ (X × Γ) inferInstance
    (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ), fun x => ⟨((x, 1) : X × Γ), rfl⟩,
    continuous_id.prodMk continuous_const⟩

/-- A value of the line bundle on the `2`-sphere.  For the group of order two and its
non-trivial normalised `3`-cocycle, with the value `-1` when all three arguments are the
generator and `1` otherwise, some bundle over the boundary of the `3`-simplex has two choices
`S`, `S'` of a point in every fibre between which every element of its line changes sign. -/
theorem exists_transgressionLineBundle_zmodTwo_obj_apply_eq_neg :
    ∃ (P : PrincipalBundleB (Multiplicative (ZMod 2))
        (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)
      (S S' : ∀ x, P.proj ⁻¹' {x}),
      ∀ l : (transgressionLineBundle
          (fun a b c : Multiplicative (ZMod 2) =>
            if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1)
          isMulCocycle₃_zmodTwo (orientation 2)).obj P,
        (l : P.transgressionLine _ (orientation 2)).1 S' =
          -(l : P.transgressionLine _ (orientation 2)).1 S := by
  obtain ⟨P, S, hS⟩ := exists_continuous_points (Multiplicative (ZMod 2))
    (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization
  obtain ⟨S', hS'⟩ := (P.exists_transgressionPhase_simplexBoundary_eq_neg_one S hS).1
  refine ⟨P, S, S', fun l => ?_⟩
  rw [transgressionLineBundle_obj_apply _ _ P l S S', hS', Circle.coe_neg, Circle.coe_one,
    neg_one_mul]

/-- A choice of a point in every fibre can be moved by any group elements over the vertices of
a triangulation. -/
theorem exists_gaugeDiff_vertex_eq (T : TriangulationB X) (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) (g : Fin T.numVertices → Γ) :
    ∃ S' : ∀ x, P.proj ⁻¹' {x},
      ∀ i, P.gaugeDiff S S' (T.toHomeomorph (T.complex.vertex i)) = g i := by
  have : Inhabited Γ := ⟨1⟩
  obtain ⟨h, hh⟩ := T.exists_apply_vertex_eq g
  refine ⟨P.movePoints S h, fun i => ?_⟩
  rw [P.gaugeDiff_eq_iff, ← hh]
  rfl

/-- A value that is not real: the direction of the homotopy.  For the `3`-cocycle
`ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)`, `ζ = exp (2 π i / 3)`, of the cyclic group of order
three with generator `g`, its elements read as `0`, `1`, `2`, let `S` be a continuous section of
a bundle over the boundary of the `3`-simplex, and let `S'` differ from `S` by `g` over the
vertices `1`, `3` and not at all over the vertices `0`, `2`.  Then the element `l` of the line
with `l S = 1` has `l S' = ζ`: the phase from `S` to `S'` is `ζ`, and not its inverse. -/
theorem exists_transgressionLineBundle_zmodThree_obj_apply
    (P : PrincipalBundleB (Multiplicative (ZMod 3))
      (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace))
    (hS' : ∀ i : Fin 4, P.gaugeDiff S S' ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex i)) =
        Multiplicative.ofAdd (((i : ℕ) % 2 : ℕ) : ZMod 3)) :
    ∃ l : (transgressionLineBundle
        (fun a b c : Multiplicative (ZMod 3) =>
          Circle.exp (2 * Real.pi / 3 *
            ((a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3) : ℕ) : ℝ)))
        groupCohomology.isMulCocycle₃_zmodThree (orientation 2)).obj P,
      (l : P.transgressionLine _ (orientation 2)).1 S = 1 ∧
        (l : P.transgressionLine _ (orientation 2)).1 S' = Circle.exp (2 * Real.pi / 3) := by
  obtain ⟨l, hl⟩ := (bijective_transgressionLineBundle_obj_apply
    groupCohomology.isMulCocycle₃_zmodThree (orientation 2) P S).2 1
  refine ⟨l, hl, ?_⟩
  rw [transgressionLineBundle_obj_apply _ _ P l S S',
    P.transgressionPhase_simplexBoundary_zmodThree S S' hS hS']
  exact (congrArg _ hl).trans (mul_one _)

end Values

end FiniteGauge
