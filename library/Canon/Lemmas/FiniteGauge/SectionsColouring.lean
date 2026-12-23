/-
The sections of the transgression line bundle as functions on flat colourings.
-/
import Canon.FiniteGauge.Transgression
import Canon.Lemmas.FiniteGauge.Colouring
import Canon.Lemmas.FiniteGauge.ColouringExistence
import Canon.Lemmas.FiniteGauge.FramedCount
import Canon.Lemmas.FiniteGauge.Sections
import Canon.Lemmas.FiniteGauge.TransgressionPhase

/-!
# Sections of the transgression line bundle and twisted-invariant functions on colourings

Let `T` be a triangulation of a space `X`, oriented by `o` in dimension `2`, and let `ω` be a
`3`-cocycle of a finite group `Γ` with values in the circle, so that the transgression phases
`θ_P(S, S')` are multiplicative in the choices `S`, `S'` of a point in every fibre of a
principal bundle `P`.  A bundle with points over the vertices of
`T` has a flat colouring, every flat colouring arises so, and two bundles with points that have
the same colouring are related by a unique morphism.  Hence a section of the line bundle
`FiniteGauge.transgression ω o` is the same as a function on the flat colourings of `T` that
changes by the transgression phase when the points over the vertices are changed, and the
projector that averages over the points over the vertices has these functions as its image.

## Main definitions

* `FiniteGauge.PrincipalBundleB.vertexPoints`, `FiniteGauge.PrincipalBundleB.extendPoints`: the
  points over the vertices given by a choice of a point in every fibre, and an extension of
  points over the vertices to such a choice.
* `FiniteGauge.PrincipalBundleB.framingPhase`: the transgression phase between two choices of
  points over the vertices.
* `FiniteGauge.PrincipalBundleB.lineEval`: the value of an element of the line of a bundle at a
  choice of points.

## Main results

* `FiniteGauge.PrincipalBundleB.transgressionPhase_congr`: the transgression phase depends only
  on the points over the vertices.
* `FiniteGauge.PrincipalBundleB.exists_linearMap_sections_colouring`: the sections as
  twisted-invariant functions on the flat colourings.
* `FiniteGauge.PrincipalBundleB.isIdempotentElem_and_range_of_apply_colouring`: an endomorphism
  that averages over the points over the vertices is a projector onto these functions.
* `FiniteGauge.PrincipalBundleB.nonempty_range_linearEquiv_sections`: its image is isomorphic to
  the space of sections.
-/

open CategoryTheory Simplicial MulOpposite

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The transport along a path depends only on the chosen points over its two ends. -/
theorem transport_congr (P : PrincipalBundleB Γ X) {S S₁ : ∀ x, P.proj ⁻¹' {x}} {x y : X}
    (γ : Path x y) (hx : S x = S₁ x) (hy : S y = S₁ y) :
    P.transport S γ = P.transport S₁ γ := by
  unfold transport
  rw [hx, hy]

/-- The group element by which two choices of points differ over `x` depends only on the points
chosen over `x`. -/
theorem gaugeDiff_congr (P : PrincipalBundleB Γ X) {S S' S₁ S₁' : ∀ x, P.proj ⁻¹' {x}}
    {x : X} (hx : S x = S₁ x) (hx' : S' x = S₁' x) :
    P.gaugeDiff S S' x = P.gaugeDiff S₁ S₁' x := by
  unfold gaugeDiff
  rw [hx, hx']

/-- The weight of the prism over a singular triangle depends only on the points chosen over the
three vertices of the triangle. -/
theorem prismWeight_congr (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {S S' S₁ S₁' : ∀ x, P.proj ⁻¹' {x}} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)
    (h : ∀ k : Fin 3, S (SingularSimplex.toMap σ (stdSimplex.vertex k)) =
      S₁ (SingularSimplex.toMap σ (stdSimplex.vertex k)))
    (h' : ∀ k : Fin 3, S' (SingularSimplex.toMap σ (stdSimplex.vertex k)) =
      S₁' (SingularSimplex.toMap σ (stdSimplex.vertex k))) :
    P.prismWeight ω S S' σ = P.prismWeight ω S₁ S₁' σ := by
  unfold prismWeight
  rw [P.gaugeDiff_congr (h 0) (h' 0), P.gaugeDiff_congr (h 1) (h' 1),
    P.gaugeDiff_congr (h 2) (h' 2),
    P.transport_congr (SingularSimplex.vertexPath σ 0 1) (h 0) (h 1),
    P.transport_congr (SingularSimplex.vertexPath σ 1 2) (h 1) (h 2),
    P.transport_congr (SingularSimplex.vertexPath σ 0 1) (h' 0) (h' 1),
    P.transport_congr (SingularSimplex.vertexPath σ 1 2) (h' 1) (h' 2)]

/-- The vertices of the singular simplex of a simplex of a triangulation are its vertices. -/
theorem toMap_toSSet_vertex {T : TriangulationB X} {d : ℕ} (s : T.Simplex d) (k : Fin (d + 1)) :
    SingularSimplex.toMap s.toSSet (stdSimplex.vertex k) =
      T.toHomeomorph (T.complex.vertex (s.vertex k)) := by
  classical
  change SingularSimplex.toMap (SingularSimplex.ofMap s.toSingular) _ = _
  rw [SingularSimplex.toMap_ofMap]
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  rw [AbstractSimplicialComplex.coe_vertex]
  exact congrArg Subtype.val (stdSimplex.map_vertex (S := ℝ) s.vertex k)

/-- The transgression phase between two choices of points depends only on the points chosen
over the vertices of the triangulation. -/
theorem transgressionPhase_congr (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) {S S' S₁ S₁' : ∀ x, P.proj ⁻¹' {x}}
    (h : ∀ i, S (T.toHomeomorph (T.complex.vertex i)) =
      S₁ (T.toHomeomorph (T.complex.vertex i)))
    (h' : ∀ i, S' (T.toHomeomorph (T.complex.vertex i)) =
      S₁' (T.toHomeomorph (T.complex.vertex i))) :
    P.transgressionPhase ω o S S' = P.transgressionPhase ω o S₁ S₁' := by
  unfold transgressionPhase
  refine finprod_congr fun s => congrArg (· ^ ((o.sign s : ℤˣ) : ℤ)) ?_
  refine P.prismWeight_congr ω s.toSSet (fun k => ?_) fun k => ?_
  · rw [toMap_toSSet_vertex]
    exact h _
  · rw [toMap_toSSet_vertex]
    exact h' _

/-- The points that a choice of a point in every fibre gives over the vertices of a
triangulation. -/
noncomputable def vertexPoints (P : PrincipalBundleB Γ X) (T : TriangulationB X)
    (S : ∀ x, P.proj ⁻¹' {x}) : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)} :=
  fun i => S (T.toHomeomorph (T.complex.vertex i))

/-- The inverse of a morphism of principal bundles undoes it on points. -/
theorem inv_toFun_toFun {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (a : P.TotalSpace) :
    (inv f).toFun (f.toFun a) = a :=
  congrFun (congrArg Hom.toFun (IsIso.hom_inv_id f)) a

/-- The value of an element of the line of a bundle at a choice of points. -/
def lineEval (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X} (o : T.Orientation 2)
    (P : PrincipalBundleB Γ X) (l : (transgression ω o).obj P) (S : ∀ x, P.proj ⁻¹' {x}) : ℂ :=
  (l : P.transgressionLine ω o).1 S

/-- The values of an element of the line of a bundle at two choices of points differ by the
transgression phase. -/
theorem lineEval_eq (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X} (o : T.Orientation 2)
    (P : PrincipalBundleB Γ X) (l : (transgression ω o).obj P) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    lineEval ω o P l S' = (P.transgressionPhase ω o S S' : ℂ) * lineEval ω o P l S :=
  (l : P.transgressionLine ω o).2 S S'

/-- **Sections of the transgression line bundle as functions on flat colourings.** Let `T` be
a triangulation of `X` oriented by `o` in dimension `2`, `Γ` a finite group and `ω` a
circle-valued `3`-cocycle of `Γ`.  Evaluating a section of the line bundle
`transgression ω o` at a bundle with a choice of points `S` gives a number that depends only on
the flat colouring of the bundle with the points of `S` over the vertices.  This defines an
injective linear map from the sections to the functions on the flat colourings of `T`, whose
image consists of the functions `f` such that, for every bundle `P` and choices `S`, `S'`,
the value of `f` at the colouring of `(P, S')` is the transgression phase from `S` to `S'` times
its value at the colouring of `(P, S)`. -/
theorem exists_linearMap_sections_colouring [Finite Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2) :
    ∃ Ψ : ModuleCat.sectionsSubmodule (transgression ω o) →ₗ[ℂ] (T.FlatColouring Γ → ℂ),
      (∀ (s : ModuleCat.sectionsSubmodule (transgression ω o)) (P : PrincipalBundleB Γ X)
        (S : ∀ x, P.proj ⁻¹' {x}),
        Ψ s (P.colouring T (P.vertexPoints T S)) =
          lineEval ω o P ((s : ∀ Q, (transgression ω o).obj Q) P) S) ∧
      Function.Injective Ψ ∧
      Set.range Ψ = {f | ∀ (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}),
        f (P.colouring T (P.vertexPoints T S')) =
          (P.transgressionPhase ω o S S' : ℂ) * f (P.colouring T (P.vertexPoints T S))} := by
  classical
  -- a bundle with points over the vertices, and points over all of `X`, for every colouring
  choose Pc tc hc using fun γ : T.FlatColouring Γ => exists_colouring_eq T γ
  have hext : ∀ γ, ∃ S : ∀ x, (Pc γ).proj ⁻¹' {x}, (Pc γ).vertexPoints T S = tc γ := fun γ => by
    obtain ⟨S, hS, -⟩ := (Pc γ).exists_section_edgeValue_eq_colouring T (tc γ)
    exact ⟨S, funext fun i => Subtype.ext (hS i)⟩
  choose Sc hSc using hext
  let Ψ : ModuleCat.sectionsSubmodule (transgression ω o) →ₗ[ℂ] (T.FlatColouring Γ → ℂ) :=
    { toFun := fun s γ => lineEval ω o (Pc γ) ((s : ∀ Q, (transgression ω o).obj Q) (Pc γ)) (Sc γ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have key : ∀ (s : ModuleCat.sectionsSubmodule (transgression ω o)) (P : PrincipalBundleB Γ X)
      (S : ∀ x, P.proj ⁻¹' {x}), Ψ s (P.colouring T (P.vertexPoints T S)) =
        lineEval ω o P ((s : ∀ Q, (transgression ω o).obj Q) P) S := by
    intro s P S
    set γ := P.colouring T (P.vertexPoints T S) with hγ
    obtain ⟨f, hf⟩ := exists_hom_of_colouring_eq T (Pc γ) P (tc γ) (P.vertexPoints T S) (hc γ)
    have hsec := (ModuleCat.mem_sectionsSubmodule_iff (transgression ω o) s.1).mp s.2 f
    have h1 : lineEval ω o P ((s : ∀ Q, (transgression ω o).obj Q) P) S =
        lineEval ω o (Pc γ) ((s : ∀ Q, (transgression ω o).obj Q) (Pc γ))
          ((inv f).mapPoints S) := by
      rw [← hsec]
      rfl
    have h2 : (Pc γ).transgressionPhase ω o (Sc γ) ((inv f).mapPoints S) = 1 := by
      rw [(Pc γ).transgressionPhase_congr ω o (S₁ := Sc γ) (S₁' := Sc γ) (fun i => rfl)
        fun i => ?_]
      · exact (Pc γ).transgressionPhase_self hω o (Sc γ)
      · refine Subtype.ext ?_
        have h3 : ((Sc γ (T.toHomeomorph (T.complex.vertex i)) : (Pc γ).TotalSpace)) = tc γ i :=
          congrArg Subtype.val (congrFun (hSc γ) i)
        rw [h3]
        change (inv f).toFun (S (T.toHomeomorph (T.complex.vertex i))) = tc γ i
        have h4 : f.toFun (tc γ i) = S (T.toHomeomorph (T.complex.vertex i)) := hf i
        rw [← h4, inv_toFun_toFun]
    rw [h1, lineEval_eq ω o (Pc γ) _ (Sc γ) ((inv f).mapPoints S), h2]
    simp only [Circle.coe_one, one_mul]
    rfl
  refine ⟨Ψ, key, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero Ψ).mpr fun s hs => Subtype.ext (funext fun P => ?_)
    refine Subtype.ext (funext fun S => ?_)
    have := key s P S
    rw [hs] at this
    exact this.symm
  · ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, rfl⟩ P S S'
      rw [key, key]
      exact lineEval_eq ω o P _ S S'
    · intro hf
      let s : ∀ Q, (transgression ω o).obj Q := fun Q =>
        (⟨fun S => f (Q.colouring T (Q.vertexPoints T S)), fun S S' => hf Q S S'⟩ :
          Q.transgressionLine ω o)
      have hs : s ∈ ModuleCat.sectionsSubmodule (transgression ω o) :=
        (ModuleCat.mem_sectionsSubmodule_iff _ s).mpr fun {P Q} φ => by
          refine Subtype.ext (funext fun S => ?_)
          change f (P.colouring T (P.vertexPoints T ((inv φ).mapPoints S))) =
            f (Q.colouring T (Q.vertexPoints T S))
          rw [colouring_eq_of_hom T (inv φ) (Q.vertexPoints T S)
            (P.vertexPoints T ((inv φ).mapPoints S)) fun i => rfl]
      refine ⟨⟨s, hs⟩, funext fun γ => ?_⟩
      change f ((Pc γ).colouring T ((Pc γ).vertexPoints T (Sc γ))) = f γ
      rw [hSc, hc]

/-- A choice of a point in every fibre that extends given points over the vertices of a
triangulation. -/
noncomputable def extendPoints (P : PrincipalBundleB Γ X) (T : TriangulationB X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) : ∀ x, P.proj ⁻¹' {x} :=
  (P.exists_section_edgeValue_eq_colouring T t).choose

/-- The extension of points over the vertices gives these points over the vertices. -/
theorem vertexPoints_extendPoints (P : PrincipalBundleB Γ X) (T : TriangulationB X)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    P.vertexPoints T (P.extendPoints T t) = t :=
  funext fun i => Subtype.ext ((P.exists_section_edgeValue_eq_colouring T t).choose_spec.1 i)

/-- The transgression phase between two choices of points over the vertices of the
triangulation: the transgression phase between any two choices of a point in every fibre that
extend them. -/
noncomputable def framingPhase (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2)
    (t t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) : Circle :=
  P.transgressionPhase ω o (P.extendPoints T t) (P.extendPoints T t')

/-- The transgression phase between two choices of a point in every fibre is the phase between
their points over the vertices. -/
theorem framingPhase_vertexPoints (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.framingPhase ω o (P.vertexPoints T S) (P.vertexPoints T S') =
      P.transgressionPhase ω o S S' :=
  P.transgressionPhase_congr ω o
    (fun i => congrFun (P.vertexPoints_extendPoints T (P.vertexPoints T S)) i)
    fun i => congrFun (P.vertexPoints_extendPoints T (P.vertexPoints T S')) i

/-- The fibres of a principal bundle with a finite group are finite. -/
theorem finite_fiber [Finite Γ] (P : PrincipalBundleB Γ X) (x : X) : Finite (P.proj ⁻¹' {x}) :=
  Nat.finite_of_card_ne_zero (by rw [P.card_fiber x]; exact Nat.card_pos.ne')

/-- **The projector onto the twisted-invariant functions.** Let `T` be a triangulation of `X`
oriented by `o` in dimension `2`, `Γ` a finite group, `ω` a circle-valued `3`-cocycle of `Γ`
and `Z` a linear endomorphism of the functions on the flat colourings of `T` such that the value
of `Z f` at the colouring of a bundle `P` with points `t` over the vertices is the average, over
all choices `t'` of points of `P` over the vertices, of the phase from `t'` to `t` times the
value of `f` at the colouring of `(P, t')`.  Then `Z` is idempotent and its image consists of
the functions whose value at the colouring of `(P, S')` is the phase from `S` to `S'` times
their value at the colouring of `(P, S)`. -/
theorem isIdempotentElem_and_range_of_apply_colouring [Finite Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (Z : (T.FlatColouring Γ → ℂ) →ₗ[ℂ] (T.FlatColouring Γ → ℂ))
    (hZ : ∀ (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
      (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}),
      Z f (P.colouring T t) = (Nat.card Γ : ℂ)⁻¹ ^ T.numVertices *
        ∑ᶠ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
          (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t')) :
    IsIdempotentElem Z ∧
      Set.range Z = {f | ∀ (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}),
        f (P.colouring T (P.vertexPoints T S')) =
          (P.transgressionPhase ω o S S' : ℂ) * f (P.colouring T (P.vertexPoints T S))} := by
  classical
  have hfin : ∀ P : PrincipalBundleB Γ X,
      Finite (∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) := fun P =>
    haveI := fun i => P.finite_fiber (T.toHomeomorph (T.complex.vertex i))
    inferInstance
  -- the values of `Z` are twisted-invariant
  have h1 : ∀ (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
      (S S' : ∀ x, P.proj ⁻¹' {x}), Z f (P.colouring T (P.vertexPoints T S')) =
        (P.transgressionPhase ω o S S' : ℂ) * Z f (P.colouring T (P.vertexPoints T S)) := by
    intro f P S S'
    have := hfin P
    have hφ : ∀ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
        P.framingPhase ω o t' (P.vertexPoints T S') =
          P.framingPhase ω o t' (P.vertexPoints T S) * P.transgressionPhase ω o S S' := by
      intro t'
      rw [← framingPhase_vertexPoints P ω o S S']
      exact (P.transgressionPhase_mul hω o _ _ _).symm
    rw [hZ, hZ, mul_left_comm (P.transgressionPhase ω o S S' : ℂ),
      mul_finsum _ (P.transgressionPhase ω o S S' : ℂ)]
    congr 1
    refine finsum_congr fun t' => ?_
    rw [hφ t', Circle.coe_mul]
    ring
  -- `Z` fixes the twisted-invariant functions
  have h2 : ∀ f : T.FlatColouring Γ → ℂ, (∀ (P : PrincipalBundleB Γ X)
      (S S' : ∀ x, P.proj ⁻¹' {x}), f (P.colouring T (P.vertexPoints T S')) =
        (P.transgressionPhase ω o S S' : ℂ) * f (P.colouring T (P.vertexPoints T S))) →
      Z f = f := by
    intro f hf
    funext γ
    obtain ⟨P, t, rfl⟩ := exists_colouring_eq T γ
    have := hfin P
    rw [hZ]
    have hterm : ∀ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
        (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t') = f (P.colouring T t) := by
      intro t'
      have h3 := hf P (P.extendPoints T t) (P.extendPoints T t')
      rw [vertexPoints_extendPoints, vertexPoints_extendPoints] at h3
      rw [h3, ← mul_assoc, ← Circle.coe_mul]
      unfold framingPhase
      rw [P.transgressionPhase_mul hω, P.transgressionPhase_self hω, Circle.coe_one, one_mul]
    have := Fintype.ofFinite (∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    have hcard : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [finsum_congr hterm, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, P.card_framing, Nat.card_fin, nsmul_eq_mul, Nat.cast_pow,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hcard, one_pow, one_mul]
  refine ⟨LinearMap.ext fun f => h2 (Z f) (h1 f), Set.ext fun f => ⟨?_, fun hf => ⟨f, h2 f hf⟩⟩⟩
  rintro ⟨f, rfl⟩
  exact h1 f

/-- **The image of the projector and the sections of the transgression line bundle.** Let `T`
be a triangulation of `X` oriented by `o` in dimension `2`, `Γ` a finite group, `ω` a
circle-valued `3`-cocycle of `Γ` and `Z` a linear endomorphism of the functions on the flat
colourings of `T` such that the value of `Z f` at the colouring of a bundle `P` with points `t`
over the vertices is the average, over all choices `t'` of points of `P` over the vertices, of
the phase from `t'` to `t` times the value of `f` at the colouring of `(P, t')`.  Then the image
of `Z` is isomorphic to the space of sections of the line bundle `transgression ω o`. -/
theorem nonempty_range_linearEquiv_sections [Finite Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (Z : (T.FlatColouring Γ → ℂ) →ₗ[ℂ] (T.FlatColouring Γ → ℂ))
    (hZ : ∀ (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
      (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}),
      Z f (P.colouring T t) = (Nat.card Γ : ℂ)⁻¹ ^ T.numVertices *
        ∑ᶠ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
          (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t')) :
    Nonempty (LinearMap.range Z ≃ₗ[ℂ] ModuleCat.sectionsSubmodule (transgression ω o)) := by
  obtain ⟨Ψ, -, hinj, hrange⟩ := exists_linearMap_sections_colouring hω o
  have h : LinearMap.range Z = LinearMap.range Ψ := SetLike.coe_injective (by
    rw [LinearMap.coe_range, LinearMap.coe_range, hrange,
      (isIdempotentElem_and_range_of_apply_colouring hω o Z hZ).2])
  exact ⟨(LinearEquiv.ofEq _ _ h).trans (LinearEquiv.ofInjective Ψ hinj).symm⟩

end PrincipalBundleB

end FiniteGauge
