import Canon.Gauge.CanonicalTrivialConnection
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.Gauge.FiberProductConnection
import Canon.Lemmas.Gauge.TrivialUnitsBundle

/-!
# Tests for the canonical trivial connection on the pullback bundle

Tests for `PrincipalBundle.IsCanonicalTrivialConnection`, for the pullback bundle
`PrincipalBundle.selfPullback` on which it lives, and for the pullback
`PrincipalBundle.projectionPullback` of connections to that bundle.  Here `π : P → M`
is a principal `G`-bundle, `π^*P = {(p, q) | π p = π q}` its pullback to `P`, and `Δ` the
diagonal section.  A tangent vector of `π^*P` at `(p, p · g)` has coordinates `(v, ζ)`, those of
a tangent vector of `P × G` at `(p, g)`.

## The pullback bundle

* `selfPullback_proj`, `selfPullback_smul_val`, `proj_snd_eq`: the projection is the first
  factor, the group acts on the second, and the map `(p, q) ↦ q` covers `π`.
* `image_snd_fiber`: the fibre of `π^*P` over `p` is the fibre of `P` over `π p`.
* `not_exists_val_eq`: a pair of points over different points of the base is not a point of
  `π^*P`.
* `proj_diagonal`, `existsUnique_smul_diagonal`: the diagonal is a section, and it trivialises
  `π^*P`: every point is the translate of a point of the diagonal by one element of the group.
* `continuous_selfPullback_iff`, `contMDiff_selfPullback_iff`: a map into `π^*P` is continuous,
  or smooth, if and only if its two components are: the universal property of the fibre
  product, for spaces and for manifolds.
* `contMDiff_snd`, `contMDiff_diagonal`, `mfderiv_diagonal`: the map `(p, q) ↦ q` and the
  diagonal are smooth, and the derivative of the diagonal is `v ↦ (v, 0)`.

## The canonical trivial connection

* `existsUnique_isCanonicalTrivialConnection`: there is exactly one.
* `isCanonicalTrivialConnection_iff`: it is the pullback of the Maurer–Cartan form `g⁻¹ dg` of
  the group by the quotient map `(p, q) ↦ p⁻¹ q`.
* `isCanonicalTrivialConnection_diagonalConnection`: it is the form
  `PrincipalBundle.diagonalConnection` on `P × G`, read through `(p, q) ↦ (p, p⁻¹ q)`.
* `isCanonicalTrivialConnection_apply`, `isCanonicalTrivialConnection_units_apply`: in
  coordinates it is `(v, ζ) ↦ d(L_{g⁻¹})_g ζ`, and `(v, ζ) ↦ g⁻¹ ζ` for the group of units of a
  complete normed algebra.
* `isCanonicalTrivialConnection_apply_smul_diagonal`: it vanishes on the tangent vectors of
  every translate of the diagonal, not only of the diagonal.
* `not_isCanonicalTrivialConnection_zero`, `not_isCanonicalTrivialConnection_projectionPullback`:
  when the Lie algebra is not zero, neither the zero form nor the pullback of a connection on
  `P` is the canonical trivial connection.

## The pullback of connections

* `projectionPullback_mem_connections`, `map_projectionPullback_connections_le`: `π^*` maps the
  affine space of connections of `P` into that of `π^*P`.
* `projectionPullback_diagonal`, `projectionPullback_injective`: the pullback of `π^*Φ` by the
  diagonal section is `Φ`, so `π^*` is injective.
* `projectionPullback_smul_sub_add`: `π^*` preserves affine combinations.
* `projectionPullback_apply`, `projectionPullback_sub_apply`: in coordinates the pullback of a
  connection `Φ` is `(v, ζ) ↦ Ad(g⁻¹) (Φ_p v) + d(L_{g⁻¹})_g ζ`; it differs from the canonical
  trivial connection by `(v, ζ) ↦ Ad(g⁻¹) (Φ_p v)`.
* `projectionPullback_eq_pullbackConnection`: `π^*Φ` is the form
  `PrincipalBundle.pullbackConnection Φ` on `P × G`, read through `(p, q) ↦ (p, p⁻¹ q)`.

## The trivial bundle over the line

* `existsUnique_isCanonicalTrivialConnection_line`, `not_isCanonicalTrivialConnection_zero_line`,
  `projectionPullback_unitsForm_mem_connections`,
  `not_isCanonicalTrivialConnection_projectionPullback_unitsForm`: the statements above for the
  bundle `ℝ × ℝˣ` over the line and its product connection `(u, w) ↦ a⁻¹ w`.
* `exists_isCanonicalTrivialConnection_line`: that bundle is smooth, which the statements
  before take as a hypothesis, and its pullback has a canonical trivial connection.

## The affine embedding

* `projectionPullback_ne_of_isCanonicalTrivialConnection`: `π^*` is an injective affine map from
  the connections of `P` to those of `π^*P`, and the canonical trivial connection is a
  connection of `π^*P` outside its image when the Lie algebra is not zero.
-/

namespace PrincipalBundle.CanonicalTrivialConnectionTests

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type*}
  [TopologicalSpace M] (P : PrincipalBundle.{u} G M)

/-- The projection of `π^*P` is the first factor. -/
theorem selfPullback_proj (x : P.selfPullback.E) : P.selfPullback.proj x = x.1.1 :=
  rfl

/-- The group acts on the second factor. -/
theorem selfPullback_smul_val (g : G) (x : P.selfPullback.E) :
    (op g • x).1 = (x.1.1, op g • x.1.2) :=
  rfl

/-- The square of the pullback commutes: the map `π^*P → P`, `(p, q) ↦ q`, covers `π`. -/
theorem proj_snd_eq (x : P.selfPullback.E) : P.proj x.1.2 = P.proj (P.selfPullback.proj x) :=
  x.2.symm

/-- The fibre of `π^*P` over `p` is the fibre of `P` over `π p`. -/
theorem image_snd_fiber (p : P.E) :
    (fun x : P.selfPullback.E ↦ x.1.2) '' (P.selfPullback.proj ⁻¹' {p}) =
      P.proj ⁻¹' {P.proj p} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : x.1.1 = p := hx
    exact (h ▸ x.2.symm : P.proj x.1.2 = P.proj p)
  · intro hq
    exact ⟨⟨(p, q), (hq : P.proj q = P.proj p).symm⟩, rfl, rfl⟩

/-- A pair of points over different points of the base is not a point of `π^*P`. -/
theorem not_exists_val_eq {p q : P.E} (h : P.proj p ≠ P.proj q) :
    ¬ ∃ x : P.selfPullback.E, x.1 = (p, q) := by
  rintro ⟨x, hx⟩
  have h1 := x.2
  rw [hx] at h1
  exact h h1

/-- The diagonal is a section of `π^*P → P`. -/
theorem proj_diagonal (p : P.E) : P.selfPullback.proj (P.diagonal p) = p :=
  rfl

/-- The diagonal section trivialises `π^*P`: every point is the translate of a point of the
diagonal by exactly one element of the group. -/
theorem existsUnique_smul_diagonal (x : P.selfPullback.E) :
    ∃! g : G, op g • P.diagonal (P.selfPullback.proj x) = x := by
  refine ⟨P.fiberQuotient x, Subtype.ext (Prod.ext rfl (P.smul_fiberQuotient x)), fun g hg ↦ ?_⟩
  have h1 : op g • x.1.1 = x.1.2 := congrArg (fun y : P.selfPullback.E ↦ y.1.2) hg
  exact P.smul_left_injective x.1.1 (h1.trans (P.smul_fiberQuotient x).symm)

/-- A map into `π^*P` is continuous if and only if its two components are. -/
theorem continuous_selfPullback_iff {X : Type*} [TopologicalSpace X] (f : X → P.selfPullback.E) :
    Continuous f ↔ Continuous (fun y ↦ (f y).1.1) ∧ Continuous (fun y ↦ (f y).1.2) := by
  have h : Continuous f ↔ Continuous (fun y ↦ (f y).1) :=
    (Topology.IsEmbedding.subtypeVal
      (p := fun x : P.E × P.E ↦ P.proj x.1 = P.proj x.2)).continuous_iff
  exact h.trans (continuous_prodMk (f := fun y ↦ (f y).1.1) (g := fun y ↦ (f y).1.2))

end Topology

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [IsTopologicalGroup G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-! ### The smooth structure of the pullback bundle -/

/-- A map into `π^*P` is smooth if and only if its two components are smooth maps into `P`: the
universal property of the fibre product of manifolds. -/
theorem contMDiff_selfPullback_iff (hP : P.IsSmooth IM I I') {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*}
    [TopologicalSpace N] [ChartedSpace K N] (f : N → P.selfPullback.E) :
    ContMDiff J (I'.prod I) ∞ f ↔
      ContMDiff J I' ∞ (fun y ↦ (f y).1.1) ∧ ContMDiff J I' ∞ (fun y ↦ (f y).1.2) :=
  contMDiff_fiberProduct_iff P.fiberProductHomeomorph (fun _ ↦ rfl) hP f

omit [LieGroup I ∞ G] in
/-- The map `π^*P → P`, `(p, q) ↦ q`, which covers `π`, is smooth. -/
theorem contMDiff_snd (hP : P.IsSmooth IM I I') :
    ContMDiff (I'.prod I) I' ∞ fun x : P.selfPullback.E ↦ x.1.2 :=
  contMDiff_fiberProduct_snd P.fiberProductHomeomorph (fun _ ↦ rfl) hP

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- The diagonal section is smooth. -/
theorem contMDiff_diagonal : ContMDiff I' (I'.prod I) ∞ P.diagonal :=
  contMDiff_fiberProduct_diagonal P.fiberProductHomeomorph fun _ ↦ rfl

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- A tangent vector of `π^*P` has coordinates `(v, ζ)`, those of a tangent vector of `P × G`;
the derivative of the diagonal section is `v ↦ (v, 0)`. -/
theorem mfderiv_diagonal (p : P.E) (v : E') :
    (mfderiv I' (I'.prod I) P.diagonal p v : E' × E) = (v, 0) :=
  mfderiv_fiberProduct_diagonal P.fiberProductHomeomorph (fun _ ↦ rfl) p v

/-! ### The canonical trivial connection -/

omit [ChartedSpace H G] [ChartedSpace H' P.E] in
/-- The homeomorphism `(p, q) ↦ (p, p⁻¹ q)` sends the diagonal to the section `p ↦ (p, 1)`. -/
theorem fiberProductHomeomorph_diagonal (p : P.E) :
    P.fiberProductHomeomorph (P.diagonal p) = (p, 1) :=
  Prod.ext rfl (P.smul_left_injective p
    ((P.smul_fiberQuotient (P.diagonal p)).trans (by
      show p = op (1 : G) • p
      rw [op_one, one_smul])))

/-- The canonical trivial connection is the pullback of the Maurer–Cartan form `θ = g⁻¹ dg` of
the group by the quotient map `(p, q) ↦ p⁻¹ q`: at `x` it is the derivative at `x` of
`y ↦ (p⁻¹ q)(x)⁻¹ * (p⁻¹ q)(y)`. -/
theorem isCanonicalTrivialConnection_iff (hP : P.IsSmooth IM I I')
    (Θ : ∀ x : P.selfPullback.E, TangentSpace (I'.prod I) x →L[ℝ] GroupLieAlgebra I G) :
    P.IsCanonicalTrivialConnection I I' hP Θ ↔
      Θ = fun x : P.selfPullback.E ↦ (mfderiv (I'.prod I) I
        (fun y : P.selfPullback.E ↦ (P.fiberQuotient x)⁻¹ * P.fiberQuotient y) x :
          TangentSpace (I'.prod I) x →L[ℝ] GroupLieAlgebra I G) :=
  isConnection_and_pullback_eq_zero_iff I' I P.selfPullback P.fiberProductHomeomorph
    (fun _ ↦ rfl) (fun g x ↦ Prod.ext rfl (P.fiberQuotient_smul x g _))
    fiberProductHomeomorph_diagonal Θ

/-- There is exactly one canonical trivial connection on `π^*P`. -/
theorem existsUnique_isCanonicalTrivialConnection (hP : P.IsSmooth IM I I') :
    ∃! Θ : ∀ x : P.selfPullback.E, TangentSpace (I'.prod I) x →L[ℝ] GroupLieAlgebra I G,
      P.IsCanonicalTrivialConnection I I' hP Θ :=
  ⟨_, (isCanonicalTrivialConnection_iff hP _).2 rfl, fun Θ h ↦
    (isCanonicalTrivialConnection_iff hP Θ).1 h⟩

/-- The canonical trivial connection is the form `PrincipalBundle.diagonalConnection` on the
product `P × G`, the Maurer–Cartan form of the group coordinate, pulled back by the
homeomorphism `(p, q) ↦ (p, p⁻¹ q)` from `π^*P`. -/
theorem isCanonicalTrivialConnection_diagonalConnection (hP : P.IsSmooth IM I I') :
    P.IsCanonicalTrivialConnection I I' hP fun x : P.selfPullback.E ↦
      (P.diagonalConnection I I' (P.fiberProductHomeomorph x)).comp
        (mfderiv (I'.prod I) (I'.prod I)
          (fun y : P.selfPullback.E ↦ P.fiberProductHomeomorph y) x) := by
  rw [isCanonicalTrivialConnection_iff]
  funext x
  have h1 := P.fiberProductHomeomorph.mfderiv_pullback_self (I'.prod I) x
  have hc : ((fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦
      (P.fiberQuotient x)⁻¹ * P.fiberQuotient y) ∘ P.fiberProductHomeomorph.symm) =
      (fun a : G ↦ (P.fiberQuotient x)⁻¹ * a) ∘ Prod.snd :=
    funext fun q ↦ congrArg (fun a ↦ (P.fiberQuotient x)⁻¹ * a)
      (congrArg Prod.snd (P.fiberProductHomeomorph.apply_symm_apply q))
  have hL : MDifferentiableAt I I (fun a : G ↦ (P.fiberQuotient x)⁻¹ * a) (P.fiberQuotient x) :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (I'.prod I) I (Prod.snd : P.E × G → G)
      (P.fiberProductHomeomorph x) := mdifferentiableAt_snd
  have h2 : (mfderiv (I'.prod I) I (fun y : P.selfPullback.E ↦
      (P.fiberQuotient x)⁻¹ * P.fiberQuotient y) x : E' × E →L[ℝ] E) =
      (mfderiv (I'.prod I) I ((fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦
        (P.fiberQuotient x)⁻¹ * P.fiberQuotient y) ∘ P.fiberProductHomeomorph.symm)
          (P.fiberProductHomeomorph x) : E' × E →L[ℝ] E) :=
    P.fiberProductHomeomorph.mfderiv_comp_pullback (I'.prod I) I
      (fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦
        (P.fiberQuotient x)⁻¹ * P.fiberQuotient y) x
      ((congrArg (fun f : P.E × G → G ↦
        MDifferentiableAt (I'.prod I) I f (P.fiberProductHomeomorph x)) hc).mpr
          (MDifferentiableAt.comp (f := (Prod.snd : P.E × G → G)) (P.fiberProductHomeomorph x)
            hL hs))
  have h3 := mfderiv_comp (f := (Prod.snd : P.E × G → G)) (P.fiberProductHomeomorph x) hL hs
  rw [mfderiv_snd] at h3
  have h5 : (mfderiv (I'.prod I) I ((fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦
      (P.fiberQuotient x)⁻¹ * P.fiberQuotient y) ∘ P.fiberProductHomeomorph.symm)
        (P.fiberProductHomeomorph x) : E' × E →L[ℝ] E) =
      (mfderiv (I'.prod I) I ((fun a : G ↦ (P.fiberQuotient x)⁻¹ * a) ∘ Prod.snd)
        (P.fiberProductHomeomorph x) : E' × E →L[ℝ] E) := by
    rw [hc]
  have h4 := h2.trans (h5.trans h3)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have e1 := congrArg (fun L : E' × E →L[ℝ] E' × E ↦ L w) h1
  have e4 := congrArg (fun L : E' × E →L[ℝ] E ↦ L w) h4
  exact (congrArg (fun c : E' × E ↦ P.diagonalConnection I I' (P.fiberProductHomeomorph x) c)
    e1).trans e4.symm

variable {hP : P.IsSmooth IM I I'}
  {Θ : ∀ x : P.selfPullback.E, TangentSpace (I'.prod I) x →L[ℝ] GroupLieAlgebra I G}

/-- In the coordinates `(v, ζ)` of a tangent vector at `(p, p · g)` the canonical trivial
connection is `(v, ζ) ↦ d(L_{g⁻¹})_g ζ`, the Maurer–Cartan form of the group coordinate. -/
theorem isCanonicalTrivialConnection_apply (h : P.IsCanonicalTrivialConnection I I' hP Θ)
    (x : P.selfPullback.E) (v : E') (ζ : E) :
    @id E (Θ x ((v, ζ) : E' × E)) =
      @id E (mfderiv I I (fun a : G ↦ (P.fiberQuotient x)⁻¹ * a) (P.fiberQuotient x) ζ) := by
  have hτ : ContMDiff (I'.prod I) I ∞ fun y : P.selfPullback.E ↦ P.fiberQuotient y :=
    contMDiff_fiberProduct_div P.fiberProductHomeomorph
  rw [(isCanonicalTrivialConnection_iff hP Θ).1 h]
  have h1 := trivializationForm_apply (I := I) (IQ := I'.prod I) (Q := P.selfPullback) hτ x
    ((v, ζ) : E' × E)
  have h2 := congrArg (fun L : E' × E →L[ℝ] E ↦ L (v, ζ))
    (mfderiv_fiberProduct_div (I := I) (I' := I') P.fiberProductHomeomorph x)
  exact h1.trans (congrArg (fun c : E ↦ @id E (mfderiv I I
    (fun a : G ↦ (P.fiberQuotient x)⁻¹ * a) (P.fiberQuotient x) c)) h2)

/-- The canonical trivial connection vanishes on the tangent vectors of every translate
`Δ · g` of the diagonal: its horizontal spaces are the tangent spaces of these translates. -/
theorem isCanonicalTrivialConnection_apply_smul_diagonal
    (h : P.IsCanonicalTrivialConnection I I' hP Θ) (g : G) (p : P.E) (v : TangentSpace I' p) :
    Θ (op g • P.diagonal p)
      (mfderiv I' (I'.prod I) (fun q : P.E ↦ op g • P.diagonal q) p v) = 0 := by
  have hτ : ContMDiff (I'.prod I) I ∞ fun y : P.selfPullback.E ↦ P.fiberQuotient y :=
    contMDiff_fiberProduct_div P.fiberProductHomeomorph
  have hs : ContMDiff I' (I'.prod I) ∞ fun q : P.E ↦ op g • P.diagonal q :=
    (P.isSmooth_selfPullback I I').contMDiff_smul.comp
      ((contMDiff_diagonal (I := I) (I' := I')).prodMk contMDiff_const)
  rw [(isCanonicalTrivialConnection_iff hP Θ).1 h]
  exact trivializationForm_mfderiv_eq_zero (Q := P.selfPullback) hτ (c := g)
    (fun q ↦ (P.fiberQuotient_smul (P.diagonal q) g _).trans
      ((congrArg (· * g) (congrArg Prod.snd (fiberProductHomeomorph_diagonal q))).trans
        (one_mul g)))
    (hs.mdifferentiableAt (by simp)) v

/-- The zero form is not the canonical trivial connection when the Lie algebra is not zero: a
connection is the identity on the vertical vectors. -/
theorem not_isCanonicalTrivialConnection_zero [Nontrivial E] [Nonempty P.E] :
    ¬ P.IsCanonicalTrivialConnection I I' hP 0 := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty P.E›
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  exact hξ (h.1.vertical (P.diagonal p) ξ).symm

/-! ### The pullback of connections -/

/-- The pullback by `π` of a connection on `P` is a connection on `π^*P`: the pullback maps the
space of connections of `P` into the space of connections of `π^*P`. -/
theorem projectionPullback_mem_connections
    {Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΦ : Φ ∈ P.connections I I' hP) :
    P.projectionPullback I I' Φ ∈
      P.selfPullback.connections I (I'.prod I) (P.isSmooth_selfPullback I I') :=
  isConnection_comp_mfderiv (P.isSmooth_selfPullback I I') (contMDiff_snd hP) (fun _ _ ↦ rfl) hΦ

/-- The image under `π^*` of the affine space of connections of `P` lies in the affine space of
connections of `π^*P`. -/
theorem map_projectionPullback_connections_le :
    (P.connections I I' hP).map (P.projectionPullback I I').toAffineMap ≤
      P.selfPullback.connections I (I'.prod I) (P.isSmooth_selfPullback I I') := by
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact projectionPullback_mem_connections hΦ

omit [LieGroup I ∞ G] in
include hP in
/-- The pullback of `π^*Φ` by the diagonal section is `Φ`. -/
theorem projectionPullback_diagonal (Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)
    (p : P.E) (v : TangentSpace I' p) :
    P.projectionPullback I I' Φ (P.diagonal p) (mfderiv I' (I'.prod I) P.diagonal p v) = Φ p v := by
  have h1 := mfderiv_comp_apply_of_eq (g := fun y : P.selfPullback.E ↦ y.1.2) (f := P.diagonal) p
    ((contMDiff_snd hP).mdifferentiableAt (by simp))
    ((contMDiff_diagonal (I := I) (I' := I')).mdifferentiableAt (by simp)) rfl v
  have h2 : ((fun y : P.selfPullback.E ↦ y.1.2) ∘ P.diagonal) = id := rfl
  rw [h2, mfderiv_id] at h1
  exact congrArg (fun c : E' ↦ Φ p c) h1.symm

omit [LieGroup I ∞ G] in
include hP in
/-- The pullback by `π` is injective: it is an embedding of the space of connections of `P`
into that of `π^*P`. -/
theorem projectionPullback_injective : Function.Injective (P.projectionPullback I I') := by
  intro Φ₁ Φ₂ h
  funext p
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [← projectionPullback_diagonal (hP := hP) Φ₁ p v,
    ← projectionPullback_diagonal (hP := hP) Φ₂ p v, h]

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- The pullback by `π` is affine: it carries the affine combination `c • (Φ₁ - Φ₂) + Φ₃` of
forms on `P`, which is a connection when the three forms are, to the same combination of their
pullbacks. -/
theorem projectionPullback_smul_sub_add (c : ℝ)
    (Φ₁ Φ₂ Φ₃ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    P.projectionPullback I I' (c • (Φ₁ - Φ₂) + Φ₃) =
      c • (P.projectionPullback I I' Φ₁ - P.projectionPullback I I' Φ₂) +
        P.projectionPullback I I' Φ₃ :=
  rfl

/-- In the coordinates `(v, ζ)` of a tangent vector at `(p, p · g)` the pullback of a
connection `Φ` on `P` is `(v, ζ) ↦ Ad(g⁻¹) (Φ_p v) + d(L_{g⁻¹})_g ζ`. -/
theorem projectionPullback_apply {Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΦ : Φ ∈ P.connections I I' hP) (x : P.selfPullback.E) (v : E') (ζ : E) :
    @id E (P.projectionPullback I I' Φ x ((v, ζ) : E' × E)) =
      @id E (LieGroup.adjoint I G (P.fiberQuotient x)⁻¹ (Φ x.1.1 v)) +
        @id E (mfderiv I I (fun a : G ↦ (P.fiberQuotient x)⁻¹ * a) (P.fiberQuotient x) ζ) :=
  IsConnection.apply_mfderiv_fiberProduct_snd hΦ P.fiberProductHomeomorph (fun _ ↦ rfl) x v ζ

/-- The pullback of a connection `Φ` on `P` differs from the canonical trivial connection by
the horizontal form `(v, ζ) ↦ Ad(g⁻¹) (Φ_p v)` at `(p, p · g)`. -/
theorem projectionPullback_sub_apply {Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΦ : Φ ∈ P.connections I I' hP) (h : P.IsCanonicalTrivialConnection I I' hP Θ)
    (x : P.selfPullback.E) (v : E') (ζ : E) :
    @id E (P.projectionPullback I I' Φ x ((v, ζ) : E' × E)) - @id E (Θ x ((v, ζ) : E' × E)) =
      @id E (LieGroup.adjoint I G (P.fiberQuotient x)⁻¹ (Φ x.1.1 v)) := by
  rw [projectionPullback_apply hΦ x v ζ, isCanonicalTrivialConnection_apply h x v ζ,
    add_sub_cancel_right]

omit [LieGroup I ∞ G] in
include hP in
/-- The pullback `π^*Φ` of a form on `P` is the form `PrincipalBundle.pullbackConnection Φ` on
the product `P × G`, the pullback of `Φ` by the action `(p, g) ↦ p · g`, pulled back by the
homeomorphism `(p, q) ↦ (p, p⁻¹ q)` from `π^*P`. -/
theorem projectionPullback_eq_pullbackConnection
    (Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (x : P.selfPullback.E) :
    P.projectionPullback I I' Φ x =
      (pullbackConnection Φ (P.fiberProductHomeomorph x)).comp
        (mfderiv (I'.prod I) (I'.prod I)
          (fun y : P.selfPullback.E ↦ P.fiberProductHomeomorph y) x) := by
  have h1 := P.fiberProductHomeomorph.mfderiv_pullback_self (I'.prod I) x
  have h2 : (mfderiv (I'.prod I) I' (fun y : P.selfPullback.E ↦ y.1.2) x : E' × E →L[ℝ] E') =
      (mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1)
        (P.fiberProductHomeomorph x) : E' × E →L[ℝ] E') :=
    P.fiberProductHomeomorph.mfderiv_comp_pullback (I'.prod I) I'
      (fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ y.1.2) x
      (hP.contMDiff_smul.mdifferentiableAt (by simp))
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have e1 := congrArg (fun L : E' × E →L[ℝ] E' × E ↦ L w) h1
  have e2 := congrArg (fun L : E' × E →L[ℝ] E' ↦ L w) h2
  have e3 : (mfderiv (I'.prod I) I' (fun y : P.selfPullback.E ↦ y.1.2) x w : E') =
      mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) (P.fiberProductHomeomorph x)
        (mfderiv (I'.prod I) (I'.prod I)
          (fun y : P.selfPullback.E ↦ P.fiberProductHomeomorph y) x w) :=
    e2.trans (congrArg (fun c : E' × E ↦ (mfderiv (I'.prod I) I'
      (fun q : P.E × G ↦ op q.2 • q.1) (P.fiberProductHomeomorph x) : E' × E →L[ℝ] E') c) e1.symm)
  exact (form_apply_congr Φ (P.smul_fiberQuotient x).symm _).trans
    (congrArg (fun c : E' ↦ Φ (op (P.fiberQuotient x) • x.1.1) c) e3)

/-- The pullback of a connection on `P` is not the canonical trivial connection when the Lie
algebra is not zero: its pullback by the diagonal section is the connection, which is not zero.
So the embedding of the space of connections of `P` is not onto. -/
theorem not_isCanonicalTrivialConnection_projectionPullback [Nontrivial E] [Nonempty P.E]
    {Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΦ : Φ ∈ P.connections I I' hP) :
    ¬ P.IsCanonicalTrivialConnection I I' hP (P.projectionPullback I I' Φ) := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty P.E›
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  have h1 := h.2 p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ : E')
  have h2 := projectionPullback_diagonal (hP := hP) Φ p
    (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ : E')
  exact hξ ((IsConnection.vertical hΦ p ξ).symm.trans (h2.symm.trans h1))

end Smooth

section Units

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} Rˣ M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- For the group of units of a complete normed algebra the canonical trivial connection is
`g⁻¹ dg` for the quotient `g = p⁻¹ q`: at `(p, p · g)`, in the coordinates `(v, ζ)` of a tangent
vector, it is `(v, ζ) ↦ g⁻¹ ζ`. -/
theorem isCanonicalTrivialConnection_units_apply {hP : P.IsSmooth IM 𝓘(ℝ, R) I'}
    {Θ : ∀ x : P.selfPullback.E,
      TangentSpace (I'.prod 𝓘(ℝ, R)) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ}
    (h : P.IsCanonicalTrivialConnection 𝓘(ℝ, R) I' hP Θ) (x : P.selfPullback.E) (v : E')
    (ζ : R) :
    @id R (Θ x ((v, ζ) : E' × R)) = (((P.fiberQuotient x)⁻¹ : Rˣ) : R) * ζ :=
  (isCanonicalTrivialConnection_apply h x v ζ).trans
    (Units.maurerCartan_apply (P.fiberQuotient x) ζ)

end Units

/-! ### The trivial bundle of the non-zero real numbers over the line -/

section Line

variable (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))

/-- The product connection `(u, w) ↦ a⁻¹ w` at `(b, a)` of the trivial bundle `ℝ × ℝˣ`. -/
theorem unitsForm_zero_mem_connections :
    unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ) ∈
      (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP :=
  ⟨contMDiff_unitsForm contDiff_const, unitsForm_smul 0, unitsForm_orbit 0⟩

/-- On the pullback of the trivial bundle `ℝ × ℝˣ` over the line there is exactly one canonical
trivial connection. -/
theorem existsUnique_isCanonicalTrivialConnection_line :
    ∃! Θ : ∀ x : (trivial ℝ ℝˣ).selfPullback.E,
        TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ,
      (trivial ℝ ℝˣ).IsCanonicalTrivialConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP Θ :=
  existsUnique_isCanonicalTrivialConnection hP

/-- On the pullback of the trivial bundle `ℝ × ℝˣ` over the line the zero form is not the
canonical trivial connection. -/
theorem not_isCanonicalTrivialConnection_zero_line :
    ¬ (trivial ℝ ℝˣ).IsCanonicalTrivialConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP 0 :=
  haveI : Nonempty (trivial ℝ ℝˣ).E := ⟨((0 : ℝ), (1 : ℝˣ))⟩
  not_isCanonicalTrivialConnection_zero

include hP in
/-- The pullback of the product connection of the trivial bundle `ℝ × ℝˣ` over the line is a
connection on the pullback bundle. -/
theorem projectionPullback_unitsForm_mem_connections :
    (trivial ℝ ℝˣ).projectionPullback 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ)) ∈
      (trivial ℝ ℝˣ).selfPullback.connections 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        ((trivial ℝ ℝˣ).isSmooth_selfPullback 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :=
  projectionPullback_mem_connections (unitsForm_zero_mem_connections hP)

/-- The pullback of the product connection of the trivial bundle `ℝ × ℝˣ` over the line is not
the canonical trivial connection. -/
theorem not_isCanonicalTrivialConnection_projectionPullback_unitsForm :
    ¬ (trivial ℝ ℝˣ).IsCanonicalTrivialConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP
      ((trivial ℝ ℝˣ).projectionPullback 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ))) :=
  haveI : Nonempty (trivial ℝ ℝˣ).E := ⟨((0 : ℝ), (1 : ℝˣ))⟩
  not_isCanonicalTrivialConnection_projectionPullback (unitsForm_zero_mem_connections hP)

/-- The trivial bundle `ℝ × ℝˣ` over the line is a smooth principal bundle, so the hypothesis of
the tests of this section holds, and its pullback carries a canonical trivial connection. -/
theorem exists_isCanonicalTrivialConnection_line :
    ∃ (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      (Θ : ∀ x : (trivial ℝ ℝˣ).selfPullback.E,
        TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ),
      (trivial ℝ ℝˣ).IsCanonicalTrivialConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP Θ :=
  ⟨⟨contMDiff_proj_trivialUnits ℝ ℝ, exists_trivialization_trivialUnits ℝ ℝ,
    contMDiff_smul_trivialUnits ℝ ℝ⟩, (existsUnique_isCanonicalTrivialConnection _).exists⟩

end Line

/-! ### The canonical trivial connection and the connections pulled back from `P` -/

section Embedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [IsTopologicalGroup G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- The pullback `π^*` is an injective affine map from the connections of `P` to the connections
of `π^*P`, an affine embedding, and when the Lie algebra is not zero the canonical trivial
connection is a connection of `π^*P` that is not in its image. -/
theorem projectionPullback_ne_of_isCanonicalTrivialConnection [Nontrivial E] [Nonempty P.E]
    (hP : P.IsSmooth IM I I')
    (Θ : ∀ x : P.selfPullback.E, TangentSpace (I'.prod I) x →L[ℝ] GroupLieAlgebra I G)
    (hΘ : P.IsCanonicalTrivialConnection I I' hP Θ) :
    Function.Injective (P.projectionPullback I I') ∧
      (∀ (c : ℝ) (Φ₁ Φ₂ Φ₃ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G),
        P.projectionPullback I I' (c • (Φ₁ - Φ₂) + Φ₃) =
          c • (P.projectionPullback I I' Φ₁ - P.projectionPullback I I' Φ₂) +
            P.projectionPullback I I' Φ₃) ∧
      (∀ Φ ∈ P.connections I I' hP, P.projectionPullback I I' Φ ∈
        P.selfPullback.connections I (I'.prod I) (P.isSmooth_selfPullback I I')) ∧
      Θ ∈ P.selfPullback.connections I (I'.prod I) (P.isSmooth_selfPullback I I') ∧
      ∀ Φ ∈ P.connections I I' hP, P.projectionPullback I I' Φ ≠ Θ :=
  ⟨projectionPullback_injective (hP := hP), projectionPullback_smul_sub_add,
    fun _ hΦ ↦ projectionPullback_mem_connections hΦ, hΘ.1,
    fun _ hΦ h ↦ not_isCanonicalTrivialConnection_projectionPullback hΦ (h ▸ hΘ)⟩

end Embedding

end PrincipalBundle.CanonicalTrivialConnectionTests
