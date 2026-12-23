/-
Tests of connections and gauge transformations of bundles over surfaces.
-/
import Canon.ChernSimons.Classical.Field.Sanity
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.ChernSimons.CircleTorusGauge
import Canon.Lemmas.ChernSimons.FieldTorus
import Canon.Lemmas.ChernSimons.GaugeEquivariant
import Canon.Lemmas.ChernSimons.Prequantum.UnitSections
import Canon.Lemmas.ChernSimons.SlabUnits
import Canon.Lemmas.ChernSimons.SurfaceBundleExamples
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.ChernSimons.UnitsTorus
import Canon.Lemmas.ChernSimons.UnitsTorusPotentials
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.ProductUnitsBundle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Gauge.TrivializationForm
import Canon.Lemmas.Manifold.Parallelizable
import Canon.Lemmas.Manifold3.SphereQuotient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Canon.Lemmas.Gauge.ExactClosed

/-!
# Tests of connections on bundles over surfaces

* Every field gives a bundle of which it is a point; constant families and lines are smooth with
  the expected derivatives, which are unique.
* The identity fixes every connection, is central and is joined to itself; a central gauge
  transformation is one element of the centre on a connected surface, and on two tori it may
  fix one and move the other.
* The zero variation is exact, and in a group with trivial Lie algebra nothing else exists; the
  exact variations of a flat connection are closed.
* Gauge transformations compose associatively, with identity and inverses, act on connections and
  are the equivariant maps to the group; inversion in the fibres is none, and zero is no connection.
* The connections are an affine space over the variations, and the classes of fields on the
  bundles isomorphic to one bundle are its connections modulo gauge transformations.
* On `T² × Rˣ` connections are potentials, gauge transformations are maps to the units and act by
  `A ↦ h⁻¹ A h + h⁻¹ dh`; on the circle bundle of the torus `-2 ∫ ⟨a ∧ b⟩` is `-2` at `dx`, `dy`
  and gauge invariant. The field on the sphere is the boundary of the ball.
* The unit quaternions, a compact connected simply connected group, have a bundle over the torus
  with connections; a bundle of the lattice is no product; surfaces need not be connected.
* The projection of every bundle is a submersion and each fibre is one free orbit of the group.
* A family over a manifold is smooth exactly when it is smooth in every parametrisation, and the
  lines of such a family have smooth unit frames near every point with smooth sections in all
  parametrisations there: they form a Hermitian line bundle over the manifold.
* On the product of the torus with the units of an algebra: distinct connections, a family that is
  not smooth, one that is smooth in the parameter and in the tangent vector but not in both, the
  pullback by a gauge transformation that varies, stabilisers with a second
  component (one of its points joined to one in the gauge group), exact variations with values
  outside the centre and one that is not exact.
* With the lattice in the group, a variation that is the derivative of a function on the total space
  is not exact, as the function is not equivariant.
-/

namespace ChernSimons.SurfaceBundleSanity

noncomputable section

open Bundle MulOpposite Set
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (P : SurfaceBundle I G)

/-- The bundle of a field. -/
@[reducible] def bundleOf (S : SurfaceField I G) : SurfaceBundle I G :=
  { surface := S.surface
    EQ := S.EQ
    HQ := S.HQ
    IQ := S.IQ
    bundle := S.bundle
    isSmooth := S.isSmooth }

/-- A field is the field of a connection on its bundle. -/
theorem field_bundleOf (S : SurfaceField I G) :
    (bundleOf S).field ⟨S.connection, S.isConnection⟩ = S :=
  rfl

/-- Every field is the field of a bundle, whatever its surface: the empty one too. -/
theorem exists_bundle_of_field (S : SurfaceField I G) :
    ∃ (P : SurfaceBundle I G) (A : P.Connection), P.field A = S :=
  ⟨bundleOf S, ⟨S.connection, S.isConnection⟩, rfl⟩

/-- The connections are an affine space over the variations: exactly one translation takes one
connection to another. -/
theorem existsUnique_translate (A A' : P.Connection) :
    ∃! a : P.Variation, A'.1 = A.1 + a.1 := by
  refine ⟨⟨A'.1 - A.1, ?_⟩, (add_sub_cancel A.1 A'.1).symm,
    fun b hb => Subtype.ext (add_left_cancel (hb.symm.trans (add_sub_cancel A.1 A'.1).symm))⟩
  have h := AffineSubspace.vsub_mem_direction
    (s := P.bundle.connections I P.IQ P.isSmooth) A'.2 A.2
  rwa [vsub_eq_sub] at h

/-- The isomorphisms over the identity between the fields on one bundle are the gauge
transformations: the fields on a bundle form the groupoid of `𝒢` acting on `𝒜`. -/
theorem field_iso_iff_gauge (A A' : P.Connection) :
    (∃ h : SurfaceField.Iso (P.field A') (P.field A), ⇑h.base = id) ↔
      ∃ φ : P.Gauge, P.IsPullback φ A' A :=
  SurfaceBundle.exists_iso_field_iff

/-- A bundle map from the bundle of a field to the bundle `P` makes it the field of a connection
on `P`. -/
theorem exists_iso_of_bundleMap (S : SurfaceField I G)
    (b : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ P.surface.carrier)
    (hb : S.surface.orientation.Preserves P.surface.orientation b)
    (F : S.bundle.E → P.bundle.E) (hF : ContMDiff S.IQ P.IQ ∞ F)
    (hFg : ∀ (g : G) q, F (op g • q) = op g • F q)
    (hFp : ∀ q, P.bundle.proj (F q) = b (S.bundle.proj q)) :
    ∃ (A : P.Connection) (e : SurfaceField.Iso S (P.field A)), ⇑e.base = b ∧ e.map = F := by
  obtain ⟨χ, hχ, hχg, hχF, -⟩ := P.isSmooth.exists_inverse S.isSmooth hF hFg b hFp
  exact ⟨⟨_, PrincipalBundle.isConnection_comp_mfderiv P.isSmooth hχ hχg S.isConnection⟩,
    { base := b
      preserves := hb
      map := F
      mem_connectionMaps := ⟨hF, hFg, fun q =>
        PrincipalBundle.comp_mfderiv_inverse (hχ.mdifferentiable (by simp))
          (hF.mdifferentiable (by simp)) hχF S.connection q⟩
      proj_map := hFp }, rfl, rfl⟩

/-- Over a fixed diffeomorphism of surfaces the connections on `P` whose field is isomorphic to a
given field form one gauge class: the classes of fields on bundles isomorphic to `P` are the
classes `𝒜 / 𝒢`. -/
theorem iso_field_iff_gauge (S : SurfaceField I G) (A A' : P.Connection)
    (e : SurfaceField.Iso S (P.field A)) :
    (∃ e' : SurfaceField.Iso S (P.field A'), ⇑e'.base = ⇑e.base) ↔
      ∃ φ : P.Gauge, P.IsPullback φ A A' := by
  refine ⟨fun ⟨e', he⟩ => ?_, fun h => ?_⟩
  · obtain ⟨k, hk, -, -⟩ := e.exists_inverse
    refine SurfaceBundle.exists_iso_field_iff.1 ⟨k.trans e', funext fun x => ?_⟩
    show e'.base (k.base x) = x
    rw [hk, he]
    exact e.base.apply_symm_apply x
  · obtain ⟨k, hk⟩ := SurfaceBundle.exists_iso_field_iff.2 h
    exact ⟨e.trans k, funext fun x => congrFun hk (e.base x)⟩

/-- A translation moves a connection to a connection. -/
theorem exists_translate (A : P.Connection) (a : P.Variation) :
    ∃ A' : P.Connection, A'.1 = A.1 + a.1 :=
  ⟨⟨a.1 +ᵥ A.1, AffineSubspace.vadd_mem_of_mem_direction a.2 A.2⟩,
    (vadd_eq_add a.1 A.1).trans (add_comm _ _)⟩

/-- A constant family is smooth. -/
theorem isSmoothFamily_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : P.Connection) : P.IsSmoothFamily (fun _ : V => A) :=
  A.2.contMDiff.comp contMDiff_snd

/-- A constant family has derivative zero. -/
theorem hasVariation_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : P.Connection) (v u : V) : P.HasVariation (fun _ : V => A) v u 0 :=
  fun q w => hasDerivAt_const (0 : ℝ) (@id E (A.1 q w))

/-- The derivative of the line `A + t a` is `a`. -/
theorem hasVariation_line (A : P.Connection) (a : P.Variation) (γ : ℝ → P.Connection)
    (hγ : ∀ t, (γ t).1 = A.1 + t • a.1) : P.HasVariation γ 0 1 a := by
  intro q w
  have h : (fun t : ℝ => @id E ((γ (0 + t • 1)).1 q w)) =
      fun t : ℝ => @id E (A.1 q w) + t • @id E (a.1 q w) := by
    funext t
    rw [hγ, zero_add, smul_eq_mul, mul_one]
    rfl
  rw [h]
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const (@id E (a.1 q w)) |>.const_add (@id E (A.1 q w))

/-- A derivative of a family is unique. -/
theorem hasVariation_unique {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : V → P.Connection} {v u : V} {a b : P.Variation} (ha : P.HasVariation γ v u a)
    (hb : P.HasVariation γ v u b) : a = b :=
  Subtype.ext (funext fun q => ContinuousLinearMap.ext fun w => (ha q w).unique (hb q w))

/-- Every variation is the derivative of a family of connections. -/
theorem exists_hasVariation (A : P.Connection) (a : P.Variation) :
    ∃ γ : ℝ → P.Connection, γ 0 = A ∧ P.HasVariation γ 0 1 a :=
  ⟨fun t => ⟨(t • a.1) +ᵥ A.1,
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t a.2) A.2⟩,
    Subtype.ext (by simp),
    hasVariation_line P A a _ fun _ => (vadd_eq_add _ A.1).trans (add_comm _ _)⟩

/-- A line with nonzero direction does not have derivative zero. -/
theorem not_hasVariation_zero (A : P.Connection) (a : P.Variation) (ha : a ≠ 0)
    (γ : ℝ → P.Connection) (hγ : ∀ t, (γ t).1 = A.1 + t • a.1) :
    ¬ P.HasVariation γ 0 1 0 := fun h =>
  ha (hasVariation_unique P (hasVariation_line P A a γ hγ) h)

/-- The identity gauge transformation. -/
def idGauge : P.Gauge where
  toDiffeomorph := Diffeomorph.refl P.IQ P.bundle.E ∞
  proj_apply _ := rfl
  map_smul _ _ := rfl

/-- The identity fixes every connection. -/
theorem isPullback_id (A : P.Connection) : P.IsPullback (idGauge P) A A := by
  funext q
  show A.1 q = A.1 q ∘L mfderiv P.IQ P.IQ (id : P.bundle.E → P.bundle.E) q
  rw [mfderiv_id]
  exact (ContinuousLinearMap.comp_id _).symm

/-- The identity takes no connection to another. -/
theorem not_isPullback_id {A A' : P.Connection} (h : A' ≠ A) :
    ¬ P.IsPullback (idGauge P) A' A := fun hp =>
  h (Subtype.ext (Eq.trans hp (Eq.symm (isPullback_id P A))))

omit [LieGroup I ∞ G] in
/-- The identity is central. -/
theorem isLocallyConstantCentral_id : P.IsLocallyConstantCentral (idGauge P) :=
  ⟨LocallyConstant.const _ 1, fun _ => Subgroup.one_mem _, fun q => by
    show q = op (1 : G) • q
    rw [op_one, one_smul]⟩

omit [LieGroup I ∞ G] in
/-- On a connected surface a central gauge transformation is one element of the centre. -/
theorem exists_eq_smul [PreconnectedSpace P.surface.carrier] [Nonempty P.surface.carrier]
    {φ : P.Gauge} (h : P.IsLocallyConstantCentral φ) :
    ∃ c ∈ Subgroup.center G, ∀ q, φ.toDiffeomorph q = op c • q := by
  obtain ⟨c, hc, hφ⟩ := h
  refine ⟨c (Classical.arbitrary _), hc _, fun q => ?_⟩
  rw [hφ]
  exact congrArg (fun g => op g • q)
    (c.isLocallyConstant.apply_eq_of_preconnectedSpace _ (Classical.arbitrary _))

omit [LieGroup I ∞ G] in
/-- A gauge transformation that moves a point by an element outside the centre is not central. -/
theorem not_isLocallyConstantCentral {φ : P.Gauge} {q : P.bundle.E} {g : G}
    (hg : g ∉ Subgroup.center G) (hφ : φ.toDiffeomorph q = op g • q)
    (hfree : ∀ c : G, op c • q = q → c = 1) : ¬ P.IsLocallyConstantCentral φ := by
  rintro ⟨c, hc, hall⟩
  have h : op (c (P.bundle.proj q)) • q = op g • q := (hall q).symm.trans hφ
  have h2 : op (c (P.bundle.proj q) * g⁻¹) • q = q := by
    rw [op_mul, mul_smul, h, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  exact hg (eq_of_mul_inv_eq_one (hfree _ h2) ▸ hc _)

/-- The identity lies in the identity component of every stabiliser. -/
theorem isStabiliserHomotopic_id (A : P.Connection) :
    P.IsStabiliserHomotopic A (idGauge P) :=
  ⟨fun _ => idGauge P, contMDiff_snd, fun _ => isPullback_id P A, fun _ => rfl, fun _ => rfl⟩

/-- The identity component of the stabiliser lies in the stabiliser. -/
theorem isPullback_of_isStabiliserHomotopic {A : P.Connection} {φ : P.Gauge}
    (h : P.IsStabiliserHomotopic A φ) : P.IsPullback φ A A := by
  obtain ⟨Φ, -, hfix, -, h1⟩ := h
  have hd : ((Φ 1).toDiffeomorph : P.bundle.E → P.bundle.E) = φ.toDiffeomorph := funext h1
  have := hfix 1
  unfold SurfaceBundle.IsPullback PrincipalBundle.GaugeTransformation.pullback at this ⊢
  rwa [hd] at this

/-- The zero variation is exact. -/
theorem isExactVariation_zero [FiniteDimensional ℝ E] (A : P.Connection) :
    P.IsExactVariation A 0 := by
  refine ⟨fun _ => 0, contMDiff_const, fun g q => (map_zero _).symm, fun q w => ?_⟩
  show (0 : GroupLieAlgebra I G) = _
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hb : ⁅A.1 q w, (0 : GroupLieAlgebra I G)⁆ = 0 := lie_zero _
  rw [mfderiv_const]
  erw [hb, add_zero]
  rfl

/-- The exact variations of a flat connection are closed, `d_A (d_A ξ) = 0`: they lie in the formal
tangent space of the flat connections. -/
theorem mem_flatTangentSpace_of_isExactVariation [FiniteDimensional ℝ E] {A : P.Connection}
    (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) {a : P.Variation}
    (h : P.IsExactVariation A a) :
    a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 := by
  obtain ⟨ξ, hξ, -, he⟩ := h
  exact ⟨a.2, fun q => PrincipalBundle.covariantExtDerivOneForm_eq_zero_of_exact
    (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections A.2 q)
    (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_direction a.2 q) (hA.2 q) isOpen_univ
    (mem_univ q) hξ.contMDiffOn fun q _ w => he q w⟩

/-- An exact variation is killed by vertical vectors, as every variation is. -/
theorem apply_vertical_eq_zero {A : P.Connection} (a : P.Variation) (q : P.bundle.E)
    (η : GroupLieAlgebra I G) :
    a.1 q (mfderiv I P.IQ (fun g : G => op g • q) 1 η) = 0 := by
  obtain ⟨A', hA'⟩ := exists_translate P A a
  have h := A'.2.vertical q η
  rw [hA'] at h
  replace h : A.1 q (mfderiv I P.IQ (fun g : G => op g • q) 1 η) +
      a.1 q (mfderiv I P.IQ (fun g : G => op g • q) 1 η) = η := h
  have hA : A.1 q (mfderiv I P.IQ (fun g : G => op g • q) 1 η) = η := A.2.vertical q η
  rw [hA] at h
  exact add_eq_left.1 h

omit [LieGroup I ∞ G] in
/-- The gauge transformations compose associatively, with an identity and inverses. -/
theorem gauge_group [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    (φ ψ χ : P.Gauge) :
    ∃ (mul : P.Gauge → P.Gauge → P.Gauge) (one : P.Gauge) (inv : P.Gauge → P.Gauge),
      (∀ q, (mul φ ψ).toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) ∧
      (∀ q, (mul (mul φ ψ) χ).toDiffeomorph q = (mul φ (mul ψ χ)).toDiffeomorph q) ∧
      (∀ q, one.toDiffeomorph q = q) ∧ (∀ q, (mul one φ).toDiffeomorph q = φ.toDiffeomorph q) ∧
      (∀ q, (mul φ one).toDiffeomorph q = φ.toDiffeomorph q) ∧
      (∀ q, (mul (inv φ) φ).toDiffeomorph q = q) ∧ ∀ q, (mul φ (inv φ)).toDiffeomorph q = q :=
  ⟨fun a b => SurfaceBundle.gaugeTrans b a, SurfaceBundle.gaugeRefl P, SurfaceBundle.gaugeSymm,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun q => φ.toDiffeomorph.symm_apply_apply q, fun q => φ.toDiffeomorph.apply_symm_apply q⟩

/-- The gauge group acts on the connections: pullbacks exist, compose and invert. -/
theorem gauge_action [FiniteDimensional ℝ E] [IsTopologicalGroup G] (φ ψ : P.Gauge)
    (A : P.Connection) :
    (∃ A', P.IsPullback φ A' A) ∧ ∀ A' A'', P.IsPullback φ A' A → P.IsPullback ψ A'' A' →
      P.IsPullback (SurfaceBundle.gaugeTrans ψ φ) A'' A ∧
        P.IsPullback (SurfaceBundle.gaugeSymm φ) A A' :=
  ⟨SurfaceBundle.exists_isPullback φ A, fun _ _ h h' =>
    ⟨SurfaceBundle.IsPullback.trans (fun _ => rfl) h h', SurfaceBundle.IsPullback.symm h⟩⟩

/-- The gauge transformations are the smooth maps to the group equivariant for conjugation. -/
theorem gauge_equivariantMap :
    (∀ φ : P.Gauge, ∃! g : P.bundle.E → G, ContMDiff P.IQ I ∞ g ∧
      (∀ (h : G) p, g (op h • p) = h⁻¹ * g p * h) ∧ ∀ p, φ.toDiffeomorph p = op (g p) • p) ∧
    ∀ g : P.bundle.E → G, ContMDiff P.IQ I ∞ g → (∀ (h : G) p, g (op h • p) = h⁻¹ * g p * h) →
      ∃ φ : P.Gauge, ∀ p, φ.toDiffeomorph p = op (g p) • p :=
  ⟨SurfaceBundle.existsUnique_equivariantMap,
    fun _ hg hgh => SurfaceBundle.exists_gauge_of_equivariantMap hg hgh⟩

omit [LieGroup I ∞ G] in
/-- The projection of every bundle is a submersion. -/
theorem surjective_mfderiv_proj (q : P.bundle.E) :
    Function.Surjective (mfderiv P.IQ (𝓡 2) P.bundle.proj q) :=
  P.isSmooth.surjective_mfderiv_proj q

omit [LieGroup I ∞ G] in
/-- Every fibre is one free orbit of the group. -/
theorem existsUnique_smul_of_proj_eq {p q : P.bundle.E}
    (h : P.bundle.proj p = P.bundle.proj q) : ∃! g : G, op g • p = q := by
  obtain ⟨g, hg⟩ := P.bundle.exists_smul_eq h
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have e : op (g' * g⁻¹) • p = p := by
    rw [op_mul, mul_smul, hg', ← hg, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  exact mul_inv_eq_one.1 (P.bundle.eq_one_of_smul_eq e)

end General

/-- A translation of a connection gives a smooth family. -/
theorem isSmoothFamily_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (P : SurfaceBundle I G) (A : P.Connection) (a : P.Variation) (γ : ℝ → P.Connection)
    (hγ : ∀ t, (γ t).1 = A.1 + t • a.1) : P.IsSmoothFamily γ := by
  obtain ⟨A', hA'⟩ := exists_translate P A a
  have h := ((A.2.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))).add
    (contMDiff_fst.smul ((A'.2.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))).sub
      (A.2.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))))))
  refine h.congr fun z => ?_
  show @id E ((γ z.1).1 z.2.1 z.2.2) =
    @id E (A.1 z.2.1 z.2.2) + z.1 • (@id E (A'.1 z.2.1 z.2.2) - @id E (A.1 z.2.1 z.2.2))
  rw [hγ, hA', show @id E ((A.1 + a.1) z.2.1 z.2.2) =
    @id E (A.1 z.2.1 z.2.2) + @id E (a.1 z.2.1 z.2.2) from rfl, add_sub_cancel_left]
  rfl

section Parameters

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {n : ℕ} {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin n)) U]
  [IsManifold (𝓡 n) ∞ U]

/-- Near every point of a manifold there is a smooth map from the whole vector space that has a
smooth inverse on an open neighbourhood. -/
theorem exists_parametrisation (u : U) :
    ∃ (r : EuclideanSpace ℝ (Fin n) → U) (ρ : U → EuclideanSpace ℝ (Fin n)) (N : Set U),
      ContMDiff (𝓡 n) (𝓡 n) ∞ r ∧ IsOpen N ∧ u ∈ N ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ ρ N ∧
        ∀ x ∈ N, r (ρ x) = x := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) u
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 c.open_target (c u)
    (c.map_source (mem_chart_source _ u))
  let b : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall (c u) ε
  have hbt : b.target = Metric.ball (c u) ε := OpenPartialHomeomorph.univBall_target _ hε
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbd : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  have hbi : ContDiffOn ℝ ∞ b.symm (Metric.ball (c u) ε) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hr : ∀ v, b v ∈ c.target :=
    fun v => hb (hbt ▸ b.map_source (hbs ▸ mem_univ v))
  refine ⟨fun v => c.symm (b v), fun x => b.symm (c x), c.source ∩ c ⁻¹' Metric.ball (c u) ε,
    fun v => ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds (hr v))).comp v (hbd.contMDiff v),
    c.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨mem_chart_source _ u, Metric.mem_ball_self hε⟩,
    hbi.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓡 n) (n := ∞)).mono inter_subset_left) fun x hx => hx.2,
    fun x hx => ?_⟩
  show c.symm (b (b.symm (c x))) = x
  rw [b.right_inv (hbt.symm ▸ hx.2), c.left_inv hx.1]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A family of connections over a manifold depends smoothly on the point and the tangent vector
together exactly when it is a smooth family in every parametrisation. -/
theorem contMDiff_manifold_iff_isSmoothFamily (γ : U → P.Connection) :
    ContMDiff ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : U × TangentBundle P.IQ P.bundle.E => @id E ((γ z.1).1 z.2.1 z.2.2)) ↔
      ∀ r : EuclideanSpace ℝ (Fin n) → U, ContMDiff (𝓡 n) (𝓡 n) ∞ r →
        P.IsSmoothFamily fun v => γ (r v) := by
  refine ⟨fun h r hr => h.comp ((hr.comp contMDiff_fst).prodMk contMDiff_snd), fun h z => ?_⟩
  obtain ⟨r, ρ, N, hr, hN, hz, hρ, hρr⟩ := exists_parametrisation (n := n) z.1
  have e : ∀ᶠ y : U × TangentBundle P.IQ P.bundle.E in nhds z, y.1 ∈ N :=
    (continuous_fst.tendsto z).eventually (hN.mem_nhds hz)
  refine (((h r hr).contMDiffAt).comp z
    (((hρ.contMDiffAt (hN.mem_nhds hz)).comp z contMDiffAt_fst).prodMk contMDiffAt_snd))
      |>.congr_of_eventuallyEq (e.mono fun y hy => ?_)
  show _ = @id E ((γ (r (ρ y.1))).1 y.2.1 y.2.2)
  rw [hρr y.1 hy]

variable [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- Smoothness of a section does not depend on how the connections of a family are written. -/
theorem isSmoothSection_congr {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {γ γ' : V → P.Connection}
    {σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection}
    {σ' : ∀ v, D.line (P.field (γ' v)).surface.orientation (P.field (γ' v)).connection}
    (h : ∀ v, (⟨γ' v, σ' v⟩ :
        Σ A, D.line (P.field A).surface.orientation (P.field A).connection) = ⟨γ v, σ v⟩)
    (hσ : IsSmoothSection D P γ σ) : IsSmoothSection D P γ' σ' := by
  obtain rfl : γ' = γ := funext fun v => congrArg Sigma.fst (h v)
  obtain rfl : σ' = σ := funext fun v => eq_of_heq (Sigma.ext_iff.1 (h v)).2
  exact hσ

/-- Proposition 2.17: the lines of a smooth family of connections over a manifold form a smooth
Hermitian line bundle. Near every point they have a frame of unit norm that is a smooth section
in every parametrisation there, and the smooth sections of the parametrisation are its multiples
by smooth functions. -/
theorem exists_unitFrame_manifold (γ : U → P.Connection)
    (hγ : ContMDiff ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
      (fun z : U × TangentBundle P.IQ P.bundle.E => @id E ((γ z.1).1 z.2.1 z.2.2))) (u : U) :
    ∃ (N : Set U) (e : ∀ x, D.line (P.field (γ x)).surface.orientation
        (P.field (γ x)).connection),
      IsOpen N ∧ u ∈ N ∧ (∀ x, IsUnitVector D (e x)) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (r : V → U),
        ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ r → (∀ v, r v ∈ N) → ∀ f : V → ℂ,
          (IsSmoothSection D P (fun v => γ (r v)) (fun v => f v • e (r v)) ↔
            ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t)) := by
  obtain ⟨φ, ρ, N, hφ, hN, hu, hρ, hρφ⟩ := exists_parametrisation (n := n) u
  obtain ⟨s, hs, hss⟩ :=
    exists_smooth_unitSection D P ((contMDiff_manifold_iff_isSmoothFamily γ).1 hγ φ hφ)
  have key : ∀ x, ∃ l : D.line (P.field (γ x)).surface.orientation (P.field (γ x)).connection,
      IsUnitVector D l ∧ (x ∈ N →
        (⟨γ x, l⟩ : Σ A, D.line (P.field A).surface.orientation (P.field A).connection) =
          ⟨γ (φ (ρ x)), s (ρ x)⟩) := by
    intro x
    by_cases hx : x ∈ N
    · have h : ∀ y, y = x → ∀ l : D.line (P.field (γ y)).surface.orientation
          (P.field (γ y)).connection, IsUnitVector D l →
          ∃ l' : D.line (P.field (γ x)).surface.orientation (P.field (γ x)).connection,
            IsUnitVector D l' ∧ (⟨γ x, l'⟩ :
              Σ A, D.line (P.field A).surface.orientation (P.field A).connection) = ⟨γ y, l⟩ := by
        rintro y rfl l hl
        exact ⟨l, hl, rfl⟩
      obtain ⟨l, hl, he⟩ := h _ (hρφ x hx) (s (ρ x)) (hs _)
      exact ⟨l, hl, fun _ => he⟩
    · obtain ⟨l, hl, -⟩ := exists_isUnitVector D (P.field (γ x))
      exact ⟨l, hl, fun h => (hx h).elim⟩
  choose e he heq using key
  refine ⟨N, e, hN, hu, he, fun V _ _ _ r hr hrN f => ?_⟩
  have hsm : IsSmoothSection D P (fun v => γ (r v)) fun v => e (r v) :=
    isSmoothSection_congr D (fun v => heq (r v) (hrN v))
      (hss.comp_param (contMDiff_iff_contDiff.1 (hρ.comp_contMDiff hr hrN)))
  exact isSmoothSection_smul_iff (fun v => he (r v)) hsm f

end Parameters

section Units

open ChernSimons.UnitsTorus
open Manifold (FlatTorus)
open scoped Quaternion

attribute [local instance] PrincipalBundle.rightMulAction

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The product bundle of the units of `R` over the torus. -/
@[reducible] def unitsBundle : SurfaceBundle 𝓘(ℝ, R) Rˣ :=
  { surface := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
    EQ := Plane × R
    HQ := ModelProd Plane R
    IQ := (𝓡 2).prod 𝓘(ℝ, R)
    bundle := product R
    isSmooth := isSmooth_product R }

variable {R}

/-- The connection with a potential. -/
abbrev potential (A : FlatTorus 2 → Plane →L[ℝ] R)
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A) : (unitsBundle R).Connection :=
  ⟨form A, isConnection_form hA⟩

/-- The connection with constant potential. -/
abbrev constConnection (L : Plane →L[ℝ] R) : (unitsBundle R).Connection :=
  potential (fun _ => L) contMDiff_const

/-- The variation between two connections with potentials. -/
abbrev variation (A B : FlatTorus 2 → Plane →L[ℝ] R)
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A)
    (hB : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ B) : (unitsBundle R).Variation :=
  ⟨form A - form B, form_sub_mem_direction hA hB⟩

/-- The first coordinate times a vector of the Lie algebra. -/
abbrev coordinate (c : R) : Plane →L[ℝ] R :=
  (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight c

/-- The potential `d(sin 2π x) c`. -/
abbrev wavePotential (c : R) (x : FlatTorus 2) : Plane →L[ℝ] R := (waveDeriv x).smulRight c

omit [CompleteSpace R] in
/-- The wave potential is smooth. -/
theorem contMDiff_wavePotential (c : R) :
    ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ (wavePotential c) :=
  ((ContinuousLinearMap.smulRightL ℝ Plane R).flip c).contMDiff.comp contMDiff_waveDeriv

/-- On the torus the connections `0` and `dx` differ. -/
theorem constConnection_ne :
    constConnection (coordinate (1 : ℝ)) ≠ constConnection (0 : Plane →L[ℝ] ℝ) := fun h => by
  let q : (product ℝ).E := (FlatTorus.proj 0, 1)
  let v : Plane × ℝ := (EuclideanSpace.single 0 1, 0)
  have h1 : @id ℝ (form (fun _ => coordinate (1 : ℝ)) q v) = @id ℝ (form (fun _ => 0) q v) :=
    congrArg (fun A : (unitsBundle ℝ).Connection => @id ℝ (A.1 q v)) h
  have h2 := (form_apply _ q v).symm.trans (h1.trans (form_apply _ q v))
  simp [q, v] at h2

/-- The family `|t| dx` is not smooth. -/
theorem not_isSmoothFamily_abs :
    ¬ (unitsBundle ℝ).IsSmoothFamily fun t : ℝ => constConnection (coordinate |t|) := by
  intro h
  let w : TangentBundle (unitsBundle ℝ).IQ (product ℝ).E :=
    ⟨(FlatTorus.proj 0, 1), ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)⟩
  refine not_differentiableAt_abs_zero (((ContMDiff.comp h (contMDiff_id.prodMk
    (contMDiff_const (c := w)))).contDiff.differentiable (by simp) 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
  show |t| = @id ℝ (form (fun _ => coordinate |t|) w.1 w.2)
  erw [form_apply]
  simp [w]

/-- The family `|t| dx` has no derivative at `0`: those from the two sides are `dx` and `-dx`. -/
theorem not_hasVariation_abs (a : (unitsBundle ℝ).Variation) :
    ¬ (unitsBundle ℝ).HasVariation (fun t : ℝ => constConnection (coordinate |t|)) 0 1 a := by
  intro h
  refine not_differentiableAt_abs_zero ((h (FlatTorus.proj 0, 1)
    ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
  refine Eq.trans ?_ (form_apply (fun _ => coordinate |0 + t • (1 : ℝ)|)
    ((FlatTorus.proj 0, 1) : (product ℝ).E) ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)).symm
  simp

/-- The first coordinate circle in the product of the torus with the units. -/
abbrev curvePoint (t : ℝ) : (product ℝ).E :=
  (FlatTorus.proj (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)), 1)

/-- The velocity of that circle. -/
abbrev curveVector (t : ℝ) : TangentBundle (unitsBundle ℝ).IQ (product ℝ).E :=
  tangentMap 𝓘(ℝ, ℝ) (unitsBundle ℝ).IQ curvePoint ⟨t, (1 : ℝ)⟩

/-- The velocity depends continuously on the time. -/
theorem continuous_curveVector : Continuous curveVector := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ curvePoint :=
    ((FlatTorus.contMDiff_proj ∞).comp
      (contDiff_id.smul contDiff_const).contMDiff).prodMk contMDiff_const
  exact (hc.continuous_tangentMap (by simp)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const))

/-- The velocity is the first coordinate vector. -/
theorem curveVector_snd (t : ℝ) :
    (curveVector t).2 = ((EuclideanSpace.single 0 1, 0) : Plane × ℝ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2)
      (fun s : ℝ => FlatTorus.proj (s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) 1)) := by
    have hg := ((FlatTorus.contMDiff_proj (d := 2) ∞).mdifferentiableAt (by simp)
      (x := t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasMFDerivAt
    rw [FlatTorus.mfderiv_proj] at hg
    exact (hg.comp t ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasFDerivAt.hasMFDerivAt).congr_mfderiv (by rfl)
  have h2 := h1.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝˣ) t)
  show mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) curvePoint t (1 : ℝ) = _
  erw [h2.mfderiv]
  exact Prod.ext (one_smul ℝ _) rfl

/-- So it is that vector at the point of the circle. -/
theorem curveVector_eq (t : ℝ) :
    curveVector t = ⟨curvePoint t, ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)⟩ :=
  TotalSpace.ext rfl (heq_of_eq (curveVector_snd t))

/-- A family that is smooth in the parameter for each tangent vector and in the tangent vector
for each parameter need not be smooth: the potentials `2 t s / (t² + s²) dx`, with `s = sin 2π x`
and value `0` at `t = s = 0`, are not even continuous at `t = x = 0`. -/
theorem not_isSmoothFamily_separately :
    ∃ γ : ℝ → (unitsBundle ℝ).Connection,
      (∀ w : TangentBundle (unitsBundle ℝ).IQ (product ℝ).E,
        ContDiff ℝ ∞ fun t => @id ℝ ((γ t).1 w.1 w.2)) ∧
      (∀ t, ContMDiff (unitsBundle ℝ).IQ.tangent 𝓘(ℝ, ℝ) ∞
        fun w : TangentBundle (unitsBundle ℝ).IQ (product ℝ).E => @id ℝ ((γ t).1 w.1 w.2)) ∧
      ¬ (unitsBundle ℝ).IsSmoothFamily γ := by
  let F : ℝ → ℝ → ℝ := fun t s => 2 * t * s / (t ^ 2 + s ^ 2)
  have hF : ∀ t, ContDiff ℝ ∞ (F t) ∧ ContDiff ℝ ∞ fun s => F s t := by
    intro t
    by_cases ht : t = 0
    · have e1 : F t = fun _ => 0 := funext fun s => by simp [F, ht]
      have e2 : (fun s => F s t) = fun _ => 0 := funext fun s => by simp [F, ht]
      rw [e1, e2]
      exact ⟨contDiff_const, contDiff_const⟩
    · exact ⟨(contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
          fun s => by positivity,
        ((contDiff_const.mul contDiff_id).mul contDiff_const).div
          ((contDiff_id.pow 2).add contDiff_const) fun s => by positivity⟩
  have hA : ∀ t, ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ fun x => coordinate (F t (wave x)) :=
    fun t => ((ContinuousLinearMap.smulRightL ℝ Plane ℝ)
      (EuclideanSpace.proj (0 : Fin 2))).contMDiff.comp ((hF t).1.contMDiff.comp contMDiff_wave)
  let γ : ℝ → (unitsBundle ℝ).Connection :=
    fun t => potential (fun x => coordinate (F t (wave x))) (hA t)
  refine ⟨γ, fun w => ?_, fun t => (γ t).2.contMDiff, fun h => ?_⟩
  · obtain ⟨q, u⟩ := w
    let v : Plane × ℝ := u
    have hc : ContDiff ℝ ∞ fun t => ((q.2⁻¹ : ℝˣ) : ℝ) * v.2 +
        ((q.2⁻¹ : ℝˣ) : ℝ) * (v.1 0 * F t (wave q.1) * (q.2 : ℝ)) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_const.mul (hF _).2).mul contDiff_const))
    exact hc
  · let ψ : ℝ → ℝ := fun t => F (Real.sin (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))
    have hψ : Continuous ψ := by
      refine (h.continuous.comp ((Real.continuous_sin.comp
        ((continuous_const (y := 2 * Real.pi)).mul continuous_id)).prodMk continuous_curveVector)).congr
          fun t => ?_
      simp only [Function.comp_apply, curveVector_eq]
      refine (form_apply (fun x => coordinate (F _ (wave x))) (curvePoint t)
        ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)).trans ?_
      simp [ψ, wave_proj]
    have h1 : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ψ t = 1 := fun t ht => by
      have hs : Real.sin (2 * Real.pi * t) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos ht.1)
          (by nlinarith [Real.pi_pos, ht.2])).ne'
      simp only [ψ, F]
      field_simp
      ring
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (1 / 2)) := by
      rw [closure_Ioo (by norm_num)]
      norm_num
    have h2 : ψ 0 = 1 :=
      (isClosed_eq hψ continuous_const).closure_subset_iff.2 h1 h0
    simp [ψ, F] at h2

/-- The line from `0` to `dx` is smooth, its derivative is `dx`, and that is not zero. -/
theorem hasVariation_coordinate :
    ∃ (γ : ℝ → (unitsBundle ℝ).Connection) (a : (unitsBundle ℝ).Variation),
      (unitsBundle ℝ).IsSmoothFamily γ ∧ (unitsBundle ℝ).HasVariation γ 0 1 a ∧
        ¬ (unitsBundle ℝ).HasVariation γ 0 1 0 := by
  let a := variation (R := ℝ) (fun _ => coordinate 1) (fun _ => 0) contMDiff_const contMDiff_const
  let A := constConnection (0 : Plane →L[ℝ] ℝ)
  have hγ : ∀ t : ℝ, (constConnection (coordinate t)).1 = A.1 + t • a.1 := fun t => by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    let x : Plane × ℝ := v
    show ((q.2⁻¹ : ℝˣ) : ℝ) * x.2 + ((q.2⁻¹ : ℝˣ) : ℝ) * (coordinate t x.1 * (q.2 : ℝ)) =
      ((q.2⁻¹ : ℝˣ) : ℝ) * x.2 + ((q.2⁻¹ : ℝˣ) : ℝ) * (0 * (q.2 : ℝ)) +
      t * ((((q.2⁻¹ : ℝˣ) : ℝ) * x.2 + ((q.2⁻¹ : ℝˣ) : ℝ) * (coordinate 1 x.1 * (q.2 : ℝ))) -
        (((q.2⁻¹ : ℝˣ) : ℝ) * x.2 + ((q.2⁻¹ : ℝˣ) : ℝ) * (0 * (q.2 : ℝ))))
    simp
    ring
  refine ⟨fun t => constConnection (coordinate t), a, isSmoothFamily_line _ A a _ hγ,
    hasVariation_line _ A a _ hγ, not_hasVariation_zero _ A a (fun h => constConnection_ne ?_) _ hγ⟩
  exact Subtype.ext (sub_eq_zero.1 (congrArg Subtype.val h))

/-- The total space of a bundle of the units of `ℝ` has dimension three, the sum of the dimensions
of the surface and of the group. -/
theorem exists_totalSpace_dimension :
    ∃ P : SurfaceBundle 𝓘(ℝ, ℝ) ℝˣ, Module.finrank ℝ P.EQ = 3 :=
  ⟨unitsBundle ℝ, by
    show Module.finrank ℝ (Plane × ℝ) = 3
    simp⟩

/-- Left multiplication by a function on the torus as a gauge transformation. -/
abbrev mulGauge (h : FlatTorus 2 → Rˣ) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ h) :
    (unitsBundle R).Gauge where
  toDiffeomorph :=
    { toFun := fun q => (q.1, h q.1 * q.2)
      invFun := fun q => (q.1, (h q.1)⁻¹ * q.2)
      left_inv := fun q => Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun q => Prod.ext rfl (mul_inv_cancel_left _ _)
      contMDiff_toFun := contMDiff_fst.prodMk ((hh.comp contMDiff_fst).mul contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk ((hh.comp contMDiff_fst).inv.mul contMDiff_snd) }
  proj_apply _ := rfl
  map_smul g q := Prod.ext rfl (mul_assoc (h q.1) q.2 g).symm

/-- Multiplication by a constant. -/
abbrev constGauge (c : Rˣ) : (unitsBundle R).Gauge := mulGauge (fun _ => c) contMDiff_const

/-- The function `exp (sin 2π x)` with values in the units. -/
abbrev expWave (x : FlatTorus 2) : ℝˣ := Units.mk0 (Real.exp (wave x)) (Real.exp_ne_zero _)

/-- It is smooth. -/
theorem contMDiff_expWave : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ expWave :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    (Real.contDiff_exp.contMDiff.comp contMDiff_wave)

/-- Multiplication by `exp (sin 2π x)` pulls the product connection back to the connection of the
form `+d(sin 2π x)`. -/
theorem isPullback_expWave :
    (unitsBundle ℝ).IsPullback (mulGauge expWave contMDiff_expWave)
      (potential (wavePotential 1) (contMDiff_wavePotential 1)) (constConnection 0) := by
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun p : (product ℝ).E => expWave p.1 * p.2) q
      (((Real.exp (wave q.1) • waveDeriv q.1).comp
          (ContinuousLinearMap.fst ℝ Plane ℝ)).smulRight (q.2 : ℝ) +
        Real.exp (wave q.1) • ContinuousLinearMap.snd ℝ Plane ℝ) := by
    have he : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => Real.exp (wave x)) q.1
        (Real.exp (wave q.1) • waveDeriv q.1) := by
      refine (((Real.hasDerivAt_exp (wave q.1)).hasFDerivAt.hasMFDerivAt).comp q.1
        (hasMFDerivAt_wave q.1)).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun u => ?_
      show waveDeriv q.1 u * Real.exp (wave q.1) = Real.exp (wave q.1) * waveDeriv q.1 u
      exact mul_comm _ _
    have hval : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun p : (product ℝ).E => Real.exp (wave p.1) * (p.2 : ℝ)) q
        (((Real.exp (wave q.1) • waveDeriv q.1).comp
            (ContinuousLinearMap.fst ℝ Plane ℝ)).smulRight (q.2 : ℝ) +
          Real.exp (wave q.1) • ContinuousLinearMap.snd ℝ Plane ℝ) := by
      refine ((he.comp q (hasMFDerivAt_fst q)).mul
        ((Units.hasMFDerivAt_val (𝕜 := ℝ) q.2).comp q (hasMFDerivAt_snd q))).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun (u : Plane × ℝ) => ?_
      show Real.exp (wave q.1) * u.2 + (q.2 : ℝ) * (Real.exp (wave q.1) * waveDeriv q.1 u.1) =
        (Real.exp (wave q.1) * waveDeriv q.1 u.1) * (q.2 : ℝ) + Real.exp (wave q.1) * u.2
      ring
    have hm : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun p : (product ℝ).E => expWave p.1 * p.2) q :=
      ((contMDiff_expWave.comp contMDiff_fst).mul contMDiff_snd).mdifferentiableAt (by simp)
    exact hm.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun u =>
      (Units.mfderiv_val_comp_apply hm u).trans (congrArg (fun L => L u) hval.mfderiv))
  show @id ℝ (form (wavePotential 1) q v) =
    @id ℝ (form (fun _ => 0) ((q.1, expWave q.1 * q.2) : (product ℝ).E)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p : (product ℝ).E => ((p.1, expWave p.1 * p.2) : (product ℝ).E)) q v))
  erw [((hasMFDerivAt_fst q).prodMk h1).mfderiv]
  let x : Plane × ℝ := v
  show ((q.2⁻¹ : ℝˣ) : ℝ) * x.2 + ((q.2⁻¹ : ℝˣ) : ℝ) * (waveDeriv q.1 x.1 * 1 * (q.2 : ℝ)) =
    (((expWave q.1 * q.2)⁻¹ : ℝˣ) : ℝ) * ((Real.exp (wave q.1) * waveDeriv q.1 x.1) * (q.2 : ℝ) +
        Real.exp (wave q.1) * x.2) +
      (((expWave q.1 * q.2)⁻¹ : ℝˣ) : ℝ) * (0 * ((expWave q.1 * q.2 : ℝˣ) : ℝ))
  simp
  field_simp
  ring

/-- It does not pull that connection back to the product connection. -/
theorem not_isPullback_expWave :
    ¬ (unitsBundle ℝ).IsPullback (mulGauge expWave contMDiff_expWave)
      (constConnection 0) (constConnection 0) := fun h => by
  have e := Subtype.ext (Eq.trans isPullback_expWave (Eq.symm h))
  let q : (product ℝ).E := (FlatTorus.proj 0, 1)
  let v : Plane × ℝ := (EuclideanSpace.single 0 1, 0)
  have h1 : @id ℝ (form (wavePotential 1) q v) = @id ℝ (form (fun _ => 0) q v) :=
    congrArg (fun A : (unitsBundle ℝ).Connection => @id ℝ (A.1 q v)) e
  have h2 := (form_apply _ q v).symm.trans (h1.trans (form_apply _ q v))
  simp [q, v, waveDeriv_proj] at h2

/-- A constant is central. -/
theorem isLocallyConstantCentral_constGauge (c : ℝˣ) :
    (unitsBundle ℝ).IsLocallyConstantCentral (constGauge c) :=
  ⟨LocallyConstant.const _ c, fun _ => Subgroup.mem_center_iff.2 fun g => mul_comm g c,
    fun q => Prod.ext rfl (mul_comm c q.2)⟩

/-- Multiplication by `exp (sin 2π x)` is not locally constant. -/
theorem not_isLocallyConstantCentral_expWave :
    ¬ (unitsBundle ℝ).IsLocallyConstantCentral (mulGauge expWave contMDiff_expWave) := by
  have : PreconnectedSpace (unitsBundle ℝ).surface.carrier :=
    (FlatTorus.proj_surjective.pathConnectedSpace FlatTorus.continuous_proj :
      PathConnectedSpace (FlatTorus 2)).connectedSpace.toPreconnectedSpace
  have : Nonempty (unitsBundle ℝ).surface.carrier := ⟨FlatTorus.proj 0⟩
  intro h
  obtain ⟨c, -, hc⟩ := exists_eq_smul _ h
  have e : ∀ x, Real.exp (wave x) = (c : ℝ) := fun x => by
    have h2 : expWave x * 1 = (1 : ℝˣ) * c :=
      congrArg (fun p : (product ℝ).E => p.2) (hc ((x, 1) : (product ℝ).E))
    simpa using congrArg Units.val h2
  have h1 := Real.exp_injective ((e (FlatTorus.proj (EuclideanSpace.single 0 (1 / 4)))).trans
    (e (FlatTorus.proj 0)).symm)
  rw [wave_proj, wave_proj] at h1
  simp at h1
  rw [show 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
  exact one_ne_zero h1

/-- The gauge group is larger than the centre of the group: a function that is not constant acts
as a gauge transformation. -/
theorem exists_not_isLocallyConstantCentral :
    ∃ (P : SurfaceBundle 𝓘(ℝ, ℝ) ℝˣ) (φ : P.Gauge), ¬ P.IsLocallyConstantCentral φ :=
  ⟨unitsBundle ℝ, mulGauge expWave contMDiff_expWave, not_isLocallyConstantCentral_expWave⟩

/-- A constant fixes the product connection. -/
theorem isPullback_constGauge (c : Rˣ) :
    (unitsBundle R).IsPullback (constGauge c) (constConnection 0) (constConnection 0) := by
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) c 1 q.2).comp q
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, R)) q)
  show @id R (form (fun _ => 0) q v) =
    @id R (form (fun _ => 0) ((q.1, c * q.2) : (product R).E)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) ((𝓡 2).prod 𝓘(ℝ, R))
        (fun p : (product R).E => ((p.1, c * p.2) : (product R).E)) q v))
  rw [show (fun p : (product R).E => ((p.1, c * p.2) : (product R).E)) =
    fun p => (p.1, c * p.2 * 1) from funext fun p => Prod.ext rfl (mul_one _).symm]
  erw [((hasMFDerivAt_fst q).prodMk h1).mfderiv]
  let x : Plane × R := v
  show ((q.2⁻¹ : Rˣ) : R) * x.2 + ((q.2⁻¹ : Rˣ) : R) * (0 * (q.2 : R)) =
    (((c * q.2)⁻¹ : Rˣ) : R) * ((c : R) * (x.2 * ((1 : Rˣ) : R))) +
      (((c * q.2)⁻¹ : Rˣ) : R) * (0 * ((c * q.2 : Rˣ) : R))
  simp [mul_assoc]

/-- Multiplication by `2` is joined to the identity in the stabiliser and is not the identity. -/
theorem isStabiliserHomotopic_two :
    ∃ c : ℝˣ, (c : ℝ) = 2 ∧
      (unitsBundle ℝ).IsStabiliserHomotopic (constConnection 0) (constGauge c) := by
  let e : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp (t * Real.log 2)) (Real.exp_ne_zero _)
  have he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ e :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)).contMDiff
  refine ⟨e 1, by simp [e, Real.exp_log], fun t => constGauge (e t),
    (contMDiff_fst.comp contMDiff_snd).prodMk
      ((he.comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd)),
    fun t => isPullback_constGauge (e t), fun q => ?_, fun _ => rfl⟩
  show ((q.1, e 0 * q.2) : (product ℝ).E) = q
  rw [show e 0 = 1 from Units.ext (by simp [e]), one_mul]

/-- Multiplication by `-1` fixes the product connection and is not joined to the identity. -/
theorem not_isStabiliserHomotopic_neg_one :
    (unitsBundle ℝ).IsPullback (constGauge (-1)) (constConnection 0) (constConnection 0) ∧
      ¬ (unitsBundle ℝ).IsStabiliserHomotopic (constConnection 0) (constGauge (-1)) := by
  refine ⟨isPullback_constGauge _, ?_⟩
  rintro ⟨Φ, hs, -, h0, h1⟩
  let q : (product ℝ).E := (FlatTorus.proj 0, 1)
  let f : ℝ → ℝ := fun t => (((Φ t).toDiffeomorph q).2 : ℝ)
  have hf : Continuous f :=
    Units.continuous_val.comp (continuous_snd.comp
      (hs.continuous.comp (continuous_id.prodMk continuous_const)))
  have hf0 : f 0 = 1 := by simp [f, h0, q]
  have hf1 : f 1 = -1 := by
    have e : ((Φ 1).toDiffeomorph q).2 = (-1 : ℝˣ) * 1 :=
      congrArg (fun p : (product ℝ).E => p.2) (h1 q)
    simp [f, e]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [hf0, hf1]; norm_num)
  exact (((Φ t).toDiffeomorph q).2).ne_zero ht

/-- For every `c` the variation `d(sin 2π x) c`, conjugated along the fibres, is exact. -/
theorem isExactVariation_wavePotential (c : R) :
    (unitsBundle R).IsExactVariation (constConnection 0)
      (variation (wavePotential c) (fun _ => 0) (contMDiff_wavePotential c) contMDiff_const) := by
  refine ⟨fun q => ((q.2⁻¹ : Rˣ) : R) * (wave q.1 • c) * (q.2 : R), ?_, fun g q => ?_,
    fun q v => ?_⟩
  · have hΦ : ContDiff ℝ ∞ fun y : R × ℝ × R => y.1 * (y.2.1 • c) * y.2.2 :=
      (contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).smul contDiff_const)).mul
        (contDiff_snd.comp contDiff_snd)
    exact (contMDiff_iff_contDiff.2 hΦ).comp ((Units.contMDiff_val.comp contMDiff_snd.inv).prodMk_space
      ((contMDiff_wave.comp contMDiff_fst).prodMk_space (Units.contMDiff_val.comp contMDiff_snd)))
  · refine Eq.trans ?_ (LieGroup.adjoint_units_apply g⁻¹ _).symm
    show (((q.2 * g)⁻¹ : Rˣ) : R) * (wave q.1 • c) * ((q.2 * g : Rˣ) : R) = _
    simp only [mul_inv_rev, Units.val_mul, inv_inv]
    noncomm_ring
  · have hg : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) (fun p : (product R).E => (p.2 : R)) q
        (ContinuousLinearMap.snd ℝ Plane R) :=
      ((Units.hasMFDerivAt_val (𝕜 := ℝ) q.2).comp q (hasMFDerivAt_snd q)).congr_mfderiv (by rfl)
    have hi : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R)
        (fun p : (product R).E => ((p.2⁻¹ : Rˣ) : R)) q
        (-(ContinuousLinearMap.mulLeftRight ℝ R ((q.2⁻¹ : Rˣ) : R) ((q.2⁻¹ : Rˣ) : R)).comp
          (ContinuousLinearMap.snd ℝ Plane R)) := by
      refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) q.2).hasMFDerivAt.comp q hg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => (Ring.inverse_unit p.2).symm) |>.congr_mfderiv ?_
      rfl
    have hw : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) (fun p : (product R).E => wave p.1 • c) q
        ((wavePotential c q.1).comp (ContinuousLinearMap.fst ℝ Plane R)) :=
      (((ContinuousLinearMap.id ℝ ℝ).smulRight c).hasFDerivAt.hasMFDerivAt.comp q
        ((hasMFDerivAt_wave q.1).comp q (hasMFDerivAt_fst q))).congr_mfderiv (by rfl)
    have hξ := (hi.mul' hw).mul' hg
    let x : Plane × R := v
    have hd : @id R (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R)
        (fun p : (product R).E => ((p.2⁻¹ : Rˣ) : R) * (wave p.1 • c) * (p.2 : R)) q v) =
        ((q.2⁻¹ : Rˣ) : R) * (wave q.1 • c) * x.2 + (((q.2⁻¹ : Rˣ) : R) * wavePotential c q.1 x.1 +
          -(((q.2⁻¹ : Rˣ) : R) * x.2 * ((q.2⁻¹ : Rˣ) : R)) * (wave q.1 • c)) * (q.2 : R) :=
      congrArg (fun L => @id R (L v)) hξ.mfderiv
    refine (form_sub_apply _ _ q x).trans (Eq.trans ?_
      (congrArg₂ (fun a b : R => a + b) hd
        (Units.lie_eq_mul_sub_mul (𝕜 := ℝ) (R := R) _ _)).symm)
    show _ = _ + ((((q.2⁻¹ : Rˣ) : R) * x.2 + ((q.2⁻¹ : Rˣ) : R) * (0 * (q.2 : R))) *
        (((q.2⁻¹ : Rˣ) : R) * (wave q.1 • c) * (q.2 : R)) -
      (((q.2⁻¹ : Rˣ) : R) * (wave q.1 • c) * (q.2 : R)) *
        (((q.2⁻¹ : Rˣ) : R) * x.2 + ((q.2⁻¹ : Rˣ) : R) * (0 * (q.2 : R))))
    simp only [sub_zero, zero_mul, mul_zero, add_zero, zero_apply,
      mul_assoc, Units.mul_inv_cancel_left, add_mul, neg_mul, sub_mul]
    abel

/-- With quaternion values an exact variation takes values outside the centre. -/
theorem exists_isExactVariation_noncentral :
    ∃ (a : (unitsBundle ℍ[ℝ]).Variation) (q : (product ℍ[ℝ]).E) (v : Plane × ℍ[ℝ]),
      (unitsBundle ℍ[ℝ]).IsExactVariation (constConnection 0) a ∧
        (@id ℍ[ℝ] (a.1 q v)).imJ ≠ 0 := by
  refine ⟨_, (FlatTorus.proj 0, 1), (EuclideanSpace.single 0 1, 0),
    isExactVariation_wavePotential ⟨0, 0, 1, 0⟩, ?_⟩
  erw [form_sub_apply]
  simp [wavePotential, waveDeriv_proj]
  show ¬(((2 * Real.pi) * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])).imJ = 0
  simp [Real.pi_ne_zero]

/-- The restriction of an exact variation to the first coordinate circle has a periodic
primitive. -/
theorem exists_periodic_primitive {A B : FlatTorus 2 → Plane →L[ℝ] ℝ}
    {hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ A} {hB : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ B}
    (h : (unitsBundle ℝ).IsExactVariation (constConnection 0) (variation A B hA hB)) :
    ∃ f : ℝ → ℝ, f 1 = f 0 ∧ ∀ t, HasDerivAt f
      (A (FlatTorus.proj (t • EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) -
        B (FlatTorus.proj (t • EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1)) t := by
  obtain ⟨ξ, hξ, -, hd⟩ := h
  let s : ℝ → (product ℝ).E := fun t => (FlatTorus.proj (t • EuclideanSpace.single 0 1), 1)
  let f : ℝ → ℝ := fun t => @id ℝ (ξ (s t))
  refine ⟨f, ?_, fun t => ?_⟩
  · have : s 1 = s 0 := Prod.ext (FlatTorus.proj_eq_proj_iff.2 fun i => by
      fin_cases i
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp⟩) rfl
    exact congrArg (fun x => @id ℝ (ξ x)) this
  · have hl : HasFDerivAt (fun t : ℝ => t • (EuclideanSpace.single 0 1 : Plane))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1 : Plane)) t :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1 : Plane)).hasFDerivAt
    have hπ : HasMFDerivAt (𝓡 2) (𝓡 2) FlatTorus.proj
        (t • (EuclideanSpace.single 0 1 : Plane)) (ContinuousLinearMap.id ℝ Plane) :=
      ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).hasMFDerivAt.congr_mfderiv
        (FlatTorus.mfderiv_proj _)
    have hc := ((hξ.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      ((hπ.comp t hl.hasMFDerivAt).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝˣ) t)))
    have h1 := hd (s t) ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)
    let M : Plane × ℝ →L[ℝ] ℝ := mfderiv (unitsBundle ℝ).IQ 𝓘(ℝ, ℝ)
      (fun q => @id ℝ (ξ q)) (s t)
    let l : ℝ →L[ℝ] Plane × ℝ :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1 : Plane)).prod 0
    have h2 : HasFDerivAt f (M.comp l) t := hasMFDerivAt_iff_hasFDerivAt.1 (hc.congr_mfderiv rfl)
    refine h2.hasDerivAt.congr_deriv ?_
    erw [Units.lie_real_eq_zero, add_zero] at h1
    have h3 : @id ℝ ((variation A B hA hB).1 (s t) ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)) =
        A (FlatTorus.proj (t • EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) -
          B (FlatTorus.proj (t • EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) := by
      erw [form_sub_apply]
      simp [s]
    refine Eq.trans ?_ ((congrArg (@id ℝ) h1).symm.trans h3)
    show M (l 1) = M ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)
    simp [l]

/-- The variation `dx` is not exact: it has no periodic primitive. -/
theorem not_isExactVariation_coordinate :
    ¬ (unitsBundle ℝ).IsExactVariation (constConnection 0)
      (variation (fun _ => coordinate 1) (fun _ => 0) contMDiff_const contMDiff_const) := by
  intro h
  obtain ⟨f, hp, hf⟩ := exists_periodic_primitive h
  have hc := is_const_of_deriv_eq_zero (f := fun t => f t - t)
    (fun t => ((hf t).sub (hasDerivAt_id t)).differentiableAt)
    (fun t => by simpa using ((hf t).fun_sub (hasDerivAt_id' t)).deriv) 1 0
  simp [hp] at hc

/-- The variation `(1 - cos 2π x) dx` vanishes along the circle `x = 0` and is not exact: its
integral over the circles that cross that one is `1`. -/
theorem not_isExactVariation_one_sub_cos :
    ¬ (unitsBundle ℝ).IsExactVariation (constConnection 0)
      (variation (fun _ => coordinate 1) (wavePotential (2 * Real.pi)⁻¹) contMDiff_const
        (contMDiff_wavePotential _)) := by
  intro h
  obtain ⟨f, hp, hf⟩ := exists_periodic_primitive h
  have hs : ∀ t : ℝ, HasDerivAt (fun t => Real.sin (2 * Real.pi * t) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * t)) t := fun t => by
    refine ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).div_const (2 * Real.pi)).congr_deriv ?_
    field_simp
  have hg : ∀ t, HasDerivAt (fun t => f t + Real.sin (2 * Real.pi * t) / (2 * Real.pi) - t) 0 t :=
    fun t => (((hf t).fun_add (hs t)).fun_sub (hasDerivAt_id' t)).congr_deriv (by
      simp [wavePotential, waveDeriv_proj]
      field_simp
      ring)
  have hc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
  simp [hp] at hc

end Units

section Potentials

open ChernSimons.UnitsTorus
open Manifold (FlatTorus)
open scoped Quaternion

attribute [local instance] PrincipalBundle.rightMulAction

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The connections on `T² × Rˣ` are the smooth one-forms of the torus with values in `R`. -/
theorem existsUnique_potential (A : (unitsBundle R).Connection) :
    ∃! L : FlatTorus 2 → Plane →L[ℝ] R,
      ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ L ∧ A.1 = form L :=
  existsUnique_form A.2

/-- The gauge transformations of `T² × Rˣ` are left multiplications by smooth maps from the torus
to `Rˣ`. -/
theorem gauge_eq_leftMul (φ : (unitsBundle R).Gauge) :
    ∃! h : FlatTorus 2 → Rˣ, ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ h ∧
      ∀ q : (product R).E, φ.toDiffeomorph q = (q.1, h q.1 * q.2) :=
  existsUnique_leftFactor φ

/-- The transformation law: `h` pulls the potential `A` back to `h⁻¹ A h + h⁻¹ dh` and to no
other. -/
theorem isPullback_potential_iff {h : FlatTorus 2 → Rˣ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ h) {A B : FlatTorus 2 → Plane →L[ℝ] R}
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A)
    (hB : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ B) :
    (unitsBundle R).IsPullback (mulGauge h hh) (potential B hB) (potential A hA) ↔
      ∀ x v, B x v = (((h x)⁻¹ : Rˣ) : R) * A x v * (h x : R) +
        (((h x)⁻¹ : Rˣ) : R) * @id R (mfderiv (𝓡 2) 𝓘(ℝ, R) (fun y => (h y : R)) x v) := by
  let C : FlatTorus 2 → Plane →L[ℝ] R := fun x =>
    (ContinuousLinearMap.mulLeftRight ℝ R (((h x)⁻¹ : Rˣ) : R) (h x : R)).comp (A x) +
      (ContinuousLinearMap.mul ℝ R (((h x)⁻¹ : Rˣ) : R)).comp
        (show Plane →L[ℝ] R from mfderiv (𝓡 2) 𝓘(ℝ, R) (fun y => (h y : R)) x)
  refine ⟨fun e x v => ?_, fun e => funext fun q => (form_comp_mfderiv_leftMul hh e q).symm⟩
  have hBC : B = C := form_injective (funext fun q =>
    (congrFun e q).trans (form_comp_mfderiv_leftMul hh (B := C) (fun _ _ => rfl) q))
  rw [hBC]
  rfl

/-- Every gauge transformation pulls every connection back to a connection. -/
theorem exists_pullback (φ : (unitsBundle R).Gauge) (A : (unitsBundle R).Connection) :
    ∃ A' : (unitsBundle R).Connection, (unitsBundle R).IsPullback φ A' A :=
  SurfaceBundle.exists_isPullback φ A

/-- The stabiliser of the product connection of the units of `ℝ` is the group of the constants. -/
theorem isPullback_zero_iff_central (φ : (unitsBundle ℝ).Gauge) :
    (unitsBundle ℝ).IsPullback φ (constConnection 0) (constConnection 0) ↔
      (unitsBundle ℝ).IsLocallyConstantCentral φ :=
  UnitsGauge.isPullback_zero_iff φ

/-- For the units of `ℝ` the locally constant central gauge transformations fix every connection,
as every connection is equivariant. -/
theorem isPullback_of_central (φ : (unitsBundle ℝ).Gauge)
    (hφ : (unitsBundle ℝ).IsLocallyConstantCentral φ) (A : (unitsBundle ℝ).Connection) :
    (unitsBundle ℝ).IsPullback φ A A :=
  UnitsGauge.eq_of_isPullback_central hφ A

/-- A smooth form that is the identity on vertical vectors need not be a connection: it must be
equivariant too. -/
theorem exists_form_vertical_not_connection :
    ∃ (P : SurfaceBundle 𝓘(ℝ, ℝ) ℝˣ)
      (Θ : ∀ q : P.bundle.E, TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ),
      ContMDiff P.IQ.tangent 𝓘(ℝ, ℝ) ∞
          (fun v : TangentBundle P.IQ P.bundle.E => @id ℝ (Θ v.1 v.2)) ∧
        (∀ q ξ, Θ q (mfderiv 𝓘(ℝ, ℝ) P.IQ (fun a : ℝˣ => op a • q) 1 ξ) = ξ) ∧
        ∀ A : P.Connection, A.1 ≠ Θ := by
  obtain ⟨Θ, hs, hv, hne⟩ := exists_vertical_not_isConnection
  exact ⟨unitsBundle ℝ, Θ, hs, hv, fun A h => hne (h ▸ A.2)⟩

/-- The translations of the torus lift to equivariant diffeomorphisms that are no gauge
transformations. -/
theorem not_exists_gauge_translate {a : FlatTorus 2} (ha : a ≠ 0) :
    ¬ ∃ φ : (unitsBundle R).Gauge, ∀ q : (product R).E, φ.toDiffeomorph q = (a + q.1, q.2) := by
  rintro ⟨φ, hφ⟩
  have h := φ.proj_apply ((0, 1) : (product R).E)
  rw [hφ] at h
  exact ha ((add_zero a).symm.trans h)

/-- The potential `(s i + s² j) dy` with `s = sin 2π x` and values in the quaternions. -/
abbrev twistedPotential (x : FlatTorus 2) : Plane →L[ℝ] ℍ[ℝ] :=
  (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight
    (wave x • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + wave x ^ 2 • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]))

/-- The twisted potential is smooth. -/
theorem contMDiff_twistedPotential :
    ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℍ[ℝ]) ∞ twistedPotential :=
  ((ContinuousLinearMap.smulRightL ℝ Plane ℍ[ℝ])
    (EuclideanSpace.proj (1 : Fin 2))).contMDiff.comp
      ((contMDiff_wave.smul contMDiff_const).add ((contMDiff_wave.pow 2).smul contMDiff_const))

/-- A gauge transformation that fixes the twisted potential is a real multiple at the origin. -/
theorem leftFactor_real_of_isPullback_twisted {h : FlatTorus 2 → ℍ[ℝ]ˣ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (e : (unitsBundle ℍ[ℝ]).IsPullback (mulGauge h hh)
      (potential twistedPotential contMDiff_twistedPotential)
      (potential twistedPotential contMDiff_twistedPotential)) :
    (h (FlatTorus.proj 0) : ℍ[ℝ]) = ((h (FlatTorus.proj 0) : ℍ[ℝ]).re : ℍ[ℝ]) := by
  let F : Plane → ℍ[ℝ] := fun z => (h (FlatTorus.proj z) : ℍ[ℝ])
  have hF : ContDiff ℝ ∞ F :=
    ((Units.contMDiff_val.comp hh).comp (FlatTorus.contMDiff_proj ∞)).contDiff
  have hL : ∀ z v, @id ℍ[ℝ] (mfderiv (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) (fun y => (h y : ℍ[ℝ]))
      (FlatTorus.proj z) v) = fderiv ℝ F z v := by
    intro z v
    have hc := mfderiv_comp z
      ((Units.contMDiff_val.comp hh).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) (fun y => (h y : ℍ[ℝ])) (FlatTorus.proj z))
      ((FlatTorus.contMDiff_proj (d := 2) 1 z).mdifferentiableAt one_ne_zero)
    rw [FlatTorus.mfderiv_proj] at hc
    rw [mfderiv_eq_fderiv] at hc
    exact congrArg (fun L => @id ℍ[ℝ] (L v)) ((ContinuousLinearMap.comp_id _).symm.trans hc.symm)
  have law : ∀ z v, (h (FlatTorus.proj z) : ℍ[ℝ]) * twistedPotential (FlatTorus.proj z) v =
      twistedPotential (FlatTorus.proj z) v * (h (FlatTorus.proj z) : ℍ[ℝ]) +
        fderiv ℝ F z v := by
    intro z v
    have e1 := (isPullback_potential_iff hh contMDiff_twistedPotential
      contMDiff_twistedPotential).1 e (FlatTorus.proj z) v
    conv_lhs => rw [e1.trans (congrArg (fun w : ℍ[ℝ] => _ + _ * w) (hL z v))]
    simp [mul_add, ← mul_assoc]
  have hP0 : ∀ x, twistedPotential x (EuclideanSpace.single 0 1) = 0 := fun x => by
    simp [twistedPotential]
    exact zero_smul ℝ _
  have hP1 : ∀ x, twistedPotential x (EuclideanSpace.single 1 1) =
      (⟨0, wave x, wave x ^ 2, 0⟩ : ℍ[ℝ]) := fun x => by
    simp [twistedPotential]
    exact one_smul ℝ _
  have h0 : ∀ z, fderiv ℝ F z (EuclideanSpace.single 0 1) = 0 := fun z => by
    have h1 := law z (EuclideanSpace.single 0 1)
    rw [hP0, mul_zero, zero_mul, zero_add] at h1
    exact h1.symm
  have hconst : ∀ z (s : ℝ), F (z + s • EuclideanSpace.single 0 1) = F z := by
    intro z s
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (z + t • EuclideanSpace.single 0 1)) 0 t :=
      fun t => by
        have := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ) : Plane)).const_add z))
        rw [one_smul, h0] at this
        exact this
    simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
  have hD : ∀ s : ℝ, fderiv ℝ F (s • EuclideanSpace.single 0 1) = fderiv ℝ F 0 := by
    intro s
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (0 : Plane))
      (s • EuclideanSpace.single 0 1)
    rw [funext fun z => hconst z s, zero_add] at h1
    exact h1.symm
  have key : ∀ s : ℝ, F 0 * twistedPotential (FlatTorus.proj (s • EuclideanSpace.single 0 1))
      (EuclideanSpace.single 1 1) =
      twistedPotential (FlatTorus.proj (s • EuclideanSpace.single 0 1))
        (EuclideanSpace.single 1 1) * F 0 + fderiv ℝ F 0 (EuclideanSpace.single 1 1) := by
    intro s
    have h1 := law (s • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    have hp : (h (FlatTorus.proj (s • EuclideanSpace.single 0 1)) : ℍ[ℝ]) = F 0 := by
      simpa [F] using hconst 0 s
    rwa [hp, hD] at h1
  have hw : wave (FlatTorus.proj ((1 / 4 : ℝ) • EuclideanSpace.single 0 1)) = 1 ∧
      wave (FlatTorus.proj ((-1 / 4 : ℝ) • EuclideanSpace.single 0 1)) = -1 := by
    refine ⟨?_, ?_⟩ <;> rw [wave_proj]
    · simp; rw [show 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two]
    · simp; rw [show 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two]
  have hcomm : ∀ (a : ℝ) (u D : ℍ[ℝ]),
      u.re = 0 → u.imI = a → u.imJ = a ^ 2 → u.imK = 0 → F 0 * u = u * F 0 + D →
      D.imI = -2 * a ^ 2 * (F 0).imK ∧ D.imJ = 2 * a * (F 0).imK ∧
        D.imK = 2 * (a ^ 2 * (F 0).imI - a * (F 0).imJ) := by
    intro a u D r1 r2 r3 r4 hu
    have e1 := congrArg (fun q : ℍ[ℝ] => q.imI) hu
    have e2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hu
    have e3 := congrArg (fun q : ℍ[ℝ] => q.imK) hu
    simp [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, r1, r2, r3, r4] at e1 e2 e3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hu : ∀ x, (twistedPotential x (EuclideanSpace.single 1 1)).re = 0 ∧
      (twistedPotential x (EuclideanSpace.single 1 1)).imI = wave x ∧
      (twistedPotential x (EuclideanSpace.single 1 1)).imJ = wave x ^ 2 ∧
      (twistedPotential x (EuclideanSpace.single 1 1)).imK = 0 := fun x => by
    rw [hP1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have k : ∀ s : ℝ, ∀ a, wave (FlatTorus.proj (s • EuclideanSpace.single 0 1)) = a → _ :=
    fun s a ha => hcomm a _ _ (hu _).1 ((hu _).2.1.trans ha)
      ((hu _).2.2.1.trans (by rw [ha])) (hu _).2.2.2 (key s)
  obtain ⟨d1, d2, d3⟩ := k 0 0 (by simp [wave_proj])
  obtain ⟨a1, a2, a3⟩ := k (1 / 4) 1 hw.1
  obtain ⟨-, -, b3⟩ := k (-1 / 4) (-1) hw.2
  norm_num at d1 d2 d3 a1 a2 a3 b3
  show F 0 = ((F 0).re : ℍ[ℝ])
  ext <;> simp <;> linarith

/-- Over the quaternions multiplication by `-1` fixes the connection of the twisted potential and
is joined to one through constants, but not through transformations that fix the connection. -/
theorem not_isStabiliserHomotopic_quaternion :
    (unitsBundle ℍ[ℝ]).IsPullback (constGauge (-1))
        (potential twistedPotential contMDiff_twistedPotential)
        (potential twistedPotential contMDiff_twistedPotential) ∧
      (∃ c : ℝ → ℍ[ℝ]ˣ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ c ∧ c 0 = 1 ∧ c 1 = -1) ∧
      ¬ (unitsBundle ℍ[ℝ]).IsStabiliserHomotopic
        (potential twistedPotential contMDiff_twistedPotential) (constGauge (-1)) := by
  refine ⟨(isPullback_potential_iff contMDiff_const contMDiff_twistedPotential
    contMDiff_twistedPotential).2 fun x v => by
      rw [mfderiv_const]
      show _ = _ + _ * (0 : ℍ[ℝ])
      simp, ?_, ?_⟩
  · let u : ℝ → ℍ[ℝ] := fun t =>
      Real.cos (Real.pi * t) • (1 : ℍ[ℝ]) + Real.sin (Real.pi * t) • ⟨0, 1, 0, 0⟩
    have hu : ∀ t, u t ≠ 0 := fun t h => by
      have e1 := congrArg (fun q : ℍ[ℝ] => q.re) h
      have e2 := congrArg (fun q : ℍ[ℝ] => q.imI) h
      replace e1 : Real.cos (Real.pi * t) * 1 + Real.sin (Real.pi * t) * 0 = 0 := e1
      replace e2 : Real.cos (Real.pi * t) * 0 + Real.sin (Real.pi * t) * 1 = 0 := e2
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    refine ⟨fun t => Units.mk0 (u t) (hu t),
      ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_,
      Units.ext (by simp [u]; exact zero_smul ℝ _), Units.ext (by simp [u]; exact zero_smul ℝ _)⟩
    exact (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)).contMDiff
  rintro ⟨Φ, hs, hfix, h0, h1⟩
  let q : (product ℍ[ℝ]).E := (FlatTorus.proj 0, 1)
  let f : ℝ → ℍ[ℝ] := fun t => (((Φ t).toDiffeomorph q).2 : ℍ[ℝ])
  have hf : Continuous f :=
    Units.continuous_val.comp (continuous_snd.comp
      (hs.continuous.comp (continuous_id.prodMk continuous_const)))
  have hre : ∀ t, f t = ((f t).re : ℍ[ℝ]) := fun t => by
    obtain ⟨h, ⟨hh, hd⟩, -⟩ := gauge_eq_leftMul (Φ t)
    have hΦ : Φ t = mulGauge h hh := by
      have e : ∀ φ ψ : (unitsBundle ℍ[ℝ]).Gauge, φ.toDiffeomorph = ψ.toDiffeomorph → φ = ψ := by
        rintro ⟨⟩ ⟨⟩ rfl
        rfl
      exact e _ _ (Diffeomorph.ext hd)
    have h2 := leftFactor_real_of_isPullback_twisted hh (hΦ ▸ hfix t)
    have h3 : ((Φ t).toDiffeomorph q).2 = h (FlatTorus.proj 0) := by
      rw [hd]; exact mul_one _
    show (((Φ t).toDiffeomorph q).2 : ℍ[ℝ]) = ((((Φ t).toDiffeomorph q).2 : ℍ[ℝ]).re : ℍ[ℝ])
    rw [h3]
    exact h2
  have hf0 : (f 0).re = 1 := by simp [f, h0, q]
  have hf1 : (f 1).re = -1 := by
    have e : ((Φ 1).toDiffeomorph q).2 = (-1 : ℍ[ℝ]ˣ) * 1 :=
      congrArg (fun p : (product ℍ[ℝ]).E => p.2) (h1 q)
    simp [f, e]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
    (Quaternion.continuous_re.comp hf).continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((f 1).re) ((f 0).re) by rw [hf0, hf1]; norm_num)
  refine (((Φ t).toDiffeomorph q).2).ne_zero ?_
  show f t = 0
  rw [hre t, show (f t).re = 0 from ht]
  simp

end Potentials

section Circle

open ChernSimons.CircleTorus
open Manifold (FlatTorus)

attribute [local instance] torusAction

/-- The field of the flat circle connection on the torus: with its orientation the form
`-2 ∫ ⟨a ∧ b⟩` is `-2` at `dx` and `dy`. -/
theorem field_torus_value
    (y : Manifold.SmoothFundamentalCycle (torusBundle.field flatConnection).surface.orientation 2) :
    -(2 * Manifold.chainIntegral (𝓡 2) (CircleTorus.bracketForm (coordVariation 0) (coordVariation 1))
      y.chain) = -2 :=
  congrArg (-·) ((torusForm_eq_integral _ _ y).symm.trans torusForm_coordVariation)

/-- The connections `d θ + dx` and `d θ + dy` are different points of the affine space of
connections, and their variations are not zero. -/
theorem coordVariation_ne_zero : coordVariation 0 ≠ 0 ∧ coordVariation 1 ≠ 0 := by
  constructor <;> intro h <;> simpa [h] using torusForm_coordVariation

/-- The gauge group preserves the two-form `∫ ⟨a ∧ b⟩` on the translations of the connections. -/
theorem torusForm_gauge_invariant (φ : torusBundle.Gauge) {a b a' b' : torusBundle.Variation}
    {A B C A' B' C' : torusBundle.Connection} (hA : torusBundle.IsPullback φ A' A)
    (hB : torusBundle.IsPullback φ B' B) (hC : torusBundle.IsPullback φ C' C)
    (ha : B.1 = A.1 + a.1) (hb : C.1 = A.1 + b.1) (ha' : B'.1 = A'.1 + a'.1)
    (hb' : C'.1 = A'.1 + b'.1) : torusForm a' b' = torusForm a b := by
  have hcoeff : CircleTorus.bracketForm a' b' = CircleTorus.bracketForm a b := by
    funext x
    have e : ∀ {D D' : torusBundle.Connection} {d d' : torusBundle.Variation},
        torusBundle.IsPullback φ D' D → D.1 = A.1 + d.1 → D'.1 = A'.1 + d'.1 →
        ∀ v, CircleTorus.scalarForm d' x v = CircleTorus.scalarForm d x v :=
      fun hD hd hd' v => scalarForm_pullback φ hA hD hd hd' x v
    simp only [CircleTorus.bracketForm, bracketCoeff, e hB ha ha', e hC hb hb']
    rfl
  rw [torusForm_eq_integral a' b' squareCycle, torusForm_eq_integral a b squareCycle, hcoeff]

end Circle

section Sphere

open ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere

/-- The bundle of the trivial group over the oriented sphere. -/
@[reducible] def trivialSphere : SurfaceBundle (𝓡 0) Unit :=
  { surface := ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Manifold.sphereOrientation 2⟩
    EQ := EuclideanSpace ℝ (Fin 2)
    HQ := EuclideanSpace ℝ (Fin 2)
    IQ := 𝓡 2
    bundle := bundle _
    isSmooth := isSmooth _ (𝓡 2) }

/-- The field of a connection on the sphere is, outward normal first, the boundary of the ball,
and the field with the other orientation is not. -/
theorem field_boundary_ball (A : trivialSphere.Connection) :
    (trivialSphere.field A).surface.orientation.IsBoundary
        (Manifold.ClosedBall.sphereInclusion 2) (Manifold.ClosedBall.orientation 3) ∧
      ¬ (trivialSphere.field A).reverse.surface.orientation.IsBoundary
        (Manifold.ClosedBall.sphereInclusion 2) (Manifold.ClosedBall.orientation 3) :=
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  ⟨Manifold.ClosedBall.isBoundary_sphereInclusion 2,
    (Manifold.ClosedBall.isBoundary_sphereInclusion 2).not_neg⟩

end Sphere

/-- The zero form on the units of `ℝ` over the torus is no connection. -/
theorem exists_form_not_connection :
    ∃ P : SurfaceBundle 𝓘(ℝ, ℝ) ℝˣ, Nonempty P.Connection ∧
      ¬ P.bundle.IsConnection 𝓘(ℝ, ℝ) P.IQ P.isSmooth 0 :=
  ⟨UnitsGauge.torusUnits ℝ, ⟨UnitsGauge.zero ℝ⟩, UnitsGauge.not_isConnection_zero⟩

open UnitsTorus in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- The diffeomorphism `(x, g) ↦ (x, g⁻¹)` keeps the fibres and is no gauge transformation. -/
theorem not_exists_gauge_inversion :
    ¬ ∃ φ : (UnitsGauge.torusUnits ℝ).Gauge,
      ∀ q : (product ℝ).E, φ.toDiffeomorph q = (q.1, q.2⁻¹) :=
  UnitsGauge.not_exists_gauge_inv

section Lattice

open ThreeLattice

attribute [local instance] charts lieGroup intCharts isManifold_int slabAction

/-- Bundles need not be products: one over the torus has no continuous section, and the product
has one. -/
theorem exists_bundle_no_section :
    (∃ P : SurfaceBundle (𝓡 0) Lattice,
      ¬ ∃ s : P.surface.carrier → P.bundle.E, Continuous s ∧ ∀ x, P.bundle.proj (s x) = x) ∧
    ∃ P : SurfaceBundle 𝓘(ℝ, ℝ) ℝˣ,
      ∃ s : P.surface.carrier → P.bundle.E, Continuous s ∧ ∀ x, P.bundle.proj (s x) = x :=
  ⟨⟨slabBundle, not_exists_section_slab⟩,
    ⟨UnitsGauge.torusUnits ℝ, UnitsGauge.exists_section_product⟩⟩

end Lattice

section LatticeUnits

open SlabUnits

attribute [local instance] ThreeLattice.charts ThreeLattice.lieGroup ThreeLattice.intCharts
  ThreeLattice.isManifold_int totalAction

/-- The bundle of the lattice and the units of `ℝ` over the torus: planes times the units. -/
@[reducible] def slabUnits : SurfaceBundle groupModel StructureGroup where
  surface := ⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩
  EQ := (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0)) × ℝ
  HQ := ModelProd (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 0))) ℝ
  IQ := totalModel
  bundle := SlabUnits.bundle
  isSmooth := isSmooth_bundle

/-- The variation `dx` of this bundle is the derivative of a function on the total space, the
coordinate `x` of the planes.  The lattice moves that function, and the variation is not exact: a
primitive must be equivariant. -/
theorem not_isExactVariation_slabUnits :
    ¬ slabUnits.IsExactVariation ⟨form fun _ => 0, isConnection_form contMDiff_const⟩
      ⟨(form fun _ => SlabUnits.potential) - form fun _ => 0, form_sub_mem_direction⟩ := by
  rintro ⟨ξ, hξ, hg, hd⟩
  refine not_exists_invariant_primitive ⟨ξ, hξ, fun g p => (hg g p).trans (adjoint_apply _ _),
    fun p v => ((hd p v).trans ?_).symm⟩
  rw [SlabUnits.lie_eq_zero]
  exact add_zero _

end LatticeUnits

section UnitQuaternions

open Manifold (FlatTorus)
open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  PrincipalBundle.rightMulAction

/-- The unit quaternions, a compact, connected and simply connected group that does not commute,
have a bundle over the torus with a connection. -/
theorem exists_bundle_unitQuaternions :
    CompactSpace (sphere (0 : ℍ[ℝ]) 1) ∧ ConnectedSpace (sphere (0 : ℍ[ℝ]) 1) ∧
      SimplyConnectedSpace (sphere (0 : ℍ[ℝ]) 1) ∧
      ∃ (_ : LieGroup (𝓡 3) ∞ (sphere (0 : ℍ[ℝ]) 1))
        (P : SurfaceBundle (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)),
        P.surface = ⟨FlatTorus 2, FlatTorus.orientation 2⟩ ∧ Nonempty P.Connection := by
  have hG : LieGroup (𝓡 3) ∞ (sphere (0 : ℍ[ℝ]) 1) :=
    Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)
  refine ⟨inferInstance, Quaternion.connectedSpace_sphere,
    Quaternion.simplyConnectedSpace_sphere, hG, ?_⟩
  let Q : PrincipalBundle.{0} (sphere (0 : ℍ[ℝ]) 1) (FlatTorus 2) :=
    { E := FlatTorus 2 × sphere (0 : ℍ[ℝ]) 1
      mulAction := PrincipalBundle.rightMulAction (FlatTorus 2) _
      continuousSMul := @ContinuousSMul.mk _ _
        (PrincipalBundle.rightMulAction (FlatTorus 2) (sphere (0 : ℍ[ℝ]) 1)).toSMul _ _
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst)))
      proj := Prod.fst
      proj_smul := fun _ _ => rfl
      exists_trivialization := fun _ =>
        ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl _).toOpenPartialHomeomorph
           baseSet := univ
           open_baseSet := isOpen_univ
           source_eq := by simp
           target_eq := by simp
           proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }
  have hQ : Q.IsSmooth (𝓡 2) (𝓡 3) ((𝓡 2).prod (𝓡 3)) :=
    ⟨contMDiff_fst, fun _ =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl _).toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl,
        contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn⟩,
      (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩
  exact ⟨{ surface := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
           EQ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)
           HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))
           IQ := (𝓡 2).prod (𝓡 3)
           bundle := Q
           isSmooth := hQ }, rfl,
    ⟨⟨_, PrincipalBundle.isConnection_trivializationForm hQ
      (τ := fun q : Q.E => q.2) contMDiff_snd fun _ _ => rfl⟩⟩⟩

end UnitQuaternions

open ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere

/-- The bundle of the trivial group on the sphere: an example. -/
theorem exists_bundle_sphere :
    ∃ P : SurfaceBundle (𝓡 0) Unit, P.surface = FieldSanity.sphere ∧ Nonempty P.Connection :=
  ⟨bundleOf (surfaceField FieldSanity.sphere), rfl,
    ⟨⟨(surfaceField FieldSanity.sphere).connection,
      (surfaceField FieldSanity.sphere).isConnection⟩⟩⟩

/-- The surface may be empty, or have two components. -/
theorem exists_bundle_not_connected :
    (∃ P : SurfaceBundle (𝓡 0) Unit, IsEmpty P.surface.carrier) ∧
      ∃ P : SurfaceBundle (𝓡 0) Unit,
        Nonempty P.surface.carrier ∧ ¬ PreconnectedSpace P.surface.carrier :=
  ⟨⟨bundleOf emptySurfaceField, inferInstanceAs (IsEmpty emptySurfaceField.surface.carrier)⟩,
    bundleOf (surfaceField (FieldSanity.sphere.sum FieldSanity.sphere)),
    ⟨Sum.inl (Classical.arbitrary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))⟩, fun h => by
      have : PreconnectedSpace (FieldSanity.sphere.carrier ⊕ FieldSanity.sphere.carrier) := h
      rcases isClopen_iff.1 (⟨isClosed_range_inl, isOpen_range_inl⟩ :
        IsClopen (range (Sum.inl : FieldSanity.sphere.carrier →
          FieldSanity.sphere.carrier ⊕ FieldSanity.sphere.carrier))) with he | hu
      · exact (range_nonempty _).ne_empty he
      · obtain ⟨x, hx⟩ := hu.symm.le (mem_univ
          (Sum.inr (Classical.arbitrary FieldSanity.sphere.carrier)))
        exact Sum.inl_ne_inr hx⟩

/-- For the trivial group every variation is exact. -/
theorem isExactVariation_trivialGroup (P : SurfaceBundle (𝓡 0) Unit) (A : P.Connection)
    (a : P.Variation) : P.IsExactVariation A a := by
  obtain ⟨ξ, hs, he, hd⟩ := isExactVariation_zero P A
  exact ⟨ξ, hs, he, fun q w => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

attribute [local instance] PrincipalBundle.rightMulAction in
open Manifold (FlatTorus) in
/-- Over two tori a gauge transformation with a central element for each component is in `Z`, and
it may fix one component and move the other: `1` on the first and `-1` on the second, on the
product with the units of `ℝ`.  So `Z` is larger than the centre of the group. -/
theorem exists_central_two_values :
    ∃ (P : SurfaceBundle 𝓘(ℝ, ℝ) ℝˣ) (φ : P.Gauge) (q q' : P.bundle.E),
      P.IsLocallyConstantCentral φ ∧ φ.toDiffeomorph q = q ∧ φ.toDiffeomorph q' ≠ q' := by
  let T : BordismB.ClosedOrientedManifold 2 := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
  let P : SurfaceBundle 𝓘(ℝ, ℝ) ℝˣ :=
    { surface := T.sum T
      EQ := EuclideanSpace ℝ (Fin 2) × ℝ
      HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ
      IQ := (𝓡 2).prod 𝓘(ℝ, ℝ)
      bundle := PrincipalBundle.productUnits (T.sum T).carrier ℝ
      isSmooth := PrincipalBundle.isSmooth_productUnits (M := (T.sum T).carrier) (R := ℝ) (𝓡 2) }
  let c : LocallyConstant (FlatTorus 2 ⊕ FlatTorus 2) ℝˣ :=
    ⟨Sum.elim (fun _ => 1) fun _ => -1, (IsLocallyConstant.iff_exists_open _).2 fun x => by
      rcases x with x | x
      · exact ⟨range Sum.inl, isOpen_range_inl, ⟨x, rfl⟩, fun _ ⟨y, hy⟩ => hy ▸ rfl⟩
      · exact ⟨range Sum.inr, isOpen_range_inr, ⟨x, rfl⟩, fun _ ⟨y, hy⟩ => hy ▸ rfl⟩⟩
  have hg : ContMDiff P.IQ 𝓘(ℝ, ℝ) ∞ fun p : P.bundle.E => c p.1 := fun p =>
    contMDiffAt_const.congr_of_eventuallyEq
      ((c.isLocallyConstant.eventually_eq p.1).comap Prod.fst |>.filter_mono
        (continuous_fst.tendsto p).le_comap)
  obtain ⟨φ, hφ⟩ := SurfaceBundle.exists_gauge_of_equivariantMap hg
    (fun h p => by rw [mul_comm h⁻¹, inv_mul_cancel_right]; rfl)
  refine ⟨P, φ, (Sum.inl (FlatTorus.proj 0), 1), (Sum.inr (FlatTorus.proj 0), 1),
    ⟨c, fun x => Subgroup.mem_center_iff.2 fun y => mul_comm _ _, hφ⟩, ?_, fun h => ?_⟩
  · rw [hφ]
    exact one_smul _ _
  · rw [hφ] at h
    have h2 : (1 : ℝˣ) * (-1) = 1 := congrArg Prod.snd h
    rw [one_mul] at h2
    exact absurd (congrArg Units.val h2) (by norm_num)

end

end ChernSimons.SurfaceBundleSanity
