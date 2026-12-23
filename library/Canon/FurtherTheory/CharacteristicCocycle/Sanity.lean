/-
Tests of characteristic differential cocycles.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Widening.CheckInvariantFormsPolarisation
import Canon.FurtherTheory.CharacteristicCocycle
import Canon.Geometry.Manifold.ChernSimons.Form.Sanity
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicHomotopy
import Canon.Lemmas.FurtherTheory.ChernSimons.FirstChernClass
import Canon.Lemmas.FurtherTheory.ChernSimons.SimplexVolume
import Canon.Lemmas.FurtherTheory.ChernSimons.SphereBase
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusTransgression
import Canon.Lemmas.FurtherTheory.ChernSimons.UnitQuaternionForms

/-!
# Tests of characteristic differential cocycles

The elements of `W(𝔤)` are the invariant polynomials, in twice their degree: for the unit
quaternions zero in degree two, and the multiples of the square of the norm in degree four.

In every degree:

* Every smooth classifying map, whatever connection it pulls back, has one cocycle.
* The triple is a cocycle: the coboundary of the cochain is the form less the integral cocycle, and
  the form is closed and smooth. The class of the integral cocycle is that of the bundle.
* A change of the universal cocycle by a coboundary, a homotopy of the classifying map and, over a
  manifold of dimension less than the degree, any change of the classifying map change the triple by
  a coboundary.
* For a map that pulls the universal connection back the cochain is the pullback of the universal
  one, and in odd degree both forms vanish.

The universal bundle has to classify up to the degree: universal data of a level need not have
universal cocycles of degree five.

In degree two, for the first Chern class of the circle, the value on a loop of the three-torus is
the holonomy of the connection. In degree four, for the square of the winding class, the integral
cocycle and the form have the value two on the twisted bundle over the four-torus, and a constant
map of the three-torus has against the connection of amplitude `c` the value `c² / (2π)`: the whole
of it is transgression, and for `c = √(π / 2)` it is a quarter, for universal data that exist.
-/

noncomputable section

namespace FurtherTheory.CharacteristicCocycleSanity

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff Real Quaternion
open ChernSimons.TrivialisedFields (product)

set_option maxSynthPendingDepth 3

attribute [local instance] PrincipalBundle.rightMulAction

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] in
/-- In odd degree the algebra of invariant polynomials is zero: it has one element. -/
theorem weylPolynomial_odd (k : ℕ) : Nonempty (Unique (WeylPolynomial I G (2 * k))) := by
  have h : ∀ n (p : WeylPolynomial I G n), ∀ h : n = 2 * k, h ▸ p = WeylPolynomial.odd k := by
    rintro _ (_ | k') h
    · omega
    · obtain rfl : k' = k := by omega
      rfl
  exact ⟨⟨⟨.odd k⟩, fun p => h _ p rfl⟩⟩

/-- In degree `2k + 2` its elements are the homogeneous polynomial functions of degree `k + 1` on
the Lie algebra that the adjoint action leaves unchanged. -/
theorem weylPolynomial_even {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
    (k : ℕ) :
    ∃ e : WeylPolynomial I G (2 * k + 1) ≃ {φ : GroupLieAlgebra I G → ℝ //
        (∃ p : MvPolynomial ι ℝ, p.IsHomogeneous (k + 1) ∧ ∀ x, φ x = p.eval (b.equivFun x)) ∧
        ∀ g x, φ (LieGroup.adjoint I G g x) = φ x},
      ∀ w x, (e (.even w)).1 x = w.1 fun _ => x := by
  let e := Equiv.ofBijective _ (WeylPolynomial.bijective_even (I := I) (G := G) k)
  refine ⟨(e.symm.trans (Equiv.ofInjective _ (LieGroup.invariantForms.diag_injective _))).trans
    (Equiv.setCongr (LieGroup.invariantForms.range_diag b _)), fun w x => ?_⟩
  show LieGroup.invariantForms.diag I G (k + 1) (e.symm (e w)) x = _
  rw [e.symm_apply_apply]
  rfl

section UnitQuaternions

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- The unit quaternions, a compact group that is not abelian, have no invariant linear function but
zero, nor any other invariant polynomial of odd degree `2k + 1`. -/
theorem weylPolynomial_unitQuaternion_odd (k : ℕ) : Nonempty
    (Unique (WeylPolynomial (𝓡 3) (Metric.sphere (0 : ℍ) 1) (2 * (2 * k) + 1))) := by
  refine ⟨⟨⟨.even 0⟩, fun p => ?_⟩⟩
  obtain ⟨w, rfl⟩ := (WeylPolynomial.bijective_even _).2 p
  exact congrArg _ (LieGroup.invariantForms.diag_injective _
    (funext fun x => UnitQuaternion.invariantForms_apply_eq_zero w x))

/-- Their invariant quadratic polynomials are the multiples of the square of the norm. -/
theorem weylPolynomial_unitQuaternion_two :
    ∃ q : LieGroup.invariantForms (𝓡 3) (Metric.sphere (0 : ℍ) 1) 2,
      (∀ x, q.1 (fun _ => x) =
        ‖mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ) 1 → ℍ) 1 x‖ ^ 2) ∧
      ∀ w : WeylPolynomial (𝓡 3) (Metric.sphere (0 : ℍ) 1) 3, ∃ c : ℝ, w = .even (c • q) := by
  refine ⟨UnitQuaternion.normForm, UnitQuaternion.normForm_apply, fun p => ?_⟩
  obtain ⟨w, rfl⟩ := (WeylPolynomial.bijective_even 1).2 p
  obtain ⟨c, hc⟩ := UnitQuaternion.exists_invariantForms_apply w
  exact ⟨c, congrArg _ (LieGroup.invariantForms.diag_injective _ (funext fun x =>
    (hc x).trans (congrArg (c * ·) (UnitQuaternion.normForm_apply x).symm)))⟩

end UnitQuaternions

variable [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  {D : ChernSimons.UniversalData I G ξ lam}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {hA : P.IsConnection I IP hP A} {n : ℕ}
  {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)} {u : UniversalCocycle D γ}

/-- Every smooth equivariant map to the universal bundle has one cocycle: no relation between the
map and the connection is asked, and the forms and cochains follow from the map. -/
theorem existsUnique_of_map {F : P.E → D.bundle.E} (hF : ContMDiff IP D.IP ∞ F)
    (hFg : ∀ (g : G) p, F (op g • p) = op g • F p) :
    ∃! x : CharacteristicCocycle D hA u, x.map = F := by
  obtain ⟨x, hx⟩ := CharacteristicCocycle.exists_of_map hA u hF hFg
  refine ⟨x, hx, fun y hy => ?_⟩
  replace hy := hy.trans hx.symm
  obtain ⟨F', _, _, f, hf, hfF, η, hη, Ω, hΩ, c, hc, k, hk⟩ := x
  obtain ⟨F'', _, _, f', hf', hfF', η', hη', Ω', hΩ', c', hc', k', hk'⟩ := y
  obtain rfl : F'' = F' := hy
  obtain rfl : f' = f := funext fun m => by
    obtain ⟨p, rfl⟩ := P.surjective_proj m
    rw [hfF, hfF']
  obtain rfl : η' = η :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP (hη'.trans hη.symm)
  obtain rfl : Ω' = Ω :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP (hΩ'.trans hΩ.symm)
  obtain rfl : c' = c := Subtype.ext (LinearMap.ext fun C => (hc' C).trans (hc C).symm)
  obtain rfl : k' = k := AddMonoidHom.ext fun C => (hk' C).trans (hk C).symm
  rfl

/-- Over a manifold of dimension at most the degree of the class every connection has a cocycle
whose map pulls the universal connection back to it. -/
theorem exists_mem_connectionMaps [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X]
    (hdim : Module.finrank ℝ EX ≤ n + 1) :
    ∃ x : CharacteristicCocycle D hA u, x.map ∈ PrincipalBundle.connectionMaps D.connection A := by
  obtain ⟨F, hF⟩ := (u.classifies IX IP P hP A hA).1 hdim
  obtain ⟨x, hx⟩ := CharacteristicCocycle.exists_of_map hA u hF.1 hF.2.1
  exact ⟨x, hx ▸ hF⟩

/-- The triple is a differential cocycle: `δh = ω - c`. -/
theorem cochain_chainBoundary (x : CharacteristicCocycle D hA u)
    (C : SmoothSimplex IX X (n + 1) →₀ ℤ) :
    x.cochain (chainBoundary n C) = chainIntegral IX x.curvature C - (x.cocycle.1 C : ℝ) :=
  x.cochain_boundary C

/-- Its form is smooth and closed. -/
theorem isSmoothForm_curvature (x : CharacteristicCocycle D hA u) :
    IsSmoothForm IX x.curvature ∧ extDeriv IX x.curvature = 0 := by
  refine ⟨x.isSmoothForm_curvature, ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP ?_⟩
  rw [← extDeriv_pullback x.isSmoothForm_curvature hP.contMDiff_proj, x.pullback_curvature,
    u.polynomial.extDeriv_curvatureForm hA, pullback_zero]

/-- The equation `dη = w(Ω) - f^*w(Ω_univ)`, integrated over chains. -/
theorem transgression_chainBoundary (x : CharacteristicCocycle D hA u)
    (C : SmoothSimplex IX X (n + 1) →₀ ℤ) :
    chainIntegral IX x.transgression (chainBoundary n C) = chainIntegral IX x.curvature C -
      chainIntegral D.IB u.curvature (pushChain x.contMDiff_base (n + 1) C) := by
  have h := x.cochain_eq (chainBoundary n C)
  rw [x.cochain_boundary, ← chainBoundary_pushChain, u.cochain_boundary, ← x.cocycle_eq] at h
  linarith

/-- The class of the integral cocycle is that of the bundle, the class `γ` under any continuous
classifying map. -/
theorem cocycle_class [NormalSpace X] [ParacompactSpace X] (x : CharacteristicCocycle D hA u)
    {g : C(X, BG)}
    (hg : letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ P.proj g)
    {α : AlgebraicTopology.singularCocyclesB ℤ BG ℤ (n + 1)}
    (hα : (Submodule.Quotient.mk α : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)) = γ) :
    x.cocycle.1 - pulledCochain IX g α.1 ∈ smoothCoboundaries IX X n :=
  x.cocycle_sub_pulledCochain_mem hg hα

/-- Without boundary the transgression form is smooth. -/
theorem isSmoothForm_transgression [FiniteDimensional ℝ EX] [IX.Boundaryless]
    (x : CharacteristicCocycle D hA u) : IsSmoothForm IX x.transgression :=
  u.polynomial.isSmoothForm_transgression
    (PrincipalBundle.isConnection_comp_mfderiv hP x.contMDiff_map x.map_smul D.isConnection) hA
    x.pullback_transgression

/-- For a map that pulls the universal connection back to `A` the transgression vanishes, so the
cochain is the pullback of the universal one. -/
theorem cochain_of_connectionMap (x : CharacteristicCocycle D hA u)
    (hx : x.map ∈ PrincipalBundle.connectionMaps D.connection A) (C : SmoothSimplex IX X n →₀ ℤ) :
    x.cochain C = u.cochain (pushChain x.contMDiff_base n C) := by
  have h := x.pullback_transgression
  rw [funext hx.2.2, u.polynomial.transgressionForm_self hA] at h
  rw [x.cochain_eq, ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP
    (h.trans (pullback_zero _).symm), chainIntegral_zero, add_zero]

/-- In odd degree both forms vanish, and the triple is the pullback of the universal one. -/
theorem forms_eq_zero {k : ℕ} {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (2 * k + 1)}
    {u : UniversalCocycle D γ} (x : CharacteristicCocycle D hA u) :
    x.transgression = 0 ∧ x.curvature = 0 ∧
      ∀ C, x.cochain C = u.cochain (pushChain x.contMDiff_base (2 * k) C) := by
  obtain ⟨hw⟩ := weylPolynomial_odd (I := I) (G := G) k
  have hu : u.polynomial = .odd k := hw.instSubsingleton.elim _ _
  have h := x.pullback_transgression
  have h' := x.pullback_curvature
  rw [hu] at h h'
  have hη : x.transgression = 0 :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP (h.trans (pullback_zero _).symm)
  refine ⟨hη, ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP
    (h'.trans (pullback_zero _).symm), fun C => ?_⟩
  rw [x.cochain_eq, hη, chainIntegral_zero, add_zero]

variable {m : ℕ} {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (m + 2)}
  {u v : UniversalCocycle D (n := m + 1) γ}

/-- The universal cocycle `v` is `u` plus the coboundary `(δe, -e - δk, 0)` of a triple
`(e, k, 0)`. -/
def AreCohomologous (u v : UniversalCocycle D (n := m + 1) γ) : Prop :=
  v.polynomial = u.polynomial ∧
  ∃ (e : (SmoothSimplex D.IB D.B (m + 1) →₀ ℤ) →ₗ[ℤ] ℤ) (k : (SmoothSimplex D.IB D.B m →₀ ℤ) →+ ℝ),
    (∀ C, v.cocycle.1 C = u.cocycle.1 C + e (chainBoundary (m + 1) C)) ∧
    ∀ C, v.cochain C = u.cochain C - e C - k (chainBoundary m C)

/-- The characteristic cocycle `y` is `x` plus the coboundary `(δe, -e - δk, 0)` of a triple
`(e, k, 0)`: they have one class. -/
def SameClass (x : CharacteristicCocycle D hA u) (y : CharacteristicCocycle D hA v) : Prop :=
  ∃ (e : (SmoothSimplex IX X (m + 1) →₀ ℤ) →ₗ[ℤ] ℤ) (k : (SmoothSimplex IX X m →₀ ℤ) →+ ℝ),
    y.curvature = x.curvature ∧
    (∀ C, y.cocycle.1 C = x.cocycle.1 C + e (chainBoundary (m + 1) C)) ∧
    ∀ C, y.cochain C = x.cochain C - e C - k (chainBoundary m C)

/-- A smooth homotopy from the classifying map of `x` to that of `y`. -/
def AreHomotopic (x y : CharacteristicCocycle D hA u) : Prop :=
  ∃ K : ℝ × P.E → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K ∧
    (∀ (g : G) t p, K (t, op g • p) = op g • K (t, p)) ∧ (∀ p, K (0, p) = x.map p) ∧
    ∀ p, K (1, p) = y.map p

/-- A change of the universal cocycle by a coboundary changes the cocycle of a map by one. -/
theorem sameClass_of_areCohomologous (h : AreCohomologous u v) (x : CharacteristicCocycle D hA u)
    (y : CharacteristicCocycle D hA v) (hxy : y.map = x.map) : SameClass x y := by
  obtain ⟨hw, e, k, hc, hh⟩ := h
  have hb : ∀ p, y.base p = x.base p := fun p => by
    obtain ⟨p, rfl⟩ := P.surjective_proj p
    rw [y.base_proj, x.base_proj, hxy]
  have hη : y.transgression = x.transgression :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP (by
      rw [y.pullback_transgression, x.pullback_transgression, hw, hxy])
  refine ⟨e ∘ₗ pushChain x.contMDiff_base (m + 1),
    k.comp (pushChain x.contMDiff_base m).toAddMonoidHom,
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP (by
      rw [y.pullback_curvature, x.pullback_curvature, hw]), fun C => ?_, fun C => ?_⟩
  · rw [y.cocycle_eq, x.cocycle_eq, pushChain_congr _ x.contMDiff_base hb, hc,
      chainBoundary_pushChain]
    rfl
  · rw [y.cochain_eq, x.cochain_eq, pushChain_congr _ x.contMDiff_base hb, hh,
      chainBoundary_pushChain, hη]
    show _ = _ - (e (pushChain x.contMDiff_base (m + 1) C) : ℝ) -
      k (pushChain x.contMDiff_base m (chainBoundary m C))
    ring

/-- So does a smooth homotopy of the classifying map. -/
theorem sameClass_of_areHomotopic {x y : CharacteristicCocycle D hA u} (h : AreHomotopic x y) :
    SameClass x y :=
  let ⟨_, hK, hKg, h₀, h₁⟩ := h
  x.exists_eq_add_coboundary y hK hKg h₀ h₁

/-- Over a manifold of dimension less than the degree the class depends on the bundle and the
connection alone. -/
theorem sameClass_of_finrank_le [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X]
    (hdim : Module.finrank ℝ EX ≤ m + 1) (x y : CharacteristicCocycle D hA u) : SameClass x y :=
  x.exists_eq_add_coboundary_of_finrank_le y hdim

/-- In such dimensions the values on cycles are, modulo the integers, those of any map that pulls
the universal connection back. -/
theorem cochain_eq_of_classifyingMap [FiniteDimensional ℝ EX] [T2Space X]
    [SecondCountableTopology X] (hdim : Module.finrank ℝ EX ≤ m + 1)
    (x : CharacteristicCocycle D hA u) (F : PrincipalBundle.connectionMaps D.connection A)
    {f : X → D.B} (hf : ContMDiff IX D.IB ∞ f) (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F.1 p))
    {z : SmoothSimplex IX X (m + 1) →₀ ℤ} (hz : chainBoundary m z = 0) :
    (x.cochain z : AddCircle (1 : ℝ)) =
      (u.cochain (pushChain hf (m + 1) z) : AddCircle (1 : ℝ)) := by
  obtain ⟨y, hy⟩ := CharacteristicCocycle.exists_of_map hA u F.2.1 F.2.2.1
  obtain ⟨e, k, -, -, h⟩ := sameClass_of_finrank_le hdim y x
  rw [h, hz, map_zero, sub_zero, AddCircle.coe_sub,
    (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (e z : ℝ))).2 ⟨_, zsmul_one _⟩, sub_zero,
    cochain_of_connectionMap y (hy ▸ F.2), pushChain_congr y.contMDiff_base hf fun b => ?_]
  obtain ⟨p, rfl⟩ := P.surjective_proj b
  rw [y.base_proj, hfF, hy]

end General

open ChernSimons.TrivialGroup in
attribute [local instance] charts lieGroup in
/-- **A base that does not classify.** Universal data of a level classify up to dimension four, and
for the trivial group the four-sphere is such a base. The identity and a constant map of the sphere
are not homotopic, so it has no universal cocycle in degree five. -/
theorem exists_isEmpty_universalCocycle [MulAction Unit Unit] :
    ∃ D : ChernSimons.UniversalData (𝓡 0) Unit (id : Unit → Unit) 0,
      ∀ γ : AlgebraicTopology.singularCohomologyB ℤ Unit ℤ 5,
        IsEmpty (UniversalCocycle D (n := 4) γ) := by
  refine ⟨SphereBase.data, fun γ => ⟨fun u => ?_⟩⟩
  let p : SphereBase.FourSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hF : ∀ {F : SphereBase.FourSphere → SphereBase.FourSphere}, ContMDiff (𝓡 4) (𝓡 4) ∞ F →
      F ∈ PrincipalBundle.connectionMaps SphereBase.data.connection
        (Q := bundle SphereBase.FourSphere) (IQ := 𝓡 4) 0 := fun h =>
    ⟨h, fun _ _ => rfl, fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  obtain ⟨K, hK, h₀, h₁⟩ := (u.classifies (𝓡 4) (𝓡 4) (bundle SphereBase.FourSphere)
    (isSmooth _ (𝓡 4)) 0 (isConnection _ (𝓡 4))).2 (by simp [ChernSimons.HasDimensionAtMost])
      id (hF contMDiff_id) (fun _ => p) (hF contMDiff_const)
  exact SphereBase.not_exists_homotopy p ⟨K, hK.1.continuous, h₀, h₁⟩

variable {lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
  (D : ChernSimons.UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam)

/-- The loop of the three-torus in the first direction. -/
def torusLoop : SmoothSimplex (𝓡 3) (FlatTorus 3) 1 :=
  ⟨fun b => FlatTorus.proj (b.1 1 • EuclideanSpace.single 0 1), Set.univ,
    fun b => FlatTorus.proj (b 1 • EuclideanSpace.single 0 1), isOpen_univ, Set.subset_univ _,
    ((FlatTorus.contMDiff_proj ∞).comp
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).smul contDiff_const).contMDiff).contMDiffOn, fun _ => rfl⟩

/-- The loop is a cycle. -/
theorem chainBoundary_torusLoop : chainBoundary 0 (Finsupp.single torusLoop 1) = 0 := by
  have h : torusLoop.comap (0 : Fin 2).succAbove = torusLoop.comap (1 : Fin 2).succAbove := by
    refine Subtype.ext (funext fun b => ?_)
    have hb : b.1 0 = 1 := by simpa using b.2.2
    show FlatTorus.proj (FunOnFinite.linearMap ℝ ℝ (0 : Fin 2).succAbove b.1 1 •
        EuclideanSpace.single 0 1) =
      FlatTorus.proj (FunOnFinite.linearMap ℝ ℝ (1 : Fin 2).succAbove b.1 1 •
        EuclideanSpace.single 0 1)
    simp only [FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter, hb]
    simpa using FlatTorus.proj_add_single_one (0 : EuclideanSpace ℝ (Fin 3)) 0
  rw [chainBoundary_single, Fin.sum_univ_two, h]
  simp

/-- A form with a constant value `r` on the direction of the loop integrates over it to `r`. -/
theorem chainIntegral_torusLoop {η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {r : ℝ} (h : ∀ m, (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from η m)
      ![EuclideanSpace.single 0 1] = r) :
    chainIntegral (𝓡 3) η (Finsupp.single torusLoop 1) = r := by
  let L : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.proj 0).smulRight (EuclideanSpace.single 0 1)
  have hv : MeasureTheory.volume.real (affineSimplex 1) = 1 := by simp [volume_affineSimplex]
  rw [chainIntegral_single, Int.cast_one, one_mul, SmoothSimplex.integral]
  refine (MeasureTheory.setIntegral_congr_fun (g := fun _ => r)
    (AffineSimplex.isClosed 1).measurableSet fun y hy => ?_).trans
      ((MeasureTheory.setIntegral_const r).trans ((congrArg (· • r) hv).trans (one_smul ℝ r)))
  refine (torusLoop.integrand_eq η isOpen_univ (Set.subset_univ _) (f := FlatTorus.proj ∘ L)
    ((FlatTorus.contMDiff_proj ∞).comp L.contDiff.contMDiff).contMDiffOn (fun x hx => ?_)
      hy).trans ?_
  · rw [SmoothSimplex.affine, dif_pos hx]
    rfl
  refine (Manifold.pullback_apply _ _ _ _).trans ((congrArg (η _) (funext fun i => ?_)).trans
    (h (FlatTorus.proj (L y))))
  refine (mfderiv_comp_apply (g := FlatTorus.proj) y
    ((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero)
    L.differentiableAt.mdifferentiableAt _).trans ?_
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, L.fderiv, Subsingleton.elim i 0]
  show (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 • EuclideanSpace.single 0 1 = _
  simp

/-- Over a constant map the universal cochain is an integer on a simplex of dimension one. -/
theorem cochain_const {γ : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 2}
    (u : UniversalCocycle D (n := 1) γ) (b : D.B) (σ : SmoothSimplex (𝓡 3) (FlatTorus 3) 1) :
    (u.cochain (pushChain (f := fun _ : FlatTorus 3 => b) contMDiff_const 1 (Finsupp.single σ 1)) :
      AddCircle (1 : ℝ)) = 0 := by
  have h : chainBoundary 1 (Finsupp.single (SmoothSimplex.const D.IB D.B 2 b) 1) =
      pushChain (f := fun _ : FlatTorus 3 => b) contMDiff_const 1 (Finsupp.single σ 1) := by
    have e : ∀ i : Fin 3, (SmoothSimplex.const D.IB D.B 2 b).comap i.succAbove =
        σ.map (f := fun _ : FlatTorus 3 => b) contMDiff_const := fun i => Subtype.ext rfl
    rw [pushChain_single, chainBoundary_single]
    simp only [e, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  rw [← h, u.cochain_boundary, chainIntegral_single, SmoothSimplex.integral_const, mul_zero,
    zero_sub, ← Int.cast_neg]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨_, zsmul_one _⟩

/-- **The holonomy.** In degree two, for the first Chern class, the cocycle of the flat connection
`c dx₀` on the trivial circle bundle has the value `c / 2π` on the loop. -/
theorem exists_torusLoop (c : ℝ) :
    ∃ (u : UniversalCocycle D (n := 1) FirstChernClass.chernClass)
      (x : CharacteristicCocycle D (ChernSimons.CircleAction.isConnection_potentialConnection
        (P := fun _ => c • EuclideanSpace.proj 0) contMDiff_const) u),
      (x.cochain (Finsupp.single torusLoop 1) : AddCircle (1 : ℝ)) =
        ((c / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨u, hu⟩ := FirstChernClass.exists_universalCocycle D
  have hA := ChernSimons.CircleAction.isConnection_potentialConnection
    (P := fun _ => c • EuclideanSpace.proj 0) contMDiff_const
  obtain ⟨F₁, -⟩ := D.exists_connectionMap (𝓡 3)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 4 by simp) _ _ _ _ hA
  obtain ⟨A₀, hA₀, hs, ⟨F, hF⟩, hF₀⟩ := D.exists_trivial_connectionMap
    (ChernSimons.TrivialisedFields.isSmooth_product (𝓡 1) Circle (𝓡 3))
    (F₁ (ChernSimons.CircleAction.unitSection 0)) ChernSimons.CircleAction.contMDiff_unitSection
    fun _ => rfl
  obtain ⟨x, hxF⟩ := CharacteristicCocycle.exists_of_map hA u hF.1 hF.2.1
  have hxb (m : FlatTorus 3) :
      x.base m = D.bundle.proj (F₁ (ChernSimons.CircleAction.unitSection 0)) :=
    (x.base_proj (m, 1)).trans (hxF ▸ hF₀ (m, 1))
  refine ⟨u, x, ?_⟩
  rw [x.cochain_eq, AddCircle.coe_add, pushChain_congr _ contMDiff_const hxb,
    cochain_const, zero_add]
  refine congrArg _ (chainIntegral_torusLoop fun m => ?_)
  have h := x.pullback_transgression
  rw [hu, hxF, funext hF.2.2] at h
  let s := ChernSimons.CircleAction.unitSection
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hs' : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 1)) ∞ s :=
    ChernSimons.CircleAction.contMDiff_unitSection
  have h1 := ChernSimonsFormSanity.chernSimonsForm_one_eq_sub (𝒜 := ⊤) (𝓡 1)
    FirstChernClass.chernForm
    ⟨A₀, AffineSubspace.mem_top _ _ _⟩ ⟨_, AffineSubspace.mem_top _ _ _⟩ hA₀.contMDiff hA.contMDiff
    (s m) (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) s m e)
  have h2 : (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from x.transgression m) ![e] =
      pullback ((𝓡 3).prod (𝓡 1)) (𝓡 3) (product Circle (FlatTorus 3)).proj x.transgression (s m)
        ![mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) s m e] := by
    refine ((pullback_apply (product Circle (FlatTorus 3)).proj x.transgression (s m) _).trans
      (congrArg (x.transgression m) (funext fun i => ?_))).symm
    have h3 := mfderiv_comp_apply_of_eq (g := (product Circle (FlatTorus 3)).proj) (f := s) m
      mdifferentiableAt_fst (hs'.mdifferentiableAt (by simp)) rfl e
    rw [show (product Circle (FlatTorus 3)).proj ∘ s = id from rfl, mfderiv_id] at h3
    rw [Subsingleton.elim i 0]
    exact h3.symm
  refine h2.trans ((DFunLike.congr_fun (congrFun h (s m)) _).trans (h1.trans ?_))
  rw [FirstChernClass.chernForm_apply]
  have h4 := (congrArg₂ (· - ·) (ChernSimons.CircleAction.potentialConnection_section
    (fun _ => c • EuclideanSpace.proj 0) m e) (hs m e)).trans (sub_zero _)
  refine (congrArg (1 / (2 * π) * CircleLevel.levelCoord ·) h4).trans ?_
  rw [map_smul, CircleLevel.levelCoord_expVector]
  simp [e]
  ring

variable (hD : D.form = CircleLevel.levelForm)

include hD in
/-- On the three-torus a cocycle over a constant map has the value `c² / (2π)` on a fundamental
cycle, although the pulled back universal cochain is zero there. -/
theorem exists_constant_torus (c : ℝ) :
    ∃ (x : CharacteristicCocycle D (ChernSimons.CircleAction.isConnection_torusConnection c))
      (z : SmoothFundamentalCycle (FlatTorus.orientation 3) 3),
      (∀ p q, x.base p = x.base q) ∧
      (D.cochain (pushChain x.contMDiff_base 3 z.chain) : AddCircle (1 : ℝ)) = 0 ∧
      (x.cochain z.chain : AddCircle (1 : ℝ)) = ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨F, b, η, Ω, hF, hFg, hb, hη, hΩ, z, -, h0, hc⟩ :=
    Transgression.exists_constantMap_torus D hD c
  obtain ⟨x, hxF⟩ := CharacteristicCocycle.exists_of_map
    (ChernSimons.CircleAction.isConnection_torusConnection c) (.ofLevel D) hF hFg
  subst hxF
  have hxb (m : FlatTorus 3) : x.base m = b := (x.base_proj (m, 1)).trans (hb (m, 1)).symm
  refine ⟨x, z, fun p q => by rw [hxb, hxb], ?_, ?_⟩
  · rw [pushChain_congr _ contMDiff_const hxb 3 z.chain, h0]
  · rw [x.cochain_eq, AddCircle.coe_add, pushChain_congr _ contMDiff_const hxb 3 z.chain,
      show ((UniversalCocycle.ofLevel D).cochain _ : AddCircle (1 : ℝ)) = 0 from h0, zero_add, ← hc,
      ChernSimons.Universal.eq_of_pullback_proj_eq (I := 𝓡 1)
        (ChernSimons.TrivialisedFields.isSmooth_product (𝓡 1) Circle (𝓡 3))
        (hη.trans x.pullback_transgression.symm)]

/-- At the level of the square of the winding cocycle, for the amplitude `√(π / 2)`, the value is
a quarter: not zero as for the pullback alone, nor minus a quarter as for the opposite segment. -/
theorem exists_constant_torus_quarter (D : ChernSimons.UniversalData (𝓡 1) Circle
    (MilnorJoin.proj Circle)
    (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    ∃ (x : CharacteristicCocycle D
        (ChernSimons.CircleAction.isConnection_torusConnection (Real.sqrt (π / 2))))
      (z : SmoothFundamentalCycle (FlatTorus.orientation 3) 3),
      (∀ p q, x.base p = x.base q) ∧
      (x.cochain z.chain : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨x, z, hb, -, h⟩ := exists_constant_torus D (ChernSimons.CircleAction.form_eq_levelForm D)
    (Real.sqrt (π / 2))
  rw [Real.sq_sqrt (by positivity), show π / 2 / (2 * π) = (1 / 4 : ℝ) by field_simp; ring] at h
  exact ⟨x, z, hb, h⟩

/-- Such data exist, so the quarter is a value of an actual cocycle. -/
theorem exists_universalData_constant_torus_quarter :
    ∃ (D : ChernSimons.UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
        (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))
      (x : CharacteristicCocycle D
        (ChernSimons.CircleAction.isConnection_torusConnection (Real.sqrt (π / 2))))
      (z : SmoothFundamentalCycle (FlatTorus.orientation 3) 3),
      (∀ p q, x.base p = x.base q) ∧
      (x.cochain z.chain : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨D⟩ := ChernSimons.Universal.nonempty_universalData (𝓡 1)
    CircleLevel.isUniversalPrincipalBundle_circle
    (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))
  exact ⟨D, exists_constant_torus_quarter D⟩

open CircleLevel.TorusBundle in
/-- **The class.** On the bundle over the four-torus that the loop of the circle twists, the square
of the winding class has the value two: the integral cocycle and the form of every cocycle, of every
universal cocycle of the class, take it on the unit cube. -/
theorem cocycle_twistedTorus (D : ChernSimons.UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))
    (u : UniversalCocycle D (n := 3)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))
    (x : CharacteristicCocycle D circleLoop.isConnection u) :
    x.cocycle.1 cubeChain = 2 ∧ chainIntegral (𝓡 4) x.curvature cubeChain = 2 := by
  have hz : chainBoundary 3 cubeChain = 0 :=
    CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle (o := FlatTorus.orientation 4)
      (by rw [toSingularChain_cubeChain]; exact FlatTorus.isFundamentalCycle_cubeCycle 3)
  obtain ⟨g, hg⟩ : ∃ g : C(FlatTorus 4, MilnorJoin.Base Circle),
      letI : MulAction Circle circleLoop.bundle.E :=
        MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap Circle (MilnorJoin.proj Circle) circleLoop.bundle.proj
        g := by
    let _ : MulAction Circle circleLoop.bundle.E :=
      MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
    exact CircleLevel.isUniversalPrincipalBundle_circle.exists_isClassifyingMap
      circleLoop.bundle.isPrincipalBundle_inv
  obtain ⟨y, -⟩ := exists_mem_connectionMaps (hA := circleLoop.isConnection)
    (u := UniversalCocycle.ofLevel D) (by simp)
  have hy : y.curvature = squareForm :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := 𝓡 1) circleLoop.isSmooth
      (y.pullback_curvature.trans (Eq.trans (congrArg
        (LieGroup.invariantForms.chernWeilForm (𝓡 1) model · circleLoop.connection)
        (ChernSimons.CircleAction.form_eq_levelForm D)) pullback_squareForm.symm))
  have h2 : chainIntegral (𝓡 4) squareForm cubeChain = 2 := by
    rw [chainIntegral_cubeChain, volume_affineSimplex]
    norm_num [Nat.factorial]
  have hc {v : UniversalCocycle D (n := 3)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))}
      (y : CharacteristicCocycle D circleLoop.isConnection v) :
      y.cocycle.1 cubeChain = pulledCochain (𝓡 4) g
        (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj).1 cubeChain ∧
      chainIntegral (𝓡 4) y.curvature cubeChain = (y.cocycle.1 cubeChain : ℝ) := by
    obtain ⟨b, hb⟩ := cocycle_class y hg rfl
    have h := LinearMap.congr_fun hb cubeChain
    have h' := cochain_chainBoundary y cubeChain
    rw [LinearMap.lcomp_apply, hz, map_zero, LinearMap.sub_apply] at h
    rw [hz, map_zero] at h'
    exact ⟨sub_eq_zero.1 h.symm, sub_eq_zero.1 h'.symm⟩
  obtain ⟨hx₁, hx₂⟩ := hc x
  obtain ⟨hy₁, hy₂⟩ := hc y
  rw [hy, h2, hy₁, ← hx₁] at hy₂
  exact ⟨by exact_mod_cast hy₂.symm, hx₂.trans hy₂.symm⟩

end FurtherTheory.CharacteristicCocycleSanity

end
