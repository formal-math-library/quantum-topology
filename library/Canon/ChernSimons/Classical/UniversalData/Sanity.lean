/-
Tests of the universal data of classical Chern–Simons theory.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.ChernSimons.CircleAction.TorusValue
import Canon.Lemmas.ChernSimons.CircleLevel.TorusPeriod
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.CycleInvariance
import Canon.Lemmas.ChernSimons.FiniteLevel.Torus
import Canon.Lemmas.ChernSimons.LatticeGroup
import Canon.Lemmas.ChernSimons.PullbackClassifyingMap
import Canon.Lemmas.ChernSimons.TorusCylinder
import Canon.Lemmas.ChernSimons.TorusVolume
import Canon.Lemmas.ChernSimons.TrivialGroupData
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.ChernSimons.UnitsTorus
import Canon.Lemmas.Gauge.BundleMapInverse
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.CylinderValue
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.CharacteristicPair
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# Tests of universal data

A compact Lie group has universal data at every level. For the circle at the square of the first
Chern class their form is `1/(4π²)` on the unit velocity and the connection
`c (sin 2π x₀ dx₁ + cos 2π x₀ dx₂)` of the three-torus has the action `c² / 2π`; for
`(ℤ / 4)³` there is a bundle with the action a quarter. Translations of the torus are bundle maps
over maps of the base and give families of classifying maps where the connection annihilates
them; turning the fibre gives none.
-/

namespace ChernSimons.UniversalDataSanity

noncomputable section

open Bundle MulOpposite
open scoped Manifold ContDiff

open ChernSimons.TrivialGroup

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] {P : PrincipalBundle.{0} G B}
  [ChartedSpace HP P.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  (Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
  (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)

/-- The identity is a classifying map of `A` with respect to `Θ` exactly when `A` is `Θ`. -/
theorem id_mem_connectionMaps_iff
    (A' : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) :
    id ∈ PrincipalBundle.connectionMaps Θ A' ↔ A' = Θ := by
  refine ⟨fun h => funext fun q => ?_, fun h => ⟨contMDiff_id, fun _ _ => rfl, fun q => ?_⟩⟩
  · have h' := h.2.2 q
    rw [mfderiv_id] at h'
    exact (h'.symm.trans (ContinuousLinearMap.comp_id _))
  · rw [h, mfderiv_id]
    exact ContinuousLinearMap.comp_id _

/-- Property (p.8): a classifying map carries each fibre into one fibre, so it has a map of
bases. -/
theorem connectionMaps_proj_eq {F : Q.E → P.E}
    (hF : F ∈ PrincipalBundle.connectionMaps Θ A) {q q' : Q.E} (h : Q.proj q = Q.proj q') :
    P.proj (F q) = P.proj (F q') := by
  obtain ⟨g, hg⟩ := Q.exists_smul_eq h
  rw [← hg, hF.2.1, P.proj_smul]

/-- Every member of a family of bundle maps is a classifying map. -/
theorem slice_mem_connectionMaps {K : X × Q.E → P.E}
    (hK : PrincipalBundle.IsConnectionFamily IX Θ A K) (x : X) :
    (fun q => K (x, q)) ∈ PrincipalBundle.connectionMaps Θ A :=
  PrincipalBundle.PullsBackToProd.slice (Θ := Θ) (A := A) hK x

/-- A classifying map gives a constant family. -/
theorem isConnectionFamily_const {F : Q.E → P.E} (hF : F ∈ PrincipalBundle.connectionMaps Θ A) :
    PrincipalBundle.IsConnectionFamily IX Θ A (fun z : X × Q.E => F z.2) := by
  refine ⟨hF.1.comp contMDiff_snd, fun g x q => hF.2.1 g q, fun z => ?_⟩
  have e : mfderiv (IX.prod IQ) IP (fun z : X × Q.E => F z.2) z =
      (mfderiv IQ IP F z.2).comp (mfderiv (IX.prod IQ) IQ Prod.snd z) :=
    mfderiv_comp z (hF.1.mdifferentiableAt (by simp)) mdifferentiableAt_snd
  rw [e, ← ContinuousLinearMap.comp_assoc, hF.2.2 z.2]

/-- The constant family at the identity is a family of classifying maps for no connection other
than `Θ` itself. -/
theorem not_isConnectionFamily_const_id (x : X)
    (A' : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) (hA : A' ≠ Θ) :
    ¬ PrincipalBundle.IsConnectionFamily IX Θ A' (fun z : X × P.E => z.2) := fun h =>
  hA ((id_mem_connectionMaps_iff Θ A').1 (slice_mem_connectionMaps Θ A' h x))

/-- For a group without infinitesimal elements the classifying maps are the smooth maps that
commute with the action. -/
theorem mem_connectionMaps_iff_of_subsingleton [Subsingleton E] (F : Q.E → P.E) :
    F ∈ PrincipalBundle.connectionMaps Θ A ↔
      ContMDiff IQ IP ∞ F ∧ ∀ (g : G) q, F (op g • q) = op g • F q :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ =>
    ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := E) _ _⟩⟩

/-- A family moves only in directions that the connection annihilates. -/
theorem isConnectionFamily_velocity {K : X × Q.E → P.E}
    (hK : PrincipalBundle.IsConnectionFamily IX Θ A K) (z : X × Q.E) (v : TangentSpace IX z.1) :
    Θ (K z) (mfderiv (IX.prod IQ) IP K z (v, 0)) = 0 := by
  have h := DFunLike.congr_fun (hK.2.2 z) (v, 0)
  rw [mfderiv_snd] at h
  exact h.trans ((A z.2).map_zero)

/-- A classifying map after a map that pulls one connection back to another is a classifying map:
the maps of connections compose. -/
theorem connectionMaps_comp {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {IR : ModelWithCorners ℝ EY HY} {Z : Type} [TopologicalSpace Z]
    {R : PrincipalBundle.{0} G Z} [ChartedSpace HY R.E]
    (C : ∀ r : R.E, TangentSpace IR r →L[ℝ] GroupLieAlgebra I G) {F : Q.E → P.E}
    (hF : F ∈ PrincipalBundle.connectionMaps Θ A) {ψ : R.E → Q.E}
    (hψ : ψ ∈ PrincipalBundle.connectionMaps A C) :
    F ∘ ψ ∈ PrincipalBundle.connectionMaps Θ C := by
  refine ⟨hF.1.comp hψ.1, fun g r => (congrArg F (hψ.2.1 g r)).trans (hF.2.1 g (ψ r)), fun r => ?_⟩
  rw [← hψ.2.2 r, mfderiv_comp r (hF.1.mdifferentiableAt (by simp))
    (hψ.1.mdifferentiableAt (by simp)), ← hF.2.2 (ψ r)]
  rfl

/-- A connection that a classifying map pulls back from a connection is a connection. -/
theorem isConnection_of_mem_connectionMaps [LieGroup I ∞ G] [ChartedSpace HX Y]
    [ChartedSpace HX B] [IsManifold IX ∞ Y] [IsManifold IX ∞ B] [IsManifold IQ ∞ Q.E]
    [IsManifold IP ∞ P.E] (hP : P.IsSmooth IX I IP) (hQ : Q.IsSmooth IX I IQ)
    (hΘ : P.IsConnection I IP hP Θ) {F : Q.E → P.E}
    (hF : F ∈ PrincipalBundle.connectionMaps Θ A) : Q.IsConnection I IQ hQ A :=
  funext hF.2.2 ▸ PrincipalBundle.isConnection_comp_mfderiv hQ hF.1 hF.2.1 hΘ

/-- Morphisms of connections over a diffeomorphism of the bases are invertible: the connections
and their maps form a groupoid. -/
theorem connectionMaps_exists_inverse [LieGroup I ∞ G] [ChartedSpace HX Y]
    [ChartedSpace HX B] [IsManifold IX ∞ Y] [IsManifold IX ∞ B] [IsManifold IQ ∞ Q.E]
    [IsManifold IP ∞ P.E] (hP : P.IsSmooth IX I IP) (hQ : Q.IsSmooth IX I IQ) {ψ : Q.E → P.E}
    (hψ : ψ ∈ PrincipalBundle.connectionMaps Θ A) (φ : Y ≃ₘ⟮IX, IX⟯ B)
    (hφ : ∀ q, P.proj (ψ q) = φ (Q.proj q)) :
    ∃ χ ∈ PrincipalBundle.connectionMaps A Θ, (∀ q, χ (ψ q) = q) ∧ ∀ p, ψ (χ p) = p := by
  obtain ⟨χ, hχ, hχg, h₁, h₂⟩ := hP.exists_inverse hQ hψ.1 hψ.2.1 φ hφ
  refine ⟨χ, ⟨hχ, hχg, fun p => ?_⟩, h₁, h₂⟩
  rw [← hψ.2.2 (χ p)]
  exact PrincipalBundle.comp_mfderiv_inverse (hψ.1.mdifferentiable (by simp))
    (hχ.mdifferentiable (by simp)) h₂ Θ p

end General

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- The cochain of universal data takes integral values on constant simplices. -/
theorem cochain_const (D : UniversalData I G ξ lam) (b : D.B) :
    ∃ n : ℤ, D.cochain (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 3 b) 1) = n := by
  refine ⟨-D.cocycle.1 (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 4 b) 1), ?_⟩
  have h := D.cochain_boundary (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 4 b) 1)
  have hb : Manifold.chainBoundary 3 (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 4 b) 1)
      = Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 3 b) (1 : ℤ) := by
    rw [Manifold.chainBoundary_single, Fin.sum_univ_five]
    simp only [show ∀ i : Fin 5, (Manifold.SmoothSimplex.const D.IB D.B 4 b).comap i.succAbove =
      Manifold.SmoothSimplex.const D.IB D.B 3 b from fun i => rfl]
    norm_num
  rw [hb] at h
  rw [h, Manifold.chainIntegral_single, Manifold.SmoothSimplex.integral_const]
  simp

/-- On a constant simplex the cochain is the cocycle with the opposite sign. -/
theorem cochain_const_eq_neg_cocycle (D : UniversalData I G ξ lam) (b : D.B) :
    D.cochain (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 3 b) 1) =
      -(D.cocycle.1 (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 4 b) 1) : ℝ) := by
  have h := D.cochain_boundary (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 4 b) 1)
  have hb : Manifold.chainBoundary 3 (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 4 b) 1)
      = Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 3 b) (1 : ℤ) := by
    rw [Manifold.chainBoundary_single, Fin.sum_univ_five]
    simp only [show ∀ i : Fin 5, (Manifold.SmoothSimplex.const D.IB D.B 4 b).comap i.succAbove =
      Manifold.SmoothSimplex.const D.IB D.B 3 b from fun i => rfl]
    norm_num
  rw [hb] at h
  rw [h, Manifold.chainIntegral_single, Manifold.SmoothSimplex.integral_const]
  simp

/-- On a boundary of the base the cochain is the period of the form, modulo the integers. -/
theorem coe_cochain_chainBoundary (D : UniversalData I G ξ lam)
    (C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ) :
    (D.cochain (Manifold.chainBoundary 3 C) : AddCircle (1 : ℝ)) =
      Manifold.chainIntegral D.IB D.chernWeilForm C := by
  rw [D.cochain_boundary, AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
    ⟨_, zsmul_one _⟩, sub_zero]

/-- On a manifold of dimension at most three the pull-back of the cochain by a smooth map, modulo
the integers, is a cocycle: it vanishes on boundaries, the form being zero there. -/
theorem coe_cochain_pushChain_chainBoundary (D : UniversalData I G ξ lam) {EX HX : Type}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (hX : HasDimensionAtMost EX 3) {f : X → D.B}
    (hf : ContMDiff IX D.IB ∞ f) (C : Manifold.SmoothSimplex IX X 4 →₀ ℤ) :
    (D.cochain (Manifold.pushChain hf 3 (Manifold.chainBoundary 3 C)) : AddCircle (1 : ℝ)) =
      0 := by
  rw [← Manifold.chainBoundary_pushChain hf 3 C, coe_cochain_chainBoundary,
    Manifold.chainIntegral_pushChain_eq_zero hf (Nat.lt_succ_of_le hX), AddCircle.coe_zero]

/-- The form has on every cycle the period of the level under a classifying map of the bundle:
its class is the real image of the class pulled back from `BG`. -/
theorem exists_chainIntegral_eq_level (D : UniversalData I G ξ lam) :
    ∃ γ : C(D.B, BG),
      (letI : MulAction G D.bundle.E :=
          MulAction.compHom D.bundle.E (MulEquiv.inv' G).toMonoidHom
       IsPrincipalBundle.IsClassifyingMap G ξ D.bundle.proj γ) ∧
      ∃ α : AlgebraicTopology.singularCocyclesB ℤ BG ℤ 4,
        (Submodule.Quotient.mk α : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) = lam ∧
          ∀ C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ, Manifold.chainBoundary 3 C = 0 →
            Manifold.chainIntegral D.IB D.chernWeilForm C = ((C.sum fun σ m =>
              m * AlgebraicTopology.singularCochainMap ℤ ℤ 4 γ α.1 σ.toSingular : ℤ) : ℝ) := by
  obtain ⟨γ, hγ, α, hα, b, hb⟩ := D.cocycle_class
  refine ⟨γ, hγ, α, hα, fun C hC => ?_⟩
  have h := D.cochain_boundary C
  rw [hC, map_zero, eq_comm, sub_eq_zero] at h
  have hb' := LinearMap.congr_fun hb C
  simp only [LinearMap.sub_apply, LinearMap.lcomp_apply, hC, map_zero,
    Finsupp.linearCombination_apply, smul_eq_mul] at hb'
  rw [h, Int.cast_inj]
  exact sub_eq_zero.1 hb'.symm

/-- The data are a differential cocycle on the base: the form has integral periods and is the
real image of the class of the cocycle. -/
theorem hasRealImage_cocycle (D : UniversalData I G ξ lam) :
    Manifold.HasRealImage (Manifold.smoothCohomology.mk D.cocycle) D.chernWeilForm ∧
      Manifold.HasIntegralPeriods D.IB D.chernWeilForm := by
  have h : ∀ C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ, Manifold.chainBoundary 3 C = 0 →
      Manifold.chainIntegral D.IB D.chernWeilForm C = (D.cocycle.1 C : ℝ) := fun C hC => by
    have h := D.cochain_boundary C
    rw [hC, map_zero] at h
    exact sub_eq_zero.1 h.symm
  exact ⟨⟨D.cocycle, rfl, h⟩, fun C hC => ⟨_, h C hC⟩⟩

/-- Property (Freed, p.4): on a closed oriented three-manifold with a connection the number
`⟨α_A, [M]⟩` is well defined modulo the integers: it is the same for all classifying maps of the
connection and all cycles that represent the fundamental class. -/
theorem action_wellDefined (D : UniversalData I G ξ lam) {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
    [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 3) I IP}
    {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hA : P.IsConnection I IP hP A)
    {o : Manifold.Orientation (𝓡 3) X} {F₀ F₁ : P.E → D.bundle.E}
    (hF₀ : F₀ ∈ PrincipalBundle.connectionMaps D.connection A)
    (hF₁ : F₁ ∈ PrincipalBundle.connectionMaps D.connection A) {f₀ f₁ : X → D.B}
    (hf₀ : ContMDiff (𝓡 3) D.IB ∞ f₀) (hf₁ : ContMDiff (𝓡 3) D.IB ∞ f₁)
    (h₀ : ∀ p, f₀ (P.proj p) = D.bundle.proj (F₀ p))
    (h₁ : ∀ p, f₁ (P.proj p) = D.bundle.proj (F₁ p))
    (x₀ x₁ : Manifold.SmoothFundamentalCycle o 3) :
    (D.cochain (Manifold.pushChain hf₀ 3 x₀.chain) : AddCircle (1 : ℝ)) =
      D.cochain (Manifold.pushChain hf₁ 3 x₁.chain) :=
  D.coe_cochain_pushChain_eq hA hF₀ hF₁ hf₀ hf₁ h₀ h₁ x₀ x₁

/-- The level is taken on the base of a universal bundle. -/
theorem isUniversal (D : UniversalData I G ξ lam) : IsUniversalPrincipalBundle G ξ :=
  D.isFormOfLevel.1

end Data

/-- The point and the four-space have dimension at most four, the five-space has not. -/
theorem hasDimensionAtMost_four :
    HasDimensionAtMost (EuclideanSpace ℝ (Fin 0)) 4 ∧
      HasDimensionAtMost (EuclideanSpace ℝ (Fin 4)) 4 ∧
      ¬ HasDimensionAtMost (EuclideanSpace ℝ (Fin 5)) 4 := by
  simp [HasDimensionAtMost]

/-- No form is the form of a level on a base whose bundle is not universal. -/
theorem not_isFormOfLevel_of_two_points [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit]
    [LieGroup (𝓡 0) ∞ Unit] [MulAction Unit Bool]
    (lam : AlgebraicTopology.singularCohomologyB ℤ Bool ℤ 4)
    (pol : LieGroup.invariantForms (𝓡 0) Unit 2) :
    ¬ IsFormOfLevel (𝓡 0) Unit (id : Bool → Bool) lam pol := fun h => by
  have := h.1.2.2.2.2
  have hc : IsPreconnected (Set.univ : Set Bool) := isPreconnected_univ
  exact absurd (hc.subsingleton (Set.mem_univ true) (Set.mem_univ false)) Bool.noConfusion

attribute [local instance] charts lieGroup

/-- For the trivial group the segment from nought to one is a path of classifying maps between two
distinct classifying maps. -/
theorem exists_connectionFamily_path :
    ∃ K : ℝ × (bundle (EuclideanSpace ℝ (Fin 0))).E → (bundle ℝ).E,
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) (I := 𝓡 0) (IP := 𝓘(ℝ, ℝ)) (IQ := 𝓡 0)
          0 0 K ∧
        (∀ q, K (0, q) = (0 : ℝ)) ∧ ∀ q, K (1, q) = (1 : ℝ) := by
  refine ⟨fun z => (1 - z.1) * 0 + z.1 * 1, ⟨contMDiff_segment contMDiff_const contMDiff_const,
    fun _ _ _ => rfl, fun z =>
      ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
    fun q => ?_, fun q => ?_⟩ <;> simp

/-- Non-example. For the trivial group a self-map of the line that is only continuously
differentiable is not a classifying map. -/
theorem not_mem_connectionMaps_rough :
    (fun x : ℝ => x * |x|) ∉ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := 𝓘(ℝ, ℝ))
      (IQ := 𝓘(ℝ, ℝ)) (P := bundle ℝ) (Q := bundle ℝ) 0 0 := fun h =>
  Real.not_contDiff_two_mul_abs ((contMDiff_iff_contDiff.1 h.1).of_le (WithTop.coe_le_coe.2 le_top))

/-- Non-example. For the trivial group a path of points that is only continuously differentiable is
not a family of classifying maps. -/
theorem not_isConnectionFamily_rough :
    ¬ PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) (I := 𝓡 0) (IP := 𝓘(ℝ, ℝ)) (IQ := 𝓡 0)
      (P := bundle ℝ) (Q := bundle (EuclideanSpace ℝ (Fin 0))) 0 0
      fun z : ℝ × _ => z.1 * |z.1| := fun h =>
  Real.not_contDiff_two_mul_abs ((contMDiff_iff_contDiff.1 (h.1.comp
    (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 0)) ∞
      fun x : ℝ => (x, (0 : EuclideanSpace ℝ (Fin 0)))))).of_le (WithTop.coe_le_coe.2 le_top))

open ChernSimons.LatticeGroup in
attribute [local instance] LatticeGroup.charts LatticeGroup.lieGroup in
/-- For the lattice `ℤ⁴` every invariant form has periods nought, so a level with the value one on
the torus is the class of no form. -/
theorem exists_level_not_isFormOfLevel :
    ∃ lam, ∀ pol : LieGroup.invariantForms (𝓡 0) Lattice 2,
      ¬ IsFormOfLevel (𝓡 0) Lattice
        (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 4) → Manifold.FlatTorus 4) lam pol := by
  obtain ⟨lam, α, z, hα, hz, h1⟩ := exists_level_periods_ne
  refine ⟨lam, fun pol h => ?_⟩
  have h' := h.2 (Manifold.FlatTorus 4) (Manifold.FlatTorus.orientation 4) (𝓡 4) LatticeGroup.bundle
    LatticeGroup.isSmooth 0 LatticeGroup.isConnection 0
    ((Manifold.pullback_zero _).trans (LatticeGroup.chernWeilForm_eq_zero (𝓡 4) pol 0).symm)
    (ContinuousMap.id _) LatticeGroup.isClassifyingMap z hz α hα
  rw [Manifold.chainIntegral_zero, h1] at h'
  norm_num at h'

open ChernSimons.LatticeGroup in
attribute [local instance] LatticeGroup.charts LatticeGroup.lieGroup in
/-- Non-example: the lattice `ℤ⁴` is not compact, so it has no universal data at any level, even
at those, like nought, that have a form. -/
theorem isEmpty_universalData_lattice
    (lam : AlgebraicTopology.singularCohomologyB ℤ (Manifold.FlatTorus 4) ℤ 4) :
    IsEmpty (UniversalData (𝓡 0) Lattice
      (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 4) → Manifold.FlatTorus 4) lam) := by
  refine ⟨fun D => ?_⟩
  have := D.compactSpaceG
  have : Finite Lattice := finite_of_compact_of_discrete
  let w : ℕ → Lattice := fun n => Multiplicative.ofAdd ⟨EuclideanSpace.single 0 (n : ℝ), by
    rw [AddMonoidHom.mem_ker]
    refine (Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_).trans Manifold.FlatTorus.proj_zero
    exact ⟨if i = 0 then -(n : ℤ) else 0, by by_cases h : i = 0 <;> simp [h]⟩⟩
  refine Finite.false (α := ℕ) (Finite.of_injective w fun m n h => ?_)
  simpa [w] using congrArg (fun v : Lattice => ((Multiplicative.toAdd v).1 0 : ℝ)) h

open ChernSimons.LatticeGroup in
attribute [local instance] LatticeGroup.charts LatticeGroup.lieGroup in
/-- For the lattice every invariant form is the form of the zero level. -/
theorem isFormOfLevel_lattice_zero (pol : LieGroup.invariantForms (𝓡 0) Lattice 2) :
    IsFormOfLevel (𝓡 0) Lattice
      (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 4) → Manifold.FlatTorus 4) 0 pol := by
  refine ⟨Manifold.FlatTorus.isUniversalPrincipalBundle_proj 4, ?_⟩
  intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ _ Ω hΩ γ _ z hz α hα
  rw [LatticeGroup.eq_zero_of_pullback hP hΩ, Manifold.chainIntegral_zero]
  obtain ⟨β, hβ⟩ : α.1 ∈ AlgebraicTopology.singularCoboundariesB ℤ (Manifold.FlatTorus 4) ℤ 4 :=
    (Submodule.Quotient.mk_eq_zero
      ((AlgebraicTopology.singularCoboundariesB ℤ (Manifold.FlatTorus 4) ℤ 4).submoduleOf
        (AlgebraicTopology.singularCocyclesB ℤ (Manifold.FlatTorus 4) ℤ 4))).1 hα
  have hz' := hzero hz
  rw [← hβ, AlgebraicTopology.singularCochainMap_singularCoboundary]
  generalize AlgebraicTopology.singularCochainMap ℤ ℤ 3 γ β = b
  have hsum : (z.sum fun σ m => m * AlgebraicTopology.singularCoboundary ℤ X ℤ 3 b σ.toSingular) =
      Finsupp.linearCombination ℤ b
        (AlgebraicTopology.singularChainBoundary X 4 (Manifold.toSingularChain 4 z)) := by
    clear hz hz'
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), hc, hd, map_add, map_add, map_add]
    | single σ n =>
      simp [Finsupp.sum_single_index, Manifold.toSingularChain_single,
        AlgebraicTopology.singularChainBoundary, AlgebraicTopology.singularCoboundary,
        map_sum, Finset.mul_sum, ← Finsupp.single_mul]
      ring_nf
  rw [hz', map_zero] at hsum
  rw [hsum, Int.cast_zero]

section Circle

open CircleLevel in
/-- For the circle the square of the first Chern class has a form that is not zero, with the value
`1/(4π²)` on the velocity `d/dt e^{it}` at `0`: the periods of `(F/2π)²`. -/
theorem isFormOfLevel_circle :
    IsFormOfLevel (𝓡 1) Circle (MilnorJoin.proj Circle)
        (Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj)) levelForm ∧
      levelForm.1 ![expVector, expVector] = 1 / (4 * Real.pi ^ 2) ∧ levelForm ≠ 0 := by
  have h : levelForm.1 ![expVector, expVector] = 1 / (4 * Real.pi ^ 2) := by
    rw [levelForm_apply, levelCoord_expVector]
    ring
  refine ⟨isFormOfLevel_windingSquare, h, fun h0 => ?_⟩
  rw [h0] at h
  exact (one_div_ne_zero (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)) h.symm

open CircleLevel in
/-- No other multiple of that form is a form of the same level: not half, nor the negative. The
twisted bundle on the four-torus has period two. -/
theorem not_isFormOfLevel_circle {c : ℝ} (hc : c ≠ 1) :
    ¬ IsFormOfLevel (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj)) (c • levelForm) :=
  not_isFormOfLevel_windingSquare_smul hc

end Circle

section Existence

set_option maxSynthPendingDepth 3

/-- Existence: a compact Lie group has universal data at every level. -/
theorem nonempty_universalData {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [IsTopologicalGroup G] {EG BG : Type} [TopologicalSpace EG]
    [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG} (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) :=
  Universal.nonempty_universalData I hξ lam

open CircleLevel in
/-- Example. The circle has universal data at the square of the first Chern class, and their form
is always `levelForm`, which is not zero. -/
theorem exists_universalData_circle :
    Nonempty (UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
        (Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj))) ∧
      levelForm ≠ 0 ∧
      ∀ D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
        (Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj)),
        D.form = levelForm :=
  ⟨Universal.nonempty_universalData (𝓡 1) isUniversalPrincipalBundle_circle _,
    isFormOfLevel_circle.2.2, CircleAction.form_eq_levelForm⟩

open Manifold CircleAction
open ChernSimons.TrivialisedFields (product)

/-- Value. For universal data of the circle with the form `levelForm` the connection
`c (sin 2π x₀ dx₁ + cos 2π x₀ dx₂)` of the three-torus is a pullback, and its action is
`c² / 2π` modulo the integers, whichever classifying map and cycle are used. -/
theorem action_circle {lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
    (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam)
    (hD : D.form = CircleLevel.levelForm) (c : ℝ) :
    (∃ F ∈ PrincipalBundle.connectionMaps (I := 𝓡 1) (IP := D.IP) (IQ := (𝓡 3).prod (𝓡 1))
        (Q := product Circle (FlatTorus 3)) D.connection (torusConnection c),
      ∃ f : FlatTorus 3 → D.B, ContMDiff (𝓡 3) D.IB ∞ f ∧
        ∀ q, f ((product Circle (FlatTorus 3)).proj q) = D.bundle.proj (F q)) ∧
    ∀ F ∈ PrincipalBundle.connectionMaps (I := 𝓡 1) (IP := D.IP) (IQ := (𝓡 3).prod (𝓡 1))
        (Q := product Circle (FlatTorus 3)) D.connection (torusConnection c),
      ∀ (f : FlatTorus 3 → D.B) (hf : ContMDiff (𝓡 3) D.IB ∞ f),
        (∀ q, f ((product Circle (FlatTorus 3)).proj q) = D.bundle.proj (F q)) →
        ∀ x : SmoothFundamentalCycle (FlatTorus.orientation 3) 3,
          (D.cochain (pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) =
            ((c ^ 2 / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨-, ⟨⟨F, hF⟩, -, f, hf, hfF⟩, hv⟩ := isClosedActionValue_torusConnection D hD c
  exact ⟨⟨F, hF, f, hf, hfF⟩, fun F hF f hf hfF x => hv ⟨F, hF⟩ x f hf hfF⟩

end Existence

section Units

open Manifold ChernSimons.UnitsTorus

attribute [local instance] PrincipalBundle.rightMulAction

/-- The translation of the torus by `a`, carried to the product bundle with fibre `ℝˣ`. -/
def translate (a : FlatTorus 2) (q : (product ℝ).E) : (product ℝ).E := (a + q.1, q.2)

/-- A translation is a bundle map over a map of the base that is not the identity; it pulls the
connection of a potential back to the connection of the translated potential. -/
theorem translate_mem_connectionMaps (a : FlatTorus 2) (A : FlatTorus 2 → Plane →L[ℝ] ℝ) :
    translate a ∈ PrincipalBundle.connectionMaps (I := 𝓘(ℝ, ℝ))
      (IP := (𝓡 2).prod 𝓘(ℝ, ℝ)) (IQ := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (form A) (form fun x => A (a + x)) := by
  refine ⟨((FlatTorus.addDiffeo a).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd,
    fun _ _ => rfl, fun q => ContinuousLinearMap.ext fun v => ?_⟩
  have h := (((FlatTorus.addDiffeo a).mdifferentiable (by simp) q.1).hasMFDerivAt.comp q
    (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q)).prodMk
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q)
  rw [FlatTorus.mfderiv_addDiffeo] at h
  show form A (translate a q) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (translate a) q v) = _
  erw [h.mfderiv]
  rfl

/-- The translation by half a period carries the potential `d(sin 2π x)` to its negative, so it
pulls its connection back to another one, and the identity does not. -/
theorem translate_half_and_not_id :
    translate (FlatTorus.proj (EuclideanSpace.single 0 (1 / 2))) ∈
        PrincipalBundle.connectionMaps (I := 𝓘(ℝ, ℝ)) (IP := (𝓡 2).prod 𝓘(ℝ, ℝ))
          (IQ := (𝓡 2).prod 𝓘(ℝ, ℝ)) (form waveDeriv) (form fun x => -waveDeriv x) ∧
      id ∉ PrincipalBundle.connectionMaps (I := 𝓘(ℝ, ℝ)) (IP := (𝓡 2).prod 𝓘(ℝ, ℝ))
          (IQ := (𝓡 2).prod 𝓘(ℝ, ℝ)) (form waveDeriv) (form fun x => -waveDeriv x) := by
  have e : (fun x => waveDeriv (FlatTorus.proj (EuclideanSpace.single 0 (1 / 2)) + x)) =
      fun x => -waveDeriv x := by
    funext x
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
    rw [← FlatTorus.proj_add, waveDeriv_proj, waveDeriv_proj]
    refine (congrArg (fun c : ℝ => c • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)) ?_).trans
      (neg_smul _ _)
    rw [← mul_neg, ← Real.cos_add_pi]
    congr 2
    simp
    ring
  refine ⟨e ▸ translate_mem_connectionMaps _ waveDeriv, fun h => ?_⟩
  have h0 := congrFun ((id_mem_connectionMaps_iff (form waveDeriv) _).1 h)
    ((0, 1) : FlatTorus 2 × ℝˣ)
  have h1 := DFunLike.congr_fun h0 ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)
  have h2 : @id ℝ (form (fun x => -waveDeriv x) ((0, 1) : FlatTorus 2 × ℝˣ)
      ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)) =
      @id ℝ (form waveDeriv ((0, 1) : FlatTorus 2 × ℝˣ)
        ((EuclideanSpace.single 0 1, 0) : Plane × ℝ)) := h1
  rw [form_apply, form_apply] at h2
  have hw : waveDeriv (0 : FlatTorus 2) (EuclideanSpace.single 0 1) = 2 * Real.pi := by
    have := waveDeriv_proj 0
    rw [show FlatTorus.proj (0 : Plane) = 0 from FlatTorus.proj_zero] at this
    simp [this]
  simp [hw] at h2
  linarith [Real.pi_pos]

/-- The translations by the multiples of the second unit vector. -/
def slide (z : ℝ × (product ℝ).E) : (product ℝ).E :=
  translate (FlatTorus.proj (z.1 • EuclideanSpace.single 1 (1 : ℝ))) z.2

/-- Example. The potential `d(sin 2π x₀)` is invariant under the translations along the second
axis and annihilates them, so they are a family of classifying maps of its connection; the family
is not constant. -/
theorem slide_isConnectionFamily :
    PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) (I := 𝓘(ℝ, ℝ)) (IP := (𝓡 2).prod 𝓘(ℝ, ℝ))
        (IQ := (𝓡 2).prod 𝓘(ℝ, ℝ)) (form waveDeriv) (form waveDeriv) slide ∧
      slide (1 / 2, ((0, 1) : FlatTorus 2 × ℝˣ)) ≠ slide (0, ((0, 1) : FlatTorus 2 × ℝˣ)) := by
  set e : Plane := EuclideanSpace.single 1 (1 : ℝ) with he
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ slide :=
    ((FlatTorus.contMDiff_addDiffeo_smul e).comp
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)
  refine ⟨⟨hsm, fun _ _ _ => rfl, fun z => ContinuousLinearMap.ext fun v => ?_⟩, ?_⟩
  · obtain ⟨t, x, u⟩ := z
    have h1 : ∀ w : ℝ × Plane, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2)
        (fun p : ℝ × FlatTorus 2 => FlatTorus.addDiffeo (FlatTorus.proj (p.1 • e)) p.2) (t, x) w =
        w.1 • e + w.2 := by
      intro w
      have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2)
          (fun p : ℝ × FlatTorus 2 => FlatTorus.addDiffeo (FlatTorus.proj (p.1 • e)) p.2) (t, x) :=
        (FlatTorus.contMDiff_addDiffeo_smul e).mdifferentiableAt (by simp)
      erw [mfderiv_prod_eq_add_apply hd]
      erw [FlatTorus.mfderiv_addDiffeo (FlatTorus.proj (t • e)) x]
      refine congrArg (· + w.2) ?_
      obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
      have hG : HasFDerivAt (fun s : ℝ => s • e + y)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight e) t :=
        ((hasFDerivAt_id t).smul_const e).add_const y
      have h3 := ((FlatTorus.contMDiff_proj (d := 2) 1 (t • e + y)).mdifferentiableAt
        one_ne_zero).hasMFDerivAt.comp t hG.hasMFDerivAt
      rw [FlatTorus.mfderiv_proj] at h3
      have e3 : (fun s : ℝ => FlatTorus.addDiffeo (FlatTorus.proj (s • e)) (FlatTorus.proj y)) =
          FlatTorus.proj ∘ fun s : ℝ => s • e + y :=
        funext fun s => (FlatTorus.proj_add (s • e) y).symm
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
        (fun s : ℝ => FlatTorus.addDiffeo (FlatTorus.proj (s • e)) (FlatTorus.proj y)) t w.1 = _
      rw [e3, h3.mfderiv]
      rfl
    have h := ((((FlatTorus.contMDiff_addDiffeo_smul e).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (t, x, u) ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) (t, x, u)).prodMk
        ((hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x, u)).comp (t, x, u)
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) (t, x, u))))).prodMk
      ((hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x, u)).comp (t, x, u)
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) (t, x, u))))
    let v' : ℝ × Plane × ℝ := v
    have hw : waveDeriv (FlatTorus.proj (t • e) + x) = waveDeriv x := by
      obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
      rw [← FlatTorus.proj_add, waveDeriv_proj, waveDeriv_proj]
      simp [he]
    show form waveDeriv (slide (t, x, u)) (mfderiv _ _ slide (t, x, u) v) = _
    erw [h.mfderiv, mfderiv_snd]
    show @id ℝ (form waveDeriv (slide (t, x, u))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2)
        (fun p : ℝ × FlatTorus 2 => FlatTorus.addDiffeo (FlatTorus.proj (p.1 • e)) p.2) (t, x)
        (v'.1, v'.2.1), v'.2.2)) = @id ℝ (form waveDeriv (x, u) v'.2)
    rw [h1, form_apply, form_apply]
    show _ + _ * (waveDeriv (FlatTorus.proj (t • e) + x) (v'.1 • e + v'.2.1) * (u : ℝ)) = _
    rw [hw, map_add, map_smul]
    have he0 : waveDeriv x e = 0 := by
      simp [waveDeriv, he]
    rw [he0, smul_zero, zero_add]
    rfl
  · intro h
    have h1 := congrArg (fun p : FlatTorus 2 × ℝˣ => p.1 1) h
    simp [slide, translate, FlatTorus.proj, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega

/-- The turning `t ↦ exp t` of the fibre. -/
def turn (z : ℝ × (product ℝ).E) : (product ℝ).E :=
  (z.2.1, Units.mk0 (Real.exp z.1) (Real.exp_ne_zero _) * z.2.2)

/-- Turning the fibre is a bundle map at every time that pulls each connection back to itself,
but it is no family of classifying maps: it moves along the fibre. -/
theorem turn_mem_connectionMaps_and_not_isConnectionFamily
    (A : FlatTorus 2 → Plane →L[ℝ] ℝ) :
    (∀ t, (fun q => turn (t, q)) ∈ PrincipalBundle.connectionMaps (I := 𝓘(ℝ, ℝ))
        (IP := (𝓡 2).prod 𝓘(ℝ, ℝ)) (IQ := (𝓡 2).prod 𝓘(ℝ, ℝ)) (form A) (form A)) ∧
      ¬ PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) (I := 𝓘(ℝ, ℝ))
        (IP := (𝓡 2).prod 𝓘(ℝ, ℝ)) (IQ := (𝓡 2).prod 𝓘(ℝ, ℝ)) (form A) (form A) turn := by
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      fun t : ℝ => Units.mk0 (Real.exp t) (Real.exp_ne_zero t) :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val Real.contDiff_exp.contMDiff
  refine ⟨fun t => ?_, fun h => ?_⟩
  · refine ⟨contMDiff_fst.prodMk ((contMDiff_const
      (c := Units.mk0 (Real.exp t) (Real.exp_ne_zero _))).mul contMDiff_snd),
      fun g q => Prod.ext rfl (mul_assoc _ _ _).symm, fun q => ContinuousLinearMap.ext fun v => ?_⟩
    have h2 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q).prodMk
      ((Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) (Units.mk0 (Real.exp t) (Real.exp_ne_zero _)) 1 q.2).comp
        q (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q))
    rw [show (fun p : (product ℝ).E => turn (t, p)) = fun p : (product ℝ).E =>
      ((p.1, Units.mk0 (Real.exp t) (Real.exp_ne_zero _) * p.2 * 1) : FlatTorus 2 × ℝˣ) from
      funext fun p => Prod.ext rfl (mul_one _).symm]
    erw [h2.mfderiv]
    let x : Plane × ℝ := v
    show @id ℝ (form A _ (x.1, Real.exp t * (x.2 * ((1 : ℝˣ) : ℝ)))) = @id ℝ (form A q x)
    rw [form_apply, form_apply]
    simp
    field_simp
  · let q : (product ℝ).E := ((0, 1) : FlatTorus 2 × ℝˣ)
    have hv := isConnectionFamily_velocity (form A) (form A) h ((0 : ℝ), q) (1 : ℝ)
    have hd : HasMFDerivAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ)
        (fun z : ℝ × (product ℝ).E => Real.exp z.1 * (z.2.2 : ℝ)) ((0 : ℝ), q)
        (((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (Plane × ℝ)) +
          (1 : ℝ) • (ContinuousLinearMap.snd ℝ Plane ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (Plane × ℝ))) := by
      refine ((((Real.hasDerivAt_exp 0).hasFDerivAt.hasMFDerivAt).comp ((0 : ℝ), q)
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), q))).mul
          (((Units.hasMFDerivAt_val (𝕜 := ℝ) q.2).comp q
          (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q)).comp ((0 : ℝ), q)
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), q)))).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun (u : ℝ × Plane × ℝ) => ?_
      show Real.exp 0 * u.2.2 + ((1 : ℝˣ) : ℝ) * (u.1 * Real.exp 0) =
        (1 : ℝ) * u.1 + (1 : ℝ) * u.2.2
      simp [add_comm]
    have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ)
        (fun z : ℝ × (product ℝ).E =>
          Units.mk0 (Real.exp z.1) (Real.exp_ne_zero _) * z.2.2) ((0 : ℝ), q) :=
      ((hu.comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd)).mdifferentiableAt (by simp)
    have hK := ((hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q).comp ((0 : ℝ), q)
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), q))).prodMk
      (hm.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun u =>
        (Units.mfderiv_val_comp_apply hm u).trans (congrArg (fun L => L u) hd.mfderiv)))
    erw [hK.mfderiv] at hv
    have hv' : @id ℝ (form A (turn ((0 : ℝ), q)) ((0, 1 * 1 + 1 * 0) : Plane × ℝ)) = 0 := hv
    rw [form_apply] at hv'
    simp [turn, q] at hv'

/-- Value. Over a map `f` of bases the product with the identity of the group pulls the connection
of the potential `A` back to that of `f^*A`, and to no other. -/
theorem prodMap_mem_connectionMaps_iff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (A A' : ℝ → ℝ →L[ℝ] ℝ) :
    (show (PrincipalBundle.trivial ℝ ℝˣ).E → (PrincipalBundle.trivial ℝ ℝˣ).E from
        Prod.map f id) ∈ PrincipalBundle.connectionMaps (PrincipalBundle.unitsForm A)
          (PrincipalBundle.unitsForm A') ↔
      ∀ b, A' b = (A (f b)).comp (fderiv ℝ f b) :=
  PrincipalBundle.prodMap_mem_connectionMaps_iff hf A A'

end Units

section Finite

open Manifold FiniteLevel

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup

/-- Example and value. The compact group `(ℤ / 4) ^ 3` has universal data at a level whose action
on the bundle `x ↦ 4 x` over the three-torus is one quarter, a value that is not nought in
`ℝ / ℤ`, whichever classifying map and fundamental cycle are used. -/
theorem exists_universalData_finite :
    ∃ D : UniversalData (𝓡 0) Gauge (MilnorJoin.proj Gauge) level,
      (∃ F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := D.IP) (IQ := 𝓡 3) (Q := torus)
          D.connection 0,
        ∃ f : FlatTorus 3 → D.B, ContMDiff (𝓡 3) D.IB ∞ f ∧
          ∀ q, f (torus.proj q) = D.bundle.proj (F q)) ∧
      (∀ F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := D.IP) (IQ := 𝓡 3) (Q := torus)
          D.connection 0,
        ∀ (f : FlatTorus 3 → D.B) (hf : ContMDiff (𝓡 3) D.IB ∞ f),
          (∀ q, f (torus.proj q) = D.bundle.proj (F q)) →
          ∀ x : SmoothFundamentalCycle (FlatTorus.orientation 3) 3,
            (D.cochain (pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) =
              ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) ∧
      ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  refine ⟨FiniteLevel.data, ?_, fun F hF f hf hfF x => ?_, fun h => ?_⟩
  · obtain ⟨F, hF⟩ := FiniteLevel.data.exists_connectionMap (𝓡 3)
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 4 by simp) (𝓡 3) torus isSmooth_torus 0
      isConnection_torus
    obtain ⟨f, hf, hfF⟩ := isSmooth_torus.exists_baseMap FiniteLevel.data.isSmooth hF.1 hF.2.1
    exact ⟨F, hF, f, hf, hfF⟩
  · rw [FiniteLevel.data.coe_cochain_pushChain_eq isConnection_torus hF hF hf hf hfF hfF x
      ⟨ThreeLattice.sweepCycle, ThreeLattice.isFundamentalCycle_sweepCycle⟩]
    exact congrArg _ (FiniteLevel.cochain_sweepCycle hF hf hfF)
  · obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    rw [zsmul_eq_mul, mul_one] at hn
    have : ((4 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega

/-- Multiplication by five on the three-torus. -/
def fivefold (x : FlatTorus 3) : FlatTorus 3 := (5 : ℕ) • x

theorem fivefold_proj (v : EuclideanSpace ℝ (Fin 3)) :
    fivefold (FlatTorus.proj v) = FlatTorus.proj ((5 : ℝ) • v) := by
  rw [fivefold, ← FlatTorus.projHom_apply, ← FlatTorus.projHom_apply, ← map_nsmul]
  congr 1
  module

theorem contMDiff_fivefold : ContMDiff (𝓡 3) (𝓡 3) ∞ fivefold :=
  FlatTorus.contMDiff_of_comp_proj (by
    rw [show fivefold ∘ FlatTorus.proj = FlatTorus.proj ∘ fun v => (5 : ℝ) • v from
      funext fivefold_proj]
    exact (FlatTorus.contMDiff_proj ∞).comp (contDiff_const_smul (5 : ℝ)).contMDiff)

/-- Multiplication by five has a degree, and it is not one. -/
theorem exists_degree_fivefold :
    ∃ (k : ℤ) (v : SmoothSimplex (𝓡 3) (FlatTorus 3) 4 →₀ ℤ), k ≠ 1 ∧ chainBoundary 3 v =
      pushChain contMDiff_fivefold 3 ThreeLattice.sweepCycle - k • ThreeLattice.sweepCycle := by
  have : IsManifold (𝓡 3) 1 (FlatTorus 3) := IsManifold.of_le (n := ∞) (by decide)
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  let Z : SmoothFundamentalCycle (FlatTorus.orientation 3) 3 :=
    ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩
  obtain ⟨k, w, hw⟩ := Z.isFundamentalCycle.exists_boundary_eq_sub_zsmul
    (c := toSingularChain 3 (pushChain contMDiff_fivefold 3 Z.chain)) (by
      rw [singularChainBoundary_toSingularChain, chainBoundary_pushChain, Z.chainBoundary_eq_zero,
        map_zero, map_zero])
  obtain ⟨m, ι, U, r, hι, hU, hr, hmem, hrι⟩ :=
    exists_smooth_retraction (n := 3) (M := FlatTorus 3)
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι
    (c := pushChain contMDiff_fivefold 3 Z.chain - k • Z.chain)
    (hw.trans (by rw [map_sub, map_zsmul]))
  refine ⟨k, v, fun hk => ?_, hv⟩
  have hp : pullback (𝓡 3) (𝓡 3) fivefold (ThreeLattice.volume 1) = ThreeLattice.volume 125 := by
    funext q
    obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext fun u => ?_
    show (1 : ℝ) • ThreeLattice.det (fun i => mfderiv (𝓡 3) (𝓡 3) fivefold _ (u i)) =
      (125 : ℝ) • ThreeLattice.det u
    rw [FlatTorus.mfderiv_eq_of_forall_proj fivefold_proj
      ((hasFDerivAt_id x).const_smul (5 : ℝ)) (contMDiff_fivefold.mdifferentiableAt (by simp))]
    refine (congrArg (fun r : ℝ => 1 • r)
      (ThreeLattice.det.toMultilinearMap.map_smul_univ (fun _ => (5 : ℝ)) u)).trans ?_
    rw [one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h := congrArg (chainIntegral (𝓡 3) (ThreeLattice.volume 1)) hv
  rw [chainIntegral_chainBoundary_eq_zero (ThreeLattice.isSmoothForm_volume 1)
    (ThreeLattice.extDeriv_volume 1), map_sub, chainIntegral_pushChain, hp, hk, one_smul,
    ThreeLattice.chainIntegral_volume, ThreeLattice.chainIntegral_volume] at h
  norm_num at h

/-- Property. The bundle `x ↦ 4 x` carries the three-torus to a class of finite order in the base:
real cochains that vanish on boundaries vanish there, as multiplication by five commutes with the
group. -/
theorem closed_cochain_torus
    {lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Gauge) ℤ 4}
    (D : UniversalData (𝓡 0) Gauge (MilnorJoin.proj Gauge) lam) {F : torus.E → D.bundle.E}
    (hF : F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := D.IP) (IQ := 𝓡 3) (Q := torus)
      D.connection 0)
    {f : FlatTorus 3 → D.B} (hf : ContMDiff (𝓡 3) D.IB ∞ f)
    (hfF : ∀ q, f (torus.proj q) = D.bundle.proj (F q))
    (t : (SmoothSimplex D.IB D.B 3 →₀ ℤ) →+ ℝ) (ht : ∀ C, t (chainBoundary 3 C) = 0) :
    t (pushChain hf 3 ThreeLattice.sweepCycle) = 0 := by
  let F' : torus.E → D.bundle.E := fun q => F (TorusTotal.of (fivefold q.point))
  have hF' : F' ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := D.IP) (IQ := 𝓡 3) (Q := torus)
      D.connection 0 := by
    refine ⟨hF.1.comp contMDiff_fivefold, fun g q => Eq.trans (congrArg F ?_) (hF.2.1 g _),
      fun q => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
    show TorusTotal.of ((5 : ℕ) • (shift g + q.point)) =
      TorusTotal.of (shift g + (5 : ℕ) • q.point)
    have h := quad_shift (op g) q
    change (4 : ℕ) • (shift g + q.point) = (4 : ℕ) • q.point at h
    rw [succ_nsmul _ 4, h, succ_nsmul _ 4, add_left_comm]
  have hfF' : ∀ q, (f ∘ fivefold) (torus.proj q) = D.bundle.proj (F' q) := fun q =>
    Eq.trans (congrArg f (smul_comm (5 : ℕ) (4 : ℕ) q.point)) (hfF _)
  let Z : SmoothFundamentalCycle (FlatTorus.orientation 3) 3 :=
    ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩
  let D' (s : ℝ) : UniversalData (𝓡 0) Gauge (MilnorJoin.proj Gauge) lam :=
    { D with
      cochain := D.cochain + (AddMonoidHom.mulLeft s).comp t
      cochain_boundary := fun C => by
        show D.cochain _ + s * t _ = _
        rw [ht, mul_zero, add_zero, D.cochain_boundary] }
  have key (s : ℝ) : ((s * (t (pushChain hf 3 Z.chain) -
      t (pushChain (hf.comp contMDiff_fivefold) 3 Z.chain)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have h : ((D.cochain _ + s * t _ : ℝ) : AddCircle (1 : ℝ)) = ((D.cochain _ + s * t _ : ℝ) :
        AddCircle (1 : ℝ)) := (D' s).coe_cochain_pushChain_eq isConnection_torus hF hF' hf
      (hf.comp contMDiff_fivefold) hfF hfF' Z Z
    rw [AddCircle.coe_add, AddCircle.coe_add, D.coe_cochain_pushChain_eq isConnection_torus hF hF'
      hf (hf.comp contMDiff_fivefold) hfF hfF' Z Z, add_right_inj] at h
    rw [mul_sub, AddCircle.coe_sub, h, sub_self]
  have heq : t (pushChain hf 3 Z.chain) =
      t (pushChain (hf.comp contMDiff_fivefold) 3 Z.chain) := by
    by_contra hne
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (key ((1 / 2) / _))
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hne), zsmul_eq_mul, mul_one] at hn
    have : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega
  obtain ⟨k, v, hk, hv⟩ := exists_degree_fivefold
  have h := congrArg (fun c => t (pushChain hf 3 c)) hv
  simp only [map_sub, map_zsmul, pushChain_pushChain, ← chainBoundary_pushChain, ht] at h
  rw [← heq, zsmul_eq_mul] at h
  refine (mul_eq_zero.1 ?_).resolve_left
    (sub_ne_zero.2 fun e => hk (by exact_mod_cast e.symm) : (1 : ℝ) - k ≠ 0)
  rw [sub_mul, one_mul]
  exact h.symm

/-- Value. At this level every choice of universal data gives the bundle `x ↦ 4 x` over the
three-torus the action one quarter: the cocycle sees the torsion of the level. -/
theorem action_finite (D : UniversalData (𝓡 0) Gauge (MilnorJoin.proj Gauge) level)
    {F : torus.E → D.bundle.E}
    (hF : F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := D.IP) (IQ := 𝓡 3) (Q := torus)
      D.connection 0)
    {f : FlatTorus 3 → D.B} (hf : ContMDiff (𝓡 3) D.IB ∞ f)
    (hfF : ∀ q, f (torus.proj q) = D.bundle.proj (F q))
    (x : SmoothFundamentalCycle (FlatTorus.orientation 3) 3) :
    (D.cochain (pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) =
      ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [D.coe_cochain_pushChain_eq isConnection_torus hF hF hf hf hfF hfF x
    ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩]
  obtain ⟨γ, ⟨-, -, φ, hφ, hφp⟩, α, hα, b, hb⟩ := D.cocycle_class
  obtain ⟨β, hβ⟩ := (Submodule.Quotient.eq
    ((AlgebraicTopology.singularCoboundariesB ℤ classifyingSpace ℤ 4).submoduleOf
      (AlgebraicTopology.singularCocyclesB ℤ classifyingSpace ℤ 4))).1 hα
  have hΩ : D.chernWeilForm = 0 := Manifold.eq_zero_of_pullback_eq_zero D.bundle.surjective_proj
    D.isSmooth.surjective_mfderiv_proj
    (D.pullback_chernWeilForm.trans (FiniteLevel.chernWeilForm_eq_zero _ _))
  let m : (SmoothSimplex D.IB D.B 3 →₀ ℤ) →ₗ[ℤ] ℤ := b + pullChain γ β
  have ht := closed_cochain_torus D hF hf hfF (D.cochain + (Int.castAddHom ℝ).comp m.toAddMonoidHom -
    (AddMonoidHom.mulLeft (1 / 4 : ℝ)).comp
      ((Int.castAddHom ℝ).comp (pullChain γ liftCochain).toAddMonoidHom)) fun C => by
    show D.cochain (chainBoundary 3 C) +
        ((b (chainBoundary 3 C) + pullChain γ β (chainBoundary 3 C) : ℤ) : ℝ) -
      1 / 4 * (pullChain γ liftCochain (chainBoundary 3 C) : ℝ) = 0
    have hb' := LinearMap.congr_fun hb C
    change b (chainBoundary 3 C) = D.cocycle.1 C - pullChain γ α.1 C at hb'
    have hs : pullChain γ (α.1 - levelCocycle.1) C =
        pullChain γ α.1 C - pullChain γ levelCocycle.1 C := by
      simp only [pullChain, Finsupp.linearCombination_apply,
        AlgebraicTopology.singularCochainMap_apply, Pi.sub_apply, smul_sub, Finsupp.sum_sub]
    rw [D.cochain_boundary, hΩ, chainIntegral_zero, hb', pullChain_coboundary,
      pullChain_coboundary, hβ]
    erw [hs]
    rw [pullChain_coboundary_liftCochain]
    push_cast
    ring
  have hv : pullChain γ liftCochain (pushChain hf 3 ThreeLattice.sweepCycle) = 1 :=
    pullChain_sweepCycle hf (φ.continuous.comp hF.1.continuous) (fun g p => by
      have h := hφ g⁻¹ (F p)
      change φ (op (g⁻¹)⁻¹ • F p) = _ at h
      rw [inv_inv, ← hF.2.1] at h
      exact h) fun q => (congrArg γ (hfF q)).trans (hφp _).symm
  change D.cochain _ + ((m _ : ℤ) : ℝ) - 1 / 4 * (pullChain γ liftCochain _ : ℝ) = 0 at ht
  rw [hv, Int.cast_one, mul_one, sub_eq_zero] at ht
  rw [← ht, AddCircle.coe_add, left_eq_add]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨_, zsmul_one _⟩

/-- Example. Some finite group has a level where universal data exist and all of them give a cycle
of the base the value one quarter modulo the integers. The form being zero there, this comes from
the torsion of the level alone. -/
theorem exists_finite_level :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G) (_ : LieGroup (𝓡 0) ∞ G)
      (lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base G) ℤ 4),
      Nonempty (UniversalData (𝓡 0) G (MilnorJoin.proj G) lam) ∧
        ∀ D : UniversalData (𝓡 0) G (MilnorJoin.proj G) lam, ∃ C, chainBoundary 2 C = 0 ∧
          (D.cochain C : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  refine ⟨Gauge, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, level, ⟨FiniteLevel.data⟩, fun D => ?_⟩
  obtain ⟨F, hF⟩ := D.exists_connectionMap (𝓡 3)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 4 by simp) (𝓡 3) torus isSmooth_torus 0
    isConnection_torus
  obtain ⟨f, hf, hfF⟩ := isSmooth_torus.exists_baseMap D.isSmooth hF.1 hF.2.1
  let Z : SmoothFundamentalCycle (FlatTorus.orientation 3) 3 :=
    ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩
  exact ⟨pushChain hf 3 Z.chain, by
    rw [chainBoundary_pushChain, Z.chainBoundary_eq_zero, map_zero], action_finite D hF hf hfF Z⟩

end Finite

variable [MulAction Unit Unit]

/-- Property. For the trivial group the class of the action does not depend on the data: every
universal data give every closed oriented three-manifold the action nought modulo the integers,
also those with a cochain that is not integral. -/
theorem action_trivial_group (D : UniversalData (𝓡 0) Unit (id : Unit → Unit) 0) {X : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {o : Manifold.Orientation (𝓡 3) X} {F : (bundle X).E → D.bundle.E}
    (hF : F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := D.IP) (IQ := 𝓡 3) (Q := bundle X)
      D.connection 0)
    {f : X → D.B} (hf : ContMDiff (𝓡 3) D.IB ∞ f)
    (hfF : ∀ q, f ((bundle X).proj q) = D.bundle.proj (F q))
    (x : Manifold.SmoothFundamentalCycle o 3) :
    (D.cochain (Manifold.pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) = 0 := by
  cases isEmpty_or_nonempty X with
  | inl => simp [Manifold.smoothChain_eq_zero x.chain]
  | inr hX =>
    obtain ⟨x₀⟩ := hX
    set p := F x₀
    have hc : (fun _ => p) ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := D.IP) (IQ := 𝓡 3)
        (Q := bundle X) D.connection 0 :=
      ⟨contMDiff_const, fun g _ => (one_smul _ p).symm,
        fun _ => ContinuousLinearMap.ext fun _ =>
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
    rw [D.coe_cochain_pushChain_eq (isConnection X (𝓡 3)) hF hc hf
      (contMDiff_const (c := D.bundle.proj p)) hfF (fun _ => rfl) x x]
    obtain ⟨n, hn⟩ := cochain_const D (D.bundle.proj p)
    induction x.chain using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => rw [map_add, map_add, AddCircle.coe_add, hc, hd, add_zero]
    | single σ m =>
      rw [Manifold.pushChain_single, ← Finsupp.smul_single_one, map_zsmul,
        show σ.map (contMDiff_const (c := D.bundle.proj p)) =
          Manifold.SmoothSimplex.const D.IB D.B 3 (D.bundle.proj p) from Subtype.ext rfl, hn]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m * n, by simp⟩

/-- Universal data exist: for the trivial group, with a cochain that is not integral. -/
theorem exists_universalData :
    ∃ D : UniversalData (𝓡 0) Unit (id : Unit → Unit) 0,
      ∃ C, D.cochain C = 1 / 4 := by
  refine ⟨data (1 / 4), Finsupp.single (⟨fun x => x.1 1, Set.univ, fun x => x 1, isOpen_univ,
    Set.subset_univ _, (contDiff_apply ℝ ℝ (1 : Fin 4)).contMDiff.contMDiffOn, fun _ => rfl⟩ :
      Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3) 1, ?_⟩
  show edgeCochain (1 / 4) _ = _
  simp only [edgeCochain, LinearMap.toAddMonoidHom_coe]
  erw [Finsupp.linearCombination_single]
  simp

/-- Universal data may have a cocycle that does not vanish, such as the coboundary of the
constant cochain one. -/
theorem exists_universalData_cocycle :
    ∃ D : UniversalData (𝓡 0) Unit (id : Unit → Unit) 0, ∃ b : D.B,
      D.cocycle.1 (Finsupp.single (Manifold.SmoothSimplex.const D.IB D.B 4 b) 1) = 1 := by
  let ψ : (Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 →₀ ℤ) →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun _ => (1 : ℤ)
  refine ⟨{ data 0 with
    cocycle := ⟨ψ ∘ₗ Manifold.chainBoundary 3, ?_⟩
    cocycle_class := ?_
    cochain := -((Int.castAddHom ℝ).comp ψ.toAddMonoidHom)
    cochain_boundary := ?_ }, (0 : ℝ), ?_⟩
  · refine LinearMap.mem_ker.2 (LinearMap.ext fun C => ?_)
    show ψ (Manifold.chainBoundary 3 (Manifold.chainBoundary 4 C)) = 0
    rw [Manifold.chainBoundary_chainBoundary, map_zero]
  · obtain ⟨γ, hγ, α, hα, hc⟩ := (data 0).cocycle_class
    refine ⟨γ, hγ, α, hα, ?_⟩
    have hψ : ψ ∘ₗ Manifold.chainBoundary 3 ∈ Manifold.smoothCoboundaries 𝓘(ℝ, ℝ) ℝ 3 := ⟨ψ, rfl⟩
    convert Submodule.add_mem _ hψ hc using 1
    ext
    simp [sub_eq_add_neg]
  · intro C
    simp [Manifold.chainIntegral_zero]
  · show ψ (Manifold.chainBoundary 3 (Finsupp.single _ 1)) = 1
    rw [Manifold.chainBoundary_single, Fin.sum_univ_five]
    simp [ψ, Finsupp.linearCombination_single]

/-- For the trivial group the zero form is the form of the zero level. -/
theorem isFormOfLevel_zero :
    IsFormOfLevel (𝓡 0) Unit (id : Unit → Unit) 0 (0 : LieGroup.invariantForms (𝓡 0) Unit 2) :=
  (data 0).isFormOfLevel

/-- The base of universal data of the trivial group has a point. -/
theorem nonempty_base (D : UniversalData (𝓡 0) Unit (id : Unit → Unit) 0) : Nonempty D.B := by
  obtain ⟨F, -⟩ := D.exists_connectionMap (IX := 𝓡 0) (X := EuclideanSpace ℝ (Fin 0)) (by simp [HasDimensionAtMost])
    (IQ := 𝓡 0) (bundle (EuclideanSpace ℝ (Fin 0))) (isSmooth _ (𝓡 0)) 0 (isConnection _ (𝓡 0))
  exact ⟨D.bundle.proj (F 0)⟩

/-- For the trivial group the base of universal data is connected: two of its points are classifying
maps over the point, and a homotopy between them is a path. -/
theorem preconnectedSpace_base (D : UniversalData (𝓡 0) Unit (id : Unit → Unit) 0) :
    PreconnectedSpace D.B := by
  have hs : ∀ (g : Unit) (p : D.bundle.E), op g • p = p := fun g p => one_smul _ p
  have hc : ∀ p : D.bundle.E, (fun _ => p) ∈ PrincipalBundle.connectionMaps (I := 𝓡 0)
      (IP := D.IP) (IQ := 𝓡 0) (Q := bundle (EuclideanSpace ℝ (Fin 0))) D.connection 0 :=
    fun p => ⟨contMDiff_const, fun g _ => (hs g p).symm,
      fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  refine preconnectedSpace_iff_connectedComponent.2 fun x => Set.eq_univ_of_forall fun y => ?_
  obtain ⟨p, rfl⟩ := D.bundle.surjective_proj x
  obtain ⟨r, rfl⟩ := D.bundle.surjective_proj y
  obtain ⟨K, hK, h0, h1⟩ := D.exists_homotopy (IX := 𝓡 0) (X := EuclideanSpace ℝ (Fin 0))
    (by simp [HasDimensionAtMost]) (IQ := 𝓡 0) (bundle (EuclideanSpace ℝ (Fin 0)))
    (isSmooth _ (𝓡 0)) 0 (isConnection _ (𝓡 0)) _ (hc p) _ (hc r)
  have hcont : Continuous fun t : ℝ => D.bundle.proj (K (t, (0 : EuclideanSpace ℝ (Fin 0)))) :=
    D.isSmooth.contMDiff_proj.continuous.comp
      (hK.1.continuous.comp (continuous_id.prodMk continuous_const))
  refine (isPreconnected_range hcont).subset_connectedComponent ⟨0, ?_⟩ ⟨1, ?_⟩
  · exact congrArg D.bundle.proj (h0 _)
  · exact congrArg D.bundle.proj (h1 _)

end

end ChernSimons.UniversalDataSanity
