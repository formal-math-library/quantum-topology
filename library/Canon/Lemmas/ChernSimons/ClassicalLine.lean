/-
The transition phases of classical Chern–Simons theory on a closed surface.
-/
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Gauge.CylinderTransition
import Canon.Lemmas.Gauge.UniversalCylinder
import Canon.Lemmas.LinearAlgebra.TransitionLine

/-!
# Phases of paths of classifying maps

For universal data and a connection on a bundle over a closed surface, classifying maps exist and
are joined by paths, loops have phase one, and the phases of paths, also with a change of the
fundamental cycle, compose.  Hence the transforming functions form lines spanned by functions of
modulus one.

## Main results

* `ChernSimons.UniversalData.exists_path`
* `ChernSimons.UniversalData.productPhase_loop`
* `ChernSimons.UniversalData.exists_lineAt_generator`
* `ChernSimons.UniversalData.exists_line_generator`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The cochain reduced modulo the integers has the form as coboundary. -/
theorem cochain_mod_boundary (C : SmoothSimplex D.IB D.B 4 →₀ ℤ) :
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp D.cochain (chainBoundary 3 C) =
      (chainIntegral D.IB D.chernWeilForm C : AddCircle (1 : ℝ)) := by
  show ((D.cochain (chainBoundary 3 C) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [D.cochain_boundary, AddCircle.coe_sub, sub_eq_self]
  exact AddCircle.coe_eq_zero_iff (1 : ℝ) |>.2 ⟨D.cocycle.1 C, by simp⟩

/-- The phase of a chain is the phase of the reduced cochain. -/
theorem cochainPhase_eq (C : SmoothSimplex D.IB D.B 3 →₀ ℤ) :
    D.cochainPhase C = (AddCircle.toCircle
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp D.cochain C) : ℂ) :=
  rfl

/-- Phases have modulus one. -/
theorem norm_cochainPhase (C : SmoothSimplex D.IB D.B 3 →₀ ℤ) : ‖D.cochainPhase C‖ = 1 :=
  Circle.norm_coe _

/-- The phase of the zero chain is one. -/
theorem cochainPhase_zero : D.cochainPhase 0 = 1 := by
  simp [cochainPhase]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth (𝓡 2) I IQ}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} (hA : Q.IsConnection I IQ hQ A)

include hA

/-- Classifying maps exist. -/
theorem connectionMaps_nonempty : (PrincipalBundle.connectionMaps D.connection A).Nonempty := by
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Y
  exact D.exists_connectionMap (𝓡 2) (show Module.finrank ℝ _ ≤ 4 by simp) IQ Q hQ A hA

/-- Two classifying maps are joined by a path with a smooth map of bases. -/
theorem exists_path (F₀ F₁ : PrincipalBundle.connectionMaps D.connection A) :
    ∃ (K : ℝ × Q.E → D.bundle.E) (k : ℝ × Y → D.B),
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k ∧
      (∀ q, K (0, q) = F₀.1 q) ∧ (∀ q, K (1, q) = F₁.1 q) ∧
      ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)) := by
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Y
  obtain ⟨K, hK, h0, h1⟩ := D.exists_homotopy (𝓡 2) (show Module.finrank ℝ _ ≤ 3 by simp) IQ Q hQ A
    hA F₀.1 F₀.2 F₁.1 F₁.2
  obtain ⟨k, hk, hkK⟩ := hQ.exists_baseMap_prod D.isSmooth hK.1 hK.2.1
  exact ⟨K, k, hK, hk, h0, h1, hkK⟩

omit [CompactSpace Y] in
/-- The universal data give the family of maps of `ℂ × Q` and the homotopies over lines and
circles. -/
theorem exists_families [SecondCountableTopology Y] :
    (∃ L : ℂ × Q.E → D.bundle.E, PrincipalBundle.PullsBackToProd 𝓘(ℝ, ℂ) D.connection A L) ∧
    (∀ L L' : Circle × Q.E → D.bundle.E,
      PrincipalBundle.PullsBackToProd (𝓡 1) D.connection A L →
      PrincipalBundle.PullsBackToProd (𝓡 1) D.connection A L' →
      ∃ T : (ℝ × Circle) × Q.E → D.bundle.E,
        PrincipalBundle.PullsBackToProd (𝓘(ℝ, ℝ).prod (𝓡 1)) D.connection A T ∧
          (∀ z q, T ((0, z), q) = L (z, q)) ∧ ∀ z q, T ((1, z), q) = L' (z, q)) ∧
    ∀ L L' : ℝ × Q.E → D.bundle.E,
      PrincipalBundle.PullsBackToProd 𝓘(ℝ, ℝ) D.connection A L →
      PrincipalBundle.PullsBackToProd 𝓘(ℝ, ℝ) D.connection A L' →
      ∃ T : (ℝ × ℝ) × Q.E → D.bundle.E,
        PrincipalBundle.PullsBackToProd (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) D.connection A T ∧
          (∀ z q, T ((0, z), q) = L (z, q)) ∧ ∀ z q, T ((1, z), q) = L' (z, q) := by
  refine ⟨PrincipalBundle.exists_plane_of_universal hA
    (fun R _ _ hR C hC hd => D.exists_connectionMap _ hd _ R hR C hC) (by simp),
    fun L L' hL hL' => PrincipalBundle.exists_homotopy_prod_of_universal (IX := 𝓡 1) (X := Circle)
      hA (fun R _ _ hR C hC hd F F' hF hF' =>
        D.exists_homotopy _ hd _ R hR C hC F hF F' hF') (by simp) hL hL',
    fun L L' hL hL' => PrincipalBundle.exists_homotopy_prod_of_universal (IX := 𝓘(ℝ, ℝ)) (X := ℝ)
      hA (fun R _ _ hR C hC hd F F' hF hF' =>
        D.exists_homotopy _ hd _ R hR C hC F hF F' hF') (by simp) hL hL'⟩

/-- A loop of classifying maps has phase one. -/
theorem productPhase_loop {K : Circle × Q.E → D.bundle.E}
    (hK : PrincipalBundle.IsConnectionFamily (𝓡 1) D.connection A K) {k : Circle × Y → D.B}
    (hk : ContMDiff ((𝓡 1).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)))
    {s : SmoothSimplex (𝓡 1) Circle 1 →₀ ℤ} (hs : chainBoundary 0 s = 0)
    {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    D.productPhase hk s y = 1 := by
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Y
  obtain ⟨hplane, hcircle, -⟩ := D.exists_families hA
  rw [productPhase, cochainPhase_eq, PrincipalBundle.cochain_circle_cylinder_eq_zero
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) < 4 by simp) D.isSmooth hQ D.isConnection
    D.pullback_chernWeilForm D.cochain_mod_boundary hplane hcircle hK hk hkK hs hy]
  simp

/-- A closed path has phase one. -/
theorem cylinderPhase_closed {K : ℝ × Q.E → D.bundle.E}
    (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K)
    (hclosed : ∀ q, K (0, q) = K (1, q)) {k : ℝ × Y → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)))
    {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    D.cylinderPhase hk y = 1 := by
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Y
  obtain ⟨hplane, hcircle, -⟩ := D.exists_families hA
  rw [cylinderPhase, productPhase, cochainPhase_eq, PrincipalBundle.cochain_closed_cylinder_eq_zero
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) < 4 by simp) D.isSmooth hQ D.isConnection
    D.pullback_chernWeilForm D.cochain_mod_boundary hplane hcircle hK hclosed hk hkK hy]
  simp

/-- The phases of the sides of a triangle of paths, with changes of the cycle, compose. -/
theorem transitionPhase_mul {K J M : ℝ × Q.E → D.bundle.E}
    (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K)
    (hJ : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A J)
    (hM : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A M)
    (e₀ : ∀ q, K (0, q) = M (0, q)) (e₁ : ∀ q, K (1, q) = J (0, q))
    (e₂ : ∀ q, J (1, q) = M (1, q)) {k j m : ℝ × Y → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k) (hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ j)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ m)
    (hkK : ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)))
    (hjJ : ∀ t q, j (t, Q.proj q) = D.bundle.proj (J (t, q)))
    (hmM : ∀ t q, m (t, Q.proj q) = D.bundle.proj (M (t, q)))
    {y y' y'' : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0)
    {u v w : SmoothSimplex (𝓡 2) Y 3 →₀ ℤ} (hu : chainBoundary 2 u = y' - y)
    (hv : chainBoundary 2 v = y'' - y') (hw : chainBoundary 2 w = y'' - y) :
    D.cylinderPhase hm y * D.cochainPhase (pushChain (f := fun x => m (1, x))
        (hm.comp (contMDiff_const.prodMk contMDiff_id)) 3 w) =
      D.cylinderPhase hk y * D.cochainPhase (pushChain (f := fun x => k (1, x))
          (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 u) *
        (D.cylinderPhase hj y' * D.cochainPhase (pushChain (f := fun x => j (1, x))
          (hj.comp (contMDiff_const.prodMk contMDiff_id)) 3 v)) := by
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Y
  obtain ⟨hplane, hcircle, hline⟩ := D.exists_families hA
  simp only [cylinderPhase, productPhase, cochainPhase_eq, ← Circle.coe_mul,
    ← AddCircle.toCircle_add]
  rw [PrincipalBundle.cochain_transition_add D.cochain_mod_boundary
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) < 4 by simp) D.isSmooth hQ D.isConnection
    D.pullback_chernWeilForm hplane hcircle hline hK hJ hM e₀ e₁ e₂ hk hj hm hkK hjJ hmM
    exists_chainBoundary_eq_surface hy hu hv hw]

/-- The line at a cycle is spanned by a function of modulus one. -/
theorem exists_lineAt_generator {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ}
    (hy : chainBoundary 1 y = 0) :
    ∃ u ∈ D.lineAt A y, (∀ F, ‖u F‖ = 1) ∧ ∀ σ ∈ D.lineAt A y, ∃ c : ℂ, σ = c • u := by
  have := (D.connectionMaps_nonempty hA).to_subtype
  let R : PrincipalBundle.connectionMaps D.connection A →
      PrincipalBundle.connectionMaps D.connection A → Type :=
    fun a b => {p : (ℝ × Q.E → D.bundle.E) × (ℝ × Y → D.B) //
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A p.1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ p.2 ∧
      (∀ q, p.1 (0, q) = a.1 q) ∧ (∀ q, p.1 (1, q) = b.1 q) ∧
      ∀ t q, p.2 (t, Q.proj q) = D.bundle.proj (p.1 (t, q))}
  obtain ⟨u, hu, hur, hspan⟩ := Complex.exists_transition_generator (R := R)
    (t := fun r => D.cylinderPhase r.2.2.1 y)
    (fun a b => by
      obtain ⟨K, k, h⟩ := D.exists_path hA a b
      exact ⟨⟨(K, k), h⟩⟩)
    (fun _ _ _ => D.norm_cochainPhase _)
    (fun a b c r r' r'' => by
      have h := D.transitionPhase_mul hA r.2.1 r'.2.1 r''.2.1
        (fun q => by rw [r.2.2.2.1, r''.2.2.2.1])
        (fun q => by rw [r.2.2.2.2.1, r'.2.2.2.1])
        (fun q => by rw [r'.2.2.2.2.1, r''.2.2.2.2.1])
        r.2.2.1 r'.2.2.1 r''.2.2.1 r.2.2.2.2.2 r'.2.2.2.2.2 r''.2.2.2.2.2 hy
        (u := 0) (v := 0) (w := 0) (y' := y) (y'' := y) (by simp) (by simp) (by simp)
      simpa [cochainPhase_zero] using h)
  exact ⟨u, fun F₀ F₁ K hK h0 h1 k hk hkK => hur F₀ F₁ ⟨(K, k), hK, hk, h0, h1, hkK⟩, hu,
    fun σ hσ => hspan σ fun a b r =>
      hσ a b r.1.1 r.2.1 r.2.2.2.1 r.2.2.2.2.1 r.1.2 r.2.2.1 r.2.2.2.2.2⟩

omit hA [T2Space Y] [CompactSpace Y] [IsManifold IQ ∞ Q.E] in
/-- The transformation rule of a section of the line along a path and a change of cycle. -/
theorem line_apply_eq {o : Orientation (𝓡 2) Y}
    {σ : PrincipalBundle.connectionMaps D.connection A → SmoothFundamentalCycle o 2 → ℂ}
    (hσ : σ ∈ D.line o A) {F₀ F₁ : PrincipalBundle.connectionMaps D.connection A}
    {K : ℝ × Q.E → D.bundle.E}
    (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K)
    (h0 : ∀ q, K (0, q) = F₀.1 q) (h1 : ∀ q, K (1, q) = F₁.1 q) {k : ℝ × Y → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)))
    {y y' : SmoothFundamentalCycle o 2} {w : SmoothSimplex (𝓡 2) Y 3 →₀ ℤ}
    (hw : chainBoundary 2 w = y'.chain - y.chain) :
    σ F₁ y' = D.cylinderPhase hk y.chain * D.cochainPhase (pushChain (f := fun x => k (1, x))
      (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 w) * σ F₀ y := by
  rw [hσ.2 F₁ y y' w hw (fun x => k (1, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id))
    fun q => by rw [hkK, h1], mul_comm (D.cylinderPhase hk _) _, mul_assoc]
  exact congrArg _ (hσ.1 y F₀ F₁ K hK h0 h1 k hk hkK)

/-- The line of a surface is spanned by a section of modulus one. -/
theorem exists_line_generator (o : Orientation (𝓡 2) Y) :
    ∃ u ∈ D.line o A, (∀ F y, ‖u F y‖ = 1) ∧ ∀ σ ∈ D.line o A, ∃ c : ℂ, σ = c • u := by
  have := (D.connectionMaps_nonempty hA).to_subtype
  have := SmoothFundamentalCycle.nonempty_surface o
  let R : PrincipalBundle.connectionMaps D.connection A × SmoothFundamentalCycle o 2 →
      PrincipalBundle.connectionMaps D.connection A × SmoothFundamentalCycle o 2 → Type :=
    fun a b => {p : (ℝ × Q.E → D.bundle.E) × (ℝ × Y → D.B) × (SmoothSimplex (𝓡 2) Y 3 →₀ ℤ) //
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A p.1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ p.2.1 ∧
      (∀ q, p.1 (0, q) = a.1.1 q) ∧ (∀ q, p.1 (1, q) = b.1.1 q) ∧
      (∀ t q, p.2.1 (t, Q.proj q) = D.bundle.proj (p.1 (t, q))) ∧
      chainBoundary 2 p.2.2 = b.2.chain - a.2.chain}
  obtain ⟨u, hu, hur, hspan⟩ := Complex.exists_transition_generator (R := R)
    (t := fun {a b} (r : R a b) => D.cylinderPhase r.2.2.1 a.2.chain *
      D.cochainPhase (pushChain (f := fun x => r.1.2.1 (1, x))
        (r.2.2.1.comp (contMDiff_const.prodMk contMDiff_id)) 3 r.1.2.2))
    (fun a b => by
      obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ := D.exists_path hA a.1 b.1
      obtain ⟨w, hw⟩ := a.2.exists_chainBoundary_eq_sub b.2
      exact ⟨⟨(K, k, w), hK, hk, h0, h1, hkK, hw⟩⟩)
    (fun a b r => by
      rw [norm_mul, cylinderPhase, productPhase, D.norm_cochainPhase, D.norm_cochainPhase,
        mul_one])
    (fun a b c r r' r'' => D.transitionPhase_mul hA r.2.1 r'.2.1 r''.2.1
      (fun q => by rw [r.2.2.2.1, r''.2.2.2.1])
      (fun q => by rw [r.2.2.2.2.1, r'.2.2.2.1])
      (fun q => by rw [r'.2.2.2.2.1, r''.2.2.2.2.1])
      r.2.2.1 r'.2.2.1 r''.2.2.1 r.2.2.2.2.2.1 r'.2.2.2.2.2.1 r''.2.2.2.2.2.1
      a.2.chainBoundary_eq_zero r.2.2.2.2.2.2 r'.2.2.2.2.2.2 r''.2.2.2.2.2.2)
  refine ⟨fun F y => u (F, y), ⟨fun y F₀ F₁ K hK h0 h1 k hk hkK => ?_,
    fun F y y' w hw f hf hfF => ?_⟩, fun F y => hu (F, y), fun σ hσ => ?_⟩
  · have h := hur (F₀, y) (F₁, y) ⟨(K, k, 0), hK, hk, h0, h1, hkK, by simp⟩
    simpa [cochainPhase_zero] using h
  · obtain ⟨hFsm, hFeq, hFA⟩ := F.2
    have hc : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A
        fun z : ℝ × Q.E => F.1 z.2 := by
      refine ⟨hFsm.comp contMDiff_snd, fun g _ q => hFeq g q, fun z => ?_⟩
      exact (comp_mfderiv_comp (hFsm.mdifferentiable (by simp))
        (contMDiff_snd.mdifferentiable (n := ∞) (by simp)) D.connection z).trans
        (congrArg (fun l : TangentSpace IQ z.2 →L[ℝ] GroupLieAlgebra I G => l ∘L _) (hFA z.2))
    have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ fun p : ℝ × Y => f p.2 := hf.comp contMDiff_snd
    have h := hur (F, y) (F, y')
      ⟨(fun z => F.1 z.2, fun p => f p.2, w), hc, hk, fun _ => rfl, fun _ => rfl,
        fun _ q => hfF q, hw⟩
    rw [D.cylinderPhase_closed hA hc (fun _ => rfl) hk (fun _ q => hfF q) y.chainBoundary_eq_zero,
      one_mul] at h
    exact h
  · obtain ⟨c, hc⟩ := hspan (fun p => σ p.1 p.2) fun a b r =>
      D.line_apply_eq hσ r.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2
    exact ⟨c, funext fun F => funext fun y => congrFun hc (F, y)⟩

end ChernSimons.UniversalData
