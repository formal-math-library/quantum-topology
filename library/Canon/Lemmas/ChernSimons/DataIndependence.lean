/-
The Chern–Simons invariant does not depend on the universal data of a level.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.ChernSimons.DataIndependence.Difference
import Canon.Lemmas.ChernSimons.DataIndependence.Form
import Canon.Lemmas.ChernSimons.DataIndependence.Lift
import Canon.Lemmas.ChernSimons.DataIndependence.ProductCycles
import Canon.Lemmas.ChernSimons.DataIndependence.Stage
import Canon.Lemmas.ChernSimons.FormUnique
import Canon.Lemmas.ChernSimons.SurfaceCycles

/-!
# Independence of the universal data

The Chern–Simons invariant of a connection over a closed oriented three-manifold is computed from
universal data of the level: a universal bundle with connection, a cocycle and a cochain on its
base. It depends on the level and the connection alone.

## Main results

* `ChernSimons.UniversalData.cochain_pushChain_eq_of_level`: the values of the cochains of two
  universal data of one level on a three-cycle agree modulo the integers.
* `ChernSimons.UniversalData.isClosedActionValue_iff`: the Chern–Simons invariant is the same for
  both.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- Every chain of the base of a smooth bundle is the image of one of the total space. -/
theorem PrincipalBundle.IsSmooth.exists_pushChain_proj_eq {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {EX HX : Type}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X] {EP HP : Type}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
    (hP : P.IsSmooth IX I IP) {k : ℕ} (x : SmoothSimplex IX X k →₀ ℤ) :
    ∃ y : SmoothSimplex IP P.E k →₀ ℤ, pushChain hP.contMDiff_proj k y = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨c + d, map_add _ _ _⟩
  | single σ n =>
    obtain ⟨τ, rfl⟩ := hP.exists_simplex_lift σ
    exact ⟨Finsupp.single τ n, pushChain_single _ _ _⟩

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D D' : UniversalData I G ξ lam)

/-- Universal data of one level have one invariant form. -/
theorem form_eq : D.form = D'.form := by
  have := D.compactSpaceG
  have := I.t1Space G
  exact D.isFormOfLevel.eq D'.isFormOfLevel

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hA : P.IsConnection I IP hP A)
  {F : P.E → D.bundle.E} (hF : F ∈ PrincipalBundle.connectionMaps D.connection A)
  {F' : P.E → D'.bundle.E} (hF' : F' ∈ PrincipalBundle.connectionMaps D'.connection A)

include hA in
/-- On the three-chains of the product of the two bundles there is a real function that vanishes on
boundaries, does not change when a simplex is moved along the orbits, and modulo the integers is the
difference of the two cochains on the images of chains of a bundle with connection. -/
theorem exists_cocycle :
    ∃ T : (SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3 →₀ ℤ) →+ ℝ,
      (∀ τ τ' : SmoothSimplex (D.IP.prod D'.IP) (D.bundle.E × D'.bundle.E) 3,
        (∀ x, ∃ g : G, τ'.1 x = op g • τ.1 x) →
          T (Finsupp.single τ' 1) = T (Finsupp.single τ 1)) ∧
      (∀ w, T (chainBoundary 3 w) = 0) ∧
      ∀ c : SmoothSimplex IP P.E 3 →₀ ℤ,
        (T (pushChain (hF.1.prodMk hF'.1) 3 c) : AddCircle (1 : ℝ)) =
          D.cochain (pushChain (D.isSmooth.contMDiff_proj.comp hF.1) 3 c) -
            D'.cochain (pushChain (D'.isSmooth.contMDiff_proj.comp hF'.1) 3 c) := by
  obtain ⟨T, hTg, hTb, hT⟩ := D.exists_difference D'
  let η := DataIndependence.differenceForm (k := 1) D.isConnection D'.isConnection D.form
  refine ⟨T - (chainIntegral (D.IP.prod D'.IP) η).toAddMonoidHom, fun τ τ' h => ?_, fun w => ?_,
    fun c => ?_⟩
  · show T _ - chainIntegral _ η _ = T _ - chainIntegral _ η _
    rw [hTg τ τ' h, chainIntegral_single, chainIntegral_single]
    exact congrArg (fun r => _ - ((1 : ℤ) : ℝ) * r) (DataIndependence.integral_differenceForm_smul
      (k := 1) D.isConnection D'.isConnection D.form h)
  · show T _ - chainIntegral _ η _ = 0
    rw [hTb, sub_eq_zero]
    exact (DataIndependence.chainIntegral_differenceForm_chainBoundary (k := 1) D.isConnection
      D'.isConnection D.form D.pullback_chernWeilForm
      (D.form_eq D' ▸ D'.pullback_chernWeilForm) w).symm
  · show ((T _ - chainIntegral _ η _ : ℝ) : AddCircle (1 : ℝ)) = _
    rw [chainIntegral_pushChain, DataIndependence.pullback_differenceForm_eq_zero (k := 1)
      D.isConnection D'.isConnection D.form hA hF hF', chainIntegral_zero, sub_zero, hT,
      pushChain_pushChain, pushChain_pushChain]

include hA hF hF' in
/-- The values of the two cochains on a three-cycle agree modulo the integers, if the bundle has an
injective map to one whose base has no real cohomology classes that are nonzero on the cycle. -/
theorem cochain_pushChain_eq_of_stage {f : X → D.B} (hf : ContMDiff IX D.IB ∞ f)
    (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F p)) {f' : X → D'.B} (hf' : ContMDiff IX D'.IB ∞ f')
    (hfF' : ∀ p, f' (P.proj p) = D'.bundle.proj (F' p))
    {EC HC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
    [IsManifold IC ∞ C] {EV HV : Type} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
    [TopologicalSpace HV] {IV : ModelWithCorners ℝ EV HV} {V : PrincipalBundle.{0} G C}
    [ChartedSpace HV V.E] [IsManifold IV ∞ V.E] (hV : V.IsSmooth IC I IV) {Φ : P.E → V.E}
    (hΦ : ContMDiff IP IV ∞ Φ) (hΦG : ∀ (g : G) p, Φ (op g • p) = op g • Φ p) {φ : X → C}
    (hφ : ContMDiff IX IC ∞ φ) (hinj : Function.Injective φ)
    (hφΦ : ∀ p, φ (P.proj p) = V.proj (Φ p)) {x : SmoothSimplex IX X 3 →₀ ℤ}
    (hx : chainBoundary 2 x = 0)
    (hxU : ∀ U : (SmoothSimplex IC C 3 →₀ ℤ) →+ ℝ, (∀ w, U (chainBoundary 3 w) = 0) →
      U (pushChain hφ 3 x) = 0) :
    (D.cochain (pushChain hf 3 x) : AddCircle (1 : ℝ)) = D'.cochain (pushChain hf' 3 x) := by
  obtain ⟨T, hTg, hTb, hT⟩ := D.exists_cocycle D' hA hF hF'
  obtain ⟨y, rfl⟩ := hP.exists_pushChain_proj_eq x
  have hΦinj : Function.Injective Φ := fun p q h => by
    obtain ⟨g, rfl⟩ := P.exists_smul_eq (hinj ((hφΦ p).trans ((congrArg V.proj h).trans
      (hφΦ q).symm)))
    rw [V.eq_one_of_smul_eq ((hΦG g p).symm.trans h.symm), op_one, one_smul]
  obtain ⟨e⟩ := D.nonempty_total
  obtain ⟨e'⟩ := D'.nonempty_total
  have : Nonempty (D.bundle.E × D'.bundle.E) := ⟨(e, e')⟩
  have hact : ContMDiff ((D.IP.prod D'.IP).prod I) (D.IP.prod D'.IP) ∞
      fun q : (D.bundle.E × D'.bundle.E) × G => op q.2 • q.1 :=
    (D.isSmooth.contMDiff_smul.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      contMDiff_snd)).prodMk (D'.isSmooth.contMDiff_smul.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
  obtain ⟨U, hU, hUT⟩ := hV.exists_functional_descent (D.hasSmoothExtensions_prod D') hact hΦ
    (hF.1.prodMk hF'.1) hΦinj hΦG (fun g p => Prod.ext (hF.2.1 g p) (hF'.2.1 g p)) T
    (fun c hc => D.map_eq_zero_of_chainBoundary_eq_zero D' hTb hc) fun ν ν' h => (hTg ν ν' h).symm
  have hy : pushChain (hV.contMDiff_proj.comp hΦ) 3 y =
      pushChain hφ 3 (pushChain hP.contMDiff_proj 3 y) := by
    rw [pushChain_pushChain]
    exact pushChain_congr _ _ (fun p => (hφΦ p).symm) 3 y
  have h0 := hUT y (by rw [hy, chainBoundary_pushChain, hx, map_zero])
  rw [hy, hxU U hU] at h0
  have h := hT y
  rw [← h0, AddCircle.coe_zero] at h
  refine Eq.trans ?_ ((sub_eq_zero.1 h.symm).trans ?_)
  · rw [pushChain_pushChain, pushChain_congr _ (D.isSmooth.contMDiff_proj.comp hF.1) hfF]
  · rw [pushChain_pushChain, pushChain_congr _ (D'.isSmooth.contMDiff_proj.comp hF'.1) hfF']

variable [FiniteDimensional ℝ EX] [T2Space X] [CompactSpace X]

include hA hF hF' in
/-- **Independence of the universal data**, on three-cycles: the cochains of two universal data of
one level have the same values, modulo the integers, on the images of a three-cycle of the base
of a connection. -/
theorem cochain_pushChain_eq_of_level {f : X → D.B} (hf : ContMDiff IX D.IB ∞ f)
    (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F p)) {f' : X → D'.B} (hf' : ContMDiff IX D'.IB ∞ f')
    (hfF' : ∀ p, f' (P.proj p) = D'.bundle.proj (F' p)) {x : SmoothSimplex IX X 3 →₀ ℤ}
    (hx : chainBoundary 2 x = 0) :
    (D.cochain (pushChain hf 3 x) : AddCircle (1 : ℝ)) = D'.cochain (pushChain hf' 3 x) := by
  have := D.compactSpaceG
  have := I.t1Space G
  have := IX.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HX X
  obtain ⟨EC, HC, C, EV, HV, _, _, _, IC, _, _, _, V, _, _, _, IV, _, _, φ, hφ, Φ, hV, hΦ, hinj,
    hΦG, hφΦ, hU⟩ := Universal.exists_injective_bundleMap hA
  exact cochain_pushChain_eq_of_stage D D' hA hF hF' hf hfF hf' hfF' hV hΦ hΦG hφ hinj hφΦ hx
    fun U hU₀ => hU U hU₀ x hx

include hA in
/-- **The Chern–Simons invariant depends only on the level and the connection**: two universal data
of one level give the same value for a connection over a closed oriented three-manifold. -/
theorem isClosedActionValue_iff (hdim : Module.finrank ℝ EX = 3) (o : Orientation IX X)
    (CS : AddCircle (1 : ℝ)) :
    D.IsClosedActionValue o A CS ↔ D'.IsClosedActionValue o A CS := by
  have := IX.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HX X
  have key : ∀ D D' : UniversalData I G ξ lam, D.IsClosedActionValue o A CS →
      D'.IsClosedActionValue o A CS := by
    rintro D D' ⟨hbd, ⟨F, x, f, hf, hfF⟩, h⟩
    have : BoundarylessManifold IX X := ModelWithCorners.Boundaryless.of_boundary_eq_empty hbd
    obtain ⟨F₀, hF₀⟩ := D'.exists_connectionMap IX (show Module.finrank ℝ EX ≤ 4 by omega) IP P hP A
      hA
    obtain ⟨f₀, hf₀, hfF₀⟩ := hP.exists_baseMap D'.isSmooth hF₀.1 hF₀.2.1
    refine ⟨hbd, ⟨⟨F₀, hF₀⟩, x, f₀, hf₀, hfF₀⟩, fun F' x f' hf' hfF' => ?_⟩
    rw [← h F x f hf hfF]
    exact (cochain_pushChain_eq_of_level D D' hA F.2 F'.2 hf hfF hf' hfF'
      x.chainBoundary_eq_zero).symm
  exact ⟨key D D', key D' D⟩

end ChernSimons.UniversalData

end
