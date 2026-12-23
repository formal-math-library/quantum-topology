/-
The transition phases of classical Chern–Simons theory on a surface with a section over its
boundary.
-/
import Canon.Lemmas.ChernSimons.BorderedCycles
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.Gauge.RelativeCylinderValue

/-!
# Phases of paths relative to a section over the boundary

For universal data, a connection on a bundle over a compact oriented surface with boundary and a
section over the boundary, let `η` be a three-form on the universal total space that pulls back to
zero along the restrictions of families of classifying maps to the section, and `β` a homomorphism
on its two-chains with coboundary the projected cochain less the integral of `η`, modulo the
integers. The phases of paths, corrected by `β` on the section and with changes of the relative
fundamental cycle, compose, so the transforming functions are the multiples of one of modulus one.

## Main results

* `ChernSimons.UniversalData.bordered_exists_path`: classifying maps and paths between them.
* `ChernSimons.UniversalData.exists_bordered_generator`: the transforming functions form a line.
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex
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
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  {HY : Type} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] (hd : Module.finrank ℝ EY ≤ 2)
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth IY I IQ}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} (hA : Q.IsConnection I IQ hQ A)

include hd hA

/-- Classifying maps of a connection on a bundle over a manifold of dimension at most two exist,
and any two are joined by a path with a smooth map of bases. -/
theorem bordered_exists_path :
    (PrincipalBundle.connectionMaps D.connection A).Nonempty ∧
      ∀ F₀ F₁ : PrincipalBundle.connectionMaps D.connection A,
        ∃ (K : ℝ × Q.E → D.bundle.E) (k : ℝ × Y → D.B),
          PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K ∧
          ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k ∧
          (∀ q, K (0, q) = F₀.1 q) ∧ (∀ q, K (1, q) = F₁.1 q) ∧
          ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)) := by
  refine ⟨D.exists_connectionMap IY (show Module.finrank ℝ _ ≤ 4 by omega) IQ Q hQ A hA,
    fun F₀ F₁ => ?_⟩
  obtain ⟨K, hK, h0, h1⟩ := D.exists_homotopy IY (show Module.finrank ℝ _ ≤ 3 by omega) IQ Q hQ A
    hA F₀.1 F₀.2 F₁.1 F₁.2
  obtain ⟨k, hk, hkK⟩ := hQ.exists_baseMap_prod D.isSmooth hK.1 hK.2.1
  exact ⟨K, k, hK, hk, h0, h1, hkK⟩

/-- The universal data give the family of maps of `ℂ × Q` and the homotopies over lines and
circles, over a manifold of dimension at most two. -/
theorem bordered_exists_families :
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
    (fun R _ _ hR C hC hd => D.exists_connectionMap _ hd _ R hR C hC) hd,
    fun L L' hL hL' => PrincipalBundle.exists_homotopy_prod_of_universal (IX := 𝓡 1) (X := Circle)
      hA (fun R _ _ hR C hC hd F F' hF hF' =>
        D.exists_homotopy _ hd _ R hR C hC F hF F' hF') (by simp; omega) hL hL',
    fun L L' hL hL' => PrincipalBundle.exists_homotopy_prod_of_universal (IX := 𝓘(ℝ, ℝ)) (X := ℝ)
      hA (fun R _ _ hR C hC hd F F' hF hF' =>
        D.exists_homotopy _ hd _ R hR C hC F hF F' hF') (by simp; omega) hL hL'⟩

variable {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type} [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S] {j : S → Y} (hj : ContMDiff IS IY ∞ j)
  {sec : S → Q.E} (hsec : ContMDiff IS IQ ∞ sec) (hsecj : ∀ x, Q.proj (sec x) = j x)
  {η : (p : D.bundle.E) → TangentSpace D.IP p [⋀^Fin 3]→L[ℝ] ℝ}
  (hη : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    (IX : ModelWithCorners ℝ EX HX) {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (K : X × Q.E → D.bundle.E),
    PrincipalBundle.PullsBackToProd IX D.connection A K →
      Manifold.pullback (IX.prod IS) D.IP (fun w : X × S => K (w.1, sec w.2)) η = 0)
  {β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  (hβ : ∀ c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ, β (chainBoundary 2 c) =
    (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) : AddCircle (1 : ℝ)) -
      (chainIntegral D.IP η c : AddCircle (1 : ℝ)))
  (hY₃ : ∀ x : SmoothSimplex IY Y 3 →₀ ℤ, chainBoundary 2 x = 0 → ∃ w, chainBoundary 3 w = x)
  (hS₂ : ∀ x : SmoothSimplex IS S 2 →₀ ℤ, chainBoundary 1 x = 0 → ∃ v, chainBoundary 2 v = x)

include hsecj hη hβ hY₃ hS₂

/-- The phases of the sides of a triangle of paths, with changes of the relative cycle, compose. -/
theorem bordered_transitionPhase_mul {K J M : ℝ × Q.E → D.bundle.E}
    (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K)
    (hJ : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A J)
    (hM : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A M)
    (e₀ : ∀ q, K (0, q) = M (0, q)) (e₁ : ∀ q, K (1, q) = J (0, q))
    (e₂ : ∀ q, J (1, q) = M (1, q)) {k l m : ℝ × Y → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k) (hl : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ l)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ m)
    (hkK : ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)))
    (hlJ : ∀ t q, l (t, Q.proj q) = D.bundle.proj (J (t, q)))
    (hmM : ∀ t q, m (t, Q.proj q) = D.bundle.proj (M (t, q)))
    {y y' y'' : SmoothSimplex IY Y 2 →₀ ℤ} {z z' z'' : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0)
    {w w' w'' : SmoothSimplex IY Y 3 →₀ ℤ} {v v' v'' : SmoothSimplex IS S 2 →₀ ℤ}
    (hw : chainBoundary 2 w + pushChain hj 2 v = y' - y) (hv : chainBoundary 1 v = z' - z)
    (hw' : chainBoundary 2 w' + pushChain hj 2 v' = y'' - y') (hv' : chainBoundary 1 v' = z'' - z')
    (hw'' : chainBoundary 2 w'' + pushChain hj 2 v'' = y'' - y)
    (hv'' : chainBoundary 1 v'' = z'' - z) :
    D.cylinderPhase hm y * AddCircle.toCircle (β (pushChain
          (PrincipalBundle.contMDiff_comp_lift hsec hM.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) z))) *
        (D.cochainPhase (pushChain (f := fun x => m (1, x))
          (hm.comp (contMDiff_const.prodMk contMDiff_id)) 3 w'') *
        AddCircle.toCircle (β (pushChain (f := fun x => M (1, sec x))
          ((PrincipalBundle.contMDiff_comp_lift hsec hM.1).comp
            (contMDiff_const.prodMk contMDiff_id)) 2 v''))) =
      D.cylinderPhase hk y * AddCircle.toCircle (β (pushChain
            (PrincipalBundle.contMDiff_comp_lift hsec hK.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z))) *
          (D.cochainPhase (pushChain (f := fun x => k (1, x))
            (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 w) *
          AddCircle.toCircle (β (pushChain (f := fun x => K (1, sec x))
            ((PrincipalBundle.contMDiff_comp_lift hsec hK.1).comp
              (contMDiff_const.prodMk contMDiff_id)) 2 v))) *
        (D.cylinderPhase hl y' * AddCircle.toCircle (β (pushChain
            (PrincipalBundle.contMDiff_comp_lift hsec hJ.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z'))) *
          (D.cochainPhase (pushChain (f := fun x => l (1, x))
            (hl.comp (contMDiff_const.prodMk contMDiff_id)) 3 w') *
          AddCircle.toCircle (β (pushChain (f := fun x => J (1, sec x))
            ((PrincipalBundle.contMDiff_comp_lift hsec hJ.1).comp
              (contMDiff_const.prodMk contMDiff_id)) 2 v')))) := by
  obtain ⟨hplane, hcircle, hline⟩ := D.bordered_exists_families hd hA
  simp only [cylinderPhase, productPhase, cochainPhase_eq, ← Circle.coe_mul,
    ← AddCircle.toCircle_add]
  exact congrArg (fun a => ((AddCircle.toCircle a : Circle) : ℂ))
    (PrincipalBundle.cochain_pair_transition_add (show Module.finrank ℝ EY < 4 by omega) D.isSmooth
      hQ D.isConnection D.pullback_chernWeilForm hsec hsecj hj hη D.cochain_mod_boundary hβ hY₃ hS₂
      hplane hcircle hline hK hJ hM e₀ e₁ e₂ hk hl hm hkK hlJ hmM hy hz hw hv hw' hv' hw'' hv'')

/-- **The transforming functions form a line.** For a nonempty family `(y i, z i)` of relative
cycles, any two of which differ by a boundary and a chain of the curve, some function of modulus
one of a classifying map and an index transforms by the corrected phases and spans all such
functions. -/
theorem exists_bordered_generator {ι : Type} [Nonempty ι] {y : ι → SmoothSimplex IY Y 2 →₀ ℤ}
    {z : ι → SmoothSimplex IS S 1 →₀ ℤ} (hy : ∀ i, chainBoundary 1 (y i) = pushChain hj 1 (z i))
    (hz : ∀ i, chainBoundary 0 (z i) = 0)
    (hrel : ∀ i i', ∃ (w : SmoothSimplex IY Y 3 →₀ ℤ) (v : SmoothSimplex IS S 2 →₀ ℤ),
      chainBoundary 2 w + pushChain hj 2 v = y i' - y i ∧ chainBoundary 1 v = z i' - z i) :
    ∃ u : PrincipalBundle.connectionMaps D.connection A → ι → ℂ,
      (∀ F i, ‖u F i‖ = 1) ∧
      ∀ σ : PrincipalBundle.connectionMaps D.connection A → ι → ℂ,
        ((∀ (i i' : ι) (w : SmoothSimplex IY Y 3 →₀ ℤ) (v : SmoothSimplex IS S 2 →₀ ℤ),
          chainBoundary 2 w + pushChain hj 2 v = y i' - y i → chainBoundary 1 v = z i' - z i →
          ∀ (F₀ F₁ : PrincipalBundle.connectionMaps D.connection A) (K : ℝ × Q.E → D.bundle.E)
            (hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K),
            (∀ q, K (0, q) = F₀.1 q) → (∀ q, K (1, q) = F₁.1 q) →
          ∀ (k : ℝ × Y → D.B) (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ k),
            (∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q))) →
            σ F₁ i' = D.cylinderPhase hk (y i) * AddCircle.toCircle (β (pushChain
                  (PrincipalBundle.contMDiff_comp_lift hsec hK.1) 2
                  (crossOne 1 (Finsupp.single unitPath 1) (z i)))) *
                (D.cochainPhase (pushChain (f := fun x => k (1, x))
                  (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 w) *
                AddCircle.toCircle (β (pushChain (f := fun x => K (1, sec x))
                  ((PrincipalBundle.contMDiff_comp_lift hsec hK.1).comp
                    (contMDiff_const.prodMk contMDiff_id)) 2 v))) * σ F₀ i) ↔
          ∃ c : ℂ, σ = c • u) := by
  obtain ⟨hne, hpath⟩ := D.bordered_exists_path hd hA
  have := hne.to_subtype
  let R : PrincipalBundle.connectionMaps D.connection A × ι →
      PrincipalBundle.connectionMaps D.connection A × ι → Type :=
    fun a b => {p : (ℝ × Q.E → D.bundle.E) × (ℝ × Y → D.B) × (SmoothSimplex IY Y 3 →₀ ℤ) ×
        (SmoothSimplex IS S 2 →₀ ℤ) //
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A p.1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ p.2.1 ∧
      (∀ q, p.1 (0, q) = a.1.1 q) ∧ (∀ q, p.1 (1, q) = b.1.1 q) ∧
      (∀ t q, p.2.1 (t, Q.proj q) = D.bundle.proj (p.1 (t, q))) ∧
      chainBoundary 2 p.2.2.1 + pushChain hj 2 p.2.2.2 = y b.2 - y a.2 ∧
      chainBoundary 1 p.2.2.2 = z b.2 - z a.2}
  obtain ⟨u, hu, hur, hspan⟩ := Complex.exists_transition_generator (R := R)
    (t := fun {a b} (r : R a b) => D.cylinderPhase r.2.2.1 (y a.2) * AddCircle.toCircle (β
        (pushChain (PrincipalBundle.contMDiff_comp_lift hsec r.2.1.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) (z a.2)))) *
      (D.cochainPhase (pushChain (f := fun x => r.1.2.1 (1, x))
        (r.2.2.1.comp (contMDiff_const.prodMk contMDiff_id)) 3 r.1.2.2.1) *
      AddCircle.toCircle (β (pushChain (f := fun x => r.1.1 (1, sec x))
        ((PrincipalBundle.contMDiff_comp_lift hsec r.2.1.1).comp
          (contMDiff_const.prodMk contMDiff_id)) 2 r.1.2.2.2))))
    (fun a b => by
      obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ := hpath a.1 b.1
      obtain ⟨w, v, hw, hv⟩ := hrel a.2 b.2
      exact ⟨⟨(K, k, w, v), hK, hk, h0, h1, hkK, hw, hv⟩⟩)
    (fun a b r => by
      simp only [norm_mul, cylinderPhase, productPhase, D.norm_cochainPhase, Circle.norm_coe,
        mul_one])
    (fun a b c r r' r'' => D.bordered_transitionPhase_mul hd hA hj hsec hsecj hη hβ hY₃ hS₂
      r.2.1 r'.2.1 r''.2.1
      (fun q => by rw [r.2.2.2.1, r''.2.2.2.1])
      (fun q => by rw [r.2.2.2.2.1, r'.2.2.2.1])
      (fun q => by rw [r'.2.2.2.2.1, r''.2.2.2.2.1])
      r.2.2.1 r'.2.2.1 r''.2.2.1 r.2.2.2.2.2.1 r'.2.2.2.2.2.1 r''.2.2.2.2.2.1
      (hy a.2) (hz a.2) r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2 r'.2.2.2.2.2.2.1 r'.2.2.2.2.2.2.2
      r''.2.2.2.2.2.2.1 r''.2.2.2.2.2.2.2)
  refine ⟨fun F i => u (F, i), fun F i => hu (F, i), fun σ => ⟨fun hσ => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hspan (fun p => σ p.1 p.2) fun a b r =>
      hσ a.2 b.2 _ _ r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2 a.1 b.1 _ r.2.1 r.2.2.2.1 r.2.2.2.2.1 _
        r.2.2.1 r.2.2.2.2.2.1
    exact ⟨c, funext fun F => funext fun i => congrFun hc (F, i)⟩
  · rintro ⟨c, rfl⟩ i i' w v hw hv F₀ F₁ K hK h0 h1 k hk hkK
    have h := hur (F₀, i) (F₁, i') ⟨(K, k, w, v), hK, hk, h0, h1, hkK, hw, hv⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h]
    ring

end ChernSimons.UniversalData
