/-
Homology cobordism invariance of the involutive correction terms, from what it rests on.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.CobordismSymm
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.Integrality
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.LocalMapOfMap
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Intertwiners
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Sandwich
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.Integral
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.LocalMaps

/-!
# The invariance of `d̲` and `d̄` under homology cobordism, from its inputs

An absolute grading, vertices on admissible diagrams, one tower on `CF^∞`, integral degrees over
integral homology spheres and the degree zero of naturality maps and of conjugation involutions
being proved, the theorem follows from: the existence and uniqueness of naturality maps; and for
every homology cobordism, in one direction and at one pair of vertices, a chain map of degree zero
that commutes with the conjugation involutions up to homotopy and keeps one class from being
torsion.

## Main results

* `FurtherProofs.FloerNaturality.correctionTerms_eq_zero`: the three-sphere.
* `FurtherProofs.FloerNaturality.correctionTerms_eq`: the invariance.
* `FurtherProofs.FloerNaturality.involutiveCorrectionTerms_of_inputs`: the theorem from its
  inputs.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open HeegaardFloer FloerAnalysis StatementNotions
open FloerTheory FloerTheory.InvolutiveCobordism FurtherProofs.DInvariant.FloerTheory
open FurtherProofs.InvolutiveCobordism

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {deg : DegreeFamily}

/-- With one generator, in degree zero, the three correction terms are zero. -/
theorem correctionTerms_of_subsingleton
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {m : FloerVertex X Flavour.minus s} (hsub : Subsingleton m.diagram.Generator)
    (hne : (m.diagram.spinGenerators s).Nonempty)
    (h0 : ∀ x ∈ m.diagram.spinGenerators s, deg m.diagram x = 0)
    {gr : m.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : m.IsMinusGrading deg gr c) {ι : m.Chains →ₗ[ZMod 2] m.Chains}
    (hι : m.AreHomotopic m (ι ∘ₗ ι) LinearMap.id) (hι0 : m.HasDegree deg m 0 ι) :
    IsCorrectionTerm m.chainU m.chainDifferential gr (c + 2) 0 ∧
      Involutive.IsLowerCorrectionTerm m.chainU m.chainDifferential gr ι (c + 2) 0 ∧
      Involutive.IsUpperCorrectionTerm m.chainU m.chainDifferential gr ι (c + 2) 0 := by
  obtain ⟨hδ, hinj, top, hN, hval⟩ := exists_top_of_subsingleton hY hsub hne h0 h
  obtain rfl : ι = 1 := by
    refine eq_one_of_injective_degree hinj
      ((hasDegree_iff_self h ι).1 (by exact_mod_cast hι0)) ?_
    obtain ⟨-, -, K, -, hK⟩ := hι
    rw [hδ, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at hK
    exact hK
  have hU : Function.Injective m.chainU := lowerLevel_minus_injective
  rw [hδ, ← hval]
  exact correctionTerms_of_free hU hN (c + 2)

/-- **The correction terms of the three-sphere are zero.** -/
theorem correctionTerms_eq_zero (hX : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier)
    (S : HasNaturalityMaps Flavour.minus s) (hdeg : IsAbsoluteGrading deg)
    (σ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {n : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) {ι : n.Chains →ₗ[ZMod 2] n.Chains}
    (hι : IsConjugationInvolution n n ι) (hι0 : n.HasDegree deg n 0 ι) {dl d du : ℚ}
    (hl : Involutive.IsLowerCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) dl)
    (hd : IsCorrectionTerm n.chainU n.chainDifferential gr (c + 2) d)
    (hu : Involutive.IsUpperCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) du) :
    dl = 0 ∧ d = 0 ∧ du = 0 := by
  have hY := isRationalHomologySphere hX
  have hs := conj_eq_self X hX s
  have hint := fun (D : AnalyticDiagram X.orientation) hg x =>
    hasIntegralDegrees_of_isIntegralHomologySphere hdeg hX X.orientation D hg x
  -- compare with a vertex of one generator in degree zero
  obtain ⟨D, hbase, hg, hsub, hne, h0⟩ := exists_sphere_diagram X σ s
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D
  let m : FloerVertex X Flavour.minus s :=
    ⟨D, J, hbase, RationalGrading.isAdmissibleFor hY D _ s, hJ⟩
  obtain ⟨M, a, hM⟩ := hdeg.lifts D s hg
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY s)
  have h' := IsLiftedGrading.isMinusGrading (n := m) hM rfl h.2.1 hdeg fun e => absurd e hg.ne'
  obtain ⟨ι', hι', hι0'⟩ := exists_isConjugationInvolution_hasDegree_zero hdeg S hs h'
  obtain ⟨vd, vl, vu⟩ := correctionTerms_of_subsingleton hY hsub hne (h0 deg hdeg) h'
    (areHomotopic_id_of_isConjugationInvolution hs S hι' hι') hι0'
  obtain ⟨k, hk⟩ := exists_int_shift hX hint h
  obtain ⟨k', hk'⟩ := exists_int_shift hX hint h'
  obtain ⟨f, K, hf⟩ := exists_isLocalMap_of_isNaturalityMap hdeg hY hs S h h' (k := k - k')
    (by rw [hk, hk']; push_cast; ring) hι hι' hι0 hι0'
  obtain ⟨g, L, hg⟩ := exists_isLocalMap_of_isNaturalityMap hdeg hY hs S h' h (k := -(k - k'))
    (by rw [hk, hk']; push_cast; ring) hι' hι hι0' hι0
  obtain ⟨hιU, hιδ⟩ := (areHomotopic_of_isConjugationInvolution hs S hι hι).1
  obtain ⟨hιU', hιδ'⟩ := (areHomotopic_of_isConjugationInvolution hs S hι' hι').1
  have hU := commute_chainU hY h
  have hU' := commute_chainU hY h'
  have hsq := FloerTheory.GenericPaths.chainDifferential_mul_self n
  have hsq' := FloerTheory.GenericPaths.chainDifferential_mul_self m
  have hshift : c + 2 = a + 2 + ((k - k' : ℤ) : ℚ) := by rw [hk, hk']; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · exact ((Involutive.LocalMap.lowerCorrectionTerm_iff hU hU' hιU.symm hιU'.symm hιδ hιδ' hsq
      hsq' hf hg hshift).1 hl).unique vl
  · exact ((Involutive.LocalMap.correctionTerm_iff hU hU' hf.map_U hf.map_δ hg.map_U hg.map_δ
      hf.homogeneous hg.homogeneous hf.injective hg.injective hshift).1 hd).unique vd
  · exact ((Involutive.LocalMap.upperCorrectionTerm_iff hU hU' hιU.symm hιU'.symm hιδ hιδ' hsq
      hsq' hf hg hshift).1 hu).unique vu

/-- The minus complex at a graded vertex over a rational homology sphere has one tower. -/
theorem hasOneTower (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {n : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) : HasOneTower n.chainU n.chainDifferential := by
  obtain ⟨hsq, he⟩ := hasInfinityTower_of_mem (s := s)
    MirrorDegree.haveInfinityTowers hY n.mem_generic
  exact hasOneTower_vertex hY h ⟨LinearMap.ext hsq, he⟩

/-- **The correction terms of homology cobordant manifolds agree**, given intertwiners both ways. -/
theorem correctionTerms_eq {X' : BasedThreeManifold} {s' : X'.SpinClass}
    (hX : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier)
    (hX' : Manifold3.IsIntegralHomologySphere (𝓡 3) X'.carrier)
    (S : HasNaturalityMaps Flavour.minus s) (S' : HasNaturalityMaps Flavour.minus s')
    (hdeg : IsAbsoluteGrading deg) (hF : HasIntertwiner deg s s') (hG : HasIntertwiner deg s' s)
    {n : FloerVertex X Flavour.minus s} {m : FloerVertex X' Flavour.minus s'}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    {gr' : m.diagram.spinGenerators s' × Flavour.minus.levels → ℤ} {c' : ℚ}
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c')
    {ι : n.Chains →ₗ[ZMod 2] n.Chains} {ι' : m.Chains →ₗ[ZMod 2] m.Chains}
    (hι : IsConjugationInvolution n n ι) (hι' : IsConjugationInvolution m m ι')
    (hι0 : n.HasDegree deg n 0 ι) (hι0' : m.HasDegree deg m 0 ι') :
    (∀ d d', Involutive.IsLowerCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) d →
      Involutive.IsLowerCorrectionTerm m.chainU m.chainDifferential gr' ι' (c' + 2) d' → d = d') ∧
    ∀ d d', Involutive.IsUpperCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) d →
      Involutive.IsUpperCorrectionTerm m.chainU m.chainDifferential gr' ι' (c' + 2) d' →
        d = d' := by
  have hY := isRationalHomologySphere hX
  have hY' := isRationalHomologySphere hX'
  have hs := conj_eq_self X hX s
  have hs' := conj_eq_self X' hX' s'
  have tower := hasOneTower hY h
  have tower' := hasOneTower hY' h'
  obtain ⟨F, hF, x, hx, hFx⟩ := hF.exists_isIntertwiner hdeg hs hs' S S' h h'
  obtain ⟨G, hG, y, hy, hGy⟩ := hG.exists_isIntertwiner hdeg hs' hs S' S h' h
  obtain ⟨t, K, ht, hK⟩ := exists_isLocalMap_of_map hY hY' h h' tower tower' hι0 hι0' hF.chainMap
    (hF.natural ι ι' hι hι') hF.degree hx hFx
  obtain ⟨t', L, ht', hL⟩ := exists_isLocalMap_of_map hY' hY h' h tower' tower hι0' hι0 hG.chainMap
    (hG.natural ι' ι hι' hι) hG.degree hy hGy
  obtain ⟨hιU, hιδ⟩ := (areHomotopic_of_isConjugationInvolution hs S hι hι).1
  obtain ⟨hιU', hιδ'⟩ := (areHomotopic_of_isConjugationInvolution hs' S' hι' hι').1
  exact eq_of_isLocalMap (commute_chainU hY h) (commute_chainU hY' h') hιU.symm hιU'.symm hιδ hιδ'
    (FloerTheory.GenericPaths.chainDifferential_mul_self n)
    (FloerTheory.GenericPaths.chainDifferential_mul_self m) hK hL (by rw [ht]; ring)
    (by rw [ht']; ring)

/-- **The involutive correction terms are invariants of integral homology cobordism**, granted
naturality maps and, for every homology cobordism, an intertwiner.

Route: Hendricks and Manolescu, Proposition 5.4; naturality and the maps of cobordisms enter by the
hypotheses. -/
theorem involutiveCorrectionTerms_of_inputs
    (hsys : ∀ (X : BasedThreeManifold) (s : X.SpinClass),
      Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier → HasNaturalityMaps Flavour.minus s)
    (hmap : ∀ (X₀ X₁ : BasedThreeManifold) (s₀ : X₀.SpinClass) (s₁ : X₁.SpinClass),
      Manifold3.IsIntegralHomologySphere (𝓡 3) X₀.carrier →
      Manifold3.IsIntegralHomologySphere (𝓡 3) X₁.carrier →
      Manifold.AreHomologyCobordant ℤ X₀.orientation X₁.orientation →
      ∀ deg, IsAbsoluteGrading deg → HasIntertwiner deg s₀ s₁)
    (f : Flavour) (hf : f.levels = Set.Iio 0) :
      (∃ deg : DegreeFamily, IsAbsoluteGrading deg ∧
        ∀ (X : BasedThreeManifold) (s : X.SpinClass),
          Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier →
          ∀ n : FloerVertex X f s,
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            ∃ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c) ∧
      (∀ X : BasedThreeManifold, Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier →
        Nonempty (Unique X.SpinClass) ∧
        ∀ s : X.SpinClass, SmoothEulerStructure.conj s = s ∧
        (Nonempty (FloerVertex X f s) ∧
          ∀ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint →
            D.IsAdmissibleFor f s →
              ∃ n : FloerVertex X f s, n.diagram = D) ∧
        ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
          ∀ (n : FloerVertex X f s),
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            let U : Module.End (ZMod 2) (T →₀ ZMod 2) := n.chainU
            let δ : Module.End (ZMod 2) (T →₀ ZMod 2) := n.chainDifferential
            ∀ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c →
              Set.Finite (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
                torus (Set.range ∘ n.diagram.upper))) (n.diagram.spinGenerators s) ∧
              (∃ k : ℤ, c = k) ∧
              δ * δ = 0 ∧ U * δ = δ * U ∧ n.HasDegree deg n (-1) δ ∧
              (∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι) ∧
              ∀ ι : Module.End (ZMod 2) (T →₀ ZMod 2),
                IsConjugationInvolution n n ι → n.HasDegree deg n 0 ι →
                n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id ∧
                (∀ ι', IsConjugationInvolution n n ι' →
                  n.AreHomotopic n ι ι') ∧
                Module.Finite (ZMod 2)[X] (Involutive.homology U δ ι) ∧
                ∃ dl d du : ℚ,
                  Involutive.IsLowerCorrectionTerm U δ gr ι (c + 2) dl ∧
                  HeegaardFloer.IsCorrectionTerm U δ gr (c + 2) d ∧
                  Involutive.IsUpperCorrectionTerm U δ gr ι (c + 2) du ∧
                  (Nonempty (X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
                      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
                    dl = 0 ∧ d = 0 ∧ du = 0)) ∧
      ∀ (X₀ X₁ : BasedThreeManifold) (s₀ : X₀.SpinClass) (s₁ : X₁.SpinClass),
        Manifold3.IsIntegralHomologySphere (𝓡 3) X₀.carrier →
        Manifold3.IsIntegralHomologySphere (𝓡 3) X₁.carrier →
        Manifold.AreHomologyCobordant ℤ X₀.orientation X₁.orientation →
        ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
          ∀ (n₀ : FloerVertex X₀ f s₀) (n₁ : FloerVertex X₁ f s₁),
            let T₀ := Set.Elem (α := ↥(torus (Set.range ∘ n₀.diagram.lower) ∩
              torus (Set.range ∘ n₀.diagram.upper)))
              (n₀.diagram.spinGenerators s₀) × f.levels
            let T₁ := Set.Elem (α := ↥(torus (Set.range ∘ n₁.diagram.lower) ∩
              torus (Set.range ∘ n₁.diagram.upper)))
              (n₁.diagram.spinGenerators s₁) × f.levels
            let U₀ : Module.End (ZMod 2) (T₀ →₀ ZMod 2) := n₀.chainU
            let U₁ : Module.End (ZMod 2) (T₁ →₀ ZMod 2) := n₁.chainU
            let δ₀ : Module.End (ZMod 2) (T₀ →₀ ZMod 2) := n₀.chainDifferential
            let δ₁ : Module.End (ZMod 2) (T₁ →₀ ZMod 2) := n₁.chainDifferential
            ∀ (gr₀ : T₀ → ℤ) (c₀ : ℚ) (ι₀ : Module.End (ZMod 2) (T₀ →₀ ZMod 2))
              (gr₁ : T₁ → ℤ) (c₁ : ℚ) (ι₁ : Module.End (ZMod 2) (T₁ →₀ ZMod 2)),
            n₀.IsMinusGrading deg gr₀ c₀ → IsConjugationInvolution n₀ n₀ ι₀ →
            n₀.HasDegree deg n₀ 0 ι₀ →
            n₁.IsMinusGrading deg gr₁ c₁ → IsConjugationInvolution n₁ n₁ ι₁ →
            n₁.HasDegree deg n₁ 0 ι₁ →
              (∀ d₀ d₁,
                Involutive.IsLowerCorrectionTerm U₀ δ₀ gr₀ ι₀ (c₀ + 2) d₀ →
                Involutive.IsLowerCorrectionTerm U₁ δ₁ gr₁ ι₁ (c₁ + 2) d₁ →
                  d₀ = d₁) ∧
              ∀ d₀ d₁,
                Involutive.IsUpperCorrectionTerm U₀ δ₀ gr₀ ι₀ (c₀ + 2) d₀ →
                Involutive.IsUpperCorrectionTerm U₁ δ₁ gr₁ ι₁ (c₁ + 2) d₁ →
                  d₀ = d₁ := by
  obtain rfl := eq_minus hf
  obtain ⟨deg₀, h₀⟩ := TorsionNonvanishing.exists_isAbsoluteGrading
  refine ⟨⟨normalised deg₀, isAbsoluteGrading_normalised h₀, fun X s hX n =>
    exists_isMinusGrading_normalised h₀
      (hasTorsionChernClass_of_isRationalHomologySphere _ (isRationalHomologySphere hX) s) n⟩,
    fun X hX => ⟨nonempty_unique_spinClass X hX, fun s => ⟨conj_eq_self X hX s, ⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · exact nonempty_floerVertex X _ s fun D => FloerTheory.GenericPaths.nonempty_genericPaths D
  · intro D hw hD
    obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D
    exact ⟨⟨D, J, hw, hD, hJ⟩, rfl⟩
  · intro deg hdeg n T U δ gr c h
    have hY := isRationalHomologySphere hX
    have hs := conj_eq_self X hX s
    have S := hsys X s hX
    have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
    refine ⟨Set.toFinite _, exists_int_shift hX (fun D hg x =>
        hasIntegralDegrees_of_isIntegralHomologySphere hdeg hX X.orientation D hg x) h,
      FloerTheory.GenericPaths.chainDifferential_mul_self n,
      FloerTheory.GenericPaths.chainU_mul_chainDifferential n,
      TorsionGrading.hasDegree_chainDifferential_of_isMinusGrading n h,
      exists_isConjugationInvolution_hasDegree_zero hdeg S hs h, fun ι hι hι0 => ?_⟩
    have hh := areHomotopic_id_of_isConjugationInvolution hs S hι hι
    obtain ⟨-, dl, d, du, hl, hd, hu, -, -⟩ := exists_correctionTerms hY h hι0 hh
      (areHomotopic_of_isConjugationInvolution hs S hι hι).1
    exact ⟨hh, fun ι' hι' => areHomotopic_of_isConjugationInvolution hs S hι hι',
      finite_cone_homology (G := n.diagram.spinGenerators s) n.chainDifferential ι,
      dl, d, du, hl, hd, hu, fun ⟨σ⟩ => correctionTerms_eq_zero hX S hdeg σ h hι hι0 hl hd hu⟩
  · intro X₀ X₁ s₀ s₁ hX₀ hX₁ hW deg hdeg n₀ n₁ T₀ T₁ U₀ U₁ δ₀ δ₁ gr₀ c₀ ι₀ gr₁ c₁ ι₁ g₀ i₀ e₀ g₁
      i₁ e₁
    exact correctionTerms_eq hX₀ hX₁ (hsys X₀ s₀ hX₀) (hsys X₁ s₁ hX₁) hdeg
      (hmap X₀ X₁ s₀ s₁ hX₀ hX₁ hW deg hdeg)
      (hmap X₁ X₀ s₁ s₀ hX₁ hX₀ (areHomologyCobordant_symm hW) deg hdeg) g₀ g₁ i₀ i₁ e₀ e₁

end FurtherProofs.FloerNaturality

end
