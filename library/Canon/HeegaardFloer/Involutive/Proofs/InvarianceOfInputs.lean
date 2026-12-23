/-
The invariance of involutive Heegaard Floer homology from its inputs.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.HeegaardFloer.Conjugation.Exists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.CarriedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Degrees
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.CarriedDegrees
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.ConjugateDegrees

/-!
# The invariance of involutive Heegaard Floer homology from its inputs

Hendricks and Manolescu's invariance follows from the existence and uniqueness of naturality maps:
an absolute grading exists, and `HF⁺` of a torsion structure is not zero, so degrees agree at
conjugate and at carried diagrams.  A diffeomorphism is made based by a push of the chosen point,
carries the vertices and conjugation involutions to the other manifold, and there naturality maps
carry one conjugation involution to the other up to homotopy.

## Main results

* `FloerTheory.Involutive.areGradedIsomorphic_of_equivariant`: graded isomorphism of involutive
  homology from an equivariant homotopy equivalence of degree zero.
* `FloerTheory.Involutive.involutiveHomology_invariant_of_inputs`: the theorem from its inputs.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis StatementNotions FurtherProofs.FloerNaturality
open FurtherProofs.InvolutiveCobordism (degree_eq_of_isConjugate degree_carriedDiagram)
open FloerTheory.InvolutiveCobordism (normalised isAbsoluteGrading_normalised hasDegree_iff
  hasDegree_iff_self degree_eq)
open KnotFloer (IsHomogeneous)
open FurtherProofs.DInvariant.FloerTheory

noncomputable section

namespace FloerTheory.Involutive

variable {X X' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {deg : DegreeFamily}

/-- At a graded vertex the normalised degrees are the degrees. -/
theorem normalised_eq {n : FloerVertex X f s}
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ} (h : n.IsMinusGrading deg gr c)
    {x : n.diagram.Generator} (hx : x ∈ n.diagram.spinGenerators s) :
    normalised deg n.diagram x = deg n.diagram x := by
  by_cases hg : n.diagram.genus = 0
  · exact (if_pos hg).trans (h.2.2.2.1 hg x hx).symm
  · exact if_neg hg

/-- A grading by the degrees is one by the normalised degrees. -/
theorem isMinusGrading_normalised {n : FloerVertex X f s}
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ} (h : n.IsMinusGrading deg gr c) :
    n.IsMinusGrading (normalised deg) gr c :=
  FloerVertex.isMinusGrading_of_forall h.1 h.2.1 (isAbsoluteGrading_normalised h.2.2.1)
    (fun hg x hx => (normalised_eq h hx).trans (h.2.2.2.1 hg x hx)) fun p =>
      (h.2.2.2.2.2 p).trans
        (congrArg (· + 2 * ((p.2 : ℤ) : ℚ)) (normalised_eq h p.1.2).symm)

/-- Between graded vertices the degree of a map is the same for the normalised degrees. -/
theorem hasDegree_normalised_iff {n : FloerVertex X f s}
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ} (h : n.IsMinusGrading deg gr c)
    {m : FloerVertex X' f s'} {gr' : m.diagram.spinGenerators s' × f.levels → ℤ} {c' : ℚ}
    (h' : m.IsMinusGrading deg gr' c') {k : ℚ} (φ : n.Chains →ₗ[ZMod 2] m.Chains) :
    n.HasDegree (normalised deg) m k φ ↔ n.HasDegree deg m k φ :=
  forall_congr' fun p => forall_congr' fun q => forall_congr' fun _ => by
    rw [normalised_eq h p.1.2, normalised_eq h' q.1.2]

/-- A map of chains without entries is zero. -/
theorem eq_zero_of_forall_notMem_support {B B' : Type*}
    (φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2))
    (h : ∀ p q, q ∉ (φ (Finsupp.single p 1)).support) : φ = 0 :=
  Finsupp.lhom_ext fun p r => by
    have h0 : φ (Finsupp.single p 1) = 0 :=
      Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem (h p))
    rw [← Finsupp.smul_single_one, map_smul, h0, smul_zero, LinearMap.zero_apply]

/-- The homology of the complex without generators is zero. -/
theorem subsingleton_homology_empty :
    Subsingleton (HeegaardFloer.Involutive.homology
      (0 : Module.End (ZMod 2) (Empty →₀ ZMod 2)) 0 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine congrArg _ (Subtype.ext ?_)
  obtain ⟨v, hv⟩ := (Module.AEval'.of _).surjective x.1
  obtain ⟨w, hw⟩ := (Module.AEval'.of _).surjective y.1
  rw [← hv, ← hw, Subsingleton.elim v w]

/-- The involutive homology of a graded complex that is equivariantly contractible is zero. -/
theorem subsingleton_homology {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}
    {c : ℚ} (hUgr : IsHomogeneous gr gr (-2) U) (hδgr : IsHomogeneous gr gr (-1) δ)
    (hU : Commute U δ) (hδ : δ * δ = 0) (hιc : IsEquivariantChainMap U δ U δ ι)
    (hι : IsHomogeneous gr gr 0 ι)
    (h : AreEquivariantlyHomotopic U δ U δ 0 LinearMap.id) :
    Subsingleton (Involutive.homology U δ ι) := by
  have hE := subsingleton_homology_empty
  have hc0 : IsEquivariantChainMap (R := ZMod 2) (M := Empty →₀ ZMod 2)
      (M' := Empty →₀ ZMod 2) 0 0 0 0 0 := ⟨rfl, rfl⟩
  obtain ⟨φ, -, -⟩ := Involutive.areGradedIsomorphic_of_homotopyInverse (gr := gr)
    (gr' := fun e : Empty => e.elim) (U' := 0) (δ' := 0) (ι' := 0) (φ := 0) (ψ := 0) (c := c)
    (c' := c) (s := 0) hUgr (fun p => p.elim) hδgr (fun p => p.elim) hU (Commute.zero_right _) hδ
    (mul_zero _) hιc hc0 hι (fun p => p.elim) (fun p q hq => absurd hq (by simp))
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa using h,
      ⟨⟨by simp, by simp⟩, ⟨rfl, rfl⟩, 0, by simp, LinearMap.ext fun v => Subsingleton.elim _ _⟩⟩
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, 0, by simp, by
      refine LinearMap.ext fun v => ?_
      simp⟩ (by simp)
  exact φ.toEquiv.subsingleton

/-- The differential at a graded vertex is homogeneous of degree `-1`. -/
theorem isHomogeneous_differential {n : FloerVertex X f s}
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ} (h : n.IsMinusGrading deg gr c) :
    IsHomogeneous gr gr (-1) n.chainDifferential :=
  (hasDegree_iff_self h _).1
    (by simpa using TorsionGrading.hasDegree_chainDifferential_of_isMinusGrading n h)

/-- **Graded isomorphism of involutive homology** from an equivariant homotopy equivalence of
degree zero that commutes with the endomorphisms of degree zero up to homotopy. -/
theorem areGradedIsomorphic_of_equivariant {n : FloerVertex X Flavour.minus s}
    {m : FloerVertex X' Flavour.minus s'}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    {gr' : m.diagram.spinGenerators s' × Flavour.minus.levels → ℤ} {c' : ℚ}
    (h' : m.IsMinusGrading deg gr' c')
    {ι : n.Chains →ₗ[ZMod 2] n.Chains} {ι' : m.Chains →ₗ[ZMod 2] m.Chains}
    (hιc : IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential ι)
    (hι'c : IsEquivariantChainMap m.chainU m.chainDifferential m.chainU m.chainDifferential ι')
    (hι : n.HasDegree deg n 0 ι) (hι' : m.HasDegree deg m 0 ι')
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} {ψ : m.Chains →ₗ[ZMod 2] n.Chains}
    (hφ : n.HasDegree deg m 0 φ) (hφψ : n.IsHomotopyInverse m φ ψ)
    (hcomm : n.AreHomotopic m (φ ∘ₗ ι) (ι' ∘ₗ φ)) :
    HeegaardFloer.Involutive.AreGradedIsomorphic n.chainU n.chainDifferential gr c ι
      m.chainU m.chainDifferential gr' c' ι' := by
  have hUgr := InvolutiveCobordism.isHomogeneous_chainU h
  have hU'gr := InvolutiveCobordism.isHomogeneous_chainU h'
  have hδgr := isHomogeneous_differential h
  have hδ'gr := isHomogeneous_differential h'
  have hι0 : IsHomogeneous gr gr 0 ι := (hasDegree_iff_self h ι).1 (by simpa using hι)
  have hι0' : IsHomogeneous gr' gr' 0 ι' := (hasDegree_iff_self h' ι').1 (by simpa using hι')
  have hU : Commute n.chainU n.chainDifferential := GenericPaths.chainU_mul_chainDifferential n
  have hU' : Commute m.chainU m.chainDifferential := GenericPaths.chainU_mul_chainDifferential m
  have hδ := GenericPaths.chainDifferential_mul_self n
  have hδ' := GenericPaths.chainDifferential_mul_self m
  by_cases hne : ∃ p q, q ∈ (φ (Finsupp.single p 1)).support
  · obtain ⟨p, q, hq⟩ := hne
    have e := hφ p q hq
    rw [degree_eq h, degree_eq h'] at e
    have hc : c = c' + ((gr' q - gr p : ℤ) : ℚ) := by push_cast; linarith
    have hφ' : IsHomogeneous gr gr' (gr' q - gr p) φ := by
      simpa using (hasDegree_iff h h' hc (k := 0) φ).1 (by simpa using hφ)
    exact Involutive.areGradedIsomorphic_of_homotopyInverse hUgr hU'gr hδgr hδ'gr hU hU' hδ hδ'
      hιc hι'c hι0 hι0' hφ' hφψ hcomm hc
  · push Not at hne
    obtain rfl : φ = 0 := eq_zero_of_forall_notMem_support φ hne
    have h₁ := hφψ.2.2.1
    have h₂ := hφψ.2.2.2
    rw [LinearMap.comp_zero] at h₁
    rw [LinearMap.zero_comp] at h₂
    have hn : Subsingleton (HeegaardFloer.Involutive.homology n.chainU n.chainDifferential ι) :=
      subsingleton_homology (c := c) hUgr hδgr hU hδ hιc hι0 h₁
    have hm : Subsingleton (HeegaardFloer.Involutive.homology m.chainU m.chainDifferential ι') :=
      subsingleton_homology (c := c') hU'gr hδ'gr hU' hδ' hι'c hι0' h₂
    refine ⟨LinearEquiv.ofSubsingleton _ _, fun v => Subsingleton.elim _ _, fun q v => ?_⟩
    refine iff_of_true ?_ ?_
    · rw [Subsingleton.elim v 0]
      exact zero_mem _
    · rw [Subsingleton.elim v 0, map_zero]
      exact zero_mem _

/-- The map `η` between conjugate vertices has degree zero where the degrees of conjugate
generators agree. -/
theorem hasDegree_conjugationIso {n n' : FloerVertex X f s}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s)
    (hdeg : ∀ x ∈ n.diagram.spinGenerators s, ∀ y ∈ n'.diagram.spinGenerators s,
      Carries h x.1 y.1 → deg n'.diagram y = deg n.diagram x) :
    n.HasDegree deg n' 0 (n.conjugationIso n' h) := by
  obtain ⟨e, he, he'⟩ := hc.exists_equiv hs hs
  intro p q hq
  rw [he'] at hq
  replace hq : q ∈ (Finsupp.mapDomain (Prod.map (⇑e) id) (Finsupp.single p (1 : ZMod 2))).support :=
    hq
  rw [Finsupp.mapDomain_single] at hq
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  rw [add_zero]
  exact congrArg (· + 2 * ((p.2 : ℤ) : ℚ))
    (hdeg _ p.1.2 _ (e p.1).2 ((he p.1 (e p.1)).2 rfl))

/-- **Involutive Heegaard Floer homology is an invariant**, granted naturality maps.

Route: Hendricks and Manolescu, Proposition 2.8; naturality enters by the hypothesis. -/
theorem involutiveHomology_invariant_of_inputs
    (hsys : ∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
      HasNaturalityMaps Flavour.minus s)
    (f : Flavour) (hf : f.levels = Set.Iio 0) :
      (∃ deg : DegreeFamily, IsAbsoluteGrading deg ∧
        ∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
          ∀ n : FloerVertex X f s,
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            ∃ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c) ∧
      (∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
        HasTorsionChernClass X.orientation s ∧
        (Nonempty (FloerVertex X f s) ∧
          ∀ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint →
            D.IsAdmissibleFor f s →
              ∃ n : FloerVertex X f s, n.diagram = D) ∧
        (∀ n : FloerVertex X f s,
          n.chainDifferential * n.chainDifferential = 0 ∧
          n.chainU * n.chainDifferential = n.chainDifferential * n.chainU ∧
          ∃ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h) ∧
        ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
          ∀ (n : FloerVertex X f s),
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            ∀ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c →
              n.HasDegree deg n (-1) n.chainDifferential ∧
              (∀ (n' : FloerVertex X f s)
                (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h →
                  IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU
                    n'.chainDifferential (n.conjugationIso n' h) ∧
                  Function.Bijective (n.conjugationIso n' h) ∧
                  let T' := Set.Elem (α := ↥(torus (Set.range ∘ n'.diagram.lower) ∩
                    torus (Set.range ∘ n'.diagram.upper)))
                    (n'.diagram.spinGenerators s) × f.levels
                  ∀ (gr' : T' → ℤ) (c' : ℚ), n'.IsMinusGrading deg gr' c' →
                    n.HasDegree deg n' 0 (n.conjugationIso n' h)) ∧
              (∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι) ∧
              ∀ ι', IsConjugationInvolution n n ι' →
                ∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι ∧
                  n.AreHomotopic n ι' ι) ∧
      ∀ (X X' : BasedThreeManifold) (s : X.SpinClass) (s' : X'.SpinClass),
        SmoothEulerStructure.conj s = s →
        ∀ Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier,
          X.orientation.Preserves X'.orientation Φ → IsCarriedBy Φ s s' →
          ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
            ∀ (n : FloerVertex X f s) (n' : FloerVertex X' f s'),
              let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
                torus (Set.range ∘ n.diagram.upper)))
                (n.diagram.spinGenerators s) × f.levels
              let T' := Set.Elem (α := ↥(torus (Set.range ∘ n'.diagram.lower) ∩
                torus (Set.range ∘ n'.diagram.upper)))
                (n'.diagram.spinGenerators s') × f.levels
              let U : Module.End (ZMod 2) (T →₀ ZMod 2) := n.chainU
              let U' : Module.End (ZMod 2) (T' →₀ ZMod 2) := n'.chainU
              ∀ (gr : T → ℤ) (c : ℚ) (ι : Module.End (ZMod 2) (T →₀ ZMod 2))
                (gr' : T' → ℤ) (c' : ℚ) (ι' : Module.End (ZMod 2) (T' →₀ ZMod 2)),
                n.IsMinusGrading deg gr c → IsConjugationInvolution n n ι →
                n.HasDegree deg n 0 ι →
                n'.IsMinusGrading deg gr' c' → IsConjugationInvolution n' n' ι' →
                n'.HasDegree deg n' 0 ι' →
                  HeegaardFloer.Involutive.AreGradedIsomorphic U n.chainDifferential gr c ι
                    U' n'.chainDifferential gr' c' ι' := by
  obtain rfl : f = Flavour.minus := by
    cases f
    subst hf
    rfl
  have hne : AbsoluteGrading.HasNonzeroPlus := TorsionNonvanishing.hasNonzeroPlus
  obtain ⟨deg₀, hdeg₀, hgr₀⟩ := TorsionGrading.exists_isAbsoluteGrading_isMinusGrading
    TorsionNonvanishing.exists_isAbsoluteGrading
  refine ⟨⟨deg₀, hdeg₀, fun X s hs n =>
      hgr₀ X s (TorsionGrading.hasTorsionChernClass_of_conj_eq X.orientation hs) n⟩,
    fun X s hs => ?_, fun X X' s s' hs Φ hΦ hss deg hdeg n n' => ?_⟩
  · have ht := TorsionGrading.hasTorsionChernClass_of_conj_eq X.orientation hs
    refine ⟨ht, ⟨nonempty_floerVertex X _ s fun D => GenericPaths.nonempty_genericPaths D,
        fun D hw hD => ?_⟩,
      fun n => ⟨GenericPaths.chainDifferential_mul_self n,
        GenericPaths.chainU_mul_chainDifferential n, n.exists_isConjugate_of_conj_eq hs⟩,
      fun deg hdeg n => ?_⟩
    rotate_left
    · intro T gr c hgr
      refine ⟨TorsionGrading.hasDegree_chainDifferential_of_isMinusGrading n hgr,
        fun n' h hc => ⟨hc.isEquivariantChainMap_conjugationIso hs hs,
          hc.bijective_conjugationIso hs hs, fun gr' c' hgr' =>
            hasDegree_conjugationIso hc hs fun x hx y hy =>
              degree_eq_of_isConjugate hne hdeg hs hc hgr hgr' hx hy⟩,
        ?_⟩
      have S := hsys X s hs
      refine ⟨exists_isConjugationInvolution_hasDegree_zero hdeg S hs hgr,
        fun ι' hι' => ?_⟩
      obtain ⟨ι, he, hι, hι0⟩ :=
        exists_hasDegree_zero_of_isConjugationInvolution hdeg S hgr hι'
      exact ⟨ι, hι, hι0, he⟩
    · obtain ⟨J, hJ⟩ := GenericPaths.nonempty_genericPaths D
      exact ⟨⟨D, J, hw, hD, hJ⟩, rfl⟩
  intro T T' U U' gr c ι gr' c' ι' hgr hι hι0 hgr' hι' hι'0
  -- a based diffeomorphism carrying `s` to `s'`
  obtain ⟨ψ, hψw, -, hψo, hψi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) (M := X'.carrier) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (Set.mem_univ (Φ X.basepoint))
    (Set.mem_univ X'.basepoint)
  obtain ⟨d, hd⟩ : ∃ d : BasedDiffeomorphism X X', d.PushesForward s s' := by
    let Y : BasedThreeManifold := { X' with basepoint := Φ X.basepoint }
    let d₁ : BasedDiffeomorphism X Y := ⟨Φ, hΦ, rfl⟩
    let d₂ : BasedDiffeomorphism Y X' := ⟨ψ, hψo X'.orientation, hψw⟩
    exact ⟨d₂.comp d₁, (show d₁.PushesForward s (s' : Y.SpinClass) from hss).comp
      (show d₂.PushesForward s' s' from isCarriedBy_self_of_isSmoothlyIsotopicRefl hψi s')⟩
  have hs' : SmoothEulerStructure.conj s' = s' := hι'.1
  have ht := TorsionGrading.hasTorsionChernClass_of_conj_eq X.orientation hs
  have ht' := TorsionGrading.hasTorsionChernClass_of_conj_eq X'.orientation hs'
  have hnorm := isAbsoluteGrading_normalised hdeg
  have g := isMinusGrading_normalised hgr
  have g' := isMinusGrading_normalised hgr'
  -- the degrees at the carried diagram are the degrees
  have hsame : ∀ x ∈ n.diagram.spinGenerators s,
      normalised deg (carriedDiagram d n.diagram) x = normalised deg n.diagram x := by
    intro x hx
    rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | h0
    · exact (if_pos h0).trans (if_pos h0).symm
    · exact (if_neg h0.ne').trans
        ((degree_carriedDiagram hne hdeg hd ht n h0 hx).trans
          (if_neg h0.ne').symm)
  have gp := FloerVertex.IsMinusGrading.push hd g ht' hsame
  have S' := hsys X' s' hs'
  obtain ⟨Ψ, hΨ⟩ := S'.exists_map (n.push d hd) n'
  obtain ⟨Ψ₀, he, hΨ₀⟩ := exists_hasDegree_zero_of_isNaturalityMap hnorm ht' S' gp g' hΨ
  obtain ⟨Ξ, hΞ⟩ := S'.exists_map n' (n.push d hd)
  -- the identification with the carried complex
  have hιp := isConjugationInvolution_push hd hι
  have hιp0 := FloerVertex.HasDegree.push hd ((hasDegree_normalised_iff hgr hgr ι).2 hι0)
    hsame hsame
  have e₀ : (n.pushChains hd).toLinearMap ∘ₗ ι =
      FloerVertex.pushHom hd ι ∘ₗ (n.pushChains hd).toLinearMap := by
    refine LinearMap.ext fun v => ?_
    exact congrArg (fun w => n.pushChains hd (ι w)) ((n.pushChains hd).symm_apply_apply v).symm
  have hpc : IsEquivariantChainMap n.chainU n.chainDifferential (n.push d hd).chainU
      (n.push d hd).chainDifferential (n.pushChains hd).toLinearMap :=
    ⟨n.pushChains_chainU hd, n.pushChains_chainDifferential hd⟩
  have hpc' : IsEquivariantChainMap (n.push d hd).chainU (n.push d hd).chainDifferential
      n.chainU n.chainDifferential (n.pushChains hd).symm.toLinearMap :=
    ⟨(symm_comp_eq_of_comp_eq (n.pushChains_chainU hd)).symm,
      (symm_comp_eq_of_comp_eq (n.pushChains_chainDifferential hd)).symm⟩
  have hid : IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential
      LinearMap.id := ⟨rfl, rfl⟩
  have hinv : n.IsHomotopyInverse (n.push d hd) (n.pushChains hd).toLinearMap
      (n.pushChains hd).symm.toLinearMap := by
    refine ⟨hpc, hpc', ?_, ?_⟩
    · rw [show (n.pushChains hd).symm.toLinearMap ∘ₗ (n.pushChains hd).toLinearMap =
        LinearMap.id by ext1 v; simp]
      exact hid.homotopic
    · rw [show (n.pushChains hd).toLinearMap ∘ₗ (n.pushChains hd).symm.toLinearMap =
        LinearMap.id by ext1 v; simp]
      exact IsEquivariantChainMap.homotopic ⟨rfl, rfl⟩
  have hp0 : n.HasDegree (normalised deg) (n.push d hd) 0 (n.pushChains hd).toLinearMap := by
    intro p q hq
    rw [show (n.pushChains hd).toLinearMap (Finsupp.single p 1) = Finsupp.single
      ((⟨p.1.1, n.spinGenerators_push hd ▸ p.1.2⟩, p.2) :
        (carriedDiagram d n.diagram).spinGenerators s' × _) 1 from Finsupp.equivMapDomain_single ..]
      at hq
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
    rw [add_zero]
    exact congrArg (· + 2 * ((p.2 : ℤ) : ℚ)) (hsame _ p.1.2)
  have hinv₀ : (n.push d hd).IsHomotopyInverse n' Ψ₀ Ξ := by
    have h := S'.isHomotopyInverse hΨ hΞ
    exact ⟨he.2.1, h.2.1, (he.symm.comp_left h.2.1).trans h.2.2.1,
      (he.symm.comp_right h.2.1).trans h.2.2.2⟩
  have hnat : (n.push d hd).AreHomotopic n' (Ψ₀ ∘ₗ FloerVertex.pushHom hd ι) (ι' ∘ₗ Ψ₀) := by
    have hcp := (areHomotopic_of_isConjugationInvolution hs' S' hιp hιp).1
    have hc' := (areHomotopic_of_isConjugationInvolution hs' S' hι' hι').1
    have h := areHomotopic_comp_isConjugationInvolution hs' S' S' hιp hι' hΨ hΨ
    exact ((he.symm.comp_right hcp).trans h).trans (he.comp_left hc')
  refine areGradedIsomorphic_of_equivariant (deg := normalised deg) g g'
    (areHomotopic_of_isConjugationInvolution hs (hsys X s hs) hι hι).1
    (areHomotopic_of_isConjugationInvolution hs' S' hι' hι').1
    ((hasDegree_normalised_iff hgr hgr ι).2 hι0)
    ((hasDegree_normalised_iff hgr' hgr' ι').2 hι'0)
    (φ := Ψ₀ ∘ₗ (n.pushChains hd).toLinearMap)
    (by simpa using InvolutiveCobordism.hasDegree_comp hp0 hΨ₀)
    (IsEquivariantHomotopyInverse.comp hinv hinv₀) ?_
  have hnat' := hnat.comp_right hpc
  rw [LinearMap.comp_assoc, ← e₀] at hnat'
  exact hnat'

end FloerTheory.Involutive

end
