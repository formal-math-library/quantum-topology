/-
The link minus complex of the image of a numbered diagram under a diffeomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.LocalEquivalence
import Canon.Lemmas.FloerAnalysis.CONT.Family.PulledComplex
import Canon.Lemmas.FloerAnalysis.LINK.Transport

/-!
# Numbered diagrams along deformations of the complex structure

An orientation preserving diffeomorphism of the surface takes a diagram with numbered pairs of
basepoints to another with the same relative gradings, and a path carried to a path of the image
has the same minus differential.  Along a deformation, if the pulled back paths close to a path at
one parameter have its differential, then at nearby parameters some generic path has an equivalent
minus complex up to shifts.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.pushforward`: the image diagram.

## Main results

* `FloerAnalysis.Link.LinkPointed.isValid_pushforward`: validity is kept.
* `FloerAnalysis.Link.LinkPointed.areRelativelyEquivalent_pushforward`: the equivalence.
* `FloerAnalysis.Link.LinkPointed.eventually_exists_areRelativelyEquivalent`: nearby parameters.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.SymFamily
  HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} (P : LinkPointed k) {T : Type} [TopologicalSpace T]
  [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  (h : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hh : IsOrientationPreservingOn h univ)

/-- The image of a numbered diagram. -/
abbrev pushforward : LinkPointed k where
  D := P.D.pushforward h hh
  w := h ∘ P.w
  z := h ∘ P.z
  w_injective := h.injective.comp P.w_injective
  range_w := by
    rw [range_comp, P.range_w]
    exact (range_comp h P.D.w).symm

/-- Relative gradings of the image are those of the diagram, read on the image generators. -/
theorem isRelativeGrading_pushforward_iff {M : (P.pushforward h hh).D.Generator → ℤ}
    {A : (P.pushforward h hh).D.Generator → Fin r → ℚ} :
    (P.pushforward h hh).IsRelativeGrading comp M A ↔
      P.IsRelativeGrading comp (M ∘ P.D.pushGenerator h hh) (A ∘ P.D.pushGenerator h hh) := by
  constructor
  · intro hg
    refine ⟨fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · let ψ : WhitneyClass (torus (range ∘ (P.pushforward h hh).D.lower))
          (torus (range ∘ (P.pushforward h hh).D.upper)) (P.D.pushGenerator h hh x).1
          (P.D.pushGenerator h hh y).1 := P.D.pushClass h hh x.1 y.1 φ
      exact hg.1 _ _ ψ μ nw ((P.D.isMaslovIndex_pushClass_iff h hh x y φ μ).2 hμ)
        fun i => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.w i) _).2 (hn i)
    · let ψ : WhitneyClass (torus (range ∘ (P.pushforward h hh).D.lower))
          (torus (range ∘ (P.pushforward h hh).D.upper)) (P.D.pushGenerator h hh x).1
          (P.D.pushGenerator h hh y).1 := P.D.pushClass h hh x.1 y.1 φ
      exact hg.2 _ _ ψ j nw nz
        (fun i hi => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.w i) _).2 (hw i hi))
        fun i hi => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.z i) _).2 (hz i hi)
  · intro hg
    refine ⟨fun x' y' ψ μ nw hμ hn => ?_, fun x' y' ψ j nw nz hw hz => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (P.D.pushGenerator h hh).surjective x'
      obtain ⟨y, rfl⟩ := (P.D.pushGenerator h hh).surjective y'
      obtain ⟨φ, rfl⟩ := (P.D.pushClass h hh x.1 y.1).surjective ψ
    · exact hg.1 x y φ μ nw ((P.D.isMaslovIndex_pushClass_iff h hh x y φ μ).1 hμ)
        fun i => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.w i) _).1 (hn i)
    · exact hg.2 x y φ j nw nz
        (fun i hi => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.w i) _).1 (hw i hi))
        fun i hi => (P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.z i) _).1 (hz i hi)

variable {P} in
/-- **The image of a valid diagram is valid.** -/
theorem isValid_pushforward (hP : P.IsValid comp) : (P.pushforward h hh).IsValid comp where
  isAdmissible := P.D.isAdmissible_pushforward h hh hP.isAdmissible
  z_mem_offCurves i := by
    have hl : range ∘ (P.D.pushforward h hh).lower =
        fun m => h.toHomeomorph '' (range ∘ P.D.lower) m :=
      funext fun m => range_comp h (P.D.lower m)
    have hu : range ∘ (P.D.pushforward h hh).upper =
        fun m => h.toHomeomorph '' (range ∘ P.D.upper) m :=
      funext fun m => range_comp h (P.D.upper m)
    show h.toHomeomorph (P.z i) ∈ _
    rw [hl, hu, offCurves_image]
    exact mem_image_of_mem _ (hP.z_mem_offCurves i)
  joined x' y' := by
    obtain ⟨x, rfl⟩ := (P.D.pushGenerator h hh).surjective x'
    obtain ⟨y, rfl⟩ := (P.D.pushGenerator h hh).surjective y'
    exact (hP.joined x y).map (P.D.pushClass h hh x.1 y.1)
  gradings := by
    obtain ⟨M, A, hMA⟩ := hP.gradings
    refine ⟨M ∘ (P.D.pushGenerator h hh).symm, A ∘ (P.D.pushGenerator h hh).symm,
      (P.isRelativeGrading_pushforward_iff h hh).2 ?_⟩
    simpa [Function.comp_assoc] using hMA

/-- **The minus differentials are conjugate.**  A diffeomorphism of the symmetric products that is
entrywise `h` on the tori and homotopic to it on Whitney discs carries the differential of a path
to that of the path it is carried to. -/
theorem differential_pushforward_of_intertwines
    {Φ : SymmetricProductSpace P.D.Surface P.D.d ≃ₘ^∞⟮𝓘(ℝ, Fin P.D.d → ℂ),
      𝓘(ℝ, Fin P.D.d → ℂ)⟯ SymmetricProductSpace T P.D.d}
    (hA : ∀ s ∈ torus (range ∘ P.D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ P.D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : P.D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)),
      IsWhitneyDisk (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
          (x : SymmetricProductSpace P.D.Surface P.D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (P.D.pushforward h hh).lower))
            (torus (range ∘ (P.D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    {J : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace P.D.Surface P.D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace T P.D.d)}
    (hJ : ModuliTransport.Intertwines Φ J J')
    (v : P.D.Generator →₀ MvPolynomial (Fin k) (ZMod 2)) :
    (P.pushforward h hh).differential J'
        (Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) (P.D.pushGenerator h hh) v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) (P.D.pushGenerator h hh)
        (P.differential J v) :=
  ComplexTransport.minusDifferential_model_domLCongr_of_matchesDisks
    (q := SymmetricProductSpace.mk) (q' := SymmetricProductSpace.mk) (a := range ∘ P.D.lower)
    (b := range ∘ P.D.upper) (a' := range ∘ (P.D.pushforward h hh).lower)
    (b' := range ∘ (P.D.pushforward h hh).upper) (g := P.D.pushGenerator h hh)
    (E := fun x y => P.D.pushClass h hh x.1 y.1)
    (P.D.matchesDisks_pushforward_of_intertwines h hh hA hB hΦ hJ)
    (fun i x y φ n => P.D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (P.w i) n) v

/-- **Equivalence with the image.**  When the differential of `J'` is that of `J` on the image
generators, a complex equivalent up to shifts to that of `J` is so to that of `J'`. -/
theorem areRelativelyEquivalent_pushforward {J : P.Path} {J' : (P.pushforward h hh).Path}
    (hd : ∀ v, (P.pushforward h hh).differential J'
        (Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) (P.D.pushGenerator h hh) v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin k) (ZMod 2)) (P.D.pushGenerator h hh)
        (P.differential J v))
    {Q : LinkPointed k} {K : Q.Path} (hQ : AreRelativelyEquivalent comp Q K P J) :
    AreRelativelyEquivalent comp Q K (P.pushforward h hh) J' := by
  intro M₀ A₀ h₀ M A hM
  obtain ⟨a, b, e⟩ := hQ M₀ A₀ h₀ _ _ ((P.isRelativeGrading_pushforward_iff h hh).1 hM)
  have := P.D.finite_generator
  have := Q.D.finite_generator
  have : Finite (P.pushforward h hh).D.Generator := (P.pushforward h hh).D.finite_generator
  refine ⟨a, b, e.trans (FilteredHomotopyEquivalent.of_generatorEquiv e.2.1
    (Transport.isFilteredComplex_of_equiv (comp := comp)
      (P.D.pushGenerator h hh) e.2.1 hd) (P.D.pushGenerator h hh) (fun _ => rfl)
    (fun _ => rfl) fun x => ?_)⟩
  rw [← Finsupp.domLCongr_single (R := MvPolynomial (Fin k) (ZMod 2)) (P.D.pushGenerator h hh) x 1]
  refine Eq.trans ?_ (hd _).symm
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

omit T

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  (F : Beltrami.Deformation P.D.Surface S')

/-- The numbered diagram at a parameter of a deformation. -/
abbrev deformedAt (t : ℝ) : LinkPointed k :=
  P.pushforward (F.toBase t).symm (F.isOrientationPreservingOn_fromBase t)

variable (A₀ : AnalyticData P.D) {t₀ : ℝ} {τ : ℝ → ℝ}
  {Φ : ∀ a, SymmetricProductSpace (F.At t₀) P.D.d ≃ₘ^∞⟮𝓘(ℝ, Fin P.D.d → ℂ),
    𝓘(ℝ, Fin P.D.d → ℂ)⟯ SymmetricProductSpace (F.At (τ a)) P.D.d}
  {W : Set (SymmetricProductSpace (F.At t₀) P.D.d)}

/-- **Equivalence at nearby parameters.**  Let `Φ a` be the diffeomorphisms of the symmetric
products near `t₀`, entrywise the identity off `W`, and suppose that the paths close to a path
`J₀` of the data at `t₀` that are pullbacks of paths of the data at nearby parameters have the
minus differential of `J₀`.  Then at every parameter `τ a`, `a` near `t₀`, a path with the generic
property has a minus complex equivalent to that of `J₀` up to shifts. -/
theorem eventually_exists_areRelativelyEquivalent (hW : IsClosed W)
    (hWV : W ⊆ (F.dataAt A₀ t₀).nearDiagonal) (hτ₀ : τ t₀ = t₀)
    (hid : ∀ a, ∀ p : Fin P.D.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
    (hcont : Continuous fun q : ℝ × SymmetricProductSpace (F.At t₀) P.D.d =>
      SymmetricProductSpace.map (F.toBase (τ q.1)) (Φ q.1 q.2))
    (hbase : ∀ a, τ a = t₀ → ∀ x, SymmetricProductSpace.map (F.toBase (τ a)) (Φ a x) =
      SymmetricProductSpace.map (F.toBase t₀) x)
    (h₀ : pullbackPath (Φ t₀) (complexStructurePath (SymmetricProductSpace (F.At (τ t₀)) P.D.d)) =
      complexStructurePath (SymmetricProductSpace (F.At t₀) P.D.d))
    (hsmooth : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin P.D.d → ℂ)) => coefficients
        (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (F.At (τ b.1)) P.D.d)))
        x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin P.D.d → ℂ) x₀).target)))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace (F.At t₀) P.D.d)}
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀)
    (Reg : ∀ t, EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace (F.At t) P.D.d) → Prop)
    (hgen : ∀ t, (F.dataAt A₀ t).HoldsForGenericPath (Reg t))
    (hrefl : AreRelativelyEquivalent comp (P.deformedAt F t₀) J₀ (P.deformedAt F t₀) J₀)
    (hcount : ∀ᶠ q : ℝ × EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ)
          (SymmetricProductSpace (F.At t₀) P.D.d) in
        𝓝 t₀ ×ˢ 𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin P.D.d → ℂ) A}] J₀,
      ∀ J, (F.dataAt A₀ (τ q.1)).IsPath J → pullbackPath (Φ q.1) J = q.2 →
        (P.deformedAt F t₀).differential q.2 = (P.deformedAt F t₀).differential J₀) :
    ∀ᶠ a in 𝓝 t₀, ∃ J, (F.dataAt A₀ (τ a)).IsPath J ∧ Reg (τ a) J ∧
      AreRelativelyEquivalent comp (P.deformedAt F t₀) J₀ (P.deformedAt F (τ a)) J := by
  filter_upwards [F.eventually_exists_generic_pullback A₀ hW hWV hτ₀ hid hcont hbase h₀ hsmooth
    hJ₀ Reg hgen (Q := fun q => (P.deformedAt F t₀).differential q =
      (P.deformedAt F t₀).differential J₀) hcount] with a ⟨K, hK, hKreg, hdiff, htori, hhom⟩
  refine ⟨K, hK, hKreg, (P.deformedAt F t₀).areRelativelyEquivalent_pushforward
    (F.identify t₀ (τ a)) (F.isOrientationPreservingOn_identify t₀ (τ a)) (fun v => ?_) hrefl⟩
  rw [← hdiff]
  exact (P.deformedAt F t₀).differential_pushforward_of_intertwines _ _
    (fun s hs => htori s (Or.inl hs)) (fun s hs => htori s (Or.inr hs)) hhom
    (intertwines_pullbackPath (Φ a) K) v

end FloerAnalysis.Link.LinkPointed

end
