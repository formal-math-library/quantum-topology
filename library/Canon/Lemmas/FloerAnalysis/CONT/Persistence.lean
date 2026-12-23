/-
Persistence of the counts of discs of index one when the path of structures varies.
-/
import Canon.Lemmas.FloerAnalysis.CONT.HatRegular
import Canon.Lemmas.FloerAnalysis.CONT.OrbitPersistence
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceCompact
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceDisc
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# Persistence of index one counts

Fix some of the basepoints, all or none of them for instance.  Let `J₀` be a path of the data at
which the non-constant discs of the classes that avoid these and have index at most one are
regular, and let paths `J i` of almost complex structures tend to it with all derivatives; they need not be paths of the data.  If the discs of
the `J i` in one such class of index one are smooth up to the boundary with exponential ends, have
bounded Dirichlet integrals and uniformly small energy on small squares, then eventually the
class has as many unparametrised discs for `J i` as for `J₀`.  Compactness gives the surjectivity
and the implicit function theorem the bijectivity.

## Main results

* `FloerAnalysis.Persistence.exists_regular_chart`: a regular disc has index at least one.
* `FloerAnalysis.Persistence.exists_tendsto_translate`: compactness up to translation.
* `FloerAnalysis.Persistence.exists_subseq_class_eq`: a subsequence has one class.
* `FloerAnalysis.Persistence.eventually_card_unparametrizedModuli_eq_of_regular`: the counts
  agree in a regular class, if the path has no non-constant discs of index below one.
* `FloerAnalysis.Persistence.eventually_card_unparametrizedModuli_eq`: the counts agree.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Persistence

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] {J₀ : A.PathsOf}
  {x y : D.Generator}
  {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
  {ι : Type*} {l : Filter ι}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- A regular non-constant disc has a chart in which the linearisation is onto with kernel of the
dimension of the index, which is at least one. -/
theorem exists_regular_chart (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : TR.HasDiscIndex A p)
    (hsm₀ : ∀ (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      TR.IsDisc A J₀ x y u → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ)
    (hne : ∃ z z', u z ≠ u z')
    (hreg : TR.IsRegularDisc p J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) :
    ∃ Φ Ψ V W ρ R, TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R ∧
      ∃ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ ρ ξ u ∧
        Function.Surjective (TR.linearisation Φ J₀.1 ξ) ∧
        FiniteDimensional ℝ (TR.linearisation Φ J₀.1 ξ).ker ∧
        (Module.finrank ℝ (TR.linearisation Φ J₀.1 ξ).ker : ℤ) = μ ∧ 1 ≤ μ := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, -, hsurj⟩ := hreg
  obtain ⟨hd, hclass⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
  obtain ⟨hfred, hind⟩ := hindex J₀ x y u hd Φ Ψ V W ρ R h ξ hξ
  have hsurj' : Function.Surjective (TR.linearisation Φ J₀.1 ξ) := hsurj
  have hfin : FiniteDimensional ℝ (TR.linearisation Φ J₀.1 ξ).ker := hfred.finite_ker
  have hdim : (Module.finrank ℝ (TR.linearisation Φ J₀.1 ξ).ker : ℤ) = μ :=
    ((LinearMap.index_of_surjective hsurj').symm).trans (hind μ (hclass ▸ hμ))
  have hpos := finrank_ker_ne_zero hp hp' h J₀.2.1 hu hne hξ hsurj' fun w hw =>
    hsm₀ x y w (TR.mem_moduliSpace_iff_isDisc.1 hw).1
  exact ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj', hfin, hdim, by omega⟩

/-- **Existence.**  Near a regular disc the paths eventually have discs of the class. -/
theorem eventually_nonempty_inter (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i)) (ht : Tendsto J l (𝓝 J₀.1))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ)
    {ξ : TR.StripSections D.d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    [FiniteDimensional ℝ (TR.linearisation Φ J₀.1 ξ).ker]
    (hsurj : Function.Surjective (TR.linearisation Φ J₀.1 ξ))
    {U : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hU : U ∈ 𝓝 u) :
    ∀ᶠ i in l, (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D) (TR.upperTorus D)
      x.1 y.1 φ ∩ U).Nonempty := by
  obtain ⟨-, hW, hclass, hhol⟩ := hu
  obtain ⟨v, hv, hvd⟩ := exists_tendsto_disc hp hp' h x.2 y.2 hJ J₀.2.1 ht hW hξ hhol hsurj
  filter_upwards [hvd, hv.eventually hU, hv.eventually (TR.eventually_class_eq hW)]
    with i hi hiU hic
  exact ⟨v i, ⟨hJ i, hi.1, (hic hi.1).trans hclass, hi.2⟩, hiU⟩

/-- **Uniqueness.**  Near a regular disc of index one the discs of the class for each path are one
orbit, eventually. -/
theorem exists_nhds_isTranslate (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i)) (ht : Tendsto J l (𝓝 J₀.1))
    (hsm₀ : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    (hsm : ∀ᶠ i in l, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ)
    (hne : ∃ z z', u z ≠ u z') {ξ : TR.StripSections D.d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hsurj : Function.Surjective (TR.linearisation Φ J₀.1 ξ))
    (hdim : Module.finrank ℝ (TR.linearisation Φ J₀.1 ξ).ker = 1) :
    ∃ U ∈ 𝓝 u, ∀ᶠ i in l, ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 φ ∩ U, ∀ v' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i)
        (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ ∩ U, IsTranslate v v' := by
  set M := fun i => moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D) (TR.upperTorus D)
    x.1 y.1 φ
  set F := (l ×ˢ (𝓝 u ×ˢ 𝓝 u)) ⊓ 𝓟 {a | a.2.1 ∈ M a.1 ∧ a.2.2 ∈ M a.1}
  have hfst : Tendsto Prod.fst F l := tendsto_fst.mono_left inf_le_left
  have hsnd : Tendsto Prod.snd F (𝓝 u ×ˢ 𝓝 u) := tendsto_snd.mono_left inf_le_left
  have hmem : ∀ᶠ a in F, a.2.1 ∈ M a.1 ∧ a.2.2 ∈ M a.1 :=
    mem_inf_of_right (mem_principal_self _)
  have key := eventually_isTranslate_of_tendsto (J := fun a => J a.1) (l := F) hp hp' h
    (fun a => hJ a.1) J₀.2.1 (ht.comp hfst) hu hne hξ hsurj hdim hsm₀ (hfst.eventually hsm)
    (v := fun a => a.2.1) (v' := fun a => a.2.2) (tendsto_fst.comp hsnd) (tendsto_snd.comp hsnd)
    (hmem.mono fun a ha => ha.1) (hmem.mono fun a ha => ha.2)
  rw [eventually_inf_principal] at key
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 key
  obtain ⟨U, hU, hUQ⟩ := mem_prod_self_iff.1 hQ
  exact ⟨U, hU, hP.mono fun i hi v hv v' hv' =>
    hPQ hi (hUQ (mk_mem_prod hv.2 hv'.2)) ⟨hv.1, hv'.1⟩⟩

/-- The multiplicities at the basepoints of discs of a path of the data are non-negative. -/
theorem nonneg_of_mem_moduliSpace {a b : SymmetricProductSpace D.Surface D.d}
    {ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a b}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) a b ψ)
    (k : Fin D.k) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w k) ψ n) : 0 ≤ n := by
  obtain ⟨F, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  exact hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV J₀.2.2.1 hv
    (by rw [iUnion_union_distrib]; exact D.w_notMem k) hn

/-- **Compactness up to translation.**  Translates of a subsequence of discs in the class of
converging paths tend to a disc of the class for the limit. -/
theorem exists_tendsto_translate {j : ℕ} {w : Fin j → D.Surface} (hw : ∀ i, w i ∈ range D.w)
    {n₀ : Fin j → ℤ} (hlow : ∀ (x y : D.Generator)
      (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (μ : ℤ),
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) ψ n → n ≤ n₀ i) →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') → 1 ≤ μ)
    (hle : ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → n ≤ n₀ i)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
    {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (ht : Tendsto J atTop (𝓝 J₀.1))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈
      moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J n) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ)
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n))
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u n)) w‖ ^ 2) ≤ ENNReal.ofReal η) :
    ∃ (σ : ℕ → ℕ) (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ ∧
      (∀ n, IsTranslate (u (σ n)) (w n)) ∧ Tendsto w atTop (𝓝 v) := by
  choose hJ hW hclass hhol using hu
  refine (hasChainSubseq A.toNearlySymmetricData J₀.2 hJ ht T hW hhol hsm hsmall
    hB).exists_tendsto_translate_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun i => (hw i).elim fun k hk => hk ▸ D.w_notMem k) hle hμ
    (fun a b ψ v hv i n hn =>
      (hw i).elim fun k hk => nonneg_of_mem_moduliSpace A hv k (hk.symm ▸ hn))
    (fun a ha b hb ψ hψ v hv hne μ hμψ => hlow ⟨a, ha⟩ ⟨b, hb⟩ ψ μ hψ hμψ v hv hne)
    T.isClosedEmbedding.isEmbedding J₀.2.1 hW hclass

/-- **A subsequence has one class.**  Discs of classes `φ n` of paths tending to a path of the
data, with bounded Dirichlet integrals and small energy on small squares, smooth up to the
boundary, have a subsequence in one class. -/
theorem exists_subseq_class_eq {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
    {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (ht : Tendsto J atTop (𝓝 J₀.1))
    {φ : ℕ → WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈
      moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J n) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 (φ n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n))
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u n)) w‖ ^ 2) ≤ ENNReal.ofReal η) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1,
      ∀ᶠ n in atTop, φ (σ n) = Φ := by
  have := compactSpace_symmetricProduct D
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (TR.lowerTorus D) (TR.upperTorus D)) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  choose hJ hW hclass hhol using hu
  exact (hasChainSubseq A.toNearlySymmetricData J₀.2 hJ ht T hW hhol hsm hsmall
    hB).exists_subseq_whitneyClass_eq P T.isClosedEmbedding.isEmbedding J₀.2.1 hW hclass

/-- **Persistence of the counts in a regular class.**  Let the non-constant discs of the path
`J₀` of the data in classes with multiplicities at most `n₀` at the points `w` have index at least
one, and let its discs in such a class of index one be regular.  Paths tending to `J₀` have, eventually, as many
unparametrised discs as it in the class, finitely many at `J₀`, if their discs of the class are smooth up to the boundary
with exponential ends, have bounded Dirichlet integrals and have small energy on small squares,
uniformly. -/
theorem eventually_card_unparametrizedModuli_eq_of_regular (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p) {j : ℕ} {w : Fin j → D.Surface} (hw : ∀ i, w i ∈ range D.w)
    (hsm₀ : ∀ (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      TR.IsDisc A J₀ x y u → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    {n₀ : Fin j → ℤ} (hlow : ∀ (x y : D.Generator)
      (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (μ : ℤ),
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) ψ n → n ≤ n₀ i) →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') → 1 ≤ μ)
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
    [l.IsCountablyGenerated] (ht : Tendsto J l (𝓝 J₀.1))
    (hJ : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i))
    (hle : ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → n ≤ n₀ i)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hregφ : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 y.1 φ, TR.IsRegularDisc p J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (hsm : ∀ᶠ i in l, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    (hB : ∃ B : ℝ, ∀ᶠ i in l, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 φ, dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B)
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ i in l,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
          ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm u) w‖ ^ 2) ≤ ENNReal.ofReal η) :
    ∀ᶠ i in l,
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D)
          x.1 y.1 φ).Finite ∧
      Nat.card (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D) (TR.upperTorus D)
          x.1 y.1 φ) =
        Nat.card (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D)
          x.1 y.1 φ) := by
  classical
  let Ω := C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  have := secondCountableTopology_diskMaps D
  let J' := fun i => if IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i) then J i else J₀.1
  have hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J' i) := fun i => by
    simp only [J']
    split_ifs with hi
    exacts [hi, J₀.2.1]
  have hJ' : ∀ᶠ i in l, J' i = J i := hJ.mono fun i hi => if_pos hi
  have ht' : Tendsto J' l (𝓝 J₀.1) := ht.congr' (hJ'.mono fun i hi => hi.symm)
  let M : ι → Set Ω := fun i =>
    moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J' i) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ
  let M₀ : Set Ω :=
    moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ
  let π : Ω → Set Ω := fun v => {w | IsTranslate v w}
  have hπ : ∀ {v w : Ω}, IsTranslate v w → π v = π w := fun h => h.setOf_eq.symm
  have hπ' : ∀ {v w : Ω}, π v = π w → IsTranslate v w := fun {v w} h =>
    (h.symm ▸ IsTranslate.refl w : w ∈ π v)
  have hsm' : ∀ᶠ i in l, ∀ u ∈ M i, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
    filter_upwards [hsm, hJ'] with i hi he
    simpa only [M, he] using hi
  have hne : ∀ u ∈ M₀, ∃ z z', u z ≠ u z' := fun u hu =>
    CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ) hu.2.choose hu.2.choose_spec.1
  have hchart := fun u (hu : u ∈ M₀) => exists_regular_chart A hp hp' hindex hsm₀ hu (hne u hu)
    (hregφ u hu) hμ
  have hsm₀' : ∀ u ∈ M₀, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 :=
    fun u hu => hsm₀ x y u (TR.mem_moduliSpace_iff_isDisc.1 hu).1
  have hexists : ∀ u ∈ M₀, ∀ U ∈ 𝓝 u, ∀ᶠ i in l, (M i ∩ U).Nonempty := fun u hu U hU => by
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj, hfin, -, -⟩ := hchart u hu
    exact eventually_nonempty_inter A hp hp' h hac ht' hu hξ hsurj hU
  have hlocal : ∀ {k : Filter ι}
      {K : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      (∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (K i)) → Tendsto K k (𝓝 J₀.1) →
      (∀ᶠ i in k, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K i) (TR.lowerTorus D) (TR.upperTorus D)
        x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1) →
      ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∀ᶠ i in k, ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K i)
        (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ ∩ U, ∀ v' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
          (K i) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ ∩ U, IsTranslate v v' :=
    fun {k K} hK hKt hKsm u hu => by
      obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj, hfin, hdim, -⟩ := hchart u hu
      exact exists_nhds_isTranslate A hp hp' h hK hKt hsm₀' hKsm hu (hne u hu) hξ hsurj
        (by exact_mod_cast hdim)
  obtain ⟨B, hB⟩ := hB
  have hcompact : ∀ (q : ℕ → ι) (v : ℕ → Ω), Tendsto q atTop l → (∀ n, v n ∈ M (q n)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u ∈ M₀, ∃ w : ℕ → Ω,
        (∀ n, w n ∈ M (q (σ n)) ∧ π (w n) = π (v (σ n))) ∧ Tendsto w atTop (𝓝 u) := by
    intro q v hq hv
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hq.eventually (hJ'.and (hB.and hsm')))
    have hqK : Tendsto (fun n => q (n + K)) atTop l := hq.comp (tendsto_add_atTop_nat K)
    obtain ⟨σ, w, u, hσ, hu, hw, hlim⟩ := exists_tendsto_translate A hw hlow
      hle hμ T (ht'.comp hqK) (u := fun n => v (n + K)) (fun n => hv (n + K))
      (fun n => ((hK _ le_add_self).2.2 _ (hv (n + K))).1)
      (B := B) (fun n => (hK _ le_add_self).2.1 _ (by
        have h := hv (n + K)
        simpa only [M, (hK _ le_add_self).1] using h))
      fun η hη => by
        obtain ⟨r, hr, hev⟩ := hsmall η hη
        exact ⟨r, hr, (hqK.eventually (hev.and hJ')).mono fun n hn => hn.1 _ (by
          have h := hv (n + K)
          simpa only [M, hn.2] using h)⟩
    refine ⟨fun n => σ n + K, hσ.add_const K, u, hu, w, fun n => ⟨?_, (hπ (hw n)).symm⟩, hlim⟩
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (hw n)
    exact hτ ▸ translate_mem_moduliSpace (hv _) τ
  rcases l.eq_or_neBot with hl | hl
  · simp [hl]
  have hfin : (π '' M₀).Finite := by
    refine (finite_orbits_of_persistence T.isClosedEmbedding.isEmbedding (M₀ := M₀)
      (fun u hu τ => translate_mem_moduliSpace hu τ) (fun u hu => ?_) hexists
      fun q v hq hv => ?_).subset fun O ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩
    · obtain ⟨U, hU, hev⟩ := hlocal (k := l) (K := fun _ => J₀.1) (fun _ => J₀.2.1)
        tendsto_const_nhds (Eventually.of_forall fun _ => hsm₀') u hu
      exact ⟨U, hU, fun v hv => hev.exists.choose_spec v hv u ⟨hu, mem_of_mem_nhds hU⟩⟩
    · obtain ⟨σ, hσ, u, hu, w, hw, hlim⟩ := hcompact q v hq hv
      exact ⟨σ, hσ, u, hu, w, fun n => hπ' (hw n).2.symm, hlim⟩
  have key := OrbitPersistence.eventually_ncard_eq (lab := fun _ : Ω => ()) (π := π) (M := M)
    (M₀ := M₀) hfin hexists
    (fun u hu => (hlocal (k := l) (K := J') hac ht' hsm' u hu).imp fun U hU =>
      ⟨hU.1, hU.2.mono fun i hi v hv v' hv' => hπ (hi v hv v' hv')⟩)
    hcompact
    (fun u _ u' _ huu' q w _ hw hwlim => by
      obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq (hπ' huu')
      exact ⟨fun n => translate τ (w n), fun n => ⟨translate_mem_moduliSpace (hw n) τ,
        (hπ (GLUB.isTranslate_translate τ (w n))).symm⟩,
        tendsto_translate hwlim tendsto_const_nhds⟩)
    (fun q w w' _ hw u _ u' hu' hwlim hwlim' =>
      setOf_isTranslate_eq_of_tendsto (hne u' hu') (fun n => (hw n).2.2) hwlim hwlim')
    (fun _ _ => Eventually.of_forall fun _ => rfl) (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  have himage : ∀ K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ =
        π '' moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ :=
    fun K => Set.ext fun O => ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩⟩
  filter_upwards [key, hJ'] with i hi he
  refine ⟨(himage J₀.1).symm ▸ hfin, ?_⟩
  rw [himage, himage, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  simpa [M, M₀, he] using hi ()

/-- **Persistence of the counts.**  Paths tending to a path of the data that is regular in index
at most one have, eventually, as many unparametrised discs as it in a `w`-free class of index one,
if their discs of the class are smooth up to the boundary with exponential ends, have bounded
Dirichlet integrals and have small energy on small squares, uniformly. -/
theorem eventually_card_unparametrizedModuli_eq (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p) {j : ℕ} {w : Fin j → D.Surface} (hw : ∀ i, w i ∈ range D.w)
    (hsm₀ : ∀ (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      TR.IsDisc A J₀ x y u → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    (hreg : ∀ (x y : D.Generator)
      (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (μ : ℤ), μ ≤ 1 →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) w ψ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') →
          TR.IsRegularDisc p J₀.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
    [l.IsCountablyGenerated] (ht : Tendsto J l (𝓝 J₀.1))
    (hJ : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i))
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hsm : ∀ᶠ i in l, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    (hB : ∃ B : ℝ, ∀ᶠ i in l, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 φ, dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B)
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ i in l,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
          ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm u) w‖ ^ 2) ≤ ENNReal.ofReal η) :
    ∀ᶠ i in l,
      Nat.card (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (TR.lowerTorus D) (TR.upperTorus D)
          x.1 y.1 φ) =
        Nat.card (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D)
          x.1 y.1 φ) := by
  refine (eventually_card_unparametrizedModuli_eq_of_regular A hp hp' hindex hw hsm₀
    (n₀ := fun _ => 0) (fun a b ψ μ hψ hμψ v hv hne => ?_) T ht hJ
    (fun i n hn => ((hfree i n).1 hn).le) hμ (fun u hu => hreg x y φ 1 le_rfl hfree hμ
      u hu (CPT.not_forall_eq_of_isMaslovIndex_one
        (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ) hu.2.choose
        hu.2.choose_spec.1)) hsm hB hsmall).mono fun _ h => h.2
  by_contra hlt
  obtain ⟨_, _, _, _, _, _, -, _, -, -, -, -, h1⟩ := exists_regular_chart A hp hp' hindex hsm₀ hv
    hne (hreg a b ψ μ (by omega) (GLUA.isWFree_of_le_zero
      (fun i => (hw i).elim fun k hk => hk ▸ D.w_notMem k) hψ fun i n hn =>
        (hw i).elim fun k hk => nonneg_of_mem_moduliSpace A hv k (hk.symm ▸ hn))
      hμψ v hv hne) hμψ
  exact hlt h1

/-- A path that is regular for the hat complex is regular at the non-constant discs of classes
that avoid the basepoints. -/
theorem isRegularDisc_of_isHatRegular (hreg : D.IsHatRegular p J₀.1) {a b : D.Generator}
    {ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1}
    (hψ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 ψ)
    (hne : ∃ z z', u z ≠ u z') :
    TR.IsRegularDisc p J₀.1 (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u := by
  refine hreg a b ψ hψ u hu ?_
  by_contra! hconst
  obtain ⟨z, z', h⟩ := hne
  exact h ((hconst z).trans (hconst z').symm)

end FloerAnalysis.Persistence
