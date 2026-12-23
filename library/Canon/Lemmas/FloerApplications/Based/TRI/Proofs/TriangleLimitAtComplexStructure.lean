/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleBreaking
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleChartFamily
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleEnergy
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure

/-!
# Triangles for families near the complex structure, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

/-- Every non-constant holomorphic disc of `Sym^d(j)` between two families that has an end at the
generator `p` has a positive multiplicity at some point of `D₀`. -/
def MultiDiagram.HasPositiveDiscsAt {N : ℕ} (D : MultiDiagram N) {i j : Fin N}
    (D₀ : Set D.Surface) (p : D.Generator i j) : Prop :=
  ∀ (q q' : D.Generator i j) (e : D.DiscClass q q'), (q = p ∨ q' = p) →
    ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) q.1 q'.1 e, (∃ z z', w z ≠ w z') →
      ∃ s ∈ D₀, ∃ n, 0 < n ∧ HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve j) s e n

namespace MultiAnalyticData

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

include Δ in
/-- The complex structure is a path of the data. -/
theorem isNearlySymmetricPathFor_complexStructurePath :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I Δ.data_conditions.2.1 Δ.metric

/-- The constant family at the complex structure is a family over the triangle. -/
theorem isTriangleFamily_complexStructure (i j l : Fin N) :
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) 1
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  exact ⟨(ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn,
    fun z _ => ⟨⟨(hJ i j).1, Δ.isNearlySymmetricPathFor_complexStructurePath⟩, (hJ j l).1,
      Δ.isNearlySymmetricPathFor_complexStructurePath⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A holomorphic disc of the complex structure between two families has no negative
multiplicity. -/
theorem disc_multiplicity_nonneg_complexStructure {p p' : D.Generator i j} {e : D.DiscClass p p'}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p.1 p'.1 e)
    {q : D.Surface} (hq : q ∉ ⋃ k, range (D.curve i k) ∪ range (D.curve j k)) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
      q e n) : 0 ≤ n :=
  have hc : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  hasClassMultiplicity_nonneg (hc i) (hc j) (B := univ) (V := univ)
    (fun q _ => ⟨q, trivial, mem_connectedComponentIn ‹_›⟩) isOpen_univ (subset_univ _)
    (fun _ _ _ _ v => rfl) hw hq hn

variable (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
  fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- **One energy bound along a convergent sequence of families with varying paths.**  It holds
for every set of classes whose non-negative multiplicities at the marked points are bounded. -/
theorem exists_energy_bound_varying (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {T : ℝ}
    {J : ℕ → Fin 3 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J' : Fin 3 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (K n))
    (hfam' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J' 0) (J' 1) (J' 2) T K')
    (hK : Tendsto K atTop (𝓝 K'))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {P : D.TriClass x y v → Prop}
    (hbd : ∃ M : ℕ, ∀ ψ, P ψ → (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) :
    ∃ A : ℝ≥0, ∀ n, ∀ ψ, P ψ →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ,
        energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  have : CompactSpace ↥(insert K' (range K)) :=
    isCompact_iff_compactSpace.1 hK.isCompact_insert_range
  have hpaths : ∀ o : ↥(insert K' (range K)), ∃ P₁ P₂ P₃,
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric P₁ P₂ P₃ T o.1 := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [⟨_, _, _, hfam'⟩, ⟨_, _, _, hfam n⟩]
  choose P₁ P₂ P₃ hP using hpaths
  obtain ⟨C₁, hC₁, htame⟩ :=
    exists_taming_triangleFamily hg hV hdiag continuous_subtype_val hP
  obtain ⟨C, -, hC⟩ := exists_isTamedField_of_taming (g := Δ.metric) G hV hdiag hC₁
  obtain ⟨K₀, hK₀⟩ := Δ.exists_energy_le_of_isTamedField G (i := i) (j := j) (l := l)
  obtain ⟨M, hM⟩ := hbd
  refine ⟨C.toNNReal * K₀ * M, fun n ψ hψ u hu => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  exact hK₀ (K n) C.toNNReal (hfam n)
    (fun z hz => (hC (K n z) fun p hp a b hab' =>
      htame ⟨K n, mem_insert_of_mem _ (mem_range_self n)⟩ z hz p hp a b hab').mono
      (Real.le_coe_toNNReal C)) x y v ψ u hu
    (Δ.triangle_energy_ne_top G hij hjl hil (hJ n 0) (hJ n 1) (hJ n 2) (hfam n) hu) M
    (hM ψ hψ fun z hz m hm =>
      (multiplicity_nonneg_of_triangle Δ (hfam n) hu (Δ.marked_finite_and_off.2 z hz) hm).1)

/-- In an admissible diagram the classes that vanish at points with the basepoints among them are
bounded at the marked points. -/
theorem exists_bound_of_isAdmissible (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {D₀ : Set D.Surface} (hw : range D.w ⊆ D₀) (x : D.Generator i j)
    (y : D.Generator j l) (v : D.Generator i l) :
    ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → m ≤ (M : ℤ) := by
  obtain ⟨M, hM⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
  exact ⟨M, fun c hc => hM c (D.isWFreeTriangle_of_zero fun m => hc _ (hw ⟨m, rfl⟩))⟩

include Δ in
/-- **Compactness near the complex structure.**  Along families of structures that tend to the
complex structure the triangles in the classes with multiplicity zero at `D₀` are eventually in
each open set `O` and have each property `P` that all such triangles of the complex structure
have, provided that the non-negative classes among these are bounded at the marked points. -/
theorem eventually_mem_near_complexStructure (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {D₀ : Set D.Surface} (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, ∀ k, q ∉ range (D.curve i k) ∧ q ∉ range (D.curve j k) ∧
      q ∉ range (D.curve l k))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hpos₁ : D.HasPositiveDiscsAt D₀ x) (hpos₂ : D.HasPositiveDiscsAt D₀ y)
    (hpos₃ : D.HasPositiveDiscsAt D₀ v)
    (hbd : ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → m ≤ (M : ℤ))
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    {P : D.TriClass x y v → Prop}
    (hlim : ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      ∀ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) c, U ∈ O ∧ P c)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n))
    (hK : Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))) :
    ∀ᶠ n in atTop, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c, u ∈ O ∧ P c := by
  by_contra hbad
  obtain ⟨σ, hσ, hσbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
  push Not at hσbad
  choose c hc u hu hbad' using hσbad
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  set J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    complexStructurePath (SymmetricProductSpace D.Surface D.d)
  have hJ₀ := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hfam' := Δ.isTriangleFamily_complexStructure i j l
  have hK' : Tendsto (fun n => K (σ n)) atTop
      (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) :=
    hK.comp hσ.tendsto_atTop
  have huniq : ∀ {p q m} {e : D.TriClass (i := i) (j := j) (l := l) p q m} {s}, s ∈ D₀ →
      ∀ {a b : ℤ}, IsTriangleMultiplicity s e a → IsTriangleMultiplicity s e b → a = b :=
    fun hs _ _ ha hb => (existsUnique_isTriangleMultiplicity (fun k => (hoff _ hs k).1)
      (fun k => (hoff _ hs k).2.1) (fun k => (hoff _ hs k).2.2) _).unique ha hb
  have hfree : ∀ n, IsWFreeTriangle D.w (c n) := fun n m a =>
    ⟨fun h => huniq (hw ⟨m, rfl⟩) h (hc n _ (hw ⟨m, rfl⟩)), fun h => h ▸ hc n _ (hw ⟨m, rfl⟩)⟩
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_varying G hij hjl hil (J := fun n => J (σ n))
    (J' := fun _ => J₀) (fun n => hJ (σ n)) (fun n => hfam (σ n)) hfam' hK' hbd
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil
    (fun n => hfam (σ n)) hfam' hK' G (fun n => hJ (σ n) 0) (fun n => hJ (σ n) 1)
    (fun n => hJ (σ n) 2) hJ₀ hJ₀ hJ₀ hu hfree he (fun n => hA n _ (hc n) _ (hu n))
  obtain ⟨φ, x', y', v', c₀, U, hφ, hU, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil hu
    (fun z hz => (hfam'.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hJ₀.1 hJ₀.1 hJ₀.1 he h₁ h₂ h₃
  -- every splice keeps the multiplicities at `D₀` non-negative, and one that leads to the given
  -- vertices makes one of them positive
  set R : Bool → ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l),
      D.TriClass p q m → Prop := fun b p q m e =>
    (∀ s ∈ D₀, ∀ a, IsTriangleMultiplicity s e a → 0 ≤ a) ∧
      (b = true → p = x → q = y → m = v →
        ∃ s ∈ D₀, ∀ a, IsTriangleMultiplicity s e a → 0 < a) ∧
      (b = false → U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) e)
  have hstep : ∀ {b} {p q m} {e : D.TriClass (i := i) (j := j) (l := l) p q m} {p' q' m'}
      {e' : D.TriClass (i := i) (j := j) (l := l) p' q' m'} {k : D.Surface → ℤ},
      (∀ s ∈ D₀, 0 ≤ k s) → (p = x → q = y → m = v → ∃ s ∈ D₀, 0 < k s) →
      (∀ s ∈ D₀, ∀ a, IsTriangleMultiplicity s e' a → IsTriangleMultiplicity s e (k s + a)) →
      R b p' q' m' e' → R true p q m e := by
    intro b p q m e p' q' m' e' k hk0 hk hsplice hR'
    have hex := fun {s} (hs : s ∈ D₀) => exists_isTriangleMultiplicity
      (fun k => (hoff s hs k).1) (fun k => (hoff s hs k).2.1) (fun k => (hoff s hs k).2.2) e'
    refine ⟨fun s hs a ha => ?_, fun _ hp hq hm => ?_, fun h => absurd h (by simp)⟩
    · obtain ⟨a', ha'⟩ := hex hs
      rw [huniq hs ha (hsplice s hs a' ha')]
      linarith [hR'.1 s hs a' ha', hk0 s hs]
    · obtain ⟨s, hs, hks⟩ := hk hp hq hm
      obtain ⟨a', ha'⟩ := hex hs
      exact ⟨s, hs, fun a ha => by
        rw [huniq hs ha (hsplice s hs a' ha')]; linarith [hR'.1 s hs a' ha']⟩
  have hdisc : ∀ {a b : Fin N},
      (∀ s ∈ D₀, ∀ k, s ∉ range (D.curve a k) ∧ s ∉ range (D.curve b k)) →
      ∀ {p p' : D.Generator a b} {e : D.DiscClass p p'}
        {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.curve a))
        (torus (range ∘ D.curve b)) p.1 p'.1 e →
      ∃ k : D.Surface → ℤ, (∀ s ∈ D₀, 0 ≤ k s) ∧ (∀ s ∈ D₀,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
          s e (k s)) ∧
        ∀ g : D.Generator a b, D.HasPositiveDiscsAt D₀ g → (p = g ∨ p' = g) →
          (∃ z z', w z ≠ w z') → ∃ s ∈ D₀, 0 < k s := by
    intro a b ho p p' e w hw'
    have hex : ∀ s ∈ D₀, ∃ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a)
        (range ∘ D.curve b) s e n := fun s hs =>
      CLS.exists_hasClassMultiplicity (fun k => (ho s hs k).1) (fun k => (ho s hs k).2) e
    choose! k hk using hex
    refine ⟨k, fun s hs => disc_multiplicity_nonneg_complexStructure hw' ?_ (hk s hs), hk, 
      fun g hg he hne => ?_⟩
    · simp only [mem_iUnion, mem_union, not_exists, not_or]
      exact ho s hs
    · obtain ⟨s, hs, n, hn, hsn⟩ := hg p p' e he w hw' hne
      exact ⟨s, hs, (DiagramClasses.hasClassMultiplicity_unique (fun k => (ho s hs k).1)
        (fun k => (ho s hs k).2) (hk s hs) hsn).symm ▸ hn⟩
  obtain ⟨b, e₁, he₁, hev, huni⟩ := hR R
    ⟨fun s hs a ha => by
      obtain ⟨f, -, hnn, hm⟩ := HS.exists_nonneg_isTriangleDomain (B := univ) (V := univ)
        (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
        isOpen_univ (subset_univ _) (fun _ _ _ _ v => rfl)
        (fun p hp => ⟨p, mem_connectedComponentIn hp, trivial⟩) hU
      have h : ∀ a', (∀ k, s ∉ range (D.curve a' k)) → s ∉ Manifold3.circleSet (D.curve a') :=
        fun a' h h' => by obtain ⟨k, hk⟩ := mem_iUnion.1 h'; exact h k hk
      have hi := h i fun k => (hoff s hs k).1
      have hj := h j fun k => (hoff s hs k).2.1
      have hl := h l fun k => (hoff s hs k).2.2
      rw [(hm s hi hj hl a).1 ha]
      exact hnn s ⟨⟨trivial, fun hh => hh.elim hi hj⟩, hl⟩,
      fun h => absurd h (by simp), fun _ => hU⟩
    (fun b p p' q m d e hd hR' => by
      obtain ⟨w, hw', z, hz⟩ := hd
      obtain ⟨k, hk0, hkm, hk⟩ :=
        hdisc (fun s hs k => ⟨(hoff s hs k).1, (hoff s hs k).2.1⟩) hw'
      exact hstep hk0 (fun hp _ _ => hk x hpos₁ (Or.inl hp)
          ⟨z, ⟨I, by simp⟩, fun h => hz (h.trans (hw'.2.1.2.1 _ rfl))⟩)
        (fun s hs a ha => isTriangleMultiplicity_spliceFirst
          (fun k => (hoff s hs k).1) (fun k => (hoff s hs k).2.1) (fun k => (hoff s hs k).2.2)
          (hkm s hs) ha) hR')
    (fun b p q q' m d e hd hR' => by
      obtain ⟨w, hw', z, hz⟩ := hd
      obtain ⟨k, hk0, hkm, hk⟩ :=
        hdisc (fun s hs k => ⟨(hoff s hs k).2.1, (hoff s hs k).2.2⟩) hw'
      exact hstep hk0 (fun _ hq _ => hk y hpos₂ (Or.inl hq)
          ⟨z, ⟨I, by simp⟩, fun h => hz (h.trans (hw'.2.1.2.1 _ rfl))⟩)
        (fun s hs a ha => isTriangleMultiplicity_spliceSecond
          (fun k => (hoff s hs k).1) (fun k => (hoff s hs k).2.1) (fun k => (hoff s hs k).2.2)
          (hkm s hs) ha) hR')
    (fun b p q m m' d e hd hR' => by
      obtain ⟨w, hw', z, hz⟩ := hd
      obtain ⟨k, hk0, hkm, hk⟩ :=
        hdisc (fun s hs k => ⟨(hoff s hs k).1, (hoff s hs k).2.2⟩) hw'
      exact hstep hk0 (fun _ _ hm => hk v hpos₃ (Or.inr hm)
          ⟨z, ⟨-I, by simp⟩, fun h => hz (h.trans (hw'.2.1.1 _ rfl))⟩)
        (fun s hs a ha => add_comm a (k s) ▸ isTriangleMultiplicity_spliceThird
          (fun k => (hoff s hs k).1) (fun k => (hoff s hs k).2.1) (fun k => (hoff s hs k).2.2)
          ha (hkm s hs)) hR')
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  have hzero : ∀ s ∈ D₀, IsTriangleMultiplicity s e₁ 0 := fun s hs =>
    hN₀ N₀ le_rfl ▸ hc (φ N₀) s hs
  have hb : b = false := by
    by_contra hb
    obtain ⟨s, hs, hpos⟩ := he₁.2.1 (by simpa using hb) rfl rfl rfl
    exact lt_irrefl 0 (hpos 0 (hzero s hs))
  obtain ⟨hUO, hPe⟩ := hlim e₁ hzero U (he₁.2.2 hb)
  obtain ⟨n, hn₁, hn₂⟩ := (hev.and ((huni hb).eventually (hO.mem_nhds hUO))).exists
  exact hbad' (φ n) hn₂ (hn₁ ▸ hPe)

end MultiAnalyticData

end FarFloer.Based

end
