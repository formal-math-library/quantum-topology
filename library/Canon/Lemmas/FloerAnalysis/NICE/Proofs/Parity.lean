/-
The parity of the number of discs of index one without flat domains does not depend on the path.
-/
import Canon.FloerAnalysis.PositivityEnergy.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CONT.Assembly
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Ends
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilyDensity
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Finiteness
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.CPT.Proofs.DiagramChains
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold

/-!
# Invariance of the parity

Let `χ` be a class of index one whose non-negative domain avoids the basepoints, and let there be
no flat domain below that domain, as in a nice diagram.  The classes into which `χ` breaks have
domains below its own, so their discs of a family of paths of index at most zero are constant and
their non-constant discs of one path have index at least one.  So for a family that joins `J₀` to
`J₁` the solutions of `χ` form the interior of a compact one-manifold whose boundary points are
the orbits of the discs of `J₀` and of those of `J₁` in that class (Ozsváth and Szabó, p.48).
Their numbers agree modulo two.

## Main results

* `FloerAnalysis.NICE.eq_const_of_mem_discs`: solutions of index at most zero are constant.
* `FloerAnalysis.NICE.one_le_of_mem_moduliSpace`: non-constant discs have index at least one.
* `FloerAnalysis.NICE.finite_unparametrizedModuli_of_regular`: finitely many orbits at a regular
  path.
* `FloerAnalysis.NICE.ncard_mod_two_eq_of_isRegularMember`: the parity agrees, given a joining
  family whose solutions in the class are regular.
* `FloerAnalysis.NICE.finite_and_ncard_mod_two_eq_of_below`: finiteness and parity for two regular
  paths; `FloerAnalysis.NICE.finite_and_ncard_mod_two_eq`: the case without any flat domain.
-/

noncomputable section

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff ENNReal Topology

namespace FloerAnalysis.NICE

open Continuation (IsPathJoining discs)

variable {D : PointedDiagram} (A : AnalyticData D) {g : D.Surface → ℤ}
  (hflat : Cells.HasNoFlatDomainsBelow D g)
  {x₀ v₀ : D.Generator}
  {χ₀ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x₀.1 v₀.1}
  (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) χ₀ g) (hg0 : ∀ m, g (D.w m) = 0)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- If only one class `ι` carries an element at the upper end, that being `q₀`, and `ι` is
neutral, the pairs over the classes that compose to `χ` are the elements of `χ`. -/
private theorem nonempty_leftPairs_equiv {G α β : Type*} {C : G → G → Type*} {x v : G}
    {P : ∀ y, C x y → Prop} {Q : ∀ y, C y v → Prop} {O : ∀ y, C x y → Set α}
    {M : ∀ y, C y v → Set β} {j : ∀ y, C x y → C y v → C x v} {χ : C x v} {ι : C v v} {q₀ : β}
    (hχ : P v χ) (hι : Q v ι) (hj : j v χ ι = χ) (hq₀ : q₀ ∈ M v ι)
    (h : ∀ y φ ψ, Q y ψ → j y φ ψ = χ → ∀ q ∈ M y ψ, y = v ∧ q = q₀ ∧ HEq φ χ ∧ HEq ψ ι) :
    Nonempty ((Σ (y : G) (φ : {φ : C x y // P y φ})
      (ψ : {ψ : C y v // Q y ψ ∧ j y φ.1 ψ = χ}), O y φ.1 × M y ψ.1) ≃ O v χ) := by
  refine ⟨(Equiv.ofBijective (fun o => ⟨v, ⟨χ, hχ⟩, ⟨ι, hι, hj⟩, o, ⟨q₀, hq₀⟩⟩)
    ⟨fun o o' ho => ?_, fun i => ?_⟩).symm⟩
  · exact Subtype.ext (congrArg (fun i => i.2.2.2.1.1) ho)
  · obtain ⟨y, ⟨φ, hφ⟩, ⟨ψ, hψ, hjψ⟩, o, q, hq⟩ := i
    obtain ⟨rfl, rfl, hφχ, hψι⟩ := h y φ ψ hψ hjψ q hq
    obtain rfl := eq_of_heq hφχ
    obtain rfl := eq_of_heq hψι
    exact ⟨o, rfl⟩

/-- If only one class `ι` carries an element at the lower end, that being `q₀`, and `ι` is
neutral, the pairs over the classes that compose to `χ` are the elements of `χ`. -/
private theorem nonempty_rightPairs_equiv {G α β : Type*} {C : G → G → Type*} {x v : G}
    {P : ∀ y, C x y → Prop} {Q : ∀ y, C y v → Prop} {M : ∀ y, C x y → Set β}
    {O : ∀ y, C y v → Set α} {j : ∀ y, C x y → C y v → C x v} {χ : C x v} {ι : C x x} {q₀ : β}
    (hχ : Q x χ) (hι : P x ι) (hj : j x ι χ = χ) (hq₀ : q₀ ∈ M x ι)
    (h : ∀ y φ ψ, P y φ → j y φ ψ = χ → ∀ q ∈ M y φ, y = x ∧ q = q₀ ∧ HEq φ ι ∧ HEq ψ χ) :
    Nonempty ((Σ (y : G) (φ : {φ : C x y // P y φ})
      (ψ : {ψ : C y v // Q y ψ ∧ j y φ.1 ψ = χ}), M y φ.1 × O y ψ.1) ≃ O x χ) := by
  refine ⟨(Equiv.ofBijective (fun o => ⟨x, ⟨ι, hι⟩, ⟨χ, hχ, hj⟩, ⟨q₀, hq₀⟩, o⟩)
    ⟨fun o o' ho => ?_, fun i => ?_⟩).symm⟩
  · exact Subtype.ext (congrArg (fun i => i.2.2.2.2.1) ho)
  · obtain ⟨y, ⟨φ, hφ⟩, ⟨ψ, hψ, hjψ⟩, ⟨q, hq⟩, o⟩ := i
    obtain ⟨rfl, rfl, hφι, hψχ⟩ := h y φ ψ hφ hjψ q hq
    obtain rfl := eq_of_heq hφι
    obtain rfl := eq_of_heq hψχ
    exact ⟨o, rfl⟩

include hg hg0 in
/-- A non-negative domain below a domain `g` at the marked points is below it off the curves, and
zero at the basepoints if `g` is. -/
private theorem below_of_le_marked {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q)
    (hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ g z) :
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ g q) ∧ ∀ m, f (D.w m) = 0 := by
  refine ⟨fun q hq => ?_, fun m => ?_⟩
  · have hq' : q ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k) := by rwa [iUnion_union_distrib]
    obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion q hq'
    have hmem : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun hm =>
      connectedComponentIn_subset _ _ hzc (by rwa [iUnion_union_distrib])
    have key : ∀ {a b : D.Generator}
        {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1}
        {h : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ h → h z = h q :=
      fun {a b ψ h} hh => ((hh z hmem _).1 (CLS.hasClassMultiplicity_of_mem_connectedComponentIn
        (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hq' hzc
        ((hh q hq _).2 rfl))).symm
    have := hle z hz _ ((hf z hmem _).2 rfl)
    rwa [key hf, key hg] at this
  · exact le_antisymm ((hle _ (A.w_mem m) _ ((hf _ (D.w_notMem m) _).2 rfl)).trans (hg0 m).le)
      (hpos _ (D.w_notMem m))

include hflat hg hg0

/-- **Solutions of index at most zero are constant**, and join a generator to itself. -/
theorem eq_const_of_mem_discs (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ g z) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hμ0 : μ ≤ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    x = y ∧ ∀ z, u z = x.1 := by
  obtain ⟨f, hf, hpos⟩ := Continuation.exists_nonneg_isDomain A hK hu
  obtain ⟨hfg, hfw⟩ := below_of_le_marked A hg hg0 hf hpos hle
  obtain ⟨hf0, hxy⟩ := hflat x y φ f μ hf hfw hpos hfg
    ((existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).2.2 μ f hμ hf) hμ0
  refine ⟨hxy, ?_⟩
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨F, ⟨-, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := Continuation.exists_energy_le_mul A G h hK
  have hle := hC x y φ u hu 0 fun z hz n hn => by
    have hz' : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h =>
      disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
    rw [(hf z hz' n).1 hn, hf0 z hz', Nat.cast_zero]
  rw [Nat.cast_zero, mul_zero] at hle
  obtain ⟨-, hW, -, hsm, -⟩ := hu
  have hconst : EqOn (diskExtension u) (fun _ => diskExtension u 0) (closedBall (0 : ℂ) 1) :=
    (show EqOn (diskExtension u) (fun _ => diskExtension u 0) (ball 0 1) from fun w hwb =>
      eq_of_energy_eq_zero isOpen_ball (convex_ball 0 1).isPreconnected (hsm.of_le (by simp))
        (nonpos_iff_eq_zero.1 hle) hwb (mem_ball_self one_pos)).of_subset_closure
      (MultiplicityUnique.continuousOn_diskExtension u) continuousOn_const
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  have hval : ∀ z : closedBall (0 : ℂ) 1, u z = diskExtension u 0 := fun z =>
    (dif_pos z.2).symm.trans (hconst z.2)
  exact fun z => by rw [hval z, ← hW.1 StripPath.bottomPoint rfl, hval StripPath.bottomPoint]

/-- **Non-constant discs of one path have index at least one.** -/
theorem one_le_of_mem_moduliSpace
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {p q : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q}
    (hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ g z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) p q φ) (hne : ∃ z z', u z ≠ u z') {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) : 1 ≤ μ := by
  have hW : IsWhitneyDisk _ _ p q u := hu.2.choose
  by_contra hlt
  obtain ⟨F, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  obtain ⟨hfg, hfw⟩ := below_of_le_marked A hg hg0 (x := ⟨p, (ends_mem_tori hW).1⟩)
    (y := ⟨q, (ends_mem_tori hW).2⟩) hf hpos hle
  obtain ⟨hf0, -⟩ := hflat ⟨p, (ends_mem_tori hW).1⟩ ⟨q, (ends_mem_tori hW).2⟩ φ f μ hf hfw hpos hfg
    ((existsUnique_isMaslovIndex_and_index_formula_proved D ⟨p, (ends_mem_tori hW).1⟩
      ⟨q, (ends_mem_tori hW).2⟩ φ).2.2 μ f hμ hf) (by omega)
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le_proved D
  obtain ⟨g, hg, -, hconst⟩ :=
    (hG A J hJ ⟨p, (ends_mem_tori hW).1⟩ ⟨q, (ends_mem_tori hW).2⟩ φ).1 u hu
  have hu' : ∀ z, u z = p := hconst fun w hw' => by
    rw [← (hg w hw' _).1 ((hf w hw' _).2 rfl), hf0 w hw']
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hu' z).trans (hu' z').symm)

omit hflat hg hg0 in
/-- The class of the constant disc at a generator has multiplicity zero at the marked points, index
zero, is neutral for juxtaposition and contains a solution of every joining family. -/
theorem exists_constClass (h : IsPathJoining K J₀ J₁ T) (x : D.Generator) :
    ∃ ι : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1,
      ((∀ z ∈ A.marked, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z ι 0) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ι 0) ∧
      ContinuousMap.const _ x.1 ∈
        discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 ι ∧
      ι = (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) := by
  have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
      (ContinuousMap.const _ x.1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  have hι : (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) =
      (Quot.mk _ ⟨_, hW⟩ :
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1) :=
    (Equiv.symm_apply_eq _).2 rfl
  obtain ⟨F, ⟨-, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  refine ⟨Quot.mk _ ⟨_, hW⟩, ⟨fun z hz => ?_, hι ▸
    MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2⟩,
    ?_, hι.symm⟩
  · exact hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
      (fun k hk => disjoint_left.1 hoff hz (mem_iUnion.2 ⟨k, Or.inl hk⟩)) x.2 rfl
  · have hev : ∀ z ∈ ball (0 : ℂ) 1,
        diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) x.1) z = x.1 := fun z hz => by
      simp [diskExtension, dif_pos (ball_subset_closedBall hz)]
    refine ⟨h.isAlmostComplexFamily, hW, rfl, contMDiffOn_const.congr hev, fun z hz => ?_⟩
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero (K (stripTime z) (stripCoordinate z) _)).symm

/-- **Finitely many orbits.**  At a path at which the discs of a class of index one that avoids the
basepoints are regular, they form finitely many orbits. -/
theorem finite_unparametrizedModuli_of_regular {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ g z)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  have huniq : ∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν → ν = 1 := fun ν hν =>
    (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).1.unique hν hμ
  have hne : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun u hu =>
    CPT.not_forall_eq_of_isMaslovIndex_one huniq hu.2.choose hu.2.choose_spec.1
  have hM : TR.nonconstantDiscs (A := A) ⟨J, hJ⟩ x y φ = moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ :=
    Subset.antisymm (fun u hu => hu.1) fun u hu => ⟨hu, hne u hu⟩
  have hcharts := ((TR.regular_moduli (J := ⟨J, hJ⟩) hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    (TR.hasSmoothDiscs A x y) (fun u hu => hreg u hu.1) hμ).2 1 rfl)
  rw [hM] at hcharts
  obtain ⟨F, ⟨hfin, hoff, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ Tg.contMDiff x y φ
  -- the marked points as a finite family
  obtain ⟨k, pt, -, hpt⟩ := hfin.fin_param
  have hptm : ∀ i, pt i ∈ A.marked := fun i => hpt.subset (mem_range_self i)
  refine finite_orbits_of_seq_compact (fun u => ?_) (fun u hu v huv => ?_)
    (fun u hu c d hc hd hcd => ?_) fun u hu =>
      (A.hasChainSubseq hJ Tg (fun _ => hw) hu fun n => hB _ (hu n)).exists_tendsto_translate_class
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        (fun i h => disjoint_left.1 hoff (hptm i) (by rwa [iUnion_union_distrib]))
        (n₀ := g ∘ pt) (fun l n hn => hle _ (hptm l) n hn) hμ
        (fun p q ψ v hv l n hn => hasClassMultiplicity_nonneg
          (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
          A.meetsEveryRegion hV hBV hJ.2.1 hv
          (disjoint_left.1 hoff (hptm l)) hn)
        (fun p _ q _ ψ hψ v hv hne' ν hν => one_le_of_mem_moduliSpace A hflat hg hg0 hJ
          (fun z hz n hn => by obtain ⟨l, rfl⟩ := hpt.superset hz; exact hψ l n hn) hv hne' hν)
        Tg.isClosedEmbedding.isEmbedding (hu 0).1 (fun n => (hu n).2.choose)
        fun n => (hu n).2.choose_spec.1
  · obtain ⟨Φ, hΦ⟩ := hcharts u
    exact ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hΦ⟩
  · obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq huv
    exact translate_mem_moduliSpace hu τ
  · have e : ∀ {a : ℝ} (ha : |a| < 1),
        diskShift (-(2 / Real.pi) * Real.artanh a) = diskTranslation a ha := fun ha => by
      simp only [diskShift, shiftParam_artanh ha]
    set τ := -(2 / Real.pi) * Real.artanh c with hτ
    set σ := -(2 / Real.pi) * Real.artanh d with hσ
    rw [← e hc, ← e hd, ← hτ, ← hσ] at hcd
    have h0 : τ - σ = 0 := eq_zero_of_comp_diskShift_eq (hne u hu) (by
      rw [sub_eq_add_neg, diskShift_add, ← ContinuousMap.comp_assoc, hcd, ContinuousMap.comp_assoc,
        ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.comp_id])
    rw [← shiftParam_artanh hc, ← shiftParam_artanh hd, ← hτ, ← hσ, sub_eq_zero.1 h0]

/-- **The parity agrees.**  Let a family of paths of the data join `J₀` to `J₁` and let its
solutions in a class of index one that avoids the basepoints be regular, and the discs of both
paths in this class as well.  Then the numbers of orbits agree modulo two: each is glued to the
constant solution at one of its ends. -/
theorem ncard_mod_two_eq_of_isRegularMember {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {x v : D.Generator}
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1}
    (hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ n → n ≤ g z)
    (hgpos : ∀ z ∈ A.marked, 0 ≤ g z)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1)
    (hreg₀ : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 v.1 χ,
      TR.IsRegularDisc p J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 u)
    (hreg₁ : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 v.1 χ,
      TR.IsRegularDisc p J₁ (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 u)
    (hreg : ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ,
      Continuation.IsRegularMember p K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 v.1 u) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 v.1 χ).ncard % 2 =
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 v.1 χ).ncard % 2 := by
  obtain ⟨F, ⟨-, hoff, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hJ₀ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  have hJ₁ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  have hfin₀ := finite_unparametrizedModuli_of_regular A hflat hg hg0 hp hp' hJ₀ hle hw hμ hreg₀
  have hfin₁ := finite_unparametrizedModuli_of_regular A hflat hg hg0 hp hp' hJ₁ hle hw hμ hreg₁
  have hI : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hsm : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
      (hJ : A.IsPath J) {r : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 v.1 χ →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) r ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) r x.1 v.1 := fun hJ _ hr =>
    TR.hasSmoothDiscs A x v ⟨_, hJ⟩ _ (TR.mem_moduliSpace_iff_isDisc.1 hr).1
  have hregι : ∀ a : D.Generator, Continuation.IsRegularMember p K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) a.1 a.1 (ContinuousMap.const _ a.1) := fun a =>
    Continuation.isRegularMember_const (A := A.toNearlySymmetricData) hp hp' h hK a
  have hnn : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        ∀ z ∈ A.marked, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z ψ n → 0 ≤ n :=
    fun hJ p q ψ u hu z hz n hn => hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
      (disjoint_left.1 hoff hz) hn
  let Q := fun (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q) =>
    ∀ z ∈ A.marked, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z ψ n → n ≤ g z
  -- the constant solutions are the only ones of index zero
  choose ι hι hιmem hιrefl using exists_constClass A h
  have hzero : ∀ {a b : D.Generator}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1},
      Q a.1 b.1 ψ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0 →
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1 ψ,
        a = b ∧ u = ContinuousMap.const _ a.1 ∧ HEq ψ (ι a) := by
    intro a b ψ hψ u hu
    obtain ⟨rfl, hval⟩ := eq_const_of_mem_discs A hflat hg hg0 h hK hψ.1 hψ.2 le_rfl hu
    obtain rfl : u = ContinuousMap.const _ a.1 := ContinuousMap.ext hval
    obtain ⟨-, _, rfl, -⟩ := id hu
    obtain ⟨-, _, hc, -⟩ := hιmem a
    exact ⟨rfl, rfl, heq_of_eq hc⟩
  let O := fun J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 v.1 χ
  let Cls := fun a b : D.Generator =>
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1
  let Av := fun (μ : ℤ) {a b : D.Generator} (φ : Cls a b) =>
    Q a.1 b.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ
  have hQι : ∀ a, Q a.1 a.1 (ι a) := fun a z hz n hn =>
    (DiagramClasses.hasClassMultiplicity_unique
      (fun k hk => disjoint_left.1 hoff hz (mem_iUnion.2 ⟨k, Or.inl hk⟩))
      (fun k hk => disjoint_left.1 hoff hz (mem_iUnion.2 ⟨k, Or.inr hk⟩)) hn
      ((hι a).1 z hz)).le.trans (hgpos z hz)
  let LP := Σ (y : D.Generator) (φ : {φ : Cls x y // Av 1 φ})
    (ψ : {ψ : Cls y v // Av 0 ψ ∧ juxtapose φ.1 ψ = χ}),
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ.1 ×
      discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 v.1 ψ.1
  let RP := Σ (y : D.Generator) (φ : {φ : Cls x y // Av 0 φ})
    (ψ : {ψ : Cls y v // Av 1 ψ ∧ juxtapose φ.1 ψ = χ}),
    discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1 ×
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ.1
  have hzero₀ : ∀ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Av 0 ψ → juxtapose φ ψ = χ →
      ∀ q ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 v.1 ψ,
        y = v ∧ q = ContinuousMap.const _ v.1 ∧ HEq φ χ ∧ HEq ψ (ι v) := by
    intro y φ ψ hψ hj q hq
    obtain ⟨rfl, rfl, hψι⟩ := hzero hψ q hq
    obtain rfl : ψ = ι y := eq_of_heq hψι
    rw [hιrefl, (juxtapose_refl x.2 y.2 φ).1] at hj
    exact ⟨rfl, rfl, heq_of_eq hj, HEq.rfl⟩
  have hzero₁ : ∀ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Av 0 φ → juxtapose φ ψ = χ →
      ∀ q ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
        y = x ∧ q = ContinuousMap.const _ x.1 ∧ HEq φ (ι x) ∧ HEq ψ χ := by
    intro y φ ψ hφ hj q hq
    obtain ⟨rfl, rfl, hφι⟩ := hzero hφ q hq
    obtain rfl : φ = ι x := eq_of_heq hφι
    rw [hιrefl, (juxtapose_refl x.2 v.2 ψ).2] at hj
    exact ⟨rfl, rfl, HEq.rfl, heq_of_eq hj⟩
  have hj₀ : juxtapose χ (ι v) = χ := by rw [hιrefl, (juxtapose_refl x.2 v.2 χ).1]
  have hj₁ : juxtapose (ι x) χ = χ := by rw [hιrefl, (juxtapose_refl x.2 v.2 χ).2]
  have hL : Nonempty (LP ≃ O J₀) := nonempty_leftPairs_equiv (C := Cls) (v := v)
    (P := fun y => Av 1 (b := y)) (Q := fun y => Av 0 (a := y))
    (j := fun y φ ψ => juxtapose φ ψ) ⟨hle, hμ⟩ ⟨hQι v, (hι v).2⟩ hj₀ (hιmem v) hzero₀
  have hR : Nonempty (RP ≃ O J₁) := nonempty_rightPairs_equiv (C := Cls) (x := x)
    (P := fun y => Av 0 (b := y)) (Q := fun y => Av 1 (a := y))
    (j := fun y φ ψ => juxtapose φ ψ) ⟨hle, hμ⟩ ⟨hQι x, (hι x).2⟩ hj₁ (hιmem x) hzero₁
  obtain ⟨eL⟩ := hL
  obtain ⟨eR⟩ := hR
  have := hfin₀.to_subtype
  have := hfin₁.to_subtype
  have hmoff : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz hm => disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  obtain ⟨P, _, _, _, _, ⟨eP⟩⟩ := Continuation.exists_compactification_of_class (K := K) (Q := Q)
    (fun {m p ψ} hp hu hχ' i z hz n hn =>
      GLUA.multiplicity_le_of_juxtaposeChain (w := fun _ : Fin 1 => z) (n₀ := fun _ => g z)
        (fun _ => hmoff z hz) hp (fun _ n hn => hχ' z hz n hn)
        (fun j _ n hn => by
          obtain ⟨u, hu' | hu' | hu'⟩ := hu j
          · exact hnn hJ₀ _ _ _ u hu' z hz n hn
          · obtain ⟨f, hf, hpos⟩ := Continuation.exists_nonneg_isDomain A hK
              (x := ⟨_, hp j.castSucc⟩) (y := ⟨_, hp j.succ⟩) hu'
            rw [(hf _ (hmoff z hz) n).1 hn]
            exact hpos _ (hmoff z hz)
          · exact hnn hJ₁ _ _ _ u hu' z hz n hn) i 0 n hn)
    (fun p q ψ hψ u hu hne μ hμψ =>
      one_le_of_mem_moduliSpace A hflat hg hg0 hJ₀ hψ hu hne hμψ)
    (fun p q ψ hψ u hu hne μ hμψ =>
      one_le_of_mem_moduliSpace A hflat hg hg0 hJ₁ hψ hu hne hμψ)
    (fun p q ψ hψ u hu μ hμψ => by
      have hW : IsWhitneyDisk _ _ p q u := hu.2.choose
      by_contra hlt
      obtain ⟨hpq, hval⟩ := eq_const_of_mem_discs A hflat hg hg0 h hK
        (x := ⟨p, (ends_mem_tori hW).1⟩)
        (y := ⟨q, (ends_mem_tori hW).2⟩) hψ hμψ (by omega) hu
      obtain rfl : p = q := congrArg Subtype.val hpq
      obtain ⟨-, hW', rfl, -⟩ := hu
      have h0 := MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper
        D.crosses ((ends_mem_tori hW).1)
      rw [← CPT.classEquiv_mk_of_forall_eq (ends_mem_tori hW).1 hW' hval] at h0
      erw [Equiv.symm_apply_apply] at h0
      obtain ⟨_, -, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (Quot.mk _ ⟨u, hW'⟩ :
          WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p p)
      exact absurd ((huniq _ hμψ).trans (huniq 0 h0).symm) (by omega))
    Tg.isClosedEmbedding.isEmbedding χ ⟨hle, hμ⟩ (fun u => (
      Continuation.exists_chart_of_isRegularMember h hK hp hp' u (hreg _ u.2) (n := 1)
        fun _ _ _ _ _ _ hc _ hξ hs =>
          (Continuation.finrank_ker_of_surjective h hK hp hp' u.2 hc hξ hs hμ).imp id
            fun h1 => Int.ofNat_inj.1 h1).elim fun Φ hΦ =>
      ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hΦ⟩)
    (Finite.of_equiv _ eL.symm) (Finite.of_equiv _ eR.symm)
    (Continuation.exists_subseq_chain_of_class A h hK Tg hw)
    (fun y φ ψ hφ hψ hj r hr q hq => by
      obtain ⟨rfl, rfl, hφχ, -⟩ := hzero₀ y φ ψ hψ hj q hq
      obtain rfl := eq_of_heq hφχ
      exact Continuation.exists_gluing_disc_member h hK hp hp' hI
        Tg.isClosedEmbedding.isEmbedding hμ hj hr (hsm hJ₀ hr).1 (hsm hJ₀ hr).2 (hreg₀ r hr) hq
        (hregι _) hψ.2)
    (fun y φ ψ hφ hψ hj q hq r hr => by
      obtain ⟨rfl, rfl, -, hψχ⟩ := hzero₁ y φ ψ hφ hj q hq
      obtain rfl := eq_of_heq hψχ
      exact Continuation.exists_gluing_member_disc h hK hp hp' hI
        Tg.isClosedEmbedding.isEmbedding hμ hj hq (hregι _) hφ.2 hr (hsm hJ₁ hr).1 (hsm hJ₁ hr).2
        (hreg₁ r hr))
  have e' : ↥((𝓡∂ 1).boundary P) ≃ O J₁ ⊕ O J₀ := eP.trans (Equiv.sumCongr eR eL)
  have h2 := OneManifold.even_ncard_boundary (N := P)
  rw [← Nat.card_coe_set_eq, Nat.card_congr e', Nat.card_sum, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.even_iff] at h2
  show (O J₀).ncard % 2 = (O J₁).ncard % 2
  omega

omit hflat hg hg0 in
/-- **Finiteness and invariance of the parity below a domain.**  Let the class `φ` of index one
have a non-negative domain `f` that is zero at the basepoints, and let there be no flat domain
below it.  At two paths regular at the discs of `φ` its orbits are finitely many and agree in
number modulo two: a generic family joins the paths. -/
theorem finite_and_ncard_mod_two_eq_of_below {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (hJ : A.IsPath J) (hJ' : A.IsPath J') (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    {f : D.Surface → ℤ} (hflat : Cells.HasNoFlatDomainsBelow D f)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hf0 : ∀ m, f (D.w m) = 0)
    (hfpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hreg' : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      TR.IsRegularDisc p J' (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard % 2 =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard % 2 := by
  obtain ⟨F, ⟨-, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmoff : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz hm => disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  have hw := (hf.isWFree_iff fun m => D.w_notMem m).2 hf0
  have hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ f z :=
    fun z hz n hn => ((hf z (hmoff z hz) n).1 hn).le
  obtain ⟨K, h, hK, hKreg⟩ := Continuation.exists_genericFamily A hp hp' hJ hJ'
  refine ⟨finite_unparametrizedModuli_of_regular A hflat hf hf0 hp hp' hJ hle hw hμ hreg,
    finite_unparametrizedModuli_of_regular A hflat hf hf0 hp hp' hJ' hle hw hμ hreg',
    ncard_mod_two_eq_of_isRegularMember A hflat hf hf0 hp hp' h hK hle
      (fun z hz => hfpos z (hmoff z hz)) hw hμ hreg hreg' fun u hu => hKreg x y φ u hu ?_⟩
  exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
    hμ one_ne_zero hu.2.choose hu.2.choose_spec.1

omit hflat hg hg0 in
/-- **Finiteness and invariance of the parity.**  In a diagram without flat domains, at two paths
regular at the discs of a class of index one that avoids the basepoints the orbits of this class
are finitely many and agree in number modulo two. -/
theorem finite_and_ncard_mod_two_eq (hflat : Cells.HasNoFlatDomains D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (hJ : A.IsPath J) (hJ' : A.IsPath J') (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hreg' : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      TR.IsRegularDisc p J' (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard % 2 =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard % 2 := by
  obtain ⟨F, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  by_cases hne : ∃ L, (L = J ∨ L = J') ∧ (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) L
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty
  · obtain ⟨L, hL, u, hu⟩ := hne
    obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV
      (show A.IsPath L by rcases hL with rfl | rfl <;> assumption).2.1 hu
    exact finite_and_ncard_mod_two_eq_of_below A hp hp' J J' hJ hJ' x y φ (hflat.below f) hf
      (fun m => (hw m _).1 ((hf _ (D.w_notMem m) _).2 rfl)) hpos hμ hreg hreg'
  · have he : ∀ L, (L = J ∨ L = J') → unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) L
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ := fun L hL =>
      eq_empty_iff_forall_notMem.2 fun O hO => by
        obtain ⟨u, hu, -⟩ := hO
        exact hne ⟨L, hL, u, hu⟩
    simp [he J (Or.inl rfl), he J' (Or.inr rfl)]

end FloerAnalysis.NICE
