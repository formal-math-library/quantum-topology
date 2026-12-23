/-
Lemmas only: every generator of the middle pair of a marked thin slide is a cycle.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideCycle
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ThinSlideMaps
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinPeriodic

/-!
# The cycles of the middle pairs of marked thin slides

Without the further points, some system of the circles before a slide and the thin family has zero
differential at generic paths.  Two classes with the same ends that miss the basepoints differ by a
periodic domain, which vanishes at the avoided further points, so the classes that miss them too
are all or none and every generator stays a cycle (Ozsváth and Szabó, Section 9.2, with signs).

## Main results

* `FarFloer.Signs.blockedDifferential_single_eq_zero_of_hatSigned`: cycles with further points.
* `FarFloer.Signs.hasThinMiddleCycles_of_isotopy`: the middle pairs of marked thin slides.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- **Zero hat differential, zero blocked differential**, when the periodic domains that vanish at
the basepoints vanish at the further points. -/
theorem blockedDifferential_single_eq_zero_of_hatSigned
    (hoff : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hper : ∀ φ : D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) φ →
        ∀ p ∈ z, φ p = 0)
    {A : AnalyticData D}
    {o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h0 : Based.hatSigned (A := toBasedData A) o J = 0) (x : D.Generator) :
    blockedDifferential z o J (single x 1) = 0 := by
  classical
  refine Finsupp.ext fun y => ?_
  rw [blockedDifferential_single_apply, Finsupp.zero_apply]
  have hhat : o.signedCount J x y (Based.IsHatClass (toBasedDiagram D) x y) = 0 := by
    have := D.finite_generator
    have := Fintype.ofFinite ↥(univ : Set D.Generator)
    have h : o.signedDifferential J (Based.IsHatClass (toBasedDiagram D)) univ
        (single ⟨x, trivial⟩ 1) ⟨y, trivial⟩ = 0 :=
      DFunLike.congr_fun (LinearMap.congr_fun h0 (single ⟨x, trivial⟩ 1)) ⟨y, trivial⟩
    simpa [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      Finsupp.finsetSum_apply, single_apply] using h
  have hsame : ∀ φ φ', Based.IsHatClass (toBasedDiagram D) x y φ →
      IsBlockedClass D z x y φ' → IsBlockedClass D z x y φ := fun φ φ' h h' => by
    obtain ⟨f, μ, hf, -⟩ := exists_hasClass φ
    obtain ⟨f', μ', hf', -⟩ := exists_hasClass φ'
    have hw : ∀ m, f (D.w m) = 0 ∧ f' (D.w m) = 0 := fun m =>
      ⟨((hf _ (D.w_notMem m) 0).1 ((h.2 m 0).2 rfl)).symm,
        ((hf' _ (D.w_notMem m) 0).1 ((h'.2.1 m 0).2 rfl)).symm⟩
    have hP := IsDomain.isPeriodicDomain_sub (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) hf hf' (B := range D.w) (by
        rintro _ ⟨m, rfl⟩
        rw [(hw m).1, (hw m).2])
    obtain ⟨h1, h2, -⟩ := (isBlockedClass_empty_iff x y φ).2 h
    refine ⟨h1, h2, fun p hp n => ?_⟩
    have hzero : f p = 0 := by
      have h'p : f' p = 0 := ((hf' p (hoff p hp) 0).1 ((h'.2.2 p hp 0).2 rfl)).symm
      have hd : f' p - f p = 0 := hper _ hP p hp
      omega
    exact (hf p (hoff p hp) n).trans (by rw [hzero, eq_comm])
  have hle : ∀ φ, IsBlockedClass D z x y φ → Based.IsHatClass (toBasedDiagram D) x y φ := fun φ h =>
    (isBlockedClass_empty_iff x y φ).1
      ⟨h.1, h.2.1, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  by_cases hex : ∃ φ, IsBlockedClass D z x y φ
  · obtain ⟨φ', h'⟩ := hex
    rw [show IsBlockedClass D z x y = Based.IsHatClass (toBasedDiagram D) x y from
      funext fun φ => propext ⟨hle φ, fun h => hsame φ φ' h h'⟩]
    exact hhat
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => hex ⟨φ, h⟩

/-- **The middle pairs of marked thin slides**: with any number of basepoints some system has every
generator as a cycle, when isotopies of admissible based diagrams off the basepoints keep the hat
groups. -/
theorem hasThinMiddleCycles_of_isotopy
    (hiso : ∀ (E : Based.BasedDiagram) (a c : Fin E.d → Circle → E.Surface)
      (ha : Based.Isotopy.IsDiagramFamily E a) (hc : Based.Isotopy.IsDiagramFamily E c)
      (hx : CurveFamily.Crosses a c), 2 ≤ E.d → E.IsAdmissible →
      (Based.Isotopy.withCircles ha hc hx).IsAdmissible →
      IsSmoothCircleIsotopy (range E.w) E.lower a → IsSmoothCircleIsotopy (range E.w) E.upper c →
        Based.HasHatPartners E (Based.Isotopy.withCircles ha hc hx)) :
    HasThinMiddleCycles := by
  classical
  intro D z B hcore
  obtain ⟨ν₀, hν₀, hparam⟩ := exists_thinZone (B := B) isOpen_univ (subset_univ _)
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  filter_upwards [hparam ν hν] with η ⟨P, _⟩ hc hbc hadm A θ Good hGood O hO
  have hconst : IsSmoothCircleIsotopy (range D.w) B.coreCurve B.coreCurve :=
    ⟨fun i p => B.coreCurve i p.2, fun i => (hcore.isSmoothEmbedding i).contMDiff.comp
      contMDiff_snd, rfl, rfl, fun _ _ => ⟨fun i => ⟨hcore.isSmoothEmbedding i, disjoint_left.2
        fun p hp ⟨m, hm⟩ => hcore.w_notMem m (hm ▸ mem_iUnion.2 ⟨i, hp⟩)⟩, hcore.disjoint⟩⟩
  have hd : 2 ≤ D.d := by
    have : 1 < Fintype.card (Fin D.d) := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rwa [Fintype.card_fin] at this
  obtain ⟨W, -, hzero⟩ := Based.exists_systems_hatSigned_eq_zero_thin (D := toBasedDiagram D) P
    subset_union_left
    ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
    ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩ hbc
    (fun c hc' hxc hadm' hmove => hiso (toBasedDiagram (withCircles hcore hc hbc)) B.coreCurve c
      ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
      ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hxc hd hadm hadm'
      hconst hmove)
    (toBasedData A)
  obtain ⟨U, hU, hdense, h⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Bool)
    (P := fun b J => match b with
      | false => Good J
      | true => ∃ o ∈ W, Based.hatSigned o J = 0) fun b => by
    cases b
    exacts [hGood, hzero]
  obtain ⟨J, hJO, hJp, hgood, o, -, h0⟩ :=
    A.toNearlySymmetricData.exists_generic_near_complexStructure
      (P := fun J => Good J ∧ ∃ o ∈ W, Based.hatSigned o J = 0)
      ⟨U, hU, hdense, fun J hJ => ⟨h J hJ false, h J hJ true⟩⟩ hO
  refine ⟨J, hJO, hJp, hgood, o, blockedDifferential_single_eq_zero_of_hatSigned
    (D := withCircles hcore hc hbc) (fun p hp h => ?_) (fun φ hφ p hp => ?_) h0 θ⟩
  · rcases h with h | h <;> obtain ⟨l, hl⟩ := mem_iUnion.1 h
    · obtain ⟨t, rfl⟩ := (B.range_coreCurve l).subset hl
      exact B.isBandFamily_shell.notMem l (t, 0) (by simp) (Or.inr hp)
    · exact disjoint_left.1 (thinFamily_spec P).2 (Or.inr hp) (mem_iUnion.2 ⟨l, hl⟩)
  · exact eq_zero_of_isPeriodicDomain_thin P
      (Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint)
      subset_union_left (fun q hq =>
        let ⟨m, hm, _⟩ := hcore.component q hq
        ⟨_, mem_range_self m, hm⟩) hφ (Or.inr hp)

end FarFloer.Signs

end
