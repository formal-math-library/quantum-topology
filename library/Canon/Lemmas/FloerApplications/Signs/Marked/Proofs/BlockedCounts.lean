/-
Lemmas only: the rigid discs of a marked diagram keep their number near a parameter.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.LocalCounts

/-!
# The counts of the blocked classes near a parameter

On a rigid marked diagram the classes between two generators that meet neither kind of points
have one domain, so their discs for paths of nearby parameters of a deformation have bounded
energy and, along a sequence, a subsequence of one class.  Hence at a regular path the counts of
all these classes persist at once (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FarFloer.Signs.eventually_forall_ncard_eq_blocked`: the counts persist.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.BP FloerAnalysis.SymFamily

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- A blocked class avoids the basepoints and has index one. -/
theorem IsBlockedClass.isWFree_and_index {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} (h : IsBlockedClass D z x y φ) :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := by
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  exact ⟨h.2.1, h.1 μ hμ ▸ hμ⟩

/-- On a rigid diagram the blocked classes between two generators have one domain. -/
theorem domain_eq_of_isBlockedClass (hR : IsRigid D z) {x y : D.Generator}
    {φ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y}
    (hφ : IsBlockedClass D z x y φ) (hψ : IsBlockedClass D z x y ψ) {f g : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g) {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : f p = g p := by
  have h0 : ∀ {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {e : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) χ e → ∀ {q : D.Surface},
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q χ 0 → e q = 0 :=
    fun {χ e} he {q} hq h => ((he q hq 0).1 h).symm
  have hP := IsDomain.isPeriodicDomain_sub
    (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hf hg
    (B := range D.w) (by
      rintro _ ⟨i, rfl⟩
      simp [h0 hf (D.w_notMem i) ((hφ.2.1 i 0).2 rfl), h0 hg (D.w_notMem i) ((hψ.2.1 i 0).2 rfl)])
  refine (sub_eq_zero.1 (hR.eq_zero _ hP (fun q hq => ?_) p hp)).symm
  have hq' := hR.vanishes.mem_offCurves hq
  simp [h0 hf hq' ((hφ.2.2 q hq 0).2 rfl), h0 hg hq' ((hψ.2.2 q hq 0).2 rfl)]

variable {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S') (A₀ : AnalyticData D₀) {t₀ : ℝ}
  {τ : ℝ → ℝ}
  {Φ : ∀ a, SymmetricProductSpace (F.At t₀) D₀.d ≃ₘ^∞⟮𝓘(ℝ, Fin D₀.d → ℂ), 𝓘(ℝ, Fin D₀.d → ℂ)⟯
    SymmetricProductSpace (F.At (τ a)) D₀.d}
  {W : Set (SymmetricProductSpace (F.At t₀) D₀.d)}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}

/-- **The counts of the blocked classes persist at once.**  At a path regular for the hat complex
of a rigid diagram the pullbacks of paths of nearby parameters have eventually as many discs as
it in every class of index one that meets neither kind of points. -/
theorem eventually_forall_ncard_eq_blocked (hWV : W ⊆ (F.dataAt A₀ t₀).nearDiagonal)
    (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
    (hF : IsTrivialisedFamily (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ
      (F.dataAt A₀ t₀).metric (fun a => (F.dataAt A₀ (τ a)).metric) univ t₀ W)
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : (F.diagramAt t₀).IsHatRegular p J₀) {z' : Finset (F.diagramAt t₀).Surface}
    (hR : IsRigid (F.diagramAt t₀) z') :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper))
        (x : SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d) y),
      IsBlockedClass (F.diagramAt t₀) z' x y φ →
        (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
          (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘ (F.diagramAt t₀).lower))
          (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ).ncard := by
  classical
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set A := F.dataAt A₀ t₀
  have := (F.diagramAt t₀).finite_generator
  refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
  by_contra hbad
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  obtain ⟨i, hi, hib⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hbad).and_eventually
    (hC.and (F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid)))
  simp only [not_forall] at hib
  choose φ hb hne using fun n => (hib n).1
  -- a class is the class of finitely many members of the sequence only
  have hfibre : ∀ ψ, {n | φ n = ψ}.Finite := fun ψ => by
    by_contra hinf
    obtain ⟨σ, hσ, hσψ⟩ := extraction_of_frequently_atTop
      (Nat.frequently_atTop_iff_infinite.2 hinf)
    obtain ⟨hfree, hμ⟩ := (hσψ 0 ▸ hb (σ 0)).isWFree_and_index
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((hi.comp hσ.tendsto_atTop).eventually
      (F.eventually_ncard_nearbyPullbacks A₀ hWV hid hF hJ₀ hp hp' hreg x y ψ hfree hμ))
    exact hne (σ K) (by rw [show φ (σ K) = ψ from hσψ K]; exact hK K le_rfl)
  have hI := ((A.finite_classes_of_isPath hJ₀ hR.isAdmissible x y 1).preimage' (f := φ)
    fun ψ _ => hfibre ψ).infinite_compl
  obtain ⟨σ, hσ, hσI⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hI)
  have hdisc : ∀ n, (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) (i (σ n)).2
      (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1
      (φ (σ n))).Nonempty := fun n => by
    by_contra hempty
    refine hne (σ n) ?_
    rw [not_nonempty_iff_eq_empty.1 hempty, not_nonempty_iff_eq_empty.1 fun h =>
      hσI n ⟨(hb _).isWFree_and_index.1, (hb _).isWFree_and_index.2, h⟩]
  choose _ u hu _ using hdisc
  -- one domain bounds the energy
  obtain ⟨J, ⟨hBfin, hBoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hBfin hBoff (φ 0)
  have hmarked : ∀ c ∈ A.marked, c ∈ offCurves (range ∘ (F.diagramAt t₀).lower)
      (range ∘ (F.diagramAt t₀).upper) := fun c hc h =>
    disjoint_left.1 hBoff hc (by rwa [iUnion_union_distrib])
  have hMn : ∀ n, ∀ c ∈ A.marked, ∀ m, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) c (φ n) m →
        m ≤ (M : ℤ) := fun n c hc m hm => by
    obtain ⟨f, hf⟩ := exists_isDomain (φ n)
    obtain ⟨g, hg⟩ := exists_isDomain (φ 0)
    rw [(hf c (hmarked c hc) m).1 hm, domain_eq_of_isBlockedClass hR (hb n) (hb 0) hf hg
      (hmarked c hc)]
    exact hM c hc _ ((hg c (hmarked c hc) _).2 rfl)
  obtain ⟨ν, hν, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => (i (σ n)).2)
    ((F.tendsto_snd_nearbyPullbacks A₀).comp (hi.comp hσ.tendsto_atTop))
    (φ := fun n => φ (σ n)) (u := u) hu (fun n => ((hib (σ n)).2.2 x y _ _ (hu n)).1)
    (fun n => (hib (σ n)).2.1 x y _ _ (hu n) M (hMn _))
    fun η hη => by
      obtain ⟨r, hr, hev⟩ := AnalyticData.exists_eventually_small_energy_stripForm A hF hWV hJ₀
        (F.tendsto_fst_nearbyPullbacks A₀) (F.tendsto_snd_nearbyPullbacks A₀)
        (F.eventually_isAlmostComplexPath_nearbyPullbacks A₀)
        (F.eventually_eq_pullback_complexStructure A₀ hWV hid) T.contMDiff hη
      exact ⟨r, hr, ((hi.comp hσ.tendsto_atTop).eventually hev).mono fun n hn =>
        hn x.1 y.1 _ (hb (σ n)).isWFree_and_index.1 _ (hu n)
          ((hib (σ n)).2.2 x y _ _ (hu n)).1⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  exact infinite_of_injective_forall_mem
    (((hσ.comp hν).comp fun _ _ h => Nat.add_lt_add_right h L).injective)
    (fun n => hL (n + L) le_add_self) (hfibre ψ)

end FarFloer.Signs

end
