/-
The germs of both parts of the edge are onto along two sheets of opposite classes.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.KnotFloer.Proofs.Fibred.BadPart
import Canon.KnotFloer.Proofs.Fibred.ChildGerms
import Canon.KnotFloer.Proofs.Fibred.CutGermChildren
import Canon.KnotFloer.Proofs.Fibred.GermFree
import Canon.KnotFloer.Proofs.Fibred.GermRigid
import Canon.KnotFloer.Proofs.Fibred.PairStep
import Canon.KnotFloer.Proofs.Fibred.TubeComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.StageInduction

/-!
# The step of two sheets of opposite classes

The children of two good sheets give the equivalences of their slabs, the lack of two odd parts
gives rigidity on the cover of the first, and the good components of the second have bases over
the germ.  So the germs along both parts of the edge are onto.

## Main results

* `FarFloer.FibredDetection.rigid_conj`
* `FarFloer.FibredDetection.eventually_isGroupoidOnto_sideGerm_of_sheets`
* `FarFloer.FibredDetection.isGermOnto_of_sheets`
* `FarFloer.FibredDetection.isGermOnto_of_pair`
-/

noncomputable section

open Set Filter Topology Function Real Canon Canon.Sutured Canon.Sutured.Piece
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N]

omit [TopologicalSpace N] in
/-- The cover of the conjugate map is that of the map with the angle reversed. -/
theorem mem_sideCover_conj_iff {h : N → ℝ} {φ : N → ℂ} {q : N × ℝ} :
    q ∈ sideCover h (starRingEnd ℂ ∘ φ) ↔ (q.1, -q.2) ∈ sideCover h φ := by
  refine and_congr Iff.rfl ?_
  rw [comp_apply, ← (starRingEnd ℂ).injective.eq_iff (a := starRingEnd ℂ (φ q.1)),
    Complex.conj_conj, ← Complex.exp_conj]
  simp [Complex.conj_ofNat]

/-- Rigidity over a germ passes to the conjugate map. -/
theorem rigid_conj {h : N → ℝ} {φ : N → ℂ} {U : Set N}
    (hr : (∀ q ∈ sideCover h φ, ∃ q', q'.1 ∈ U ∧ JoinedIn (sideCover h φ) q q') ∧
      ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
        IsCocycleOn (sideCover h φ) Φ →
        (∀ c d (p : Path c d), (∀ u, p u ∈ sideCover h φ ∧ (p u).1 ∈ U) → Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ U → d.1 ∈ U → (∀ u, p u ∈ sideCover h φ) → Φ c d p = 1) :
    (∀ q ∈ sideCover h (starRingEnd ℂ ∘ φ), ∃ q', q'.1 ∈ U ∧
      JoinedIn (sideCover h (starRingEnd ℂ ∘ φ)) q q') ∧
    ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
      IsCocycleOn (sideCover h (starRingEnd ℂ ∘ φ)) Φ →
      (∀ c d (p : Path c d), (∀ u, p u ∈ sideCover h (starRingEnd ℂ ∘ φ) ∧ (p u).1 ∈ U) →
        Φ c d p = 1) →
      ∀ c d (p : Path c d), c.1 ∈ U → d.1 ∈ U →
        (∀ u, p u ∈ sideCover h (starRingEnd ℂ ∘ φ)) → Φ c d p = 1 := by
  let J : N × ℝ → N × ℝ := fun q => (q.1, -q.2)
  have hJ : Continuous J := continuous_fst.prodMk continuous_snd.neg
  have hJJ : ∀ q, J (J q) = q := fun q => by simp [J]
  have hpre : J ⁻¹' sideCover h (starRingEnd ℂ ∘ φ) = sideCover h φ := Set.ext fun q => by
    simp [J, mem_sideCover_conj_iff]
  refine ⟨fun q hq => ?_, fun Φ hΦ hΦU c d p hc hd hp => ?_⟩
  · obtain ⟨q', hq', p, hp⟩ := hr.1 (J q) (mem_sideCover_conj_iff.1 hq)
    exact ⟨J q', hq', (p.map hJ).cast (hJJ q).symm rfl,
      fun u => mem_sideCover_conj_iff.2 (by simpa [J] using hp u)⟩
  · have hΨ := hΦ.comap hJ
    rw [hpre] at hΨ
    have key := hr.2 _ hΨ
      (fun a b r hr => hΦU _ _ _ fun u =>
        ⟨mem_sideCover_conj_iff.2 (by simpa [J] using (hr u).1), (hr u).2⟩)
      _ _ (p.map hJ) hc hd fun u => mem_sideCover_conj_iff.1 (hp u)
    exact (VanKampen.congr_of_forall_eq Φ p ((p.map hJ).map hJ) fun u => (hJJ _).symm).trans key

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] {P : Piece N} {φ ψ : N → ℂ} {ε δ : ℝ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Conjugation keeps a product of zero class. -/
theorem isNullSheet_conj_mul (h : IsNullSheet P (φ * ψ)) :
    IsNullSheet P.neg ((starRingEnd ℂ ∘ φ) * (starRingEnd ℂ ∘ ψ)) := by
  obtain ⟨θ, hθ, he⟩ := h
  refine ⟨fun x => -θ x, hθ.neg, fun x hx => ?_⟩
  have := congrArg (starRingEnd ℂ) (he x hx)
  simpa [← Complex.exp_conj] using this

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The exchanged piece meets the edge along the conjugate map. -/
theorem meetsEdge_neg (h : P.MeetsEdge ψ) : P.neg.MeetsEdge (starRingEnd ℂ ∘ ψ) := by
  intro x hx
  rw [sheet_neg] at hx ⊢
  exact h x hx

/-- **The germ of `R₋` along two sheets of opposite classes.** -/
theorem eventually_isGroupoidOnto_sideGerm_of_sheets
    (o : Manifold.Orientation (𝓡 3) N) (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (hm : P.MeetsEdge ψ) (hnull : IsNullSheet P (φ * ψ))
    (hε : P.IsAdmissibleWidth φ ε) (hδ : P.IsAdmissibleWidth ψ δ)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x})
    (H' : ∀ P', P.IsChildOfWidth ψ δ P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x})
    (hrigid : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ τ ∈ ({P.sign, -P.sign} : Set (N → ℝ)),
      (∀ q ∈ sideCover P.height φ, ∃ q', q'.1 ∈ sideGerm P.height τ η ∧
        JoinedIn (sideCover P.height φ) q q') ∧
      ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
        IsCocycleOn (sideCover P.height φ) Φ →
        (∀ c d (p : Path c d),
          (∀ u, p u ∈ sideCover P.height φ ∧ (p u).1 ∈ sideGerm P.height τ η) → Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ sideGerm P.height τ η → d.1 ∈ sideGerm P.height τ η →
          (∀ u, p u ∈ sideCover P.height φ) → Φ c d p = 1)
    (hfree : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p : sideGerm P.height P.sign η,
      IsFreeGroup (FundamentalGroup (sideGerm P.height P.sign η) p)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (sideGerm P.height P.sign η) {x | 0 < P.height x} := by
  obtain ⟨e, he, hbasis⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))
    (eventually_exists_isCocycleBasis_goodTube o hψ hm)).exists
  exact eventually_isGroupoidOnto_sideGerm_of_pair hφ hψ hnull
    (eventually_isGroupoidEquiv_slabBottom hφ hε H)
    (eventually_isGroupoidEquiv_slabBottom hψ hδ H')
    (hrigid.mono fun η h => h _ (.inl rfl)) (hfree.mono fun η h _ => h)
    (exists_badPart_correction hφ hψ hrigid he.1 he.2) he.1 hbasis

/-- **The step of two sheets.**  A piece without two odd parts, with sutures on every component of
the edge and nothing to fill, has its germs onto if the children of two sheets with a product of
zero class, the first with reaching rim, are taut with sutures, have isolated flows and their
germs onto. -/
theorem isGermOnto_of_sheets (hN : IsOrientableManifold 3 N) [PreconnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} (hE : P.HasEdgeSutures) (hf : P.filled = ∅)
    (hno : ¬ HasTwoParts o P.height P.sign) (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (hmφ : P.MeetsEdge φ) (hmψ : P.MeetsEdge ψ) (hr : P.HasReachingRim φ)
    (hnull : IsNullSheet P (φ * ψ))
    (hε : P.IsAdmissibleWidth φ ε) (hδ : P.IsAdmissibleWidth ψ δ)
    (hT : ∀ χ, (χ = φ ∨ χ = ψ) → ∀ P', P.IsChild χ P' → P'.IsTaut ∧ P'.sutures.Nonempty)
    (H : ∀ P', P.IsChildOfWidth φ ε P' →
      HasIsolatedFlow o P'.height P'.sign ∧ IsGermOnto P'.height P'.sign)
    (H' : ∀ P', P.IsChildOfWidth ψ δ P' → IsGermOnto P'.height P'.sign) :
    IsGermOnto P.height P.sign := by
  have hsheet : ∀ {χ : N → ℂ}, (χ = φ ∨ χ = ψ) → P.IsSheet χ := by
    rintro χ (rfl | rfl)
    exacts [hφ, hψ]
  have hequiv : ∀ {χ : N → ℂ} {w : ℝ}, (χ = φ ∨ χ = ψ) →
      ∀ P', P.IsChildOfWidth χ w P' → IsGermOnto P'.height P'.sign →
        ∀ᶠ η in 𝓝[>] (0 : ℝ),
          IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x} ∧
            IsGroupoidEquiv (sideGerm P'.height (-P'.sign) η) {x | 0 < P'.height x} :=
    fun {χ w} hχ P' hP' hP'g =>
      eventually_isGroupoidEquiv_sideGerms hN (hT χ hχ P' ⟨w, hP'⟩).1 (hT χ hχ P' ⟨w, hP'⟩).2
        (IsChild.filled_eq_empty ⟨w, hP'⟩ hf) hP'g
  have hneg : ∀ {χ : N → ℂ} {w : ℝ}, (χ = φ ∨ χ = ψ) →
      (∀ P', P.IsChildOfWidth χ w P' → IsGermOnto P'.height P'.sign) →
      ∀ P', P.neg.IsChildOfWidth (starRingEnd ℂ ∘ χ) w P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
        IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x} := by
    intro χ w hχ hC P' hP'
    have hc := hP'.neg (hsheet hχ).neg
    rw [P.neg_neg, conj_conj_comp] at hc
    filter_upwards [hequiv hχ _ hc (hC _ hc)] with η hη
    have he : -P'.neg.sign = P'.sign := funext fun x => _root_.neg_neg (P'.sign x)
    rw [← he]
    exact hη.2
  have hrig := eventually_rigid_sideGerm hφ hmφ hr hε (fun P' hP' => (H P' hP').1) hno
  have hfree := eventually_isFreeGroup_sideGerm P hE
  refine (eventually_isGroupoidOnto_sideGerm_of_sheets o hφ hψ hmψ hnull hε hδ
    (fun P' hP' => (hequiv (.inl rfl) P' hP' (H P' hP').2).mono fun _ h => h.1)
    (fun P' hP' => (hequiv (.inr rfl) P' hP' (H' P' hP')).mono fun _ h => h.1) hrig
    (hfree.mono fun _ h => h.1)).and ?_
  refine eventually_isGroupoidOnto_sideGerm_of_sheets (P := P.neg) o hφ.neg hψ.neg
    (meetsEdge_neg hmψ) (isNullSheet_conj_mul hnull) (hε.neg hφ) (hδ.neg hψ)
    (hneg (.inl rfl) fun P' hP' => (H P' hP').2) (hneg (.inr rfl) H') ?_ (hfree.mono fun _ h => h.2)
  filter_upwards [hrig] with η hη τ hτ
  refine rigid_conj (hη τ ?_)
  rcases hτ with rfl | rfl
  · exact .inr rfl
  · exact .inl (funext fun x => _root_.neg_neg (P.sign x))

/-- The step of two good sheets in the three-sphere, for a taut piece with connected edge and a
suture. -/
theorem isGermOnto_of_pair {o : Manifold.Orientation (𝓡 3) SphereThree} {P : Piece SphereThree}
    {φ ψ : SphereThree → ℂ} {ε δ : ℝ} (ht : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (hno : ¬ HasTwoParts o P.height P.sign)
    (hg : IsGoodSheet P φ) (hg' : IsGoodSheet P ψ) (hr : P.HasReachingRim φ)
    (hnull : IsNullSheet P (φ * ψ))
    (hε : P.IsAdmissibleWidth φ ε) (hδ : P.IsAdmissibleWidth ψ δ)
    (H : ∀ P', P.IsChildOfWidth φ ε P' →
      HasIsolatedFlow o P'.height P'.sign ∧ IsGermOnto P'.height P'.sign)
    (H' : ∀ P', P.IsChildOfWidth ψ δ P' → IsGermOnto P'.height P'.sign) :
    IsGermOnto P.height P.sign := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  refine isGermOnto_of_sheets (isOrientableManifold_of_manifoldOrientation
    (ManifoldOrientation.sphere 3)) (fun x hx => ?_) hf hno hg.1 hg'.1 hg.2.1 hg'.2.1 hr hnull hε hδ
    (fun χ hχ P' hP' => ?_) H H'
  · rw [hE.isPreconnected.connectedComponentIn hx]
    exact hs.mono fun z hz => ⟨hz.1, hz⟩
  · obtain ⟨-, -, -, hct, hcs, -⟩ :=
      (show IsGoodSheet P χ by rcases hχ with rfl | rfl <;> assumption).isCutting ht hE hs
    exact ⟨hct P' hP', hcs P' hP'⟩

end FarFloer.FibredDetection
