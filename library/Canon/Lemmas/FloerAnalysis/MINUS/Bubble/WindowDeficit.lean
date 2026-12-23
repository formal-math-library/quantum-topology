/-
Multiplicities and points of concentration of windows of solutions of a family of structures.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.CPT.StripCongr
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DeficitDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.NoConcentration
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.StripChain

/-!
# The deficit in windows

Let structures over the strip be closed under translation, be the complex structure on the open
set of the data and be tamed with one constant.  Where solutions of bounded multiplicities at the
basepoints converge in windows drifting apart to discs off points of concentration, the
multiplicities of the discs at the basepoints are non-negative.  A point of concentration costs
one multiplicity at one of the basepoints at least: along a subsequence the divisors of a small
set about one basepoint are met near it.

## Main results

* `FloerAnalysis.Bubble.exists_subseq_labels`: the choice of basepoints along a subsequence.
* `FloerAnalysis.AnalyticData.sum_window_multiplicities_le`: the sums for all basepoints.
* `FloerAnalysis.AnalyticData.sum_window_multiplicity_le`: the sum with one basepoint.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

namespace Bubble

/-- Along a subsequence finitely many points choose labels: if at every point, for each `t`,
eventually some label holds, and labels for larger `t` hold for smaller ones, then a subsequence
has at every point one label for all `t`. -/
theorem exists_subseq_labels {α ι : Type*} [Finite ι] {S : Set α} (hS : S.Finite)
    {H : α → ι → ℕ → ℕ → Prop} (hmono : ∀ a i t t', t ≤ t' → ∀ s, H a i t' s → H a i t s)
    (hev : ∀ a ∈ S, ∀ t, ∀ᶠ s in atTop, ∃ i, H a i t s) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a ∈ S, ∃ i, ∀ t, ∀ᶠ s in atTop, H a i t (σ s) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨σ, hσ, hlab⟩ := ih fun b hb => hev b (mem_insert_of_mem _ hb)
    obtain ⟨i, hi⟩ : ∃ i, ∀ t, ∃ᶠ s in atTop, H a i t (σ s) := by
      by_contra! hno
      choose t ht using hno
      obtain ⟨T, hT⟩ := (Set.finite_range t).bddAbove
      have h1 : ∀ᶠ s in atTop, ∀ i, ¬ H a i T (σ s) := eventually_all.2 fun i =>
        (ht i).mono fun s hs h => hs (hmono a i _ T (hT (mem_range_self i)) _ h)
      obtain ⟨s, hs, i, hi⟩ :=
        (h1.and (hσ.tendsto_atTop.eventually (hev a (mem_insert _ _) T))).exists
      exact hs i hi
    obtain ⟨τ, hτ, hτi⟩ := extraction_forall_of_frequently hi
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    rintro b (rfl | hb)
    · exact ⟨i, fun t => (eventually_ge_atTop t).mono fun s hs => hmono _ i t s hs _ (hτi s)⟩
    · obtain ⟨j, hj⟩ := hlab b hb
      exact ⟨j, fun t => hτ.tendsto_atTop.eventually (hj t)⟩

end Bubble

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {κ : Type*}
  {F : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **The deficit in windows for any number of basepoints.**  Solutions for members of the family
of multiplicity at most `m i` at the basepoint `i` converge in drifting windows to discs `v j` of
multiplicities `n i j` there, off points of concentration.  These are non-negative, every point
of concentration belongs to some basepoints, and for every basepoint the multiplicities and the
numbers of its points sum to at most `m i`. -/
theorem sum_window_multiplicities_le {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) F)
    (hFV : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ A.nearDiagonal,
      ∀ ξ : Fin D.d → ℂ, F i z x ξ = Complex.I • ξ)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (htame : ∀ i, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ p : Fin D.d → D.Surface,
      Function.Injective p → ∀ a b : Fin D.d → ℂ,
        mkDeriv p b = F i z (SymmetricProductSpace.mk p) (mkDeriv p a) →
        ∑ k, (A.metric.inner (p k) (a k) (a k) + A.metric.inner (p k) (b k) (b k)) ≤
          C₁ * ∑ k, A.metric.inner (p k) (Complex.I * a k) (b k))
    (hshift : ∀ i (τ : ℝ), ∃ i', (fun z => F i (z + (0, τ))) = F i')
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
      (u n), Quot.mk _ ⟨u n, h⟩ = φ n)
    {r : ℕ → κ} (hsol : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (r n)) univ (stripForm (u n)))
    {m : Fin D.k → ℤ}
    (hm : ∀ n i, ∃ a ≤ m i,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ n) a)
    {q : ℝ} (hq : 0 < q) {k : ℕ} {c : ℕ → Fin k → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun s => |c s i - c s j|) atTop atTop)
    {Bc : Fin k → Set (ℝ × ℝ)} {a b : Fin k → SymmetricProductSpace D.Surface D.d}
    {v : Fin k → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {idx : Fin k → κ}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j) (b j) (v j))
    (hvsol : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (idx j)) univ (stripForm (v j)))
    (hlim : ∀ j, IsPuncturedLimit (fun s z => e (stripForm (u s) (z.1, z.2 + c s j))) q (Bc j)
      (e ∘ stripForm (v j)))
    {n : Fin D.k → Fin k → ℤ}
    (hn : ∀ i j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i)
      (Quot.mk _ ⟨v j, hv j⟩) (n i j)) :
    (∀ i j, 0 ≤ n i j) ∧ ∃ B' : Fin D.k → Fin k → Set (ℝ × ℝ),
      (∀ i j, B' i j ⊆ Bc j) ∧ (∀ j, Bc j ⊆ ⋃ i, B' i j) ∧
        ∀ i, ∑ j, (n i j + (B' i j).ncard) ≤ m i := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨F₀, ⟨-, -, hV, hdiag, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hI : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Icc 0 1 ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  choose hW hWφ using hW
  have hvhol : ∀ j, Bubble.IsHolomorphicIn A.nearDiagonal (v j) := fun j =>
    Bubble.IsHolomorphicIn.of_strip (hfam.sq_apply (idx j)) (hFV (idx j)) (hvsol j) fun _ _ => rfl
  -- the multiplicities at the basepoints hold on neighbourhoods of them
  choose nu hnum hnu using hm
  set O : Set D.Surface := (⋃ i, (range ∘ D.lower) i ∪ (range ∘ D.upper) i)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun i =>
    (D.isClosed_circles i).1.union (D.isClosed_circles i).2).isOpen_compl
  have hwO : ∀ i₀, D.w i₀ ∈ O := fun i₀ => by
    simp only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or]
    exact fun i => D.w_notMem_circle i₀ i
  set G : Fin D.k → Set D.Surface := fun i₀ => connectedComponentIn O (D.w i₀) ∩
    {p | ∀ t : Fin D.d → D.Surface, (∃ i, t i = p) → SymmetricProductSpace.mk t ∈ A.nearDiagonal}
  have hG : ∀ i₀, IsOpen (G i₀) := fun i₀ =>
    hOo.connectedComponentIn.inter (isOpen_setOf_divisor_subset hV)
  have hwG : ∀ i₀, D.w i₀ ∈ G i₀ := fun i₀ => ⟨mem_connectedComponentIn (hwO i₀),
    fun t ⟨i, hi⟩ => hBV ⟨t, ⟨i, hi ▸ A.w_mem i₀⟩, rfl⟩⟩
  have hGoff : ∀ i₀, ∀ p ∈ G i₀, ∀ i, p ∉ (range ∘ D.lower) i ∧ p ∉ (range ∘ D.upper) i := by
    intro i₀ p hp
    have := connectedComponentIn_subset _ _ hp.1
    simpa only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] using this
  have hGmult : ∀ {a b : SymmetricProductSpace D.Surface D.d}
      {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b} {r : ℤ} {i₀},
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
        χ r → ∀ p ∈ G i₀, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) p χ r := fun {_ _ _ _ i₀} h p hp =>
    CLS.hasClassMultiplicity_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) (hwO i₀) hp.1 h
  have huhol : ∀ s, Bubble.IsHolomorphicIn A.nearDiagonal (u s) := fun s =>
    Bubble.IsHolomorphicIn.of_strip (hfam.sq_apply (r s)) (hFV (r s)) (hsol s) fun _ _ => rfl
  have hcount := fun i₀ s p (hp : p ∈ G i₀) => Bubble.finite_and_ncard_preimage_le hV
    (fun i => (hGoff i₀ p hp i).1) (fun i => (hGoff i₀ p hp i).2) hp.2
    (hGmult (hnu s i₀) p hp) (hW s) (hWφ s) (huhol s)
  have hm0 : ∀ i₀, 0 ≤ m i₀ := fun i₀ =>
    (Nat.cast_nonneg _).trans ((hcount i₀ 0 _ (hwG i₀)).2.trans (hnum 0 i₀))
  have hn0 : ∀ i₀ j, 0 ≤ n i₀ j := fun i₀ j => (Nat.cast_nonneg _).trans
    (Bubble.finite_and_ncard_preimage_le hV (fun i => (hGoff i₀ _ (hwG i₀) i).1)
      (fun i => (hGoff i₀ _ (hwG i₀) i).2) (hwG i₀).2 (hn i₀ j) (hv j) rfl (hvhol j)).2
  -- small connected sets about the basepoints, away from the limits at the concentration points
  set Fv : Set D.Surface :=
    ⋃ j, ⋃ z ∈ Bc j, {x | x ∈ SymmetricProductSpace.points (stripForm (v j) z)}
  have hFv : Fv.Finite := finite_iUnion fun j =>
    (hlim j).finite.biUnion fun z _ => Multiset.finite_toSet _
  choose P hPo hPne hPc hPsub using fun i₀ =>
    Bubble.exists_isPreconnected_closure_avoid (hG i₀) ⟨_, hwG i₀⟩ hFv
  have hPG : ∀ i₀, P i₀ ⊆ G i₀ := fun i₀ p hp => (hPsub i₀ (subset_closure hp)).1
  -- the translates, as solutions for members
  have hshifted : ∀ s τ, ∃ i, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F i) univ (Bubble.shiftTime (stripForm (u s)) τ) := fun s τ => by
    obtain ⟨i, hi⟩ := hshift (r s) τ
    have h := (hsol s).translate_preimage τ
    rw [preimage_univ, hi] at h
    refine ⟨i, h.congr_strip fun z _ => congrArg (stripForm (u s)) (Prod.ext ?_ rfl)⟩
    simp
  choose r' hr' using hshifted
  have heq : ∀ s τ, ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      planeVel (Bubble.shiftTime (stripForm (u s)) τ) w (0, 1) =
        F (r' s τ) w (Bubble.shiftTime (stripForm (u s)) τ w)
          (planeVel (Bubble.shiftTime (stripForm (u s)) τ) w (1, 0)) := fun s τ w hw =>
    eq_apply_of_add_apply_eq_zero (F (r' s τ) w _) (hfam.sq_apply (r' s τ) w (hI hw) _)
      ((hr' s τ).equation w ⟨mem_univ _, hw⟩)
  -- about a point of concentration the divisors of one of the sets are met along a subsequence
  let H : (Σ _ : Fin k, ℝ × ℝ) → Fin D.k → ℕ → ℕ → Prop := fun jz i₀ t s =>
    ∃ w ∈ closedBall jz.2 (1 / (t + 1)) ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ p ∈ P i₀,
      p ∈ SymmetricProductSpace.points (Bubble.shiftTime (stripForm (u s)) (c s jz.1) w)
  have hS : {jz : Σ _ : Fin k, ℝ × ℝ | jz.2 ∈ Bc jz.1}.Finite :=
    (finite_iUnion fun j => (hlim j).finite.image (Sigma.mk j)).subset fun jz hjz =>
      mem_iUnion.2 ⟨jz.1, jz.2, hjz, rfl⟩
  obtain ⟨σ, hσ, hlabel⟩ := Bubble.exists_subseq_labels hS (H := H)
    (fun jz i₀ t t' htt s ⟨w, hw, h⟩ => ⟨w, ⟨closedBall_subset_closedBall
      (Nat.one_div_le_one_div htt) hw.1, hw.2⟩, h⟩)
    (fun jz hjz t => by
      refine (A.eventually_exists_mem_of_concentration (N := ⋃ i₀, P i₀) (isOpen_iUnion hPo)
        (fun i₀ => ?_) T.contMDiff hC₁ hq (δ := 1 / ((t : ℝ) + 1)) Nat.one_div_pos_of_nat
        (fun s => by simpa using (hr' s (c s jz.1)).contMDiffOn)
        (fun s t => (hr' s (c s jz.1)).edge_zero t (mem_univ _))
        (fun s t => (hr' s (c s jz.1)).edge_one t (mem_univ _))
        (fun s w hw hwV => by rw [heq _ _ w hw]; exact hFV _ w (hI hw) _ hwV _)
        (fun s w hw => isTamedAt_of_equation (htame (r' s (c s jz.1)) w hw) (heq _ _ w hw))
        (hlim jz.1) hjz).mono fun s hs => ?_
      · obtain ⟨x, hx⟩ := hPne i₀
        rw [← iUnion_union_distrib]
        exact ⟨x, (hPG i₀ hx).1, mem_iUnion.2 ⟨i₀, hx⟩⟩
      · obtain ⟨w, hw, p, hp, hpw⟩ := hs
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hp
        exact ⟨i₀, w, hw, p, hi₀, hpw⟩)
  refine ⟨hn0, fun i₀ j => {z ∈ Bc j | ∀ t, ∀ᶠ s in atTop, H ⟨j, z⟩ i₀ t (σ s)},
    fun _ _ z hz => hz.1, fun j z hz => ?_, fun i₀ => ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hlabel ⟨j, z⟩ hz
    exact mem_iUnion.2 ⟨i₀, hz, hi₀⟩
  -- the count for one basepoint
  obtain ⟨p, hp, hreg⟩ := Bubble.exists_mem_forall_le_ncard_preimage
    hV hdiag (A.disjoint_closure.mono_left subset_closure) (hPo i₀) (hPne i₀)
    (fun x hx => hGoff i₀ x (hPG i₀ hx)) hv (fun _ => rfl) hvhol
  have hdef := Bubble.sum_ncard_add_le (a := range ∘ D.lower) (b := range ∘ D.upper)
    T.isClosedEmbedding.isInducing hV (f := fun s => stripForm (u (σ s)))
    (J := fun s => F (r (σ s))) (fun s => hsol (σ s))
    (fun s z hz x hx => hFV _ z hz x hx) (hPc i₀) (fun x hx => (hPG i₀ hx).2)
    (fun x hx => hGoff i₀ x (hPG i₀ hx)) (m := (m i₀).toNat)
    (fun s x hx => ⟨(hcount i₀ (σ s) x (hPG i₀ hx)).1, by
      have := (hcount i₀ (σ s) x (hPG i₀ hx)).2.trans (hnum (σ s) i₀)
      omega⟩)
    (c := fun s => c (σ s)) (fun i j hij => (hgap i j hij).comp hσ.tendsto_atTop)
    (B := Bc) (fun j => (hlim j).finite) (fun j => (hlim j).subset)
    (g := fun j => stripForm (v j)) (fun j => StripDisc.continuousOn_stripForm (v j))
    (fun j U hU z hz => by
      obtain ⟨V', hV', hev⟩ := (hlim j).tendsto U hU z hz
      exact ⟨V', hV', hσ.tendsto_atTop.eventually hev⟩)
    (fun j z hz x hx hxz => (hPsub i₀ hx).2 (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, hz, hxz⟩⟩))
    (B' := fun j => {z ∈ Bc j | ∀ t, ∀ᶠ s in atTop, H ⟨j, z⟩ i₀ t (σ s)})
    (fun _ z hz => hz.1)
    (fun j z hz δ hδ => by
      obtain ⟨t, ht⟩ := exists_nat_one_div_lt hδ
      exact (hz.2 t).mono fun s ⟨w, hw, h⟩ =>
        ⟨w, ⟨closedBall_subset_closedBall ht.le hw.1, hw.2⟩, h⟩)
    hp (fun j => (Bubble.finite_and_ncard_preimage_le hV
      (fun i => (hGoff i₀ p (hPG i₀ hp) i).1) (fun i => (hGoff i₀ p (hPG i₀ hp) i).2)
      (hPG i₀ hp).2 (hGmult (hn i₀ j) p (hPG i₀ hp)) (hv j) rfl (hvhol j)).1)
  refine le_trans (Finset.sum_le_sum fun j _ =>
    add_le_add_left (hreg j (n i₀ j) (hGmult (hn i₀ j) p (hPG i₀ hp))) _) ?_
  have := hm0 i₀
  have hcast : ((m i₀).toNat : ℤ) = m i₀ := Int.toNat_of_nonneg this
  rw [← hcast]
  exact_mod_cast hdef

/-- **The deficit in windows.**  On a diagram with one basepoint solutions for members of the
family of multiplicity at most `m` at the basepoint that converge in drifting windows to discs
`v j` of multiplicities `n j` with points of concentration: these are non-negative and with the
numbers of the points sum to at most `m`. -/
theorem sum_window_multiplicity_le [Subsingleton (Fin D.k)] {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) F)
    (hFV : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ A.nearDiagonal,
      ∀ ξ : Fin D.d → ℂ, F i z x ξ = Complex.I • ξ)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (htame : ∀ i, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ p : Fin D.d → D.Surface,
      Function.Injective p → ∀ a b : Fin D.d → ℂ,
        mkDeriv p b = F i z (SymmetricProductSpace.mk p) (mkDeriv p a) →
        ∑ k, (A.metric.inner (p k) (a k) (a k) + A.metric.inner (p k) (b k) (b k)) ≤
          C₁ * ∑ k, A.metric.inner (p k) (Complex.I * a k) (b k))
    (hshift : ∀ i (τ : ℝ), ∃ i', (fun z => F i (z + (0, τ))) = F i')
    (i₀ : Fin D.k) {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
      (u n), Quot.mk _ ⟨u n, h⟩ = φ n)
    {r : ℕ → κ} (hsol : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (r n)) univ (stripForm (u n)))
    {m : ℤ}
    (hm : ∀ n, ∃ a ≤ m, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (φ n) a)
    {q : ℝ} (hq : 0 < q) {k : ℕ} {c : ℕ → Fin k → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun s => |c s i - c s j|) atTop atTop)
    {Bc : Fin k → Set (ℝ × ℝ)} {a b : Fin k → SymmetricProductSpace D.Surface D.d}
    {v : Fin k → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {idx : Fin k → κ}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j) (b j) (v j))
    (hvsol : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (idx j)) univ (stripForm (v j)))
    (hlim : ∀ j, IsPuncturedLimit (fun s z => e (stripForm (u s) (z.1, z.2 + c s j))) q (Bc j)
      (e ∘ stripForm (v j)))
    {n : Fin k → ℤ}
    (hn : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
      (Quot.mk _ ⟨v j, hv j⟩) (n j)) :
    (∀ j, 0 ≤ n j) ∧ ∑ j, (n j + (Bc j).ncard) ≤ m := by
  obtain ⟨h0, B', hsub, hcov, hsum⟩ := A.sum_window_multiplicities_le T hfam hFV hC₁ htame hshift
    hW hsol (m := fun _ => m) (fun s i => Subsingleton.elim i₀ i ▸ hm s) hq hgap hv hvsol hlim
    (n := fun _ => n) (fun i j => Subsingleton.elim i₀ i ▸ hn j)
  have hB : ∀ j, B' i₀ j = Bc j := fun j => (hsub i₀ j).antisymm fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov j hz)
    exact Subsingleton.elim i i₀ ▸ hi
  exact ⟨h0 i₀, by simpa [hB] using hsum i₀⟩

end AnalyticData

end FloerAnalysis
