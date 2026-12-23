import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.LevelPosition.Crossing
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.LevelPosition.Moves
import Canon.Other.Proofs.Lemmas.Topology.BandIsotopy

/-!
# The segments between crossing levels

A band of a torus system crosses the frame of a second one in levels. Straightened at the
crossings it meets that frame as its middle does; then between neighbouring levels it is a band
of a solid torus of the second system, and neighbouring segments lie in different solid tori, as
a solid torus is not a neighbourhood of a point of its boundary.

## Main results

* `Manifold3.SeifertIsotopy.TorusSystem.exists_straightened_band`
* `Manifold3.SeifertIsotopy.TorusSystem.exists_segments`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.AnnulusCut (IsBand)

/-- Homeomorphisms supported in disjoint sets combine to one that agrees with each on its set. -/
theorem exists_homeomorph_forall_eqOn {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (U : ι → Set X) (g : ι → X ≃ₜ X) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (hg : ∀ i ∈ s, ∀ x ∉ U i, g i x = x) :
    ∃ G : X ≃ₜ X, (∀ i ∈ s, EqOn G (g i) (U i)) ∧ ∀ x, (∀ i ∈ s, x ∉ U i) → G x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl X, by simp, fun _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨G, hG, hG'⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    refine ⟨G.trans (g a), fun i hi x hx => ?_, fun x hx => ?_⟩
    · rw [Homeomorph.trans_apply]
      obtain rfl | hi := Finset.mem_insert.1 hi
      · rw [hG' x fun j hj h => disjoint_left.1 (hdis (ne_of_mem_of_not_mem hj ha)) h hx]
      · rw [hG i hi hx]
        refine hg a (Finset.mem_insert_self a s) _ fun h =>
          disjoint_left.1 (hdis (ne_of_mem_of_not_mem hi ha).symm) h ?_
        by_contra h'
        have := (g i).injective (hg i (Finset.mem_insert_of_mem hi) _ h')
        exact h' (this.symm ▸ hx)
    · rw [Homeomorph.trans_apply, hG' x fun i hi => hx i (Finset.mem_insert_of_mem hi)]
      exact hg a (Finset.mem_insert_self a s) x (hx a (Finset.mem_insert_self a s))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S S' : SeifertFibration M} {T : S.FibredTube} {T' : S'.FibredTube}

namespace TorusSystem

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The frame is closed. -/
theorem isClosed_frame (A : TorusSystem S T) : IsClosed A.frame := by
  have := S.t2Space
  exact isClosed_iUnion_of_finite fun i => (isCompact_range
    (continuous_subtype_val.comp ((A.isBand_band i).isOpenEmbedding.continuous.comp
      (by fun_prop)))).isClosed

/-- A band moved by a homeomorphism that is still on the tube, crossing a closed set in levels
with charts, has a straightening: it meets the set as its middle does. -/
theorem exists_straightened_band (A : TorusSystem S' T') {F : Set M} (hF : IsClosed F)
    {h : M ≃ₜ M} (hh : ∀ x ∈ range T'.toFun, h x = x) {m : ℕ}
    (lev : Fin m → Fin A.annuli × I) (ξ : Fin m → (Circle × ℝ) × ℝ → M)
    (hξ : ∀ k, IsOpenEmbedding (ξ k)) (hξT : ∀ k q, ξ k q ∉ range T'.toFun)
    (hdis : Pairwise fun k l => Disjoint (range (ξ k)) (range (ξ l)))
    (hξF : ∀ k q, ξ k q ∈ F ↔ q.1.2 = 0) (hξG : ∀ k q, ξ k q ∈ h '' A.frame ↔ q.2 = 0)
    (hlev : ∀ k, h '' A.level (lev k).1 (lev k).2 ⊆ range (ξ k))
    (i : Fin A.annuli)
    (hmeet : ∀ a : Circle × I, h (A.band i (a, 0)) ∈ F → ∃ k, lev k = (i, a.2)) :
    ∃ E : (Circle × I) × ℝ → (T'.openPartᶜ : Set M), IsOpenEmbedding E ∧
      (∀ a, (E (a, 0) : M) = h (A.band i (a, 0))) ∧
      (∀ q, (E q : M) ∈ range T'.toFun ↔ q.1.2 = 0 ∨ q.1.2 = 1) ∧
      ∀ q, (E q : M) ∈ F ↔ h (A.band i (q.1, 0)) ∈ F := by
  classical
  have := S'.t2Space
  have hhT : ∀ y, h y ∈ range T'.toFun ↔ y ∈ range T'.toFun := fun y =>
    ⟨fun hy => h.injective (hh _ hy) ▸ hy, fun hy => (hh y hy).symm ▸ hy⟩
  have hGmem : ∀ y, h y ∈ h '' A.frame ↔ y ∈ A.frame := fun y => h.injective.mem_set_image
  -- the straightening at one crossing level
  have hloc : ∀ k, ∃ ω : M ≃ₜ M, (∀ y ∉ range (ξ k), ω y = y) ∧ (∀ y ∈ h '' A.frame, ω y = y) ∧
      ∀ a : Circle × I, lev k = (i, a.2) →
        ∀ᶠ q in 𝓝 (a, (0 : ℝ)), h (A.band i q) ∈ range (ξ k) ∧
          (ω (h (A.band i q)) ∈ F ↔ h (A.band i (q.1, 0)) ∈ F) := fun k => by
    by_cases hk : (lev k).1 = i
    · subst hk
      have ht : ∀ z, h (A.band (lev k).1 ((z, (lev k).2), 0)) ∈ range (ξ k) := fun z =>
        hlev k (mem_image_of_mem h (mem_range_self z))
      have ht01 : (lev k).2 ∈ range openUnit := range_openUnit.ge
        ((band_notMem_range_iff T' (A.isBand_band _) ((1, (lev k).2), 0)).1 fun hT => by
          obtain ⟨x, hx⟩ := ht 1
          exact hξT k x (hx ▸ (hhT _).2 hT))
      obtain ⟨b, hb⟩ := ht01
      let e : (Circle × ℝ) × ℝ → M := fun q =>
        h (openBand (A.band (lev k).1) ((q.1.1, q.1.2 + b), q.2))
      have he : IsOpenEmbedding e := h.isOpenEmbedding.comp
        ((isOpenEmbedding_openBand T' (A.isBand_band (lev k).1)).1.comp
          ((IsOpenEmbedding.id.prodMap (Homeomorph.addRight b).isOpenEmbedding).prodMap
            IsOpenEmbedding.id))
      obtain ⟨ω, hω, hωG, η, hη, hωe⟩ := exists_homeomorph_straighten_crossing (hξ k) he
        (hξG k) (hξF k) (fun q => (hGmem _).trans (A.band_mem_frame_iff _ _)) fun z => by
          show h (A.band (lev k).1 ((z, openUnit (0 + b)), 0)) ∈ range (ξ k)
          rw [zero_add, hb]
          exact ht z
      refine ⟨ω, hω, hωG, ?_⟩
      intro a ha
      obtain ⟨z, u⟩ := a
      obtain rfl : openUnit b = u := hb.trans (congrArg Prod.snd ha)
      obtain ⟨B, hB, hBb⟩ : ∃ B ∈ 𝓝 (openUnit b),
          ∀ v ∈ B, ∃ c, |c| < η ∧ openUnit (c + b) = v :=
        ⟨openUnit '' Metric.ball b η,
          (isOpenEmbedding_openUnit.isOpenMap _ Metric.isOpen_ball).mem_nhds
            (mem_image_of_mem _ (Metric.mem_ball_self hη)), by
          rintro _ ⟨c, hc, rfl⟩
          exact ⟨c - b, by rwa [← Real.dist_eq], by rw [sub_add_cancel]⟩⟩
      filter_upwards [prod_mem_nhds (prod_mem_nhds Filter.univ_mem hB)
        (Metric.ball_mem_nhds (0 : ℝ) hη)] with q hq
      obtain ⟨c, hc, hcv⟩ := hBb _ hq.1.2
      have h₁ := hωe q.1.1 c q.2 hc (by simpa [Real.dist_eq] using hq.2)
      simp only [e, openBand, hcv] at h₁
      exact h₁
    · exact ⟨Homeomorph.refl M, fun _ _ => rfl, fun _ _ => rfl, fun a ha =>
        absurd (congrArg Prod.fst ha) hk⟩
  choose ω hω hωG hωe using hloc
  obtain ⟨Ω, hΩ, hΩout⟩ := exists_homeomorph_forall_eqOn Finset.univ (fun k => range (ξ k)) ω
    hdis fun k _ => hω k
  have hΩG : ∀ y ∈ h '' A.frame, Ω y = y := fun y hy => by
    by_cases hk : ∃ k, y ∈ range (ξ k)
    · obtain ⟨k, hk⟩ := hk
      rw [hΩ k (Finset.mem_univ k) hk, hωG k y hy]
    · exact hΩout y fun k _ hy' => hk ⟨k, hy'⟩
  have hΩT : ∀ y ∈ range T'.toFun, Ω y = y := fun y hy =>
    hΩout y fun k _ ⟨x, hx⟩ => hξT k x (hx ▸ hy)
  have hnear : ∀ a : Circle × I, ∀ᶠ q in 𝓝 (a, (0 : ℝ)),
      (Ω (h (A.band i q)) ∈ F ↔ h (A.band i (q.1, 0)) ∈ F) := fun a => by
    have hc : ∀ {f : (Circle × I) × ℝ → M}, Continuous f → f (a, 0) ∉ F →
        ∀ᶠ q in 𝓝 (a, (0 : ℝ)), f q ∉ F := fun hf hfa =>
      hf.continuousAt.preimage_mem_nhds (hF.isOpen_compl.mem_nhds hfa)
    by_cases haF : h (A.band i (a, 0)) ∈ F
    · obtain ⟨k, hk⟩ := hmeet a haF
      filter_upwards [hωe k a hk] with q hq
      rw [hΩ k (Finset.mem_univ k) hq.1]
      exact hq.2
    · have hband := (A.isBand_band i).isOpenEmbedding.continuous
      filter_upwards [hc (f := fun q => Ω (h (A.band i q))) (by fun_prop) (by
          rwa [hΩG _ (mem_image_of_mem h ((A.band_mem_frame_iff i _).2 rfl))]),
        hc (f := fun q => h (A.band i (q.1, 0))) (by fun_prop) haF] with q h₁ h₂
      exact iff_of_false h₁ h₂
  obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle × I))
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_interior
      (s := {q | Ω (h (A.band i q)) ∈ F ↔ h (A.band i (q.1, 0)) ∈ F}))
    fun q hq => by
      obtain ⟨a, r⟩ := q
      obtain rfl : r = 0 := hq.2
      exact mem_interior_iff_mem_nhds.2 (hnear a)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  let sq : ℝ → ℝ := fun r => ε / 3 * Canon.squashInterval r
  have hsq : IsOpenEmbedding sq :=
    (Homeomorph.mulLeft₀ (ε / 3) (by positivity)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Canon.squashInterval.isOpenEmbedding)
  have hsq0 : sq 0 = 0 := by simp [sq, Canon.squashInterval_of_abs_le]
  have hsqV : ∀ r, sq r ∈ V := fun r => hball (by
    have := abs_lt.2 (Canon.squashInterval r).2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (by positivity : 0 < ε / 3)]
    nlinarith)
  have hΨ : ∀ y, Ω (h y) ∈ range T'.toFun ↔ y ∈ range T'.toFun := fun y => by
    rw [← hhT y]
    exact ⟨fun hy => Ω.injective (hΩT _ hy) ▸ hy, fun hy => (hΩT _ hy).symm ▸ hy⟩
  have hopen : ∀ y, y ∈ T'.openPartᶜ ↔ (h.trans Ω) y ∈ T'.openPartᶜ := fun y => by
    refine not_congr ?_
    constructor
    · intro hy
      rwa [Homeomorph.trans_apply, hh y (image_subset_range _ _ hy),
        hΩT y (image_subset_range _ _ hy)]
    · intro hy
      have hy' := (hΨ y).1 (image_subset_range _ _ hy)
      rwa [Homeomorph.trans_apply, hh y hy', hΩT y hy'] at hy
  let Ψ : (T'.openPartᶜ : Set M) ≃ₜ (T'.openPartᶜ : Set M) := (h.trans Ω).subtype hopen
  have hΨv : ∀ y, (Ψ y : M) = Ω (h y) := fun _ => rfl
  refine ⟨fun q => Ψ (A.band i (q.1, sq q.2)), Ψ.isOpenEmbedding.comp
    ((A.isBand_band i).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hsq)),
    fun a => ?_, fun q => ?_, fun q => ?_⟩
  · rw [hΨv, hsq0]
    exact hΩG _ (mem_image_of_mem h ((A.band_mem_frame_iff i _).2 rfl))
  · rw [hΨv, hΨ, ← not_iff_not, band_notMem_range_iff T' (A.isBand_band i)]
    exact not_or.symm
  · rw [hΨv]
    have h₁ := interior_subset
      (hUV (show (q.1, sq q.2) ∈ U ×ˢ V from ⟨hU (mem_univ _), hsqV q.2⟩))
    exact h₁

/-- Between neighbouring levels a band that meets the frame of a torus system in finitely many
levels is a band of one solid torus, and neighbouring ones lie in different solid tori. -/
theorem exists_segments (B : TorusSystem S T) (hTT : range T'.toFun = range T.toFun)
    (hopen : T'.openPart = T.openPart) {E : (Circle × I) × ℝ → (T'.openPartᶜ : Set M)}
    (hE : IsOpenEmbedding E)
    (hET : ∀ q, (E q : M) ∈ range T'.toFun ↔ q.1.2 = 0 ∨ q.1.2 = 1) (L : Finset I)
    (hEF : ∀ q, (E q : M) ∈ B.frame ↔ q.1.2 ∈ L) :
    ∃ (n : ℕ) (t : Fin (n + 2) → I), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      (∀ k, t k = 0 ∨ t k = 1 ∨ t k ∈ L) ∧
      ∃ (j : Fin (n + 1) → Fin B.pieces)
        (c : (k : Fin (n + 1)) → (Circle × I) × ℝ → range (B.piece (j k)).toFun),
        (∀ k, IsBand (c k)) ∧
        (∀ k z s, (c k ((z, s), 0) : M) =
          E ((z, between (t k.castSucc) (t k.succ) s), 0)) ∧
        ∀ k : Fin n, j k.castSucc ≠ j k.succ := by
  classical
  have := S.t2Space
  set s : Finset I := insert 0 (insert 1 L) with hs
  have hsub : ({0, 1} : Finset I) ⊆ s := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [hs]
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 2 := ⟨s.card - 2, by
    have h := Finset.card_le_card hsub
    rw [Finset.card_pair (zero_ne_one : (0 : I) ≠ 1)] at h
    omega⟩
  set t := s.orderEmbOfFin hn
  have ht : StrictMono t := t.strictMono
  have hmemt : ∀ u ∈ s, ∃ k, t k = u := fun u hu => by
    have h : u ∈ range t := by rw [Finset.range_orderEmbOfFin]; exact hu
    exact h
  have ht0 : t 0 = 0 := by
    obtain ⟨k, hk⟩ := hmemt 0 (by simp [hs])
    exact le_antisymm (hk ▸ ht.monotone (Fin.zero_le k)) unitInterval.nonneg'
  have ht1 : t (Fin.last _) = 1 := by
    obtain ⟨k, hk⟩ := hmemt 1 (by simp [hs])
    exact le_antisymm unitInterval.le_one' (hk ▸ ht.monotone (Fin.le_last k))
  have htmem : ∀ k, t k = 0 ∨ t k = 1 ∨ t k ∈ L := fun k =>
    (Finset.mem_insert.1 (Finset.orderEmbOfFin_mem s hn k)).imp_right Finset.mem_insert.1
  have hgap : ∀ (k : Fin (n + 1)) (u : I), u ∈ Ioo (t k.castSucc) (t k.succ) →
      u ≠ 0 ∧ u ≠ 1 ∧ u ∉ L := fun k u hu => by
    have : u ∉ s := fun hus => by
      obtain ⟨l, rfl⟩ := hmemt u hus
      have h₁ := Fin.lt_def.1 (ht.lt_iff_lt.1 hu.1)
      have h₂ := Fin.lt_def.1 (ht.lt_iff_lt.1 hu.2)
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      omega
    simpa [hs, not_or] using this
  -- the solid torus of a segment
  have hseg : ∀ k : Fin (n + 1), ∃ l, ∀ q : (Circle × I) × ℝ,
      (q.1.2 ∈ Ioo (t k.castSucc) (t k.succ) → (E q : M) ∈ (B.piece l).openPart) ∧
      (q.1.2 ∈ Icc (t k.castSucc) (t k.succ) → (E q : M) ∈ range (B.piece l).toFun) := fun k => by
    set R : Set ((Circle × I) × ℝ) :=
      (univ ×ˢ Ioo (t k.castSucc) (t k.succ)) ×ˢ univ with hR
    have hlt : t k.castSucc < t k.succ := ht k.castSucc_lt_succ
    obtain ⟨u₀, hu₀⟩ := exists_between hlt
    have hR₀ : (((1 : Circle), u₀), (0 : ℝ)) ∈ R := ⟨⟨trivial, hu₀⟩, trivial⟩
    have hcov : ∀ q ∈ R, (E q : M) ∈ ⋃ l, (B.piece l).openPart := fun q hq => by
      obtain ⟨h0, h1, hq'⟩ := hgap k _ hq.1.2
      have hT : (E q : M) ∉ range T.toFun := fun h => by
        rcases (hET q).1 (by rwa [hTT]) with h | h
        exacts [h0 h, h1 h]
      obtain ⟨l, hl⟩ := mem_iUnion.1 (B.cover
        (show (E q : M) ∈ T.openPartᶜ by rw [← hopen]; exact (E q).2))
      refine mem_iUnion.2 ⟨l, by_contra fun hl' => ?_⟩
      rcases B.frontier_subset l ⟨hl, hl'⟩ with h | h
      exacts [hT h, hq' ((hEF q).1 h)]
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov _ hR₀)
    have : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have hpre : IsPreconnected ((fun q => (E q : M)) '' R) :=
      ((isPreconnected_univ.prod isPreconnected_Ioo).prod isPreconnected_univ).image _
        (continuous_subtype_val.comp hE.continuous).continuousOn
    have hinR : ∀ q ∈ R, (E q : M) ∈ (B.piece l).openPart := by
      have h := hpre.subset_left_of_subset_union (v := ⋃ l' ∈ ({l}ᶜ : Set _),
        (B.piece l').openPart) (B.piece l).isOpen_openPart
        (isOpen_biUnion fun l' _ => (B.piece l').isOpen_openPart)
        (disjoint_left.2 fun x hx hx' => ?_) (fun x hx => ?_)
        ⟨_, mem_image_of_mem _ hR₀, hl⟩
      · exact fun q hq => h (mem_image_of_mem _ hq)
      · obtain ⟨l', hl', hx'⟩ := mem_iUnion₂.1 hx'
        exact B.openPart_subset l hx (Or.inr (B.inter_subset (Ne.symm hl')
          ⟨openPart_subset_range _ hx, openPart_subset_range _ hx'⟩))
      · obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨l', hl'⟩ := mem_iUnion.1 (hcov q hq)
        by_cases h : l' = l
        · exact Or.inl (h ▸ hl')
        · exact Or.inr (mem_biUnion h hl')
    refine ⟨l, fun q => ⟨fun hq => hinR q ⟨⟨trivial, hq⟩, trivial⟩, fun hq => ?_⟩⟩
    have hcl : closure R ⊆ {q | (E q : M) ∈ range (B.piece l).toFun} :=
      ((B.piece l).isClosedEmbedding.isClosed_range.preimage
        (continuous_subtype_val.comp hE.continuous)).closure_subset_iff.2
          fun q hq => openPart_subset_range _ (hinR q hq)
    refine hcl ?_
    rw [hR, closure_prod_eq, closure_prod_eq, closure_univ, closure_univ, closure_Ioo hlt.ne]
    exact ⟨⟨trivial, hq⟩, trivial⟩
  choose j hj using hseg
  have hne : ∀ k : Fin n, j k.castSucc ≠ j k.succ := fun k hk => by
    set u := t k.castSucc.succ
    have hmid : k.castSucc.succ = k.succ.castSucc := Fin.succ_castSucc k
    have hlo : t k.castSucc.castSucc < u := ht k.castSucc.castSucc_lt_succ
    have hup : u < t k.succ.succ := (congrArg t hmid).trans_lt (ht k.succ.castSucc_lt_succ)
    have hu0 : u ≠ 0 := (unitInterval.nonneg'.trans_lt hlo).ne'
    have hu1 : u ≠ 1 := (hup.trans_le unitInterval.le_one').ne
    have huL : u ∈ L := ((htmem _).resolve_left hu0).resolve_left hu1
    set U : Set ((Circle × I) × ℝ) :=
      (univ ×ˢ Ioo (t k.castSucc.castSucc) (t k.succ.succ)) ×ˢ univ
    have hUo : IsOpen U := (isOpen_univ.prod isOpen_Ioo).prod isOpen_univ
    have hUT : ∀ q ∈ U, (E q : M) ∉ range T'.toFun := fun q hq h => by
      rcases (hET q).1 h with h | h
      · exact (h ▸ hq.1.2.1).not_ge unitInterval.nonneg'
      · exact (h ▸ hq.1.2.2).not_ge unitInterval.le_one'
    have he := isOpenEmbedding_val_comp (f := fun q : U => E q)
      (hE.comp hUo.isOpenEmbedding_subtypeVal)
      T'.isClosedEmbedding.isClosed_range.isOpen_compl
      (compl_subset_compl.2 (image_subset_range _ _)) fun q => hUT q q.2
    have hp : (((1 : Circle), u), (0 : ℝ)) ∈ U := ⟨⟨trivial, hlo, hup⟩, trivial⟩
    refine range_notMem_nhds (B.piece (j k.castSucc)) (x := (E ((1, u), 0) : M))
      ⟨((hj k.castSucc _).2 ⟨hlo.le, le_rfl⟩), fun h => B.openPart_subset _ h
        (Or.inr ((hEF _).2 huL))⟩
      (Filter.mem_of_superset (he.isOpen_range.mem_nhds ⟨⟨_, hp⟩, rfl⟩) ?_)
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    rcases le_total q.1.2 u with h | h
    · exact (hj k.castSucc q).2 ⟨hq.1.2.1.le, h⟩
    · rw [hk]
      exact (hj k.succ q).2 ⟨(congrArg t hmid).symm.trans_le h, hq.1.2.2.le⟩
  have hbetween : ∀ (k : Fin (n + 1)) (v : I), between (t k.castSucc) (t k.succ) v ∈
      Icc (t k.castSucc) (t k.succ) := fun k v => by
    have hle : (t k.castSucc : ℝ) ≤ t k.succ := ht.monotone k.castSucc_le_succ
    constructor <;> show (_ : ℝ) ≤ _ <;> simp only [between] <;>
      nlinarith [v.2.1, v.2.2]
  let c : (k : Fin (n + 1)) → (Circle × I) × ℝ → range (B.piece (j k)).toFun := fun k q =>
    ⟨E ((q.1.1, between (t k.castSucc) (t k.succ) q.1.2), q.2),
      (hj k _).2 (hbetween k q.1.2)⟩
  refine ⟨n, t, ht, ht0, ht1, htmem, j, c, fun k => ?_, fun k z v => rfl, hne⟩
  set a := t k.castSucc
  set b := t k.succ
  have hab : (0 : ℝ) < b - a := sub_pos.2 (ht k.castSucc_lt_succ)
  have hβc : Continuous (between a b) := by unfold between; fun_prop
  have hβi : Injective (between a b) := fun v w h => by
    have h' : (1 - (v : ℝ)) * a + v * b = (1 - (w : ℝ)) * a + w * b := congrArg Subtype.val h
    exact Subtype.ext (mul_right_cancel₀ hab.ne' (by linarith))
  have hβ : IsEmbedding (between a b) := (hβc.isClosedEmbedding hβi).isEmbedding
  have hin : ∀ q : (Circle × I) × ℝ, q.1.2 ≠ 0 → q.1.2 ≠ 1 →
      (c k q : M) ∈ (B.piece (j k)).openPart := fun q h0 h1 => by
    have h0' : (0 : ℝ) < q.1.2 := q.1.2.2.1.lt_of_ne fun h => h0 (Subtype.ext h.symm)
    have h1' : (q.1.2 : ℝ) < 1 := q.1.2.2.2.lt_of_ne fun h => h1 (Subtype.ext h)
    refine (hj k _).1 ⟨?_, ?_⟩ <;> show (_ : ℝ) < _ <;> simp only [between] <;> nlinarith
  have hce : IsEmbedding (c k) :=
    IsEmbedding.of_comp ((hE.continuous.comp (by fun_prop)).subtype_val.subtype_mk _)
      continuous_subtype_val (show IsEmbedding (fun q : (Circle × I) × ℝ =>
        (E ((q.1.1, between a b q.1.2), q.2) : M)) from IsEmbedding.subtypeVal.comp
          (hE.isEmbedding.comp ((IsEmbedding.id.prodMap hβ).prodMap IsEmbedding.id)))
  refine ⟨⟨hce, ?_⟩, fun q => ?_⟩
  · -- the segments beside this one are in other solid tori
    set N : Set I := (⋂ l : Fin (n + 1), {u | (l : ℕ) + 1 = k → t l.castSucc < u}) ∩
      ⋂ l : Fin (n + 1), {u | (l : ℕ) = k + 1 → u < t l.succ}
    have hN : IsOpen N := by
      refine (isOpen_iInter_of_finite fun l => ?_).inter (isOpen_iInter_of_finite fun l => ?_)
      · by_cases h : (l : ℕ) + 1 = k
        · simp only [h, true_implies]
          exact isOpen_Ioi
        · simp [h]
      · by_cases h : (l : ℕ) = k + 1
        · simp only [h, true_implies]
          exact isOpen_Iio
        · simp [h]
    obtain ⟨W, hW, hWE⟩ := isOpen_induced_iff.1
      (hE.isOpenMap _ ((isOpen_univ.prod hN).prod isOpen_univ))
    rw [show range (c k) = Subtype.val ⁻¹' W from ?_]
    · exact hW.preimage continuous_subtype_val
    ext ⟨y, hy⟩
    have hWE' : ∀ x : (T'.openPartᶜ : Set M), (x : M) ∈ W ↔
        x ∈ E '' ((univ ×ˢ N) ×ˢ univ) := fun x => Set.ext_iff.1 hWE x
    constructor
    · rintro ⟨q, hq⟩
      rw [← hq]
      refine (hWE' _).2 (mem_image_of_mem E ⟨⟨trivial, ?_⟩, trivial⟩)
      refine ⟨mem_iInter.2 fun l hl => (ht ?_).trans_le (hbetween k _).1,
        mem_iInter.2 fun l hl => (hbetween k _).2.trans_lt (ht ?_)⟩
      · simp only [Fin.lt_def, Fin.val_castSucc]; omega
      · simp only [Fin.lt_def, Fin.val_succ]; omega
    · intro hyW
      have hyW : y ∈ W := hyW
      obtain ⟨⟨⟨z, u⟩, r⟩, hq, hqy⟩ :=
        (hWE' ⟨y, hopen.symm ▸ B.piece_subset (j k) hy⟩).1 hyW
      have hqy' : (E ((z, u), r) : M) = y := congrArg Subtype.val hqy
      have hother : ∀ l, j l ≠ j k → (E ((z, u), r) : M) ∉ (B.piece (j l)).openPart :=
        fun l hl h => B.openPart_subset _ h (Or.inr (B.inter_subset hl
          ⟨openPart_subset_range _ h, hqy' ▸ hy⟩))
      have hu : a ≤ u ∧ u ≤ b := by
        constructor <;> by_contra hlt
        · obtain ⟨k', hk'⟩ : ∃ k' : Fin n, k'.succ = k := by
            refine ⟨k.pred fun h => ?_, Fin.succ_pred k _⟩
            exact hlt (by simp only [a, h, Fin.castSucc_zero, ht0]; exact unitInterval.nonneg')
          subst hk'
          refine hother k'.castSucc (hne k') ((hj k'.castSucc _).1
            ⟨mem_iInter.1 hq.1.2.1 k'.castSucc (by simp), ?_⟩)
          show u < t k'.castSucc.succ
          rw [Fin.succ_castSucc]
          exact not_le.1 hlt
        · obtain ⟨k', hk'⟩ : ∃ k' : Fin n, k'.castSucc = k := by
            refine ⟨k.castPred fun h => ?_, Fin.castSucc_castPred k _⟩
            exact hlt (by simp only [b, h, Fin.succ_last, ht1]; exact unitInterval.le_one')
          subst hk'
          refine hother k'.succ (hne k').symm ((hj k'.succ _).1
            ⟨?_, mem_iInter.1 hq.1.2.2 k'.succ (by simp)⟩)
          show t k'.succ.castSucc < u
          rw [← Fin.succ_castSucc]
          exact not_le.1 hlt
      have h0 : 0 ≤ ((u : ℝ) - a) / (b - a) := div_nonneg (sub_nonneg.2 hu.1) hab.le
      have h1 : ((u : ℝ) - a) / (b - a) ≤ 1 :=
        (div_le_one hab).2 (sub_le_sub_right (Subtype.coe_le_coe.2 hu.2) _)
      refine ⟨((z, ⟨_, h0, h1⟩), r), Subtype.ext ?_⟩
      rw [show (c k ((z, ⟨_, h0, h1⟩), r) : M) =
        E ((z, between a b ⟨_, h0, h1⟩), r) from rfl,
        show between a b ⟨_, h0, h1⟩ = u from Subtype.ext (by
          show (1 - ((u : ℝ) - a) / (b - a)) * a + ((u : ℝ) - a) / (b - a) * b = u
          field_simp
          ring)]
      exact hqy'
  · rw [Canon.manifoldBoundary, mem_compl_iff, mem_manifoldInterior_subtype_iff]
    refine ⟨fun h => by_contra fun h' => h (Filter.mem_of_superset
      ((B.piece (j k)).isOpen_openPart.mem_nhds (hin q (not_or.1 h').1 (not_or.1 h').2))
      (openPart_subset_range _)), fun h => range_notMem_nhds _ ⟨(c k q).2, fun hop => ?_⟩⟩
    refine B.openPart_subset _ hop ?_
    obtain ⟨l, hl⟩ : ∃ l, between a b q.1.2 = t l := by
      rcases h with h | h
      · exact ⟨k.castSucc, Subtype.ext (by simp [between, h, a])⟩
      · exact ⟨k.succ, Subtype.ext (by simp [between, h, b])⟩
    show (E ((q.1.1, between a b q.1.2), q.2) : M) ∈ _
    rw [hl]
    rcases htmem l with h | h | h
    · exact Or.inl (hTT ▸ (hET _).2 (Or.inl h))
    · exact Or.inl (hTT ▸ (hET _).2 (Or.inr h))
    · exact Or.inr ((hEF _).2 h)

end TorusSystem

end Manifold3.SeifertIsotopy
