/-
The insertion of a commutator of pure braids into a link in Euclidean space keeps the linking
integrals of the closed components, after Habiro, Claspers and finite type invariants of links,
§5.3.
-/
import Canon.Clasper.PureBraid
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Braid.BoxTopology
import Canon.Lemmas.Braid.PairWinding
import Canon.Lemmas.Clasper.BraidInsertionLinking
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Knot.LinkingIntegral

/-!
# Insertion of braid commutators and linking integrals

The insertion of a commutator of pure braids into a link in Euclidean 3-space does not change the
Gauss linking integral of two closed components: in such a braid two strands do not wind about
each other.

## Main results

* `Clasper.Link.IsBraidInsertion.linkingIntegral_eq`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

namespace Link

variable {a c n : ℕ} {P : Fin a × Bool → EuclideanSpace ℝ (Fin 3)}
  {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- The circle components are disjoint from each other and from the arcs: a segment of the box
that lies on the link lies wholly on a circle component or does not meet it. -/
theorem segment_mem_range_iff (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) (j : Fin c)
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    (hmem : ∀ s ∈ Icc (0:ℝ) 1, f s ∈ γ.carrier) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    f s ∈ range (γ.toFun j) ↔ f 0 ∈ range (γ.toFun j) := by
  have hcl : ∀ l, IsClosed (range (γ.toFun l)) := fun l =>
    (Periodic.compact_of_continuous (γ.toLink.periodic l) Real.two_pi_pos.ne'
      (γ.toLink.contMDiff l).continuous).isClosed
  set R : Set (EuclideanSpace ℝ (Fin 3)) :=
    (⋃ i, range (γ.arc i)) ∪ ⋃ l ∈ {l | l ≠ j}, range (γ.toFun l)
  have hR : IsClosed R :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (γ.arc_contMDiff i).continuous).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun l _ => hcl l)
  have hdis : ∀ x, x ∈ range (γ.toFun j) → x ∉ R := by
    rintro x ⟨t, rfl⟩ (h | h)
    · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      exact γ.arc_ne_circle i u j t hu
    · obtain ⟨l, hl, u, hu⟩ := mem_iUnion₂.1 h
      exact hl (γ.toLink.injective hu).1
  have hcov : Icc (0:ℝ) 1 ⊆ f ⁻¹' range (γ.toFun j) ∪ f ⁻¹' R := by
    intro u hu
    rcases hmem u hu with h | h
    · exact .inr (.inl h)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      by_cases hlj : l = j
      · exact .inl (hlj ▸ hl)
      · exact .inr (.inr (mem_biUnion hlj hl))
  by_contra hne
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
    ((hcl j).preimage hf) (hR.preimage hf) hcov
    (by rcases (em (f s ∈ range (γ.toFun j))) with h | h
        exacts [⟨s, hs, h⟩, ⟨0, h0, by tauto⟩])
    (by rcases (em (f s ∈ range (γ.toFun j))) with h | h
        exacts [⟨0, h0, (hcov h0).resolve_left fun h' => hne ⟨fun _ => h', fun _ => h⟩⟩,
          ⟨s, hs, (hcov hs).resolve_left h⟩])
  exact hdis _ hu1 hu2

/-- **Commutators of pure braids keep the linking integrals.** The insertion of a pure braid of
the second or a later term of the lower central series into a link in Euclidean 3-space does not
change the Gauss linking integral of two distinct circle components. -/
theorem IsBraidInsertion.linkingIntegral_eq
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} {b : Braid.PureBraidGroup n} {m : ℕ}
    (hm : 1 ≤ m) (hb : (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries m)
    (h : γ.IsBraidInsertion o γ' b) {j l : Fin c} (hjl : j ≠ l) :
    Knot.linkingIntegral (γ'.toFun j) (γ'.toFun l) =
      Knot.linkingIntegral (γ.toFun j) (γ.toFun l) := by
  obtain ⟨β, i, ⟨w, Γ, hw, hΓ, hends, hΓinj, hΓbox, hΓ0, hβ⟩, hi, hor, hinj, hγ, hγ', -, hcirc⟩ := h
  have hi' : ContDiff ℝ ∞ i := contMDiff_iff_contDiff.1 hi
  have hbij : ∀ x, Bijective (fderiv ℝ i x) := fun x => by
    obtain ⟨L, hL, -⟩ := hor x
    have e : (fderiv ℝ i x : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = L :=
      funext fun v => by rw [← mfderiv_eq_fderiv]; exact (hL v).symm
    rw [e]
    exact L.bijective
  rw [← hw] at hb
  have hΓc : ∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2 := fun k => (hΓ k).continuous
  -- the strands
  set z : Fin n → ℝ → ℂ := fun k s => Γ 1 k s
  have hz : ∀ k, Continuous (z k) := fun k =>
    (hΓc k).comp (continuous_const.prodMk continuous_id)
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hperm : Braid.strandPerm w = 1 := by
    rw [Braid.strandPerm_eq_toPerm_inv,
      MonoidHom.mem_ker.1 (Subgroup.lowerCentralSeries_antitone _ (Nat.zero_le m) hb), inv_one]
  have hze : ∀ k, z k 0 = (k.val : ℂ) ∧ z k 1 = (k.val : ℂ) := fun k => by
    refine ⟨(hends 1 h1I k).1, ?_⟩
    rw [show z k 1 = Γ 1 k 1 from rfl, (hends 1 h1I k).2,
      Braid.eq_strand_of_geometricBraid_eq (γ := fun k s => Γ 0 k s)
        (fun j => (hΓc j).comp (continuous_const.prodMk continuous_id))
        (fun j => (hends 0 ⟨le_rfl, zero_le_one⟩ j).1) hΓ0 k zero_le_one le_rfl,
      mul_one, Braid.strand_length, hperm]
    rfl
  have hlog : ∀ p q, p ≠ q → ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ ℓ 1 = ℓ 0 ∧
      Complex.exp (ℓ 0) = (p.val : ℂ) - q.val ∧
        ∀ s ∈ Icc (0:ℝ) 1, Complex.exp (ℓ s) = z p s - z q s := fun p q hpq =>
    Braid.exists_log_sub_of_mem_lowerCentralSeries hm hb hΓc hends hΓinj hΓ0 hpq
  -- the circle components, the first link reparametrised
  choose φ hφp hφ using hcirc
  have hφc : ∀ k, ContDiff ℝ ∞ (φ k) := fun k => contMDiff_iff_contDiff.1 (φ k).contMDiff
  let A : Fin c → ℝ → EuclideanSpace ℝ (Fin 3) := fun k s => γ.toFun k (φ k s)
  have hγc : ∀ (δ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) k, ContDiff ℝ ∞ (δ.toFun k) :=
    fun δ k => contMDiff_iff_contDiff.1 (δ.toLink.contMDiff k)
  have hAc : ∀ k, ContDiff ℝ ∞ (A k) := fun k => (hγc γ k).comp (hφc k)
  have hAp : ∀ k, Periodic (A k) (2 * Real.pi) := fun k s => by
    simp only [A, hφp k s, γ.toLink.periodic k (φ k s)]
  have hrange : ∀ k, range (A k) = range (γ.toFun k) := fun k =>
    (φ k).toEquiv.surjective.range_comp (γ.toFun k)
  have hAinj : ∀ k s t, A k s = A k t → ∃ m : ℤ, s = t + m * (2 * Real.pi) := by
    intro k s t e
    obtain ⟨-, m, hm⟩ := γ.toLink.injective e
    have hD : ∀ m : ℤ, φ k (t + m * (2 * Real.pi)) = φ k t + m * (2 * Real.pi) := by
      intro m
      have hper : Periodic (fun s => φ k s - s) (2 * Real.pi) := fun s => by
        simp only [hφp k s]
        ring
      have h := hper.int_mul m t
      linarith
    exact ⟨m, (φ k).injective (show φ k s = φ k (t + m * (2 * Real.pi)) by rw [hD m]; linarith)⟩
  have hnil : ∀ {x}, x ∈ Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) →
      ∃ k : Fin n, ∃ s ∈ Icc (0:ℝ) 1, x = boxPoint k.val s := by
    rintro x ⟨k, s, h0, h1, rfl⟩
    exact ⟨k, s, ⟨h0, h1⟩, by simp [boxPoint]⟩
  have hAK : ∀ k t, A k t ∈ i '' Braid.braidBox n →
      ∃ q : Fin n, ∃ s ∈ Icc (0:ℝ) 1, A k t = i (boxPoint q.val s) := by
    intro k t ht
    obtain ⟨x, hx, e⟩ := hγ.subset ⟨.inr (mem_iUnion.2 ⟨k, φ k t, rfl⟩), ht⟩
    obtain ⟨q, s, hs, rfl⟩ := hnil hx
    exact ⟨q, s, hs, e.symm⟩
  have hseg : ∀ k (q : Fin n), ∀ s ∈ Icc (0:ℝ) 1,
      (i (boxPoint q.val s) ∈ range (A k) ↔ i (boxPoint q.val 0) ∈ range (A k)) := by
    intro k q s hs
    rw [hrange]
    refine γ.segment_mem_range_iff k (hi'.continuous.comp
      (continuous_boxPoint.comp (continuous_const.prodMk continuous_id))) (fun u hu => ?_) hs
    exact (hγ.symm.subset
      (mem_image_of_mem i ⟨q, u, hu.1, hu.2, by simp [boxPoint]⟩)).1
  have hD : ∀ k, Nonempty (BoxCrossing i n (2 * Real.pi) (A k)) := by
    intro k
    obtain ⟨t₀, ht₀⟩ := Braid.exists_notMem_image_braidBox hi'.continuous.continuousOn hinj
      (hAc k).continuous (hAp k)
      (fun s t e => by obtain ⟨m, hm⟩ := hAinj k s t e; exact ⟨m, by linarith⟩)
      fun t ht => hγ.subset ⟨.inr (mem_iUnion.2 ⟨k, φ k t, rfl⟩), ht⟩
    exact nonempty_boxCrossing hi'.continuous hinj Real.two_pi_pos (hAc k).continuous (hAp k)
      (hAinj k) (hAK k) (hseg k) ht₀
  obtain ⟨D⟩ := hD j
  obtain ⟨E⟩ := hD l
  have hdrawn : ∀ k (D : BoxCrossing i n (2 * Real.pi) (A k)), D.IsDrawn z (γ'.toFun k) := by
    intro k D
    refine D.isDrawn hi'.continuous hinj Real.two_pi_pos (hAc k).continuous
      (hγc γ' k).continuous (hAp k) (γ'.toLink.periodic k) hz hze ?_ (fun s hs => hΓinj 1 h1I s hs)
      (fun t ht => ?_) (hφ k)
    · intro q s hs
      obtain ⟨h1, h2, h3⟩ := hΓbox 1 h1I s hs q
      exact boxPoint_mem_braidBox ⟨h1.le, h2.le, h3.le⟩ hs
    · obtain ⟨x, hx, e⟩ := hγ'.subset ⟨.inr (mem_iUnion.2 ⟨k, t, rfl⟩), ht⟩
      rw [hβ] at hx
      obtain ⟨q, s, h0, h1, rfl⟩ := hx
      exact ⟨q, s, ⟨h0, h1⟩, e.symm⟩
  have hne : ∀ (δ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) s t,
      δ.toFun j s ≠ δ.toFun l t := fun δ s t e => hjl (δ.toLink.injective e).1
  rw [linkingIntegral_eq_of_isDrawn hi' hinj hbij hz hze
    (fun q s hs => hΓbox 1 h1I s hs q) hlog
    ((hAc j).of_le ENat.LEInfty.out) ((hAc l).of_le ENat.LEInfty.out)
    ((hγc γ' j).of_le ENat.LEInfty.out) ((hγc γ' l).of_le ENat.LEInfty.out) (hAp j) (hAp l)
    (γ'.toLink.periodic j) (γ'.toLink.periodic l) (fun s t => hne γ _ _) (hne γ') D E (hAK j)
    (hAK l) (hdrawn j D) (hdrawn l E)]
  exact GaussLinking.gaussLinking_comp_reparam (c₁ := fun s => Knot.coords3 (γ.toFun j s))
    (c₂ := fun t => Knot.coords3 (γ.toFun l t)) (φ₁ := φ j) (φ₂ := φ l) (T := 2 * Real.pi)
    (Knot.coords3.contDiff.comp ((hγc γ j).of_le ENat.LEInfty.out))
    (Knot.coords3.contDiff.comp ((hγc γ l).of_le ENat.LEInfty.out))
    (fun s => congrArg Knot.coords3 (γ.toLink.periodic j s))
    (fun t => congrArg Knot.coords3 (γ.toLink.periodic l t))
    (fun s t h => hne γ s t (Knot.coords3_injective h)) ((hφc j).of_le ENat.LEInfty.out)
    ((hφc l).of_le ENat.LEInfty.out) (hφp j) (hφp l)

end Link

end Clasper
