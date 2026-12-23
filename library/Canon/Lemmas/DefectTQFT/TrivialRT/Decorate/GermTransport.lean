/-
Isomorphisms near a point of a line.
-/
import Canon.DefectTQFT.TrivialRT.Data
import Canon.Lemmas.DefectTQFT.Bord.LocalLink
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.LineMarking
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Germs

/-!
# Germs of isomorphisms at points of lines

An isomorphism of surfaces that carries a point of a line to a point of a line gives an
isomorphism of the two charts, carries the germs of the sheets at the one to those at the other,
and pulls markings back to markings.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.exists_link_iso_germ`: the isomorphism of the links and the
  germs of edges.
* `DefectTQFT.LineCell.exists_pullback`: the bijection of sheets and the pullback of markings.
-/

open Finset Filter Topology

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {m c : ℕ} {L : Fin (m + 1) → Type u} {A B : StratifiedComplex L c}

/-- An isomorphism carrying a vertex to a vertex gives an isomorphism of the links, and carries
the edge to a vertex that is a stratum of the link to the edge to its image, near the vertex. -/
theorem Iso.exists_link_iso_germ (Φ : A.Iso B) {u w : ℕ} {xu : A.Space}
    (hxu : xu.1 = Pi.single u 1) (hxw : (Φ.toHomeomorph xu).1 = Pi.single w 1) :
    ∃ E : Iso (A.link u) (B.link w), ∀ (z : (A.link u).Space) (q q' : ℕ) (σ : Σ i, L i),
      z.1 = Pi.single q 1 → (E.toHomeomorph z).1 = Pi.single q' 1 →
      (A.link u).label {q} = some σ → (σ.1 : ℕ) = c + 1 →
        Φ.GermMapsTo u {u, q} {w, q'} := by
  obtain ⟨U, hU, F, hF⟩ := Φ.isPL xu
  have hopen : 𝓝 (Φ.toHomeomorph xu) ≤ Filter.map Φ.toHomeomorph (𝓝 xu) :=
    (Φ.toHomeomorph.map_nhds_eq xu).ge
  obtain ⟨E, e, he0, he1, -, hE⟩ := exists_iso_link_of_local (Φ.toHomeomorph xu) hxw xu hxu hU
    Φ.toHomeomorph rfl Φ.toHomeomorph.continuous.continuousOn
    Φ.toHomeomorph.injective.injOn hopen F hF (fun y _ => Φ.labelAt_eq y)
    (fun s t k hs ht p hsT htT hps hpt hp h0 h0' => Φ.orientation_eq s t k hs ht p hsT htT
      (fun a => (hps a).le) (fun a => (hpt a).le)
      (fun ω hω => by obtain ⟨y, -, h1, h2⟩ := hp ω hω; exact ⟨y, h1, h2⟩) h0 h0')
  refine ⟨E, fun z q q' σ hz hz' hσ hσc => ?_⟩
  have hzq : (A.link u).support z.1 = {q} := by
    ext v
    rw [← (A.link u).ne_zero_iff_mem_support, hz]
    simp [Pi.single_apply]
  obtain ⟨ρ, hρ, hray⟩ := hE z σ ((congrArg (A.link u).label hzq).trans hσ) hσc
  have hqw : q' ≠ w := fun h => by
    have := apply_eq_zero_of_link (E.toHomeomorph z)
    rw [hz', h] at this
    simp at this
  have hqu : q ≠ u := fun h => by
    have := apply_eq_zero_of_link z
    rw [hz, h] at this
    simp at this
  refine ⟨min e (1 / (ρ + 1)), lt_min he0 (by positivity), fun x hx hxu' => ?_⟩
  have hsum := sum_eq_one A x (hx ▸ filter_subset _ _) hx.le
  rw [sum_pair hqu.symm] at hsum
  have hr0 : 0 < x.1 q := lt_of_le_of_ne (x.2.1 q) (Ne.symm
    ((A.ne_zero_iff_mem_support x q).2 (hx ▸ by simp)))
  have hle := min_le_left e (1 / (ρ + 1))
  have hle' := min_le_right e (1 / (ρ + 1))
  have hxy : x.1 = ray u (x.1 q) z.1 := by
    funext v
    rw [hz]
    rcases eq_or_ne v u with rfl | hv
    · rw [ray_self (by simp [hqu.symm])]; linarith
    rw [ray_of_ne hv]
    rcases eq_or_ne v q with rfl | hv'
    · simp
    · rw [eq_zero_of_support_subset x hx.le (by simp [hv, hv'])]
      simp [hv']
  have hlt : x.1 q * ρ < 1 := by
    have h1 : x.1 q < 1 / (ρ + 1) := by linarith
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith
  have hg := hray (x.1 q) hr0 (by linarith) x hxy
  rw [hz'] at hg
  ext v
  rw [← B.ne_zero_iff_mem_support, hg]
  rcases eq_or_ne v w with rfl | hv
  · simp [ray_self (show (Pi.single q' (1 : ℝ) : ℕ → ℝ) v = 0 by simp [hqw.symm]),
      sub_ne_zero.2 hlt.ne']
  · rw [ray_of_ne hv]
    rcases eq_or_ne v q' with rfl | hv'
    · simp [hr0.ne', hρ.ne']
    · simp [hv, hv']

/-- The charts at corresponding points of lines are isomorphic by the isomorphism of the links. -/
theorem exists_lineChart_iso {L : Fin 4 → Type u} {A B : StratifiedComplex L 1} (Φ : A.Iso B)
    {u w : ℕ} {xu : A.Space} (hxu : xu.1 = Pi.single u 1)
    (hxw : (Φ.toHomeomorph xu).1 = Pi.single w 1) (ho : A.orient {u} = B.orient {w}) :
    ∃ E : Iso (A.lineChart u) (B.lineChart w), ∀ q q', VertexMapsTo E q (Pi.single q' 1) →
      IsWallVertex (A.lineChart u) q → Φ.GermMapsTo u {u, q} {w, q'} := by
  obtain ⟨E, hE⟩ := Φ.exists_link_iso_germ hxu hxw
  unfold lineChart
  rcases Int.units_eq_one_or (A.orient {u}) with h | h
  · rw [if_pos h, if_pos (ho ▸ h)]
    exact ⟨E, fun q q' ⟨z, hz, hz'⟩ ⟨σ, hσ, hσc⟩ => hE z q q' σ hz hz' hσ hσc⟩
  · rw [if_neg (by simp [h]), if_neg (by simp [← ho, h])]
    exact ⟨E.reverse, fun q q' ⟨z, hz, hz'⟩ ⟨σ, hσ, hσc⟩ => hE z q q' σ hz hz' hσ hσc⟩

end StratifiedComplex

open StratifiedComplex

variable {k : Type u} [Field k] {P : Type (u + 1)}
  {A B : StratifiedComplex (trivialRTLabels k P) 1}

/-- An isomorphism of charts at two points of lines with one label matches the sheets there and
carries every marking back. -/
theorem LineCell.exists_pullback_chart (p : LineCell A) (q : LineCell B) {u w : ℕ}
    (hp : p.cell = {u}) (hq : q.cell = {w}) (hlab : p.label = q.label)
    (E : Iso (A.lineChart u) (B.lineChart w))
    (hB : Equivalent (B.lineChart w) (LineMultimodule.lineSphere (P := P) q.label)) :
    ∃ f : {t : SurfaceCell A // p.cell ⊆ t.cell} ≃ {t : SurfaceCell B // q.cell ⊆ t.cell},
      (∀ t, ∃ a b, t.1.cell = {u, a} ∧ (f t).1.cell = {w, b} ∧
        VertexMapsTo E a (Pi.single b 1) ∧ IsWallVertex (A.lineChart u) a) ∧
      ∀ μ : Marking q, ∃ μ' : Marking p, ∀ t, (μ'.number t : ℕ) = μ.number (f t) := by
  obtain ⟨s, x, hl, hcard, rfl⟩ := q.exists_eq_mk
  obtain ⟨s', x', hl', hcard', rfl⟩ := p.exists_eq_mk
  rw [LineCell.cell_mk] at hp hq
  subst hp hq
  obtain rfl : x' = x := hlab
  obtain ⟨eB⟩ := hB
  obtain ⟨vA, sA, hcA, hmA, hlA, hnA⟩ :=
    (LineCell.mk _ x' hl' hcard').exists_sheets rfl (E.trans eB)
  obtain ⟨vB, sB, hcB, hmB, hlB, hnB⟩ := (LineCell.mk _ x' hl hcard).exists_sheets rfl eB
  refine ⟨sA.symm.trans sB, fun t => ?_, fun μ => ?_⟩
  · obtain ⟨i, rfl⟩ := sA.surjective t
    refine ⟨vA i, vB i, hcA i, ?_, ?_, (LineCell.mk _ x' hl' hcard').isWallVertex_iff rfl _ |>.2
      ⟨(sA i).1, (hcA i).trans (pair_comm _ _)⟩⟩
    · change (sB (sA.symm (sA i))).1.cell = _
      rw [Equiv.symm_apply_apply]
      exact hcB i
    · obtain ⟨z, hz, hz'⟩ := hmA i
      obtain ⟨y, hy, hy'⟩ := hmB i
      refine ⟨z, hz, ?_⟩
      have : E.toHomeomorph z = y := eB.toHomeomorph.injective (Subtype.ext (hz'.trans hy'.symm))
      rw [this, hy]
  · refine ⟨⟨(sA.symm.trans sB).trans μ.number, fun t => ?_, fun t t' h => ?_⟩, fun t => rfl⟩
    · obtain ⟨i, rfl⟩ := sA.surjective t
      change x'.sheet (μ.number (sB (sA.symm (sA i)))) = _
      rw [Equiv.symm_apply_apply]
      exact (hlB i).trans (μ.sheet_eq (sB i)).symm |>.symm |>.trans (hlA i)
    · obtain ⟨i, rfl⟩ := sA.surjective t
      obtain rfl : t' = sA (finRotate _ i) := Subtype.ext ((hnA i t'.1).1 h)
      change μ.number (sB (sA.symm (sA (finRotate _ i)))) =
        finRotate _ (μ.number (sB (sA.symm (sA i))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact μ.next_eq _ _ ((hnB i _).2 rfl)

/-- An isomorphism that carries a point of a line to another carries a chart there back, the germs
of the sheets over, and every marking back. -/
theorem LineCell.exists_pullback (Φ : A.Iso B) (p : LineCell A) (q : LineCell B) {u w : ℕ}
    (hp : p.cell = {u}) (hq : q.cell = {w}) (hΦ : Φ.MapsTo p.cell q.cell)
    (hB : Equivalent (B.lineChart w) (LineMultimodule.lineSphere (P := P) q.label)) :
    Equivalent (A.lineChart u) (LineMultimodule.lineSphere (P := P) p.label) ∧
      p.label = q.label ∧ A.orient p.cell = B.orient q.cell ∧
      ∃ f : {t : SurfaceCell A // p.cell ⊆ t.cell} ≃ {t : SurfaceCell B // q.cell ⊆ t.cell},
        (∀ t, Φ.GermMapsTo u t.1.cell (f t).1.cell) ∧
        ∀ μ : Marking q, ∃ μ' : Marking p, ∀ t, (μ'.number t : ℕ) = μ.number (f t) := by
  obtain ⟨xu, hsu⟩ := exists_support_eq (P := A) (s := p.cell)
    (mem_faces.2 (by rw [p.label_eq]; rfl))
  have hl : A.labelAt xu = some ⟨1, p.label⟩ := (congrArg A.label hsu).trans p.label_eq
  obtain ⟨a, b, hxa, hyb, -, hlb, ho⟩ := Φ.exists_top_vertex xu hl rfl
  have hxu : xu.1 = Pi.single u 1 :=
    eq_single_of_support_subset_singleton xu (hp ▸ hsu).subset
  obtain rfl : a = u := by
    by_contra hne
    have := congrFun (hxa.symm.trans hxu) a
    simp [hne] at this
  obtain rfl : b = w := by
    have h := eq_single_of_support_subset_singleton _ ((hΦ xu hsu).trans hq).subset
    by_contra hne
    have := congrFun (hyb.symm.trans h) b
    simp [hne] at this
  have hlabel : p.label = q.label := by
    have h := q.label_eq
    rw [hq] at h
    exact eq_of_heq (Sigma.ext_iff.1 (Option.some_inj.1 (hlb.symm.trans h))).2
  obtain ⟨E, hE⟩ := exists_lineChart_iso Φ hxu hyb ho
  obtain ⟨f, hf, hμ⟩ := p.exists_pullback_chart q hp hq hlabel E hB
  refine ⟨?_, hlabel, by rw [hp, hq]; exact ho, f, fun t => ?_, hμ⟩
  · obtain ⟨eB⟩ := hB
    rw [hlabel]
    exact ⟨E.trans eB⟩
  · obtain ⟨a', b', ht, hft, hm, hw⟩ := hf t
    rw [ht, hft]
    exact hE a' b' hm hw

end DefectTQFT
