/-
Comparing charts of complexes near a vertex.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Chart
import Canon.Lemmas.DefectTQFT.Bord.LocalLink
import Canon.DefectTQFT.Bord.DefectData

/-!
# Charts that share a neighbourhood

Two complexes with charts in drawings with the same labels and orientation tests, whose sets
agree near the common place of two vertices, have isomorphic links at these vertices. So local
models and end cones pass from one to the other.

## Main results

* `DefectTQFT.StratifiedComplex.SpaceChart.AgreeAt`: two drawings agree near a point.
* `DefectTQFT.StratifiedComplex.SpaceChart.exists_link_iso`.
* `DefectTQFT.StratifiedComplex.SpaceChart.isModelledAt_of_chart`,
  `DefectTQFT.StratifiedComplex.SpaceChart.equivalentRel_link_of_chart`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.SpaceChart

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*} [Fintype ι] {X Y : Set (ι → ℝ)}
  {lab lab' : (ι → ℝ) → Option (Σ i, L i)} {vol vol' : ∀ k, (Fin k → ι → ℝ) → ℝ}
  {P Q : StratifiedComplex L c}

/-- Two drawings agree at `p`: near `p` they have the same labels, and the same orientation tests
of tuples whose hull is near `p`. -/
def AgreeAt (lab : (ι → ℝ) → Option (Σ i, L i)) (vol : ∀ k, (Fin k → ι → ℝ) → ℝ)
    (lab' : (ι → ℝ) → Option (Σ i, L i)) (vol' : ∀ k, (Fin k → ι → ℝ) → ℝ) (p : ι → ℝ) : Prop :=
  ∃ O ∈ 𝓝 p, (∀ r ∈ O, lab' r = lab r) ∧
    ∀ (k : ℕ) (q : Fin k → ι → ℝ), (∀ w ∈ stdSimplex ℝ (Fin k), ∑ a, w a • q a ∈ O) →
      vol' k q = vol k q

omit [Fintype ι] in
/-- A drawing agrees with itself. -/
theorem AgreeAt.refl (p : ι → ℝ) : AgreeAt lab vol lab vol p :=
  ⟨univ, univ_mem, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The change from one chart to another near a common place: a piecewise linear homeomorphism
between neighbourhoods that keeps labels, orientations and places. -/
theorem exists_transition (C : SpaceChart P X lab vol) (C' : SpaceChart Q Y lab' vol')
    (pv : P.Space) (qw : Q.Space) (h : (C.toHomeomorph pv).1 = (C'.toHomeomorph qw).1)
    (hXY : ∀ᶠ r in 𝓝 (C.toHomeomorph pv).1, r ∈ X ↔ r ∈ Y)
    (hag : AgreeAt lab vol lab' vol' (C.toHomeomorph pv).1) :
    ∃ (U : Set Q.Space) (g : Q.Space → P.Space) (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ))),
      U ∈ 𝓝 qw ∧ g qw = pv ∧ ContinuousOn g U ∧ Set.InjOn g U ∧
      𝓝 pv ≤ Filter.map g (𝓝 qw) ∧ (∀ y ∈ U, ∃ a ∈ A, (g y).1 = a y.1) ∧
      (∀ y ∈ U, P.labelAt (g y) = Q.labelAt y) ∧
      (∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k) (p : Fin k → Q.Space),
        Q.IsTop s → P.IsTop t → (∀ a, Q.support (p a).1 = s) →
        (∀ a, P.support (g (p a)).1 = t) →
        (∀ ω ∈ stdSimplex ℝ (Fin k), ∃ y ∈ U,
          y.1 = ∑ a, ω a • (p a).1 ∧ (g y).1 = ∑ a, ω a • (g (p a)).1) →
        frameDet s hs (fun a => (p a).1) ≠ 0 → frameDet t ht (fun a => (g (p a)).1) ≠ 0 →
        0 < ((Q.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
          (((P.orient t : ℤ) : ℝ) * frameDet t ht fun a => (g (p a)).1)) ∧
      ∀ y ∈ U, (C.toHomeomorph (g y)).1 = (C'.toHomeomorph y).1 := by
  classical
  let g : Q.Space → P.Space := fun y =>
    if hy : (C'.toHomeomorph y).1 ∈ X then C.toHomeomorph.symm ⟨_, hy⟩ else pv
  have over : ∀ {y}, (C'.toHomeomorph y).1 ∈ X →
      (C.toHomeomorph (g y)).1 = (C'.toHomeomorph y).1 := fun {y} hy => by simp [g, hy]
  have heq : ∀ᶠ y in 𝓝 qw, (C'.toHomeomorph y).1 ∈ X :=
    ((C'.continuous_val.tendsto qw).eventually (h ▸ hXY)).mono fun y hy =>
      hy.2 (C'.toHomeomorph y).2
  have hgw : g qw = pv :=
    C.toHomeomorph.injective (Subtype.ext ((over heq.self_of_nhds).trans h.symm))
  set V : Set Q.Space := {y | (C'.toHomeomorph y).1 ∈ X}
  have hcont : ContinuousOn g V := continuousOn_iff_continuous_domRestrict.2 <| by
    have e : V.domRestrict g = fun y : V => C.toHomeomorph.symm ⟨_, y.2⟩ :=
      funext fun y => dif_pos y.2
    rw [e]
    exact C.toHomeomorph.symm.continuous.comp
      ((C'.continuous_val.comp continuous_subtype_val).subtype_mk _)
  have hgc : ContinuousAt g qw := hcont.continuousAt heq
  -- the change is a selection of finitely many affine maps
  have hsel : PL.IsAffineSelectionAt Subtype.val (fun y => (g y).1) qw := by
    obtain ⟨v, hv, B, hB⟩ := C.isPL_symm ⟨_, heq.self_of_nhds⟩
    obtain ⟨u, hu, A, hA⟩ := C'.isPL qw
    obtain ⟨o, ho, hov⟩ := (mem_nhds_subtype X ⟨_, heq.self_of_nhds⟩ v).1 hv
    refine ⟨V ∩ u ∩ (fun y => (C'.toHomeomorph y).1) ⁻¹' o, inter_mem (inter_mem heq hu)
      (C'.continuous_val.continuousAt.preimage_mem_nhds ho),
      (B ×ˢ A).image fun p => p.1.comp p.2, fun y hy => ?_⟩
    obtain ⟨b, hb, hyb⟩ := hB ⟨_, hy.1.1⟩ (hov hy.2)
    obtain ⟨a, ha, hya⟩ := hA y hy.1.2
    refine ⟨b.comp a, Finset.mem_image.2 ⟨(b, a), Finset.mem_product.2 ⟨hb, ha⟩, rfl⟩, ?_⟩
    show (g y).1 = b.comp a y.1
    rw [AffineMap.comp_apply, ← hya]
    refine Eq.trans (congrArg Subtype.val ?_) hyb
    exact dif_pos (show (C'.toHomeomorph y).1 ∈ X from hy.1.1)
  obtain ⟨u, hu, A, hA⟩ := hsel
  obtain ⟨O, hO, hlabO, hvolO⟩ := hag
  set W := V ∩ (fun y => (C'.toHomeomorph y).1) ⁻¹' O
  refine ⟨W ∩ u, g, A, inter_mem (inter_mem heq
      (C'.continuous_val.continuousAt.preimage_mem_nhds (h ▸ hO))) hu, hgw,
    hcont.mono (inter_subset_left.trans inter_subset_left), ?_, ?_,
    fun y hy => hA y hy.2, fun y hy => ?_, ?_, fun y hy => over hy.1.1⟩
  · intro y hy y' hy' e
    exact C'.toHomeomorph.injective (Subtype.ext (by rw [← over hy.1.1, e, over hy'.1.1]))
  · intro S hS
    rw [Filter.mem_map] at hS
    -- the inverse change
    let k : P.Space → Q.Space := fun x =>
      if hx : (C.toHomeomorph x).1 ∈ Y then C'.toHomeomorph.symm ⟨_, hx⟩ else qw
    have heq' : ∀ᶠ x in 𝓝 pv, (C.toHomeomorph x).1 ∈ Y :=
      ((C.continuous_val.tendsto pv).eventually hXY).mono fun x hx => hx.1 (C.toHomeomorph x).2
    have hk : ContinuousOn k {x | (C.toHomeomorph x).1 ∈ Y} :=
      continuousOn_iff_continuous_domRestrict.2 <| by
        have e : ({x | (C.toHomeomorph x).1 ∈ Y} : Set P.Space).domRestrict k =
            fun x => C'.toHomeomorph.symm ⟨_, x.2⟩ := funext fun x => dif_pos x.2
        rw [e]
        exact C'.toHomeomorph.symm.continuous.comp
          ((C.continuous_val.comp continuous_subtype_val).subtype_mk _)
    have kover : ∀ {x}, (C.toHomeomorph x).1 ∈ Y →
        (C'.toHomeomorph (k x)).1 = (C.toHomeomorph x).1 := fun {x} hx => by simp [k, hx]
    have hkp : k pv = qw :=
      C'.toHomeomorph.injective (Subtype.ext ((kover heq'.self_of_nhds).trans h))
    filter_upwards [heq', (hk.continuousAt heq').preimage_mem_nhds (hkp.symm ▸ hS)] with x hx hxS
    have hg : g (k x) = x := C.toHomeomorph.injective (Subtype.ext (by
      rw [over (by rw [kover hx]; exact (C.toHomeomorph x).2), kover hx]))
    rw [← hg]
    exact hxS
  · rw [C.labelAt_eq, over hy.1.1, C'.labelAt_eq, hlabO _ hy.1.2]
  · intro s t k hs ht p hsT htT hps hpt haff h0 h0'
    obtain ⟨σ, hσ, hσc⟩ := id hsT
    have hk : 0 < k :=
      hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hσ]; rfl)))
    choose φ hφU hφ hφg using haff
    obtain ⟨r, hD, hr0, hra⟩ :=
      exists_subtuple C'.isPL C'.continuous_val hk p φ hφ
    set q : Fin k → Q.Space := fun i => φ _ (r i).2
    have hgq : ∀ i, (g (q i)).1 = ∑ l, (r i).1 l • (g (p l)).1 := fun i => hφg _ (r i).2
    have hqs : ∀ i, Q.support (q i).1 = s :=
      fun i => support_eq_of_pos (fun a => (hps a).le) h0 (hr0 i) (hφ _ (r i).2)
    have hqt : ∀ i, P.support (g (q i)).1 = t :=
      fun i => support_eq_of_pos (fun a => (hpt a).le) h0' (hr0 i) (hgq i)
    have hσt : P.label t = some σ := by
      have h1 := C.labelAt_eq (g (q ⟨0, hk⟩))
      rw [over (hφU _ _).1.1, ← hlabO _ (hφU _ _).1.2, ← C'.labelAt_eq] at h1
      simp only [labelAt, hqt] at h1
      exact h1.trans ((congrArg Q.label (hqs _)).trans hσ)
    have hdq : frameDet s hs (fun i => (q i).1) =
        (Matrix.of fun i j => (r i).1 j).det * frameDet s hs (fun i => (p i).1) := by
      simp only [q, hφ]
      exact frameDet_sum_smul s hs _ _
    have hdg : frameDet t ht (fun i => (g (q i)).1) =
        (Matrix.of fun i j => (r i).1 j).det * frameDet t ht (fun i => (g (p i)).1) := by
      simp only [hgq]
      exact frameDet_sum_smul t ht _ _
    have hPaff : IsAffineOnHullInto (fun y => (C.toHomeomorph y).1) fun i => g (q i) := by
      intro w hw
      obtain ⟨x, hx1, hx2⟩ := hra w hw
      have hmem : (∑ i, w i • (r i).1) ∈ stdSimplex ℝ (Fin k) :=
        (convex_stdSimplex ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => (r i).2
      obtain rfl : x = φ _ hmem := Subtype.ext (by
        rw [hx1, hφ]
        simp only [q, hφ]
        exact sum_smul_sum w (fun i => (r i).1) fun l => (p l).1)
      refine ⟨g (φ _ hmem), ?_, ?_⟩
      · rw [hφg _ hmem]
        simp only [hgq]
        exact (sum_smul_sum w (fun i => (r i).1) fun l => (g (p l)).1).symm
      · show (C.toHomeomorph (g (φ _ hmem))).1 = ∑ i, w i • (C.toHomeomorph (g (q i))).1
        simp only [q, over (hφU _ _).1.1]
        exact hx2
    have h1 := C'.pos s σ k hs q hsT hσ hqs hra (hdq ▸ mul_ne_zero hD h0)
    have h2 := C.pos t σ k ht (fun i => g (q i)) htT hσt hqt hPaff (hdg ▸ mul_ne_zero hD h0')
    simp only [q, over (hφU _ _).1.1] at h2
    change 0 < _ * frameDet t ht (fun i => (g (q i)).1) * _ at h2
    rw [hdg] at h2
    rw [hdq] at h1
    rw [hvolO k _ fun w hw => by
      obtain ⟨x, hx1, hx2⟩ := hra w hw
      have hmem : (∑ i, w i • (r i).1) ∈ stdSimplex ℝ (Fin k) :=
        (convex_stdSimplex ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => (r i).2
      obtain rfl : x = φ _ hmem := Subtype.ext (by
        rw [hx1, hφ]
        simp only [q, hφ]
        exact sum_smul_sum w (fun i => (r i).1) fun l => (p l).1)
      exact hx2 ▸ (hφU _ hmem).1.2] at h1
    refine pos_of_two_products hD rfl rfl
      (o' := vol k fun a => (C'.toHomeomorph (q a)).1) (b := 1) ?_ ?_
    · simpa using h1
    · calc (0 : ℝ) < _ := h2
        _ = _ := by ring

/-- Vertices at one place in charts whose sets agree nearby have isomorphic links; on the
simplices on whose cones the change keeps the weight of the vertex it takes rays to rays. -/
theorem exists_link_iso (C : SpaceChart P X lab vol) (C' : SpaceChart Q Y lab' vol') {v w : ℕ}
    (pv : P.Space) (hpv : pv.1 = Pi.single v 1) (qw : Q.Space) (hqw : qw.1 = Pi.single w 1)
    (h : (C.toHomeomorph pv).1 = (C'.toHomeomorph qw).1)
    (hXY : ∀ᶠ r in 𝓝 (C.toHomeomorph pv).1, r ∈ X ↔ r ∈ Y)
    (hag : AgreeAt lab vol lab' vol' (C.toHomeomorph pv).1) :
    ∃ E : Iso (Q.link w) (P.link v), ∀ t : Finset ℕ,
      (∀ (y : Q.Space) (x : P.Space), Q.support y.1 ⊆ insert w t →
        (C.toHomeomorph x).1 = (C'.toHomeomorph y).1 → x.1 v = y.1 w) →
      ∀ z : (Q.link w).Space, (Q.link w).support z.1 ⊆ t → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ (y : Q.Space) (x : P.Space), y.1 = ray w r z.1 →
          (C.toHomeomorph x).1 = (C'.toHomeomorph y).1 →
          x.1 = ray v r (E.toHomeomorph z).1 := by
  obtain ⟨U, g, A, hU, hgw, hcont, hinj, hopen, hA, hlab, hor, hover⟩ :=
    exists_transition C C' pv qw h hXY hag
  obtain ⟨E, e, he0, he1, hfix, -⟩ := exists_iso_link_of_local pv hpv qw hqw hU g hgw hcont hinj
    hopen A hA hlab hor
  refine ⟨E, fun t ht z hz => ⟨e, he0, he1, fun y x hy hx => ?_⟩⟩
  obtain ⟨hyU, hgy⟩ := hfix t (fun y' hy' hs => ht y' (g y') hs (hover y' hy')) z hz e he0 le_rfl
    y hy
  rw [← hgy, show x = g y from C.toHomeomorph.injective (Subtype.ext (hx.trans (hover y hyU).symm))]

/-- Local models pass between vertices at one place. -/
theorem isModelledAt_of_chart {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (C : SpaceChart P X lab vol) (C' : SpaceChart Q Y lab' vol') {v w : ℕ} (pv : P.Space)
    (hpv : pv.1 = Pi.single v 1) (qw : Q.Space) (hqw : qw.1 = Pi.single w 1)
    (h : (C.toHomeomorph pv).1 = (C'.toHomeomorph qw).1)
    (hXY : ∀ᶠ r in 𝓝 (C.toHomeomorph pv).1, r ∈ X ↔ r ∈ Y)
    (hag : AgreeAt lab vol lab' vol' (C.toHomeomorph pv).1) (hQ : IsModelledAt adj Q w) :
    IsModelledAt adj P v := by
  classical
  obtain ⟨x, o, hx, hcx, hmod⟩ := hQ
  obtain ⟨E, -⟩ := exists_link_iso C C' pv hpv qw hqw h hXY hag
  have supp : ∀ {R : StratifiedComplex L c} (r : R.Space) (u : ℕ), r.1 = Pi.single u 1 →
      R.support r.1 = {u} := fun {R} r u hr => by
    ext j
    rw [← ne_zero_iff_mem_support, hr, Finset.mem_singleton]
    rcases eq_or_ne j u with rfl | hj <;> simp [*]
  have hlab : P.label {v} = some x := by
    have e := C.labelAt_eq pv
    obtain ⟨O, hO, hlabO, -⟩ := hag
    rw [← hlabO _ (mem_of_mem_nhds hO), h, ← C'.labelAt_eq] at e
    simp only [labelAt, supp pv v hpv, supp qw w hqw] at e
    rw [e, hx]
  -- the signs of a point stratum agree
  have ho : (x.1 : ℕ) = c → Q.orient {w} = P.orient {v} := fun hc => by
    have key : ∀ {R : StratifiedComplex L c} {Z : Set (ι → ℝ)} {lb : (ι → ℝ) → Option (Σ i, L i)}
        {vl : ∀ k, (Fin k → ι → ℝ) → ℝ} (K : SpaceChart R Z lb vl)
        (r : R.Space) (u : ℕ), r.1 = Pi.single u 1 → R.label {u} = some x →
        0 < ((R.orient {u} : ℤ) : ℝ) * vl 1 fun _ => (K.toHomeomorph r).1 :=
          fun {R Z lb vl} K r u hr hu => by
      have hd : frameDet {u} (Finset.card_singleton u) (fun _ : Fin 1 => r.1) = 1 := by
        simp [frameDet, Matrix.det_unique, hr, Finset.orderEmbOfFin_singleton]
      have := K.pos {u} x 1 (Finset.card_singleton u) (fun _ => r)
        ⟨x, hu, by simp only [Finset.card_singleton]; omega⟩ hu (fun _ => supp r u hr)
        (fun ω hω => ⟨r, by simp [show ω 0 = 1 by simpa using hω.2], by
          simp [show ω 0 = 1 by simpa using hω.2]⟩) (by rw [hd]; exact one_ne_zero)
      rw [hd, mul_one] at this
      exact this
    have a := key C pv v hpv hlab
    have b := key C' qw w hqw hx
    obtain ⟨O, hO, -, hvolO⟩ := hag
    rw [hvolO 1 _ fun ω hω => ?_] at b
    swap
    · simpa [show ω 0 = 1 by simpa using hω.2] using h ▸ mem_of_mem_nhds hO
    rw [h] at a
    rcases Int.units_eq_one_or (Q.orient {w}) with e | e <;>
      rcases Int.units_eq_one_or (P.orient {v}) with e' | e' <;> rw [e, e'] <;>
      simp [e, e'] at a b <;> linarith
  have htrans : ∀ {S}, Equivalent (Q.link w) S → Equivalent (P.link v) S := fun ⟨i⟩ =>
    ⟨E.symm.trans i⟩
  refine ⟨x, o, hlab, hcx, ?_⟩
  rcases hmod with ⟨h1, h2, h3⟩ | ⟨i, y, ε, S, rfl, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨h1, fun hc => (h2 hc).trans (ho hc), htrans h3⟩
  · exact .inr ⟨i, y, ε, S, rfl, h2, fun hc => (h3 hc).trans (ho hc), h4, h5, htrans h6⟩

/-- An equivalence of the link relative to simplices that lie in both complexes at the same
places passes between vertices at one place. -/
theorem equivalentRel_link_of_chart {B : Set (Finset ℕ)} {fR f f' : ℕ → ℕ}
    {R : StratifiedComplex L (c + 1)} (C : SpaceChart P X lab vol) (C' : SpaceChart Q Y lab vol)
    {u : ℕ} (pv : P.Space) (hpv : pv.1 = Pi.single (f u) 1) (qw : Q.Space)
    (hqw : qw.1 = Pi.single (f' u) 1)
    (h : (C.toHomeomorph pv).1 = (C'.toHomeomorph qw).1)
    (hXY : ∀ᶠ r in 𝓝 (C.toHomeomorph pv).1, r ∈ X ↔ r ∈ Y)
    (hB : ∀ s ∈ B, u ∉ s ∧ Set.InjOn f (insert u (s : Set ℕ)) ∧
      Set.InjOn f' (insert u (s : Set ℕ)))
    (hplace : ∀ s ∈ B, ∀ ω : ℕ → ℝ, (∀ j, 0 ≤ ω j) → ∑ j ∈ insert u s, ω j = 1 →
      ∃ x : P.Space, x.1 = markPoint f (insert u s) ω ∧ ∀ y : Q.Space,
        y.1 = markPoint f' (insert u s) ω → (C.toHomeomorph x).1 = (C'.toHomeomorph y).1)
    (hQ : EquivalentRel B (Q.link (f' u), f') (R, fR)) :
    EquivalentRel B (P.link (f u), f) (R, fR) := by
  classical
  obtain ⟨e₀, he₀⟩ := hQ
  obtain ⟨E, hfix⟩ := exists_link_iso C C' pv hpv qw hqw h hXY (.refl _)
  refine ⟨E.symm.trans e₀, fun s hs ω hω hω1 => ?_⟩
  obtain ⟨z, hz, hez⟩ := he₀ s hs ω hω hω1
  obtain ⟨hus, hf, hf'⟩ := hB s hs
  have single : ∀ (m : ℕ → ℕ), Set.InjOn m (insert u (s : Set ℕ)) → ∀ (τ : ℝ) (κ : ℕ → ℝ),
      markPoint m (insert u s) (fun j => if j = u then τ else κ j) =
        τ • Pi.single (m u) 1 + markPoint m s κ := fun m hm τ κ => by
    funext j
    simp only [markPoint, Finset.sum_filter, Finset.sum_insert hus, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, if_true, Pi.single_apply, eq_comm (a := j)]
    congr 1
    · split_ifs <;> simp
    · exact Finset.sum_congr rfl fun i hi => by rw [if_neg (fun h => hus (h ▸ hi) : ¬ i = u)]
  have happ : ∀ (m : ℕ → ℕ) (κ : ℕ → ℝ), Set.InjOn m (insert u (s : Set ℕ)) →
      ∀ i ∈ insert u s, markPoint m (insert u s) κ (m i) = κ i := fun m κ hm i hi => by
    have e : (insert u s).filter (fun j => m j = m i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h => hm (by simpa using h.1) (by simpa using hi) h.2, ?_⟩
      rintro rfl
      exact ⟨hi, rfl⟩
    rw [markPoint, e, Finset.sum_singleton]
  -- points of the cone are at the same places
  have hsupp : ∀ {y : Q.Space}, Q.support y.1 ⊆ insert (f' u) (s.image f') →
      ∃ κ : ℕ → ℝ, (∀ j, 0 ≤ κ j) ∧ ∑ j ∈ insert u s, κ j = 1 ∧
        y.1 = markPoint f' (insert u s) κ := fun {y} hy => by
    refine ⟨fun j => y.1 (f' j), fun j => y.2.1 _, ?_, funext fun j => ?_⟩
    · rw [← Finset.sum_image (f := y.1) (g := f') (by simpa using hf'), Finset.image_insert]
      rw [← Finset.sum_subset hy fun j _ hj => eq_zero_of_support_subset y subset_rfl hj]
      exact sum_eq_one Q y (Finset.filter_subset _ _) subset_rfl
    · by_cases hj : ∃ i ∈ insert u s, f' i = j
      · obtain ⟨i, hi, rfl⟩ := hj
        exact (happ f' (fun j => y.1 (f' j)) hf' i hi).symm
      · rw [eq_zero_of_support_subset y hy fun h => hj (Finset.mem_image.1
          (Finset.image_insert f' u s ▸ h)), markPoint]
        rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi)
          fun h => hj ⟨i, h.1, h.2⟩]
  have hzs : (Q.link (f' u)).support z.1 ⊆ s.image f' := fun j hj => by
    rw [← ne_zero_iff_mem_support, hz] at hj
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
  obtain ⟨r, hr0, hr1, hray⟩ := hfix (s.image f') (fun y x hy hxy => by
    obtain ⟨κ, hκ, hκ1, hyκ⟩ := hsupp hy
    obtain ⟨x', hx', hplc⟩ := hplace s hs κ hκ hκ1
    obtain rfl : x = x' :=
      C.toHomeomorph.injective (Subtype.ext (hxy.trans (hplc y hyκ).symm))
    rw [hx', hyκ, happ f κ hf _ (Finset.mem_insert_self u s),
      happ f' κ hf' _ (Finset.mem_insert_self u s)]) z hzs
  let κ : ℕ → ℝ := fun j => if j = u then 1 - r else r * ω j
  have hmark : ∀ m, Set.InjOn m (insert u (s : Set ℕ)) →
      markPoint m (insert u s) κ = ray (m u) r (markPoint m s ω) := fun m hm => by
    rw [single m hm, ray]
    congr 1
    funext j
    simp [markPoint, Finset.mul_sum]
  have hκ1 : ∑ j ∈ insert u s, κ j = 1 := by
    have hsum : ∑ j ∈ s, κ j = r := by
      rw [Finset.sum_congr rfl fun j hj => show κ j = r * ω j from if_neg fun h => hus (by
        rwa [← h]), ← Finset.mul_sum, hω1, mul_one]
    rw [Finset.sum_insert hus, hsum]
    simp [κ]
  obtain ⟨x, hx, hplc⟩ := hplace s hs κ (fun j => by
    simp only [κ]
    split_ifs
    exacts [by linarith, mul_nonneg hr0.le (hω j)]) hκ1
  obtain ⟨y, hy⟩ : ∃ y : Q.Space, y.1 = ray (f' u) r z.1 :=
    ⟨⟨_, ray_mem_points z hr0.le hr1.le⟩, rfl⟩
  have hxE := hray y x hy (hplc y (by rw [hy, hz, hmark f' hf']))
  rw [hx, hmark f hf] at hxE
  refine ⟨E.toHomeomorph z, ?_, ?_⟩
  · funext j
    have e := congrFun hxE j
    rcases eq_or_ne j (f u) with rfl | hj
    · rw [apply_eq_zero_of_link (E.toHomeomorph z), markPoint]
      refine (Finset.sum_eq_zero fun i hi => ?_).symm
      obtain ⟨his, hiu⟩ := Finset.mem_filter.1 hi
      obtain rfl : i = u :=
        hf (Set.mem_insert_of_mem u (Finset.mem_coe.2 his)) (Set.mem_insert u _) hiu
      exact absurd his hus
    · rw [ray_of_ne hj, ray_of_ne hj] at e
      exact (mul_left_cancel₀ hr0.ne' e).symm
  · show (e₀.toHomeomorph (E.toHomeomorph.symm (E.toHomeomorph z))).1 = _
    rw [Homeomorph.symm_apply_apply]
    exact hez

end DefectTQFT.StratifiedComplex.SpaceChart

end
