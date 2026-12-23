/-
Sides of a stratum read from signs.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets

/-!
# Sides of a stratum read from signs

When a simplex `r` is top in its stratum and `r` with one more vertex `d` is top in a stratum
of index one more, the two orientations and the position of `d` give a sign: on which side of `r`
the larger simplex lies.  An isomorphism of complexes keeps this sign.

## Main results

* `FieldTheoryResults.RTDefect.sideSign`: the sign.
* `FieldTheoryResults.RTDefect.sideSign_eq_of_linearChart`: a linear chart keeps it.
* `FieldTheoryResults.RTDefect.exists_sideSign_of_iso`: an isomorphism keeps it.
* `FieldTheoryResults.RTDefect.sideSign_link`: passing to the link of a vertex reverses it.
-/

open Finset

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

open DefectTQFT DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {R P Q : StratifiedComplex L c}
  {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space}

/-- The side of the simplex `r` on which the simplex `r` with the vertex `d` lies, for the
orientations of their strata. -/
def sideSign (K : StratifiedComplex L c) (r : Finset ℕ) (d : ℕ) : ℤˣ :=
  K.orient r * K.cofaceSign r d

/-- The sign written out. -/
theorem sideSign_eq (K : StratifiedComplex L c) (r : Finset ℕ) (d : ℕ) :
    sideSign K r d = K.orient r * (K.orient (insert d r) * shuffleSign r {d}) := by
  rw [sideSign, cofaceSign_eq]

/-- The simplex into which a simplex top in its stratum goes has the same dimension. -/
theorem card_imageSimplex_of_top (H : IsLinearChart R P g h) {r : Finset ℕ} {x : Σ i, L i}
    (hr : R.label r = some x) (hrc : r.card + c = x.1 + 1) :
    (imageSimplex P g r).card = r.card := by
  have h1 := H.card_le_imageSimplex (mem_faces.2 (by rw [hr]; rfl) : r ∈ R.faces)
  have h2 := P.card_le (H.label_imageSimplex hr)
  omega

/-- The vertices of a simplex go into that of any simplex containing it. -/
theorem imageSimplex_mono (P : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) {r r' : Finset ℕ}
    (h : r ⊆ r') : imageSimplex P g r ⊆ imageSimplex P g r' :=
  biUnion_subset_biUnion_of_subset_left _ h

section

variable (H : IsLinearChart R P g h) {r : Finset ℕ} {d b : ℕ} {x z : Σ i, L i}
  (hr : R.label r = some x) (hrc : r.card + c = x.1 + 1)
  (hdr : d ∉ r) (hz : R.label (insert d r) = some z) (hzc : r.card + 1 + c = z.1 + 1)
  (hb : b ∉ imageSimplex P g r)
  (hT : imageSimplex P g (insert d r) = insert b (imageSimplex P g r))

include H hr hrc hdr hz hzc hb hT in
/-- A linear chart keeps the sign of the side. -/
theorem sideSign_eq_of_linearChart :
    sideSign P (imageSimplex P g r) b = sideSign R r d := by
  classical
  set r' := imageSimplex P g r with hr'
  have hrF : r ∈ R.faces := mem_faces.2 (by rw [hr]; rfl)
  have hra : insert d r ∈ R.faces := mem_faces.2 (by rw [hz]; rfl)
  have hcr : r'.card = r.card := card_imageSimplex_of_top H hr hrc
  have hlr : P.label r' = some x := H.label_imageSimplex hr
  have hlT : P.label (insert b r') = some z := hT ▸ H.label_imageSimplex hz
  have hcT : (insert b r').card = r.card + 1 := by rw [card_insert_of_notMem hb, hcr]
  have hg : ∀ j, ∀ l ∉ r', g (r.orderEmbOfFin rfl j) l = 0 := fun j l hl =>
    H.apply_eq_zero hrF (orderEmbOfFin_mem r rfl j) hl
  have hgd : ∀ l ∉ insert b r', g d l = 0 := fun l hl =>
    H.apply_eq_zero hra (mem_insert_self d r) (hT ▸ hl)
  set Dr := frameDet r' hcr fun j => g (r.orderEmbOfFin rfl j)
  have hne : sideDet g r (insert b r') hcT (g d) ≠ 0 :=
    H.sideDet_coface_ne_zero hrF hdr hra hcT hT.le
  have hmul : sideDet g r (insert b r') hcT (g d) =
      g d b * (((shuffleSign r' {b} : ℤ) : ℝ) * Dr) := by
    rw [sideDet_eq_mul hb hcT hg hgd, sideDet_single hcr hb hcT hg]
  have hpos : 0 < g d b := by
    refine (((⟨_, H.mem_points (mem_vertices_of_mem hra (mem_insert_self d r))⟩ : P.Space).2.1 b)
      ).lt_of_ne' fun (h0 : g d b = 0) => hne ?_
    rw [hmul, h0, zero_mul]
  have hDr : Dr ≠ 0 := fun h0 => hne (by rw [hmul, h0, mul_zero, mul_zero])
  have hkr := H.orient_pos r r' r.card rfl hcr ⟨x, hr, hrc⟩ ⟨x, hlr, by omega⟩ hg hDr
  have hs : (insert d r).card = r.card + 1 := card_insert_of_notMem hdr
  have hnd : (r.sort (· ≤ ·) ++ [d]).Nodup := by
    simp [List.nodup_append, sort_nodup, hdr]
  have hls : (r.sort (· ≤ ·) ++ [d]).toFinset = insert d r := by ext; simp
  set T := insert b r' with hTdef
  have hdet := det_listing hs hnd hls fun (i : Fin (r.card + 1)) v => g v (T.orderEmbOfFin hcT i)
  have e1 : (Matrix.of fun i j : Fin (r.card + 1) =>
      g ((r.sort (· ≤ ·) ++ [d]).getD j 0) (T.orderEmbOfFin hcT i)).det =
      sideDet g r T hcT (g d) := by
    rw [sideDet, frameDet, ← Matrix.det_transpose]
    congr 1
    ext i j
    refine i.lastCases ?_ fun i => ?_
    · simp [length_sort]
    · simp [length_sort, orderEmbOfFin_apply]
  have e2 : (Matrix.of fun i j : Fin (r.card + 1) =>
      g ((insert d r).orderEmbOfFin hs j) (T.orderEmbOfFin hcT i)).det =
      frameDet T hcT fun j => g ((insert d r).orderEmbOfFin hs j) := by
    rw [frameDet, ← Matrix.det_transpose]
    rfl
  rw [e1, e2] at hdet
  have hne' : frameDet T hcT (fun j => g ((insert d r).orderEmbOfFin hs j)) ≠ 0 := fun h0 =>
    hne (by rw [hdet, h0, mul_zero])
  have hkT := H.orient_pos _ T _ hs hcT ⟨z, hz, by omega⟩ ⟨z, hlT, by omega⟩
    (fun j l hl => H.apply_eq_zero hra (orderEmbOfFin_mem _ hs j) (hT ▸ hl)) hne'
  rw [hmul] at hdet
  set DT := frameDet T hcT fun j => g ((insert d r).orderEmbOfFin hs j)
  rw [sideSign_eq, sideSign, cofaceSign, natSign, hls]
  set ι : ℤˣ := (-1) ^ inversions (r.sort (· ≤ ·) ++ [d])
  have hprod := mul_pos hkr hkT
  have hreal : 0 < (((P.orient r' * (P.orient T * shuffleSign r' {b}) *
      (R.orient r * (R.orient (insert d r) * ι)) : ℤˣ) : ℤ) : ℝ) := by
    have hι : ((ι : ℤ) : ℝ) * ((ι : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    have hDT : DT = ((ι : ℤ) : ℝ) * (g d b * (((shuffleSign r' {b} : ℤ) : ℝ) * Dr)) := by
      rw [hdet, ← mul_assoc, hι, one_mul]
    rw [hDT] at hprod
    push_cast
    refine (mul_pos_iff_of_pos_right (mul_pos hpos (mul_self_pos.2 hDr))).1
      (lt_of_lt_of_eq hprod ?_)
    ring
  rcases Int.units_eq_one_or (P.orient r' * (P.orient T * shuffleSign r' {b}) *
      (R.orient r * (R.orient (insert d r) * ι))) with e | e
  · rwa [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at e
  · rw [e] at hreal
    norm_num at hreal

end

/-- Over a simplex top in its stratum a coface in a stratum of index one more is met by one of
the simplices over it in a linear chart. -/
theorem exists_vertex_over (H : IsLinearChart R P g h) {r : Finset ℕ} {b : ℕ} {x z : Σ i, L i}
    (hr : R.label r = some x) (hrc : r.card + c = x.1 + 1) (hb : b ∉ imageSimplex P g r)
    (hz : P.label (insert b (imageSimplex P g r)) = some z) (hzc : r.card + 1 + c = z.1 + 1) :
    ∃ d, d ∉ r ∧ R.label (insert d r) = some z ∧
      imageSimplex P g (insert d r) = insert b (imageSimplex P g r) := by
  classical
  set f := imageSimplex P g r
  have hrf : r ∈ R.faces := mem_faces.2 (by rw [hr]; rfl)
  have hTf : insert b f ∈ P.faces := mem_faces.2 (by rw [hz]; rfl)
  have hfc : f.card = r.card := card_imageSimplex_of_top H hr hrc
  obtain ⟨z₀, hz₀⟩ := exists_support_eq hrf
  have hp : P.support (h z₀).1 = f := by rw [H.support_apply, hz₀]
  have hp0 : ∀ l ∉ f, (h z₀).1 l = 0 := fun l hl =>
    eq_zero_of_support_subset _ hp.le hl
  have hppos : ∀ l ∈ f, 0 < (h z₀).1 l := fun l hl =>
    ((h z₀).2.1 l).lt_of_ne' ((P.ne_zero_iff_mem_support _ l).2 (hp ▸ hl))
  let U : Set P.Space := {q | ∀ i ∈ r, (h.symm q).1 i ≠ 0}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (((continuous_apply i).comp
      continuous_subtype_val).comp h.symm.continuous) continuous_const
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  let γ : ℝ → ℕ → ℝ := fun τ => (1 - τ) • (h z₀).1 + τ • (Pi.single b 1 : ℕ → ℝ)
  have hγ : Continuous γ := by fun_prop
  have h0O : (0 : ℝ) ∈ γ ⁻¹' O := by
    have : (h z₀).1 ∈ O := (Set.ext_iff.1 hOU (h z₀)).2 fun i hi => by
      rw [h.symm_apply_apply]
      exact (R.ne_zero_iff_mem_support z₀ i).2 (hz₀ ▸ hi)
    simpa [γ] using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hγ) 0 h0O
  set τ := min (ε / 2) (1 / 2)
  have hτ0 : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτ1 : τ ≤ 1 / 2 := min_le_right _ _
  have hτO : γ τ ∈ O := hball (show τ ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ0]
    linarith [min_le_left (ε / 2) (1 / 2)])
  have hpos : ∀ l ∈ insert b f, 0 < γ τ l := fun l hl => by
    rcases eq_or_ne l b with rfl | hne
    · simpa [γ, hp0 l hb] using hτ0
    · have := hppos l ((mem_insert.1 hl).resolve_left hne)
      simpa [γ, hne] using mul_pos (by linarith : (0 : ℝ) < 1 - τ) this
  have hout : ∀ l ∉ insert b f, γ τ l = 0 := fun l hl => by
    rw [mem_insert, not_or] at hl
    simp [γ, hl.1, hp0 l hl.2]
  have hq : γ τ ∈ P.points := by
    refine mem_points_of_mem_faces hTf (fun l => ?_) hout ?_
    · by_cases hl : l ∈ insert b f
      exacts [(hpos l hl).le, (hout l hl).ge]
    · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        sum_eq_one P (h z₀) (subset_vertexFinset hTf) (hp.le.trans (subset_insert _ _))]
      simp
  set w := h.symm ⟨γ τ, hq⟩ with hw
  have hrs : r ⊆ R.support w.1 := fun i hi => (R.ne_zero_iff_mem_support w i).1
    ((Set.ext_iff.1 hOU ⟨γ τ, hq⟩).1 hτO i hi)
  have hVs : imageSimplex P g (R.support w.1) = insert b f := by
    rw [← H.support_apply, hw, h.apply_symm_apply]
    refine subset_antisymm (fun l hl => by_contra fun hl' => (mem_support.1 hl).2 (hout l hl'))
      fun l hl => mem_support.2 ⟨subset_vertexFinset hTf hl, (hpos l hl).ne'⟩
  have hls : R.label (R.support w.1) = some z := by
    have e := H.labelAt_eq w
    rwa [labelAt, labelAt, H.support_apply, hVs, hz, eq_comm] at e
  have hcs : (R.support w.1).card ≤ r.card + 1 := by
    have := H.card_le_imageSimplex w.2.2.2.1
    rwa [hVs, card_insert_of_notMem hb, hfc] at this
  obtain ⟨d, hd, hdr⟩ : ∃ d ∈ R.support w.1, d ∉ r := by
    by_contra hsub
    push Not at hsub
    rw [subset_antisymm hsub hrs, hr, Option.some_inj] at hls
    subst hls
    omega
  have hsa : R.support w.1 = insert d r := (eq_of_subset_of_card_le (insert_subset hd hrs)
    (by rw [card_insert_of_notMem hdr]; omega)).symm
  exact ⟨d, hdr, hsa ▸ hls, hsa ▸ hVs⟩

/-- An isomorphism carries every simplex top in its stratum onto one with the same cofaces in
strata of index one more, on the same sides. -/
theorem exists_sideSign_of_iso (e : Iso P Q) {r : Finset ℕ} {b : ℕ} {x z : Σ i, L i}
    (hr : P.label r = some x) (hrc : r.card + c = x.1 + 1) (hb : b ∉ r)
    (hz : P.label (insert b r) = some z) (hzc : r.card + 1 + c = z.1 + 1) :
    ∃ (r' : Finset ℕ) (b' : ℕ) (a : P.Space),
      Q.label r' = some x ∧ r'.card = r.card ∧ b' ∉ r' ∧ Q.label (insert b' r') = some z ∧
      P.support a.1 = insert b r ∧ Q.support (e.toHomeomorph a).1 = insert b' r' ∧
      sideSign Q r' b' = sideSign P r b := by
  classical
  obtain ⟨R, g, g', C, HP, HQ⟩ := e.exists_linearCharts
  obtain ⟨ρ, hρ, hρc, hρf⟩ := HP.exists_imageSimplex_eq hr
  obtain ⟨d, hd, hdl, hdT⟩ :=
    exists_vertex_over HP hρ (by omega) (hρf ▸ hb) (z := z) (hρf ▸ hz) (by omega)
  have hdc : (insert d ρ).card = ρ.card + 1 := card_insert_of_notMem hd
  have h1 := card_imageSimplex_of_top HQ hρ (by omega)
  have h2 := card_imageSimplex_of_top HQ hdl (by omega)
  obtain ⟨b', hb', hTb'⟩ : ∃ b', b' ∉ imageSimplex Q g' ρ ∧
      imageSimplex Q g' (insert d ρ) = insert b' (imageSimplex Q g' ρ) := by
    obtain ⟨b', hb'⟩ := card_eq_one.1 (show
      (imageSimplex Q g' (insert d ρ) \ imageSimplex Q g' ρ).card = 1 by
        rw [card_sdiff_of_subset (imageSimplex_mono Q g' (subset_insert d ρ))]; omega)
    refine ⟨b', (mem_sdiff.1 (hb' ▸ mem_singleton_self b')).2, ?_⟩
    rw [insert_eq b', ← hb', sdiff_union_of_subset (imageSimplex_mono Q g' (subset_insert d ρ))]
  obtain ⟨a, ha⟩ := exists_support_eq (P := R) (s := insert d ρ) (mem_faces.2 (by rw [hdl]; rfl))
  refine ⟨imageSimplex Q g' ρ, b', C a, HQ.label_imageSimplex hρ, h1.trans hρc, hb',
    hTb' ▸ HQ.label_imageSimplex hdl, ?_, ?_, ?_⟩
  · rw [HP.support_apply, ha, hdT, hρf]
  · rw [← hTb', ← ha, ← HQ.support_apply]
    rfl
  · rw [sideSign_eq_of_linearChart HQ hρ (by omega) hd hdl (by omega) hb' hTb',
      ← sideSign_eq_of_linearChart HP hρ (by omega) hd hdl (by omega) (hρf ▸ hb) hdT, hρf]

/-- The side in the link of a vertex of `r` is the opposite of that in the complex. -/
theorem sideSign_link {v : ℕ} {r : Finset ℕ} {d : ℕ} {x z : Σ i, L i}
    (hr : P.label r = some x) (hrc : r.card + c = x.1 + 1) (hd : d ∉ r)
    (hz : P.label (insert d r) = some z) (hzc : r.card + 1 + c = z.1 + 1) (hv : v ∈ r)
    (hne : (r.erase v).Nonempty) :
    sideSign (P.link v) (r.erase v) d = -sideSign P r d := by
  classical
  have hdv : d ≠ v := fun h => hd (h ▸ hv)
  have hlab : ∀ w : Finset ℕ, w.Nonempty → v ∉ w →
      (P.link v).label w = P.label (insert v w) := fun w hw hvw =>
    if_neg (not_or.2 ⟨hvw, hw.ne_empty⟩)
  have hvd : v ∉ insert d (r.erase v) := by simp [hdv.symm]
  have hi : insert v (insert d (r.erase v)) = insert d r := by
    rw [Finset.insert_comm, insert_erase hv]
  have hc1 : (r.erase v).card + 1 = r.card := card_erase_add_one hv
  have hor : ∀ w : Finset ℕ, w.Nonempty → v ∉ w → ∀ y, P.label (insert v w) = some y →
      w.card + (c + 1) = y.1 + 1 →
      (P.link v).orient w = P.orient (insert v w) * shuffleSign w {v} := fun w hw hvw y hy hyc =>
    if_pos ⟨y, (if_neg (not_or.2 ⟨hvw, hw.ne_empty⟩)).trans hy, hyc⟩
  rw [sideSign_eq, sideSign_eq, hor _ hne (notMem_erase v r) x (by rwa [insert_erase hv]) (by omega),
    hor _ (insert_nonempty _ _) hvd z (by rwa [hi]) (by
      rw [card_insert_of_notMem fun h => hd (erase_subset _ _ h)]; omega), insert_erase hv, hi,
    shuffleSign_insert_left (fun h => hd (erase_subset _ _ h))]
  have e : shuffleSign r {d} = shuffleSign (r.erase v) {d} * shuffleSign {v} {d} := by
    conv_lhs => rw [← insert_erase hv]
    exact shuffleSign_insert_left (notMem_erase v r)
  rw [e, shuffleSign_singleton_swap hdv]
  generalize P.orient r = a, P.orient (insert d r) = a', shuffleSign (r.erase v) {v} = a₁,
    shuffleSign (r.erase v) {d} = a₂, shuffleSign {v} {d} = a₃
  rcases Int.units_eq_one_or a₁ with rfl | rfl <;> simp [mul_comm, mul_left_comm]

end FieldTheoryResults.RTDefect
