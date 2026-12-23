/-
Engulfing along homotopies, and engulfing of arcs.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.ChartMoves
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Compressible
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.PLCube
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Thin

/-!
# Engulfing along homotopies

Suppose that moves in charts lead back to engulfed sets.  Then a compact set is engulfed if it can
be deformed into an engulfed open set.  An arc with ends in an engulfed set can be deformed into the
image of the engulfing set, so it is engulfed together with the set.

## Main results

* `KirbySiebenmann.IsEngulfed.of_homotopy`: engulfing along a homotopy.
* `KirbySiebenmann.IsEngulfed.union_range`: engulfing of an arc.
* `KirbySiebenmann.IsEngulfed.union_segment`, `KirbySiebenmann.IsEngulfed.union_segments`: engulfing
  of segments in a chart.
-/

open Set Topology PLBlob PLTopology unitInterval

namespace KirbySiebenmann

/-- A segment in a chart has dimension one. -/
theorem PLCube.isThin_segment {n : ℕ} {W : Manifold n} {O : Set W} (c : PLCube W O)
    {a u : Fin n → ℝ} {l : ℝ} (h : ∀ r ∈ Icc 0 l, a + r • u ∈ Metric.ball 0 1) :
    IsThin 1 (Subtype.val '' ((fun r : ℝ => c.toChart.symm (a + r • u)) '' Icc 0 l)) := by
  have hpl : IsPLOn (fun r : ℝ => a + r • u) (Icc 0 l) :=
    (isPLOn_const a _).add (isPLOn_of_isLinearMap (LinearMap.toSpanSingleton ℝ _ u).isLinear _)
  rw [image_image]
  refine IsThin.image ⟨{⊤}, fun _ _ => (Submodule.finrank_le _).trans (Module.finrank_self ℝ).le,
    by simp⟩ ?_
  exact (c.isPLOn_symm (isCompact_Icc.image_of_continuousOn hpl.1) (image_subset_iff.2 h)).comp hpl
    (mapsTo_image _ _)

namespace IsEngulfed

variable {n : ℕ} {W : Manifold (n + 1)} {O U R : Set W}

/-- A set is engulfed if it can be deformed into an open set that is, and if moves in charts lead
back to the set. -/
theorem of_homotopy (hO : IsOpen O) (hrim : Disjoint O W.rim) {V X X₁ : Set W} (hX : IsCompact X)
    (hX₁ : IsClosed X₁) (hmoves : HasMoves (PLCube.toChart (O := O)) {x | x.1 ∉ Subtype.val '' X₁}
      (plEmbeddings W (Subtype.val '' X) {x | x.1 ∉ Subtype.val '' X₁})
      {f | IsEngulfed O U (range f)})
    (hV : IsOpen V) (hVU : IsEngulfed O U V) (F : C(I × X, W)) (hF₀ : ∀ x, F (0, x) = x)
    (hF₁ : ∀ x, F (1, x) ∈ V) (hin : ∀ t, ∀ x : X, x.1 ∈ X₁ → F (t, x) ∈ O)
    (hout : ∀ t, ∀ x : X, x.1 ∉ X₁ → F (t, x) = x) : IsEngulfed O U X := by
  have hXW : Subtype.val '' X ⊆ W.carrier := Subtype.coe_image_subset _ _
  have : CompactSpace (Subtype.val '' X) :=
    isCompact_iff_compactSpace.1 (hX.image continuous_subtype_val)
  let f₀ : C(Subtype.val '' X, W) := ⟨inclusion hXW, continuous_inclusion hXW⟩
  have hf (x) : f₀ x ∈ X := Subtype.val_injective.mem_set_image.1 x.2
  have hf₀ : range f₀ = X :=
    (range_inclusion hXW).trans (ext fun x => Subtype.val_injective.mem_set_image)
  have hf₁ (x) : x.1 ∈ Subtype.val '' X₁ ↔ f₀ x ∈ X₁ :=
    Subtype.val_injective.mem_set_image (a := f₀ x)
  let F' : f₀.HomotopyRel ⟨fun x => F (1, ⟨f₀ x, hf x⟩), by fun_prop⟩
      {x | x.1 ∉ Subtype.val '' X₁} :=
    { toFun := fun p => F (p.1, ⟨f₀ p.2, hf p.2⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => hF₀ _
      map_one_left := fun x => rfl
      prop' := fun t x hx => hout t _ ((hf₁ x).not.1 hx) }
  rw [← hf₀]
  refine hmoves.mem_of_homotopyRel (fun c => c.target_eq) F' (fun x hx t => ?_)
    ⟨isPL_inclusion hXW, inclusion_injective hXW, fun x _ => rfl⟩ ?_
  · have : closure {x | x.1 ∉ Subtype.val '' X₁}ᶜ ⊆ f₀ ⁻¹' X₁ := closure_minimal
      (fun x hx => (hf₁ x).1 (not_not.1 hx)) (hX₁.preimage f₀.continuous)
    exact exists_plCube hO hrim (hin t ⟨f₀ x, hf x⟩ (this hx))
  · obtain ⟨h, hh, hC⟩ := hVU
    filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hV fun x _ => hF₁ _] with g hg _
    exact ⟨h, (range_subset_iff.2 fun x => hg (mem_univ x)).trans hh, hC⟩

/-- An arc with ends in an engulfed set is engulfed together with the set. -/
theorem union_range (hO : IsOpen O) (hrim : Disjoint O W.rim) (hU : IsOpen U)
    (hOU : IsPathCompressible O U) (hR : IsCompact R) (hRU : IsEngulfed O U R) {α : C(I, W)}
    (hα : Function.Injective α) (hαO : ∀ t, α t ∈ O) (hαR : ∀ t, α t ∈ R ↔ t = 0 ∨ t = 1)
    (hmoves : HasMoves (PLCube.toChart (O := O)) {x | x.1 ∉ Subtype.val '' range α}
      (plEmbeddings W (Subtype.val '' (R ∪ range α)) {x | x.1 ∉ Subtype.val '' range α})
      {f | IsEngulfed O U (range f)}) :
    IsEngulfed O U (R ∪ range α) := by
  obtain ⟨h, hRh, C, hCO, hC, hhC⟩ := hRU
  have hhO {x : W} : h x ∈ O ↔ x ∈ O := by
    by_cases hx : x ∈ C
    · refine iff_of_true (by_contra fun hx' => ?_) (hCO hx)
      have := h.injective (hhC _ fun h' => hx' (hCO h'))
      exact hx' (this.symm ▸ hCO hx)
    · rw [hhC x hx]
  have hO' {x : W} (hx : x ∈ O) : h.symm x ∈ O := hhO.1 (by rwa [PLHomeo.apply_symm_apply])
  have hRU : ∀ x ∈ R, h.symm x ∈ U := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hRh hx
    rwa [PLHomeo.symm_apply_apply]
  -- the arc can be deformed into the image of `U`
  obtain ⟨γ, ⟨H⟩, hγ⟩ := hOU ⟨h.symm (α 0), hO' (hαO 0)⟩ ⟨h.symm (α 1), hO' (hαO 1)⟩
    ⟨⟨fun t => ⟨h.symm (α t), hO' (hαO t)⟩, by fun_prop⟩, rfl, rfl⟩ (hRU _ ((hαR 0).2 (.inl rfl)))
    (hRU _ ((hαR 1).2 (.inr rfl)))
  -- the union is a quotient of the set and an interval
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  let q : C(I × R ⊕ I × I, I × (R ∪ range α : Set W)) := ⟨Sum.elim
    (fun p => (p.1, ⟨p.2, .inl p.2.2⟩)) fun p => (p.1, ⟨α p.2, .inr ⟨_, rfl⟩⟩), by fun_prop⟩
  have hq : IsQuotientMap q := by
    refine q.continuous.isClosedMap.isQuotientMap q.continuous ?_
    rintro ⟨t, x, hx | ⟨s, rfl⟩⟩
    exacts [⟨.inl (t, ⟨x, hx⟩), rfl⟩, ⟨.inr (t, s), rfl⟩]
  let G : C(I × R ⊕ I × I, W) := ⟨Sum.elim (fun p => p.2) fun p => h (H p), by fun_prop⟩
  have hGR (t s : I) (hs : α s ∈ R) : G (.inr (t, s)) = α s := by
    have : h (H (t, s)) = α s := by
      obtain rfl | rfl := (hαR s).1 hs <;> simp
    exact this
  have hG : Function.FactorsThrough G q := by
    have hv {x y : W} {hx : x ∈ R ∪ range α} {hy : y ∈ R ∪ range α} {t t' : I}
        (h : ((t, ⟨x, hx⟩) : I × (R ∪ range α : Set W)) = (t', ⟨y, hy⟩)) : t = t' ∧ x = y := by
      simpa using h
    rintro (⟨t, r⟩ | ⟨t, s⟩) (⟨t', r'⟩ | ⟨t', s'⟩) h
    · exact (hv h).2
    · have h' := (hv h).2
      exact h'.trans (hGR t' s' (h' ▸ r.2)).symm
    · have h' := (hv h).2
      exact (hGR t s (h' ▸ r'.2)).trans h'
    · obtain ⟨h1, h2⟩ := hv h
      obtain rfl : t = t' := h1
      obtain rfl : s = s' := hα h2
      rfl
  let F := hq.lift G hG
  have hF (z) : F (q z) = G z := ContinuousMap.congr_fun (hq.lift_comp G hG) z
  have hFR (t : I) {x : W} (hx : x ∈ R) : F (t, ⟨x, .inl hx⟩) = x := hF (.inl (t, ⟨x, hx⟩))
  have hFα (t s : I) : F (t, ⟨α s, .inr ⟨s, rfl⟩⟩) = h (H (t, s)) := hF (.inr (t, s))
  refine of_homotopy hO hrim (hR.union (isCompact_range α.continuous))
    (isCompact_range α.continuous).isClosed hmoves (h.toHomeomorph.isOpenMap U hU)
    ⟨h, subset_rfl, C, hCO, hC, hhC⟩ F ?_ ?_ ?_ ?_
  · rintro ⟨x, hx | ⟨s, rfl⟩⟩
    · exact hFR 0 hx
    · rw [hFα]
      simp
  · rintro ⟨x, hx | ⟨s, rfl⟩⟩
    · exact (hFR 1 hx).symm ▸ hRh hx
    · refine ⟨_, hγ s, ?_⟩
      rw [hFα, H.apply_one]
      rfl
  · rintro t ⟨_, hx⟩ ⟨s, rfl⟩
    rw [hFα, hhO]
    exact (H (t, s)).2
  · rintro t ⟨x, hx⟩ hx'
    exact hFR t (hx.resolve_right hx')

/-- A segment in a chart with ends in an engulfed set is engulfed together with the set. -/
theorem union_segment (hO : IsOpen O) (hrim : Disjoint O W.rim) (hU : IsOpen U)
    (hOU : IsPathCompressible O U) (hmoves : ∀ P, IsCompact P → IsThin 2 P → ∀ A : Set P,
      IsThin 1 (Subtype.val '' Aᶜ) → HasMoves (PLCube.toChart (O := O)) A (plEmbeddings W P A)
        {f | IsEngulfed O U (range f)})
    (hR : IsCompact R) (hR2 : IsThin 2 (Subtype.val '' R)) (hRU : IsEngulfed O U R)
    (c : PLCube W O) {a u : Fin (n + 1) → ℝ} {l : ℝ} (hl : 0 < l)
    (hau : ∀ r ∈ Icc 0 l, a + r • u ∈ Metric.ball 0 1) (h0 : c.toChart.symm a ∈ R)
    (h1 : c.toChart.symm (a + l • u) ∈ R) (hR' : ∀ r ∈ Ioo 0 l, c.toChart.symm (a + r • u) ∉ R) :
    IsEngulfed O U (R ∪ (fun r : ℝ => c.toChart.symm (a + r • u)) '' Icc 0 l) := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hR' (l / 2) ⟨by linarith, by linarith⟩ (by simpa using h0)
  let i := (iccHomeoI 0 l hl).symm
  have hi0 : (i 0 : ℝ) = 0 := by simp [i]
  have hi1 : (i 1 : ℝ) = l := by simp [i]
  let α : C(I, W) := ⟨fun t => c.toChart.symm (a + (i t : ℝ) • u),
    c.toChart.continuousOn_symm.comp_continuous (by fun_prop) fun t => hau _ (i t).2⟩
  have hr : range α = (fun r : ℝ => c.toChart.symm (a + r • u)) '' Icc 0 l := by
    rw [image_eq_range]
    exact i.surjective.range_comp fun r : Icc 0 l => c.toChart.symm (a + (r : ℝ) • u)
  have hthin : IsThin 1 (Subtype.val '' range α) := hr ▸ c.isThin_segment hau
  rw [← hr]
  refine union_range hO hrim hU hOU hR hRU (fun s t h => i.injective (Subtype.ext ?_))
    (fun t => c.source_subset (c.toChart.map_target (hau _ (i t).2))) (fun t => ⟨fun ht => ?_, ?_⟩)
    (hmoves _ ?_ ?_ _ ?_)
  · exact smul_left_injective ℝ hu
      (add_left_cancel (c.toChart.symm.injOn (hau _ (i s).2) (hau _ (i t).2) h))
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (i t).2 with h | h | h
    exacts [.inl (i.injective (Subtype.ext (h.trans hi0.symm))),
      .inr (i.injective (Subtype.ext (h.trans hi1.symm))), (hR' _ h ht).elim]
  · rintro (rfl | rfl)
    · simpa [α, hi0] using h0
    · simpa [α, hi1] using h1
  · exact (hR.union (isCompact_range α.continuous)).image continuous_subtype_val
  · rw [image_union]
    exact hR2.union (hthin.mono_dim one_le_two)
  · refine hthin.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact not_not.1 hx

/-- Finitely many parallel segments in a chart, of which only the ends lie in an engulfed set and
which do not overlap, are engulfed together with the set.  A segment `{a + r • u | 0 ≤ r ≤ l}` is
given by `(a, l)`. -/
theorem union_segments (hO : IsOpen O) (hrim : Disjoint O W.rim) (hU : IsOpen U)
    (hOU : IsPathCompressible O U) (hmoves : ∀ P, IsCompact P → IsThin 2 P → ∀ A : Set P,
      IsThin 1 (Subtype.val '' Aᶜ) → HasMoves (PLCube.toChart (O := O)) A (plEmbeddings W P A)
        {f | IsEngulfed O U (range f)})
    (hR : IsCompact R) (hR2 : IsThin 2 (Subtype.val '' R)) (hRU : IsEngulfed O U R)
    (c : PLCube W O) {Γ : Set ((Fin (n + 1) → ℝ) × ℝ)} {u : Fin (n + 1) → ℝ} (hfin : Γ.Finite)
    (hΓ : ∀ γ ∈ Γ, 0 < γ.2 ∧ (∀ r ∈ Icc 0 γ.2, γ.1 + r • u ∈ Metric.ball 0 1) ∧
      c.toChart.symm γ.1 ∈ R ∧ c.toChart.symm (γ.1 + γ.2 • u) ∈ R ∧
        ∀ r ∈ Ioo 0 γ.2, c.toChart.symm (γ.1 + r • u) ∉ R)
    (hΓ' : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, ∀ r ∈ Ioo 0 γ.2, ∀ r' ∈ Icc 0 γ'.2,
      γ.1 + r • u = γ'.1 + r' • u → γ = γ') :
    IsEngulfed O U (R ∪ ⋃ γ ∈ Γ, (fun r : ℝ => c.toChart.symm (γ.1 + r • u)) '' Icc 0 γ.2) := by
  suffices H : ∀ S : Set ((Fin (n + 1) → ℝ) × ℝ), S.Finite → S ⊆ Γ →
      let Q := R ∪ ⋃ γ ∈ S, (fun r : ℝ => c.toChart.symm (γ.1 + r • u)) '' Icc 0 γ.2
      IsCompact Q ∧ IsThin 2 (Subtype.val '' Q) ∧ IsEngulfed O U Q from (H _ hfin subset_rfl).2.2
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using ⟨hR, hR2, hRU⟩
  | @insert γ S hγS _ ih =>
    intro hS
    obtain ⟨h1, h2, h3⟩ := ih ((subset_insert _ _).trans hS)
    have hγ := hS (mem_insert γ S)
    obtain ⟨hl, hb, h0, h1', h'⟩ := hΓ γ hγ
    dsimp only
    rw [biUnion_insert, union_left_comm, union_comm]
    refine ⟨h1.union (isCompact_Icc.image_of_continuousOn
      (c.toChart.continuousOn_symm.comp (by fun_prop) hb)), ?_, union_segment hO hrim hU hOU hmoves
        h1 h2 h3 c hl hb (.inl h0) (.inl h1') fun r hr hr' => ?_⟩
    · rw [image_union]
      exact h2.union ((c.isThin_segment hb).mono_dim one_le_two)
    rcases hr' with h | h
    · exact h' r hr h
    · obtain ⟨γ', hγ', r', hr', h⟩ := mem_iUnion₂.1 h
      have hγ'S := hS (mem_insert_of_mem _ hγ')
      exact hγS (hΓ' γ hγ γ' hγ'S r hr r' hr' (c.toChart.symm.injOn
        (hb r (Ioo_subset_Icc_self hr)) ((hΓ γ' hγ'S).2.1 r' hr') h.symm) ▸ hγ')

end IsEngulfed

end KirbySiebenmann
