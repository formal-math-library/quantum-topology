import Canon.CobordismSingularities.Proofs.Excision.Product.SegmentPieces
import Canon.CobordismSingularities.Proofs.Excision.Product.ZoneNhds

/-!
# Zones of the zero sets of segments

Where the reparametrisations of a smoothing operator in the parameter keep a zone of a family and
its labels, deep in the zone the first component of the segment of the defect depends only on the
first component and the other is that of the defect.  So the equation and the projection split,
and the zero set keeps the zone.

## Main definitions

* `CobordismSingularities.Product.KeepsZone`: the condition on the operator.

## Main results

* `CobordismSingularities.Product.KeepsZone.isZoneProduct`
-/

open Set Filter HigherBord Canon.Bordism CobordismSingularities.Excision
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismSingularities.Product

variable {E V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] {F : Bool → Type}
  [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)] {Λ : Type*}
  {i : ∀ a, F a →L[ℝ] E} {π : ∀ a, E →L[ℝ] F a} {φ : E × V → ℝ} {lam : E × V → Λ}
  {β : E →L[ℝ] E →L[ℝ] ℝ} {τ : E →L[ℝ] T} {n : ℕ} {S B W W' D : Set (E × V)} {g : E × V → E}
  {Bx : Set (T × V)}

/-- The operator is used on an open set of adapted points, over its times and parameters, and
there its reparametrisations keep the points adapted and, deep in the zone, the label. -/
structure KeepsZone (A : ParamOperator Bx) (τ : E →L[ℝ] T) (g : E × V → E) (φ : E × V → ℝ)
    (lam : E × V → Λ) (D W' : Set (E × V)) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen D
  /-- It consists of adapted points. -/
  subset : D ⊆ W'
  /-- It lies over the times and parameters of the operator. -/
  mem_base : ∀ q ∈ D, (τ q.1, q.2) ∈ Bx
  /-- The reparametrisations keep the adapted points and, deep in the zone, the label. -/
  shift : ∀ q ∈ D, ∀ a j, A.weight a (τ q.1, q.2) ≠ 0 → (q.1, A.shift a j q.2) ∈ W' ∧
    (φ (q.1 - g q, q.2) < 1 / 2 →
      φ (q.1 - g (q.1, A.shift a j q.2), A.shift a j q.2) < 3 / 4 ∧
      lam (q.1 - g (q.1, A.shift a j q.2), A.shift a j q.2) = lam (q.1 - g q, q.2))

variable {A : ParamOperator Bx} (hz : IsProductZone β τ S B i π φ lam)
  (h : IsNormalDefect β S g W) (hSB : S ⊆ B) (hA : IsAdaptedNhd g i π φ lam W') (hW'W : W' ⊆ W)
  (hK : KeepsZone A τ g φ lam D W')
include hz

omit [NormedSpace ℝ V] in
/-- The times are those of the first component. -/
theorem IsProductZone.time_eq {e e' : E} (he : π true e = π true e') : τ e = τ e' := by
  have h' : ∀ x, τ x = τ (i true (π true x)) := fun x ↦ by
    conv_lhs => rw [← hz.isSplitting.sum_eq x, Fintype.sum_bool, map_add, hz.time, add_zero]
  rw [h' e, h' e', he]

include h hSB hA hW'W hK

/-- Deep in the zone the other component of the segment is that of the defect. -/
theorem KeepsZone.eventually_false {z : E × (V × I)} (hq : (z.1, z.2.1) ∈ D)
    (hφ : φ (z.1 - g (z.1, z.2.1), z.2.1) < 1 / 2) :
    ∀ᶠ e in 𝓝 z.1, π false (A.segment τ g (e, z.2)) = π false (g (e, z.2.1)) := by
  have hc : Continuous fun e : E ↦ (e, z.2.1) := by fun_prop
  filter_upwards [(hc.tendsto z.1).eventually ((hK.isOpen.eventually_mem hq).and
    (hz.eventually_foot h hSB (hW'W (hK.subset hq)) (by norm_num) hφ))] with e he
  refine A.map_segment_const (hK.mem_base _ he.1) fun a j ha ↦ ?_
  obtain ⟨hW, hkeep⟩ := hK.shift _ he.1 a j ha
  obtain ⟨hφ', hl⟩ := hkeep he.2.2.1
  exact hA.proj_eq _ hW _ (hK.subset he.1) hφ' (he.2.2.1.trans (by norm_num)) hl false rfl (by simp)

/-- Deep in the zone the first component of the segment depends only on the first component. -/
theorem KeepsZone.eventually_true {z w : E × (V × I)} (hq : (z.1, z.2.1) ∈ D)
    (hw : (w.1, w.2.1) ∈ D) (hzw : z.2 = w.2) (hφ : φ (z.1 - g (z.1, z.2.1), z.2.1) < 1 / 2)
    (hφw : φ (w.1 - g (w.1, w.2.1), w.2.1) < 1 / 2)
    (hl : lam (z.1 - g (z.1, z.2.1), z.2.1) = lam (w.1 - g (w.1, w.2.1), w.2.1))
    (he : π true z.1 = π true w.1) :
    ∀ᶠ e in 𝓝 z.1, π true (A.segment τ g (e, z.2)) =
      π true (A.segment τ g (w.1 + i true (π true (e - z.1)), w.2)) := by
  have hc : Continuous fun e : E ↦ (e, z.2.1) := by fun_prop
  have hc' : Continuous fun e : E ↦ (w.1 + i true (π true (e - z.1)), w.2.1) := by fun_prop
  filter_upwards [(hc.tendsto z.1).eventually ((hK.isOpen.eventually_mem hq).and
      (hz.eventually_foot h hSB (hW'W (hK.subset hq)) (by norm_num) hφ)),
    (hc'.tendsto' z.1 (w.1, w.2.1) (by simp)).eventually ((hK.isOpen.eventually_mem hw).and
      (hz.eventually_foot h hSB (hW'W (hK.subset hw)) (by norm_num) hφw))] with e hu hv
  have hπ : π true e = π true (w.1 + i true (π true (e - z.1))) := by
    simp [hz.isSplitting.proj_incl, he]
  have hs : z.2.1 = w.2.1 := congrArg Prod.fst hzw
  refine A.map_segment_congr (hz.time_eq hπ) hzw (hK.mem_base _ hu.1) ?_ fun a j ha ↦ ?_
  · exact hA.proj_eq _ (hK.subset hu.1) _ (hK.subset hv.1) (hu.2.2.1.trans (by norm_num))
      (hv.2.2.1.trans (by norm_num)) (hu.2.2.2.trans (hl.trans hv.2.2.2.symm)) true hπ fun _ ↦ hs
  · obtain ⟨hWu, hku⟩ := hK.shift _ hu.1 a j ha
    obtain ⟨hWv, hkv⟩ := hK.shift _ hv.1 a j (by rwa [← hz.time_eq hπ, ← hs])
    obtain ⟨hφu, hlu⟩ := hku hu.2.2.1
    obtain ⟨hφv, hlv⟩ := hkv hv.2.2.1
    exact hA.proj_eq _ hWu _ hWv hφu hφv
      ((hlu.trans (hu.2.2.2.trans (hl.trans hv.2.2.2.symm))).trans hlv.symm) true hπ
      fun _ ↦ congrArg (A.shift a j) hs

/-- Deep in the zone the segment is split. -/
theorem KeepsZone.eventually_loc {z : E × (V × I)} (hq : (z.1, z.2.1) ∈ D)
    (hφ : φ (z.1 - g (z.1, z.2.1), z.2.1) < 1 / 2) (a : Bool) :
    ∀ᶠ e in 𝓝 z.1, π a (A.segment τ g (e, z.2)) =
      π a (A.segment τ g (z.1 + i a (π a (e - z.1)), z.2)) := by
  cases a
  · have hf := hK.eventually_false hz h hSB hA hW'W hq hφ
    have hc : Continuous fun e : E ↦ z.1 + i false (π false (e - z.1)) := by fun_prop
    filter_upwards [hf, (hc.tendsto' z.1 z.1 (by simp)).eventually hf,
      hA.eventually_loc hz h hSB hW'W (q := (z.1, z.2.1)) (hK.subset hq)
        (hφ.trans (by norm_num)) false] with e h₁ h₂ h₃
    exact h₁.trans (h₃.trans h₂.symm)
  · exact hK.eventually_true hz h hSB hA hW'W hq hq rfl hφ hφ rfl rfl

/-- Deep in the zone the other piece of the segment is that of the defect. -/
theorem KeepsZone.pieceJet_false {z : E × (V × I)} (hq : (z.1, z.2.1) ∈ D)
    (hφ : φ (z.1 - g (z.1, z.2.1), z.2.1) < 1 / 2) :
    fibreJet (slicePiece i π (A.segment τ g) z false) (π false z.1, z.2) =
      fibreJet (slicePiece i π g (z.1, z.2.1) false) (π false z.1, z.2.1) := by
  refine fibreJet_congr_slice ?_
  have hc : Continuous fun y : F false ↦ z.1 + i false (y - π false z.1) := by fun_prop
  exact (hc.tendsto' (π false z.1) z.1 (by simp)).eventually
    (hK.eventually_false hz h hSB hA hW'W hq hφ)

/-- Deep in the zone the first pieces of the segment at points with one first component agree. -/
theorem KeepsZone.pieceJet_true {z w : E × (V × I)} (hq : (z.1, z.2.1) ∈ D)
    (hw : (w.1, w.2.1) ∈ D) (hzw : z.2 = w.2) (hφ : φ (z.1 - g (z.1, z.2.1), z.2.1) < 1 / 2)
    (hφw : φ (w.1 - g (w.1, w.2.1), w.2.1) < 1 / 2)
    (hl : lam (z.1 - g (z.1, z.2.1), z.2.1) = lam (w.1 - g (w.1, w.2.1), w.2.1))
    (he : π true z.1 = π true w.1) :
    fibreJet (slicePiece i π (A.segment τ g) z true) (π true z.1, z.2) =
      fibreJet (slicePiece i π (A.segment τ g) w true) (π true w.1, w.2) := by
  rw [← he, ← hzw]
  refine fibreJet_congr_slice ?_
  have hc : Continuous fun y : F true ↦ z.1 + i true (y - π true z.1) := by fun_prop
  refine ((hc.tendsto' (π true z.1) z.1 (by simp)).eventually
    (hK.eventually_true hz h hSB hA hW'W hq hw hzw hφ hφw hl he)).mono fun y hy ↦ ?_
  simpa [slicePiece, hz.isSplitting.proj_incl, he] using hy

variable {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
  {O' : ∀ a, Set (F a →L[ℝ] F a)} {Q' : ∀ a, (F a →L[ℝ] F a) → F a →L[ℝ] F a}

/-- **The zero set keeps the zone.** When the equation of the defect vanishes only on the family,
the segment has jets in the domains and regular at zeros, and the points near the feet of zeros
are adapted with the labels of the feet, the zero set of the equation of the segment, with its
projections, keeps the zone. -/
theorem KeepsZone.isZoneProduct (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a)) (hSW' : S ⊆ W')
    (hzero : ∀ q ∈ W', eqMap Q (fibreJet g q) = 0 → q ∈ S)
    (hgO : ∀ q ∈ W', fibreDeriv g q ∈ O ∧
      (φ (q.1 - g q, q.2) < 1 / 2 → ∀ a, (π a).comp ((fibreDeriv g q).comp (i a)) ∈ O' a))
    (hh : IsSmoothAlongFibres (A.segment τ g) {z | (z.1, z.2.1) ∈ D})
    (hhO : ∀ z : E × (V × I), (z.1, z.2.1) ∈ D → fibreDeriv (A.segment τ g) z ∈ O ∧
      (φ (z.1 - g (z.1, z.2.1), z.2.1) < 1 / 2 →
        ∀ a, (π a).comp ((fibreDeriv (A.segment τ g) z).comp (i a)) ∈ O' a))
    {Z : Set (E × (V × I))}
    (hZ : ∀ z, z ∈ Z ↔ (z.1, z.2.1) ∈ D ∧ eqMap Q (fibreJet (A.segment τ g) z) = 0)
    (hu : ∀ z ∈ Z, IsUnit (eqFrame Q (fibreJet (A.segment τ g) z)))
    (hnear : ∀ z ∈ Z, ∀ p ∈ S, p.2 = z.2.1 → ∀ e e', τ e = τ z.1 →
      dist e p.1 ≤ ‖g (z.1, z.2.1)‖ → dist e' p.1 ≤ ‖g (z.1, z.2.1)‖ → φ p < 1 / 4 →
        (e', z.2.1) ∈ D ∧ φ (e' - g (e', z.2.1), z.2.1) < 1 / 2 ∧
        lam (e' - g (e', z.2.1), z.2.1) = lam p) :
    IsZoneProduct S g Z (fun z ↦ eqProj Q (fibreJet (A.segment τ g) z)) i π φ lam := by
  have hs := hz.isSplitting
  have hDU : IsOpen {z : E × (V × I) | (z.1, z.2.1) ∈ D} :=
    hK.isOpen.preimage (continuous_fst.prodMk continuous_snd.fst)
  have hfix : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P := hQ.fix
  have hfoot : ∀ p ∈ S, (p.1 - g p, p.2) = p := fun p hp ↦ by rw [h.eq_zero p hp, sub_zero]
  -- the pieces vanish at the family
  have hS0 : ∀ p ∈ S, φ p < 1 / 4 → ∀ a,
      eqMap (Q' a) (fibreJet (slicePiece i π g p a) (π a p.1, p.2)) = 0 := fun p hp hφp ↦ by
    have hφ' : φ (p.1 - g p, p.2) < 1 / 2 := by rw [hfoot p hp]; exact hφp.trans (by norm_num)
    have h0 := (defectJet_spec hfix (h.eq_zero p hp) (h.fibreDeriv_spec hp).1).1
    rw [hs.eqMap_of_slices hQ hQ' hA.isOpen (h.isSmoothAlongFibres.mono hW'W) (hSW' hp)
      (hA.eventually_loc hz h hSB hW'W (hSW' hp) (hφ'.trans (by norm_num))) (hgO p (hSW' hp)).1
      ((hgO p (hSW' hp)).2 hφ')] at h0
    exact (hs.sum_incl_eq_zero_iff _).1 h0
  -- the points of the zero set deep in the zone
  have hpiece : ∀ z ∈ Z, φ (z.1 - g (z.1, z.2.1), z.2.1) < 1 / 2 → ∀ a,
      eqMap (Q' a) (fibreJet (slicePiece i π (A.segment τ g) z a) (π a z.1, z.2)) = 0 :=
    fun z hz' hφ ↦ by
    obtain ⟨hzD, h0⟩ := (hZ z).1 hz'
    rw [hs.eqMap_of_slices hQ hQ' hDU hh hzD (hK.eventually_loc hz h hSB hA hW'W hzD hφ)
      (hhO z hzD).1 ((hhO z hzD).2 hφ)] at h0
    exact (hs.sum_incl_eq_zero_iff _).1 h0
  have hdist : ∀ (a : Bool) (x : E), ‖i a (π a x)‖ ≤ ‖x‖ := fun a x ↦
    ((i a).le_of_opNorm_le (hs.norm_incl_le a) _).trans
      (by simpa using (π a).le_of_opNorm_le (hs.norm_proj_le a) x)
  have hfalse : ∀ z ∈ Z, φ (footPoint g z) < 1 / 4 → π false (g (z.1, z.2.1)) = 0 := by
    intro z hz' hφ
    obtain ⟨hzD, -⟩ := (hZ z).1 hz'
    set q : E × V := (z.1, z.2.1)
    have hf : footPoint g z ∈ S := h.foot_mem q (hW'W (hK.subset hzD))
    -- the point with the first component of the foot and the other of the point
    set e' := z.1 - i true (π true (g q)) with he'
    have he's : e' - (footPoint g z).1 = i false (π false (g q)) := by
      have := hs.sum_eq (g q)
      rw [Fintype.sum_bool] at this
      simp only [he', footPoint]
      linear_combination (norm := abel) -this
    obtain ⟨he'D, he'φ, he'l⟩ := hnear z hz' _ hf rfl z.1 e' rfl
      (by simp [footPoint]) (by rw [dist_eq_norm, he's]; exact hdist false _) hφ
    have hq₁ : π true e' = π true (footPoint g z).1 := by
      simp [he', footPoint, q, hs.proj_incl, map_sub]
    have hq₀ : π false z.1 = π false e' := by
      simp [he', hs.proj_incl_of_ne false true (by simp)]
    have hfp := hfoot _ hf
    have hφf : φ ((footPoint g z).1 - g (footPoint g z), (footPoint g z).2) < 3 / 4 := by
      rw [hfp]; exact hφ.trans (by norm_num)
    have hlf : lam (e' - g (e', z.2.1), z.2.1) =
        lam ((footPoint g z).1 - g (footPoint g z), (footPoint g z).2) := by rw [hfp]; exact he'l
    have hlz : lam (z.1 - g q, z.2.1) = lam (e' - g (e', z.2.1), z.2.1) := he'l.symm
    have hφz : φ (z.1 - g q, z.2.1) < 1 / 2 := hφ.trans (by norm_num)
    have hT := hA.pieceJet_eq hz h hSB hW'W (q := (e', z.2.1)) (hK.subset he'D) (hSW' hf)
      (he'φ.trans (by norm_num)) hφf hlf true hq₁ fun _ ↦ rfl
    have hF := (hK.pieceJet_false hz h hSB hA hW'W hzD hφz).trans
      (hA.pieceJet_eq hz h hSB hW'W (q := q) (q' := (e', z.2.1)) (hK.subset hzD)
        (hK.subset he'D) (hφz.trans (by norm_num)) (he'φ.trans (by norm_num)) hlz false hq₀
          (by simp))
    have he'S : (e', z.2.1) ∈ S := by
      refine hzero _ (hK.subset he'D) ?_
      rw [hs.eqMap_of_slices hQ hQ' hA.isOpen (h.isSmoothAlongFibres.mono hW'W) (hK.subset he'D)
        (hA.eventually_loc hz h hSB hW'W (hK.subset he'D) (he'φ.trans (by norm_num)))
        (hgO _ (hK.subset he'D)).1 ((hgO _ (hK.subset he'D)).2 he'φ)]
      refine (hs.sum_incl_eq_zero_iff _).2 fun a ↦ ?_
      cases a
      · rw [← hF]
        exact hpiece z hz' hφz false
      · rw [hT]
        exact hS0 _ hf hφ true
    rw [hA.proj_eq q (hK.subset hzD) _ (hK.subset he'D) (hφz.trans (by norm_num))
      (he'φ.trans (by norm_num)) hlz false hq₀ (by simp), h.eq_zero _ he'S, map_zero]
  refine ⟨hfalse, fun z hz' hφ e heS hφe hle hπ ↦ ?_⟩
  obtain ⟨hzD, -⟩ := (hZ z).1 hz'
  set q : E × V := (z.1, z.2.1)
  set w := exchange i π true e z.1 with hw
  have hφz : φ (z.1 - g q, z.2.1) < 1 / 2 := hφ.trans (by norm_num)
  have hwe : w - e = i true (π true (g q)) := by
    rw [hw, exchange, add_sub_cancel_left, map_sub, hπ]
    simp [footPoint, q]
  have hw₁ : π true w = π true z.1 := proj_exchange hs true e z.1
  have hw₀ : π false w = π false e := proj_exchange_of_ne hs (by simp) e z.1
  have hwd : dist w e ≤ ‖g q‖ := by rw [dist_eq_norm, hwe]; exact hdist true _
  obtain ⟨hwD, hwφ, hwl⟩ := hnear z hz' _ heS rfl w w (hz.time_eq hw₁) hwd hwd hφe
  have hlzw : lam (z.1 - g q, z.2.1) = lam (w - g (w, z.2.1), z.2.1) := hle.symm.trans hwl.symm
  have hep := hfoot _ heS
  have hφep : φ ((e, z.2.1).1 - g (e, z.2.1), (e, z.2.1).2) < 3 / 4 := by
    rw [hep]; exact hφe.trans (by norm_num)
  have hlep : lam (w - g (w, z.2.1), z.2.1) =
      lam ((e, z.2.1).1 - g (e, z.2.1), (e, z.2.1).2) := by rw [hep]; exact hwl
  have hT := hK.pieceJet_true hz h hSB hA hW'W (z := z) (w := (w, z.2)) hzD hwD rfl hφz hwφ hlzw
    hw₁.symm
  have hF := (hK.pieceJet_false hz h hSB hA hW'W (z := (w, z.2)) hwD hwφ).trans
    (hA.pieceJet_eq hz h hSB hW'W (q := (w, z.2.1)) (q' := (e, z.2.1)) (hK.subset hwD)
      (hSW' heS) (hwφ.trans (by norm_num)) hφep hlep false hw₀ (by simp))
  have hloc := hK.eventually_loc hz h hSB hA hW'W (z := (w, z.2)) hwD hwφ
  have hwZ : (w, z.2) ∈ Z := by
    refine (hZ _).2 ⟨hwD, ?_⟩
    rw [hs.eqMap_of_slices hQ hQ' hDU hh (z := (w, z.2)) hwD hloc (hhO _ hwD).1
      ((hhO _ hwD).2 hwφ)]
    refine (hs.sum_incl_eq_zero_iff _).2 fun a ↦ ?_
    cases a
    · rw [hF]
      exact hS0 _ heS hφe false
    · rw [← hT]
      exact hpiece z hz' hφz true
  have hgw : g (w, z.2.1) = i true (π true (g q)) := by
    have := hs.sum_eq (g (w, z.2.1))
    rw [Fintype.sum_bool] at this
    rw [← this, hA.proj_eq (w, z.2.1) (hK.subset hwD) (e, z.2.1) (hSW' heS)
      (hwφ.trans (by norm_num)) hφep hlep false hw₀ (by simp), h.eq_zero _ heS, map_zero,
      map_zero, add_zero, hA.proj_eq (w, z.2.1) (hK.subset hwD) q (hK.subset hzD)
      (hwφ.trans (by norm_num)) (hφz.trans (by norm_num)) hlzw.symm true hw₁ fun _ ↦ rfl]
  have hPw := hs.eqProj_of_slices hQ hQ' hDU hh (z := (w, z.2)) hwD hloc (hhO _ hwD).1
    ((hhO _ hwD).2 hwφ) (hu _ hwZ)
  have hPz := hs.eqProj_of_slices hQ hQ' hDU hh (z := z) hzD
    (hK.eventually_loc hz h hSB hA hW'W hzD hφz) (hhO z hzD).1 ((hhO z hzD).2 hφz) (hu z hz')
  have hφeh : φ ((e, z.2.1).1 - g (e, z.2.1), (e, z.2.1).2) < 1 / 2 := by
    rw [hep]; exact hφe.trans (by norm_num)
  obtain ⟨-, hframe, hproj⟩ :=
    defectJet_spec hfix (h.eq_zero _ heS) (h.fibreDeriv_spec heS).1
  have hPe := hs.eqProj_of_slices hQ hQ' hA.isOpen (h.isSmoothAlongFibres.mono hW'W) (hSW' heS)
    (hA.eventually_loc hz h hSB hW'W (hSW' heS) hφep) (hgO _ (hSW' heS)).1
    ((hgO _ (hSW' heS)).2 hφeh) (hframe ▸ isUnit_one)
  rw [hproj] at hPe
  refine ⟨hwZ, Prod.ext ?_ rfl, fun a ↦ ?_, fun v hv ↦ ?_⟩
  · show w - g (w, z.2.1) = e
    rw [hgw, ← hwe, sub_sub_cancel]
  · show eqProj Q (fibreJet (A.segment τ g) (w, z.2)) (i true a) =
      i true (π true (eqProj Q (fibreJet (A.segment τ g) z) (i true a)))
    rw [hPw, hPz, hs.blockMap_incl, hs.blockMap_incl, hs.proj_incl, hT]
  · show eqProj Q (fibreJet (A.segment τ g) (w, z.2)) (i false (π false v)) = i false (π false v)
    rw [hPw, hs.blockMap_incl, hF]
    refine congrArg _ ?_
    have hv' : (1 - fibreDeriv g (e, z.2.1)) v = v := by
      rw [← (h.fibreDeriv_spec heS).2] at hv
      show v - fibreDeriv g (e, z.2.1) v = v
      rw [show fibreDeriv g (e, z.2.1) v = 0 from hv, sub_zero]
    conv_rhs => rw [← hv', hPe, hs.proj_blockMap]

end CobordismSingularities.Product
