import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldCoordinates
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.TangentPreimage

/-!
# The fold of a family over one gap

The part of a family over a gap of the first direction, folded, is a family in one direction
fewer with the same dimension and intervals.

## Main definitions

* `CobordismSingularities.Looping.foldSet q σ a`: the folded points.
* `CobordismSingularities.Looping.foldPBord`: the folded family.

## Main results

* `CobordismSingularities.Looping.isClosed_of_proper`: properness gives closedness in the boxes.
* `CobordismSingularities.Looping.mem_verticalSpace_foldSet`: its vertical vectors.
-/

open HigherBord Bundle Real
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Looping

variable {r n d l : ℕ} {K : Fin (d + 1) → ℕ}

/-- The family of boxes is open. -/
theorem isOpen_boxFamily {k : Fin d → ℕ} (I : ∀ i : Fin d, IntSimplex (k i) l) :
    IsOpen (boxFamily I) := by
  simp only [boxFamily, Set.ofPred_forall, Set.ofPred_and]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt (((I i).continuous_a 0).comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_fst)
        (((I i).continuous_b _).comp continuous_snd))

/-- A set with compact parts over the compact subsets of the boxes is closed over the boxes. -/
theorem isClosed_of_proper {k : Fin d → ℕ} (I : ∀ i : Fin d, IntSimplex (k i) l)
    {M : Set (Total r d l)}
    (h : ∀ Q ⊆ boxFamily I, IsCompact Q → IsCompact (M ∩ Prod.snd ⁻¹' Q)) {x : Total r d l}
    (hx : x ∈ closure M) (hbox : x.2 ∈ boxFamily I) : x ∈ M := by
  have : LocallyCompactSpace (ExtSimplex l) :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const : IsClosed {v : Fin (l + 1) → ℝ | ∑ i, v i = 1}).locallyCompactSpace
  obtain ⟨Q, hQ, hQsub, hQc⟩ := local_compact_nhds ((isOpen_boxFamily I).mem_nhds hbox)
  have hsnd : Prod.snd ⁻¹' Q ∈ 𝓝 x := continuous_snd.continuousAt.preimage_mem_nhds hQ
  have : x ∈ closure (M ∩ Prod.snd ⁻¹' Q) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro U hU
    obtain ⟨y, hy, hyM⟩ := hx _ (Filter.inter_mem hU hsnd)
    exact ⟨y, hy.1, hyM, hy.2⟩
  rw [(h Q hQsub hQc).isClosed.closure_eq] at this
  exact this.1

/-- The part of a family over a gap, folded. -/
def foldSet (q : Fin (r + 1)) (σ : PBordSimplex r n (d + 1) K l) (a : Fin (K 0)) :
    Set (Total (r + 1) d l) :=
  foldPoint q '' (σ.M ∩ {x | Gap (σ.I 0) a (x.2.1 0) x.2.2})

/-- Over a compact set of the last times, the closed gap is compact and lies in the boxes. -/
theorem exists_isCompact_gap (I : ∀ i : Fin (d + 1), IntSimplex (K i) l) (a : Fin (K 0))
    {Q' : Set ((Fin d → ℝ) × ExtSimplex l)} (hQ' : Q' ⊆ boxFamily fun i : Fin d => I i.succ)
    (hQc : IsCompact Q') :
    ∃ Q ⊆ boxFamily I, IsCompact Q ∧
      (∀ q ∈ Q, (I 0).b a.castSucc q.2 ≤ q.1 0 ∧ q.1 0 ≤ (I 0).a a.succ q.2 ∧
        (Fin.tail q.1, q.2) ∈ Q') ∧
      ∀ q : (Fin (d + 1) → ℝ) × ExtSimplex l,
        (Fin.tail q.1, q.2) ∈ Q' → Gap (I 0) a (q.1 0) q.2 → q ∈ Q := by
  let A : ExtSimplex l → ℝ := (I 0).b a.castSucc
  let B : ExtSimplex l → ℝ := (I 0).a a.succ
  have hA : Continuous A := (I 0).continuous_b _
  have hB : Continuous B := (I 0).continuous_a _
  let φ : ((Fin d → ℝ) × ExtSimplex l) × ℝ → (Fin (d + 1) → ℝ) × ExtSimplex l :=
    fun p => (Fin.cons (A p.1.2 + p.2 * (B p.1.2 - A p.1.2)) p.1.1, p.1.2)
  have hφ : Continuous φ :=
    (Continuous.finCons (A := fun _ => ℝ)
      ((hA.comp (continuous_snd.comp continuous_fst)).add (continuous_snd.mul
        ((hB.comp (continuous_snd.comp continuous_fst)).sub
          (hA.comp (continuous_snd.comp continuous_fst)))))
      (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)
  let S : Set ((Fin (d + 1) → ℝ) × ExtSimplex l) :=
    {q | A q.2 ≤ q.1 0 ∧ q.1 0 ≤ B q.2}
  have hS : IsClosed S :=
    (isClosed_le (hA.comp continuous_snd) ((continuous_apply 0).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply 0).comp continuous_fst) (hB.comp continuous_snd))
  refine ⟨φ '' (Q' ×ˢ Set.Icc 0 1) ∩ S, ?_,
    ((hQc.prod isCompact_Icc).image hφ).inter_right hS, ?_, ?_⟩
  · rintro q ⟨⟨⟨p, u⟩, ⟨hp, -⟩, rfl⟩, hq⟩ i
    refine Fin.cases ⟨?_, ?_⟩ (fun i => ?_) i
    · exact (((I 0).lt 0 _).trans_le ((I 0).b_mono 0 _ (Fin.zero_le _) _)).trans_le hq.1
    · exact hq.2.trans_lt (((I 0).a_mono _ _ (Fin.le_last _) _).trans_lt ((I 0).lt _ _))
    · show (I i.succ).a 0 p.2 <
          Fin.cons (α := fun _ : Fin (d + 1) => ℝ) (A p.2 + u * (B p.2 - A p.2)) p.1 i.succ ∧
        Fin.cons (α := fun _ : Fin (d + 1) => ℝ) (A p.2 + u * (B p.2 - A p.2)) p.1 i.succ <
          (I i.succ).b (Fin.last _) p.2
      rw [Fin.cons_succ]
      exact hQ' hp i
  · rintro q ⟨⟨⟨p, u⟩, ⟨hp, -⟩, rfl⟩, hq⟩
    exact ⟨hq.1, hq.2, (Fin.tail_cons (α := fun _ : Fin (d + 1) => ℝ) _ p.1).symm ▸ hp⟩
  · intro q hq hg
    refine ⟨⟨((Fin.tail q.1, q.2), (q.1 0 - A q.2) / (B q.2 - A q.2)),
      ⟨hq, ?_⟩, Prod.ext ?_ rfl⟩, hg.1.le, hg.2.le⟩
    · have h : 0 < B q.2 - A q.2 := sub_pos.2 (hg.1.trans hg.2)
      exact ⟨div_nonneg (sub_nonneg.2 hg.1.le) h.le,
        (div_le_one h).2 (sub_le_sub_right hg.2.le _)⟩
    · show Fin.cons (A q.2 + _ / (B q.2 - A q.2) * (B q.2 - A q.2)) (Fin.tail q.1) = q.1
      rw [div_mul_cancel₀ _ (sub_pos.2 (hg.1.trans hg.2)).ne', add_sub_cancel, Fin.cons_self_tail]

variable (q : Fin (r + 1)) (σ : PBordSimplex r n (d + 1) K l) (a : Fin (K 0))

/-- Near a folded point the folded set is the preimage of the family under a smooth map with the
derivative of the inverse. -/
theorem exists_local_unfold {y : Total (r + 1) d l} (hy : y ∈ foldSet q σ a) :
    ∃ x ∈ σ.M, Gap (σ.I 0) a (x.2.1 0) x.2.2 ∧ foldPoint q x = y ∧ ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧
      HasDerivAt T (1 + (x.2.1 0 - 1 / 2) ^ 2) (y.1 q) ∧
      unfoldAmbient q T y.toAmbient = x.toAmbient ∧
      ∃ W : Set (Ambient (r + 1) d l), IsOpen W ∧ y.toAmbient ∈ W ∧
        unfoldAmbient q T ⁻¹' (Total.toAmbient '' σ.M) ∩ W =
          Total.toAmbient '' foldSet q σ a ∩ W := by
  obtain ⟨x, ⟨hx, hg⟩, rfl⟩ := hy
  have hy1 : (foldPoint q x).1 q = squash (x.2.1 0) :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) q (squash (x.2.1 0)) x.1
  obtain ⟨T, hT, hT', V, hV, huV, hVsub, hTV⟩ :=
    exists_contDiff_eq_tan (hy1 ▸ arctan_mem_Ioo _ : (foldPoint q x).1 q ∈ _)
  have hTy : T ((foldPoint q x).1 q) = x.2.1 0 :=
    squash_injective ((hTV _ huV).1.trans hy1)
  have hback : unfoldAmbient q T (foldPoint q x).toAmbient = x.toAmbient := by
    refine Prod.ext (removeCoord_insertNth _ _ _) (Prod.ext ?_ rfl)
    show Fin.cons (T ((foldPoint q x).1 q)) (Fin.tail x.2.1) = x.2.1
    rw [hTy, Fin.cons_self_tail]
  obtain ⟨B, hB, hBb⟩ := (σ.I 0).smooth_b a.castSucc
  obtain ⟨A, hA, hAa⟩ := (σ.I 0).smooth_a a.succ
  let O : Set (Ambient r (d + 1) l) := {e | B e.2.2 < e.2.1 0 ∧ e.2.1 0 < A e.2.2}
  have hO : IsOpen O :=
    (isOpen_lt (hB.continuous.comp (continuous_snd.comp continuous_snd))
      ((continuous_apply (0 : Fin (d + 1))).comp (continuous_fst.comp continuous_snd))).inter
    (isOpen_lt ((continuous_apply (0 : Fin (d + 1))).comp (continuous_fst.comp continuous_snd))
      (hA.continuous.comp (continuous_snd.comp continuous_snd)))
  have hmem : ∀ z : Total r (d + 1) l,
      z.toAmbient ∈ O ↔ Gap (σ.I 0) a (z.2.1 0) z.2.2 := fun z => by
    show (B z.2.2.1 < z.2.1 0 ∧ z.2.1 0 < A z.2.2.1) ↔ _
    rw [hBb, hAa]
    rfl
  refine ⟨x, hx, hg, rfl, T, hT, ?_, hback,
    {e | e.1 q ∈ V} ∩ unfoldAmbient q T ⁻¹' O, ?_, ⟨huV, ?_⟩, ?_⟩
  · rw [hy1] at hT' ⊢
    rwa [squash, tan_arctan] at hT'
  · exact (hV.preimage ((continuous_apply q).comp continuous_fst)).inter
      (hO.preimage (contDiff_unfoldAmbient q hT).continuous)
  · show unfoldAmbient q T (foldPoint q x).toAmbient ∈ O
    rw [hback]
    exact (hmem x).2 hg
  ext e
  constructor
  · rintro ⟨⟨z, hz, hze⟩, he1, he2⟩
    refine ⟨⟨foldPoint q z, ⟨z, ⟨hz, (hmem z).1 (hze ▸ he2)⟩, rfl⟩, ?_⟩, he1, he2⟩
    have h1 : removeCoord q e.1 = z.1 := (congrArg Prod.fst hze).symm
    have h2 : Fin.cons (T (e.1 q)) e.2.1 = z.2.1 := (congrArg (fun w => w.2.1) hze).symm
    refine Prod.ext ?_ (Prod.ext ?_ (congrArg (fun w => w.2.2) hze))
    · show Fin.insertNth (α := fun _ => ℝ) q (squash (z.2.1 0)) z.1 = e.1
      rw [← h1, ← h2, Fin.cons_zero, (hTV _ he1).1, insertNth_removeCoord]
    · show Fin.tail z.2.1 = e.2.1
      rw [← h2, Fin.tail_cons]
  · rintro ⟨⟨_, ⟨z, ⟨hz, hzg⟩, rfl⟩, rfl⟩, he1, he2⟩
    refine ⟨⟨z, hz, ?_⟩, he1, he2⟩
    refine Prod.ext (removeCoord_insertNth _ _ _).symm (Prod.ext ?_ rfl)
    show z.2.1 = Fin.cons (T ((foldPoint q z).toAmbient.1 q)) (Fin.tail z.2.1)
    rw [(hTV _ he1).2]
    simp only [foldPoint, Total.toAmbient, Fin.insertNth_apply_same, squash, tan_arctan,
      sub_add_cancel, Fin.cons_self_tail]

/-- The folded family is compact over compact subsets of the boxes. -/
theorem isCompact_foldSet (hnd : n ≤ d) {Q' : Set ((Fin d → ℝ) × ExtSimplex l)}
    (hQ' : Q' ⊆ boxFamily fun i : Fin d => σ.I i.succ) (hQc : IsCompact Q') :
    IsCompact (foldSet q σ a ∩ Prod.snd ⁻¹' Q') := by
  obtain ⟨Q, hQ, hQcomp, hQmem, hQgap⟩ := exists_isCompact_gap σ.I a hQ' hQc
  have he : foldSet q σ a ∩ Prod.snd ⁻¹' Q' = foldPoint q '' (σ.M ∩ Prod.snd ⁻¹' Q) := by
    ext y
    constructor
    · rintro ⟨⟨x, ⟨hx, hg⟩, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hQgap x.2 hy hg⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxQ⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hQmem _ hxQ
      refine ⟨⟨x, ⟨hx, lt_of_le_of_ne h1 fun h => ?_, lt_of_le_of_ne h2 fun h => ?_⟩, rfl⟩, h3⟩
      · exact avoids_first σ hnd hx a.castSucc ⟨h ▸ ((σ.I 0).lt _ _).le, h.ge⟩
      · exact avoids_first σ hnd hx a.succ ⟨h.ge, h ▸ ((σ.I 0).lt _ _).le⟩
  rw [he]
  exact (σ.proper Q hQ hQcomp).image (continuous_foldPoint q)

/-- Submersivity passes to the folded family. -/
theorem isSubmersiveOnAt_foldSet {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G']
    [Module ℝ G'] {p : Ambient r (d + 1) l →ₗ[ℝ] G} {T₀ : Submodule ℝ G}
    {p' : Ambient (r + 1) d l →ₗ[ℝ] G'} {T₀' : Submodule ℝ G'} (φ : G ≃ₗ[ℝ] G')
    (hφT : ∀ w, φ w ∈ T₀' ↔ w ∈ T₀)
    (hp : ∀ (c : ℝ) (e' : Ambient (r + 1) d l),
      p' e' = φ (p (removeCoord q e'.1, Fin.cons (c * e'.1 q) e'.2.1, e'.2.2)))
    {y : Total (r + 1) d l} (hy : y ∈ foldSet q σ a)
    (h : ∀ x ∈ σ.M, Gap (σ.I 0) a (x.2.1 0) x.2.2 → foldPoint q x = y →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) p T₀ x.toAmbient) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' foldSet q σ a) p' T₀' y.toAmbient := by
  obtain ⟨x, hx, hg, hxy, T, hT, hTd, hback, W, hW, hyW, hWeq⟩ := exists_local_unfold q σ a hy
  have hc : (1 + (x.2.1 0 - 1 / 2) ^ 2 : ℝ) ≠ 0 := by positivity
  have hD := fun e' => fderiv_unfoldAmbient (d := d) (l := l) q y.toAmbient e' hTd
  have hsurj : ∀ e : Ambient r (d + 1) l, ∃ e' : Ambient (r + 1) d l,
      fderiv ℝ (unfoldAmbient q T) y.toAmbient e' = e := fun e => by
    refine ⟨(Fin.insertNth (α := fun _ => ℝ) q (e.2.1 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2)) e.1,
      Fin.tail e.2.1, e.2.2), ?_⟩
    rw [hD]
    refine Prod.ext (removeCoord_insertNth _ _ _) (Prod.ext ?_ rfl)
    show Fin.cons (_ * Fin.insertNth (α := fun _ => ℝ) q _ e.1 q) (Fin.tail e.2.1) = e.2.1
    have hins : Fin.insertNth (α := fun _ => ℝ) q (e.2.1 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2)) e.1
        q = e.2.1 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2) := Fin.insertNth_apply_same _ _ _
    exact (congrArg (fun t =>
      Fin.cons (α := fun _ => ℝ) ((1 + (x.2.1 0 - 1 / 2) ^ 2) * t) (Fin.tail e.2.1)) hins).trans
      (by rw [mul_div_cancel₀ _ hc, Fin.cons_self_tail])
  refine IsSubmersiveOnAt.congr_inter (IsSubmersiveOnAt.preimage_contDiff
    (contDiff_unfoldAmbient q hT) ?_ (by rw [hback]; exact h x hx hg hxy) ?_ ?_ ?_) hW hyW hWeq
  · rw [finrank_ambient, finrank_ambient]
    omega
  · exact fun K _ e => let ⟨e', he'⟩ := hsurj e; ⟨e', 0, K.zero_mem, by rw [add_zero, he']⟩
  · intro K hK w' hw'
    obtain ⟨e, heK, hpe⟩ := hK (φ.symm w') ((hφT _).1 (by rwa [φ.apply_symm_apply]))
    obtain ⟨e', he'⟩ := hsurj e
    refine ⟨e', he'.symm ▸ heK, ?_⟩
    rw [hp (1 + (x.2.1 0 - 1 / 2) ^ 2), ← hD, he', hpe, φ.apply_symm_apply]
  · intro e' he'
    rw [hp (1 + (x.2.1 0 - 1 / 2) ^ 2), ← hD]
    exact (hφT _).2 he'

/-- The directions from `i + 1` on among `d + 1` are those from `i` on among `d`. -/
def succDirections (i : Fin d) : {j : Fin d // i ≤ j} ≃ {j : Fin (d + 1) // i.succ ≤ j} where
  toFun j := ⟨j.1.succ, Fin.succ_le_succ_iff.2 j.2⟩
  invFun j := ⟨j.1.pred (ne_of_gt ((Fin.succ_pos i).trans_le j.2)),
    Fin.succ_le_succ_iff.1 (by rw [Fin.succ_pred]; exact j.2)⟩
  left_inv j := Subtype.ext (Fin.pred_succ (h := Fin.succ_ne_zero j.1) j.1)
  right_inv j := Subtype.ext (Fin.succ_pred j.1 (ne_of_gt ((Fin.succ_pos i).trans_le j.2)))

/-- The folded part as a family of bordisms in one direction fewer. -/
def foldPBord (hnd : n ≤ d) : PBordSimplex (r + 1) n d (fun i => K i.succ) l where
  I i := σ.I i.succ
  M := foldSet q σ a
  subset_box := by
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ i
    exact σ.subset_box x hx i.succ
  isBounded := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨max C (π / 2), ?_⟩
    rintro _ ⟨_, ⟨x, ⟨hx, -⟩, rfl⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg ((div_pos pi_pos two_pos).le.trans (le_max_right _ _))).2
      fun i => ?_
    rcases Fin.eq_self_or_eq_succAbove q i with hi | ⟨j, rfl⟩
    · rw [hi]
      show ‖Fin.insertNth (α := fun _ => ℝ) q _ x.1 q‖ ≤ _
      rw [Fin.insertNth_apply_same, Real.norm_eq_abs]
      exact ((abs_lt.2 ⟨(arctan_mem_Ioo _).1, (arctan_mem_Ioo _).2⟩).le).trans (le_max_right _ _)
    · show ‖Fin.insertNth (α := fun _ => ℝ) q _ x.1 _‖ ≤ _
      rw [Fin.insertNth_apply_succAbove]
      exact ((norm_le_pi_norm x.1 j).trans (hC _ ⟨x, hx, rfl⟩)).trans (le_max_left _ _)
  isClosed _ hy hbox :=
    isClosed_of_proper _ (fun Q hQ hQc => isCompact_foldSet q σ a hnd hQ hQc) hy hbox
  proper Q hQ hQc := isCompact_foldSet q σ a hnd hQ hQc
  submersion y hy := isSubmersiveOnAt_foldSet q σ a (LinearEquiv.refl ℝ _) (fun _ => Iff.rfl)
    (fun _ _ => rfl) hy fun x hx _ _ => σ.submersion x hx
  cut_submersive i j y hy h1 h2 := by
    refine isSubmersiveOnAt_foldSet q σ a
      (p := cutProj r (d + 1) l i.succ) (p' := cutProj (r + 1) d l i)
      ((LinearEquiv.funCongrLeft ℝ ℝ (succDirections i)).prodCongr (LinearEquiv.refl ℝ _))
      (fun w => by simp [Submodule.mem_prod]) (fun c e' => ?_) hy
      fun x hx _ hxy => σ.cut_submersive i.succ j x hx ?_ ?_
    · refine Prod.ext (funext fun b => ?_) rfl
      exact (Fin.cons_succ (α := fun _ : Fin (d + 1) => ℝ) (c * e'.1 q) e'.2.1 b.1).symm
    · subst hxy
      exact h1
    · subst hxy
      exact h2

variable {q σ a}

/-- The vertical vectors of the folded family. -/
theorem mem_verticalSpace_foldSet {x : Total r (d + 1) l} (hx : x ∈ σ.M)
    (hg : Gap (σ.I 0) a (x.2.1 0) x.2.2) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace (foldSet q σ a) (foldPoint q x) ↔
      (removeCoord q v.1, Fin.cons ((1 + (x.2.1 0 - 1 / 2) ^ 2) * v.1 q) v.2) ∈
        verticalSpace σ.M x := by
  obtain ⟨x', hx', hg', hxy, T, hT, hTd, hback, W, hW, hyW, hWeq⟩ :=
    exists_local_unfold q σ a (⟨x, ⟨hx, hg⟩, rfl⟩ : foldPoint q x ∈ foldSet q σ a)
  obtain rfl : x' = x := Total.toInf_injective (foldInfPoint_injective q
    ((toInf_foldPoint q x').symm.trans ((congrArg Total.toInf hxy).trans (toInf_foldPoint q x))))
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion x' hx
  have hc : (1 + (x'.2.1 0 - 1 / 2) ^ 2 : ℝ) ≠ 0 := by positivity
  have htr : LinearMap.range (fderiv ℝ (unfoldAmbient q T) (foldPoint q x').toAmbient :
        Ambient (r + 1) d l →ₗ[ℝ] Ambient r (d + 1) l) ⊔
      tangentSpace (Total.toAmbient '' σ.M)
        (unfoldAmbient q T (foldPoint q x').toAmbient) = ⊤ :=
    eq_top_iff.2 fun e _ => Submodule.mem_sup_left
      ⟨(Fin.insertNth (α := fun _ => ℝ) q (e.2.1 0 / (1 + (x'.2.1 0 - 1 / 2) ^ 2)) e.1,
        Fin.tail e.2.1, e.2.2), by
        show fderiv ℝ _ _ _ = e
        rw [fderiv_unfoldAmbient q _ _ hTd]
        refine Prod.ext (removeCoord_insertNth _ _ _) (Prod.ext ?_ rfl)
        show Fin.cons (_ * Fin.insertNth (α := fun _ => ℝ) q _ e.1 q) (Fin.tail e.2.1) = e.2.1
        have hins : Fin.insertNth (α := fun _ => ℝ) q (e.2.1 0 / (1 + (x'.2.1 0 - 1 / 2) ^ 2)) e.1
            q = e.2.1 0 / (1 + (x'.2.1 0 - 1 / 2) ^ 2) := Fin.insertNth_apply_same _ _ _
        exact (congrArg (fun t =>
          Fin.cons (α := fun _ => ℝ) ((1 + (x'.2.1 0 - 1 / 2) ^ 2) * t)
            (Fin.tail e.2.1)) hins).trans
          (by rw [mul_div_cancel₀ _ hc, Fin.cons_self_tail])⟩
  have hTs := tangentSpace_preimage_of_transverse (contDiff_unfoldAmbient q hT)
    (x' := (foldPoint q x').toAmbient) (N := Total.toAmbient '' σ.M)
    (by rw [hback]; exact ⟨x', hx, rfl⟩) (by rw [hback]; exact hF) htr
  unfold verticalSpace
  rw [← tangentSpace_inter_of_isOpen hW hyW, ← hWeq, tangentSpace_inter_of_isOpen hW hyW,
    hTs, hback]
  simp only [Submodule.mem_comap]
  refine Iff.of_eq (congrArg (· ∈ tangentSpace _ _) ?_)
  show fderiv ℝ (unfoldAmbient q T) _ _ = _
  rw [fderiv_unfoldAmbient q _ _ hTd]
  rfl

end CobordismSingularities.Looping
