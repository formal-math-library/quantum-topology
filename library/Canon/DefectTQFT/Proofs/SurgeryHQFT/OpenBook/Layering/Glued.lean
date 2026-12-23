/-
The system of a layering is glued.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued

/-!
# The system of a layering is glued

Two points of tetrahedra that are one point of the open book are joined by glued faces.  Off the
binding the triangles of a stage at one point are joined at the last flip changing the height there;
over the binding all stages are joined to the first, whose triangles at one point are joined by
hypothesis through edges off the binding.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.isClosed_link`: being joined is a closed condition.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.isGlued_system`: the system is glued.
-/

open Set Function Filter Topology

noncomputable section

namespace DefectTQFT

namespace TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

theorem glue_swap {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : T.Glue x x') : T.Glue x' x := by
  obtain ⟨j, j', q, hm, hx, hx'⟩ := h
  exact ⟨j', j, q, T.mate_symm _ _ hm, hx', hx⟩

/-- A chain of glued faces joins the whole faces, by a map of their corners. -/
theorem exists_map_of_eqvGen_glue {x x' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen T.Glue x x') : ∃ φ : Fin 4 → Fin 4,
      x'.2 = stdSimplex.map φ x.2 ∧ ∀ z : stdSimplex ℝ (Fin 4), (∀ i, x.2 i = 0 → z i = 0) →
        Relation.EqvGen T.Glue (x.1, z) (x'.1, stdSimplex.map φ z) := by
  have hchain : Relation.ReflTransGen T.Glue x x' := by
    induction h with
    | rel a b hab => exact .single hab
    | refl a => exact .refl
    | symm a b _ ih =>
      exact Relation.reflTransGen_swap.1
        (Relation.ReflTransGen.mono (fun _ _ e => T.glue_swap e) _ _ ih)
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  clear h
  induction hchain with
  | refl => exact ⟨id, (stdSimplex.map_id_apply _).symm, fun z _ => by
      rw [stdSimplex.map_id_apply]; exact .refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨φ, hb, hφ⟩ := ih
    obtain ⟨j, j', q, hm, hqb, hqc⟩ := hbc
    classical
    let ψ : Fin 4 → Fin 4 := fun l =>
      if h : ∃ m, j.succAbove m = l then j'.succAbove h.choose else j'
    have hψ : ψ ∘ j.succAbove = j'.succAbove := funext fun m => by
      have h : ∃ m', j.succAbove m' = j.succAbove m := ⟨m, rfl⟩
      rw [Function.comp_apply, show ψ (j.succAbove m) = j'.succAbove h.choose from dif_pos h,
        Fin.succAbove_right_injective h.choose_spec]
    refine ⟨ψ ∘ φ, ?_, fun z hz => (hφ z hz).trans _ _ _ (.rel _ _ ?_)⟩
    · rw [← stdSimplex.map_comp_apply, ← hb, hqb, stdSimplex.map_comp_apply, hψ, hqc]
    · obtain ⟨r, hr⟩ := stdSimplex.exists_map_succAbove_eq j (stdSimplex.map φ z) (by
        have h0 := stdSimplex.map_succAbove_apply_self j q
        rw [← hqb, hb] at h0
        change (stdSimplex.map φ z : Fin 4 → ℝ) j = 0
        change (stdSimplex.map φ x.2 : Fin 4 → ℝ) j = 0 at h0
        rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h0 ⊢
        exact Finset.sum_eq_zero fun i hi => hz i
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => x.2.2.1 i).1 h0 i hi))
      exact ⟨j, j', r, hm, hr.symm, by
        rw [← stdSimplex.map_comp_apply, ← hr, stdSimplex.map_comp_apply, hψ]⟩

/-- Being joined by glued faces is a closed condition. -/
theorem isClosed_eqvGen_glue (t t' : Fin T.card) :
    IsClosed {z : stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4) |
      Relation.EqvGen T.Glue (t, z.1) (t', z.2)} := by
  classical
  let valid : Set ((Fin 4 → Fin 4) × Finset (Fin 4)) := {p | ∀ z : stdSimplex ℝ (Fin 4),
    (∀ i ∈ p.2, z i = 0) → Relation.EqvGen T.Glue (t, z) (t', stdSimplex.map p.1 z)}
  have e : {z : stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4) |
      Relation.EqvGen T.Glue (t, z.1) (t', z.2)} =
      ⋃ p ∈ valid, {z | (∀ i ∈ p.2, z.1 i = 0) ∧ z.2 = stdSimplex.map p.1 z.1} := by
    ext ⟨z, z'⟩
    simp only [Set.mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨φ, e, hφ⟩ := T.exists_map_of_eqvGen_glue h
      exact ⟨(φ, Finset.univ.filter fun i => z i = 0),
        fun w hw => hφ w fun i hi => hw i (by simp [hi]), fun i hi => (Finset.mem_filter.1 hi).2, e⟩
    · rintro ⟨p, hp, hz, rfl⟩
      exact hp z hz
  rw [e]
  refine valid.toFinite.isClosed_biUnion fun p _ => ?_
  have hc : ∀ i : Fin 4, Continuous fun z : stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4) => z.1 i :=
    fun i => ((continuous_apply i).comp continuous_subtype_val).comp continuous_fst
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_biInter fun i _ => isClosed_eq (hc i) continuous_const).inter
    (isClosed_eq continuous_snd ((stdSimplex.continuous_map _).comp continuous_fst))

end TetraSystem

namespace SurgeryHQFT.OpenBook.Layering

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] [T2Space M] {U : Set Y}
  {μ : Y → Y} (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

/-- Joined by glued faces. -/
def Link (x x' : Fin L.flips × stdSimplex ℝ (Fin 4)) : Prop :=
  Relation.EqvGen (L.system hf).Glue x x'

/-- A point of a tetrahedron over a point of a triangle of a stage. -/
def stageRep (k : ℕ) (i : Fin L.size) (q : stdSimplex ℝ (Fin 3)) :
    Fin L.flips × stdSimplex ℝ (Fin 4) :=
  ((L.exists_lower k i).choose.1, stdSimplex.map (L.exists_lower k i).choose.2.succAbove q)

include hf in
theorem link_of_stagePoint_eq {k k' : ℕ} (hk : k ≤ L.flips) (hk' : k' ≤ L.flips)
    {i i' : Fin L.size} {a a' : Fin L.flips × Fin 4} (ha : L.AtFace k i a)
    (ha' : L.AtFace k' i' a') {q₀ : stdSimplex ℝ (Fin 3)} (hq₀ : ∀ l, 0 < q₀ l)
    (h : L.stagePoint f k i q₀ = L.stagePoint f k' i' q₀) (q : stdSimplex ℝ (Fin 3)) :
    L.Link hf (a.1, stdSimplex.map a.2.succAbove q) (a'.1, stdSimplex.map a'.2.succAbove q) := by
  rw [← L.stagePoint_atFace hf hk ha hq₀, L.cellMap_face hf a] at h
  obtain ⟨b, hb, hb₁, hb₂⟩ := L.exists_atFace hf hk' (j := a.1) hq₀
    ((L.cellMap_face hf a q₀).trans h)
  obtain rfl : a = b := Prod.ext hb₁.symm (face_eq_face hq₀ hb₂).1
  by_cases e : a = a'
  · rw [e]
    exact .refl _
  refine .rel _ _ ⟨a.2, a'.2, q, ?_, rfl, rfl⟩
  show some (L.partner a) = some a'
  obtain ⟨-, hp, hl⟩ := L.partner_spec a
  have hne : ¬ (L.IsLower a ↔ L.IsLower a') := fun he => e (L.atFace_unique hb ha' he)
  have hpoint : L.cellMap hf a'.1 (stdSimplex.map a'.2.succAbove q₀) =
      L.stagePoint f (L.stageOf a).1 (L.stageOf a).2 q₀ :=
    (L.stagePoint_atFace hf hk' ha' hq₀).trans h.symm
  obtain ⟨c, hc, hc₁, hc₂⟩ := L.exists_atFace hf (L.stageOf_le a) hq₀ hpoint
  obtain rfl : a' = c := Prod.ext hc₁.symm (face_eq_face hq₀ hc₂).1
  exact congrArg some (L.atFace_unique hp hc (by tauto))

theorem link_stageRep {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : L.AtFace k i a) (q : stdSimplex ℝ (Fin 3)) :
    L.Link hf (L.stageRep k i q) (a.1, stdSimplex.map a.2.succAbove q) := by
  obtain ⟨c, hc⟩ := exists_pos_simplex
  exact L.link_of_stagePoint_eq hf hk hk (L.exists_lower k i).choose_spec.1 ha hc rfl q

theorem link_of_keeps (l : Fin L.flips) {i : Fin L.size} (h : L.Keeps l i)
    (q : stdSimplex ℝ (Fin 3)) : L.Link hf (L.stageRep l i q) (L.stageRep (l + 1) i q) := by
  obtain ⟨c, hc⟩ := exists_pos_simplex
  exact L.link_of_stagePoint_eq hf l.isLt.le l.isLt (L.exists_lower l i).choose_spec.1
    (L.exists_lower _ i).choose_spec.1 hc
    (L.stagePoint_eq_of_keeps f (Nat.le_succ _) l.isLt
      (fun m h₁ h₂ => (Fin.ext (show (m : ℕ) = l by omega) : m = l) ▸ h) hc) q

theorem link_closing (i : Fin L.size) (q : stdSimplex ℝ (Fin 3)) :
    L.Link hf (L.stageRep L.flips i q) (L.stageRep 0 (L.closing i) q) := by
  obtain ⟨c, hc⟩ := exists_pos_simplex
  exact L.link_of_stagePoint_eq hf le_rfl (Nat.zero_le _) (L.exists_lower _ i).choose_spec.1
    (L.exists_lower _ _).choose_spec.1 hc (L.stagePoint_closing hf i hc) q

theorem link_lowerFace (l : Fin L.flips) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    L.Link hf (L.stageRep l (L.pair l b) q)
      (l, stdSimplex.map (lowerFace (L.order l) b).succAbove q) := by
  have h := L.atFace_stageOf (l, lowerFace (L.order l) b)
  rw [L.stageOf_lowerFace] at h
  exact L.link_stageRep hf l.isLt.le h q

theorem link_upperFace (l : Fin L.flips) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    L.Link hf (L.stageRep (l + 1) (L.pair l b) q)
      (l, stdSimplex.map (upperFace (L.order l) b).succAbove q) := by
  have h := L.atFace_stageOf (l, upperFace (L.order l) b)
  rw [L.stageOf_upperFace] at h
  exact L.link_stageRep hf l.isLt h q

/-- A point of a stage not inside the next quadrilateral below is a point of the stage below. -/
theorem exists_down (l : Fin L.flips) (i : Fin L.size) (q : stdSimplex ℝ (Fin 3))
    (h : L.tri (l + 1) i q ∉ L.quad l '' innerSquare) :
    ∃ i' q', L.tri l i' q' = L.tri (l + 1) i q ∧
      L.Link hf (L.stageRep (l + 1) i q) (L.stageRep l i' q') := by
  by_cases hk : L.Keeps l i
  · exact ⟨i, q, by rw [(L.tri_succ l i hk).1], (L.link_of_keeps hf l hk q).symm _ _⟩
  obtain ⟨b, rfl⟩ := not_forall_not.1 hk
  rw [L.tri_upper] at h ⊢
  set y := stdSimplex.map (upperFace (L.order l) b).succAbove q with hy
  have hlow : lowWeight (L.order l) (L.ratios l) y = 0 := by
    have := not_lt.1 fun hx => h ⟨_, (proj_mem_innerSquare _ _ _).2 hx, rfl⟩
    linarith [lowWeight_nonneg (L.order l) (L.ratios l) y,
      highWeight_nonneg (L.order l) (L.ratios l) y]
  obtain ⟨b', q', hq'⟩ := exists_lowerFace (L.order l) (L.ratios l) y hlow
  refine ⟨L.pair l b', q', by rw [L.tri_lower, hq'], (L.link_upperFace hf l b q).trans _ _ _ ?_⟩
  have := (L.link_lowerFace hf l b' q').symm _ _
  rwa [hq', hy] at this

/-- A point of a stage not inside the next quadrilateral is a point of the next stage. -/
theorem exists_up (l : Fin L.flips) (i : Fin L.size) (q : stdSimplex ℝ (Fin 3))
    (h : L.tri l i q ∉ L.quad l '' innerSquare) :
    ∃ i' q', L.tri (l + 1) i' q' = L.tri l i q := by
  by_cases hk : L.Keeps l i
  · exact ⟨i, q, by rw [(L.tri_succ l i hk).1]⟩
  obtain ⟨b, rfl⟩ := not_forall_not.1 hk
  rw [L.tri_lower] at h ⊢
  set y := stdSimplex.map (lowerFace (L.order l) b).succAbove q with hy
  have hhigh : highWeight (L.order l) (L.ratios l) y = 0 := by
    have := not_lt.1 fun hx => h ⟨_, (proj_mem_innerSquare _ _ _).2 hx, rfl⟩
    linarith [lowWeight_nonneg (L.order l) (L.ratios l) y,
      highWeight_nonneg (L.order l) (L.ratios l) y]
  obtain ⟨b', q', hq'⟩ := exists_upperFace (L.order l) (L.ratios l) y hhigh
  exact ⟨L.pair l b', q', by rw [L.tri_upper, hq']⟩

/-- Between stages with no quadrilateral around the point one may go down. -/
theorem exists_descend {p : Y} {j : ℕ} : ∀ {k : ℕ}, j ≤ k → k ≤ L.flips →
    (∀ l : Fin L.flips, j ≤ l → (l : ℕ) < k → p ∉ L.quad l '' innerSquare) →
    ∀ i q, L.tri k i q = p →
      ∃ i' q', L.tri j i' q' = p ∧ L.Link hf (L.stageRep k i q) (L.stageRep j i' q') := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact fun _ _ i q h => ⟨i, q, h, .refl _⟩
  | succ k hjk ih =>
    intro hk hq i q h
    let kk : Fin L.flips := ⟨k, hk⟩
    obtain ⟨i', q', e, hl⟩ := L.exists_down hf kk i q (h ▸ hq kk hjk (Nat.lt_succ_self k))
    obtain ⟨i'', q'', e', hl'⟩ := ih (Nat.le_of_succ_le hk)
      (fun l h₁ h₂ => hq l h₁ (Nat.lt_succ_of_lt h₂)) i' q' (e.trans h)
    exact ⟨i'', q'', e', hl.trans _ _ _ hl'⟩

include hf in
/-- Just after a flip around a point its triangles there are the two new ones, joined. -/
theorem link_of_jump (l : Fin L.flips) {i i' : Fin L.size} {q q' : stdSimplex ℝ (Fin 3)}
    (hp : L.tri (l + 1) i q ∈ L.quad l '' innerSquare)
    (he : L.tri (l + 1) i q = L.tri (l + 1) i' q') :
    L.Link hf (L.stageRep (l + 1) i q) (L.stageRep (l + 1) i' q') := by
  have hU : L.tri (l + 1) i q ∈ U := by
    obtain ⟨x, hx, e⟩ := hp
    exact e ▸ L.quad_mem l x hx
  have flipped : ∀ (i : Fin L.size) q, L.tri (l + 1) i q ∈ L.quad l '' innerSquare →
      L.tri (l + 1) i q ∈ U → ∃ b, L.pair l b = i := by
    intro i q hp hU
    have hO : IsOpen (U ∩ {p | L.height l p < L.height (l + 1) p}) := by
      have := ((L.height_continuousOn (l + 1) l.isLt).sub
        (L.height_continuousOn l l.isLt.le)).isOpen_inter_preimage hf.isOpen
        (isOpen_Ioi (a := 0))
      simpa [Set.preimage] using this
    obtain ⟨r, hrpos, hrU, hr⟩ := dense_pos_simplex.exists_mem_open
      (hO.preimage (L.tri (l + 1) i).continuous) ⟨q, hU, (L.height_lt_succ_iff l _ hU).2 hp⟩
    by_contra hk
    have e := (L.tri_succ l i (not_exists.1 hk)).1
    rw [Set.mem_ofPred_eq, L.height_lt_succ_iff l _ hrU, e] at hr
    exact (L.mem_quad_iff l hrpos).1 hr (not_exists.1 hk)
  obtain ⟨b, rfl⟩ := flipped i q hp hU
  obtain ⟨b', rfl⟩ := flipped i' q' (he ▸ hp) (he ▸ hU)
  refine (L.link_upperFace hf l b q).trans _ _ _ (Relation.EqvGen.trans _
    (l, stdSimplex.map (upperFace (L.order l) b').succAbove q') _ ?_
    ((L.link_upperFace hf l b' q').symm _ _))
  set y := stdSimplex.map (upperFace (L.order l) b).succAbove q
  set y' := stdSimplex.map (upperFace (L.order l) b').succAbove q'
  have hzero : ∀ (b : Bool) (q : stdSimplex ℝ (Fin 3)), highWeight (L.order l) (L.ratios l)
      (stdSimplex.map (upperFace (L.order l) b).succAbove q) = 0 := fun b q => by
    refine le_antisymm ?_ (highWeight_nonneg _ _ _)
    cases b
    · exact (min_le_left _ _).trans_eq
        ((scaled_eq_zero_iff _ _ _).2 (stdSimplex.map_succAbove_apply_self _ q))
    · exact (min_le_right _ _).trans_eq
        ((scaled_eq_zero_iff _ _ _).2 (stdSimplex.map_succAbove_apply_self _ q))
  rw [L.tri_upper] at hp
  rw [L.tri_upper, L.tri_upper] at he
  obtain ⟨x, hx, e⟩ := hp
  have hy : proj (L.order l) (L.ratios l) y ∈ innerSquare := L.quad_eq l _ _ hx e ▸ hx
  have eproj := L.quad_eq l _ _ hy he
  rw [eq_of_proj_eq _ _ y eproj hy (by
    rw [(level_eq_one_iff _ _ _ hy).2 (hzero b q),
      (level_eq_one_iff _ _ _ (eproj ▸ hy)).2 (hzero b' q')])]
  exact .refl _

/-- **Off the binding the triangles of a stage at one point are joined.** -/
theorem link_of_mem {k : ℕ} (hk : k ≤ L.flips) {i i' : Fin L.size}
    {q q' : stdSimplex ℝ (Fin 3)} (hmap : MapsTo μ Uᶜ Uᶜ)
    (he : L.tri k i q = L.tri k i' q') (hp : L.tri k i q ∈ U) :
    L.Link hf (L.stageRep k i q) (L.stageRep k i' q') := by
  classical
  have inside : ∀ {k : ℕ} {i i' : Fin L.size} {q q' : stdSimplex ℝ (Fin 3)}, k ≤ L.flips →
      L.tri k i q = L.tri k i' q' →
      (∃ l : Fin L.flips, (l : ℕ) < k ∧ L.tri k i q ∈ L.quad l '' innerSquare) →
      L.Link hf (L.stageRep k i q) (L.stageRep k i' q') := by
    intro k i i' q q' hk he ⟨l₀, hl₀⟩
    set s := Finset.univ.filter fun l : Fin L.flips =>
      (l : ℕ) < k ∧ L.tri k i q ∈ L.quad l '' innerSquare
    have hs : s.Nonempty := ⟨l₀, by simpa [s] using hl₀⟩
    have hm := Finset.max'_mem s hs
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    set l := s.max' hs
    have hno : ∀ m : Fin L.flips, l.val + 1 ≤ m → (m : ℕ) < k →
        L.tri k i q ∉ L.quad m '' innerSquare := fun m h₁ h₂ hin => by
      have : m ≤ l := Finset.le_max' s m (Finset.mem_filter.2 ⟨Finset.mem_univ m, h₂, hin⟩)
      exact absurd (Fin.le_def.1 this) (by omega)
    obtain ⟨j, r, e, hl⟩ := L.exists_descend hf hm.1 hk hno i q rfl
    obtain ⟨j', r', e', hl'⟩ := L.exists_descend hf hm.1 hk hno i' q' he.symm
    exact hl.trans _ _ _ (Relation.EqvGen.trans _ _ _
      (L.link_of_jump hf l (e ▸ hm.2) (e.trans e'.symm)) (hl'.symm _ _))
  by_cases h : ∃ l : Fin L.flips, (l : ℕ) < k ∧ L.tri k i q ∈ L.quad l '' innerSquare
  · exact inside hk he h
  push Not at h
  have hno : ∀ m : Fin L.flips, 0 ≤ (m : ℕ) → (m : ℕ) < k →
      L.tri k i q ∉ L.quad m '' innerSquare := fun m _ => h m
  obtain ⟨j, r, e, hl⟩ := L.exists_descend hf (Nat.zero_le k) hk hno i q rfl
  obtain ⟨j', r', e', hl'⟩ := L.exists_descend hf (Nat.zero_le k) hk hno i' q' he.symm
  refine hl.trans _ _ _ (Relation.EqvGen.trans _ _ _ ?_ (hl'.symm _ _))
  obtain ⟨j, rfl⟩ := L.closing.surjective j
  obtain ⟨j', rfl⟩ := L.closing.surjective j'
  rw [← L.tri_closing] at e e'
  have hU : L.tri L.flips j r ∈ U := not_not.1 fun hn => (e ▸ hmap hn) hp
  obtain ⟨l, hl⟩ := L.exists_mem_quad hU
  refine (L.link_closing hf j r).symm _ _ |>.trans _ _ _ (Relation.EqvGen.trans _ _ _ ?_
    (L.link_closing hf j' r'))
  exact inside le_rfl (hf.eq_of_map_eq hU (e'.trans e.symm)) ⟨l, l.isLt, hl⟩

/-- A point of the tetrahedron of a flip is between its stages or on one of them. -/
theorem exists_stageRep (j : Fin L.flips) (y : stdSimplex ℝ (Fin 4)) :
    (proj (L.order j) (L.ratios j) y ∈ innerSquare ∧ 0 < level (L.order j) y ∧
        level (L.order j) y < 1) ∨
      ∃ k i q, k ≤ L.flips ∧ L.Link hf (j, y) (L.stageRep k i q) ∧
        L.cellMap hf j y = L.stagePoint f k i q := by
  have low : lowWeight (L.order j) (L.ratios j) y = 0 →
      ∃ k i q, k ≤ L.flips ∧ L.Link hf (j, y) (L.stageRep k i q) ∧
        L.cellMap hf j y = L.stagePoint f k i q := fun h => by
    obtain ⟨b, q, rfl⟩ := exists_lowerFace _ _ y h
    exact ⟨_, _, q, j.isLt.le, (L.link_lowerFace hf j b q).symm _ _,
      L.cellMap_lowerFace hf j b q⟩
  by_cases hy : proj (L.order j) (L.ratios j) y ∈ innerSquare
  · rcases (level_mem (L.order j) y).1.eq_or_lt' with h0 | h0
    · exact Or.inr (low ((level_eq_zero_iff _ _ _ hy).1 h0))
    rcases (level_mem (L.order j) y).2.eq_or_lt with h1 | h1
    · obtain ⟨b, q, rfl⟩ := exists_upperFace _ _ y ((level_eq_one_iff _ _ _ hy).1 h1)
      exact Or.inr ⟨_, _, q, j.isLt, (L.link_upperFace hf j b q).symm _ _,
        L.cellMap_upperFace hf j b q⟩
    · exact Or.inl ⟨hy, h0, h1⟩
  · refine Or.inr (low ?_)
    rw [proj_mem_innerSquare] at hy
    linarith [lowWeight_nonneg (L.order j) (L.ratios j) y,
      highWeight_nonneg (L.order j) (L.ratios j) y]

/-- Two triangles of the first stage at one point that are near points of both off the
binding. -/
def NearLink (a b : Fin L.size × stdSimplex ℝ (Fin 3)) : Prop :=
  (a.2, b.2) ∈ closure {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
    L.tri 0 a.1 r.1 = L.tri 0 b.1 r.2 ∧ L.tri 0 a.1 r.1 ∈ U}

theorem isClosed_link (x x' : Fin L.flips × Fin 4) :
    IsClosed {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
      L.Link hf (x.1, stdSimplex.map x.2.succAbove r.1)
        (x'.1, stdSimplex.map x'.2.succAbove r.2)} :=
  IsClosed.preimage (f := fun r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) =>
      (stdSimplex.map x.2.succAbove r.1, stdSimplex.map x'.2.succAbove r.2))
    (((stdSimplex.continuous_map _).comp continuous_fst).prodMk
      ((stdSimplex.continuous_map _).comp continuous_snd))
    ((L.system hf).isClosed_eqvGen_glue x.1 x'.1)

theorem link_of_eqvGen_nearLink (hmap : MapsTo μ Uᶜ Uᶜ) {a b : Fin L.size × stdSimplex ℝ (Fin 3)}
    (h : Relation.EqvGen L.NearLink a b) :
    L.Link hf (L.stageRep 0 a.1 a.2) (L.stageRep 0 b.1 b.2) := by
  induction h with
  | rel a b hab =>
    have hc := L.isClosed_link hf (L.exists_lower 0 a.1).choose (L.exists_lower 0 b.1).choose
    have hsub : {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
        L.tri 0 a.1 r.1 = L.tri 0 b.1 r.2 ∧ L.tri 0 a.1 r.1 ∈ U} ⊆
        {r | L.Link hf (L.stageRep 0 a.1 r.1) (L.stageRep 0 b.1 r.2)} :=
      fun r hr => L.link_of_mem hf (k := 0) (Nat.zero_le _) hmap hr.1 hr.2
    have hab' : (a.2, b.2) ∈ closure {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
        L.tri 0 a.1 r.1 = L.tri 0 b.1 r.2 ∧ L.tri 0 a.1 r.1 ∈ U} := hab
    simp only [stageRep] at hsub ⊢
    exact (closure_minimal hsub hc hab' :)
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm _ _
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

theorem notMem_quad {p : Y} (hp : p ∉ U) (l : Fin L.flips) : p ∉ L.quad l '' innerSquare :=
  fun ⟨x, hx, e⟩ => hp (e ▸ L.quad_mem l x hx)

variable (hmap : MapsTo μ Uᶜ Uᶜ)
  (hfan : ∀ i i' q q', L.tri 0 i q = L.tri 0 i' q' → L.tri 0 i q ∉ U →
    Relation.EqvGen L.NearLink (i, q) (i', q'))

include hmap hfan in
/-- A stage at a point of the binding is joined to the first. -/
theorem link_bottom {k : ℕ} (hk : k ≤ L.flips) {i i' : Fin L.size}
    {q q' : stdSimplex ℝ (Fin 3)} {p : Y} (e : L.tri k i q = p) (hp : p ∉ U)
    (e' : L.tri 0 i' q' = p) : L.Link hf (L.stageRep k i q) (L.stageRep 0 i' q') := by
  obtain ⟨j, r, ej, hl⟩ :=
    L.exists_descend hf (Nat.zero_le k) hk (fun l _ _ => L.notMem_quad hp l) i q e
  exact hl.trans _ _ _
    (L.link_of_eqvGen_nearLink hf hmap (hfan j i' r q' (ej.trans e'.symm) (ej ▸ hp)))

include hmap hfan in
/-- A class of the monodromy on the binding is joined. -/
theorem link_binding (hcover : ∀ p ∉ U, ∃ i q, L.tri 0 i q = p) {p p' : Y}
    (h : Relation.EqvGen (fun a b => a ∉ U ∧ μ a = b) p p') :
    (p ∈ U ↔ p' ∈ U) ∧ (p ∉ U → ∀ i i' q q', L.tri 0 i q = p → L.tri 0 i' q' = p' →
      L.Link hf (L.stageRep 0 i q) (L.stageRep 0 i' q')) := by
  induction h with
  | rel a b hab =>
    obtain ⟨ha, rfl⟩ := hab
    refine ⟨iff_of_false ha (hmap ha), fun _ i i' q q' e e' => ?_⟩
    have climb : ∀ k ≤ L.flips, ∃ j r, L.tri k j r = a := by
      intro k hk
      induction k with
      | zero => exact ⟨i, q, e⟩
      | succ k ih =>
        obtain ⟨j, r, ej⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨j', r', ej'⟩ := L.exists_up ⟨k, hk⟩ j r (ej.symm ▸ L.notMem_quad ha _)
        exact ⟨j', r', ej'.trans ej⟩
    obtain ⟨j, r, ej⟩ := climb _ le_rfl
    exact ((L.link_bottom hf hmap hfan le_rfl ej ha e).symm _ _).trans _ _ _
      ((L.link_closing hf j r).trans _ _ _ (L.link_bottom hf hmap hfan (Nat.zero_le _)
        (by rw [← L.tri_closing, ej]) (hmap ha) e'))
  | refl a =>
    exact ⟨Iff.rfl, fun ha i i' q q' e e' =>
      L.link_of_eqvGen_nearLink hf hmap (hfan i i' q q' (e.trans e'.symm) (e ▸ ha))⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun hb i i' q q' e e' => (ih.2 (mt ih.1.1 hb) i' i q' q e' e).symm _ _⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun ha i i' q q' e e' => ?_⟩
    obtain ⟨j, r, ej⟩ := hcover b (mt ih.1.2 ha)
    exact (ih.2 ha i j q r e ej).trans _ _ _ (ih'.2 (mt ih.1.2 ha) j i' r q' ej e')

/-- Stages of one height at a point off the binding have no flips around it between them. -/
theorem notMem_quad_of_height_eq {k k' : ℕ} {p : Y} (hp : p ∈ U) (hk : k' ≤ L.flips)
    (he : L.height k p = L.height k' p) (l : Fin L.flips) (h₁ : k ≤ l) (h₂ : (l : ℕ) < k') :
    p ∉ L.quad l '' innerSquare := fun hin => by
  have := (L.height_lt_succ_iff l p hp).2 hin
  have := L.height_mono h₁ l.isLt.le p
  have := L.height_mono (show l.val + 1 ≤ k' from h₂) hk p
  linarith

include hmap in
theorem link_of_height_eq {k k' : ℕ} {p : Y} {i i' : Fin L.size} {q q' : stdSimplex ℝ (Fin 3)}
    (hp : p ∈ U) (hk' : k' ≤ L.flips) (hkk : k ≤ k') (ei : L.tri k i q = p)
    (ei' : L.tri k' i' q' = p) (he : L.height k p = L.height k' p) :
    L.Link hf (L.stageRep k' i' q') (L.stageRep k i q) := by
  obtain ⟨j, r, ej, hl⟩ :=
    L.exists_descend hf hkk hk' (L.notMem_quad_of_height_eq hp hk' he) i' q' ei'
  exact hl.trans _ _ _ (L.link_of_mem hf (hkk.trans hk') hmap (ej.trans ei.symm) (ej ▸ hp))

include hmap in
/-- The top of the interval is joined to the bottom over the image of the monodromy. -/
theorem link_of_top {k k' : ℕ} {i i' : Fin L.size} {q q' : stdSimplex ℝ (Fin 3)}
    (hk : k ≤ L.flips) (hk' : k' ≤ L.flips) (hU : L.tri k i q ∈ U)
    (hμ : μ (L.tri k i q) = L.tri k' i' q') (h1 : L.height k (L.tri k i q) = 1)
    (h0 : L.height k' (L.tri k' i' q') = 0) :
    L.Link hf (L.stageRep k i q) (L.stageRep k' i' q') := by
  obtain ⟨j, r, ej, hl⟩ := L.exists_descend hf (Nat.zero_le k') hk'
    (L.notMem_quad_of_height_eq (hμ ▸ hf.mapsTo hU) hk' ((L.height_zero _).trans h0.symm))
    i' q' rfl
  obtain ⟨j, rfl⟩ := L.closing.surjective j
  rw [← L.tri_closing, ← hμ] at ej
  exact ((L.link_of_height_eq hf hmap hU le_rfl hk rfl (hf.eq_of_map_eq hU ej).symm
    (h1.trans (L.height_flips _ hU).symm)).symm _ _).trans _ _ _
    ((L.link_closing hf j r).trans _ _ _ (hl.symm _ _))

include hmap hfan in
/-- Points of stages over one point of the open book are joined. -/
theorem link_of_stagePoint (hcover : ∀ p ∉ U, ∃ i q, L.tri 0 i q = p)
    (hbind : ∀ p ∉ U, ∀ (p' : Y) (t t' : Icc (0 : ℝ) 1), f (p, t) = f (p', t') →
      Relation.EqvGen (fun a b => a ∉ U ∧ μ a = b) p p')
    {k k' : ℕ} {i i' : Fin L.size} {q q' : stdSimplex ℝ (Fin 3)} (hk : k ≤ L.flips)
    (hk' : k' ≤ L.flips) (e : L.stagePoint f k i q = L.stagePoint f k' i' q') :
    L.Link hf (L.stageRep k i q) (L.stageRep k' i' q') := by
  by_cases hU : L.tri k i q ∈ U
  · rcases (hf.eq_iff _ hU _ _ _).1 e with ⟨e₁, e₂⟩ | ⟨h₁, h₂, e₁⟩ | ⟨h₁, h₂, e₁⟩
    · have e₃ := congrArg Subtype.val e₂
      rw [L.stageHeight_coe hk, L.stageHeight_coe hk', ← e₁] at e₃
      rcases le_total k k' with hle | hle
      · exact (L.link_of_height_eq hf hmap hU hk' hle rfl e₁.symm e₃).symm _ _
      · exact L.link_of_height_eq hf hmap hU hk hle e₁.symm rfl e₃.symm
    · rw [L.stageHeight_coe hk] at h₁
      rw [L.stageHeight_coe hk'] at h₂
      exact L.link_of_top hf hmap hk hk' hU e₁ h₁ h₂
    · rw [L.stageHeight_coe hk] at h₁
      rw [L.stageHeight_coe hk'] at h₂
      have hU' : L.tri k' i' q' ∈ U := not_not.1 fun hn => (e₁ ▸ hmap hn) hU
      exact (L.link_of_top hf hmap hk' hk hU' e₁ h₂ h₁).symm _ _
  · obtain ⟨hiff, hlink⟩ := L.link_binding hf hmap hfan hcover (hbind _ hU _ _ _ e)
    have hU' := mt hiff.2 hU
    obtain ⟨j, r, ej⟩ := hcover _ hU
    obtain ⟨j', r', ej'⟩ := hcover _ hU'
    exact (L.link_bottom hf hmap hfan hk rfl hU ej).trans _ _ _
      ((hlink hU j j' r r' ej ej').trans _ _ _
        ((L.link_bottom hf hmap hfan hk' rfl hU' ej').symm _ _))

include hmap hfan in
/-- **The system of a layering is glued**, when the binding goes to itself, carries the classes of
the monodromy alone, is covered by the first stage, and the triangles of the first stage at one of
its points are joined through points off it. -/
theorem isGlued_system (hcover : ∀ p ∉ U, ∃ i q, L.tri 0 i q = p)
    (hbind : ∀ p ∉ U, ∀ (p' : Y) (t t' : Icc (0 : ℝ) 1), f (p, t) = f (p', t') →
      Relation.EqvGen (fun a b => a ∉ U ∧ μ a = b) p p') :
    (L.system hf).IsGlued := by
  rintro ⟨j, y⟩ ⟨j', y'⟩ (e : L.cellMap hf j y = L.cellMap hf j' y')
  show L.Link hf (j, y) (j', y')
  rcases L.exists_stageRep hf j y with ⟨hx, h0, h1⟩ | ⟨k, i, q, hk, hl, hp⟩
  · obtain ⟨rfl, rfl⟩ := L.eq_of_level_cellMap hf hx h0 h1 e
    exact .refl _
  rcases L.exists_stageRep hf j' y' with ⟨hx, h0, h1⟩ | ⟨k', i', q', hk', hl', hp'⟩
  · obtain ⟨rfl, rfl⟩ := L.eq_of_level_cellMap hf hx h0 h1 e.symm
    exact .refl _
  exact hl.trans _ _ _ ((L.link_of_stagePoint hf hmap hfan hcover hbind hk hk'
    (hp.symm.trans (e.trans hp'))).trans _ _ _ (hl'.symm _ _))

end SurgeryHQFT.OpenBook.Layering

end DefectTQFT

end
