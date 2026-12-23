import Canon.Lemmas.BordismPresentation.StringNet.Chain.ErasedEdge
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Parts

/-!
# Erasing a vertex of a decomposition

The move that erases a vertex of valency two is defined for combinatorial maps. Here it is compared
with cell decompositions drawn on a surface: the new map is the map of the decomposition without
the vertex, in which the two edges that met there are one.

## Main results

* `BordismPresentation.StringNets.isVertexErasure_iff_exists_decomposition`
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

section Combinatorics

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

omit [Finite D'] in
/-- The darts at a vertex of valency two. -/
theorem vert_eq_iff_of_rot_rot (hd : M.rot (M.rot d) = d) {y : D} :
    M.vert y = M.vert d ↔ y = d ∨ y = M.rot d := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := ((M.vert_eq_iff d y).1 e.symm).exists_nat_pow_eq
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply] at e ⊢
      rcases ih ((M.vert_rot_eq _).symm.trans e) with h | h <;> rw [h]
      exacts [.inr rfl, .inl hd]
  · rintro (rfl | rfl)
    exacts [rfl, M.vert_rot_eq _]

/-- A dart that ended at the erased vertex now goes on along the other dart there. -/
theorem isVertexErasure_steps (h : M.IsVertexErasure M' ι d) (x : D') :
    (M.vert (M.flip (ι x)) = M.vert d →
      M.rot (M.flip (ι x)) = nextDart M (ι x) ∧ ι (M'.flip x) = M.flip (M.rot (M.flip (ι x))) ∧
      M.vert (M.flip (ι (M'.flip x))) = M.vert d ∧
      M.rot (M.flip (ι (M'.flip x))) = M.flip (ι x) ∧
      ι (nextDart M' x) = nextDart M (M.rot (M.flip (ι x)))) ∧
    (M.vert (M.flip (ι x)) ≠ M.vert d → ι (M'.flip x) = M.flip (ι x) ∧
      M.vert (M.flip (ι (M'.flip x))) ≠ M.vert d ∧ ι (nextDart M' x) = nextDart M (ι x)) := by
  have hnext : ι (nextDart M' x) = M.rot⁻¹ (ι (M'.flip x)) := h.rot_symm_apply _
  constructor
  · intro he
    have hd : M.rot⁻¹ d = M.rot d := Equiv.Perm.inv_eq_iff_eq.2 h.rot_rot.symm
    have hr : M.rot⁻¹ (M.rot d) = d := Equiv.Perm.inv_eq_iff_eq.2 rfl
    rcases (vert_eq_iff_of_rot_rot h.rot_rot).1 he with e | e
    · have hx : ι x = M.flip d := by rw [← e, M.flip_flip]
      have hf := h.flip_apply_flip x hx
      rw [hnext, hf, M.flip_flip, e]
      refine ⟨?_, rfl, M.vert_rot_eq d, h.rot_rot, rfl⟩
      rw [nextDart, Equiv.Perm.mul_apply, e, hd]
    · have hx : ι x = M.flip (M.rot d) := by rw [← e, M.flip_flip]
      have hf := h.flip_apply_flip_rot x hx
      rw [hnext, hf, M.flip_flip, e, h.rot_rot]
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      rw [nextDart, Equiv.Perm.mul_apply, e, hr]
  · intro he
    rw [Ne, vert_eq_iff_of_rot_rot h.rot_rot, not_or] at he
    have hf := h.flip_apply x (fun e => he.1 (by rw [e, M.flip_flip]))
      (fun e => he.2 (by rw [e, M.flip_flip]))
    refine ⟨hf, ?_, by rw [hnext, hf]; rfl⟩
    rw [hf, M.flip_flip, Ne, vert_eq_iff_of_rot_rot h.rot_rot, not_or]
    exact ⟨h.ne_left x, h.ne_right x⟩

end Combinatorics

section Layouts

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {q : ℕ}

open Classical in
/-- The path of a dart after the vertex of `d` is erased, from the paths `c` before: a dart that
ended at this vertex goes on along the other edge there. -/
noncomputable def joinedPath (M : CombinatorialMapB D V E F) (ι : D' → D) (d : D) {X : Type*}
    (c : D → ℝ → X) (x : D') (t : ℝ) : X :=
  if M.vert (M.flip (ι x)) = M.vert d then
    if t ≤ 1 / 2 then c (ι x) (2 * t) else c (M.rot (M.flip (ι x))) (2 * t - 1)
  else c (ι x) t

/-- A vertex of valency two can be erased from a layout. -/
theorem Layout.exists_eraseVertex (L : Layout σ M q) (h : M.IsVertexErasure M' ι d) :
    ∃ L' : Layout σ M' (2 * q), ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      L'.path x t = joinedPath M ι d L.path x t := by
  classical
  have hq := L.parts_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ : 0 < 2 * q := by omega
  have hstep := isVertexErasure_steps h
  let curve : D' → ℝ → ℂ := joinedPath M ι d (sideCurve M L.pos)
  -- the second half, with its start
  have hhalf : ∀ x, M.vert (M.flip (ι x)) = M.vert d → ∀ t : ℝ, 1 / 2 ≤ t →
      curve x t = sideCurve M L.pos (M.rot (M.flip (ι x))) (2 * t - 1) := by
    intro x hx t ht
    simp only [curve, joinedPath, if_pos hx]
    split_ifs with h1
    · obtain rfl : t = 1 / 2 := le_antisymm h1 ht
      rw [((hstep x).1 hx).1]
      norm_num
      exact L.sideCurve_one _
    · rfl
  have hzero : ∀ x, curve x 0 = sideCurve M L.pos (ι x) 0 := fun x => by
    simp [curve, joinedPath]
  have hnext : ∀ x, curve (nextDart M' x) 0 = curve x 1 := by
    intro x
    rw [hzero]
    by_cases hx : M.vert (M.flip (ι x)) = M.vert d
    · rw [((hstep x).1 hx).2.2.2.2, hhalf x hx 1 (by norm_num), ← L.sideCurve_one]
      norm_num
    · rw [((hstep x).2 hx).2.2, ← L.sideCurve_one]
      simp [curve, joinedPath, hx]
  let par : D' × Fin (2 * q) → D × Fin q := fun a =>
    if M.vert (M.flip (ι a.1)) = M.vert d then
      if hr : a.2.1 < q then (ι a.1, ⟨a.2.1, hr⟩)
      else (M.rot (M.flip (ι a.1)), ⟨a.2.1 - q, by have := a.2.2; omega⟩)
    else (ι a.1, ⟨a.2.1 / 2, by have := a.2.2; omega⟩)
  let lo : D' × Fin (2 * q) → ℝ := fun a =>
    if M.vert (M.flip (ι a.1)) = M.vert d then 0 else ((a.2.1 % 2 : ℕ) : ℝ) / 2
  let hi : D' × Fin (2 * q) → ℝ := fun a =>
    if M.vert (M.flip (ι a.1)) = M.vert d then 1 else (((a.2.1 % 2 : ℕ) : ℝ) + 1) / 2
  have hlo : ∀ a, 0 ≤ lo a ∧ lo a < hi a ∧ hi a ≤ 1 := by
    intro a
    have h1 : ((a.2.1 % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : a.2.1 % 2 ≤ 1)
    simp only [lo, hi]
    split_ifs
    · norm_num
    · refine ⟨by positivity, by linarith, by linarith⟩
  have hcurve : ∀ a, ∀ w ∈ Icc (0 : ℝ) 1, curve a.1 (((a.2.1 : ℝ) + w) / (2 * q : ℕ)) =
      sidePoint (nextPart (nextDart M)) L.pos (par a) (lo a + w * (hi a - lo a)) := by
    rintro ⟨x, r⟩ w hw
    have hcast : ((2 * q : ℕ) : ℝ) = 2 * q := by push_cast; ring
    by_cases hx : M.vert (M.flip (ι x)) = M.vert d
    · simp only [par, lo, hi, if_pos hx]
      rw [show (0 : ℝ) + w * (1 - 0) = w by ring]
      split_ifs with hr
      · have h1 : ((r.1 : ℝ) + w) / (2 * q : ℕ) ≤ 1 / 2 := by
          rw [hcast, div_le_iff₀ (by positivity)]
          have : (r.1 : ℝ) + 1 ≤ q := by exact_mod_cast hr
          linarith [hw.2]
        simp only [curve, joinedPath, if_pos hx, if_pos h1]
        rw [← L.sideCurve_part _ ⟨r.1, hr⟩ hw]
        congr 1
        rw [hcast]
        field_simp
      · have h2 : ((r.1 - q : ℕ) : ℝ) = r.1 - q := by
          rw [Nat.cast_sub (not_lt.1 hr)]
        have h1 : 1 / 2 ≤ ((r.1 : ℝ) + w) / (2 * q : ℕ) := by
          rw [hcast, le_div_iff₀ (by positivity)]
          have : (q : ℝ) ≤ r.1 := by exact_mod_cast not_lt.1 hr
          linarith [hw.1]
        rw [hhalf x hx _ h1, ← L.sideCurve_part _ _ hw]
        congr 1
        rw [hcast]
        simp only [h2]
        field_simp
        ring
    · simp only [par, lo, hi, if_neg hx, curve, joinedPath]
      have h3 : (r.1 : ℝ) = 2 * ((r.1 / 2 : ℕ) : ℝ) + ((r.1 % 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod r.1 2).symm
      have h1 : ((r.1 % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : r.1 % 2 ≤ 1)
      have h0 : (0 : ℝ) ≤ ((r.1 % 2 : ℕ) : ℝ) := by positivity
      rw [← L.sideCurve_part _ _ ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩]
      congr 1
      rw [hcast, h3]
      field_simp
      ring
  let pos : D' × Fin (2 * q) → ℂ := fun a => curve a.1 ((a.2.1 : ℝ) / (2 * q : ℕ))
  have hpos_next : ∀ a : D' × Fin (2 * q),
      pos (nextPart (nextDart M') a) = curve a.1 (((a.2.1 : ℝ) + 1) / (2 * q : ℕ)) := by
    rintro ⟨x, r⟩
    simp only [nextPart]
    split_ifs with hr
    · simp [pos]
    · have : ((r.1 : ℝ) + 1) / (2 * q : ℕ) = 1 := by
        rw [div_eq_one_iff_eq (by exact_mod_cast hQ.ne')]
        exact_mod_cast (show r.1 + 1 = 2 * q by have := r.2; omega)
      simp only [pos, this, Nat.cast_zero, zero_div]
      exact hnext x
  have hface : ∀ x, M.face (ι x) = h.faceEquiv (M'.face x) := fun x => (h.faceEquiv_face x).symm
  have hpar : ∀ a, M.face (par a).1 = h.faceEquiv (M'.face a.1) := by
    intro a
    simp only [par]
    split_ifs with h1 h2
    · exact hface _
    · exact (((hstep a.1).1 h1).1 ▸ face_nextDart M _).trans (hface _)
    · exact hface _
  have hin : ∀ x y, M.vert (M.flip (ι x)) = M.vert d → M.rot (M.flip (ι x)) ≠ ι y := by
    intro x y hx e
    have := M.vert_rot_eq (M.flip (ι x))
    rw [e, hx, vert_eq_iff_of_rot_rot h.rot_rot] at this
    exact this.elim (h.ne_left y) (h.ne_right y)
  have hout : ∀ y ∉ range ι, ∃ x, M.vert (M.flip (ι x)) = M.vert d ∧
      M.rot (M.flip (ι x)) = y := by
    intro y hy
    rcases h.mem_of_notMem_range hy with rfl | rfl
    · obtain ⟨x, hx⟩ := h.exists_eq_flip_rot
      exact ⟨x, by rw [hx, M.flip_flip, M.vert_rot_eq], by rw [hx, M.flip_flip, h.rot_rot]⟩
    · obtain ⟨x, hx⟩ := h.exists_eq_flip
      exact ⟨x, by rw [hx, M.flip_flip], by rw [hx, M.flip_flip]⟩
  have hcutting : ∀ f, IsCutting (faceParts M q (h.faceEquiv f)) (nextPart (nextDart M)) L.pos
      (faceParts M' (2 * q) f) (nextPart (nextDart M')) pos par lo hi := by
    intro f
    refine ⟨Set.toFinite _, mapsTo_nextPart M' _ f, (injective_nextPart M' _).injOn,
      fun a ha => mem_faceParts.2 ((hpar a).trans (congrArg _ (mem_faceParts.1 ha))), ?_,
      fun a _ => (hlo a).1, fun a _ => (hlo a).2.1, fun a _ => (hlo a).2.2, ?_,
      fun a _ => ?_, fun a _ => ?_⟩
    · rintro ⟨y, i⟩ hy
      by_cases hyι : y ∈ range ι
      · obtain ⟨x, rfl⟩ := hyι
        have hx : M'.face x = f := h.faceEquiv.injective ((hface x).symm.trans (mem_faceParts.1 hy))
        by_cases he : M.vert (M.flip (ι x)) = M.vert d
        · exact ⟨(x, ⟨i.1, by omega⟩), mem_faceParts.2 hx, by simp [par, he]⟩
        · exact ⟨(x, ⟨2 * i.1, by omega⟩), mem_faceParts.2 hx, by simp [par, he]⟩
      · obtain ⟨x, he, rfl⟩ := hout y hyι
        refine ⟨(x, ⟨q + i.1, by omega⟩), mem_faceParts.2 (h.faceEquiv.injective ?_),
          by simp [par, he]⟩
        rw [← hface, ← face_nextDart, ← ((hstep x).1 he).1]
        exact mem_faceParts.1 hy
    · rintro ⟨x, r⟩ - ⟨x', r'⟩ - e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have h2 := r.2
      have h2' := r'.2
      by_cases h1 : M.vert (M.flip (ι x)) = M.vert d <;>
        by_cases h1' : M.vert (M.flip (ι x')) = M.vert d <;>
        simp only [par, lo, h1, h1', if_true, if_false] at e1 e2
      · split_ifs at e1 with h3 h4 h4 <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at e1
        · exact Prod.ext (h.injective e1.1) (Fin.ext e1.2)
        · exact absurd e1.1.symm (hin _ _ h1')
        · exact absurd e1.1 (hin _ _ h1)
        · exact Prod.ext (h.injective (M.flip.injective (M.rot.injective e1.1)))
            (Fin.ext (show r.1 = r'.1 by omega))
      · split_ifs at e1 with h3 <;> simp only [Prod.mk.injEq] at e1
        · exact absurd h1 (h.injective e1.1 ▸ h1')
        · exact absurd e1.1 (hin _ _ h1)
      · split_ifs at e1 with h3 <;> simp only [Prod.mk.injEq] at e1
        · exact absurd h1' (h.injective e1.1 ▸ h1)
        · exact absurd e1.1.symm (hin _ _ h1')
      · simp only [Prod.mk.injEq, Fin.mk.injEq] at e1
        have e3 : r.1 % 2 = r'.1 % 2 := by
          have : ((r.1 % 2 : ℕ) : ℝ) = ((r'.1 % 2 : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        exact Prod.ext (h.injective e1.1) (Fin.ext (show r.1 = r'.1 by omega))
    · have := hcurve a 0 ⟨le_rfl, zero_le_one⟩
      simpa [pos] using this
    · rw [hpos_next, hcurve a 1 ⟨zero_le_one, le_rfl⟩, one_mul, add_sub_cancel]
  have hpoly : ∀ f, facePolygon M' pos f = facePolygon M L.pos (h.faceEquiv f) ∧
      openFacePolygon M' pos f = openFacePolygon M L.pos (h.faceEquiv f) := fun f =>
    ⟨(hcutting f).polygon_eq, (hcutting f).openPolygon_eq⟩
  have hside : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, sideCurve M' pos x t = curve x t := by
    intro x t ht
    obtain ⟨r, w, hw, rfl⟩ : ∃ (r : Fin (2 * q)), ∃ w ∈ Icc (0 : ℝ) 1,
        t = ((r.1 : ℝ) + w) / (2 * q : ℕ) := by
      rcases eq_or_lt_of_le ht.2 with e | e
      · refine ⟨⟨2 * q - 1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        have : ((2 * q - 1 : ℕ) : ℝ) + 1 = (2 * q : ℕ) := by
          exact_mod_cast Nat.sub_add_cancel hQ
        rw [e, this, div_self]
        exact_mod_cast hQ.ne'
      · obtain ⟨r, w, hw, e'⟩ := exists_part_time hQ ⟨ht.1, e⟩
        exact ⟨r, w, Ico_subset_Icc_self hw, e'⟩
    rw [StringNets.sideCurve_part pos x r hw, hcurve (x, r) w hw,
      (hcutting (M'.face x)).sidePoint_eq_sidePoint (mem_faceParts.2 rfl)]
  let chart : F' → ℂ → S := fun f => L.chart (h.faceEquiv f)
  have hpath : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      chart (M'.face x) (sideCurve M' pos x t) = joinedPath M ι d L.path x t := by
    intro x t ht
    rw [hside x t ht]
    simp only [chart, curve, joinedPath, ← hface]
    split_ifs with h1 h2
    · rfl
    · rw [((hstep x).1 h1).1, Layout.path, face_nextDart]
    · rfl
  have hflip : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      joinedPath M ι d L.path (M'.flip x) t = joinedPath M ι d L.path x (1 - t) := by
    intro x t ht
    by_cases hx : M.vert (M.flip (ι x)) = M.vert d
    · obtain ⟨-, h1, h2, h3, -⟩ := (hstep x).1 hx
      have h4 : M.vert (M.rot (M.flip (ι x))) = M.vert (M.flip (ι x)) := M.vert_rot_eq _
      rw [joinedPath, joinedPath, if_pos hx, if_pos h2, h3, h1]
      rcases lt_trichotomy t (1 / 2) with h5 | rfl | h5
      · rw [if_pos h5.le, if_neg (by linarith), L.path_flip _ ⟨by linarith [ht.1], by linarith⟩]
        congr 1
        ring
      · norm_num
        rw [L.path_flip _ ⟨zero_le_one, le_rfl⟩, sub_self, L.path_zero_eq h4,
          L.path_flip _ ⟨le_rfl, zero_le_one⟩, sub_zero]
      · rw [if_neg (by linarith), if_pos (by linarith),
          L.path_flip _ ⟨by linarith, by linarith [ht.2]⟩]
        congr 1
        ring
    · obtain ⟨h1, h2, -⟩ := (hstep x).2 hx
      rw [joinedPath, joinedPath, if_neg hx, if_neg h2, h1, L.path_flip _ ht]
  have hback : ∀ {f x}, h.faceEquiv f = M.face (ι x) → f = M'.face x := fun e =>
    h.faceEquiv.injective (e.trans (hface _))
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨{
    chart := chart
    pos := pos
    parts_pos := hQ
    isPolygon := fun f => (hcutting f).isPolygon (L.isPolygon _)
    isPLMap := fun f => by
      rw [(hpoly f).1]
      exact L.isPLMap _
    positive := fun f z hz => L.positive _ z ((hpoly f).2 ▸ hz)
    seam := fun x t ht => by rw [hpath _ t ht, hpath x _ (hsub t ht), hflip x t ht]
    vert_eq := fun x y e => by
      rw [hpath x 0 ⟨le_rfl, zero_le_one⟩, hpath y 0 ⟨le_rfl, zero_le_one⟩] at e
      refine (h.vert_eq_iff x y).2 (L.vert_eq _ _ ?_)
      change L.path (ι x) 0 = L.path (ι y) 0
      simpa [joinedPath] using e
    eq_of_open := fun f f' z hz z' hz' e => by
      rw [(hpoly f).2] at hz
      rw [(hpoly f').1] at hz'
      obtain ⟨h1, h2⟩ := L.eq_of_open _ _ z hz z' hz' e
      exact ⟨h.faceEquiv.injective h1, h2⟩
    eq_of_side := fun x f' t ht z' hz' e => by
      have ht' := Ioo_subset_Icc_self ht
      rw [(hpoly f').1] at hz'
      rw [hpath x t ht'] at e
      rw [hside x t ht', hside _ _ (hsub t ht')]
      by_cases hx : M.vert (M.flip (ι x)) = M.vert d
      · obtain ⟨h0, h1, h2, h3, -⟩ := (hstep x).1 hx
        have h4 : M.face (M.flip (ι x)) = M.face (ι (M'.flip x)) := by
          rw [← h3, ((hstep _).1 h2).1, face_nextDart]
        have h5 : M.face (M.rot (M.flip (ι x))) = M.face (ι x) := by rw [h0, face_nextDart]
        rw [joinedPath, if_pos hx] at e
        rcases lt_trichotomy t (1 / 2) with h6 | rfl | h6
        · rw [if_pos h6.le] at e
          rcases L.eq_of_side _ _ _ ⟨by linarith [ht.1], by linarith⟩ _ hz' e with
            ⟨e1, e2⟩ | ⟨e1, e2⟩
          · refine .inl ⟨hback e1, ?_⟩
            simp only [curve, joinedPath, if_pos hx, if_pos h6.le, e2]
          · refine .inr ⟨hback (e1.trans h4), ?_⟩
            rw [hhalf _ h2 _ (by linarith), h3, e2]
            congr 1
            ring
        · -- at the erased vertex the point is a corner
          rw [if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 - 0 by norm_num,
            ← L.path_flip _ ⟨le_rfl, zero_le_one⟩] at e
          have hmem := L.sideCurve_mem (M.flip (ι x)) ⟨le_rfl, zero_le_one⟩
          obtain ⟨y, hy, u, hu, rfl⟩ := L.exists_sideCurve hz' fun hzo => by
            obtain ⟨e0, e1⟩ := L.eq_of_open _ _ z' hzo _ hmem e.symm
            exact L.sideCurve_notMem (M.flip (ι x)) ⟨le_rfl, zero_le_one⟩ (e0 ▸ e1 ▸ hzo)
          replace e : L.path (M.flip (ι x)) 0 = L.path y u := e.trans (by rw [Layout.path, hy])
          obtain rfl : u = 0 := by
            by_contra hu0
            rcases L.eq_of_side y _ u ⟨hu.1.lt_of_ne (Ne.symm hu0), hu.2⟩ _ hmem e.symm with
              ⟨h6, h7⟩ | ⟨h6, h7⟩
            · exact hu0 (L.sideCurve_inj h6 ⟨le_rfl, one_pos⟩ hu h7).2.symm
            · linarith [(L.sideCurve_inj h6 ⟨le_rfl, one_pos⟩
                ⟨by linarith [hu.2], by linarith [hu.1.lt_of_ne (Ne.symm hu0)]⟩ h7).2, hu.2]
          have hyd : M.vert y = M.vert d := (L.vert_eq _ _ e).symm.trans hx
          have hpair : y = M.rot (M.flip (ι x)) ∨ y = M.flip (ι x) := by
            rcases (vert_eq_iff_of_rot_rot h.rot_rot).1 hyd with h7 | h7 <;>
              rcases (vert_eq_iff_of_rot_rot h.rot_rot).1 hx with h8 | h8 <;>
              rw [h7, h8]
            · exact .inr rfl
            · exact .inl h.rot_rot.symm
            · exact .inl rfl
            · exact .inr rfl
          rcases hpair with rfl | rfl
          · refine .inl ⟨hback (hy.symm.trans h5), ?_⟩
            rw [hhalf _ hx _ le_rfl]
            norm_num
          · refine .inr ⟨hback (hy.symm.trans h4), ?_⟩
            rw [hhalf _ h2 _ (by norm_num), h3]
            norm_num
        · rw [if_neg (by linarith)] at e
          rcases L.eq_of_side _ _ _ ⟨by linarith, by linarith [ht.2]⟩ _ hz' e with
            ⟨e1, e2⟩ | ⟨e1, e2⟩
          · refine .inl ⟨hback (e1.trans h5), ?_⟩
            rw [hhalf _ hx _ h6.le, e2]
          · refine .inr ⟨hback (e1.trans (congrArg M.face h1.symm)), ?_⟩
            simp only [curve, joinedPath, if_pos h2]
            rw [if_pos (by linarith), h1, e2]
            congr 1
            ring
      · obtain ⟨h1, h2, -⟩ := (hstep x).2 hx
        rw [joinedPath, if_neg hx] at e
        simp only [curve, joinedPath, if_neg hx, if_neg h2]
        rcases L.eq_of_side _ _ _ ht _ hz' e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact .inl ⟨hback e1, e2⟩
        · exact .inr ⟨hback (e1.trans (congrArg M.face h1.symm)), by rw [h1, e2]⟩
    cover := fun x => by
      obtain ⟨f, z, hz, rfl⟩ := L.cover x
      exact ⟨h.faceEquiv.symm f, z, by rw [(hpoly _).1]; simpa using hz, by simp [chart]⟩ },
    hpath⟩

end Layouts

section Drawn

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}

omit [Finite D'] in
/-- The start of a path after a vertex is erased. -/
theorem exists_joinedPath_eq_mul {X : Type*} (M : CombinatorialMapB D V E F) (ι : D' → D) (d : D)
    (c : D → ℝ → X) (x : D') : ∃ s ∈ Icc (1 : ℝ) 2, ∀ t ≤ 1 / 2,
      joinedPath M ι d c x t = c (ι x) (s * t) := by
  by_cases hx : M.vert (M.flip (ι x)) = M.vert d
  · exact ⟨2, by norm_num, fun t ht => by rw [joinedPath, if_pos hx, if_pos ht]⟩
  · exact ⟨1, by norm_num, fun t ht => by rw [joinedPath, if_neg hx, one_mul]⟩

/-- Darts start where they started before a vertex was erased. -/
theorem point_vert_eq_of_joinedPath
    (harc : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = joinedPath M ι d Δ.arc x r) (x : D') :
    Δ'.point (M'.vert x) = Δ.point (M.vert (ι x)) := by
  obtain ⟨s, -, hs⟩ := exists_joinedPath_eq_mul M ι d Δ.arc x
  rw [← Δ'.arc_zero, harc x 0 ⟨le_rfl, zero_le_one⟩, hs 0 (by norm_num), mul_zero, Δ.arc_zero]

/-- A square at another vertex is one after a vertex is erased. -/
theorem IsVertexSquare.eraseVertex {h : ℂ → S} {time place : D → ℝ} {x : D'}
    (H : IsVertexSquare Δ (M.vert (ι x)) h time place) (hd : M.rot (M.rot d) = d)
    (hι : range ι = {d, M.rot d}ᶜ)
    (harc : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = joinedPath M ι d Δ.arc x r) :
    ∃ place', IsVertexSquare Δ' (M'.vert x) h (time ∘ ι) place' := by
  have hpt := point_vert_eq_of_joinedPath harc
  have hv : ∀ {y}, M'.vert y = M'.vert x ↔ M.vert (ι y) = M.vert (ι x) := fun {y} => by
    rw [← Δ'.point_injective.eq_iff, hpt, hpt, Δ.point_injective.eq_iff]
  choose s hs hcurve using exists_joinedPath_eq_mul M ι d Δ.arc
  have hsk : range Δ'.point ⊆ range Δ.point := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨y, rfl⟩ := M'.vert_surjective p
    exact ⟨_, (hpt y).symm⟩
  refine ⟨fun y => place (ι y) / s y, H.disc_comp, H.disc, H.centre.trans (hpt x).symm, ?_,
    fun y hy => H.time_mem _ (hv.1 hy), fun y hy => ?_, fun y hy r hr => ?_, fun z hz hzs => ?_⟩
  · refine subset_antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨?_, _, rfl⟩)
    · rw [hpt, ← H.inter_points]
      exact ⟨hq.1, hsk hq.2⟩
    · rw [hpt]
      exact (H.inter_points.symm ▸ mem_singleton _ : _ ∈ h '' unitSquare ∩ range Δ.point).1
  · have hp := H.place_mem _ (hv.1 hy)
    have h0 : (0 : ℝ) < s y := zero_lt_one.trans_le (hs y).1
    exact ⟨div_pos hp.1 h0, (div_le_self hp.1.le (hs y).1).trans_lt hp.2⟩
  · have hp := H.place_mem _ (hv.1 hy)
    have h0 : (0 : ℝ) < s y := zero_lt_one.trans_le (hs y).1
    have h1 : place (ι y) / s y ≤ place (ι y) := div_le_self hp.1.le (hs y).1
    have h2 : 0 ≤ place (ι y) / s y := (div_pos hp.1 h0).le
    have h3 : place (ι y) / s y * r ≤ 1 / 2 := by nlinarith [hr.1, hr.2, hp.2]
    rw [harc y _ ⟨mul_nonneg h2 hr.1, by linarith⟩, hcurve y _ h3]
    refine Eq.trans ?_ (H.ray _ (hv.1 hy) r hr)
    congr 1
    field_simp
  · have hzs' : h z ∈ Δ.skeleton := by
      rcases hzs with h1 | h1
      · exact .inl (hsk h1)
      · obtain ⟨y, r, hr, e⟩ := mem_iUnion.1 h1
        rw [harc y r hr] at e
        refine .inr (mem_iUnion.2 ?_)
        rw [← e, joinedPath]
        split_ifs with h2 h3
        · exact ⟨_, _, ⟨by linarith [hr.1], by linarith⟩, rfl⟩
        · exact ⟨_, _, ⟨by linarith, by linarith [hr.2]⟩, rfl⟩
        · exact ⟨_, _, hr, rfl⟩
    obtain ⟨a, ha, hza⟩ := H.mem_skeleton z hz hzs'
    have haι : a ∈ range ι := by
      rw [hι]
      intro h1
      have h2 : ι x ∈ ({d, M.rot d} : Set D)ᶜ := hι ▸ mem_range_self x
      exact h2 ((vert_eq_iff_of_rot_rot hd).1 (ha.symm.trans ((vert_eq_iff_of_rot_rot hd).2 h1)))
    obtain ⟨y, rfl⟩ := haι
    exact ⟨y, hv.2 ha, hza⟩

/-- A map drawn as a decomposition without a vertex of valency two is the map with this vertex
erased. -/
theorem isVertexErasure_of_arc_eq [T2Space S] (hd : M.rot (M.rot d) = d) (hd' : M.rot d ≠ d)
    (hf : M.rot d ≠ M.flip d) (hinj : Function.Injective ι) (hι : range ι = {d, M.rot d}ᶜ)
    (harc : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = joinedPath M ι d Δ.arc x r) :
    M.IsVertexErasure M' ι d := by
  have hrot : ∀ x, ι (M'.rot x) = M.rot (ι x) := by
    intro x
    obtain ⟨O, hO, key⟩ := exists_nhds_isCornerLoop Δ (M.vert (ι x)) one_pos
    obtain ⟨O', hO', key'⟩ := exists_nhds_isCornerLoop Δ' (M'.vert x) one_pos
    rw [point_vert_eq_of_joinedPath harc] at hO'
    obtain ⟨h, time, place, H, hmaps⟩ := exists_isVertexSquare Δ _ (Filter.inter_mem hO hO')
    have hsq := unitSquare_subset_ball.trans Metric.ball_subset_closedBall
    obtain ⟨place', H'⟩ := H.eraseVertex hd hι harc
    obtain ⟨span, arc, Hc, -⟩ := key H fun z hz => (hmaps (hsq hz)).1
    obtain ⟨span', arc', Hc', -⟩ := key' H' fun z hz => (hmaps (hsq hz)).2
    have hvι : ∀ {y}, M'.vert y = M'.vert x ↔ M.vert (ι y) = M.vert (ι x) := fun {y} => by
      rw [← Δ'.point_injective.eq_iff, point_vert_eq_of_joinedPath harc,
        point_vert_eq_of_joinedPath harc, Δ.point_injective.eq_iff]
    have hx' : M'.vert (M'.rot x) = M'.vert x := M'.vert_rot_eq x
    have hrot : M.vert (M.rot (ι x)) = M.vert (ι x) := M.vert_rot_eq _
    have hs' : Int.fract (time (ι x) + span' x) = time (ι (M'.rot x)) := Hc'.time_rot x rfl
    have hp' := Hc'.span_mem x rfl
    have hs := Hc.time_rot (ι x) rfl
    have hp := Hc.span_mem (ι x) rfl
    have hle : span (ι x) ≤ span' x := by
      by_contra hlt
      exact Hc.between _ _ rfl (hvι.1 hx') _ ⟨hp'.1, not_le.1 hlt⟩ hs'
    obtain ⟨z, hz⟩ : M.rot (ι x) ∈ range ι := by
      have h1 : ι x ∈ ({d, M.rot d} : Set D)ᶜ := hι ▸ mem_range_self x
      rw [hι]
      rintro (h2 | h2)
      · exact h1 (.inr (M.rot.injective (h2.trans hd.symm)))
      · exact h1 (.inl (M.rot.injective h2))
    have hge : span' x ≤ span (ι x) := by
      by_contra hlt
      refine Hc'.between x z rfl (hvι.2 (by rw [hz, hrot])) _ ⟨hp.1, not_le.1 hlt⟩ ?_
      exact hs.trans (congrArg time hz.symm)
    rw [hle.antisymm hge, hs'] at hs
    exact H.eq_of_time_eq (hvι.1 hx') hrot hs
  have hflip : ∀ x a r, r ∈ Ioo (1 / 2 : ℝ) 1 → joinedPath M ι d Δ.arc x (7 / 8) = Δ.arc a r →
      ι (M'.flip x) = M.flip a := fun x a r hr e => by
    obtain ⟨s, hs, hs'⟩ := exists_joinedPath_eq_mul M ι d Δ.arc (M'.flip x)
    have h1 := Δ'.arc_flip x (1 / 8) (by norm_num)
    rw [harc _ _ (by norm_num), hs' _ (by norm_num), harc _ _ (by norm_num),
      show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, e] at h1
    rcases eq_or_eq_flip_of_arc_eq ⟨by linarith [hr.1], hr.2⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ h1.symm with ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith [hr.1, hs.2]
    · exact h2
  refine ⟨hd, hd', hf, hinj, hι, hrot, fun x h1 h2 => ?_, fun x hx => ?_⟩
  · refine hflip x _ (7 / 8) (by norm_num) ?_
    rw [joinedPath, if_neg fun h3 => ?_]
    rcases (vert_eq_iff_of_rot_rot hd).1 h3 with h4 | h4
    exacts [h1 (by rw [← h4, M.flip_flip]), h2 (by rw [← h4, M.flip_flip])]
  · refine hflip x _ (3 / 4) (by norm_num) ?_
    rw [joinedPath, hx, M.flip_flip, if_pos rfl]
    norm_num

/-- A decomposition without the vertex of a vertex erasure is one again. -/
theorem exists_decomposition_of_isVertexErasure (Δ : CellDecomposition σ M base)
    (h : M.IsVertexErasure M' ι d) (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ Δ' : CellDecomposition σ M' base',
      ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = joinedPath M ι d Δ.arc x r := by
  obtain ⟨L, hL⟩ := exists_layout_of_decomposition Δ
  obtain ⟨L', hL'⟩ := L.exists_eraseVertex h
  obtain ⟨Δ', hΔ'⟩ := L'.exists_decomposition base'
  refine ⟨Δ', fun x r hr => ((hΔ' x r hr).trans (hL' x r hr)).trans ?_⟩
  simp only [joinedPath]
  split_ifs
  · exact hL _ _ ⟨by linarith [hr.1], by linarith⟩
  · exact hL _ _ ⟨by linarith, by linarith [hr.2]⟩
  · exact hL _ _ hr

/-- **Erasing a vertex of a combinatorial map erases a vertex of the decomposition.** Let the map
`M` be that of a cell decomposition of the surface. Then `M'` is `M` with the vertex of `d` erased
exactly when two darts of two different edges start there, `d` and the next one, and `M'` is the map
of the decomposition of the surface without this vertex, whose darts are the others: a dart that
ended at this vertex goes on along the other edge there. -/
theorem isVertexErasure_iff_exists_decomposition [T2Space S] (Δ : CellDecomposition σ M base)
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    M.IsVertexErasure M' ι d ↔ M.rot (M.rot d) = d ∧ M.rot d ≠ d ∧ M.rot d ≠ M.flip d ∧
      Function.Injective ι ∧ range ι = {d, M.rot d}ᶜ ∧ ∃ Δ' : CellDecomposition σ M' base',
        ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, Δ'.arc x r = joinedPath M ι d Δ.arc x r :=
  ⟨fun h => ⟨h.rot_rot, h.rot_ne, h.rot_ne_flip, h.injective, h.range_eq,
    exists_decomposition_of_isVertexErasure Δ h base'⟩,
    fun ⟨h1, h2, h3, hinj, hι, _, harc⟩ => isVertexErasure_of_arc_eq h1 h2 h3 hinj hι harc⟩

end Drawn

end BordismPresentation.StringNets
