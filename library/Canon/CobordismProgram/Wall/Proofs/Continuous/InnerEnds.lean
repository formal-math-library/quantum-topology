import Canon.CobordismProgram.Wall.Proofs.Continuous.WallRoom

/-!
# Smooth end points with room along the wall

A roomy family with room along the wall, smooth on some faces and with smooth outer end points,
deforms to one all of whose end points are smooth by moving the inner ones less than its room, so
that it keeps crossing the wall inside the cuts.

## Main results

* `CobordismProgram.Wall.exists_wallInnerEnds`
-/

open Set Filter HigherBord
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Wall

variable {n d m l : ℕ} {k : Fin d → ℕ} {F : Finset (Fin (l + 1))}
  {v : ExtSimplex l → FamilyMember d m k}

/-- Strictly increasing finitely many numbers form an open condition. -/
theorem isOpen_setOfPred_strictMono (r : ℕ) : IsOpen {x : Fin r → ℝ | StrictMono x} := by
  simp only [StrictMono, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply a) (continuous_apply b)

/-- A roomy family with room along the wall and smooth outer end points deforms, by moving inner
end points within the room, to one with all end points smooth. -/
theorem exists_wallInnerEnds (hv : IsMemberFamily n v) (hr : IsRoomyFamily v) (hw : IsWallRoomy v)
    (hF : IsSmoothOnFaces n F v)
    (hout : ∀ i, ExtSimplex.IsSmooth (fun s ↦ (v s).lo i 0) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).hi i (Fin.last (k i))) :
    ∃ W : ExtSimplex l × I → FamilyMember d m k, IsMemberFamily n W ∧ (∀ s, W (s, 0) = v s) ∧
      IsRoomyFamily (fun s ↦ W (s, 1)) ∧ IsWallRoomy W ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).hi i j) ∧
      (∀ q, (W q).part = (v q.1).part) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨ε, hε⟩ := exists_continuous_room hr hw
  obtain ⟨G, rfl⟩ := hv
  -- end points near the old ones, the outer ones kept
  let f : ExtSimplex l →
      (∀ i, Fin (k i + 1) → ℝ) × (∀ i, Fin (k i + 1) → ℝ) :=
    fun s ↦ ((G.member s).lo, (G.member s).hi)
  have hf : Continuous f := (continuous_pi fun i ↦ continuous_pi fun j ↦
    (G.grid.lo i j).continuous).prodMk
      (continuous_pi fun i ↦ continuous_pi fun j ↦ (G.grid.hi i j).continuous)
  let lo' : ExtSimplex l ×
      ((∀ i, Fin (k i + 1) → ℝ) × (∀ i, Fin (k i + 1) → ℝ)) → ∀ i, Fin (k i + 1) → ℝ := fun p i j ↦
    if j = 0 then (f p.1).1 i j else p.2.1 i j
  let hi' : ExtSimplex l ×
      ((∀ i, Fin (k i + 1) → ℝ) × (∀ i, Fin (k i + 1) → ℝ)) → ∀ i, Fin (k i + 1) → ℝ := fun p i j ↦
    if j = Fin.last (k i) then (f p.1).2 i j else p.2.2 i j
  have hlo' : ∀ i j, Continuous fun p ↦ lo' p i j := fun i j ↦ by
    simp only [lo']
    split_ifs <;> fun_prop
  have hhi' : ∀ i j, Continuous fun p ↦ hi' p i j := fun i j ↦ by
    simp only [hi']
    split_ifs <;> fun_prop
  let U : Set (ExtSimplex l ×
      ((∀ i, Fin (k i + 1) → ℝ) × (∀ i, Fin (k i + 1) → ℝ))) := {p | dist p.2 (f p.1) < ε p.1 / 2} ∩
    {p | ∀ i, StrictMono (lo' p i) ∧ StrictMono (hi' p i) ∧ ∀ j, lo' p i j < hi' p i j}
  have hU : IsOpen U := by
    refine (isOpen_lt (continuous_snd.dist (hf.comp continuous_fst))
      ((ε.continuous.comp continuous_fst).div_const 2)).inter ?_
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isOpen_iInter_of_finite fun i ↦
      ((isOpen_setOfPred_strictMono _).preimage (continuous_pi (hlo' i))).inter
        (((isOpen_setOfPred_strictMono _).preimage (continuous_pi (hhi' i))).inter
          (isOpen_iInter_of_finite fun j ↦ isOpen_lt (hlo' i j) (hhi' i j)))
  have hfU : ∀ s, (s, f s) ∈ U := fun s ↦ by
    refine ⟨by simp [half_pos (hε s).1], fun i ↦ ?_⟩
    simp only [lo', hi', ite_self]
    exact ⟨(hr.1 s i).1, (hr.1 s i).2, fun j ↦ G.grid.lo_lt_hi i j s⟩
  obtain ⟨g, hg, hgF, hseg⟩ := exists_smooth_approximation_faces F hf (fun j hj γ hγ hγj ↦
    (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun t ↦
      (contDiff_endpoint_comp hF hj hγ hγj i t).1).prodMk
    (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun t ↦
      (contDiff_endpoint_comp hF hj hγ hγj i t).2)) hU hfU
  let c : ExtSimplex l × I → ExtSimplex l ×
      ((∀ i, Fin (k i + 1) → ℝ) × (∀ i, Fin (k i + 1) → ℝ)) :=
    fun q ↦ (q.1, f q.1 + (q.2 : ℝ) • (g q.1 - f q.1))
  have hg' : Continuous g := continuous_of_isSmooth hg
  have hc : Continuous c := by fun_prop
  have hcU : ∀ q, c q ∈ U := fun q ↦ hseg q.1 q.2 q.2.2
  let W : ExtSimplex l × I → FamilyMember d m k :=
    fun q ↦ ⟨lo' (c q), hi' (c q), (G.member q.1).part⟩
  -- the moved intervals lie within half the room of the old ones
  have hnear : ∀ q i j {x δ : ℝ}, x ∈ Icc ((W q).lo i j - δ) ((W q).hi i j + δ) →
      δ ≤ ε q.1 / 2 → x ∈ Icc ((G.member q.1).lo i j - ε q.1) ((G.member q.1).hi i j + ε q.1) := by
    intro q i j x δ hx hδ
    have hd : dist (c q).2 (f q.1) < ε q.1 / 2 := (hcU q).1
    rw [Prod.dist_eq, max_lt_iff] at hd
    have h₁ : dist ((c q).2.1 i j) ((f q.1).1 i j) < ε q.1 / 2 :=
      ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ i)).trans_lt hd.1
    have h₂ : dist ((c q).2.2 i j) ((f q.1).2 i j) < ε q.1 / 2 :=
      ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ i)).trans_lt hd.2
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    simp only [W, lo', hi', mem_Icc] at hx
    simp only [f, c] at h₁ h₂ hx ⊢
    constructor
    · have := hx.1
      split_ifs at this <;> linarith [(hε q.1).1]
    · have := hx.2
      split_ifs at this <;> linarith [(hε q.1).1]
  have hroom : ∀ q₀, ∃ δ > 0, ∀ᶠ q in 𝓝 q₀, (W q).Cuts δ ∧ CutsWall (W q) δ := fun q₀ ↦ by
    refine ⟨ε q₀.1 / 4, by linarith [(hε q₀.1).1], ?_⟩
    filter_upwards [(ε.continuous.comp continuous_fst).continuousAt.eventually_const_lt
      (show ε q₀.1 / 2 < ε q₀.1 by linarith [(hε q₀.1).1])] with q hq
    have hle : ε q₀.1 / 4 ≤ ε q.1 / 2 := by simp only [Function.comp_apply] at hq; linarith
    exact ⟨fun β e he i j hj ↦ (hε q.1).2.1 β e he i j (hnear q i j hj hle),
      fun e he h0 i j hj ↦ (hε q.1).2.2 e he h0 i j (hnear q i j hj hle)⟩
  let grid : ParamGrid k (ExtSimplex l × I) :=
    { lo := fun i j ↦ ⟨fun q ↦ (W q).lo i j, (hlo' i j).comp hc⟩
      hi := fun i j ↦ ⟨fun q ↦ (W q).hi i j, (hhi' i j).comp hc⟩
      lo_lt_hi := fun i j q ↦ ((hcU q).2 i).2.2 j
      monotone_lo := fun i q ↦ ((hcU q).2 i).1.monotone
      monotone_hi := fun i q ↦ ((hcU q).2 i).2.1.monotone }
  let G₁ := G.pull (⟨Prod.fst, continuous_fst⟩ : C(ExtSimplex l × I, ExtSimplex l))
  have hbox : grid.box = G₁.grid.box := by
    ext q
    simp [ParamGrid.box, grid, W, lo', hi', f, c, G₁, ParamFamily.pull, ParamGrid.pull,
      ParamFamily.member]
  have hW : IsMemberFamily n W := by
    refine ⟨⟨grid, G₁.part, fun β ↦ ?_, G₁.disjoint⟩, rfl⟩
    obtain ⟨N, hN⟩ := G₁.isFamily β
    refine ⟨N, { hN with
      mem_box := fun p hp ↦ hbox ▸ hN.mem_box p hp
      isClosed := fun p hp hb ↦ hN.isClosed p hp (hbox ▸ hb)
      submersive := fun p hp i j hj ↦ ?_ }⟩
    obtain ⟨δ, hδ, hev⟩ := hroom p.2
    exact hev.self_of_nhds.1 β p.1 hp i j
      ⟨(sub_le_self _ hδ.le).trans hj.1, hj.2.trans (le_add_of_nonneg_right hδ.le)⟩
  have hcfix : ∀ s (t : I), t = 0 ∨ g s = f s → W (s, t) = G.member s := fun s t h ↦ by
    have hcs : c (s, t) = (s, f s) := by rcases h with rfl | h <;> simp [c, *]
    ext <;> simp [W, hcs, lo', hi', f]
  refine ⟨W, hW, fun s ↦ hcfix s 0 (Or.inl rfl),
    ⟨fun s i ↦ ⟨((hcU (s, 1)).2 i).1, ((hcU (s, 1)).2 i).2.1⟩, fun s₀ ↦ ?_⟩,
    fun q₀ ↦ (hroom q₀).imp fun _ h ↦ ⟨h.1, h.2.mono fun _ hq ↦ hq.2⟩, fun i j ↦ ?_,
    fun q ↦ rfl, fun j hj s t hs ↦ hcfix s t (Or.inr (hgF j hj s hs))⟩
  · obtain ⟨δ, hδ, hev⟩ := hroom (s₀, 1)
    exact ⟨δ, hδ, (((Continuous.prodMk_left (1 : I)).tendsto s₀).eventually hev).mono
      fun _ h ↦ h.1⟩
  · obtain ⟨g₀, hg₀, hgg⟩ := hg
    constructor
    · by_cases hj : j = 0
      · subst hj
        simpa [W, lo', f, c] using (hout i).1
      · simp only [W, lo', c, hj, if_false]
        exact ⟨fun x ↦ (g₀ x).1 i j, contDiff_pi.1 (contDiff_pi.1 hg₀.fst i) j,
          fun s ↦ by simp [hgg]⟩
    · by_cases hj : j = Fin.last (k i)
      · subst hj
        simpa [W, hi', f, c] using (hout i).2
      · simp only [W, hi', c, hj, if_false]
        exact ⟨fun x ↦ (g₀ x).2 i j, contDiff_pi.1 (contDiff_pi.1 hg₀.snd i) j,
          fun s ↦ by simp [hgg]⟩

end CobordismProgram.Wall
