import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.HalfTwist.Leaves
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# The half twist of a branch

At a vertex with the children `p₁`, `p₂` the branch at `p₁` is turned half around: flip the edge
above it, turn its first child, flip, turn its second child and flip again. The graph reached is
the old one with the two children exchanged and with renamed edges of the branch, and every
balanced vector is carried along with the names.

## Main results

* `hasHalfTwist`: the half twist of a branch.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph
open Reversal (eq_or_eq_otherEnd)

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E}

omit [DecidableEq E] in
/-- Renaming twice is renaming by the product. -/
theorem conj_conj (Γ : TrivalentRibbonGraph E) (α β : Equiv.Perm (E × Bool)) :
    (Γ.conj α).conj β = Γ.conj (β * α) :=
  eq_of_rot_eq (by simp [TrivalentRibbonGraph.conj, mul_assoc])

/-- The exchange of two ends changes no turn at another vertex. -/
theorem conj_swap_rot {o p q x : E × Bool} (ho : Γ.rot o = p) (hp : Γ.rot p = q) (h₁ : x ≠ o)
    (h₂ : x ≠ p) (h₃ : x ≠ q) : (Γ.conj (Equiv.swap p q)).rot x = Γ.rot x := by
  have h := conj_rot Γ (Equiv.swap p q) x
  rwa [Equiv.swap_apply_of_ne_of_ne h₂ h₃, Equiv.swap_apply_of_ne_of_ne
    (fun e => h₁ (Γ.rot.injective (e.trans ho.symm)))
    fun e => h₂ (Γ.rot.injective (e.trans hp.symm))] at h

variable {d p₁ p₂ q₁ q₂ : E × Bool} {t₁ t₂ : Branch E}

/-- A node is turned when its two children can be turned. -/
theorem hasHalfTwist_node (r₁ : Γ.rot (otherEnd d) = p₁) (r₂ : Γ.rot p₁ = p₂)
    (r₃ : Γ.rot p₂ = otherEnd d) (ht : (Branch.node q₁ q₂ t₁ t₂).Hangs Γ p₁)
    (hs : Branch.Simple p₁ (.node q₁ q₂ t₁ t₂))
    (hd : d.1 ∉ p₁.1 :: (Branch.node q₁ q₂ t₁ t₂).edges)
    (h₂ : p₂.1 ∉ p₁.1 :: (Branch.node q₁ q₂ t₁ t₂).edges)
    (ih : ∀ {Δ : TrivalentRibbonGraph E} {d p₁ p₂ : E × Bool} {t : Branch E},
      t.stems.length < (Branch.node q₁ q₂ t₁ t₂).stems.length → Δ.rot (otherEnd d) = p₁ →
        Δ.rot p₁ = p₂ → Δ.rot p₂ = otherEnd d → t.Hangs Δ p₁ → Branch.Simple p₁ t →
          d.1 ∉ p₁.1 :: t.edges → p₂.1 ∉ p₁.1 :: t.edges → HasHalfTwist Δ d p₁ p₂ t) :
    HasHalfTwist Γ d p₁ p₂ (.node q₁ q₂ t₁ t₂) := by
  obtain ⟨⟨u₁, u₂, u₃⟩, ht₁, ht₂⟩ := ht
  obtain ⟨⟨hs₁, hs₂⟩, ⟨q12, pq₁, pq₂⟩, ⟨pt₁, pt₂⟩, ⟨q₁t₁, q₁t₂⟩, q₂t₁, q₂t₂⟩ := hs.node
  simp only [List.mem_cons, Branch.mem_edges_node, not_or] at hd h₂
  obtain ⟨dp, dq₁, dq₂, dt₁, dt₂⟩ := hd
  obtain ⟨rp, rq₁, rq₂, rt₁, rt₂⟩ := h₂
  have hlen : t₁.stems.length < (Branch.node q₁ q₂ t₁ t₂).stems.length ∧
      t₂.stems.length < (Branch.node q₁ q₂ t₁ t₂).stems.length := by
    simp only [Branch.stems, List.length_cons, List.length_append]
    omega
  have oe : ∀ y : E × Bool, (otherEnd y).1 = y.1 := fun _ => rfl
  -- the first flip
  have hk : ¬ Γ.IsLoop p₁.1 := not_isLoop_of_rot r₂ u₁ rp (Ne.symm pq₁)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := flip_vertices_of_rot hk r₂ r₃ u₁ u₂
  have away₁ : ∀ x : E × Bool, x.1 ≠ p₁.1 → x ≠ p₂ → x ≠ otherEnd d → x ≠ q₁ → x ≠ q₂ →
      (Γ.flip p₁.1).rot x = Γ.rot x := fun x => flip_rot_away r₂ r₃ u₁ u₂
  have off : ∀ {t : Branch E} {e : E}, e ∈ t.edges → ∀ {f : E}, f ∉ t.edges → e ≠ f :=
    fun he _ hf e' => hf (e' ▸ he)
  have ht₁' : t₁.Hangs (Γ.flip p₁.1) q₁ := ht₁.congr
    (away₁ _ (Ne.symm pq₁) (ne_of_fst_ne (Ne.symm rq₁)) (ne_of_fst_ne (Ne.symm dq₁))
      (otherEnd_ne q₁) (ne_of_fst_ne q12))
    fun x hx => away₁ x (off hx pt₁) (ne_of_fst_ne (off hx rt₁)) (ne_of_fst_ne (off hx dt₁))
      (ne_of_fst_ne (off hx q₁t₁)) (ne_of_fst_ne (off hx q₂t₁))
  have ht₂' : t₂.Hangs (Γ.flip p₁.1) q₂ := ht₂.congr
    (away₁ _ (Ne.symm pq₂) (ne_of_fst_ne (Ne.symm rq₂)) (ne_of_fst_ne (Ne.symm dq₂))
      (ne_of_fst_ne (Ne.symm q12)) (otherEnd_ne q₂))
    fun x hx => away₁ x (off hx pt₂) (ne_of_fst_ne (off hx rt₂)) (ne_of_fst_ne (off hx dt₂))
      (ne_of_fst_ne (off hx q₁t₂)) (ne_of_fst_ne (off hx q₂t₂))
  -- the first child is turned
  obtain ⟨w₁, ρ₁, σ₁, hρ₁, fix₁, F₁, V₁⟩ := ih hlen.1 a2 a3 a1 ht₁' hs₁
    (List.not_mem_cons_of_ne_of_not_mem dq₁ dt₁) (List.not_mem_cons_of_ne_of_not_mem pq₁ pt₁)
  have keep₁ : ∀ {x : E × Bool}, x.1 ≠ q₁.1 → x.1 ∉ t₁.edges → ρ₁ x = x := fun h h' =>
    fix₁ _ (List.not_mem_cons_of_ne_of_not_mem h h')
  have sk : ∀ {x : E × Bool}, x.1 ≠ q₁.1 → x.1 ∉ t₁.edges → σ₁ x.1 = x.1 := fun h h' => by
    rw [← hρ₁, keep₁ h h']
  have kp : ρ₁ p₁ = p₁ := keep₁ pq₁ pt₁
  have kc : ρ₁ (otherEnd p₁) = otherEnd p₁ := keep₁ pq₁ pt₁
  have kd : ρ₁ (otherEnd d) = otherEnd d := keep₁ dq₁ dt₁
  have kr : ρ₁ p₂ = p₂ := keep₁ rq₁ rt₁
  have kq : ρ₁ q₂ = q₂ := keep₁ (Ne.symm q12) q₂t₁
  set Δ₂ := (Γ.flip p₁.1).conj (ρ₁ * Equiv.swap q₁ p₁)
  have sw₁ : ∀ y : E × Bool, y ≠ q₁ → y ≠ p₁ → (ρ₁ * Equiv.swap q₁ p₁) y = ρ₁ y := fun y h h' => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h h']
  have rot₂ := conj_rot (Γ.flip p₁.1) (ρ₁ * Equiv.swap q₁ p₁)
  have sq : (ρ₁ * Equiv.swap q₁ p₁) q₁ = p₁ := by simp [kp]
  have sp : (ρ₁ * Equiv.swap q₁ p₁) p₁ = ρ₁ q₁ := by simp
  have sd := (sw₁ (otherEnd d) (ne_of_fst_ne dq₁) (ne_of_fst_ne dp)).trans kd
  have sc := (sw₁ (otherEnd p₁) (ne_of_fst_ne pq₁) (otherEnd_ne p₁)).trans kc
  have sr := (sw₁ p₂ (ne_of_fst_ne rq₁) (ne_of_fst_ne rp)).trans kr
  have sq₂ := (sw₁ q₂ (ne_of_fst_ne (Ne.symm q12)) (ne_of_fst_ne (Ne.symm pq₂))).trans kq
  have b1 : Δ₂.rot (otherEnd d) = p₁ := by
    have h := rot₂ (otherEnd d); rwa [sd, a2, sq] at h
  have b2 : Δ₂.rot p₁ = ρ₁ q₁ := by have h := rot₂ q₁; rwa [sq, a3, sp] at h
  have b3 : Δ₂.rot (ρ₁ q₁) = otherEnd d := by have h := rot₂ p₁; rwa [sp, a1, sd] at h
  have b4 : Δ₂.rot (otherEnd p₁) = q₂ := by have h := rot₂ (otherEnd p₁); rwa [sc, a4, sq₂] at h
  have b5 : Δ₂.rot q₂ = p₂ := by have h := rot₂ q₂; rwa [sq₂, a5, sr] at h
  -- the edges of the renamed first child are new
  have new₁ : ∀ {y : E × Bool}, y.1 ≠ q₁.1 → y.1 ∉ t₁.edges → (ρ₁ q₁).1 ≠ y.1 := fun h h' e =>
    h (σ₁.injective ((hρ₁ q₁).symm.trans e |>.trans (sk h h').symm)).symm
  have nd : (ρ₁ q₁).1 ≠ d.1 := new₁ dq₁ dt₁
  have np : (ρ₁ q₁).1 ≠ p₁.1 := new₁ pq₁ pt₁
  have nr : (ρ₁ q₁).1 ≠ p₂.1 := new₁ rq₁ rt₁
  have nq : (ρ₁ q₁).1 ≠ q₂.1 := new₁ (Ne.symm q12) q₂t₁
  -- the second flip
  have hl : ¬ Δ₂.IsLoop p₁.1 := not_isLoop_of_rot b2 b4 np (Ne.symm pq₂)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := flip_vertices_of_rot hl b2 b3 b4 b5
  have away₃ : ∀ x : E × Bool, x.1 ≠ p₁.1 → x ≠ ρ₁ q₁ → x ≠ otherEnd d → x ≠ q₂ → x ≠ p₂ →
      (Δ₂.flip p₁.1).rot x = Δ₂.rot x := fun x => flip_rot_away b2 b3 b4 b5
  have ht₂'' : (t₂.map ρ₁).Hangs (Δ₂.flip p₁.1) q₂ := by
    have h : t₂.Hangs ((Γ.flip p₁.1).conj (Equiv.swap q₁ p₁)) q₂ := ht₂'.congr
      (conj_swap_rot a2 a3 (ne_of_fst_ne (Ne.symm dq₂)) (ne_of_fst_ne (Ne.symm q12))
        (ne_of_fst_ne (Ne.symm pq₂)))
      fun x hx => conj_swap_rot a2 a3 (ne_of_fst_ne (off hx dt₂)) (ne_of_fst_ne (off hx q₁t₂))
        (ne_of_fst_ne (off hx pt₂))
    have h' := h.map hρ₁
    rw [kq, conj_conj] at h'
    refine h'.congr (away₃ _ (Ne.symm pq₂) (ne_of_fst_ne (Ne.symm nq))
      (ne_of_fst_ne (Ne.symm dq₂)) (otherEnd_ne q₂) (ne_of_fst_ne (Ne.symm rq₂))) fun x hx => ?_
    rw [Branch.edges_map hρ₁] at hx
    obtain ⟨e, he, hxe⟩ := List.mem_map.1 hx
    have ne' : ∀ {y : E × Bool}, y.1 ≠ q₁.1 → y.1 ∉ t₁.edges → y.1 ∉ t₂.edges → x.1 ≠ y.1 :=
      fun h h' h'' e' => h'' (σ₁.injective (hxe.trans e' |>.trans (sk h h').symm) ▸ he)
    exact away₃ x (ne' pq₁ pt₁ pt₂)
      (ne_of_fst_ne fun e' => q₁t₂ (σ₁.injective (hxe.trans e' |>.trans (hρ₁ q₁)) ▸ he))
      (ne_of_fst_ne (ne' dq₁ dt₁ dt₂)) (ne_of_fst_ne (ne' (Ne.symm q12) q₂t₁ q₂t₂))
      (ne_of_fst_ne (ne' rq₁ rt₁ rt₂))
  have hs₂' : Branch.Simple q₂ (t₂.map ρ₁) := by
    have h := hs₂.map hρ₁
    rwa [kq] at h
  have notin : ∀ {y : E × Bool}, y.1 ≠ q₁.1 → y.1 ∉ t₁.edges → y.1 ∉ t₂.edges →
      y.1 ∉ (t₂.map ρ₁).edges := fun h h' h'' hy => by
    rw [Branch.edges_map hρ₁] at hy
    obtain ⟨e, he, he'⟩ := List.mem_map.1 hy
    exact h'' (σ₁.injective (he'.trans (sk h h').symm) ▸ he)
  -- the second child is turned
  obtain ⟨w₂, ρ₂, σ₂, hρ₂, fix₂, F₂, V₂⟩ := ih
    (by rw [(Branch.stems_map hρ₁).1, List.length_map]; exact hlen.2) c2 c3 c1 ht₂'' hs₂'
    (List.not_mem_cons_of_ne_of_not_mem dq₂ (notin dq₁ dt₁ dt₂))
    (List.not_mem_cons_of_ne_of_not_mem pq₂ (notin pq₁ pt₁ pt₂))
  have keep₂ : ∀ {x : E × Bool}, x.1 ≠ q₂.1 → x.1 ∉ (t₂.map ρ₁).edges → ρ₂ x = x := fun h h' =>
    fix₂ _ (List.not_mem_cons_of_ne_of_not_mem h h')
  have lp : ρ₂ p₁ = p₁ := keep₂ pq₂ (notin pq₁ pt₁ pt₂)
  have lc : ρ₂ (otherEnd p₁) = otherEnd p₁ := keep₂ pq₂ (notin pq₁ pt₁ pt₂)
  have ld : ρ₂ (otherEnd d) = otherEnd d := keep₂ dq₂ (notin dq₁ dt₁ dt₂)
  have lr : ρ₂ p₂ = p₂ := keep₂ rq₂ (notin rq₁ rt₁ rt₂)
  have lq : ρ₂ (ρ₁ q₁) = ρ₁ q₁ := keep₂ nq fun hy => by
    rw [Branch.edges_map hρ₁] at hy
    obtain ⟨e, he, he'⟩ := List.mem_map.1 hy
    exact q₁t₂ (σ₁.injective (he'.trans (hρ₁ q₁)) ▸ he)
  set Δ₄ := (Δ₂.flip p₁.1).conj (ρ₂ * Equiv.swap q₂ p₁)
  have sw₂ : ∀ y : E × Bool, y ≠ q₂ → y ≠ p₁ → (ρ₂ * Equiv.swap q₂ p₁) y = ρ₂ y := fun y h h' => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h h']
  have rot₄ := conj_rot (Δ₂.flip p₁.1) (ρ₂ * Equiv.swap q₂ p₁)
  have tq : (ρ₂ * Equiv.swap q₂ p₁) q₂ = p₁ := by simp [lp]
  have tp : (ρ₂ * Equiv.swap q₂ p₁) p₁ = ρ₂ q₂ := by simp
  have td := (sw₂ (otherEnd d) (ne_of_fst_ne dq₂) (ne_of_fst_ne dp)).trans ld
  have tc := (sw₂ (otherEnd p₁) (ne_of_fst_ne pq₂) (otherEnd_ne p₁)).trans lc
  have tr := (sw₂ p₂ (ne_of_fst_ne rq₂) (ne_of_fst_ne rp)).trans lr
  have tq₁ := (sw₂ (ρ₁ q₁) (ne_of_fst_ne nq) (ne_of_fst_ne np)).trans lq
  have e2 : Δ₄.rot p₁ = ρ₂ q₂ := by have h := rot₄ q₂; rwa [tq, c3, tp] at h
  have e3 : Δ₄.rot (ρ₂ q₂) = otherEnd d := by have h := rot₄ p₁; rwa [tp, c1, td] at h
  have e4 : Δ₄.rot (otherEnd p₁) = p₂ := by have h := rot₄ (otherEnd p₁); rwa [tc, c4, tr] at h
  have e5 : Δ₄.rot p₂ = ρ₁ q₁ := by have h := rot₄ p₂; rwa [tr, c5, tq₁] at h
  have nq₂ : (ρ₂ q₂).1 ≠ p₁.1 := fun e => pq₂ (σ₂.injective
    ((hρ₂ q₂).symm.trans e |>.trans ((congrArg Prod.fst lp).symm.trans (hρ₂ p₁)))).symm
  -- the third flip
  have hm : ¬ Δ₄.IsLoop p₁.1 := not_isLoop_of_rot e2 e4 nq₂ rp
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_vertices_of_rot hm e2 e3 e4 e5
  have away₅ : ∀ x : E × Bool, x.1 ≠ p₁.1 → x ≠ ρ₂ q₂ → x ≠ otherEnd d → x ≠ p₂ → x ≠ ρ₁ q₁ →
      (Δ₄.flip p₁.1).rot x = Δ₄.rot x := fun x => flip_rot_away e2 e3 e4 e5
  have hρ : ∀ x, ((ρ₂ * ρ₁) x).1 = (σ₂ * σ₁) x.1 := fun x => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρ₂, hρ₁]
  refine ⟨p₁.1 :: (w₁ ++ p₁.1 :: (w₂ ++ [p₁.1])), ρ₂ * ρ₁, σ₂ * σ₁, hρ, fun x hx => ?_, ?_,
    fun v hv hbal => ?_⟩
  · simp only [List.mem_cons, Branch.mem_edges_node, not_or] at hx
    obtain ⟨-, x1, x2, x3, x4⟩ := hx
    rw [Equiv.Perm.mul_apply, keep₁ x1 x3, keep₂ x2 (notin x1 x3 x4)]
  · simp only [flips_cons, flips_append, flips_nil, F₁, F₂]
    refine eq_conj_of_rot fun x => ?_
    have P₁ : (ρ₂ * ρ₁ * Equiv.swap p₁ p₂) p₁ = p₂ := by simp [kr, lr]
    have P₂ : (ρ₂ * ρ₁ * Equiv.swap p₁ p₂) p₂ = p₁ := by simp [kp, lp]
    have Px : ∀ y : E × Bool, y ≠ p₁ → y ≠ p₂ →
        (ρ₂ * ρ₁ * Equiv.swap p₁ p₂) y = ρ₂ (ρ₁ y) := fun y h h' => by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h h']
    have Pd : (ρ₂ * ρ₁ * Equiv.swap p₁ p₂) (otherEnd d) = otherEnd d := by
      rw [Px (otherEnd d) (ne_of_fst_ne dp) (fun e => Γ.rot_ne p₂ (r₃.trans e)), kd, ld]
    have Pc : (ρ₂ * ρ₁ * Equiv.swap p₁ p₂) (otherEnd p₁) = otherEnd p₁ := by
      rw [Px _ (otherEnd_ne p₁) (ne_of_fst_ne (Ne.symm rp)), kc, lc]
    have Pq₁ : (ρ₂ * ρ₁ * Equiv.swap p₁ p₂) q₁ = ρ₁ q₁ := by
      rw [Px _ (ne_of_fst_ne (Ne.symm pq₁)) (ne_of_fst_ne (Ne.symm rq₁)), lq]
    have Pq₂ : (ρ₂ * ρ₁ * Equiv.swap p₁ p₂) q₂ = ρ₂ q₂ := by
      rw [Px _ (ne_of_fst_ne (Ne.symm pq₂)) (ne_of_fst_ne (Ne.symm rq₂)), kq]
    by_cases x1 : x = p₁
    · rw [x1, r₂, P₁, P₂]; exact f3
    by_cases x2 : x = p₂
    · rw [x2, r₃, P₂, Pd]; exact f1
    by_cases x3 : x = otherEnd d
    · rw [x3, r₁, Pd, P₁]; exact f2
    by_cases x4 : x = otherEnd p₁
    · rw [x4, u₁, Pc, Pq₁]; exact f4
    by_cases x5 : x = q₁
    · rw [x5, u₂, Pq₁, Pq₂]; exact f5
    by_cases x6 : x = q₂
    · rw [x6, u₃, Pq₂, Pc]; exact f6
    have xp : x.1 ≠ p₁.1 := fun e => (eq_or_eq_otherEnd e).elim x1 x4
    have y2 : Γ.rot x ≠ p₂ := fun h => x1 (Γ.rot.injective (h.trans r₂.symm))
    have y1 : Γ.rot x ≠ p₁ := fun h => x3 (Γ.rot.injective (h.trans r₁.symm))
    have y5 : Γ.rot x ≠ q₁ := fun h => x4 (Γ.rot.injective (h.trans u₁.symm))
    have y6 : Γ.rot x ≠ q₂ := fun h => x5 (Γ.rot.injective (h.trans u₂.symm))
    rw [Px x x1 x2, Px _ y1 y2]
    have g₁ : (Γ.flip p₁.1).rot x = Γ.rot x := away₁ x xp x2 x3 x5 x6
    have g₂ : Δ₂.rot (ρ₁ x) = ρ₁ (Γ.rot x) := by
      have h := rot₂ x
      rwa [sw₁ x x5 x1, g₁, sw₁ _ y5 y1] at h
    have edge₁ : (ρ₁ x).1 ≠ p₁.1 := fun e => xp (σ₁.injective
      ((hρ₁ x).symm.trans e |>.trans (sk (x := p₁) pq₁ pt₁).symm))
    have img₁ : ∀ {y z : E × Bool}, ρ₁ y = z → x ≠ y → ρ₁ x ≠ z := fun h hne e =>
      hne (ρ₁.injective (e.trans h.symm))
    have img₁' : ∀ {y z : E × Bool}, ρ₁ y = z → Γ.rot x ≠ y → ρ₁ (Γ.rot x) ≠ z := fun h hne e =>
      hne (ρ₁.injective (e.trans h.symm))
    have g₃ : (Δ₂.flip p₁.1).rot (ρ₁ x) = ρ₁ (Γ.rot x) :=
      (away₃ _ edge₁ (img₁ rfl x5) (img₁ kd x3) (img₁ kq x6) (img₁ kr x2)).trans g₂
    have g₄ : Δ₄.rot (ρ₂ (ρ₁ x)) = ρ₂ (ρ₁ (Γ.rot x)) := by
      have h := rot₄ (ρ₁ x)
      rwa [sw₂ _ (img₁ kq x6) (img₁ kp x1), g₃, sw₂ _ (img₁' kq y6) (img₁' kp y1)] at h
    have img₂ : ∀ {y z : E × Bool}, ρ₂ y = z → ρ₁ x ≠ y → ρ₂ (ρ₁ x) ≠ z := fun h hne e =>
      hne (ρ₂.injective (e.trans h.symm))
    have edge₂ : (ρ₂ (ρ₁ x)).1 ≠ p₁.1 := fun e => edge₁ (σ₂.injective
      ((hρ₂ _).symm.trans e |>.trans ((congrArg Prod.fst lp).symm.trans (hρ₂ p₁))))
    exact (away₅ _ edge₂ (img₂ rfl (img₁ kq x6)) (img₂ ld (img₁ kd x3)) (img₂ lr (img₁ kr x2))
      (img₂ lq (img₁ rfl x5))).trans g₄
  · obtain ⟨⟨hN, hle⟩, hb₁, hb₂⟩ := hbal
    set v₁ := tropAFlip Γ p₁.1 v with hv₁
    have o₁ : ∀ {e : E}, e ≠ p₁.1 → v₁ e = v e := fun h => tropAFlip_of_ne _ _ _ _ h
    have k₁ : v₁ p₁.1 = v q₁.1 := by
      rw [hv₁, tropAFlip_apply_self hk r₂ r₃ u₁ u₂, oe, ← hN]
      omega
    have hlegs : ∀ {q : E × Bool} {t : Branch E}, t.Hangs Γ q →
        p₂.1 ∉ t.edges → q₁.1 ∉ t.edges → ∀ h ∈ t.legs, v₁ h.1 = v h.1 := by
      intro q t htq hp2 hq1 h hh
      refine o₁ fun e => ?_
      have hmem : (Γ.rot h).1 ∈ t.edges := List.mem_append_right _ (htq.rot_legs hh)
      rcases eq_or_eq_otherEnd e with rfl | rfl
      · rw [r₂] at hmem; exact hp2 hmem
      · rw [u₁] at hmem; exact hq1 hmem
    have bal₁ : t₁.Balanced v₁ q₁ := hb₁.congr (o₁ (Ne.symm pq₁))
      (fun e he => o₁ (off he pt₁)) (hlegs ht₁ rt₁ q₁t₁)
    have bal₂ : t₂.Balanced v₁ q₂ := hb₂.congr (o₁ (Ne.symm pq₂))
      (fun e he => o₁ (off he pt₂)) (hlegs ht₂ rt₂ q₁t₂)
    have T₁ := V₁ v₁ (by rw [o₁ (Ne.symm pq₁), o₁ dp, k₁]; omega) bal₁
    set v₂ : E → ℤ := fun e => v₁ (σ₁.symm e)
    have val₂ : ∀ y : E × Bool, v₂ (ρ₁ y).1 = v₁ y.1 := fun y => by simp [v₂, hρ₁]
    have o₂ : ∀ {y : E × Bool}, ρ₁ y = y → v₂ y.1 = v₁ y.1 := fun h => by
      rw [← val₂]
      rw [h]
    have k₂ : tropAFlip Δ₂ p₁.1 v₂ = v₂ := by
      funext e
      by_cases he : e = p₁.1
      · subst he
        rw [tropAFlip_apply_self hl b2 b3 b4 b5, val₂, o₂ kq, o₂ kd, o₂ kr, o₂ kp, oe, k₁,
          o₁ (Ne.symm pq₁), o₁ (Ne.symm pq₂), o₁ dp, o₁ rp, ← hN]
        omega
      · exact tropAFlip_of_ne _ _ _ _ he
    have bal₂' : (t₂.map ρ₁).Balanced v₂ q₂ := by
      have h := bal₂.map hρ₁
      rwa [kq] at h
    have hd₂ : v₂ d.1 = v d.1 := (o₂ (y := otherEnd d) kd).trans (o₁ dp)
    have hp₁' : v₂ p₁.1 = v q₁.1 := (o₂ kp).trans k₁
    have hq₂ : v₂ q₂.1 = v q₂.1 := (o₂ kq).trans (o₁ (Ne.symm pq₂))
    have T₂ := V₂ v₂ (by rw [hq₂, hd₂, hp₁', ← hN]; omega) bal₂'
    set v₄ : E → ℤ := fun e => v₂ (σ₂.symm e)
    have val₄ : ∀ y : E × Bool, v₄ (ρ₂ y).1 = v₂ y.1 := fun y => by simp [v₄, hρ₂]
    have o₄ : ∀ {y : E × Bool}, ρ₂ y = y → v₄ y.1 = v₂ y.1 := fun h => by
      rw [← val₄]
      rw [h]
    simp only [tropAChart, tropAChart_append, F₁, F₂, ← hv₁, T₁, k₂, T₂]
    funext e
    by_cases he : e = p₁.1
    · subst he
      rw [tropAFlip_apply_self hm e2 e3 e4 e5, val₄, o₄ lq, o₄ lp, o₄ ld, o₄ lr, val₂, hq₂,
        hp₁', oe, hd₂, o₁ (Ne.symm pq₁), o₂ kr, o₁ rp, ← hN]
      have : (σ₂ * σ₁).symm p₁.1 = p₁.1 := by
        rw [Equiv.symm_apply_eq, ← hρ p₁, Equiv.Perm.mul_apply, kp, lp]
      rw [this]
      omega
    · rw [tropAFlip_of_ne _ _ _ _ he]
      have : (σ₂ * σ₁).symm e = σ₁.symm (σ₂.symm e) := by
        simp [Equiv.symm_apply_eq]
      rw [this]
      refine o₁ fun e' => he ?_
      rw [← this, Equiv.symm_apply_eq, ← hρ p₁, Equiv.Perm.mul_apply, kp, lp] at e'
      exact e'

/-- **The half twist of a branch.** -/
theorem hasHalfTwist {t : Branch E} (r₁ : Γ.rot (otherEnd d) = p₁)
    (r₂ : Γ.rot p₁ = p₂) (r₃ : Γ.rot p₂ = otherEnd d) (ht : t.Hangs Γ p₁)
    (hs : Branch.Simple p₁ t) (hd : d.1 ∉ p₁.1 :: t.edges) (h₂ : p₂.1 ∉ p₁.1 :: t.edges) :
    HasHalfTwist Γ d p₁ p₂ t := by
  induction hn : t.stems.length using Nat.strong_induction_on generalizing Γ d p₁ p₂ t with
  | _ n ih =>
    subst hn
    cases t with
    | loop l => exact hasHalfTwist_loop r₁ r₂ r₃ ht (hs.2 _ (List.mem_cons_self ..)) hd h₂
    | band a b h => exact hasHalfTwist_band r₁ r₂ r₃ ht (hs.2 _ (List.mem_cons_self ..)) hd h₂
    | node q₁ q₂ t₁ t₂ =>
      exact hasHalfTwist_node r₁ r₂ r₃ ht hs hd h₂
        fun hlt a b c e f g i => ih _ hlt a b c e f g i rfl

end ConjectureProofs.FGDuality.Cut
