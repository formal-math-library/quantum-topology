import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Adjacent
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Relabel
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Values
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.HalfTwist

/-!
# The rotations away from the sibling

A half twist exchanges the two children of a node and renames the edges of a branch; on the
classes it acts by the renaming. After it a rotation away from the sibling is an adjacent one.

## Main results

* `IsFrame.exists_twist`: the frame after the half twist at a node.
* `IsFrame.canRotate_left_far`, `IsFrame.canRotate_right_far`: the two rotations.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {L : List (E × E)} {T : List (Tree E)}

/-- Balance passes to sums. -/
theorem Branch.Balanced.add {v w : E → ℤ} {t : Branch E} {d : E × Bool} (hv : t.Balanced v d)
    (hw : t.Balanced w d) : t.Balanced (v + w) d := by
  induction t generalizing d with
  | loop l => trivial
  | band a b h =>
    obtain ⟨v1, v2⟩ := hv
    obtain ⟨w1, w2⟩ := hw
    exact ⟨by simp [v1, w1], by simp only [Pi.add_apply]; omega⟩
  | node x y tx ty ihx ihy =>
    obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hv
    obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hw
    exact ⟨⟨by simp [v1, w1], by simp only [Pi.add_apply]; omega⟩, ihx v3 w3, ihy v4 w4⟩

/-- Balance passes to non-negative multiples. -/
theorem Branch.Balanced.smul {c : ℤ} (hc : 0 ≤ c) {v : E → ℤ} {t : Branch E} {d : E × Bool}
    (hv : t.Balanced v d) : t.Balanced (c • v) d := by
  induction t generalizing d with
  | loop l => trivial
  | band a b h =>
    obtain ⟨v1, v2⟩ := hv
    exact ⟨by simp [v1], by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith⟩
  | node x y tx ty ihx ihy =>
    obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hv
    exact ⟨⟨by simp [v1], by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith⟩, ihx v3, ihy v4⟩

/-- The zero vector is balanced. -/
theorem Branch.balanced_zero (t : Branch E) (d : E × Bool) : t.Balanced (0 : E → ℤ) d := by
  induction t generalizing d with
  | loop l => trivial
  | band a b h => simp [Branch.Balanced]
  | node x y tx ty ihx ihy => exact ⟨by simp, ihx x, ihy y⟩

/-- The parts of a part of a list of trees. -/
theorem parts_subset {f : E × Bool} {s : Branch E} (h : (f, s) ∈ parts T) :
    ∀ p ∈ s.parts f, p ∈ parts T := by
  obtain ⟨c, hc, h⟩ := mem_parts.1 h
  intro p hp
  refine mem_parts.2 ⟨c, hc, ?_⟩
  rcases List.mem_append.1 h with h | h
  exacts [List.mem_append_left _ (Branch.parts_trans h hp),
    List.mem_append_right _ (Branch.parts_trans h hp)]

variable [DecidableEq E]

/-- A child with its branch is a simple branch. -/
theorem IsFrame.simple_part {N : (E → ℤ) → Prop} (hF : IsFrame Γ L T N) {f : E × Bool}
    {s : Branch E} (hs : (f, s) ∈ parts T) : Branch.Simple f s := by
  obtain ⟨-, hb, hf⟩ := hF.part hs
  refine ⟨hF.nodup_part hs, fun e he h => hb.not_isOffBands h ?_⟩
  rcases List.mem_cons.1 he with rfl | he
  exacts [hf, hb.isOffBands he]

variable [Fintype E] {N : (E → ℤ) → Prop}

/-- **The half twist at a node of a frame.** It leads to a frame with the renamed classes, in
which a part with the node is replaced by the renamed branch with the node turned. -/
theorem IsFrame.exists_twist (hF : IsFrame Γ L T N) {q x y : E × Bool} {tx ty : Branch E}
    (hs : (q, Branch.node x y tx ty) ∈ parts T) {f : E × Bool} {S S' : Branch E}
    (hS : (f, S) ∈ parts T) (hq : (q, Branch.node x y tx ty) ∈ S.parts f)
    (hS' : S'.Hangs (Γ.conj (Equiv.swap x y)) f) (hL : S'.OnBands L)
    (hst : S'.stems.Perm S.stems) (hvec : S'.vec = S.vec)
    (hpv : ∀ p ∈ S.parts f, ∃ p' ∈ S'.parts f, p'.2.vec = p.2.vec) :
    ∃ (w : List E) (ρ : Equiv.Perm (E × Bool)) (σ : Equiv.Perm E) (T' : List (Tree E)),
      (∀ z, (ρ z).1 = σ z.1) ∧
      IsFrame (flips Γ w) (L.map fun p => (σ p.1, σ p.2)) T'
        (fun g => ∃ h, N h ∧ tropAChart Γ h w = g) ∧
      (∀ z ∈ classes L T, (fun e => z (σ.symm e)) ∈
        classes (L.map fun p => (σ p.1, σ p.2)) T') ∧
      (ρ f, S'.map ρ) ∈ parts T' ∧
      ∀ v : E → ℤ, v x.1 = max (v q.1) (v y.1) → tx.Balanced v x →
        tropAChart Γ v w = fun e => v (σ.symm e) := by
  obtain ⟨⟨⟨u1, u2, u3⟩, gx, -⟩, ⟨⟨ox, oy⟩, lx, -⟩, oq⟩ := hF.part hs
  obtain ⟨hx, -⟩ := hF.children_mem_parts hs
  have hn := hF.nodup_part hs
  simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
    List.nodup_append] at hn
  obtain ⟨⟨qx, qy, qtx, -⟩, ⟨xy, -, -⟩, ⟨ytx, -⟩, -, -, -⟩ := hn
  have out : ∀ {e : E}, IsOffBands L e → e ≠ x.1 → e ∉ tx.stems → e ∉ x.1 :: tx.edges := by
    intro e he h1 h2 h
    rcases List.mem_cons.1 h with h | h
    · exact h1 h
    · rcases List.mem_append.1 h with h | h
      exacts [h2 h, lx.not_isOffBands h he]
  obtain ⟨w, ρ, σ, hρ, -, hfl, hch⟩ := hasHalfTwist u1 u2 u3 gx (hF.simple_part hx)
    (out oq qx qtx) (out oy (Ne.symm xy) ytx)
  obtain ⟨A₁, A₂, c, hF₁, hfS, hiff⟩ := hF.degree_values.exists_tree_of_mem_parts hS
  obtain ⟨gS, lS, -⟩ := hF.part hS
  obtain ⟨q0, x0, y0⟩ := Branch.node_spec gS lS hq
  obtain ⟨T₁, hT₁, hnew, hold, hband⟩ := hF₁.exists_replace hfS hS' hL hst hvec
    (fun z hz hz' => conj_swap_rot u1 u2
      (fun e => q0.elim (fun e' => hz' (e' ▸ e)) fun h => hz ((congrArg Prod.fst e :) ▸ h))
      (fun e => hz (e ▸ x0)) fun e => hz (e ▸ y0)) fun h hh _ => hh
  have hmem : ∀ p ∈ S'.parts f, p ∈ parts T₁ := hnew
  have hcl : ∀ z ∈ classes L T, z ∈ classes L T₁ := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      rcases hold p ((hiff p).2 hp) with h | ⟨-, h⟩
      · obtain ⟨p', hp', e⟩ := hpv p h
        exact List.mem_append_left _ (List.mem_map.2 ⟨p', hmem p' hp', e⟩)
      · exact h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact (hband p hp).2
  obtain ⟨hT', hparts, hcl'⟩ := hT₁.map (N' := fun g => ∃ h, N h ∧ tropAChart Γ h w = g) hρ
    fun v ⟨hv, hsh, hb, hnode⟩ => ⟨v, hv, by
      obtain ⟨h1, h2⟩ := hnode q x y tx ty hs
      refine hch v (by rw [h2, ← h1, max_self]) (hF.balanced_of hx
        (fun q a b A B h => ?_) hb fun p _ => by simp [hsh])
      obtain ⟨k1, k2⟩ := hnode q a b A B (parts_subset hx _ h)
      exact ⟨k1, k2.le⟩⟩
  rw [conj_conj, ← hfl] at hT'
  refine ⟨w, ρ, σ, T₁.map (Tree.map ρ), hρ, hT', fun z hz => hcl' z (hcl z hz), ?_, hch⟩
  rw [hparts]
  exact List.mem_map.2 ⟨_, hmem _ (Branch.self_mem_parts hL), rfl⟩

omit [Fintype E] in
/-- A rotation after a chart change that renames the vectors of a cone is a rotation. -/
theorem canRotate_of_renaming {K : (E → ℤ) → Prop} (hK₀ : K 0)
    (hKadd : ∀ u v, K u → K v → K (u + v)) (hKsmul : ∀ (c : ℤ) u, 0 ≤ c → K u → K (c • u))
    {w : List E} {σ : Equiv.Perm E} {L₂ : List (E × E)} {T₂ : List (Tree E)} {d r : E → ℤ}
    (hch : ∀ v, K v → tropAChart Γ v w = fun e => v (σ.symm e)) (hr : K r)
    (hK : ∀ z ∈ classes L T, z ≠ d → K z)
    (hmap : ∀ z ∈ classes L T, (fun e => z (σ.symm e)) ∈ classes L₂ T₂)
    (hrot : CanRotate (flips Γ w) L₂ T₂ (fun g => ∃ h, N h ∧ tropAChart Γ h w = g)
      (fun e => d (σ.symm e)) (fun e => r (σ.symm e))) :
    CanRotate Γ L T N d r := by
  obtain ⟨u, L', T', hT', hlin, hmem⟩ := hrot
  have hKX : ∀ z, (z = r ∨ (z ∈ classes L T ∧ z ≠ d)) → K z :=
    fun z hz => hz.elim (fun e => e ▸ hr) fun h => hK z h.1 h.2
  have himg : ∀ z, (z = r ∨ (z ∈ classes L T ∧ z ≠ d)) →
      (tropAChart Γ z w = fun e => r (σ.symm e)) ∨
        (tropAChart Γ z w ∈ classes L₂ T₂ ∧ tropAChart Γ z w ≠ fun e => d (σ.symm e)) := by
    intro z hz
    rw [hch z (hKX z hz)]
    refine hz.imp (fun e => by rw [e]) fun ⟨h1, h2⟩ => ⟨hmap z h1, fun h => h2 (funext fun e => ?_)⟩
    simpa using congrFun h (σ e)
  refine ⟨w ++ u, L', T', fun N' hN' => ?_, fun P hP c hc => ?_, fun z hz => ?_⟩
  · rw [flips_append]
    refine hT' N' fun g hg => ?_
    obtain ⟨h, hh, rfl⟩ := hg
    rw [← tropAChart_append]
    exact hN' h hh
  · have hsum : K (∑ i, c i • P.get i) := Finset.sum_induction _ K hKadd hK₀ fun i _ =>
      hKsmul _ _ (hc i) (hKX _ (hP _ (List.get_mem P i)))
    have hfst : tropAChart Γ (∑ i, c i • P.get i) w = ∑ i, c i • tropAChart Γ (P.get i) w := by
      rw [hch _ hsum]
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hch _ (hKX _ (hP _ (List.get_mem P i)))]
    set φ := fun z => tropAChart Γ z w
    set e := finCongr (List.length_map (f := φ) (as := P))
    have hget : ∀ j, (P.map φ).get j = φ (P.get (e j)) := fun j => by simp [e]
    have key := hlin (P.map φ)
      (fun z hz => by
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
        exact himg z' (hP z' hz'))
      (fun j => c (e j)) fun j => hc _
    simp only [hget] at key
    rw [e.sum_comp fun i => c i • φ (P.get i),
      e.sum_comp fun i => c i • tropAChart (flips Γ w) (φ (P.get i)) u] at key
    rw [tropAChart_append, hfst, key]
    exact Finset.sum_congr rfl fun i _ => by rw [tropAChart_append]
  · rw [tropAChart_append]
    exact hmem _ (himg z hz)

namespace IsFrame

variable {q x y a b : E × Bool} {A B C tx ty : Branch E}

/-- **The rotation of a first child away from its sibling**: a half twist at the child, then the
adjacent rotation. -/
theorem canRotate_left_far (hF : IsFrame Γ L T N)
    (hp : (q, Branch.node x y (.node a b A B) ty) ∈ parts T) :
    CanRotate Γ L T N (Branch.node a b A B).vec ((2 : ℤ) • Pi.single a.1 1 + A.vec +
      (Branch.node x y (.node a b A B) ty).vec - (Branch.node a b A B).vec) := by
  obtain ⟨⟨⟨u1, u2, u3⟩, gx, gy⟩, ⟨⟨ox, oy⟩, lx, ly⟩, oq⟩ := hF.part hp
  obtain ⟨hx, -⟩ := hF.children_mem_parts hp
  obtain ⟨ha, -⟩ := hF.children_mem_parts hx
  obtain ⟨⟨oa, ob⟩, lA, lB⟩ := lx
  obtain ⟨⟨w1, w2, w3⟩, gA, gB⟩ := gx
  have hnX := hF.nodup_part hx
  have hnA := hF.nodup_part ha
  have hnP := hF.nodup_part hp
  have hn := hnP
  simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
    List.nodup_append] at hn
  obtain ⟨⟨qx, qy, ⟨qa, qb, qA, qB⟩, qty⟩, ⟨xy, ⟨xa, xb, xA, xB⟩, xty⟩,
    ⟨⟨ya, yb, yA, yB⟩, yty⟩, ⟨⟨ab, aA, aB⟩, ⟨bA, bB⟩, nA, nB, dAB⟩, nty, dis⟩ := hn
  have sw : ∀ z : E × Bool, z.1 ≠ a.1 → z.1 ≠ b.1 → z ≠ otherEnd x →
      (Γ.conj (Equiv.swap a b)).rot z = Γ.rot z := fun z h1 h2 h0 =>
    conj_swap_rot w1 w2 h0 (fun e => h1 (congrArg Prod.fst e :))
      fun e => h2 (congrArg Prod.fst e :)
  -- the parent after the twist
  have hparent : (Branch.node x y (.node b a B A) ty).Hangs (Γ.conj (Equiv.swap a b)) q := by
    refine ⟨⟨(sw (otherEnd q) qa qb (fun e => qx (congrArg Prod.fst e :))).trans u1,
      (sw x xa xb (otherEnd_ne x).symm).trans u2,
      (sw y ya yb fun e => Ne.symm xy (congrArg Prod.fst e :)).trans u3⟩,
      Branch.hangs_exchange (L := L) ⟨⟨w1, w2, w3⟩, gA, gB⟩ ⟨⟨oa, ob⟩, lA, lB⟩ ox hnX, ?_⟩
    refine Branch.hangs_conj_swap (o := otherEnd x) w1 w2 gy ly ⟨ox, oa, ob⟩
      ⟨fun e => Ne.symm xy (congrArg Prod.fst e :), fun e => ya (congrArg Prod.fst e :),
        fun e => yb (congrArg Prod.fst e :)⟩ ⟨xty, fun h => dis _ (Or.inl rfl) _ h rfl,
        fun h => dis _ (Or.inr (Or.inl rfl)) _ h rfl⟩
  obtain ⟨w, ρ, σ, T', hρ, hT', hcl, hnew, hch⟩ := hF.exists_twist hx hp
    (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)) hparent
    ⟨⟨ox, oy⟩, ⟨⟨ob, oa⟩, lB, lA⟩, ly⟩
    (List.perm_iff_count.2 fun e => by
      simp only [Branch.stems, List.count_cons, List.count_append]; omega)
    (by simp only [Branch.vec]; abel) fun p h => by
      simp only [Branch.parts, List.mem_cons, List.mem_append, or_and_right, exists_or,
        exists_eq_left] at h ⊢
      rcases h with rfl | (rfl | h | h) | h
      · exact Or.inl (by simp only [Branch.vec]; abel)
      · exact Or.inr (Or.inl (Or.inl (by simp only [Branch.vec]; abel)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨p, h, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨p, h, rfl⟩)))
      · exact Or.inr (Or.inr ⟨p, h, rfl⟩)
  have hrot := hT'.canRotate_left hnew
  refine canRotate_of_renaming
    (K := fun v => v b.1 ≤ v a.1 ∧ v x.1 = v a.1 ∧ A.Balanced v a)
    ⟨le_rfl, rfl, A.balanced_zero a⟩
    (fun u v ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ =>
      ⟨by simp only [Pi.add_apply]; omega, by simp [h2, k2], h3.add k3⟩)
    (fun c u hc ⟨h1, h2, h3⟩ => ⟨by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith,
      by simp [h2], h3.smul hc⟩)
    (fun v ⟨h1, h2, h3⟩ => hch v (by rw [h2, max_eq_left h1]) h3) ?_ (fun z hz hne => ?_) hcl ?_
  · -- the new class
    have hA := (List.nodup_cons.1 hnA).2
    have hX := (List.nodup_cons.1 hnX).2
    have hP := (List.nodup_cons.1 hnP).2
    have lX : (Branch.node a b A B).OnBands L := ⟨⟨oa, ob⟩, lA, lB⟩
    have lP : (Branch.node x y (.node a b A B) ty).OnBands L := ⟨⟨ox, oy⟩, lX, ly⟩
    set r := (2 : ℤ) • Pi.single a.1 1 + A.vec + (Branch.node x y (.node a b A B) ty).vec -
      (Branch.node a b A B).vec with hr
    have ra : r a.1 = 2 := by
      simp [hr, vec_eq_zero lA oa aA, vec_eq_two lP hP (e := a.1) (by simp [Branch.stems]),
        vec_eq_two lX hX (e := a.1) (by simp [Branch.stems])]
    have rb : r b.1 = 0 := by
      simp [hr, Ne.symm ab, vec_eq_zero lA ob bA,
        vec_eq_two lP hP (e := b.1) (by simp [Branch.stems]),
        vec_eq_two lX hX (e := b.1) (by simp [Branch.stems])]
    have rx : r x.1 = 2 := by
      simp [hr, xa, vec_eq_zero lA ox xA, vec_eq_two lP hP (e := x.1) (by simp [Branch.stems]),
        vec_eq_zero lX ox (List.nodup_cons.1 hnX).1]
    have rA : ∀ e ∈ A.stems, r e = 2 := fun e he => by
      have hea : e ≠ a.1 := fun h => aA (h ▸ he)
      simp [hr, hea, vec_eq_two lA hA he,
        vec_eq_two lP hP (e := e) (by simp [Branch.stems, he]),
        vec_eq_two lX hX (e := e) (by simp [Branch.stems, he])]
    refine ⟨by rw [ra, rb]; decide, by rw [ra, rx], hF.balanced_of ha (fun f m n M M' h => ?_)
      (fun p hp' => ?_) fun p hp' => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := Branch.node_spec gA lA h
      rw [rA _ h1, rA _ h2]
      refine ⟨rfl, ?_⟩
      rcases h0 with rfl | h0
      exacts [ra.le, (rA _ h0).le]
    · simp [hr, Ne.symm (oa p hp').1, Ne.symm (oa p hp').2,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands lA hp').1,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands lP hp').1,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands lX hp').1]
    · refine le_of_eq ?_
      rw [hr, shear_sub, shear_add, shear_add, shear_smul,
        (shear_children ⟨⟨w1, w2, w3⟩, gA, gB⟩).1, shear_vec gA, shear_vec (hF.part hp).1,
        shear_vec (hF.part hx).1]
      simp [tie, Ne.symm (ox p hp').1, Ne.symm (oy p hp').1, Ne.symm (oa p hp').1,
        Ne.symm (ob p hp').1]
  · obtain ⟨h1, -, h3⟩ := hF.class_values hz hx
    refine ⟨h1.ge, (h3 hne), hF.balanced_of ha (fun f m n M M' h => ?_)
      (fun p hp' => hF.band_values hz hp') fun p hp' => hF.shear_class_nonpos hz hp'⟩
    obtain ⟨k1, k2, -⟩ := hF.class_values hz (parts_subset ha _ h)
    exact ⟨k1, k2⟩
  · convert hrot using 2 <;>
      simp [Branch.vec, Branch.vec_map hρ, hρ, single_apply_symm] <;> ring

/-- **The rotation of a second child away from its sibling**: a half twist at the parent, then
the adjacent rotation. -/
theorem canRotate_right_far (hF : IsFrame Γ L T N)
    (hp : (q, Branch.node x y tx (.node a b B C)) ∈ parts T) :
    CanRotate Γ L T N (Branch.node a b B C).vec ((2 : ℤ) • Pi.single b.1 1 + C.vec +
      (Branch.node x y tx (.node a b B C)).vec - (Branch.node a b B C).vec) := by
  obtain ⟨⟨-, gx, gy⟩, lP, oq⟩ := hF.part hp
  obtain ⟨hx, hy⟩ := hF.children_mem_parts hp
  obtain ⟨⟨ox, oy⟩, lx, lY⟩ := id lP
  obtain ⟨⟨oa, ob⟩, lB, lC⟩ := id lY
  obtain ⟨w1, gB, gC⟩ := id gy
  have hnP := hF.nodup_part hp
  have hnY := hF.nodup_part hy
  have hn := hnP
  simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
    List.nodup_append] at hn
  obtain ⟨⟨qx, qy, qtx, qa, qb, qB, qC⟩, ⟨xy, xtx, xa, xb, xB, xC⟩, ⟨ytx, ya, yb, yB, yC⟩,
    ntx, ⟨⟨ab, aB, aC⟩, ⟨bB, bC⟩, nB, nC, dBC⟩, dis⟩ := hn
  obtain ⟨w, ρ, σ, T', hρ, hT', hcl, hnew, hch⟩ := hF.exists_twist hp hp
    (Branch.self_mem_parts lP) (Branch.hangs_exchange (hF.part hp).1 lP oq hnP)
    ⟨⟨oy, ox⟩, lY, lx⟩
    (List.perm_iff_count.2 fun e => by
      simp only [Branch.stems, List.count_cons, List.count_append]; omega)
    (by simp only [Branch.vec]; abel) fun p h => by
      simp only [Branch.parts, List.mem_cons, List.mem_append, or_and_right, exists_or,
        exists_eq_left] at h ⊢
      rcases h with rfl | h | rfl | h | h
      · exact Or.inl (by simp only [Branch.vec]; abel)
      · exact Or.inr (Or.inr ⟨p, h, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨p, h, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨p, h, rfl⟩)))
  have hrot := hT'.canRotate_left hnew
  refine canRotate_of_renaming
    (K := fun v => v x.1 = v y.1 ∧ v q.1 ≤ v x.1 ∧ tx.Balanced v x)
    ⟨rfl, le_rfl, tx.balanced_zero x⟩
    (fun u v ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ =>
      ⟨by simp [h1, k1], by simp only [Pi.add_apply]; omega, h3.add k3⟩)
    (fun c u hc ⟨h1, h2, h3⟩ => ⟨by simp [h1],
      by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith, h3.smul hc⟩)
    (fun v ⟨h1, h2, h3⟩ => hch v (by rw [← h1, max_eq_right h2]) h3) ?_ (fun z hz _ => ?_) hcl ?_
  · -- the new class
    have hP := (List.nodup_cons.1 hnP).2
    set r := (2 : ℤ) • Pi.single b.1 1 + C.vec + (Branch.node x y tx (.node a b B C)).vec -
      (Branch.node a b B C).vec with hr
    have rq : r q.1 = 0 := by
      simp [hr, qb, vec_eq_zero lC oq qC, vec_eq_zero lP oq (List.nodup_cons.1 hnP).1,
        vec_eq_zero lY oq (show q.1 ∉ (Branch.node a b B C).stems by simp [Branch.stems, *])]
    have two : ∀ e, IsOffBands L e → e ∈ (Branch.node x y tx (.node a b B C)).stems →
        e ∉ (Branch.node a b B C).stems → r e = 2 := fun e he h1 h2 => by
      have h3 : e ≠ b.1 ∧ e ∉ C.stems := by
        simp only [Branch.stems, List.mem_cons, List.mem_append, not_or] at h2
        exact ⟨h2.2.1, h2.2.2.2⟩
      simp [hr, h3.1, vec_eq_zero lC he h3.2, vec_eq_two lP hP h1, vec_eq_zero lY he h2]
    have rx : r x.1 = 2 := two _ ox (by simp [Branch.stems]) (by simp [Branch.stems, *])
    have ry : r y.1 = 2 := two _ oy (by simp [Branch.stems]) (List.nodup_cons.1 hnY).1
    have rtx : ∀ e ∈ tx.stems, r e = 2 := fun e he =>
      two _ (lx.isOffBands he) (by simp [Branch.stems, he]) fun h =>
        dis e he e (by simpa [Branch.stems] using h) rfl
    refine ⟨by rw [rx, ry], by rw [rx, rq]; decide, hF.balanced_of hx (fun f m n M M' h => ?_)
      (fun p hp' => ?_) fun p hp' => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := Branch.node_spec gx lx h
      rw [rtx _ h1, rtx _ h2]
      refine ⟨rfl, ?_⟩
      rcases h0 with rfl | h0
      exacts [rx.le, (rtx _ h0).le]
    · simp [hr, Ne.symm (ob p hp').1, Ne.symm (ob p hp').2,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands lC hp').1,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands lP hp').1,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands lY hp').1]
    · refine le_of_eq ?_
      rw [hr, shear_sub, shear_add, shear_add, shear_smul, (shear_children gy).2, shear_vec gC,
        shear_vec (hF.part hp).1, shear_vec gy]
      simp [tie, Ne.symm (ox p hp').1, Ne.symm (oy p hp').1, Ne.symm (oa p hp').1,
        Ne.symm (ob p hp').1]
  · obtain ⟨h1, h2, -⟩ := hF.class_values hz hp
    refine ⟨h1, h2, hF.balanced_of hx (fun f m n M M' h => ?_)
      (fun p hp' => hF.band_values hz hp') fun p hp' => hF.shear_class_nonpos hz hp'⟩
    obtain ⟨k1, k2, -⟩ := hF.class_values hz (parts_subset hx _ h)
    exact ⟨k1, k2⟩
  · convert hrot using 2 <;> simp [Branch.vec, Branch.vec_map hρ, hρ, single_apply_symm]
    ring

end IsFrame

end ConjectureProofs.FGDuality.Cut
