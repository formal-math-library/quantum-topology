import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Flip
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Moves

/-!
# The adjacent rotations

A node below another one can be rotated towards its sibling by the flip at the edge above it, and
a node at the root both ways by the choice of another root.

## Main results

* `IsFrame.canRotate_left`, `IsFrame.canRotate_right`: one flip.
* `IsFrame.canRotate_root`: both rotations at the root.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E} {L : List (E × E)}
  {T : List (Tree E)} {N : (E → ℤ) → Prop}

/-- The flip of the `A`-coordinates is linear on non-negative combinations of vectors whose shears
at the flipped edge have one sign. -/
theorem tropAFlip_sum_of_sign {k : E} {ι : Type*} [Fintype ι] {c : ι → ℤ}
    (hc : ∀ i, 0 ≤ c i) {v : ι → E → ℤ}
    (hv : (∀ i, 0 ≤ shear Γ (v i) k) ∨ ∀ i, shear Γ (v i) k ≤ 0) :
    tropAFlip Γ k (∑ i, c i • v i) = ∑ i, c i • tropAFlip Γ k (v i) := by
  by_cases hk : Γ.IsLoop k
  · simp only [tropAFlip_of_isLoop Γ k hk]
  have hs : shear Γ (∑ i, c i • v i) k = ∑ i, c i * shear Γ (v i) k := by
    simp only [shear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : ∀ w : E → ℤ, (∀ i, tropAFlip Γ k (v i) = Function.update (v i) k
      (pairing (v i) w - v i k)) → tropAFlip Γ k (∑ i, c i • v i) =
      Function.update (∑ i, c i • v i) k (pairing (∑ i, c i • v i) w - (∑ i, c i • v i) k) →
      tropAFlip Γ k (∑ i, c i • v i) = ∑ i, c i • tropAFlip Γ k (v i) := by
    intro w h1 h2
    rw [h2]
    funext e
    simp only [h1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases he : e = k
    · subst he
      simp only [Function.update_self, pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
      rw [Finset.sum_comm]
    · simp [Function.update_of_ne he]
  rcases hv with hv | hv
  · exact key _ (fun i => tropAFlip_eq_update_afterEnds Γ k hk _ (hv i))
      (tropAFlip_eq_update_afterEnds Γ k hk _
        (hs ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hv i)))
  · exact key _ (fun i => tropAFlip_eq_update_beforeEnds Γ k hk _ (hv i))
      (tropAFlip_eq_update_beforeEnds Γ k hk _
        (hs ▸ Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (hv i)))

/-- A flip at which the classes other than `d` and the class `r` have shears of one sign. -/
theorem canRotate_of_flip {k : E} {d r : E → ℤ} {T' : List (Tree E)}
    (hT : IsFrame (Γ.flip k) L T' fun h' => ∃ h, N h ∧ tropAFlip Γ k h = h')
    (hr : shear Γ r k = 0 ∧ tropAFlip Γ k r ∈ classes L T')
    (hsign : (∀ v ∈ classes L T, v ≠ d → 0 ≤ shear Γ v k) ∨
      ∀ v ∈ classes L T, v ≠ d → shear Γ v k ≤ 0)
    (hmem : ∀ v ∈ classes L T, v ≠ d → tropAFlip Γ k v ∈ classes L T') :
    CanRotate Γ L T N d r := by
  refine ⟨[k], L, T', fun N' hN' => hT.mono fun x ⟨h, hh, e⟩ => e ▸ hN' h hh,
    fun P hP c hc => ?_, ?_⟩
  · refine tropAFlip_sum_of_sign hc ?_
    refine hsign.imp (fun h i => ?_) fun h i => ?_ <;>
      rcases hP _ (List.get_mem P i) with e | ⟨h1, h2⟩
    exacts [(e ▸ hr.1).ge, h _ h1 h2, (e ▸ hr.1).le, h _ h1 h2]
  · rintro x (rfl | ⟨h1, h2⟩)
    exacts [hr.2, hmem x h1 h2]

/-- **The rotation of a first child towards its sibling**: the flip at the edge above it. -/
theorem IsFrame.canRotate_left (hF : IsFrame Γ L T N) {q x y a b : E × Bool}
    {A B ty : Branch E} (hp : (q, Branch.node x y (.node a b A B) ty) ∈ parts T) :
    CanRotate Γ L T N (Branch.node a b A B).vec ((2 : ℤ) • Pi.single b.1 1 + B.vec +
      (Branch.node x y (.node a b A B) ty).vec - (Branch.node a b A B).vec) := by
  obtain ⟨T', hT', hold, hnew⟩ := hF.exists_flip_left
    (N' := fun h' => ∃ h, N h ∧ tropAFlip Γ x.1 h = h') hp fun h hh => ⟨h, hh, rfl⟩
  refine canRotate_of_flip hT' (hnew _ (by simp only [Branch.vec]; module))
    (Or.inl fun v hv hne => (hold v hv hne).2.1) fun v hv hne => ?_
  rw [(hold v hv hne).2.2]
  exact (hold v hv hne).1

/-- **The rotation of a second child towards its sibling**: the flip at the edge above it. -/
theorem IsFrame.canRotate_right (hF : IsFrame Γ L T N) {q x y a b : E × Bool}
    {tx B C : Branch E} (hp : (q, Branch.node x y tx (.node a b B C)) ∈ parts T) :
    CanRotate Γ L T N (Branch.node a b B C).vec ((2 : ℤ) • Pi.single a.1 1 + B.vec +
      (Branch.node x y tx (.node a b B C)).vec - (Branch.node a b B C).vec) := by
  obtain ⟨T', hT', hold, hnew⟩ := hF.exists_flip_right
    (N' := fun h' => ∃ h, N h ∧ tropAFlip Γ y.1 h = h') hp fun h hh => ⟨h, hh, rfl⟩
  refine canRotate_of_flip hT' (hnew _ (by simp only [Branch.vec]; module))
    (Or.inr fun v hv hne => (hold v hv hne).2.1) fun v hv hne => ?_
  rw [(hold v hv hne).2.2]
  exact (hold v hv hne).1

omit [Fintype E] in
/-- A node on the left of a root edge. -/
theorem IsFrame.canRotate_root_left {T₁ T₂ : List (Tree E)} {c : Tree E}
    (hF : IsFrame Γ L (T₁ ++ c :: T₂) N) {a b : E × Bool} {A B : Branch E}
    (hc : c.left = .node a b A B) :
    CanRotate Γ L (T₁ ++ c :: T₂) N (Branch.node a b A B).vec
        ((2 : ℤ) • Pi.single a.1 1 + A.vec + c.outer - (Branch.node a b A B).vec) ∧
      CanRotate Γ L (T₁ ++ c :: T₂) N (Branch.node a b A B).vec
        ((2 : ℤ) • Pi.single b.1 1 + B.vec + c.outer - (Branch.node a b A B).vec) := by
  obtain ⟨⟨Ts, hTs, holds, hnews⟩, Tr, hTr, holdr, hnewr⟩ := hF.exists_reroot hc
  have stay : ∀ {T' : List (Tree E)} {r : E → ℤ}, IsFrame Γ L T' N →
      (∀ v ∈ classes L (T₁ ++ c :: T₂), v ≠ c.left.vec → v ∈ classes L T') →
      r ∈ classes L T' → CanRotate Γ L (T₁ ++ c :: T₂) N (Branch.node a b A B).vec r := by
    intro T' r h hold hnew
    refine ⟨[], L, T', fun N' hN' => h.mono hN', fun P _ c _ => rfl, ?_⟩
    rintro x (rfl | ⟨h1, h2⟩)
    exacts [hnew, hold x h1 (hc ▸ h2)]
  have ho : (otherEnd c.root).1 = c.root.1 := rfl
  constructor
  · rw [show (2 : ℤ) • Pi.single a.1 1 + A.vec + c.outer - (Branch.node a b A B).vec =
      (Branch.node (otherEnd c.root) a c.right A).vec by
        simp only [Tree.outer, hc, Branch.vec, ho]; module]
    exact stay hTr holdr hnewr
  · rw [show (2 : ℤ) • Pi.single b.1 1 + B.vec + c.outer - (Branch.node a b A B).vec =
      (Branch.node b (otherEnd c.root) B c.right).vec by
        simp only [Tree.outer, hc, Branch.vec, ho]; module]
    exact stay hTs holds hnews

omit [Fintype E] in
/-- **Both rotations of a node at the root.** -/
theorem IsFrame.canRotate_root (hF : IsFrame Γ L T N) {c : Tree E} (hcT : c ∈ T)
    {a b : E × Bool} {A B : Branch E}
    (hc : Branch.node a b A B = c.left ∨ Branch.node a b A B = c.right) :
    CanRotate Γ L T N (Branch.node a b A B).vec
        ((2 : ℤ) • Pi.single a.1 1 + A.vec + c.outer - (Branch.node a b A B).vec) ∧
      CanRotate Γ L T N (Branch.node a b A B).vec
        ((2 : ℤ) • Pi.single b.1 1 + B.vec + c.outer - (Branch.node a b A B).vec) := by
  obtain ⟨T₁, T₂, rfl⟩ := List.append_of_mem hcT
  rcases hc with hc | hc
  · exact hF.canRotate_root_left hc.symm
  · set c' : Tree E := ⟨otherEnd c.root, c.right, c.left⟩
    have houter : c'.outer = c.outer := add_right_comm _ _ _
    have hiff : ∀ x, x ∈ classes L (T₁ ++ c' :: T₂) ↔ x ∈ classes L (T₁ ++ c :: T₂) := fun x => by
      refine List.Perm.mem_iff ((List.Perm.map _ ?_).append_right _)
      simp only [parts, List.flatMap_append, List.flatMap_cons]
      refine (List.Perm.append_right _ ?_).append_left _
      show List.Perm (c'.left.parts c'.root ++ c'.right.parts (otherEnd c'.root)) _
      simp only [c', otherEnd_otherEnd_eq]
      exact List.perm_append_comm
    have move : ∀ {d r : E → ℤ}, CanRotate Γ L (T₁ ++ c' :: T₂) N d r →
        CanRotate Γ L (T₁ ++ c :: T₂) N d r := by
      rintro d r ⟨u, L', T', h1, h2, h3⟩
      have e : {x | x = r ∨ (x ∈ classes L (T₁ ++ c' :: T₂) ∧ x ≠ d)} =
          {x | x = r ∨ (x ∈ classes L (T₁ ++ c :: T₂) ∧ x ≠ d)} :=
        Set.ext fun x => or_congr_right (and_congr_left' (hiff x))
      exact ⟨u, L', T', h1, e ▸ h2, fun x hx => h3 x (hx.imp_right fun h => ⟨(hiff x).2 h.1, h.2⟩)⟩
    obtain ⟨h1, h2⟩ := IsFrame.canRotate_root_left (c := c') hF.swap hc.symm
    rw [houter] at h1 h2
    exact ⟨move h1, move h2⟩

end ConjectureProofs.FGDuality.Cut
