/-
The tangles in the cells of a state of a drawn lollipop tree with subdivided loops.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.WindowCells
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.Places

/-!
# States of drawn trees

Let a banded graph with subdivided loops be drawn as two trees over an edge, its discs in the boxes
and its strips read upwards.  A state with the diagram of a loop on the first half and the straight
one on the second is then in every box a joining without turnbacks and in every strip below the cut
the tangle of its diagram.

## Main results

* `Canon.BHMVPlanar.hasBodyTangles_of_state`, `Canon.BHMVPlanar.hasRootTangle_of_state`
-/

noncomputable section

open Set Function Sum
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE g : ℕ}
  {G : _root_.Skein.StripGraph F nV nE} {G₂ : _root_.Skein.StripGraph F (nV + g) (nE + g)}
  {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE} {slot : Fin nE → Bool → Fin 3}
  {rev : Fin nE → Bool} {X Y : Fin nV → ℝ} {η τ : ℝ} {ψ : F → ℝ × ℝ}
  (hI : LollipopIncidence ends loop slot)
  (hrev : ∀ e b, G.ends e b = ends e (xor b (rev e)))
  (hd₀ : ∀ v, G₂.disc (Fin.castAdd g v) = G.disc v)
  (h₀ : ∀ e, e ∉ range loop → (∀ b, G₂.ends (Fin.castAdd g e) b = Fin.castAdd g (G.ends e b)) ∧
    G₂.strip (Fin.castAdd g e) = G.strip e)
  (h₁ : ∀ i, (G₂.ends (Fin.castAdd g (loop i)) false = Fin.castAdd g (G.ends (loop i) false) ∧
    G₂.ends (Fin.castAdd g (loop i)) true = Fin.natAdd nV i ∧
    G₂.strip (Fin.castAdd g (loop i)) = fun q => G.strip (loop i) (τ * q.1, q.2)) ∧
    G₂.ends (Fin.natAdd nE i) false = Fin.natAdd nV i ∧
    G₂.ends (Fin.natAdd nE i) true = Fin.castAdd g (G.ends (loop i) false) ∧
    G₂.strip (Fin.natAdd nE i) = fun q => G.strip (loop i) (1 - τ + τ * q.1, q.2))

include hI hrev in
omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Both ends of a loop are at its vertex. -/
theorem ends_loop_eq (i : Fin g) (b : Bool) : G.ends (loop i) b = ends (loop i) false := by
  rw [hrev]
  cases xor b (rev (loop i))
  · rfl
  · exact ((hI.ends_eq_iff _).2 ⟨i, rfl⟩).symm

include hI hrev h₀ h₁ in
omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The half edges at an old vertex of a subdivided graph. -/
theorem halfEdge_old_cases {v : Fin nV} {q : Fin (nE + g) × Bool}
    (hq : q ∈ G₂.halfEdges (Fin.castAdd g v)) :
    (∃ e b, e ∉ range loop ∧ q = (Fin.castAdd g e, b) ∧ ends e (xor b (rev e)) = v) ∨
      ∃ i, ends (loop i) false = v ∧
        (q = (Fin.castAdd g (loop i), false) ∨ q = (Fin.natAdd nE i, true)) := by
  obtain ⟨e, b⟩ := q
  replace hq : G₂.ends e b = Fin.castAdd g v := (Finset.mem_filter.1 hq).2
  induction e using Fin.addCases with
  | left e =>
    by_cases he : e ∈ range loop
    · obtain ⟨i, rfl⟩ := he
      cases b
      · rw [(h₁ i).1.1, Fin.castAdd_inj, ends_loop_eq hI hrev] at hq
        exact .inr ⟨i, hq, .inl rfl⟩
      · rw [(h₁ i).1.2.1] at hq
        exact absurd (congrArg Fin.val hq) (by simp; omega)
    · rw [(h₀ e he).1, Fin.castAdd_inj, hrev] at hq
      exact .inl ⟨e, b, he, rfl, hq⟩
  | right i =>
    cases b
    · rw [(h₁ i).2.1] at hq
      exact absurd (congrArg Fin.val hq) (by simp; omega)
    · rw [(h₁ i).2.2.1, Fin.castAdd_inj, ends_loop_eq hI hrev] at hq
      exact .inr ⟨i, hq, .inr rfl⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
include h₁ in
/-- The halves of a loop cover its legs. -/
theorem image_loop_halves (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) (i : Fin g) :
    G₂.strip (Fin.castAdd g (loop i)) '' stripSquare =
        G.strip (loop i) '' (Icc 0 τ ×ˢ Icc (-1 : ℝ) 1) ∧
      G₂.strip (Fin.natAdd nE i) '' stripSquare =
        G.strip (loop i) '' (Icc (1 - τ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have key : ∀ o : ℝ, (fun q : ℝ × ℝ => (o + τ * q.1, q.2)) '' stripSquare =
      Icc o (o + τ) ×ˢ Icc (-1 : ℝ) 1 := fun o => by
    rw [stripSquare, show (fun q : ℝ × ℝ => (o + τ * q.1, q.2)) =
      Prod.map (fun t => o + τ * t) id from rfl, prodMap_image_prod, image_id]
    congr 1
    rw [show (fun t => o + τ * t) = (fun t => o + t) ∘ (fun t => τ * t) from rfl, image_comp,
      image_mul_left_Icc' hτ.1, image_const_add_Icc]
    simp
  constructor
  · rw [(h₁ i).1.2.2, show (fun q : ℝ × ℝ => G.strip (loop i) (τ * q.1, q.2)) =
        G.strip (loop i) ∘ fun q => (0 + τ * q.1, q.2) from funext fun q => by simp,
      image_comp, key]
    simp
  · rw [(h₁ i).2.2.2, show (fun q : ℝ × ℝ => G.strip (loop i) (1 - τ + τ * q.1, q.2)) =
        G.strip (loop i) ∘ fun q => (1 - τ + τ * q.1, q.2) from rfl, image_comp, key]
    simp

variable {σ : Fin nE → ℕ} {D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e)}
  {colour₂ : Fin (nE + g) → ℕ}
  (hl : ∀ e, colour₂ (Fin.castAdd g e) = σ e)
  (hr : ∀ i, colour₂ (Fin.natAdd nE i) = σ (loop i))
  {D₂ : ∀ e, TemperleyLiebB.Diagram (colour₂ e) (colour₂ e)}
  (hDl : ∀ e x, (D₂ (Fin.castAdd g e)).1
      (Sum.map (Fin.cast (hl e).symm) (Fin.cast (hl e).symm) x) =
    Sum.map (Fin.cast (hl e).symm) (Fin.cast (hl e).symm) ((D e).1 x))
  (hDr : ∀ i x, (D₂ (Fin.natAdd nE i)).1 x = Sum.swap x)
  {C : Set F} (hC : G₂.IsState colour₂ D₂ C)
  {Lk : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  (hLk : (Lk : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
  (hψ : Continuous ψ) (hψi : Injective ψ)
include hI hrev hd₀ h₀ h₁ hl hr hDl hDr hC hLk hψ hψi

/-- The tangles at a leaf. -/
theorem hasBodyTangles_leaf (hη : 0 < η) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (hdisc : ∀ v, ∀ q ∈ ψ '' G.disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η) ∧
      (q.2 = Y v - η → |q.1 - X v| ≤ 1 / 20) ∧
      (q.2 = Y v + η → |q.1 - (X v - 9 / 8)| ≤ 1 / 20 ∨ |q.1 - (X v + 9 / 8)| ≤ 1 / 20))
    {h : Fin nE × Bool} {i : Fin g} {k : ℕ}
    (hT : (EdgeTree.leaf h i).Hangs ends loop slot)
    (hdr : DrawnTree ends loop X Y η τ (fun e p => ψ (G.strip e p)) (.leaf h i) k)
    (hend : EndsAt G₂ ψ (Fin.castAdd g h.1, xor h.2 (rev h.1))
      (X (ends h.1 h.2)) (Y (ends h.1 h.2) - η)) :
    HasBodyTangles ends loop σ X Y η τ (fun e p => ψ (G.strip e p)) (fun v => ψ '' G.disc v) D
      (ψ '' C) (.leaf h i) := by
  obtain ⟨hh, hhv⟩ := id hT
  obtain ⟨-, hY, hwin, hlegs, -⟩ := hdr
  set v := ends h.1 h.2
  obtain ⟨⟨he0, -, hsL⟩, -, he1, hsR⟩ := h₁ i
  obtain ⟨him1, him2⟩ := image_loop_halves h₁ hτ i
  refine ⟨?_, ?_, ?_⟩
  · rw [HasVertexTangle]
    refine hd₀ v ▸ exists_threeWindow_tangle hC hLk hψ hψi _
      (q₀ := (Fin.castAdd g h.1, xor h.2 (rev h.1))) (q₁ := (Fin.castAdd g (loop i), false))
      (q₂ := (Fin.natAdd nE i, true)) ?_ ?_ ?_ (fun q hq => ?_) (hl _) (hl _) (hr _)
      (by linarith) hend ⟨1, .inl rfl, fun s hs => ?_⟩ ⟨-1, .inr rfl, fun s hs => ?_⟩
      (fun p hp => ?_)
    · simp [_root_.Skein.StripGraph.halfEdges, (h₀ _ hh).1, hrev, v]
    · simp [_root_.Skein.StripGraph.halfEdges, he0, ends_loop_eq hI hrev, v, hhv]
    · simp [_root_.Skein.StripGraph.halfEdges, he1, ends_loop_eq hI hrev, v, hhv]
    · rcases halfEdge_old_cases hI hrev h₀ h₁ hq with ⟨e, b, he, rfl, hev⟩ | ⟨j, hj, hq'⟩
      · rcases hI.eq_or_loop (h' := (e, xor b (rev e))) hh hhv hev with e' | e'
        · obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 e'
          exact .inl (Prod.ext rfl (by simp only at hb ⊢; rw [← hb]; simp))
        · exact absurd ⟨i, e'.symm⟩ he
      · rcases hI.eq_or_loop (h' := (loop j, false)) hh hhv hj with e' | e'
        · exact absurd ⟨j, (congrArg Prod.fst e')⟩ hh
        · obtain rfl := hI.loop_injective e'
          exact .inr hq'
    · simpa [hsL] using (hwin s hs).1
    · simpa [hsR, sub_eq_add_neg] using (hwin s hs).2.2.2
    · rw [hd₀] at hp
      exact (hdisc v p hp).2
  · rw [show leftLegCell τ (fun e p => ψ (G.strip e p)) (loop i) =
        ψ '' (G₂.strip (Fin.castAdd g (loop i)) '' stripSquare) by
      rw [him1, image_image]; rfl]
    refine isPlanarTangle_rising_strip hC hLk hψ hψi (hl _) (D (loop i)) (hDl _) hY
      (fun s hs => ?_) fun p hp => ?_
    · simpa [hsL] using And.intro (hwin s hs).1 (hwin s hs).2.1
    · have hm : (τ * p.1, p.2) ∈ stripSquare :=
        ⟨⟨by nlinarith [hp.1.1, hτ.1], by nlinarith [hp.1.2, hτ.1, hτ.2]⟩, hp.2⟩
      have hle : τ * p.1 ≤ τ := by nlinarith [hp.1.2, hτ.1]
      obtain ⟨-, h2, -, -, h5, h6⟩ := hlegs _ hm (.inl hle)
      rw [hsL]
      refine ⟨h2, fun e' => (h5 e').elim (fun e => .inl ?_) fun e => ?_,
        fun e' => (h6 e').elim (fun e => .inr ?_) fun e => ?_⟩
      · exact (mul_eq_zero.1 e).resolve_left hτ.1.ne'
      · simp only at e; linarith [hτ.2]
      · exact mul_left_cancel₀ hτ.1.ne' (e.trans (mul_one τ).symm)
      · simp only at e; linarith [hτ.2]
  · rw [show rightLegCell τ (fun e p => ψ (G.strip e p)) (loop i) =
        ψ '' (G₂.strip (Fin.natAdd nE i) '' stripSquare) by
      rw [him2, image_image]; rfl]
    refine isPlanarTangle_falling_strip hC hLk hψ hψi (hr _) (hDr _) hY
      (fun s hs => ?_) fun p hp => ?_
    · simpa [hsR] using And.intro (hwin s hs).2.2.1 (hwin s hs).2.2.2
    · have hm : (1 - τ + τ * p.1, p.2) ∈ stripSquare :=
        ⟨⟨by nlinarith [hp.1.1, hτ.1, hτ.2], by nlinarith [hp.1.2, hτ.1]⟩, hp.2⟩
      have hge : 1 - τ ≤ 1 - τ + τ * p.1 := by nlinarith [hp.1.1, hτ.1]
      obtain ⟨-, h2, -, -, h5, h6⟩ := hlegs _ hm (.inr hge)
      rw [hsR]
      refine ⟨h2, fun e' => (h5 e').elim (fun e => ?_) fun e => .inr ?_,
        fun e' => (h6 e').elim (fun e => ?_) fun e => .inl ?_⟩
      · simp only at e; nlinarith [hp.1.1, hτ.2]
      · exact mul_left_cancel₀ hτ.1.ne' (by simp only at e; linarith)
      · simp only at e; nlinarith [hp.1.1, hτ.2]
      · simp only at e
        exact (mul_eq_zero.1 (by linarith : τ * p.1 = 0)).resolve_left hτ.1.ne'

omit hr hDr in
/-- The tangles at a node, given those in the trees at its children. -/
theorem hasBodyTangles_node (hη : 0 < η)
    (hdisc : ∀ v, ∀ q ∈ ψ '' G.disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η) ∧
      (q.2 = Y v - η → |q.1 - X v| ≤ 1 / 20) ∧
      (q.2 = Y v + η → |q.1 - (X v - 9 / 8)| ≤ 1 / 20 ∨ |q.1 - (X v + 9 / 8)| ≤ 1 / 20))
    {h : Fin nE × Bool} {l r : EdgeTree nE g} {k : ℕ}
    (hT : (EdgeTree.node h l r).Hangs ends loop slot)
    (hrl : rev l.label.1 = !l.label.2) (hrr : rev r.label.1 = !r.label.2)
    (hdr : DrawnTree ends loop X Y η τ (fun e p => ψ (G.strip e p)) (.node h l r) k)
    (hend : EndsAt G₂ ψ (Fin.castAdd g h.1, xor h.2 (rev h.1))
      (X (ends h.1 h.2)) (Y (ends h.1 h.2) - η))
    (hLt : HasBodyTangles ends loop σ X Y η τ (fun e p => ψ (G.strip e p))
      (fun v => ψ '' G.disc v) D (ψ '' C) l)
    (hRt : HasBodyTangles ends loop σ X Y η τ (fun e p => ψ (G.strip e p))
      (fun v => ψ '' G.disc v) D (ψ '' C) r) :
    HasBodyTangles ends loop σ X Y η τ (fun e p => ψ (G.strip e p)) (fun v => ψ '' G.disc v) D
      (ψ '' C) (.node h l r) := by
  obtain ⟨hh, hTl, hTr, hlv, hrv, -, -⟩ := id hT
  obtain ⟨-, ⟨hyl, hwl, hbl⟩, ⟨hyr, hwr, hbr⟩, -, -⟩ := hdr
  set v := ends h.1 h.2
  have hnl := hTl.label_notMem
  have hnr := hTr.label_notMem
  have hsl := (h₀ _ hnl).2
  have hsr := (h₀ _ hnr).2
  refine ⟨?_, ?_, ?_, hLt, hRt⟩
  · rw [HasVertexTangle]
    refine hd₀ v ▸ exists_threeWindow_tangle hC hLk hψ hψi _
      (q₀ := (Fin.castAdd g h.1, xor h.2 (rev h.1))) (q₁ := (Fin.castAdd g l.label.1, false))
      (q₂ := (Fin.castAdd g r.label.1, false)) ?_ ?_ ?_ (fun q hq => ?_) (hl _) (hl _) (hl _)
      (by linarith) hend ⟨1, .inl rfl, fun s hs => ?_⟩ ⟨1, .inl rfl, fun s hs => ?_⟩
      (fun p hp => ?_)
    · simp [_root_.Skein.StripGraph.halfEdges, (h₀ _ hh).1, hrev, v]
    · simp [_root_.Skein.StripGraph.halfEdges, (h₀ _ hnl).1, hrev, hrl, hlv, v]
    · simp [_root_.Skein.StripGraph.halfEdges, (h₀ _ hnr).1, hrev, hrr, hrv, v]
    · rcases halfEdge_old_cases hI hrev h₀ h₁ hq with ⟨e, b, he, rfl, hev⟩ | ⟨j, hj, -⟩
      · have key : ∀ {e' : Fin nE} {c : Bool}, (e, xor b (rev e)) = (e', xor c (rev e')) →
            (Fin.castAdd g e, b) = (Fin.castAdd g e', c) := fun {e' c} h' => by
          obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 h'
          simp only [Bool.xor_left_inj] at hb
          rw [hb]
        rcases hI.eq_of_node hT (h' := (e, xor b (rev e))) hev with e' | e' | e'
        · exact .inl (key (by rw [e', Bool.xor_assoc, Bool.xor_self, Bool.xor_false]))
        · exact .inr (.inl (key (by rw [e', hrl, Bool.false_xor])))
        · exact .inr (.inr (key (by rw [e', hrr, Bool.false_xor])))
      · exact absurd hj.symm (hI.node_ne_loop hT j)
    · simpa [hsl] using (hwl s hs).1
    · simpa [hsr] using (hwr s hs).1
    · rw [hd₀] at hp
      exact (hdisc v p hp).2
  · rw [show (fun p => ψ (G.strip l.label.1 p)) '' stripSquare =
        ψ '' (G₂.strip (Fin.castAdd g l.label.1) '' stripSquare) by rw [hsl, image_image]]
    refine isPlanarTangle_rising_strip hC hLk hψ hψi (hl _) (D l.label.1) (hDl _) hyl
      (fun s hs => by simpa [hsl] using hwl s hs) fun p hp => ?_
    rw [hsl]
    obtain ⟨-, h2, h3, h4⟩ := hbl p hp
    exact ⟨h2, fun e => .inl (h3 e), fun e => .inr (h4 e)⟩
  · rw [show (fun p => ψ (G.strip r.label.1 p)) '' stripSquare =
        ψ '' (G₂.strip (Fin.castAdd g r.label.1) '' stripSquare) by rw [hsr, image_image]]
    refine isPlanarTangle_rising_strip hC hLk hψ hψi (hl _) (D r.label.1) (hDl _) hyr
      (fun s hs => by simpa [hsr] using hwr s hs) fun p hp => ?_
    rw [hsr]
    obtain ⟨-, h2, h3, h4⟩ := hbr p hp
    exact ⟨h2, fun e => .inl (h3 e), fun e => .inr (h4 e)⟩

/-- **The tangles in a tree.** -/
theorem hasBodyTangles_of_state (hη : 0 < η) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (hdisc : ∀ v, ∀ q ∈ ψ '' G.disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η) ∧
      (q.2 = Y v - η → |q.1 - X v| ≤ 1 / 20) ∧
      (q.2 = Y v + η → |q.1 - (X v - 9 / 8)| ≤ 1 / 20 ∨ |q.1 - (X v + 9 / 8)| ≤ 1 / 20)) :
    ∀ {T : EdgeTree nE g} {k : ℕ}, T.Hangs ends loop slot → T.Upright slot →
      (∀ e ∈ T.edges.tail, slot e (rev e) ≠ 0) →
      DrawnTree ends loop X Y η τ (fun e p => ψ (G.strip e p)) T k →
      EndsAt G₂ ψ (Fin.castAdd g T.label.1, xor T.label.2 (rev T.label.1))
        (X (ends T.label.1 T.label.2)) (Y (ends T.label.1 T.label.2) - η) →
      HasBodyTangles ends loop σ X Y η τ (fun e p => ψ (G.strip e p)) (fun v => ψ '' G.disc v) D
        (ψ '' C) T
  | .leaf h i, k, hT, _, _, hdr, hend =>
    hasBodyTangles_leaf hI hrev hd₀ h₀ h₁ hl hr hDl hDr hC hLk hψ hψi hη hτ hdisc hT hdr hend
  | .node h l r, k, hT, ⟨_, hul, hur⟩, htl, hdr, hend => by
    obtain ⟨-, hTl, hTr, -⟩ := id hT
    obtain ⟨-, ⟨-, hwl, -⟩, ⟨-, hwr, -⟩, hdl, hdr'⟩ := id hdr
    have hmem : ∀ e ∈ l.edges ++ r.edges, slot e (rev e) ≠ 0 := fun e he =>
      htl e (by simpa [EdgeTree.edges] using he)
    -- a strip to a child is read upwards
    have hup : ∀ S : EdgeTree nE g, S.Upright slot → S.label.1 ∈ l.edges ++ r.edges →
        rev S.label.1 = !S.label.2 := fun S hSu hm => by
      have h1 := hmem _ hm
      have h2 := hSu.slot_label
      cases hb : rev S.label.1 <;> cases hc : S.label.2 <;> simp_all
    have hrl := hup l hul (List.mem_append_left _ l.label_mem_edges)
    have hrr := hup r hur (List.mem_append_right _ r.label_mem_edges)
    have hsl := (h₀ _ hTl.label_notMem).2
    have hsr := (h₀ _ hTr.label_notMem).2
    refine hasBodyTangles_node hI hrev hd₀ h₀ h₁ hl hDl hC hLk hψ hψi hη hdisc hT hrl hrr
      hdr hend ?_ ?_
    · exact hasBodyTangles_of_state hη hτ hdisc hTl hul
        (fun e he => hmem e (List.mem_append_left _ (List.mem_of_mem_tail he))) hdl
        ⟨1, .inl rfl, fun s hs => by simpa [hrl, hsl] using (hwl s hs).2⟩
    · exact hasBodyTangles_of_state hη hτ hdisc hTr hur
        (fun e he => hmem e (List.mem_append_right _ (List.mem_of_mem_tail he))) hdr'
        ⟨1, .inl rfl, fun s hs => by simpa [hrr, hsr] using (hwr s hs).2⟩

omit hI hrev hd₀ h₁ hr hDr in
/-- **The tangle in the strip of the edge of the roots.** -/
theorem hasRootTangle_of_state {L R : EdgeTree nE g}
    (hd : IsTreeDrawing ends loop X Y η τ (fun e p => ψ (G.strip e p))
      (fun v => ψ '' G.disc v) L R)
    (hL : L.Hangs ends loop slot) :
    HasRootTangle ends σ X Y η (fun e p => ψ (G.strip e p)) D (ψ '' C) L R := by
  have hs := (h₀ _ hL.label_notMem).2
  rw [HasRootTangle, show (fun p => ψ (G.strip L.label.1 p)) '' stripSquare =
    ψ '' (G₂.strip (Fin.castAdd g L.label.1) '' stripSquare) by rw [hs, image_image]]
  have hlow : -(19 / 10) < Y (ends L.label.1 L.label.2) - η := by
    obtain ⟨-, h1, h2, -⟩ := hd.root_mem (0, 0)
      ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    linarith
  refine exists_cup_strip hC hLk hψ hψi (hl _) (D L.label.1) (hDl _) hlow ?_
    (fun s hs' => by simpa [hs] using hd.root_ends s hs') fun p hp => ?_
  · have h1 := (root_mem_column hd.left).2.2
    have h2 := (root_mem_column hd.right).2.1
    simp only [Nat.cast_zero, mul_zero, zero_add] at h1
    linarith
  · rw [hs]
    obtain ⟨-, h1, h2, h3⟩ := hd.root_mem p hp
    exact ⟨h1, h2, h3⟩

end Canon.BHMVPlanar

end
