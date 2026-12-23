/-
The state of a drawn lollipop tree as a picture of petals.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.StateDrawing
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureHomotopy
import Canon.Lemmas.Skein.StripGraph.StateExists
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeCells

/-!
# States as pictures of petals

In a lollipop tree drawn below a row of holes, its loops through the cut, a framed state that
joins the strands of each loop straight across its middle is a picture of petals: below the cut
the tangle of the state of the tree and, over each hole, the strands of its loop.

## Main results

* `Canon.BHMVPlanar.exists_isPetalPicture_of_drawing`
-/

noncomputable section

open Set Function Sum
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Canon.Skein (IsPlanarTangle)
open Canon.PlanarMatching (petalSize petalPlace)
open _root_.Skein (cableCentre cableCentre_mem_Ioo cableCentre_cast)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE g : ℕ}
  {G : _root_.Skein.StripGraph F nV nE} {G₂ : _root_.Skein.StripGraph F (nV + g) (nE + g)}
  {loop : Fin g → Fin nE} {τ : ℝ} {σ : Fin nE → ℕ} {colour₂ : Fin (nE + g) → ℕ}
  {D₂ : ∀ e, TemperleyLiebB.Diagram (colour₂ e) (colour₂ e)} {C : Set F}
  {Lk : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {ψ : F → ℝ × ℝ}

/-- **The strands over a hole.**  In the middle of a loop over the hole at `c` the state consists
of strands from the left points of the cut to the nested right ones. -/
theorem exists_hole_strands (hloop : ∀ i, G.ends (loop i) true = G.ends (loop i) false)
    (hd₁ : ∀ i, G₂.disc (Fin.natAdd nV i) = G.strip (loop i) '' (Icc τ (1 - τ) ×ˢ Icc (-1) 1))
    (h₀ : ∀ e, e ∉ range loop → (∀ b, G₂.ends (Fin.castAdd g e) b = Fin.castAdd g (G.ends e b)) ∧
      G₂.strip (Fin.castAdd g e) = G.strip e)
    (h₁ : ∀ i, (G₂.ends (Fin.castAdd g (loop i)) false = Fin.castAdd g (G.ends (loop i) false) ∧
      G₂.ends (Fin.castAdd g (loop i)) true = Fin.natAdd nV i ∧
      G₂.strip (Fin.castAdd g (loop i)) = fun q => G.strip (loop i) (τ * q.1, q.2)) ∧
      G₂.ends (Fin.natAdd nE i) false = Fin.natAdd nV i ∧
      G₂.ends (Fin.natAdd nE i) true = Fin.castAdd g (G.ends (loop i) false) ∧
      G₂.strip (Fin.natAdd nE i) = fun q => G.strip (loop i) (1 - τ + τ * q.1, q.2))
    (hl : ∀ e, colour₂ (Fin.castAdd g e) = σ e)
    (hr : ∀ i, colour₂ (Fin.natAdd nE i) = σ (loop i)) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (hC : G₂.IsState colour₂ D₂ C) (hLk : (Lk : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hψ : Continuous ψ) (hψi : Injective ψ) (i : Fin g) {c level : ℝ}
    (hwin : ∀ s ∈ Icc (-1 : ℝ) 1, ψ (G.strip (loop i) (τ, s)) = (c - 9 / 8 + s / 20, level) ∧
      ψ (G.strip (loop i) (1 - τ, s)) = (c + 9 / 8 - s / 20, level))
    (hlevel : ∀ p ∈ stripSquare, p.1 ∈ Icc τ (1 - τ) → (ψ (G.strip (loop i) p)).2 = level →
      p.1 = τ ∨ p.1 = 1 - τ) :
    ∃ H : Fin (σ (loop i)) → Set (ℝ × ℝ),
      ψ '' (C ∩ G₂.disc (Fin.natAdd nV i)) = ⋃ k, H k ∧
      (∀ k, IsCompact (H k) ∧ IsConnected (H k) ∧
        (cableRow (σ (loop i)) (c - 9 / 8) k, level) ∈ H k ∧
        (cableRow (σ (loop i)) (c + 9 / 8) k.rev, level) ∈ H k ∧ ∀ q ∈ H k, q.2 = level →
          q = (cableRow (σ (loop i)) (c - 9 / 8) k, level) ∨
          q = (cableRow (σ (loop i)) (c + 9 / 8) k.rev, level)) ∧
      Pairwise (Disjoint on H) := by
  classical
  set w := Fin.natAdd nV i
  set PL : Fin (σ (loop i)) → F := fun k =>
    G₂.endPoint colour₂ (Fin.castAdd g (loop i)) true (Fin.cast (hl (loop i)).symm k) with hPL
  set PR : Fin (σ (loop i)) → F := fun k =>
    G₂.endPoint colour₂ (Fin.natAdd nE i) false (Fin.cast (hr i).symm k) with hPR
  obtain ⟨⟨-, -, hsL⟩, -, -, hsR⟩ := h₁ i
  have hc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hpL : ∀ k, ψ (PL k) = (cableRow (σ (loop i)) (c - 9 / 8) k, level) := fun k => by
    simp [PL, _root_.Skein.StripGraph.endPoint, hsL, cableCentre_cast, cableRow,
      (hwin _ (hc k)).1]
  have hpR : ∀ k, ψ (PR k) = (cableRow (σ (loop i)) (c + 9 / 8) k.rev, level) := fun k => by
    simp [PR, _root_.Skein.StripGraph.endPoint, hsR, cableCentre_cast, cableRow,
      (hwin _ (hc k)).2, cableCentre_rev, neg_div]
    ring
  obtain ⟨Ψ, -, -, -, -, hΨn⟩ :=
    _root_.Skein.StripGraph.exists_halfEdges_map_of_subdivision hloop h₀ h₁ hl hr
  have hmid := _root_.Skein.StripGraph.component_inter_middle hloop hd₁ h₀ h₁ hl hr hτ.1 hτ.2
    hC hLk i
  have hne : ∀ k, PL k ≠ PR k := fun k e => by
    have h := congrArg Prod.fst ((_root_.Skein.StripGraph.endPoint_eq_iff (G := G₂) colour₂).1 e).1
    exact absurd (congrArg Fin.val h) (by simp; omega)
  have harc := fun k => _root_.Skein.StripGraph.isArc_piece hC hLk (Sum.inl w) (hne k) (hmid k)
  -- the marked points on the middle are these
  have hpts : ∀ x ∈ G₂.vertexPoints colour₂ w, ∃ k, x = PL k ∨ x = PR k := by
    rintro x ⟨h, hh, k, rfl⟩
    have hh' : h = (Fin.castAdd g (loop i), true) ∨ h = (Fin.natAdd nE i, false) := by
      simpa [w, hΨn i] using hh
    rcases hh' with rfl | rfl
    · exact ⟨Fin.cast (hl _) k, .inl (by simp [PL])⟩
    · exact ⟨Fin.cast (hr i) k, .inr (by simp [PR])⟩
  set K : Fin (σ (loop i)) → Set F := fun k => connectedComponentIn (C ∩ G₂.disc w) (PL k) with hK
  refine ⟨fun k => ψ '' K k, ?_, fun k => ⟨((harc k).isCompact).image hψ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← image_iUnion]
    congr 1
    refine Subset.antisymm (fun x hx => ?_)
      (iUnion_subset fun k => connectedComponentIn_subset _ _)
    obtain ⟨h, hh, h', -, -, k, k', hk⟩ := hC.2.2.2 w x hx
    have hm : G₂.endPoint colour₂ h.1 h.2 k ∈
        connectedComponentIn (C ∩ G₂.disc w) x ∩ G₂.vertexPoints colour₂ w :=
      hk.symm ▸ mem_insert _ _
    obtain ⟨j, hj⟩ := hpts _ hm.2
    have hxj : ∀ y, y ∈ K j → y ∈ connectedComponentIn (C ∩ G₂.disc w) x → x ∈ K j :=
      fun y hy hy' => by
        rw [hK]
        show x ∈ connectedComponentIn (C ∩ G₂.disc w) (PL j)
        rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hy']
        exact mem_connectedComponentIn hx
    refine mem_iUnion.2 ⟨j, ?_⟩
    rcases hj with e | e <;> rw [e] at hm
    · exact hxj _ (harc j).left_mem hm.1
    · exact hxj _ (harc j).right_mem hm.1
  · refine IsConnected.image ?_ ψ hψ.continuousOn
    exact isConnected_connectedComponentIn_iff.2
      (connectedComponentIn_subset _ _ (harc k).left_mem)
  · exact hpL k ▸ mem_image_of_mem ψ (harc k).left_mem
  · exact hpR k ▸ mem_image_of_mem ψ (harc k).right_mem
  · rintro _ ⟨x, hx, rfl⟩ hq
    have hxd := connectedComponentIn_subset _ _ hx
    obtain ⟨p, hp, rfl⟩ := hd₁ i ▸ hxd.2
    have hps : p ∈ stripSquare :=
      ⟨Icc_subset_Icc hτ.1.le (by linarith [hτ.1]) hp.1, hp.2⟩
    have hv : G.strip (loop i) p ∈ G₂.vertexPoints colour₂ w := by
      have key : ∀ (q : Fin (nE + g) × Bool), q ∈ G₂.halfEdges w →
          (∀ s, G₂.strip q.1 (if q.2 then 1 else 0, s) = G.strip (loop i) (p.1, s)) →
          G.strip (loop i) p ∈ G₂.vertexPoints colour₂ w := fun q hqw hq => by
        obtain ⟨j, hj⟩ := (hC.2.1 q.1 q.2).subset ⟨hxd.1, p.2, hp.2, hq p.2⟩
        exact ⟨q, hqw, j, hj⟩
      rcases hlevel p hps hp.1 hq with e | e
      · exact key (Fin.castAdd g (loop i), true) (by simp [w, hΨn i])
          fun s => by simp [hsL, e]
      · exact key (Fin.natAdd nE i, false) (by simp [w, hΨn i])
          fun s => by simp [hsR, e]
    have hpair : G.strip (loop i) p ∈ ({PL k, PR k} : Set F) := hmid k ▸ ⟨hx, hv⟩
    rcases hpair with e | e
    · exact .inl (e ▸ hpL k)
    · exact .inr (e ▸ hpR k)
  · refine fun k k' hkk => Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    obtain rfl := hψi e
    have hKK : K k = K k' := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
    have hmem : PL k ∈ ({PL k', PR k'} : Set F) := hmid k' ▸
      ⟨show PL k ∈ K k' from hKK ▸ (harc k).left_mem,
        ⟨_, show (Fin.castAdd g (loop i), true) ∈ G₂.halfEdges w by simp [w, hΨn i], _, rfl⟩⟩
    rcases hmem with e' | e'
    · exact hkk (Fin.ext (by simpa using
        ((_root_.Skein.StripGraph.endPoint_eq_iff (G := G₂) colour₂).1 e').2))
    · exact absurd (congrArg Fin.val (congrArg Prod.fst
        ((_root_.Skein.StripGraph.endPoint_eq_iff (G := G₂) colour₂).1 e').1)) (by simp; omega)

variable {ends : Fin nE → Bool → Fin nV} {slot : Fin nE → Bool → Fin 3}
  {rev : Fin nE → Bool} {X Y : Fin nV → ℝ} {η : ℝ}

/-- **The picture of a state.**  A drawn lollipop tree has for every choice of diagrams a state
that is a picture of petals whose matching and circles give the state of the tree. -/
theorem exists_isPetalPicture_of_drawing (hI : LollipopIncidence ends loop slot)
    (hrev : ∀ e b, G.ends e b = ends e (xor b (rev e))) {L R : EdgeTree nE g}
    (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (hLu : L.Upright slot) (hRu : R.Upright slot)
    (hrev₀ : rev L.label.1 = L.label.2)
    (hup : ∀ e, e ∉ range loop → e ≠ L.label.1 → slot e (rev e) ≠ 0)
    {π : Fin g ≃ Fin g} (hπ : L.leaves ++ R.leaves = List.ofFn π)
    (hd : IsTreeDrawing ends loop X Y η τ (fun e p => ψ (G.strip e p))
      (fun v => ψ '' G.disc v) L R)
    (hψ : Continuous ψ) (hψi : Injective ψ)
    (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * σ h.1 ≤ ∑ h2 ∈ G.halfEdges v, σ h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, σ h.1))
    {K : Type*} [Field K] (δ : K) (D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) :
    ∃ (C : Set F) (Lk : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (M : PlanarMatching 0 (petalSize fun t => σ (loop (π t)))) (c : ℕ),
      G.IsState σ D C ∧ (Lk : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧
      IsPetalPicture (fun t => σ (loop (π t))) (petalLegRow fun t => σ (loop (π t))) M c (ψ '' C) ∧
      δ ^ c • TL.stableOf (TL.diagram δ M) = EdgeTree.rootState δ loop σ D L R := by
  classical
  obtain ⟨hτ, hη⟩ := And.intro hd.part_mem hd.height_pos
  have hloop : ∀ i, G.ends (loop i) true = G.ends (loop i) false := fun i => by
    rw [ends_loop_eq hI hrev, ends_loop_eq hI hrev]
  obtain ⟨G₂, hd₀, hd₁, h₀, h₁⟩ :=
    G.exists_subdivision hI.loop_injective hloop hτ.1 hτ.2
  -- the colours and diagrams of the subdivided graph
  let colour₂ : Fin (nE + g) → ℕ := Fin.append σ (σ ∘ loop)
  have hl : ∀ e, colour₂ (Fin.castAdd g e) = σ e := fun e => Fin.append_left _ _ _
  have hr : ∀ i, colour₂ (Fin.natAdd nE i) = σ (loop i) := fun i => Fin.append_right _ _ _
  have hcast : ∀ {n m : ℕ} (h : n = m) (E : TemperleyLiebB.Diagram n n),
      ∃ E' : TemperleyLiebB.Diagram m m, ∀ x, E'.1 (Sum.map (Fin.cast h) (Fin.cast h) x) =
        Sum.map (Fin.cast h) (Fin.cast h) (E.1 x) := by
    rintro n _ rfl E
    exact ⟨E, fun x => by simp⟩
  let D₂ : ∀ e, TemperleyLiebB.Diagram (colour₂ e) (colour₂ e) :=
    Fin.addCases (fun e => (hcast (hl e).symm (D e)).choose)
      fun _ => TemperleyLiebB.Diagram.id _
  have hDl : ∀ e x, (D₂ (Fin.castAdd g e)).1
      (Sum.map (Fin.cast (hl e).symm) (Fin.cast (hl e).symm) x) =
        Sum.map (Fin.cast (hl e).symm) (Fin.cast (hl e).symm) ((D e).1 x) := fun e => by
    simp only [D₂, Fin.addCases_left]
    exact (hcast (hl e).symm (D e)).choose_spec
  have hDr : ∀ i x, (D₂ (Fin.natAdd nE i)).1 x = Sum.swap x := fun i x => by
    simp only [D₂, Fin.addCases_right]
    rfl
  obtain ⟨hadm₂, heven₂⟩ :=
    _root_.Skein.StripGraph.admissible_of_subdivision hloop h₀ h₁ hl hr hadm heven
  obtain ⟨C, hC, Lk, hLk⟩ := G₂.exists_isState_framedLink hadm₂ heven₂ D₂
  -- the tangle below the cut
  have hdisc := hd.disc_mem
  have hLR1 : R.label.1 = L.label.1 := by rw [hLR]
  have htail : ∀ {T : EdgeTree nE g}, T.Hangs ends loop slot → T.label.1 = L.label.1 →
      ∀ e ∈ T.edges.tail, slot e (rev e) ≠ 0 := fun {T} hT hlab e he => by
    have hnd := (hI.nodup hT).1
    rw [show T.edges = T.label.1 :: T.edges.tail by cases T <;> rfl, List.nodup_cons, hlab] at hnd
    exact hup e (LollipopIncidence.notMem_of_mem_edges hT (List.mem_of_mem_tail he))
      fun h => hnd.1 (h ▸ he)
  have hsroot := (h₀ _ hL.label_notMem).2
  have hLt := hasBodyTangles_of_state hI hrev hd₀ h₀ h₁ hl hr hDl hDr hC hLk hψ hψi hη hτ hdisc
    hL hLu (htail hL rfl) hd.left
    ⟨1, .inl rfl, fun s hs => by simpa [hsroot, hrev₀] using (hd.root_ends s hs).1⟩
  have hRt := hasBodyTangles_of_state hI hrev hd₀ h₀ h₁ hl hr hDl hDr hC hLk hψ hψi hη hτ hdisc
    hR hRu (htail hR hLR1) hd.right ⟨-1, .inr rfl, fun s hs => by
      have h := (hd.root_ends s hs).2
      rw [hd.root_level, hLR] at h
      rw [hLR]
      simpa [hsroot, hrev₀, sub_eq_add_neg] using h⟩
  obtain ⟨M, c, hT, hstate⟩ := exists_low_tangle δ hd hLR1 hπ
    (a := fun t => σ (loop (π t))) (fun _ => rfl) hLt hRt
    (hasRootTangle_of_state h₀ hl hDl hC hLk hψ hψi hd hL)
  refine ⟨C, Lk, M, c, _root_.Skein.StripGraph.isState_of_subdivision hloop hd₀ hd₁ h₀ h₁ hl hr
    hτ.1 hτ.2 hDl hDr hC hLk, hLk, ?_, hstate⟩
  set S : Fin nE → ℝ × ℝ → ℝ × ℝ := fun e p => ψ (G.strip e p)
  set low := S L.label.1 '' stripSquare ∪
    (bodyCells ends loop τ S (fun v => ψ '' G.disc v) L ∪
      bodyCells ends loop τ S (fun v => ψ '' G.disc v) R)
  have harch := hd.arch hL hR hπ
  have hlowbox : low ⊆ lowBox g :=
    hd.lowCells_subset_lowBox (by simpa using congrArg List.length hπ)
  have hcd : ∀ v, ψ '' G.disc v ⊆ low := fun v =>
    IsTreeDrawing.disc_subset_lowCells (strip := S) (τ := τ)
      (disc := fun v => ψ '' G.disc v) hI hL hR hLR v
  have hcs : ∀ e ∉ range loop, S e '' stripSquare ⊆ low := fun e he =>
    IsTreeDrawing.strip_subset_lowCells (strip := S) (τ := τ)
      (disc := fun v => ψ '' G.disc v) hI hL hR hLR he
  have hcl : ∀ i, leftLegCell τ S (loop i) ⊆ low ∧ rightLegCell τ S (loop i) ⊆ low := fun i =>
    union_subset_iff.1 (IsTreeDrawing.legs_subset_lowCells (strip := S) (τ := τ)
      (disc := fun v => ψ '' G.disc v) hI hL hR hLR i)
  have hmid : ∀ t, ∀ x ∈ G₂.disc (Fin.natAdd nV (π t)),
      ψ x ∈ petalCell (petalCentre t) ∧ ((ψ x).2 = -(101 / 100) → ψ x ∈ low) := by
    intro t x hx
    obtain ⟨p, hp, rfl⟩ := hd₁ (π t) ▸ hx
    obtain ⟨⟨-, -, -, htop⟩, hX⟩ := harch t
    have hps : p ∈ stripSquare := ⟨Icc_subset_Icc hτ.1.le (by linarith [hτ.1]) hp.1, hp.2⟩
    obtain ⟨h1, h2⟩ := htop p hps hp.1
    refine ⟨hX ▸ h1, fun e => ?_⟩
    rcases h2 e with e' | e'
    · exact (hcl (π t)).1 ⟨p, ⟨⟨by linarith [hp.1.1, hτ.1], e'.le⟩, hp.2⟩, rfl⟩
    · exact (hcl (π t)).2 ⟨p, ⟨⟨e'.ge, by linarith [hps.1.2]⟩, hp.2⟩, rfl⟩
  have hcases : ∀ x ∈ C, ψ x ∈ low ∨ ∃ t, x ∈ G₂.disc (Fin.natAdd nV (π t)) := by
    intro x hx
    rcases hC.1 hx with h | h
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      induction v using Fin.addCases with
      | left v => exact .inl (hcd v (mem_image_of_mem ψ (hd₀ v ▸ hv)))
      | right i => exact .inr ⟨π.symm i, by rwa [π.apply_symm_apply]⟩
    · obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 h
      induction e using Fin.addCases with
      | left e =>
        by_cases he : e ∈ range loop
        · obtain ⟨i, rfl⟩ := he
          obtain ⟨q, hq, hqe⟩ := (image_loop_halves h₁ hτ i).1.subset
            (mem_image_of_mem _ (show p ∈ stripSquare from hp))
          exact .inl ((hcl i).1 ⟨q, hq, congrArg ψ hqe⟩)
        · rw [(h₀ e he).2]
          exact .inl (hcs e he ⟨p, hp, rfl⟩)
      | right i =>
        obtain ⟨q, hq, hqe⟩ := (image_loop_halves h₁ hτ i).2.subset
          (mem_image_of_mem _ (show p ∈ stripSquare from hp))
        exact .inl ((hcl i).2 ⟨q, hq, congrArg ψ hqe⟩)
  have hlow : ψ '' C ∩ lowBox g = ψ '' C ∩ low := by
    refine Subset.antisymm ?_ fun q hq => ⟨hq.1, hlowbox hq.2⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
    rcases hcases x hx with h | ⟨t, ht⟩
    · exact ⟨mem_image_of_mem ψ hx, h⟩
    · exact ⟨mem_image_of_mem ψ hx,
        (hmid t x ht).2 (le_antisymm hb.2.2 (hmid t x ht).1.2.1.1)⟩
  -- the cell over a hole holds the middle of its loop
  have hhigh : ∀ t, ψ '' C ∩ petalCell (petalCentre t) =
      ψ '' (C ∩ G₂.disc (Fin.natAdd nV (π t))) := by
    intro t
    refine Subset.antisymm ?_ (by
      rintro _ ⟨x, ⟨hx, hxd⟩, rfl⟩
      exact ⟨mem_image_of_mem ψ hx, (hmid t x hxd).1⟩)
    rintro _ ⟨⟨x, hx, rfl⟩, hcell⟩
    rcases hcases x hx with h | ⟨t', ht'⟩
    · have hcut : (ψ x).2 = -(101 / 100) := le_antisymm (hlowbox h).2.2 hcell.2.1.1
      obtain ⟨r, hr'⟩ := hT.eq_high (by norm_num) ⟨mem_image_of_mem ψ hx, h⟩ hcut
      obtain ⟨t', s, k, rfl⟩ := PlanarMatching.exists_petalPlace _ r
      rw [petalLegRow_place] at hr'
      obtain ⟨⟨-, hwin, -⟩, hX⟩ := harch t'
      have hkc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
        Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
      have hxd : x ∈ G₂.disc (Fin.natAdd nV (π t')) := by
        rw [hd₁]
        cases s
        · refine ⟨(τ, cableCentre _ k), ⟨⟨le_rfl, by linarith [hτ.2]⟩, hkc k⟩, hψi ?_⟩
          rw [hr']
          refine (hwin _ (hkc k)).2.1.trans ?_
          rw [hX]
          simp [cableRow, sub_eq_add_neg]
        · refine ⟨(1 - τ, cableCentre _ k.rev), ⟨⟨by linarith [hτ.2], le_rfl⟩, hkc k.rev⟩,
            hψi ?_⟩
          rw [hr']
          refine (hwin _ (hkc k.rev)).2.2.1.trans ?_
          rw [hX]
          simp [cableRow, cableCentre_rev, neg_div]
      obtain rfl : t = t' := eq_of_mem_petalCell hcell (hmid t' x hxd).1
      exact ⟨x, ⟨hx, hxd⟩, rfl⟩
    · obtain rfl : t = t' := eq_of_mem_petalCell hcell (hmid t' x ht').1
      exact ⟨x, ⟨hx, ht'⟩, rfl⟩
  refine ⟨(strictMono_petalLegRow _).injective, fun p => ?_, ?_, ?_, ⟨_, hlow.symm ▸ hT⟩,
    fun t => ?_⟩
  · simp only [leftLeg, rightLeg, petalLegRow_place, Bool.false_eq_true, if_false, if_true]
    have h1 := (cableRow_mem (petalCentre p.1 + -(9 / 8)) p.2).2
    have h2 := (cableRow_mem (petalCentre p.1 + 9 / 8) p.2.rev).1
    constructor <;> linarith
  · obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := _root_.Skein.StripGraph.exists_loops_of_framedLink hLk
    exact ⟨n, fun i => ψ ∘ γ i, fun i => hψ.comp (hγ i), fun i => (hγp i).comp ψ,
      fun i j s t e => hγi i j s t (hψi e), by simp [hγC, image_iUnion, range_comp]⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hcases x hx with h | ⟨t, ht⟩
    exacts [.inl (hlowbox h), .inr (mem_iUnion.2 ⟨t, (hmid t x ht).1⟩)]
  · obtain ⟨⟨-, hwin, -, htop⟩, hX⟩ := harch t
    obtain ⟨H, hH1, hH2, hH3⟩ := exists_hole_strands hloop hd₁ h₀ h₁ hl hr hτ hC hLk hψ hψi (π t)
      (c := petalCentre t) (level := -(101 / 100))
      (fun s hs => ⟨hX ▸ (hwin s hs).2.1, hX ▸ (hwin s hs).2.2.1⟩)
      fun p hp hm e => (htop p hp hm).2 e
    refine ⟨H, (hhigh t).trans hH1, fun k => ?_, hH3⟩
    simpa [cutPoint, leftLeg, rightLeg, petalLegRow_place, sub_eq_add_neg] using hH2 k

end Canon.BHMVPlanar

end
