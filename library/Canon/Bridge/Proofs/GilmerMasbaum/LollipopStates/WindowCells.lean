/-
The cells of a state whose strips end in straight windows.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.StateCells
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.StateTangles
import Canon.Lemmas.Skein.StripGraph.Subdivide

/-!
# Cells between windows

A map into the plane that carries the ends of the strips to windows of width `1 / 10`, linearly
and in either direction, carries the marked points to cables round the middles of the windows.  So
in a disc with a window below and two above a state becomes a joining of three bundles without
turnbacks, in a strip rising from window to window the tangle of its diagram, and in a strip
falling from window to window, with the straight diagram, straight strands.

## Main definitions

* `Canon.BHMVPlanar.EndsAt`: an end of a strip is carried to a window.

## Main results

* `Canon.BHMVPlanar.exists_threeWindow_tangle`, `Canon.BHMVPlanar.isPlanarTangle_rising_strip`,
  `Canon.BHMVPlanar.isPlanarTangle_falling_strip`, `Canon.BHMVPlanar.exists_cup_strip`
-/

noncomputable section

open Set Function Sum
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.PlanarMatching (bentPoint boundaryPosition_injective)
open TemperleyLiebB.Diagram (toMatching)
open _root_.Skein (cableCentre cableCentre_mem_Ioo)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : _root_.Skein.StripGraph F nV nE} {ψ : F → ℝ × ℝ}

/-- The end `q` of a strip is carried linearly to the window of half width `1 / 20` at `(x, y)`,
forwards or backwards. -/
def EndsAt (G : _root_.Skein.StripGraph F nV nE) (ψ : F → ℝ × ℝ) (q : Fin nE × Bool) (x y : ℝ) :
    Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
    ψ (G.strip q.1 (if q.2 then 1 else 0, s)) = (x + ε * (s / 20), y)

variable {q : Fin nE × Bool} {x y : ℝ} {colour : Fin nE → ℕ}

/-- The marked points at a window are a cable round its middle. -/
theorem EndsAt.exists_perm (h : EndsAt G ψ q x y) :
    ∃ f : Equiv.Perm (Fin (colour q.1)), ∀ k,
      ψ (G.endPoint colour q.1 q.2 k) = (cableRow (colour q.1) x (f k), y) := by
  obtain ⟨ε, rfl | rfl, he⟩ := h
  · exact ⟨Equiv.refl _, fun k => by
      simp [_root_.Skein.StripGraph.endPoint, he _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo k)),
        cableRow]⟩
  · exact ⟨Fin.revPerm, fun k => by
      simp [_root_.Skein.StripGraph.endPoint, he _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo k)),
        cableRow, cableCentre_rev, neg_div]⟩

/-- The whole window is the end of the strip. -/
theorem EndsAt.exists_of_mem (h : EndsAt G ψ q x y) {p : ℝ × ℝ} (hx : |p.1 - x| ≤ 1 / 20)
    (hy : p.2 = y) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ψ (G.strip q.1 (if q.2 then 1 else 0, s)) = p := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨ε, rfl | rfl, he⟩ := h
  · have hs : 20 * (p.1 - x) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨_, hs, (he _ hs).trans (Prod.ext (by ring) hy.symm)⟩
  · have hs : -20 * (p.1 - x) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨_, hs, (he _ hs).trans (Prod.ext (by ring) hy.symm)⟩

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
  {L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}

/-- **A disc with three windows.**  A state is carried to a joining of the three bundles without
turnbacks. -/
theorem exists_threeWindow_tangle (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hψ : Continuous ψ) (hψi : Injective ψ)
    (v : Fin nV) {q₀ q₁ q₂ : Fin nE × Bool}
    (h₀ : q₀ ∈ G.halfEdges v) (h₁ : q₁ ∈ G.halfEdges v) (h₂ : q₂ ∈ G.halfEdges v)
    (hall : ∀ h ∈ G.halfEdges v, h = q₀ ∨ h = q₁ ∨ h = q₂)
    {a b c : ℕ} (hc : colour q₀.1 = c) (ha : colour q₁.1 = a) (hb : colour q₂.1 = b)
    {X lo hi : ℝ} (hlohi : lo < hi) (he₀ : EndsAt G ψ q₀ X lo)
    (he₁ : EndsAt G ψ q₁ (X - 9 / 8) hi) (he₂ : EndsAt G ψ q₂ (X + 9 / 8) hi)
    (hbox : ∀ p ∈ ψ '' G.disc v, p.2 ∈ Icc lo hi ∧ (p.2 = lo → |p.1 - X| ≤ 1 / 20) ∧
      (p.2 = hi → |p.1 - (X - 9 / 8)| ≤ 1 / 20 ∨ |p.1 - (X + 9 / 8)| ≤ 1 / 20)) :
    ∃ M : PlanarMatching c (a + b),
      IsPlanarTangle (cableRow c X)
        (Fin.append (cableRow a (X - 9 / 8)) (cableRow b (X + 9 / 8))) lo hi
        (ψ '' C ∩ ψ '' G.disc v) M 0 ∧
      (∀ i i', M.partner (inl i) ≠ inl i') ∧
      ∀ t t', M.partner (inr t) = inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a) := by
  subst hc ha hb
  obtain ⟨f₀, hf₀⟩ := he₀.exists_perm (colour := colour)
  obtain ⟨f₁, hf₁⟩ := he₁.exists_perm (colour := colour)
  obtain ⟨f₂, hf₂⟩ := he₂.exists_perm (colour := colour)
  set row := Fin.append (cableRow (colour q₁.1) (X - 9 / 8)) (cableRow (colour q₂.1) (X + 9 / 8))
  have hrow : StrictMono row :=
    strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _) fun i j => by
      have h1 := (cableRow_mem (X - 9 / 8) i).2
      have h2 := (cableRow_mem (X + 9 / 8) j).1
      linarith
  let P : Fin (colour q₀.1) ⊕ Fin (colour q₁.1 + colour q₂.1) →
      Σ h : G.halfEdges v, Fin (colour h.1.1) :=
    Sum.elim (fun i => ⟨⟨q₀, h₀⟩, f₀.symm i⟩)
      (Fin.addCases (fun j => ⟨⟨q₁, h₁⟩, f₁.symm j⟩) fun j => ⟨⟨q₂, h₂⟩, f₂.symm j⟩)
  have hPl : ∀ j, P (inr (Fin.castAdd _ j)) = ⟨⟨q₁, h₁⟩, f₁.symm j⟩ := fun j => by
    simp only [P, Sum.elim_inr, Fin.addCases_left]
  have hPr : ∀ j, P (inr (Fin.natAdd _ j)) = ⟨⟨q₂, h₂⟩, f₂.symm j⟩ := fun j => by
    simp only [P, Sum.elim_inr, Fin.addCases_right]
  have hP : ∀ z, ψ (G.endPoint colour (P z).1.1.1 (P z).1.1.2 (P z).2) =
      stripEnd (cableRow _ X) row lo hi z := by
    rintro (i | t)
    · simp [P, hf₀, stripEnd]
    · cases t using Fin.addCases with
      | left j => rw [hPl]; simp [hf₁, stripEnd, row]
      | right j => rw [hPr]; simp [hf₂, stripEnd, row]
  have hinj : Injective P := fun z w h => by
    have h' : stripEnd (cableRow (colour q₀.1) X) row lo hi z =
        stripEnd (cableRow (colour q₀.1) X) row lo hi w :=
      (hP z).symm.trans ((congrArg
        (fun i : Σ h : G.halfEdges v, Fin (colour h.1.1) =>
          ψ (G.endPoint colour i.1.1.1 i.1.1.2 i.2)) h).trans (hP w))
    rcases z with i | t <;> rcases w with i' | t' <;>
      simp only [stripEnd, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, and_true] at h'
    · rw [(strictMono_cableRow _ _).injective h']
    · exact absurd h'.2 hlohi.ne
    · exact absurd h'.2 hlohi.ne'
    · rw [hrow.injective h']
  have hsurj : Surjective P := by
    rintro ⟨⟨h, hh⟩, k⟩
    rcases hall h hh with rfl | rfl | rfl
    · exact ⟨inl (f₀ k), by simp [P]⟩
    · exact ⟨inr (Fin.castAdd _ (f₁ k)), by simp [P]⟩
    · exact ⟨inr (Fin.natAdd _ (f₂ k)), by simp [P]⟩
  obtain ⟨M, hM, hT⟩ := exists_disc_tangle hC hL v hψ.continuousOn hψi.injOn hlohi
    (strictMono_cableRow _ _) hrow (Equiv.ofBijective P ⟨hinj, hsurj⟩) hP
    (fun p hp => (hbox _ (mem_image_of_mem ψ hp)).1) (fun p hp hlev => by
      obtain ⟨-, hl, hh⟩ := hbox _ (mem_image_of_mem ψ hp.2)
      have key : ∀ {h : Fin nE × Bool} {x y : ℝ}, h ∈ G.halfEdges v → EndsAt G ψ h x y →
          |(ψ p).1 - x| ≤ 1 / 20 → (ψ p).2 = y → p ∈ G.vertexPoints colour v := by
        intro h x y hv he hx hy
        obtain ⟨s, hs, hsp⟩ := he.exists_of_mem hx hy
        obtain ⟨k, hk⟩ := (hC.2.1 h.1 h.2).subset ⟨hp.1, s, hs, hψi hsp⟩
        exact ⟨h, hv, k, hk⟩
      rcases hlev with e | e
      · exact key h₀ he₀ (hl e) e
      · exact (hh e).elim (fun hx => key h₁ he₁ hx e) fun hx => key h₂ he₂ hx e)
  refine ⟨M, image_inter hψi ▸ hT, fun i i' e => ?_, fun t t' e hiff => ?_⟩
  · have := hM (inl i)
    rw [e] at this
    exact this rfl
  · have := hM (inr t)
    rw [e] at this
    cases t using Fin.addCases with
    | left j =>
      cases t' using Fin.addCases with
      | left j' => exact this (by show (P _).1 = (P _).1; rw [hPl, hPl])
      | right j' => simp at hiff
    | right j =>
      cases t' using Fin.addCases with
      | left j' => simp at hiff
      | right j' => exact this (by show (P _).1 = (P _).1; rw [hPr, hPr])

/-- The diagram of a strip read on a colour equal to its own. -/
theorem partner_cast {n : ℕ} {e : Fin nE} (hn : colour e = n) (D' : TemperleyLiebB.Diagram n n)
    (hD : ∀ z, (D e).1 (Sum.map (Fin.cast hn.symm) (Fin.cast hn.symm) z) =
      Sum.map (Fin.cast hn.symm) (Fin.cast hn.symm) (D'.1 z)) :
    ∃ E : Fin n ⊕ Fin n ≃ Fin (colour e) ⊕ Fin (colour e),
      (∀ i, E (inl i) = inl (Fin.cast hn.symm i) ∧ E (inr i) = inr (Fin.cast hn.symm i)) ∧
      ∀ z, (D e).1 (E z) = E (D'.1 z) := by
  subst hn
  refine ⟨Equiv.refl _, fun i => ⟨rfl, rfl⟩, fun z => ?_⟩
  simpa [Sum.map_id_id] using hD z

/-- **A rising strip.**  A state is carried to the tangle of its diagram. -/
theorem isPlanarTangle_rising_strip (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hψ : Continuous ψ) (hψi : Injective ψ)
    {e : Fin nE} {n : ℕ} (hn : colour e = n) (D' : TemperleyLiebB.Diagram n n)
    (hD : ∀ z, (D e).1 (Sum.map (Fin.cast hn.symm) (Fin.cast hn.symm) z) =
      Sum.map (Fin.cast hn.symm) (Fin.cast hn.symm) (D'.1 z))
    {x₀ x₁ lo hi : ℝ} (hlohi : lo < hi)
    (hends : ∀ s ∈ Icc (-1 : ℝ) 1,
      ψ (G.strip e (0, s)) = (x₀ + s / 20, lo) ∧ ψ (G.strip e (1, s)) = (x₁ + s / 20, hi))
    (hbox : ∀ p ∈ stripSquare, (ψ (G.strip e p)).2 ∈ Icc lo hi ∧
      ((ψ (G.strip e p)).2 = lo → p.1 = 0 ∨ p.1 = 1) ∧
      ((ψ (G.strip e p)).2 = hi → p.1 = 0 ∨ p.1 = 1)) :
    IsPlanarTangle (cableRow n x₀) (cableRow n x₁) lo hi
      (ψ '' C ∩ ψ '' (G.strip e '' stripSquare)) (toMatching D') 0 := by
  obtain ⟨E, hE, hED⟩ := partner_cast hn D' hD
  have hc : ∀ k : Fin n, cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  obtain ⟨M, hM, hT⟩ := exists_strip_tangle hC hL e hψ.continuousOn hψi.injOn hlohi
    (strictMono_cableRow n x₀) (strictMono_cableRow n x₁) E (by
      rintro (i | i) <;>
        simp [hE, _root_.Skein.StripGraph.diagramPoint, _root_.Skein.StripGraph.endPoint,
          _root_.Skein.cableCentre_cast, (hends _ (hc i)).1, (hends _ (hc i)).2, stripEnd,
          cableRow])
    (fun p hp => (hbox p hp).1) fun p hp h => h.elim (hbox p hp).2.1 (hbox p hp).2.2
  obtain rfl : M = toMatching D' := PlanarMatching.ext (funext fun z => E.injective (by
    rw [hM, hED, TemperleyLiebB.Diagram.toMatching_partner]))
  exact image_inter hψi ▸ hT

/-- **A falling strip** with the straight diagram carries straight strands. -/
theorem isPlanarTangle_falling_strip (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hψ : Continuous ψ) (hψi : Injective ψ)
    {e : Fin nE} {n : ℕ} (hn : colour e = n) (hD : ∀ z, (D e).1 z = Sum.swap z)
    {x₀ x₁ lo hi : ℝ} (hlohi : lo < hi)
    (hends : ∀ s ∈ Icc (-1 : ℝ) 1,
      ψ (G.strip e (0, s)) = (x₁ - s / 20, hi) ∧ ψ (G.strip e (1, s)) = (x₀ - s / 20, lo))
    (hbox : ∀ p ∈ stripSquare, (ψ (G.strip e p)).2 ∈ Icc lo hi ∧
      ((ψ (G.strip e p)).2 = lo → p.1 = 0 ∨ p.1 = 1) ∧
      ((ψ (G.strip e p)).2 = hi → p.1 = 0 ∨ p.1 = 1)) :
    IsPlanarTangle (cableRow n x₀) (cableRow n x₁) lo hi
      (ψ '' C ∩ ψ '' (G.strip e '' stripSquare)) (PlanarMatching.id n) 0 := by
  subst hn
  have hc : ∀ k : Fin (colour e), cableCentre _ k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  let E : Fin (colour e) ⊕ Fin (colour e) ≃ Fin (colour e) ⊕ Fin (colour e) :=
    (Equiv.sumCongr Fin.revPerm Fin.revPerm).trans (Equiv.sumComm _ _)
  obtain ⟨M, hM, hT⟩ := exists_strip_tangle hC hL e hψ.continuousOn hψi.injOn hlohi
    (strictMono_cableRow _ x₀) (strictMono_cableRow _ x₁) E (by
      rintro (i | i) <;>
        simp [E, _root_.Skein.StripGraph.diagramPoint, _root_.Skein.StripGraph.endPoint, stripEnd,
          (hends _ (hc i.rev)).1, (hends _ (hc i.rev)).2] <;>
        simp [cableRow, cableCentre_rev, neg_div, sub_neg_eq_add])
    (fun p hp => (hbox p hp).1) fun p hp h => h.elim (hbox p hp).2.1 (hbox p hp).2.2
  obtain rfl : M = PlanarMatching.id _ := PlanarMatching.ext (funext fun z => E.injective (by
    rw [hM, hD]; rcases z with i | i <;> simp [E]))
  exact image_inter hψi ▸ hT

/-- **A strip with both windows below** carries its diagram bent into a cup. -/
theorem exists_cup_strip (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hψ : Continuous ψ) (hψi : Injective ψ)
    {e : Fin nE} {n : ℕ} (hn : colour e = n) (D' : TemperleyLiebB.Diagram n n)
    (hD : ∀ z, (D e).1 (Sum.map (Fin.cast hn.symm) (Fin.cast hn.symm) z) =
      Sum.map (Fin.cast hn.symm) (Fin.cast hn.symm) (D'.1 z))
    {x₀ x₁ lo hi : ℝ} (hlohi : lo < hi) (hx : x₀ + 1 / 10 ≤ x₁)
    (hends : ∀ s ∈ Icc (-1 : ℝ) 1,
      ψ (G.strip e (0, s)) = (x₀ + s / 20, hi) ∧ ψ (G.strip e (1, s)) = (x₁ - s / 20, hi))
    (hbox : ∀ p ∈ stripSquare, lo < (ψ (G.strip e p)).2 ∧ (ψ (G.strip e p)).2 ≤ hi ∧
      ((ψ (G.strip e p)).2 = hi → p.1 = 0 ∨ p.1 = 1)) :
    ∃ M : PlanarMatching 0 (n + n),
      IsPlanarTangle Fin.elim0 (Fin.append (cableRow n x₀) (cableRow n x₁)) lo hi
        (ψ '' C ∩ ψ '' (G.strip e '' stripSquare)) M 0 ∧
      ∀ z, M.partner (inr (bentPoint z)) = inr (bentPoint (D'.1 z)) := by
  obtain ⟨E', hE', hED⟩ := partner_cast hn D' hD
  have hc : ∀ k : Fin n, cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hb : Bijective fun z : Fin n ⊕ Fin n => (inr (bentPoint z) : Fin 0 ⊕ Fin (n + n)) := by
    refine ⟨fun z w h => boundaryPosition_injective (congrArg Fin.val (Sum.inr.inj h) :), ?_⟩
    rintro (i | r)
    · exact i.elim0
    · obtain ⟨z, rfl⟩ := PlanarMatching.bentPoint_surjective r
      exact ⟨z, rfl⟩
  let E := (Equiv.ofBijective _ hb).symm.trans E'
  have hEb : ∀ z, E (inr (bentPoint z)) = E' z := fun z =>
    congrArg E' ((Equiv.symm_apply_eq _).2 rfl)
  have hrow : StrictMono (Fin.append (cableRow n x₀) (cableRow n x₁)) :=
    strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _) fun i j => by
      have h1 := (cableRow_mem x₀ i).2
      have h2 := (cableRow_mem x₁ j).1
      linarith
  obtain ⟨M, hM, hT⟩ := exists_strip_tangle hC hL e hψ.continuousOn hψi.injOn hlohi
    (x := Fin.elim0) (fun i => i.elim0) hrow E (by
      rintro (i | r)
      · exact i.elim0
      obtain ⟨z, rfl⟩ := PlanarMatching.bentPoint_surjective r
      rw [hEb]
      rcases z with i | i
      · have : bentPoint (inl i : Fin n ⊕ Fin n) = Fin.castAdd n i := Fin.ext (by simp [bentPoint])
        simp [hE', this, _root_.Skein.StripGraph.diagramPoint, _root_.Skein.StripGraph.endPoint,
          _root_.Skein.cableCentre_cast, (hends _ (hc i)).1, stripEnd, cableRow]
      · have : bentPoint (inr i : Fin n ⊕ Fin n) = Fin.natAdd n i.rev :=
          Fin.ext (by simp [bentPoint]; omega)
        simp [hE', this, _root_.Skein.StripGraph.diagramPoint, _root_.Skein.StripGraph.endPoint,
          _root_.Skein.cableCentre_cast, (hends _ (hc i)).2, stripEnd, -Fin.natAdd_eq_addNat]
        simp [cableRow, cableCentre_rev, neg_div, sub_eq_add_neg])
    (fun p hp => ⟨(hbox p hp).1.le, (hbox p hp).2.1⟩) fun p hp h =>
      h.elim (fun e => absurd e (hbox p hp).1.ne') (hbox p hp).2.2
  refine ⟨M, image_inter hψi ▸ hT, fun z => E.injective ?_⟩
  rw [hM, hEb, hEb, hED]

end Canon.BHMVPlanar

end
