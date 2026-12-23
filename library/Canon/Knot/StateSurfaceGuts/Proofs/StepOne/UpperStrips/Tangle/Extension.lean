/-
One crossing more under a tangle with labels of the upper ball.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Certificate

/-!
# One crossing more

A tangle with one crossing more contains the old one by a map of darts that takes the two old
ends to two slots of the new crossing.  Labels, faces, circles and joined strands of the old
tangle go over to the new one.

## Main definitions

* `SkeinStructure.Guts.UpperTangle.Extension`: the tangle with one crossing more.

## Main results

* `SkeinStructure.Guts.UpperTangle.exists_extension`
* `SkeinStructure.Guts.UpperTangle.Extension.isValid`,
  `SkeinStructure.Guts.UpperTangle.Extension.joined`
-/

namespace SkeinStructure.Guts.UpperTangle

open Diagram Relation Sum

variable {T T' : TangleB.PD 2 2} {b₁ b₂ : Fin 2 ⊕ Fin 2} {a₁ a₂ o₁ o₂ : ZMod 4}

/-- `T'` is `T` with one crossing more: the old ends `b₁`, `b₂` become the slots `a₁`, `a₂` of
the new crossing, whose slots `o₁`, `o₂` are joined to these ends. -/
structure Extension (T T' : TangleB.PD 2 2) (b₁ b₂ : Fin 2 ⊕ Fin 2) (a₁ a₂ o₁ o₂ : ZMod 4) where
  /-- The darts of the old tangle in the new one. -/
  map : T.Dart → T'.Dart
  /-- The old crossings in the new tangle. -/
  old : Fin T.numCrossings → Fin T'.numCrossings
  /-- The new crossing. -/
  new : Fin T'.numCrossings
  /-- The old edges stay. -/
  map_edge : ∀ x, T'.edge (map x) = map (T.edge x)
  /-- The old slots stay. -/
  map_slot : ∀ c j, map (slot T c j) = slot T' (old c) j
  /-- The other ends stay. -/
  map_end : ∀ z, z ≠ b₁ → z ≠ b₂ → map (inr z) = inr z
  /-- The first old end. -/
  map_fst : map (inr b₁) = slot T' new a₁
  /-- The second old end. -/
  map_snd : map (inr b₂) = slot T' new a₂
  /-- The first new edge. -/
  edge_fst : T'.edge (slot T' new o₁) = inr b₁
  /-- The second new edge. -/
  edge_snd : T'.edge (slot T' new o₂) = inr b₂
  /-- The crossings. -/
  crossing_cases : ∀ c, c = new ∨ ∃ d, c = old d
  /-- The four slots of the new crossing. -/
  slot_cover : ∀ j, j = a₁ ∨ j = a₂ ∨ j = o₁ ∨ j = o₂
  /-- Labels of the old tangle extend. -/
  exists_label : ∀ (g : T.Dart → ℕ) (col : ZMod 4 → ℕ) (e : Fin 2 ⊕ Fin 2 → ℕ),
    col a₁ = g (inr b₁) → col a₂ = g (inr b₂) → (∀ z, z ≠ b₁ → z ≠ b₂ → e z = g (inr z)) →
    ∃ F : T'.Dart → ℕ, (∀ x, F (map x) = g x) ∧ (∀ j, F (slot T' new j) = col j) ∧
      ∀ z, F (inr z) = e z

/-- One crossing added is an extension. -/
theorem exists_extension (T : TangleB.PD 2 2) {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i}
    {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool} {hP}
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hcov : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂) :
    Nonempty (Extension T (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) b₁ b₂
      (slotOf pos (κ i₁)) (slotOf pos (κ i₂)) (slotOf pos i₁) (slotOf pos i₂)) := by
  obtain ⟨K, hK, hKs, hKo, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  let A := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  have hlast : A.oddOver (Fin.last _) = pos := by simp [A, addCrossing]
  have hcast : ∀ c : Fin T.numCrossings, A.oddOver (Fin.castSucc c) = T.oddOver c := fun c => by
    simp [A, addCrossing]
  have hnew : ∀ j, slot A (Fin.last _) (slotOf pos j) = inl (Fin.last _, j) := fun j => by
    show (inl (Fin.last _, slotIndex (A.oddOver (Fin.last _)) (slotOf pos j)) : A.Dart) = _
    rw [hlast, slotIndex_slotOf]
    rfl
  refine ⟨{
    map := K, old := Fin.castSucc, new := Fin.last _
    map_edge := hK
    map_slot := fun c j => ?_
    map_end := hKo
    map_fst := hK₁.trans (hnew _).symm
    map_snd := hK₂.trans (hnew _).symm
    edge_fst := (congrArg A.edge (hnew i₁)).trans hD₁
    edge_snd := (congrArg A.edge (hnew i₂)).trans hD₂
    crossing_cases := fun c => Fin.lastCases (.inl rfl) (fun d => .inr ⟨d, rfl⟩) c
    slot_cover := fun j => ?_
    exists_label := fun g col e h₁ h₂ ho => ?_ }⟩
  · show K (inl (c, slotIndex (T.oddOver c) j)) = inl (Fin.castSucc c, slotIndex (A.oddOver _) j)
    rw [hKs, hcast]
  · rcases hcov (slotIndex pos j) with h | h | h | h <;>
      simp [← h, slotOf_slotIndex]
  · let G : Fin (T.numCrossings + 1) × ZMod 4 → ℕ := fun d =>
      Fin.lastCases (motive := fun _ => ℕ) (col (slotOf pos d.2)) (fun c => g (inl (c, d.2))) d.1
    let F : A.Dart → ℕ := Sum.elim G e
    have hl : ∀ i, F (inl (Fin.last _, i)) = col (slotOf pos i) := fun i => by
      show Fin.lastCases (motive := fun _ => ℕ) (col (slotOf pos i)) (fun c => g (inl (c, i)))
        (Fin.last T.numCrossings) = _
      exact Fin.lastCases_last
    refine ⟨F, ?_, fun j => ?_, fun z => rfl⟩
    · rintro (⟨c, i⟩ | z)
      · rw [hKs]
        show Fin.lastCases (motive := fun _ => ℕ) (col (slotOf pos i)) (fun c => g (inl (c, i)))
          (Fin.castSucc c) = _
        exact Fin.lastCases_castSucc _
      · by_cases hz₁ : z = b₁
        · rw [hz₁]
          exact (congrArg F hK₁).trans ((hl _).trans h₁)
        by_cases hz₂ : z = b₂
        · rw [hz₂]
          exact (congrArg F hK₂).trans ((hl _).trans h₂)
        rw [hKo z hz₁ hz₂]
        exact ho z hz₁ hz₂
    · show F (inl (Fin.last _, slotIndex (A.oddOver (Fin.last _)) j)) = _
      rw [hlast, hl, slotOf_slotIndex]

namespace Extension

variable (X : Extension T T' b₁ b₂ a₁ a₂ o₁ o₂)

/-- The darts of the new tangle. -/
theorem dart_cases (x : T'.Dart) : (∃ y, x = X.map y) ∨ x = slot T' X.new o₁ ∨
    x = slot T' X.new o₂ ∨ x = inr b₁ ∨ x = inr b₂ := by
  rcases x with ⟨c, i⟩ | z
  · have hx : (inl (c, i) : T'.Dart) = slot T' c (slotOf (T'.oddOver c) i) := by
      simp [slot, slotIndex_slotOf]
    rcases X.crossing_cases c with e | ⟨d, e⟩
    · subst e
      rcases X.slot_cover (slotOf (T'.oddOver X.new) i) with e | e | e | e <;> rw [hx, e]
      exacts [.inl ⟨_, X.map_fst.symm⟩, .inl ⟨_, X.map_snd.symm⟩, .inr (.inl rfl),
        .inr (.inr (.inl rfl))]
    · subst e
      rw [hx, ← X.map_slot]
      exact .inl ⟨_, rfl⟩
  · by_cases h₁ : z = b₁
    · exact .inr (.inr (.inr (.inl (congrArg inr h₁))))
    by_cases h₂ : z = b₂
    · exact .inr (.inr (.inr (.inr (congrArg inr h₂))))
    exact .inl ⟨_, (X.map_end z h₁ h₂).symm⟩

/-- The over slots of the new tangle. -/
theorem over_cases {z : T'.Dart} (hz : IsOver T' z) : (∃ w, IsOver T w ∧ z = X.map w) ∨
    z = slot T' X.new 1 ∨ z = slot T' X.new 3 := by
  obtain ⟨c, j, hj, rfl⟩ := hz
  rcases X.crossing_cases c with e | ⟨d, e⟩
  · subst e
    rcases hj with rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr rfl)]
  · subst e
    exact .inl ⟨_, ⟨d, j, hj, rfl⟩, (X.map_slot d j).symm⟩

/-- Faces go over. -/
theorem faceJoined {x y : T.Dart} (h : FaceJoined T x y) : FaceJoined T' (X.map x) (X.map y) := by
  induction h with
  | rel u v h =>
    cases h with
    | turn c j =>
      refine .rel _ _ ?_
      rw [← X.map_edge, X.map_slot, X.map_slot]
      exact .turn _ _
  | refl u => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact i.trans _ _ _ j

/-- Circles go over. -/
theorem circleJoined {x y : T.Dart} (h : CircleJoined T x y) :
    CircleJoined T' (X.map x) (X.map y) := by
  induction h with
  | rel u v h =>
    refine .rel _ _ ?_
    cases h with
    | edge => rw [← X.map_edge]; exact .edge _
    | arc c => rw [X.map_slot, X.map_slot]; exact .arc _
    | arc' c => rw [X.map_slot, X.map_slot]; exact .arc' _
  | refl u => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact i.trans _ _ _ j

variable {f : Labels T'} {g : Labels T} {φ : ℕ → ℕ} {Fr Fr' : Finset ℕ}

/-- Valid labels that continue valid ones and obey the equations at the new crossing. -/
theorem isValid (hg : g.IsValid) (hf : ∀ x, f.face (X.map x) = g.face x)
    (hc : ∀ x, f.circle (X.map x) = g.circle x) (hv : ∀ x, f.value (X.map x) = φ (g.value x))
    (hedge₁ : f.circle (inr b₁) = f.circle (slot T' X.new o₁))
    (hedge₂ : f.circle (inr b₂) = f.circle (slot T' X.new o₂))
    (harc : f.circle (slot T' X.new 1) = f.circle (slot T' X.new 0))
    (harc' : f.circle (slot T' X.new 3) = f.circle (slot T' X.new 2))
    (hface : ∀ j, f.face (T'.edge (slot T' X.new j)) = f.face (slot T' X.new (j - 1)))
    (hvalue : f.value (T'.edge (slot T' X.new 1)) = f.value (slot T' X.new 0) ∧
      f.value (slot T' X.new 0) = f.value (slot T' X.new 3) ∧
      f.value (T'.edge (slot T' X.new 3)) = f.value (slot T' X.new 2) ∧
      f.value (slot T' X.new 2) = f.value (slot T' X.new 1)) : f.IsValid := by
  constructor
  · intro x
    rcases X.dart_cases x with ⟨y, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [X.map_edge, hc, hc, hg.circle_edge]
    · rw [X.edge_fst, hedge₁]
    · rw [X.edge_snd, hedge₂]
    · rw [← X.edge_fst, T'.edge_edge, X.edge_fst, hedge₁]
    · rw [← X.edge_snd, T'.edge_edge, X.edge_snd, hedge₂]
  all_goals intro c
  all_goals obtain rfl | ⟨d, rfl⟩ := X.crossing_cases c
  · exact harc
  · simp only [← X.map_slot, hc, hg.circle_arc]
  · exact harc'
  · simp only [← X.map_slot, hc, hg.circle_arc']
  · exact hface
  · intro j
    simp only [← X.map_slot, X.map_edge, hf, hg.face_edge]
  · exact hvalue.1
  · simp only [← X.map_slot, X.map_edge, hv, hg.value_edge]
  · exact hvalue.2.1
  · simp only [← X.map_slot, hv, hg.value_band]
  · exact hvalue.2.2.1
  · simp only [← X.map_slot, X.map_edge, hv, hg.value_edge']
  · exact hvalue.2.2.2
  · simp only [← X.map_slot, hv, hg.value_band']

/-- Bigons go over if the new crossing has no label that was private. -/
theorem isBigon (hf : ∀ x, f.face (X.map x) = g.face x)
    (hc : ∀ x, f.circle (X.map x) = g.circle x) (hFr : Fr' ⊆ Fr)
    (hnew : ∀ j, j = 1 ∨ j = 3 →
      f.face (slot T' X.new j) ∉ Fr' ∧ f.circle (slot T' X.new j) ∉ Fr')
    {R : T.Dart → T.Dart → Prop} {R' : T'.Dart → T'.Dart → Prop}
    (hR : ∀ x y, R x y → R' (X.map x) (X.map y)) {c j c' j'} (h : IsBigon g Fr' R c j c' j') :
    IsBigon f Fr R' (X.old c) j (X.old c') j' where
  isOver := h.isOver
  isOver' := h.isOver'
  face_joined := by simpa only [X.map_slot] using X.faceJoined h.face_joined
  circle_joined := by simpa only [X.map_slot] using hR _ _ h.circle_joined
  circle_joined' := by simpa only [X.map_slot] using hR _ _ h.circle_joined'
  mem := by
    rw [← X.map_slot, hf, hc]
    exact h.mem.imp (fun e => hFr e) fun e => hFr e
  unique z hz e e' := by
    rw [← X.map_slot, hf] at e
    rw [← X.map_slot, hc] at e'
    rcases X.over_cases hz with ⟨w, hw, rfl⟩ | rfl | rfl
    · rw [hf] at e
      rw [hc] at e'
      rw [h.unique w hw e e', X.map_slot]
    · rcases h.mem with hm | hm
      exacts [absurd (e ▸ hm) (hnew 1 (.inl rfl)).1, absurd (e' ▸ hm) (hnew 1 (.inl rfl)).2]
    · rcases h.mem with hm | hm
      exacts [absurd (e ▸ hm) (hnew 3 (.inr rfl)).1, absurd (e' ▸ hm) (hnew 3 (.inr rfl)).2]

/-- Joined strands go over. -/
theorem joined (hf : ∀ x, f.face (X.map x) = g.face x)
    (hc : ∀ x, f.circle (X.map x) = g.circle x) (hFr : Fr' ⊆ Fr)
    (hnew : ∀ j, j = 1 ∨ j = 3 →
      f.face (slot T' X.new j) ∉ Fr' ∧ f.circle (slot T' X.new j) ∉ Fr')
    {R : T.Dart → T.Dart → Prop} {R' : T'.Dart → T'.Dart → Prop}
    (hR : ∀ x y, R x y → R' (X.map x) (X.map y)) {x y : T.Dart} (h : Joined g Fr' R x y) :
    Joined f Fr R' (X.map x) (X.map y) := by
  induction h with
  | rel u v h =>
    refine .rel _ _ ?_
    cases h with
    | edge => rw [← X.map_edge]; exact .edge _
    | straightOn c => rw [X.map_slot, X.map_slot]; exact .straightOn _
    | bigon hb => rw [X.map_slot, X.map_slot]; exact .bigon (X.isBigon hf hc hFr hnew hR hb)
  | refl u => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact i.trans _ _ _ j

end Extension

end SkeinStructure.Guts.UpperTangle
