/-
Primality of the reduced Montesinos diagrams whose slopes are all positive.
-/
import Canon.Lemmas.Diagram.Montesinos.Alternation
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# Reduced Montesinos diagrams of positive slopes are prime

The regions of an alternating diagram are circles of its two constant states, so the diagram is
prime as soon as some colourings of the two states together tell any two arcs apart.  For a tangle
drawing in which all overcrossing strands have positive slope such a pair of colourings gives the
first colours `0`, `1` to the left and right ends and the second colours `0`, `1` to the top and
bottom ends.  A twist on any side keeps them, the two colours of the new end arcs being new; a sum
keeps them, two arcs of different summands having equal colours only when they are joined; and for
a sum the left and right colour may be identified, which gives the numerator closure.

## Main definitions

* `Diagram.Montesinos.HasSeparation T e`: colourings of the two constant states, with the values
  `e` at the ends, that tell the arcs apart.

## Main results

* `Diagram.PD.IsAlternating.isPrime_of_separation`
* `FurtherTheory.IsReducedMontesinos.isPrime`
-/

namespace Diagram

/-- **A criterion for primality.**  An alternating code in one piece is prime if colourings of
its two constant states, taken together, tell any two arcs apart. -/
theorem PD.IsAlternating.isPrime_of_separation {D : PD} (h : D.IsAlternating)
    (hp : D.numPieces ≤ 1) {β : Type*} (f : Bool → D.Dart → β)
    (he : ∀ b d, f b (D.edge d) = f b d)
    (hs : ∀ b d, f b (D.smooth (fun _ => b) d) = f b d)
    (hsep : ∀ d d', (∀ b, f b d = f b d') → d' = d ∨ d' = D.edge d) : D.IsPrime := by
  have hstep : ∀ x, f (!D.isOver x) (D.nextCorner x) = f (!D.isOver x) x := fun x => by
    rw [PD.nextCorner_apply, ← PD.smooth_isOver D (D.edge x) (h x), hs, he]
  have hface : ∀ {x y}, D.nextCorner.SameCycle x y →
      f (!D.isOver x) x = f (!D.isOver x) y := by
    intro x y hxy
    obtain ⟨k, -, rfl⟩ := hxy.exists_pow_eq'
    induction k with
    | zero => rfl
    | succ k ih =>
      have := hstep ((D.nextCorner ^ k) x)
      rw [h.isOver_nextCorner_pow x k] at this
      rw [pow_succ', Equiv.Perm.mul_apply, this]
      exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  refine ⟨hp, fun d d' h₁ h₂ => ?_⟩
  have hov := h.isOver_eq_of_sameCycle h₁
  refine (hsep d d' fun b => ?_).resolve_right fun h' => ?_
  · have e₁ := hface h₁
    have e₂ := hface h₂
    rw [h, Bool.not_not, he, he] at e₂
    cases hb : D.isOver d <;> rw [hb] at e₁ e₂ <;> cases b <;> assumption
  · rw [h', h] at hov
    exact Bool.not_ne_self _ hov

end Diagram

namespace Diagram.Montesinos

open Sum (inl inr)

variable {T S : TangleB.PD 2 2}

/-- A pair of colourings of the two constant states that tells the arcs apart. -/
structure IsSeparating (T : TangleB.PD 2 2) (f : T.Dart → ℕ × ℕ) : Prop where
  /-- The two ends of an arc have the same colours. -/
  edge : ∀ x, f (T.edge x) = f x
  /-- The first colouring is constant along the arcs of the all-`A` smoothing. -/
  smooth_fst : ∀ c i, (f (inl (c, aPartner (T.oddOver c) i))).1 = (f (inl (c, i))).1
  /-- The second colouring is constant along the arcs of the all-`B` smoothing. -/
  smooth_snd : ∀ c i, (f (inl (c, aPartner (!T.oddOver c) i))).2 = (f (inl (c, i))).2
  /-- Two darts with the same two colours are on one arc. -/
  eq_or_eq_edge : ∀ {x y}, f x = f y → y = x ∨ y = T.edge x

/-- There are colourings that tell the arcs apart, with the colours `e` at the ends. -/
def HasSeparation (T : TangleB.PD 2 2) (e : Fin 2 ⊕ Fin 2 → ℕ × ℕ) : Prop :=
  ∃ f, IsSeparating T f ∧ ∀ z, f (inr z) = e z

/-- The colours `l`, `r` at left and right and `t`, `b` at top and bottom. -/
def boxEnds (l r t b : ℕ) (z : Fin 2 ⊕ Fin 2) : ℕ × ℕ :=
  (sideEnds l r z, capEnds t b z)

/-- The colours at the four darts of a crossing between the colours `l`, `r`, `t`, `b`. -/
def boxDarts (l r t b : ℕ) (i : ZMod 4) : ℕ × ℕ :=
  (if i = 0 ∨ i = 1 then l else r, if i = 0 ∨ i = 3 then t else b)

/-- The smoothings of a crossing with a rising overcrossing keep the colours of its darts. -/
theorem boxDarts_aPartner (l r t b : ℕ) (i : ZMod 4) :
    (boxDarts l r t b (aPartner true i)).1 = (boxDarts l r t b i).1 ∧
      (boxDarts l r t b (aPartner false i)).2 = (boxDarts l r t b i).2 := by
  obtain ⟨h₁, h₂⟩ : ((aPartner true i = 0 ∨ aPartner true i = 1) ↔ (i = 0 ∨ i = 1)) ∧
      ((aPartner false i = 0 ∨ aPartner false i = 3) ↔ (i = 0 ∨ i = 3)) :=
    (by decide : ∀ i : ZMod 4,
      ((aPartner true i = 0 ∨ aPartner true i = 1) ↔ (i = 0 ∨ i = 1)) ∧
        ((aPartner false i = 0 ∨ aPartner false i = 3) ↔ (i = 0 ∨ i = 3))) i
  exact ⟨if_congr h₁ rfl rfl, if_congr h₂ rfl rfl⟩

section AddCrossing

variable {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i}
  {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool} {hP}

/-- Separating colourings extend over a new crossing whose two new arcs get new colours. -/
theorem HasSeparation.addCrossing {e e' : Fin 2 ⊕ Fin 2 → ℕ × ℕ} (h : HasSeparation T e)
    {φ ψ : ℕ → ℕ} (hφ : φ.Injective) (hψ : ψ.Injective) (col : ZMod 4 → ℕ × ℕ) (hb : b₁ ≠ b₂)
    (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) (hcov : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂)
    (hA : ∀ i, (col (aPartner pos i)).1 = (col i).1)
    (hB : ∀ i, (col (aPartner (!pos) i)).2 = (col i).2)
    (h₁ : col (κ i₁) = Prod.map φ ψ (e b₁)) (h₂ : col (κ i₂) = Prod.map φ ψ (e b₂))
    (h₁' : e' b₁ = col i₁) (h₂' : e' b₂ = col i₂)
    (ho : ∀ z, z ≠ b₁ → z ≠ b₂ → e' z = Prod.map φ ψ (e z))
    (hnew₁ : ∀ p, Prod.map φ ψ p ≠ col i₁) (hnew₂ : ∀ p, Prod.map φ ψ p ≠ col i₂)
    (hne : col i₁ ≠ col i₂) :
    HasSeparation (Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) e' := by
  obtain ⟨f, hf, hz⟩ := h
  obtain ⟨K, hK, hKs, hKo, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  let A := Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  let G : Fin (T.numCrossings + 1) × ZMod 4 → ℕ × ℕ := fun d =>
    Fin.lastCases (motive := fun _ => ℕ × ℕ) (col d.2)
      (fun c => Prod.map φ ψ (f (inl (c, d.2)))) d.1
  let F : A.Dart → ℕ × ℕ := Sum.elim G e'
  have hlast : ∀ i, F (inl (Fin.last _, i)) = col i := fun i => by
    show Fin.lastCases (motive := fun _ => ℕ × ℕ) (col i)
      (fun c => Prod.map φ ψ (f (inl (c, i)))) (Fin.last T.numCrossings) = _
    exact Fin.lastCases_last
  have hcast : ∀ (c : Fin T.numCrossings) (i : ZMod 4),
      F (inl (Fin.castSucc c, i)) = Prod.map φ ψ (f (inl (c, i))) := fun c i => by
    show Fin.lastCases (motive := fun _ => ℕ × ℕ) (col i)
      (fun c => Prod.map φ ψ (f (inl (c, i)))) (Fin.castSucc c) = _
    exact Fin.lastCases_castSucc _
  have hFK : ∀ x, F (K x) = Prod.map φ ψ (f x) := by
    rintro (⟨c, i⟩ | z)
    · exact (congrArg F (hKs c i)).trans (hcast c i)
    · by_cases hz₁ : z = b₁
      · rw [hz₁, hz]
        exact (congrArg F hK₁).trans ((hlast _).trans h₁)
      by_cases hz₂ : z = b₂
      · rw [hz₂, hz]
        exact (congrArg F hK₂).trans ((hlast _).trans h₂)
      rw [hKo z hz₁ hz₂, hz]
      exact ho z hz₁ hz₂
  have hF : ∀ x, F (A.edge x) = F x := fun x => by
    rcases addCrossing_cases hKs hKo hK₁ hK₂ hcov x with ⟨y, rfl⟩ | rfl | rfl | rfl | rfl
    · exact (congrArg F (hK y)).trans
        ((hFK _).trans ((congrArg (Prod.map φ ψ) (hf.edge y)).trans (hFK y).symm))
    · exact (congrArg F hD₁).trans (h₁'.trans (hlast i₁).symm)
    · exact (congrArg F hD₂).trans (h₂'.trans (hlast i₂).symm)
    · exact (congrArg F ((congrArg A.edge hD₁.symm).trans (A.edge_edge _))).trans
        ((hlast i₁).trans h₁'.symm)
    · exact (congrArg F ((congrArg A.edge hD₂.symm).trans (A.edge_edge _))).trans
        ((hlast i₂).trans h₂'.symm)
  refine ⟨F, ⟨hF, fun c i => ?_, fun c i => ?_, fun {x y} hxy => ?_⟩, fun z => rfl⟩
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [show A.oddOver (Fin.last _) = pos by simp [A, Diagram.addCrossing], hlast, hlast]
      exact hA i
    · rw [show A.oddOver (Fin.castSucc c) = T.oddOver c by simp [A, Diagram.addCrossing],
        hcast, hcast]
      exact congrArg φ (hf.smooth_fst c i)
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [show A.oddOver (Fin.last _) = pos by simp [A, Diagram.addCrossing], hlast, hlast]
      exact hB i
    · rw [show A.oddOver (Fin.castSucc c) = T.oddOver c by simp [A, Diagram.addCrossing],
        hcast, hcast]
      exact congrArg ψ (hf.smooth_snd c i)
  -- each arc has an old point or one of the two new darts on it
  have hrep : ∀ x : A.Dart, ∃ r, (x = r ∨ x = A.edge r) ∧
      ((∃ u, r = K u) ∨ r = inl (Fin.last _, i₁) ∨ r = inl (Fin.last _, i₂)) := fun x => by
    rcases addCrossing_cases hKs hKo hK₁ hK₂ hcov x with h | h | h | h | h
    · exact ⟨x, .inl rfl, .inl h⟩
    · exact ⟨x, .inl rfl, .inr (.inl h)⟩
    · exact ⟨x, .inl rfl, .inr (.inr h)⟩
    · exact ⟨_, .inr (h.trans hD₁.symm), .inr (.inl rfl)⟩
    · exact ⟨_, .inr (h.trans hD₂.symm), .inr (.inr rfl)⟩
  obtain ⟨r, hr, hr'⟩ := hrep x
  obtain ⟨s, hs, hs'⟩ := hrep y
  have hFr : ∀ {x r}, x = r ∨ x = A.edge r → F x = F r := fun h =>
    h.elim (congrArg F) fun h => (congrArg F h).trans (hF _)
  have hrs : F r = F s := (hFr hr).symm.trans (hxy.trans (hFr hs))
  suffices hsr : s = r ∨ s = A.edge r by
    have hee : ∀ z, A.edge (A.edge z) = z := A.edge_edge
    show y = x ∨ y = A.edge x
    rcases hr with hr | hr <;> rcases hs with hs | hs <;> rcases hsr with hsr | hsr
    all_goals
      rw [hs, hsr, hr]
      first
        | exact .inl rfl
        | exact .inr rfl
        | exact .inl (hee _)
        | exact .inr (hee _).symm
  rcases hr' with ⟨u, rfl⟩ | rfl | rfl <;> rcases hs' with ⟨v, rfl⟩ | rfl | rfl
  · rcases hf.eq_or_eq_edge
      ((hφ.prodMap hψ) ((hFK u).symm.trans (hrs.trans (hFK v)))) with rfl | rfl
    exacts [.inl rfl, .inr (hK u).symm]
  exacts [absurd ((hFK u).symm.trans (hrs.trans (hlast _))) (hnew₁ _),
    absurd ((hFK u).symm.trans (hrs.trans (hlast _))) (hnew₂ _),
    absurd ((hFK v).symm.trans (hrs.symm.trans (hlast _))) (hnew₁ _), .inl rfl,
    absurd ((hlast _).symm.trans (hrs.trans (hlast _))) hne,
    absurd ((hFK v).symm.trans (hrs.symm.trans (hlast _))) (hnew₂ _),
    absurd ((hlast _).symm.trans (hrs.symm.trans (hlast _))) hne, .inl rfl]

end AddCrossing

/-- An injective renaming that keeps the colour `k` and misses the other colour below `2`. -/
def keepColour (k n : ℕ) : ℕ := if n = k then k else n + 2

/-- Keeping a colour below `2` renames injectively. -/
theorem keepColour_injective {k : ℕ} (hk : k ≤ 1) : (keepColour k).Injective := fun m n h => by
  simp only [keepColour] at h
  split_ifs at h <;> omega

/-- `keepColour` misses the other colour below `2`. -/
theorem keepColour_ne {k j : ℕ} (hj : j ≤ 1) (hkj : k ≠ j) (n : ℕ) : keepColour k n ≠ j := by
  simp only [keepColour]
  split_ifs <;> omega

/-- A crossing on the right of a separated tangle. -/
theorem hTwist_boxEnds {m : ℕ} (h : HasSeparation T (boxEnds 0 m 0 1)) :
    HasSeparation (hTwist true T) (boxEnds 0 1 0 1) :=
  h.addCrossing (keepColour_injective zero_le_one) Function.injective_id
    (boxDarts (keepColour 0 m) 1 0 1) (by decide) (by decide) (by decide) (by decide)
    (fun i => (boxDarts_aPartner _ _ _ _ i).1) (fun i => (boxDarts_aPartner _ _ _ _ i).2)
    rfl rfl rfl rfl
    (by rintro (k | k) <;> fin_cases k <;> simp [boxEnds, sideEnds, capEnds, keepColour])
    (fun _ h => keepColour_ne le_rfl zero_ne_one _ (congrArg Prod.fst h))
    (fun _ h => keepColour_ne le_rfl zero_ne_one _ (congrArg Prod.fst h))
    (fun h => zero_ne_one (congrArg Prod.snd h))

/-- A crossing on the left of a separated tangle. -/
theorem leftTwist_boxEnds {m : ℕ} (h : HasSeparation T (boxEnds m 1 0 1)) :
    HasSeparation (leftTwist true T) (boxEnds 0 1 0 1) :=
  h.addCrossing (keepColour_injective le_rfl) Function.injective_id
    (boxDarts 0 (keepColour 1 m) 0 1) (by decide) (by decide) (by decide) (by decide)
    (fun i => (boxDarts_aPartner _ _ _ _ i).1) (fun i => (boxDarts_aPartner _ _ _ _ i).2)
    rfl rfl rfl rfl
    (by rintro (k | k) <;> fin_cases k <;> simp [boxEnds, sideEnds, capEnds, keepColour])
    (fun _ h => keepColour_ne zero_le_one one_ne_zero _ (congrArg Prod.fst h))
    (fun _ h => keepColour_ne zero_le_one one_ne_zero _ (congrArg Prod.fst h))
    (fun h => one_ne_zero (congrArg Prod.snd h))

/-- A crossing on top of a separated tangle. -/
theorem vTwist_boxEnds {m : ℕ} (h : HasSeparation T (boxEnds 0 1 m 1)) :
    HasSeparation (vTwist true T) (boxEnds 0 1 0 1) :=
  h.addCrossing Function.injective_id (keepColour_injective le_rfl)
    (boxDarts 0 1 0 (keepColour 1 m)) (by decide) (by decide) (by decide) (by decide)
    (fun i => (boxDarts_aPartner _ _ _ _ i).1) (fun i => (boxDarts_aPartner _ _ _ _ i).2)
    rfl rfl rfl rfl
    (by rintro (k | k) <;> fin_cases k <;> simp [boxEnds, sideEnds, capEnds, keepColour])
    (fun _ h => keepColour_ne zero_le_one one_ne_zero _ (congrArg Prod.snd h))
    (fun _ h => keepColour_ne zero_le_one one_ne_zero _ (congrArg Prod.snd h))
    (fun h => zero_ne_one (congrArg Prod.fst h))

/-- A crossing at the bottom of a separated tangle. -/
theorem bottomTwist_boxEnds {m : ℕ} (h : HasSeparation T (boxEnds 0 1 0 m)) :
    HasSeparation (bottomTwist true T) (boxEnds 0 1 0 1) :=
  h.addCrossing Function.injective_id (keepColour_injective zero_le_one)
    (boxDarts 0 1 (keepColour 0 m) 1) (by decide) (by decide) (by decide) (by decide)
    (fun i => (boxDarts_aPartner _ _ _ _ i).1) (fun i => (boxDarts_aPartner _ _ _ _ i).2)
    rfl rfl rfl rfl
    (by rintro (k | k) <;> fin_cases k <;> simp [boxEnds, sideEnds, capEnds, keepColour])
    (fun _ h => keepColour_ne le_rfl zero_ne_one _ (congrArg Prod.snd h))
    (fun _ h => keepColour_ne le_rfl zero_ne_one _ (congrArg Prod.snd h))
    (fun h => one_ne_zero (congrArg Prod.fst h))

/-- The horizontal arcs are told apart by different colours at top and bottom. -/
theorem hasSeparation_zeroTangle (a : ℕ) : HasSeparation zeroTangle (boxEnds a a 0 1) := by
  refine ⟨Sum.elim (fun d => d.1.elim0) (boxEnds a a 0 1),
    ⟨?_, fun c => c.elim0, fun c => c.elim0, ?_⟩, fun _ => rfl⟩
  · rintro (⟨c, -⟩ | k | k)
    · exact c.elim0
    all_goals fin_cases k <;> rfl
  · rintro (⟨c, -⟩ | k | k) (⟨c', -⟩ | k' | k') h
    all_goals first | exact c.elim0 | exact c'.elim0 | skip
    all_goals
      fin_cases k <;> fin_cases k' <;> simp [boxEnds, sideEnds, capEnds] at h <;>
        first | exact .inl rfl | exact .inr rfl

/-- The vertical arcs are told apart by different colours at left and right. -/
theorem hasSeparation_inftyTangle (a : ℕ) : HasSeparation inftyTangle (boxEnds 0 1 a a) := by
  refine ⟨Sum.elim (fun d => d.1.elim0) (boxEnds 0 1 a a),
    ⟨?_, fun c => c.elim0, fun c => c.elim0, ?_⟩, fun _ => rfl⟩
  · rintro (⟨c, -⟩ | k | k)
    · exact c.elim0
    all_goals fin_cases k <;> rfl
  · rintro (⟨c, -⟩ | k | k) (⟨c', -⟩ | k' | k') h
    all_goals first | exact c.elim0 | exact c'.elim0 | skip
    all_goals
      fin_cases k <;> fin_cases k' <;> simp [boxEnds, sideEnds, capEnds] at h <;>
        first | exact .inl rfl | exact .inr rfl

/-- Bands of rising overcrossings, at least one, are separated. -/
theorem hasSeparation_bandDrawing_aux : ∀ (l : List (ℕ × ℕ)) (h : Bool), l ≠ [] →
    (∀ b ∈ l, 0 < b.1 + b.2) → HasSeparation (bandDrawing true h l) (boxEnds 0 1 0 1)
  | [], _, hl, _ => absurd rfl hl
  | (i, j) :: l, h, _, hb => by
    let P : TangleB.PD 2 2 → Prop := fun X => HasSeparation X (boxEnds 0 1 0 1)
    have ih : l = [] ∨ P (bandDrawing true (!h) l) := by
      by_cases hl : l = []
      exacts [.inl hl, .inr (hasSeparation_bandDrawing_aux l _ hl
        fun b hb' => hb b (List.mem_cons_of_mem _ hb'))]
    have hij : 0 < i + j := hb (i, j) (List.mem_cons_self ..)
    cases h
    · refine band_induction (P := P) (fun X hX => bottomTwist_boxEnds hX)
        (fun X hX => vTwist_boxEnds hX) ?_
      rcases ih with rfl | ih
      exacts [.inr ⟨hij, bottomTwist_boxEnds (hasSeparation_inftyTangle 0),
        vTwist_boxEnds (hasSeparation_inftyTangle 1)⟩, .inl ih]
    · refine band_induction (P := P) (fun X hX => leftTwist_boxEnds hX)
        (fun X hX => hTwist_boxEnds hX) ?_
      rcases ih with rfl | ih
      exacts [.inr ⟨hij, leftTwist_boxEnds (hasSeparation_zeroTangle 1),
        hTwist_boxEnds (hasSeparation_zeroTangle 0)⟩, .inl ih]

/-- A tangle of positive slope that is not an integer is separated. -/
theorem hasSeparation_bandDrawing {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l)
    (hq : q.den ≠ 1) : HasSeparation (bandDrawing true true l) (boxEnds 0 1 0 1) := by
  obtain ⟨⟨i, j⟩, l', rfl, hl', ht, -, -⟩ := shape_of_isConstantSignBands h hq
  exact band_induction (P := fun X => HasSeparation X (boxEnds 0 1 0 1))
    (fun X hX => leftTwist_boxEnds hX) (fun X hX => hTwist_boxEnds hX)
    (.inl (hasSeparation_bandDrawing_aux l' false hl' ht))

/-- A pair that is on one arc and off two cuts is on one arc afterwards. -/
theorem detach_detach_of_pair {α : Type*} [DecidableEq α] {e : α → α}
    (h2 : ∀ x, e (e x) = x) {a b c d v w : α} (h : e v = w)
    (hv : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d) (hw : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d) :
    detach (detach e a b) c d v = w :=
  detach_of_pair (detach_detach h2 a b) (detach_of_pair h2 h hv.1 hw.1 hv.2.1 hw.2.1)
    hv.2.2.1 hw.2.2.1 hv.2.2.2 hw.2.2.2

/-- Two cuts join the partners of the first cut pair, and those of the second. -/
theorem detach_detach_partners {α : Type*} [DecidableEq α] {e : α → α}
    (h2 : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hea : e a ≠ c ∧ e a ≠ d) (heb : e b ≠ c ∧ e b ≠ d) :
    detach (detach e a b) c d (e a) = e b ∧ detach (detach e a b) c d (e c) = e d := by
  have h21 := detach_detach h2 a b
  have hne1 := detach_ne hne a b
  refine ⟨detach_of_pair h21 (detach_partner h2 hne hab) hea.1 heb.1 hea.2 heb.2, ?_⟩
  have hc : detach e a b c = e c := detach_of_pair h2 rfl hac.symm
    (fun h => hea.1 (by rw [← h, h2])) hbc.symm fun h => heb.1 (by rw [← h, h2])
  have hd : detach e a b d = e d := detach_of_pair h2 rfl had.symm
    (fun h => hea.2 (by rw [← h, h2])) hbd.symm fun h => heb.2 (by rw [← h, h2])
  have := detach_partner h21 hne1 hcd
  rwa [hc, hd] at this

/-- No arc of a separated tangle joins two ends. -/
theorem IsSeparating.edge_inr_ne {f : T.Dart → ℕ × ℕ} (h : IsSeparating T f)
    (hz : ∀ z, f (inr z) = boxEnds 0 1 0 1 z) (z z' : Fin 2 ⊕ Fin 2) :
    T.edge (inr z) ≠ inr z' := by
  intro he
  have h' : boxEnds 0 1 0 1 z' = boxEnds 0 1 0 1 z := by rw [← hz, ← hz, ← he, h.edge]
  have : z' = z := by
    rcases z with k | k <;> rcases z' with k' | k' <;> fin_cases k <;> fin_cases k' <;>
      simp [boxEnds, sideEnds, capEnds] at h' ⊢
  exact T.edge_ne _ (this ▸ he)

/-- The renaming of the second colouring of a summand: `0` and `1` stay, the others become apart
from those of the other summand. -/
def capRename (k n : ℕ) : ℕ := if n ≤ 1 then n else 2 * n + k

/-- The renaming of the first colouring of the second summand. -/
def sideRename (n : ℕ) : ℕ := if n = 0 then 2 else 2 * n - 1

/-- **The sum.**  A sum of separated tangles is separated, and so that arcs with the colours `0`
and `1` on the sides share only the colours `0` and `1` of top and bottom. -/
theorem exists_separating_tangleSum (hS : HasSeparation S (boxEnds 0 1 0 1))
    (hT : HasSeparation T (boxEnds 0 1 0 1)) :
    ∃ g, IsSeparating (tangleSum S T) g ∧ (∀ z, g (inr z) = boxEnds 0 1 0 1 z) ∧
      ∀ x y, (g x).1 = 0 → (g y).1 = 1 → (g x).2 = (g y).2 → (g x).2 ≤ 1 := by
  obtain ⟨f₁, hf₁, hz₁⟩ := hS
  obtain ⟨f₂, hf₂, hz₂⟩ := hT
  let F : S.Dart ⊕ T.Dart → ℕ × ℕ := Sum.elim (fun u => Prod.map (2 * ·) (capRename 0) (f₁ u))
    (fun w => Prod.map sideRename (capRename 1) (f₂ w))
  let g : (tangleSum S T).Dart → ℕ × ℕ := fun x =>
    F (sumIncl S.numCrossings T.numCrossings x)
  have hinj : Function.Injective (sumIncl S.numCrossings T.numCrossings) := fun x y h =>
    Option.some.inj ((sumProj_sumIncl _ _ x).symm.trans
      ((congrArg (sumProj _ _) h).trans (sumProj_sumIncl _ _ y)))
  have hi₁ : (Prod.map (2 * ·) (capRename 0) : ℕ × ℕ → _).Injective :=
    Function.Injective.prodMap (fun m n h => by simpa using h) fun m n h => by
      simp only [capRename] at h
      split_ifs at h <;> omega
  have hi₂ : (Prod.map sideRename (capRename 1)).Injective :=
    Function.Injective.prodMap (fun m n h => by
      simp only [sideRename] at h
      split_ifs at h <;> omega) fun m n h => by
      simp only [capRename] at h
      split_ifs at h <;> omega
  have hne : ∀ x, sumIncl S.numCrossings T.numCrossings x ≠ inl (inr endNE) ∧
      sumIncl S.numCrossings T.numCrossings x ≠ inr (inr endNW) ∧
      sumIncl S.numCrossings T.numCrossings x ≠ inl (inr endSE) ∧
      sumIncl S.numCrossings T.numCrossings x ≠ inr (inr endSW) := fun x => by
    simpa only [not_or] using sumIncl_ne S.numCrossings T.numCrossings x
  have hkeep : ∀ x y, Sum.map S.edge T.edge (sumIncl _ _ x) = sumIncl _ _ y →
      y = (tangleSum S T).edge x := fun x y h => hinj
    ((detach_detach_of_pair (edge_map_edge_map S T) h (hne x) (hne y)).symm.trans
      (sumIncl_edge S T x).symm)
  obtain ⟨hpN, hpS⟩ := detach_detach_partners (edge_map_edge_map S T) (edge_map_ne S T)
    (a := inl (inr endNE)) (b := inr (inr endNW)) (c := inl (inr endSE))
    (d := inr (inr endSW)) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    ⟨by simpa using hf₁.edge_inr_ne hz₁ _ _, by simp⟩
    ⟨by simp, by simpa using hf₂.edge_inr_ne hz₂ _ _⟩
  have hcut : ∀ x y, g x = g y → ∀ u w, sumIncl _ _ x = inl u → sumIncl _ _ y = inr w →
      y = (tangleSum S T).edge x := by
    intro x y hxy u w hu hw
    have hg : Prod.map (2 * ·) (capRename 0) (f₁ u) = Prod.map sideRename (capRename 1) (f₂ w) :=
      by simpa [g, F, hu, hw] using hxy
    simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, sideRename, capRename] at hg
    have hu₁ : (f₁ u).1 = 1 ∧ (f₂ w).1 = 0 := by
      have := hg.1
      split_ifs at this <;> omega
    have hv : (f₁ u).2 = (f₂ w).2 ∧ (f₁ u).2 ≤ 1 := by
      have := hg.2
      split_ifs at this <;> omega
    refine hinj (Eq.trans ?_ (sumIncl_edge S T x).symm)
    rw [hu, hw]
    have hnu := hu ▸ hne x
    have hnw := hw ▸ hne y
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv.2 with hv₀ | hv₀
    · have e₁ : u = S.edge (inr endNE) := (hf₁.eq_or_eq_edge
        ((hz₁ endNE).trans (Prod.ext hu₁.1.symm hv₀.symm))).resolve_left
          fun h => hnu.1 (congrArg inl h)
      have e₂ : w = T.edge (inr endNW) := (hf₂.eq_or_eq_edge
        ((hz₂ endNW).trans (Prod.ext hu₁.2.symm (hv₀.symm.trans hv.1)))).resolve_left
          fun h => hnw.2.1 (congrArg inr h)
      subst e₁ e₂
      exact hpN.symm
    · have e₁ : u = S.edge (inr endSE) := (hf₁.eq_or_eq_edge
        ((hz₁ endSE).trans (Prod.ext hu₁.1.symm hv₀.symm))).resolve_left
          fun h => hnu.2.2.1 (congrArg inl h)
      have e₂ : w = T.edge (inr endSW) := (hf₂.eq_or_eq_edge
        ((hz₂ endSW).trans (Prod.ext hu₁.2.symm (hv₀.symm.trans hv.1)))).resolve_left
          fun h => hnw.2.2.2 (congrArg inr h)
      subst e₁ e₂
      exact hpS.symm
  refine ⟨g, ⟨fun x => ?_, fun c => ?_, fun c => ?_, fun {x y} hxy => ?_⟩, ?_,
    fun x y hx hy hxy => ?_⟩
  · have hF : ∀ v, F (Sum.map S.edge T.edge v) = F v := by
      rintro (u | w)
      exacts [congrArg (Prod.map _ _) (hf₁.edge u), congrArg (Prod.map _ _) (hf₂.edge w)]
    show F _ = F _
    rw [sumIncl_edge]
    refine apply_detach (fun v => apply_detach hF ?_ v) ?_ _ <;>
      simp [F, hz₁, hz₂, boxEnds, sideEnds, capEnds, capRename, sideRename]
  · refine Fin.addCases (fun c i => ?_) (fun c i => ?_) c
    · simpa [g, F, sumIncl, oddOver_tangleSum_castAdd] using hf₁.smooth_fst c i
    · simpa [g, F, sumIncl, oddOver_tangleSum_natAdd] using
        congrArg sideRename (hf₂.smooth_fst c i)
  · refine Fin.addCases (fun c i => ?_) (fun c i => ?_) c
    · simpa [g, F, sumIncl, oddOver_tangleSum_castAdd] using
        congrArg (capRename 0) (hf₁.smooth_snd c i)
    · simpa [g, F, sumIncl, oddOver_tangleSum_natAdd] using
        congrArg (capRename 1) (hf₂.smooth_snd c i)
  · rcases hu : sumIncl _ _ x with u | u <;> rcases hw : sumIncl _ _ y with w | w
    · have : f₁ u = f₁ w := hi₁ (by simpa [g, F, hu, hw] using hxy)
      rcases hf₁.eq_or_eq_edge this with rfl | rfl
      exacts [.inl (hinj (hw.trans hu.symm)), .inr (hkeep x y (by rw [hu, hw]; rfl))]
    · exact .inr (hcut x y hxy u w hu hw)
    · refine .inr ?_
      rw [hcut y x hxy.symm w u hw hu, TangleB.PD.edge_edge]
    · have : f₂ u = f₂ w := hi₂ (by simpa [g, F, hu, hw] using hxy)
      rcases hf₂.eq_or_eq_edge this with rfl | rfl
      exacts [.inl (hinj (hw.trans hu.symm)), .inr (hkeep x y (by rw [hu, hw]; rfl))]
  · rintro (k | k) <;> fin_cases k <;>
      simp [g, F, sumIncl, hz₁, hz₂, boxEnds, sideEnds, capEnds, capRename, sideRename]
  · rcases hu : sumIncl _ _ x with u | u <;> rcases hw : sumIncl _ _ y with w | w <;>
      simp only [g, F, hu, hw, Sum.elim_inl, Sum.elim_inr, Prod.map_fst, Prod.map_snd,
        sideRename, capRename] at hx hy hxy ⊢ <;>
      split_ifs at hx hy hxy ⊢ <;> omega

/-- A row of separated tangles is separated. -/
theorem hasSeparation_row : ∀ L : List (TangleB.PD 2 2), L ≠ [] →
    (∀ X ∈ L, HasSeparation X (boxEnds 0 1 0 1)) →
    HasSeparation (L.foldr tangleSum zeroTangle) (boxEnds 0 1 0 1)
  | [], h, _ => absurd rfl h
  | X :: L, _, hL => by
    by_cases hnil : L = []
    · subst hnil
      rw [List.foldr_cons, List.foldr_nil, tangleSum_rightUnit]
      exact hL X (List.mem_cons_self ..)
    obtain ⟨g, h₁, h₂, -⟩ := exists_separating_tangleSum (hL X (List.mem_cons_self ..))
      (hasSeparation_row L hnil fun Y hY => hL Y (List.mem_cons_of_mem _ hY))
    exact ⟨g, h₁, h₂⟩

/-- The smoothing of the all-`B` state in terms of the strand on top. -/
theorem smooth_true_eq (D : PD) (c : D.Crossing) (i : ZMod 4) :
    D.smooth (fun _ => true) (c, i) = (c, aPartner (!D.oddOver c) i) := by
  have key : ∀ (b : Bool) (i : ZMod 4),
      (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) = aPartner (!b) i := by
    decide
  rw [← key, ← D.isOver_eq]
  unfold PD.smooth
  split <;> rfl

/-- If the arcs of a separated tangle with different colours on the sides share only the colours
of top and bottom, its numerator closure has colourings of its two constant states that tell the
arcs apart. -/
theorem exists_separation_numerator {U : TangleB.PD 2 2} {g : U.Dart → ℕ × ℕ}
    (hg : IsSeparating U g) (hz : ∀ z, g (inr z) = boxEnds 0 1 0 1 z)
    (hclose : ∀ x y, (g x).1 = 0 → (g y).1 = 1 → (g x).2 = (g y).2 → (g x).2 ≤ 1) :
    ∃ f : Bool → (numerator U).Dart → ℕ,
      (∀ b d, f b ((numerator U).edge d) = f b d) ∧
      (∀ b d, f b ((numerator U).smooth (fun _ => b) d) = f b d) ∧
      ∀ d d', (∀ b, f b d = f b d') → d' = d ∨ d' = (numerator U).edge d := by
  let merge : ℕ × ℕ → ℕ × ℕ := fun p => (if p.1 = 1 then 0 else p.1, p.2)
  let f : Bool → (numerator U).Dart → ℕ := fun b d =>
    if b then (merge (g (inl d))).2 else (merge (g (inl d))).1
  have hedge : ∀ d, merge (g (inl ((numerator U).edge d))) = merge (g (inl d)) := fun d => by
    have hm : ∀ x, merge (g (U.edge x)) = merge (g x) := fun x => congrArg merge (hg.edge x)
    refine (congrArg (fun x => merge (g x)) (inl_edge_numerator U d)).trans ?_
    refine apply_detach (g := fun x => merge (g x))
      (fun x => apply_detach (g := fun x => merge (g x)) hm ?_ x) ?_ _ <;>
        simp [merge, hz, boxEnds, sideEnds, capEnds]
  obtain ⟨hpN, hpS⟩ := detach_detach_partners U.edge_edge U.edge_ne
    (a := inr endNW) (b := inr endNE) (c := inr endSW) (d := inr endSE)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    ⟨hg.edge_inr_ne hz _ _, hg.edge_inr_ne hz _ _⟩
    ⟨hg.edge_inr_ne hz _ _, hg.edge_inr_ne hz _ _⟩
  have key : ∀ d d', (g (inl d)).1 = 0 → (g (inl d')).1 = 1 → (g (inl d)).2 = (g (inl d')).2 →
      d' = (numerator U).edge d := by
    intro d d' h₀ h₁ he
    refine Sum.inl_injective (Eq.trans ?_ (inl_edge_numerator U d).symm)
    have hpart : ∀ z v, g (inr z) = g (inl v) → inl v = U.edge (inr z) := fun z v h =>
      (hg.eq_or_eq_edge h).resolve_left (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hclose _ _ h₀ h₁ he) with hv | hv
    · rw [hpart endNW d ((hz _).trans (Prod.ext h₀.symm hv.symm)),
        hpart endNE d' ((hz _).trans (Prod.ext h₁.symm (hv.symm.trans he)))]
      exact hpN.symm
    · rw [hpart endSW d ((hz _).trans (Prod.ext h₀.symm hv.symm)),
        hpart endSE d' ((hz _).trans (Prod.ext h₁.symm (hv.symm.trans he)))]
      exact hpS.symm
  refine ⟨f, fun b d => ?_, fun b d => ?_, fun d d' h => ?_⟩
  · cases b
    exacts [congrArg Prod.fst (hedge d), congrArg Prod.snd (hedge d)]
  · obtain ⟨c, i⟩ := d
    cases b
    · exact (congrArg (f false) (smooth_numerator U (c, i))).trans
        (congrArg (fun n => if n = 1 then 0 else n) (hg.smooth_fst c i))
    · exact (congrArg (f true) ((smooth_true_eq (numerator U) c i).trans
        (congrArg (fun b => (c, aPartner (!b) i)) (oddOver_numerator U c)))).trans
          (hg.smooth_snd c i)
  have h₁ : (if (g (inl d)).1 = 1 then 0 else (g (inl d)).1) =
      if (g (inl d')).1 = 1 then 0 else (g (inl d')).1 := h false
  have h₂ : (g (inl d)).2 = (g (inl d')).2 := h true
  by_cases heq : (g (inl d)).1 = (g (inl d')).1
  · rcases hg.eq_or_eq_edge (Prod.ext heq h₂) with h' | h'
    · exact .inl (Sum.inl_injective h')
    · refine .inr (Sum.inl_injective (Eq.trans ?_ (inl_edge_numerator U d).symm))
      exact (detach_detach_of_pair U.edge_edge h'.symm (by simp) (by simp)).symm
  · have : ((g (inl d)).1 = 0 ∧ (g (inl d')).1 = 1) ∨
        ((g (inl d)).1 = 1 ∧ (g (inl d')).1 = 0) := by
      split_ifs at h₁ <;> omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inr (key d d' a b h₂)
    · exact .inr (by rw [key d' d b a h₂.symm, PD.edge_edge])

end Diagram.Montesinos

namespace FurtherTheory

open Diagram Diagram.Montesinos

/-- **A reduced Montesinos diagram of positive slopes is prime.** -/
theorem IsReducedMontesinos.isPrime {P : PD} {r : List ℚ} (h : IsReducedMontesinos P r)
    (hpos : ∀ q ∈ r, 0 < q) : P.IsPrime := by
  have halt : P.IsAlternating := h.isAlternating_iff.2 (.inl hpos)
  have hcount : r.countP (fun q => 0 < q) = r.length :=
    List.countP_eq_length.2 fun q hq => decide_eq_true (hpos q hq)
  have hp : P.numPieces ≤ 1 := by
    have := P.isConnected_iff_numPieces_add_loops.1
      (h.isConnected (by have := h.three_le_length; omega))
    omega
  have hlen := h.three_le_length
  have hden := h.den_ne_one
  obtain ⟨bs, hbs, hiso⟩ := h.exists_drawing
  obtain ⟨e, rot, hvia⟩ := (PD.iso_iff _ _).1 hiso
  obtain ⟨X, L, hne, hX, hL, hM⟩ : ∃ X L, L ≠ [] ∧ HasSeparation X (boxEnds 0 1 0 1) ∧
      (∀ Y ∈ L, HasSeparation Y (boxEnds 0 1 0 1)) ∧
      montesinosDrawing r bs = numerator (tangleSum X (L.foldr tangleSum zeroTangle)) := by
    unfold montesinosDrawing
    cases hbs with
    | nil => simp at hlen
    | @cons q l r bs hq hrest =>
      refine ⟨_, _, ?_, ?_, ?_, congrArg numerator List.foldr_cons⟩
      · cases hrest <;> simp at hlen ⊢
      · simp only [decide_eq_true (hpos q (List.mem_cons_self ..))]
        exact hasSeparation_bandDrawing hq (hden q (List.mem_cons_self ..))
      · have hden' := fun q' (h : q' ∈ r) => hden q' (List.mem_cons_of_mem _ h)
        have hpos' := fun q' (h : q' ∈ r) => hpos q' (List.mem_cons_of_mem _ h)
        clear * - hrest hden' hpos'
        induction hrest with
        | nil => simp
        | @cons q l r bs hq hrest ih =>
          rw [List.zipWith_cons_cons, List.forall_mem_cons]
          refine ⟨?_, ih (fun q h => hden' q (List.mem_cons_of_mem _ h))
            fun q h => hpos' q (List.mem_cons_of_mem _ h)⟩
          simp only [decide_eq_true (hpos' q (List.mem_cons_self ..))]
          exact hasSeparation_bandDrawing hq (hden' q (List.mem_cons_self ..))
  obtain ⟨f, he, hs, hsep⟩ : ∃ f : Bool → (montesinosDrawing r bs).Dart → ℕ,
      (∀ b d, f b ((montesinosDrawing r bs).edge d) = f b d) ∧
      (∀ b d, f b ((montesinosDrawing r bs).smooth (fun _ => b) d) = f b d) ∧
      ∀ d d', (∀ b, f b d = f b d') → d' = d ∨ d' = (montesinosDrawing r bs).edge d := by
    obtain ⟨g, hg, hz, hclose⟩ := exists_separating_tangleSum hX (hasSeparation_row L hne hL)
    rw [hM]
    exact exists_separation_numerator hg hz hclose
  refine halt.isPrime_of_separation hp (fun b d => f b (hvia.dartEquiv.symm d)) ?_ ?_ ?_
  · intro b d
    obtain ⟨d, rfl⟩ := hvia.dartEquiv.surjective d
    simp only [hvia.edge_dartEquiv, Equiv.symm_apply_apply, he]
  · intro b d
    obtain ⟨d, rfl⟩ := hvia.dartEquiv.surjective d
    simp only [hvia.smooth_dartEquiv, Equiv.symm_apply_apply, hs]
  · intro d d' hdd
    obtain ⟨d, rfl⟩ := hvia.dartEquiv.surjective d
    obtain ⟨d', rfl⟩ := hvia.dartEquiv.surjective d'
    simp only [hvia.edge_dartEquiv, EmbeddingLike.apply_eq_iff_eq]
    exact hsep d d' fun b => by simpa using hdd b

end FurtherTheory
