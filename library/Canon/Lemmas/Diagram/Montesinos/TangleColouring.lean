/-
Colourings of the all-A state of tangle diagrams with four ends.
-/
import Canon.Diagram.TangleSum
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.RationalLoops
import Canon.Lemmas.Diagram.TangleSumLeftUnit
import Mathlib.Algebra.Group.Basic

/-!
# Colourings of the all-`A` state of a tangle diagram

A colouring of a tangle diagram with four ends is constant along the arcs and along the arcs of
the all-`A` state and differs on opposite darts of every crossing.  This file follows colourings,
and the property of hanging together, through a new crossing and through a sum of tangles.

## Main definitions

* `Diagram.Montesinos.IsColouring T f`, `Diagram.Montesinos.HasColouring T e`: colourings, and the
  existence of one with given colours `e` at the ends.
* `Diagram.Montesinos.IsLinked T`: no free circle, no arc between two ends, and one piece.
* `Diagram.Montesinos.HasFlow T e ω u`: a colouring for which every potential of the weights `ω`
  rises between the ends by the rise of `u`.
-/

namespace Diagram.Montesinos

open Sum (inl inr)

variable {β : Type*} {T S : TangleB.PD 2 2}

/-- The dart to which the `A`-smoothing joins the dart `i`, by the strand on top. -/
def aPartner (b : Bool) (i : ZMod 4) : ZMod 4 := (if b then 1 else 3) - i

/-- The smoothing of the all-`A` state in terms of the strand on top. -/
theorem smooth_false_eq (D : PD) (c : D.Crossing) (i : ZMod 4) :
    D.smooth (fun _ => false) (c, i) = (c, aPartner (D.oddOver c) i) := by
  have key : ∀ (b : Bool) (i : ZMod 4),
      (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) = aPartner b i := by
    decide
  rw [← key, ← D.isOver_eq]
  unfold PD.smooth
  split <;> rfl

/-- A colouring of the all-`A` state with opposite darts of different colours. -/
structure IsColouring (T : TangleB.PD 2 2) (f : T.Dart → β) : Prop where
  /-- The two ends of an arc have one colour. -/
  edge : ∀ x, f (T.edge x) = f x
  /-- The two ends of an arc of the smoothing have one colour. -/
  smooth : ∀ c i, f (inl (c, aPartner (T.oddOver c) i)) = f (inl (c, i))
  /-- Opposite darts differ. -/
  ne : ∀ c i, f (inl (c, i + 2)) ≠ f (inl (c, i))

/-- There is a colouring with the colours `e` at the ends. -/
def HasColouring (T : TangleB.PD 2 2) (e : Fin 2 ⊕ Fin 2 → β) : Prop :=
  ∃ f : T.Dart → β, IsColouring T f ∧ ∀ z, f (inr z) = e z

/-- A colouring may be renamed injectively. -/
theorem HasColouring.comp {γ : Type*} {e : Fin 2 ⊕ Fin 2 → β} (h : HasColouring T e)
    {φ : β → γ} (hφ : Function.Injective φ) : HasColouring T (φ ∘ e) := by
  obtain ⟨f, hf, hz⟩ := h
  exact ⟨φ ∘ f, ⟨fun x => congrArg φ (hf.edge x), fun c i => congrArg φ (hf.smooth c i),
    fun c i hh => hf.ne c i (hφ hh)⟩, fun z => congrArg φ (hz z)⟩

/-- The ends, crossings and free circles of the tangle form one piece that meets every end at a
crossing. -/
structure IsLinked (T : TangleB.PD 2 2) : Prop where
  /-- There is no free circle. -/
  loops_eq : T.loops = 0
  /-- No arc joins two ends. -/
  edge_ne_inr : ∀ x y, T.edge (inr x) ≠ inr y
  /-- A function constant along the arcs and at each crossing is constant. -/
  eq_of_invariant : ∀ {γ : Type} (g : T.Dart → γ), (∀ x, g (T.edge x) = g x) →
    (∀ c i, g (inl (c, i)) = g (inl (c, 0))) → ∀ x y, g x = g y

section AddCrossing

variable {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i}
  {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool} {hP}

/-- Every dart of a diagram with one crossing more is an old point threaded, one of the two darts
joined to the two ends, or one of these ends. -/
theorem addCrossing_cases {K : T.Dart → (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).Dart}
    (hKs : ∀ c s, K (inl (c, s)) = inl (Fin.castSucc c, s))
    (hKo : ∀ z, z ≠ b₁ → z ≠ b₂ → K (inr z) = inr z)
    (hK₁ : K (inr b₁) = inl (Fin.last _, κ i₁)) (hK₂ : K (inr b₂) = inl (Fin.last _, κ i₂))
    (hcov : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂)
    (x : (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).Dart) :
    (∃ y, x = K y) ∨ x = inl (Fin.last _, i₁) ∨ x = inl (Fin.last _, i₂) ∨ x = inr b₁ ∨
      x = inr b₂ := by
  rcases x with ⟨c, i⟩ | z
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · rcases hcov i with rfl | rfl | rfl | rfl
      exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inl ⟨_, hK₁.symm⟩, .inl ⟨_, hK₂.symm⟩]
    · exact .inl ⟨_, (hKs c i).symm⟩
  · by_cases h₁ : z = b₁
    · exact .inr (.inr (.inr (.inl (congrArg inr h₁))))
    by_cases h₂ : z = b₂
    · exact .inr (.inr (.inr (.inr (congrArg inr h₂))))
    exact .inl ⟨_, (hKo z h₁ h₂).symm⟩

/-- A colouring extends over a new crossing. -/
theorem HasColouring.addCrossing {e e' : Fin 2 ⊕ Fin 2 → β} (h : HasColouring T e)
    (col : ZMod 4 → β) (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hcov : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂)
    (hs : ∀ i, col (aPartner pos i) = col i) (hne : ∀ i, col (i + 2) ≠ col i)
    (h₁ : col (κ i₁) = e b₁) (h₂ : col (κ i₂) = e b₂)
    (h₁' : e' b₁ = col i₁) (h₂' : e' b₂ = col i₂)
    (ho : ∀ z, z ≠ b₁ → z ≠ b₂ → e' z = e z) :
    HasColouring (Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) e' := by
  obtain ⟨f, hf, hz⟩ := h
  obtain ⟨K, hK, hKs, hKo, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  let A := Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  let G : Fin (T.numCrossings + 1) × ZMod 4 → β := fun d =>
    Fin.lastCases (motive := fun _ => β) (col d.2) (fun c => f (inl (c, d.2))) d.1
  let F : A.Dart → β := Sum.elim G e'
  have hlast : ∀ i, F (inl (Fin.last _, i)) = col i := fun i => by
    show Fin.lastCases (motive := fun _ => β) (col i) (fun c => f (inl (c, i)))
      (Fin.last T.numCrossings) = _
    exact Fin.lastCases_last
  have hcast : ∀ c : Fin T.numCrossings, ∀ i, F (inl (Fin.castSucc c, i)) = f (inl (c, i)) :=
    fun c i => by
      show Fin.lastCases (motive := fun _ => β) (col i) (fun c => f (inl (c, i)))
        (Fin.castSucc c) = _
      exact Fin.lastCases_castSucc _
  have hFK : ∀ x, F (K x) = f x := by
    rintro (⟨c, i⟩ | z)
    · exact (congrArg F (hKs c i)).trans (hcast c i)
    · by_cases hz₁ : z = b₁
      · rw [hz₁]
        exact (congrArg F hK₁).trans ((hlast _).trans (h₁.trans (hz _).symm))
      by_cases hz₂ : z = b₂
      · rw [hz₂]
        exact (congrArg F hK₂).trans ((hlast _).trans (h₂.trans (hz _).symm))
      rw [hKo z hz₁ hz₂, hz]
      exact ho z hz₁ hz₂
  refine ⟨F, ⟨fun x => ?_, fun c i => ?_, fun c i => ?_⟩, fun z => rfl⟩
  · rcases addCrossing_cases hKs hKo hK₁ hK₂ hcov x with ⟨y, rfl⟩ | rfl | rfl | rfl | rfl
    · exact (congrArg F (hK y)).trans ((hFK _).trans ((hf.edge y).trans (hFK y).symm))
    · exact (congrArg F hD₁).trans (h₁'.trans (hlast i₁).symm)
    · exact (congrArg F hD₂).trans (h₂'.trans (hlast i₂).symm)
    · exact (congrArg F ((congrArg A.edge hD₁.symm).trans (A.edge_edge _))).trans
        ((hlast i₁).trans h₁'.symm)
    · exact (congrArg F ((congrArg A.edge hD₂.symm).trans (A.edge_edge _))).trans
        ((hlast i₂).trans h₂'.symm)
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [show A.oddOver (Fin.last _) = pos by simp [A, Diagram.addCrossing]]
      exact (hlast _).trans ((hs i).trans (hlast i).symm)
    · rw [show A.oddOver (Fin.castSucc c) = T.oddOver c by simp [A, Diagram.addCrossing]]
      exact (hcast c _).trans ((hf.smooth c i).trans (hcast c i).symm)
  · refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [hlast, hlast]; exact hne i
    · rw [hcast, hcast]; exact hf.ne c i

/-- A new crossing keeps a linked tangle linked, and links a crossingless one at whose two
twisted ends every arc ends. -/
theorem IsLinked.addCrossing
    (h : IsLinked T ∨ (T.numCrossings = 0 ∧ T.loops = 0 ∧
      ∀ z, z = b₁ ∨ z = b₂ ∨ T.edge (inr z) = inr b₁ ∨ T.edge (inr z) = inr b₂))
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hcov : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂) :
    IsLinked (Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) := by
  obtain ⟨K, hK, hKs, hKo, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  let A := Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  refine ⟨?_, fun x y hxy => ?_, fun {γ} g hg hc => ?_⟩
  · rcases h with h | h
    exacts [h.loops_eq, h.2.1]
  · obtain ⟨hx, hy, hT⟩ := edge_addCrossing_inr hb hi hκi hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    rcases h with h | ⟨-, -, h⟩
    · exact h.edge_ne_inr x y hT
    rcases h x with e | e | e | e
    exacts [hx.1 e, hx.2 e, hy.1 (Sum.inr.inj (hT.symm.trans e)),
      hy.2 (Sum.inr.inj (hT.symm.trans e))]
  set v := g (K (inr b₁)) with hv
  have hlast : ∀ i, g (inl (Fin.last _, i)) = g (inl (Fin.last _, 0)) := fun i => hc _ i
  have h12 : g (K (inr b₂)) = v :=
    ((congrArg g hK₂).trans (hlast _)).trans ((congrArg g hK₁).trans (hlast _)).symm
  have hedge : ∀ x, g (K (T.edge x)) = g (K x) := fun x =>
    (congrArg g (hK x)).symm.trans (hg _)
  have hold : ∀ x, g (K x) = v := by
    rcases h with h | ⟨h0, -, h⟩
    · exact fun x => h.eq_of_invariant (fun x => g (K x)) hedge
        (fun c i => by rw [hKs, hKs]; exact hc _ i) x (inr b₁)
    rintro (⟨c, i⟩ | z)
    · exact absurd c.isLt (by simp [h0])
    rcases h z with rfl | rfl | e | e
    · rfl
    · exact h12
    · rw [← hedge, e]
    · rw [← hedge, e, h12]
  have hd : ∀ i, g (inl (Fin.last _, i)) = v := fun i =>
    (hlast i).trans (((congrArg g hK₁).trans (hlast _)).symm.trans hv.symm)
  have hall : ∀ x, g x = v := fun x => by
    rcases addCrossing_cases hKs hKo hK₁ hK₂ hcov x with ⟨y, rfl⟩ | rfl | rfl | rfl | rfl
    · exact hold y
    · exact hd _
    · exact hd _
    · exact (congrArg g hD₁.symm).trans ((hg _).trans (hd _))
    · exact (congrArg g hD₂.symm).trans ((hg _).trans (hd _))
  exact fun x y => (hall x).trans (hall y).symm

end AddCrossing

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α} {a b : α}

/-- A function constant along a pairing that agrees at `a` and `b` is constant along the pairing
with `a`, `b` cut out. -/
theorem apply_detach {g : α → β} (hg : ∀ x, g (e x) = g x) (hab : g a = g b) (x : α) :
    g (detach e a b x) = g x := by
  have hs : ∀ y, g (Equiv.swap a (e b) y) = g y := by
    intro y
    by_cases h₁ : y = a
    · rw [h₁, Equiv.swap_apply_left, hg, hab]
    by_cases h₂ : y = e b
    · rw [h₂, Equiv.swap_apply_right, hg, hab]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rw [detach, hs, hg, hs]

/-- A function constant along the pairing with `a`, `b` cut out becomes, changed at `a` and `b`
alone, constant along the pairing. -/
theorem exists_extend_detach (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) (hab : a ≠ b) {g : α → β}
    (hg : ∀ x, g (detach e a b x) = g x) :
    ∃ g' : α → β, (∀ x, g' (e x) = g' x) ∧ g' a = g' b ∧ ∀ x, x ≠ a → x ≠ b → g' x = g x := by
  let v := if e a = b then g a else g (e a)
  let g' : α → β := fun x => if x = a ∨ x = b then v else g x
  have ha : g' a = v := if_pos (.inl rfl)
  have hb : g' b = v := if_pos (.inr rfl)
  have ho : ∀ x, x ≠ a → x ≠ b → g' x = g x := fun x h₁ h₂ =>
    if_neg (not_or.2 ⟨h₁, h₂⟩)
  refine ⟨g', fun x => ?_, ha.trans hb.symm, ho⟩
  have hea : g' (e a) = v := by
    by_cases h' : e a = b
    · rw [h', hb]
    · rw [ho _ (h a) h']
      exact (if_neg h').symm
  have heb : g' (e b) = v := by
    by_cases h' : e b = a
    · rw [h', ha]
    · rw [ho _ h' (h b), ← detach_partner h2 h hab, hg]
      have h'' : e a ≠ b := fun hh => h' (by rw [← hh, h2])
      exact (if_neg h'').symm
  by_cases h₁ : x = a
  · rw [h₁, ha, hea]
  by_cases h₂ : x = b
  · rw [h₂, hb, heb]
  by_cases h₃ : e x = a
  · rw [show x = e a by rw [← h₃, h2], h2, ha, hea]
  by_cases h₄ : e x = b
  · rw [show x = e b by rw [← h₄, h2], h2, hb, heb]
  rw [ho _ h₁ h₂, ho _ h₃ h₄, ← hg x, detach_of_pair h2 rfl h₁ h₃ h₂ h₄]

end Detach

/-- A colouring with a rise: for every function along the arcs of the all-`A` state that rises
across each crossing by the weight `ω` of the two colours there, the rise between two ends is that
of `u`. -/
def HasFlow (T : TangleB.PD 2 2) (e : Fin 2 ⊕ Fin 2 → β) (ω : β → β → ℤ)
    (u : Fin 2 ⊕ Fin 2 → ℤ) : Prop :=
  ∃ f : T.Dart → β, (IsColouring T f ∧ ∀ z, f (inr z) = e z) ∧
    ∀ g : T.Dart → ℤ, (∀ x, g (T.edge x) = g x) →
      (∀ c i, g (inl (c, aPartner (T.oddOver c) i)) = g (inl (c, i))) →
      (∀ c i, g (inl (c, i + 2)) = g (inl (c, i)) + ω (f (inl (c, i))) (f (inl (c, i + 2)))) →
      ∀ z z', g (inr z) - u z = g (inr z') - u z'

/-- A linked tangle with a colouring has a flow for weights that are differences on its colours. -/
theorem HasColouring.hasFlow {e : Fin 2 ⊕ Fin 2 → ℕ} (h : HasColouring T e) (hT : IsLinked T)
    {φ : ℕ → β} (hφ : Function.Injective φ) {ω : β → β → ℤ} (w : ℕ → ℤ)
    (hω : ∀ m n, m ≠ n → ω (φ m) (φ n) = w n - w m) : HasFlow T (φ ∘ e) ω (w ∘ e) := by
  obtain ⟨f, hf, hz⟩ := h
  refine ⟨φ ∘ f, ⟨⟨fun x => congrArg φ (hf.edge x), fun c i => congrArg φ (hf.smooth c i),
    fun c i hh => hf.ne c i (hφ hh)⟩, fun z => congrArg φ (hz z)⟩, fun g hg hs ho z z' => ?_⟩
  let k : T.Dart → ℤ := fun x => g x - w (f x)
  have hk2 : ∀ c i, k (inl (c, i + 2)) = k (inl (c, i)) := fun c i => by
    have h' : g (inl (c, i + 2)) =
        g (inl (c, i)) + ω (φ (f (inl (c, i)))) (φ (f (inl (c, i + 2)))) := ho c i
    rw [hω _ _ (hf.ne c i).symm] at h'
    simp only [k, h']
    ring
  have hkA : ∀ c i, k (inl (c, aPartner (T.oddOver c) i)) = k (inl (c, i)) := fun c i => by
    simp only [k, hs, hf.smooth]
  have hall : ∀ c i, k (inl (c, i)) = k (inl (c, 0)) := by
    intro c i
    have key : ∀ (b : Bool) (i : ZMod 4),
        i = 0 ∨ i = 0 + 2 ∨ i = aPartner b 0 ∨ i = aPartner b (0 + 2) := by decide
    rcases key (T.oddOver c) i with rfl | rfl | rfl | rfl
    exacts [rfl, hk2 c 0, hkA c 0, (hkA c (0 + 2)).trans (hk2 c 0)]
  have h := hT.eq_of_invariant k (fun x => by simp only [k, hg, hf.edge]) hall (inr z) (inr z')
  simpa only [k, Function.comp_apply, hz] using h

/-- The pairing of the two summands before their facing ends are joined. -/
theorem edge_map_edge_map (S T : TangleB.PD 2 2) (x : S.Dart ⊕ T.Dart) :
    Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
  rcases x with x | x <;> simp [S.edge_edge, T.edge_edge]

/-- The pairing of the two summands has no fixed point. -/
theorem edge_map_ne (S T : TangleB.PD 2 2) (x : S.Dart ⊕ T.Dart) :
    Sum.map S.edge T.edge x ≠ x := by
  rcases x with x | x <;> simp [S.edge_ne, T.edge_ne]

/-- The arcs of a sum are those of the two summands with the facing ends cut out. -/
theorem sumIncl_edge (S T : TangleB.PD 2 2) (x : (tangleSum S T).Dart) :
    sumIncl _ _ ((tangleSum S T).edge x) = detach (detach (Sum.map S.edge T.edge)
      (inl (inr endNE)) (inr (inr endNW))) (inl (inr endSE)) (inr (inr endSW))
      (sumIncl S.numCrossings T.numCrossings x) := by
  obtain ⟨b', hb'⟩ := exists_detach_detach_sumIncl S T x
  rw [hb']
  exact congrArg _ (pull_eq (sumProj_sumIncl _ _) hb')

/-- A function on a sum constant along the arcs extends to the two summands so that it agrees at
the ends that are joined. -/
theorem exists_extend_tangleSum (S T : TangleB.PD 2 2) (g : (tangleSum S T).Dart → β)
    (hg : ∀ x, g ((tangleSum S T).edge x) = g x) :
    ∃ (p : S.Dart → β) (q : T.Dart → β), (∀ x, p (S.edge x) = p x) ∧ (∀ x, q (T.edge x) = q x) ∧
      p (inr endNE) = q (inr endNW) ∧ p (inr endSE) = q (inr endSW) ∧
      (∀ c i, p (inl (c, i)) = g (inl (Fin.castAdd _ c, i))) ∧
      (∀ c i, q (inl (c, i)) = g (inl (Fin.natAdd _ c, i))) ∧
      p (inr endSW) = g (inr endSW) ∧ p (inr endNW) = g (inr endNW) ∧
      q (inr endSE) = g (inr endSE) ∧ q (inr endNE) = g (inr endNE) := by
  set a : S.Dart ⊕ T.Dart := inl (inr endNE)
  set b : S.Dart ⊕ T.Dart := inr (inr endNW)
  set c : S.Dart ⊕ T.Dart := inl (inr endSE)
  set d : S.Dart ⊕ T.Dart := inr (inr endSW)
  set e := Sum.map S.edge T.edge
  set e₁ := detach e a b
  let g₀ : S.Dart ⊕ T.Dart → β := fun y =>
    ((sumProj S.numCrossings T.numCrossings y).map g).getD (g (inr endSW))
  have h0 : ∀ x, g₀ (sumIncl _ _ x) = g x := fun x => by
    show (Option.map g (sumProj _ _ (sumIncl _ _ x))).getD _ = _
    rw [sumProj_sumIncl]
    rfl
  have hjoin : ∀ y, (y = a ∨ y = b ∨ y = c ∨ y = d) → g₀ y = g (inr endSW) := by
    rintro _ (rfl | rfl | rfl | rfl) <;> rfl
  have h2 := edge_map_edge_map S T
  have hne := edge_map_ne S T
  have h21 := detach_detach h2 a b
  have hne1 := detach_ne hne a b
  have hfour := detach_detach_apply (e := e) h2 hne (a := a) (b := b) (a' := c) (b' := d)
    (by simp [a, b]) (by simp [a, c]) (by simp [a, d]) (by simp [b, c]) (by simp [b, d])
    (by simp [c, d])
  have hinv : ∀ y, g₀ (detach e₁ c d y) = g₀ y := by
    intro y
    by_cases hy : y = a ∨ y = b ∨ y = c ∨ y = d
    · rw [hjoin y hy]
      refine hjoin _ ?_
      rcases hy with rfl | rfl | rfl | rfl
      exacts [.inr (.inl hfour.1), .inl hfour.2.1, .inr (.inr (.inr hfour.2.2.1)),
        .inr (.inr (.inl hfour.2.2.2))]
    obtain ⟨x, rfl⟩ := exists_sumIncl _ _ y hy
    rw [show detach e₁ c d (sumIncl _ _ x) = sumIncl _ _ ((tangleSum S T).edge x) from
      (sumIncl_edge S T x).symm]
    exact (h0 _).trans ((hg x).trans (h0 x).symm)
  obtain ⟨g₁, hg₁, hcd, ho₁⟩ := exists_extend_detach h21 hne1 (by simp [c, d]) hinv
  obtain ⟨g₂, hg₂, hab', ho₂⟩ := exists_extend_detach h2 hne (by simp [a, b]) hg₁
  have hkeep : ∀ x, g₂ (sumIncl _ _ x) = g x := fun x => by
    have := sumIncl_ne _ _ x
    simp only [not_or] at this
    rw [ho₂ _ this.1 this.2.1, ho₁ _ this.2.2.1 this.2.2.2, h0]
  refine ⟨fun x => g₂ (inl x), fun x => g₂ (inr x), fun x => hg₂ (inl x), fun x => hg₂ (inr x),
    hab', ?_, fun k i => ?_, fun k i => ?_, ?_, ?_, ?_, ?_⟩
  · show g₂ c = g₂ d
    rw [ho₂ c (by simp [a, c]) (by simp [b, c]), ho₂ d (by simp [a, d]) (by simp [b, d]), hcd]
  all_goals
    refine Eq.trans (congrArg g₂ ?_) (hkeep _)
    simp [sumIncl, endSW, endSE, endNW, endNE, Fin.natAdd, Fin.castAdd]

/-- The strand on top at a crossing of the first summand. -/
theorem oddOver_tangleSum_castAdd (S T : TangleB.PD 2 2) (c : Fin S.numCrossings) :
    (tangleSum S T).oddOver (Fin.castAdd _ c) = S.oddOver c := by
  simp [tangleSum]

/-- The strand on top at a crossing of the second summand. -/
theorem oddOver_tangleSum_natAdd (S T : TangleB.PD 2 2) (c : Fin T.numCrossings) :
    (tangleSum S T).oddOver (Fin.natAdd _ c) = T.oddOver c := by
  simp [tangleSum]

/-- The colours at the ends of a sum: the left ones of `e₁`, the right ones of `e₂`. -/
def sumEnds (e₁ e₂ : Fin 2 ⊕ Fin 2 → β) : Fin 2 ⊕ Fin 2 → β :=
  Sum.elim ![e₁ endSW, e₂ endSE] ![e₁ endNW, e₂ endNE]

/-- Flows of two summands that agree at the ends that are joined give a flow of the sum. -/
theorem HasFlow.tangleSum {e₁ e₂ : Fin 2 ⊕ Fin 2 → β} {ω : β → β → ℤ}
    {u₁ u₂ : Fin 2 ⊕ Fin 2 → ℤ} (hS : HasFlow S e₁ ω u₁) (hT : HasFlow T e₂ ω u₂)
    (hN : e₁ endNE = e₂ endNW) (hM : e₁ endSE = e₂ endSW)
    (huN : u₁ endNE = u₂ endNW) :
    HasFlow (Diagram.tangleSum S T) (sumEnds e₁ e₂) ω (sumEnds u₁ u₂) := by
  obtain ⟨f₁, ⟨hf₁, hz₁⟩, hfl₁⟩ := hS
  obtain ⟨f₂, ⟨hf₂, hz₂⟩, hfl₂⟩ := hT
  let F : S.Dart ⊕ T.Dart → β := Sum.elim f₁ f₂
  let f : (Diagram.tangleSum S T).Dart → β := fun x =>
    F (sumIncl S.numCrossings T.numCrossings x)
  have hF : ∀ y, F (Sum.map S.edge T.edge y) = F y := by
    rintro (y | y)
    exacts [hf₁.edge y, hf₂.edge y]
  have hedge : ∀ x, f ((Diagram.tangleSum S T).edge x) = f x := fun x => by
    show F _ = F _
    rw [sumIncl_edge]
    refine apply_detach (fun y => apply_detach hF ?_ y) ?_ _
    · simpa [F, hz₁, hz₂] using hN
    · simpa [F, hz₁, hz₂] using hM
  have hl : ∀ c i, f (inl (Fin.castAdd _ c, i)) = f₁ (inl (c, i)) := fun c i => by
    simp [f, F, sumIncl, Fin.castAdd]
  have hr : ∀ c i, f (inl (Fin.natAdd _ c, i)) = f₂ (inl (c, i)) := fun c i => by
    simp [f, F, sumIncl, Fin.natAdd]
  have hz : ∀ z, f (inr z) = sumEnds e₁ e₂ z := by
    rintro (k | k) <;> fin_cases k
    exacts [hz₁ endSW, hz₂ endSE, hz₁ endNW, hz₂ endNE]
  refine ⟨f, ⟨⟨hedge, fun c => ?_, fun c => ?_⟩, hz⟩, fun g hg hs ho => ?_⟩
  · refine Fin.addCases (fun c i => ?_) (fun c i => ?_) c
    · rw [oddOver_tangleSum_castAdd, hl, hl]; exact hf₁.smooth c i
    · rw [oddOver_tangleSum_natAdd, hr, hr]; exact hf₂.smooth c i
  · refine Fin.addCases (fun c i => ?_) (fun c i => ?_) c
    · rw [hl, hl]; exact hf₁.ne c i
    · rw [hr, hr]; exact hf₂.ne c i
  obtain ⟨p, q, hp, hq, hpqN, -, hpl, hql, hpSW, hpNW, hqSE, hqNE⟩ :=
    exists_extend_tangleSum S T g hg
  have h₁ := hfl₁ p hp
    (fun c i => by
      rw [hpl, hpl]
      have := hs (Fin.castAdd _ c) i
      rwa [oddOver_tangleSum_castAdd] at this)
    fun c i => by rw [hpl, hpl, ← hl, ← hl]; exact ho _ i
  have h₂ := hfl₂ q hq
    (fun c i => by
      rw [hql, hql]
      have := hs (Fin.natAdd _ c) i
      rwa [oddOver_tangleSum_natAdd] at this)
    fun c i => by rw [hql, hql, ← hr, ← hr]; exact ho _ i
  suffices H : ∀ z, g (inr z) - sumEnds u₁ u₂ z = p (inr endNE) - u₁ endNE by
    intro z z'
    rw [H z, H z']
  rintro (k | k) <;> fin_cases k
  · exact (congrArg (· - u₁ endSW) hpSW.symm).trans (h₁ endSW endNE)
  · exact (congrArg (· - u₂ endSE) hqSE.symm).trans ((h₂ endSE endNW).trans
      (by rw [hpqN, huN]))
  · exact (congrArg (· - u₁ endNW) hpNW.symm).trans (h₁ endNW endNE)
  · exact (congrArg (· - u₂ endNE) hqNE.symm).trans ((h₂ endNE endNW).trans
      (by rw [hpqN, huN]))

/-- A sum of linked tangles is linked. -/
theorem IsLinked.tangleSum (hS : IsLinked S) (hT : IsLinked T) :
    IsLinked (Diagram.tangleSum S T) := by
  refine ⟨?_, fun x y hxy => ?_, fun {γ} g hg hc => ?_⟩
  · show S.loops + T.loops + _ = 0
    rw [hS.loops_eq, hT.loops_eq, if_neg fun h => hS.edge_ne_inr _ _ h.1]
  · have e := sumIncl_edge S T (inr x)
    rw [hxy] at e
    have hcS : ∀ d, ∃ p, S.edge (inr d) = inl p := fun d => by
      rcases h : S.edge (inr d) with p | p
      exacts [⟨p, rfl⟩, absurd h (hS.edge_ne_inr d p)]
    have hcT : ∀ d, ∃ p, T.edge (inr d) = inl p := fun d => by
      rcases h : T.edge (inr d) with p | p
      exacts [⟨p, rfl⟩, absurd h (hT.edge_ne_inr d p)]
    have keep : ∀ v w : S.Dart ⊕ T.Dart,
        Sum.map S.edge T.edge v = w →
        (v ≠ inl (inr endNE) ∧ v ≠ inr (inr endNW) ∧ v ≠ inl (inr endSE) ∧
          v ≠ inr (inr endSW)) →
        ((∃ p, w = inl (inl p)) ∨ ∃ p, w = inr (inl p)) →
        detach (detach (Sum.map S.edge T.edge) (inl (inr endNE)) (inr (inr endNW)))
          (inl (inr endSE)) (inr (inr endSW)) v = w := by
      intro v w hvw hv hw
      have hn : ∀ d, w ≠ inl (inr d) ∧ w ≠ inr (inr d) := by
        rcases hw with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp
      have h1 := detach_of_pair (edge_map_edge_map S T) hvw hv.1 (hn _).1 hv.2.1 (hn _).2
      exact detach_of_pair (detach_detach (edge_map_edge_map S T) _ _) h1 hv.2.2.1 (hn _).1
        hv.2.2.2 (hn _).2
    have hx := sumIncl_ne S.numCrossings T.numCrossings (inr x)
    simp only [not_or] at hx
    have hend : ∀ z, (∃ d, sumIncl S.numCrossings T.numCrossings (inr z) = inl (inr d)) ∨
        ∃ d, sumIncl S.numCrossings T.numCrossings (inr z) = inr (inr d) := by
      rintro (k | k) <;> fin_cases k <;> simp [sumIncl]
    rcases hend x with ⟨d, hd⟩ | ⟨d, hd⟩
    · obtain ⟨p, hp⟩ := hcS d
      rw [hd] at hx
      have h' := keep (inl (inr d)) (inl (inl p)) (congrArg inl hp) hx (.inl ⟨p, rfl⟩)
      rw [← hd] at h'
      rcases hend y with ⟨d', hd'⟩ | ⟨d', hd'⟩ <;>
        exact absurd ((hd'.symm.trans e).trans h') (by simp)
    · obtain ⟨p, hp⟩ := hcT d
      rw [hd] at hx
      have h' := keep (inr (inr d)) (inr (inl p)) (congrArg inr hp) hx (.inr ⟨p, rfl⟩)
      rw [← hd] at h'
      rcases hend y with ⟨d', hd'⟩ | ⟨d', hd'⟩ <;>
        exact absurd ((hd'.symm.trans e).trans h') (by simp)
  obtain ⟨p, q, hp, hq, hpqN, -, hpl, hql, hpSW, hpNW, hqSE, hqNE⟩ :=
    exists_extend_tangleSum S T g hg
  have h₁ := hS.eq_of_invariant p hp fun c i => by rw [hpl, hpl]; exact hc _ i
  have h₂ := hT.eq_of_invariant q hq fun c i => by rw [hql, hql]; exact hc _ i
  have H : ∀ x, g x = p (inr endNE) := by
    rintro (⟨c, i⟩ | z)
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · rw [← hpl]; exact h₁ _ _
      · rw [← hql, hpqN]; exact h₂ _ _
    · rcases z with k | k <;> fin_cases k
      exacts [hpSW.symm.trans (h₁ _ _), hqSE.symm.trans ((h₂ _ _).trans hpqN.symm),
        hpNW.symm.trans (h₁ _ _), hqNE.symm.trans ((h₂ _ _).trans hpqN.symm)]
  exact fun x y => (H x).trans (H y).symm

end Diagram.Montesinos
