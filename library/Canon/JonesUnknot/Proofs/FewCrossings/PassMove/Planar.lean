import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Transfer

/-!
# Sweeping a run over a planar code

A line of open slots of a planar code runs from a slot `P` to a slot `Q` along the slots `X` and
back along `Y`. The part `X` is pushed over one crossing after another and closed up where it
passes an edge there and back. When it must not pass the edges of a given way through the faces
from the edge of `P` to the edge of `Q`, it ends on these edges, apart from a kink at either end.
-/

open Canon Canon.UnorientedDiagram

namespace RefinedNotions.PassMove

variable {D : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}
  {L : List (Fin D.numCrossings × Fin 4)}

/-- When both ends of an edge are open, some potential jumps at this edge alone among the open
edges, and it separates the slots of the line on either side. -/
theorem exists_separating (hD : D.IsPlanar) (h : D.PeelInvariant S L)
    {x : Fin D.numCrossings × Fin 4} {I J : List (Fin D.numCrossings × Fin 4)}
    (hL : L ~r x :: (I ++ D.edge x :: J)) :
    ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ, (∀ a, ψ (D.turn (D.edge a)) = ψ a) ∧
      ψ (D.edge x) ≠ ψ x ∧
      (∀ a : Fin D.numCrossings × Fin 4, (a.1 ∈ S → a ∈ L) → a ≠ x → a ≠ D.edge x →
        ψ (D.edge a) = ψ a) ∧
      (∀ a ∈ I, ψ a = ψ x) ∧ ∀ a ∈ J, ψ a = ψ (D.edge x) := by
  classical
  generalize hy : D.edge x = y at hL ⊢
  have hyx : D.edge y = x := hy ▸ D.edge_edge x
  have hxy : x ≠ y := fun e => D.edge_ne x (hy.trans e.symm)
  have hn := hL.nodup_iff.1 h.nodup
  rw [List.nodup_cons, List.nodup_middle, List.nodup_cons] at hn
  simp only [List.mem_append, List.mem_cons, not_or] at hn
  have hmem : ∀ a, a ∈ L ↔ a = x ∨ a ∈ I ∨ a = y ∨ a ∈ J := fun a => by
    rw [hL.mem_iff]; simp
  let w : Fin D.numCrossings × Fin 4 → ℝ := fun a => if a = x then 1 else if a = y then -1 else 0
  have hw0 : ∀ a, a ≠ x → a ≠ y → w a = 0 := fun a h₁ h₂ => by simp [w, h₁, h₂]
  have hsum : ∀ l : List (Fin D.numCrossings × Fin 4), x ∉ l → y ∉ l → (l.map w).sum = 0 :=
    fun l h₁ h₂ => List.sum_eq_zero fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      exact hw0 a (fun e => h₁ (e ▸ ha)) fun e => h₂ (e ▸ ha)
  obtain ⟨z, hz₀, hzw, hze, hzs⟩ := h.extends_flow w (by
    rw [(hL.perm.map w).sum_eq]
    simp [hsum I hn.1.1 hn.2.1.1, hsum J hn.1.2.2 hn.2.1.2, w, hxy.symm])
  have hopen : ∀ a : Fin D.numCrossings × Fin 4, (a.1 ∈ S → a ∈ L) → a ≠ x → a ≠ y → z a = 0 :=
    fun a ha h₁ h₂ => by
      by_cases hS : a.1 ∈ S
      · rw [hzw a (ha hS), hw0 a h₁ h₂]
      · exact hz₀ a hS
  have hx : z x = 1 := (hzw x ((hmem x).2 (by simp))).trans (if_pos rfl)
  have hy' : z y = -1 := (hzw y ((hmem y).2 (by simp))).trans (by simp [w, hxy.symm])
  have hedge : ∀ a, z (D.edge a) = -z a := fun a => by
    by_cases ha : a.1 ∈ S → a ∈ L
    · by_cases h₁ : a = x
      · rw [h₁, hy, hx, hy']
      by_cases h₂ : a = y
      · rw [h₂, hyx, hx, hy', neg_neg]
      rw [hopen a ha h₁ h₂, neg_zero]
      refine hopen _ (fun e => by_contra fun e' => ?_) (fun e => h₂ ?_) fun e => h₁ ?_
      · have := h.closed _ e e'
        rw [D.edge_edge] at this
        exact this.2 (ha this.1)
      · rw [← D.edge_edge a, e, hy]
      · rw [← D.edge_edge a, e, hyx]
    · push Not at ha
      exact hze a ha.1 ha.2
  obtain ⟨ψ, hψ, hψz⟩ := hD.exists_potential hedge hzs
  have hjump : ∀ a : Fin D.numCrossings × Fin 4, (a.1 ∈ S → a ∈ L) → a ≠ x → a ≠ y →
      ψ (D.edge a) = ψ a := fun a ha h₁ h₂ => by
    have := hψz a
    rw [hopen a ha h₁ h₂] at this
    linarith
  have hch := h.chain z ψ hψ hψz
  rw [Cycle.coe_eq_coe.2 hL, Cycle.chain_coe_cons] at hch
  have hside : ∀ (a : Fin D.numCrossings × Fin 4) (l : List (Fin D.numCrossings × Fin 4)),
      List.IsChain (D.PotentialStep ψ) (a :: l) → (∀ b ∈ l, b ∈ L ∧ b ≠ x ∧ b ≠ y) →
      ∀ b ∈ l, ψ b = ψ a := fun a l hc hl b hb => by
    have := List.IsChain.imp_of_mem_tail_imp (S := fun a b => ψ b = ψ a) (l := a :: l)
      (fun a b _ hb hab => (hjump b (fun _ => (hl b hb).1) (hl b hb).2.1 (hl b hb).2.2).symm.trans
        hab.symm) hc
    have ht : IsTrans (Fin D.numCrossings × Fin 4) fun a b => ψ b = ψ a :=
      ⟨fun a b c h₁ h₂ => h₂.trans h₁⟩
    exact (List.pairwise_cons.1 (List.isChain_iff_pairwise.1 this)).1 b hb
  refine ⟨ψ, hψ, fun e => ?_, hjump, hside x I (hch.prefix ⟨y :: (J ++ [x]), by simp⟩) ?_,
    hside y J (hch.infix ⟨x :: I, [x], by simp⟩) ?_⟩
  · have := hψz x
    rw [hy, hx] at this
    linarith
  · exact fun b hb => ⟨(hmem b).2 (by simp [hb]), fun e => hn.1.1 (e ▸ hb),
      fun e => hn.2.1.1 (e ▸ hb)⟩
  · exact fun b hb => ⟨(hmem b).2 (by simp [hb]), fun e => hn.1.2.2 (e ▸ hb),
      fun e => hn.2.1.2 (e ▸ hb)⟩

/-- Two slots lie on one face: every function of the faces has one value there. -/
def SameFace (D : UnorientedDiagram) (x y : Fin D.numCrossings × Fin 4) : Prop :=
  ∀ ψ : Fin D.numCrossings × Fin 4 → ℝ, (∀ a, ψ (D.turn (D.edge a)) = ψ a) → ψ x = ψ y

/-- A way through the faces from that of one slot to that of another one, across the edges at the
slots of a list. -/
def IsWay (D : UnorientedDiagram) (x : Fin D.numCrossings × Fin 4) :
    List (Fin D.numCrossings × Fin 4) → Fin D.numCrossings × Fin 4 → Prop
  | [], y => SameFace D x y
  | f :: F, y => SameFace D x f ∧ IsWay D (D.edge f) F y

variable {x y f : Fin D.numCrossings × Fin 4} {F F' : List (Fin D.numCrossings × Fin 4)}

/-- A way is cut at an edge that it crosses. -/
theorem isWay_append : IsWay D x (F ++ f :: F') y ↔ IsWay D x F f ∧ IsWay D (D.edge f) F' y := by
  induction F generalizing x with
  | nil => rfl
  | cons g F ih => simp only [List.cons_append, IsWay, ih, and_assoc]

/-- Two ways that meet on a face are one way. -/
theorem IsWay.trans (h : IsWay D x F f) (h' : IsWay D f F' y) : IsWay D x (F ++ F') y := by
  induction F generalizing x with
  | nil => cases F' with
    | nil => exact fun ψ hψ => (h ψ hψ).trans (h' ψ hψ)
    | cons g F' => exact ⟨fun ψ hψ => (h ψ hψ).trans (h'.1 ψ hψ), h'.2⟩
  | cons g F ih => exact ⟨h.1, ih h.2⟩

/-- A function of the faces that does not jump at the edges of a way is constant on it. -/
theorem IsWay.eq (h : IsWay D x F y) {ψ : Fin D.numCrossings × Fin 4 → ℝ}
    (hψ : ∀ a, ψ (D.turn (D.edge a)) = ψ a) (hF : ∀ f ∈ F, ψ (D.edge f) = ψ f) :
    ψ y = ψ x ∧ ∀ f ∈ F, ψ f = ψ x := by
  induction F generalizing x with
  | nil => exact ⟨(h ψ hψ).symm, by simp⟩
  | cons g F ih =>
    obtain ⟨h₁, h₂⟩ := ih h.2 fun f hf => hF f (List.mem_cons_of_mem _ hf)
    have hg := (hF g List.mem_cons_self).trans (h.1 ψ hψ).symm
    exact ⟨h₁.trans hg, fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ (h.1 ψ hψ).symm)
      fun hf => (h₂ f hf).trans hg⟩

/-- The line from `P` along `X` to `Q` and back along `Y` cannot be pushed on between `P` and `Q`
without passing the edges at `F`. -/
structure IsStuck (D : UnorientedDiagram) (S : Finset (Fin D.numCrossings))
    (P : Fin D.numCrossings × Fin 4) (X : List (Fin D.numCrossings × Fin 4))
    (Q : Fin D.numCrossings × Fin 4) (Y F : List (Fin D.numCrossings × Fin 4)) : Prop where
  inv : D.PeelInvariant S (P :: (X ++ Q :: Y))
  isOpen : ∀ f ∈ F, f.1 ∈ S → f ∈ P :: (X ++ Q :: Y)
  join : ∀ x ∈ X, x ∉ F → D.edge x ∉ F → (D.edge x).1 ∈ S
  cap : ∀ A x B, X = A ++ x :: D.edge x :: B → x ∈ F ∨ D.edge x ∈ F

namespace IsStuck

variable {P Q s t : Fin D.numCrossings × Fin 4} {X Y I J U V : List (Fin D.numCrossings × Fin 4)}
  (h : IsStuck D S P X Q Y F)

include h

/-- The partner of a slot off the way is open. -/
theorem edge_mem (hx : x ∈ X) (h₁ : x ∉ F) (h₂ : D.edge x ∉ F) :
    D.edge x ∈ P :: (X ++ Q :: Y) := by
  by_contra hn
  have := (h.inv.closed _ (h.join x hx h₁ h₂) hn).2
  rw [D.edge_edge] at this
  exact this (by simp [hx])

/-- No slot stands twice in the line. -/
theorem ne_append (hL : P :: (X ++ Q :: Y) = U ++ x :: (I ++ x :: V)) : False := by
  have hn := h.inv.nodup
  rw [hL, List.nodup_middle, List.nodup_cons] at hn
  exact hn.1 (by simp)

/-- Between the ends of an edge there is nothing but slots on the way. -/
theorem eq_nil (hD : D.IsPlanar) (hL : P :: (X ++ Q :: Y) = U ++ x :: (I ++ D.edge x :: V))
    (hI : ∀ a ∈ I, a ∈ X ∧ a ∉ F ∧ D.edge a ∉ F) : I = [] := by
  have huniq : ∀ {z} {A B A' B' : List (Fin D.numCrossings × Fin 4)},
      P :: (X ++ Q :: Y) = A ++ z :: B → P :: (X ++ Q :: Y) = A' ++ z :: B' → B = B' :=
    fun {z A B A' B'} h₁ h₂ => by
      have := h₁ ▸ h.inv.nodup
      rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at this
      exact ((List.append_cons_inj_of_notMem this.1.1 this.1.2).1 (h₁.symm.trans h₂)).2.2
  obtain ⟨A, B, z, hz, hzI⟩ := h.inv.exists_adjacent hD (P := U) (I := I) (R := V) (x := x)
    (by simpa using hL) fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hL]; simp
      · exact h.edge_mem (hI a ha).1 (hI a ha).2.1 (hI a ha).2.2
  rcases List.mem_cons.1 hzI with rfl | hzI
  · rcases I with _ | ⟨d, I⟩
    · rfl
    · obtain rfl := (List.cons.inj (huniq hL hz)).1
      exact (h.ne_append (U := U ++ [z]) (by simpa using hL)).elim
  · obtain ⟨I₁, I₂, rfl⟩ := List.append_of_mem hzI
    obtain ⟨X₁, X₂, hX⟩ := List.append_of_mem (hI z hzI).1
    have e := huniq (A := U ++ x :: I₁) (B := I₂ ++ D.edge x :: V) (by simpa using hL) hz
    have e' := huniq (A := P :: X₁) (B := X₂ ++ Q :: Y) (by simp [hX]) hz
    have hezI : D.edge z ∈ X := by
      rcases I₂ with _ | ⟨d, I₂⟩
      · obtain rfl := D.edge.injective (List.cons.inj e).1
        exact (h.ne_append (V := D.edge x :: V) (by simpa using hL)).elim
      · exact (List.cons.inj e).1 ▸ (hI d (by simp)).1
    rcases X₂ with _ | ⟨d, X₂⟩
    · rw [← (List.cons.inj e').1] at hezI
      obtain ⟨A', B', hA⟩ := List.append_of_mem hezI
      exact (h.ne_append (U := P :: A') (I := B') (x := Q) (V := Y) (by simp [hA])).elim
    · obtain rfl := (List.cons.inj e').1
      rcases h.cap X₁ z X₂ hX with hF | hF
      · exact absurd hF (hI z hzI).2.1
      · exact absurd hF (hI z hzI).2.2

variable (hD : D.IsPlanar) (hs : s = P ∨ s = D.edge P) (ht : t = Q ∨ t = D.edge Q)
  (hF : IsWay D s F t) (hPF : ∀ f ∈ F, f ≠ P ∧ f ≠ D.edge P ∧ f ≠ Q ∧ f ≠ D.edge Q)

include hD hF

/-- A potential that does not jump at the way takes one value on it. -/
theorem eq_of_chord (hL : P :: (X ++ Q :: Y) ~r x :: (I ++ D.edge x :: J)) (h₁ : x ∉ F)
    (h₂ : D.edge x ∉ F) : ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ, ψ (D.edge x) ≠ ψ x ∧
      (∀ a ∈ P :: (X ++ Q :: Y), a ≠ x → a ≠ D.edge x → ψ (D.edge a) = ψ a) ∧
      (∀ a ∈ I, ψ a = ψ x) ∧ (∀ a ∈ J, ψ a = ψ (D.edge x)) ∧ ψ t = ψ s ∧
      ∀ a ∈ P :: (X ++ Q :: Y), a ≠ x → a ≠ D.edge x → a ∈ F ∨ D.edge a ∈ F → ψ a = ψ s := by
  obtain ⟨ψ, hψ, hne, hj, hI, hJ⟩ := exists_separating hD h.inv hL
  have hFj : ∀ f ∈ F, ψ (D.edge f) = ψ f := fun f hf =>
    hj f (h.isOpen f hf) (fun e => h₁ (e ▸ hf)) fun e => h₂ (e ▸ hf)
  obtain ⟨hts, hFs⟩ := hF.eq hψ hFj
  refine ⟨ψ, hne, fun a ha => hj a fun _ => ha, hI, hJ, hts, fun a ha h₃ h₄ haF => ?_⟩
  rcases haF with haF | haF
  · exact hFs a haF
  · exact (hj a (fun _ => ha) h₃ h₄).symm.trans (hFs _ haF)

include hs ht

/-- An edge off the way does not lead to the other side of the line. -/
theorem edge_notMem_back (hx : x ∈ X) (h₁ : x ∉ F) (h₂ : D.edge x ∉ F) : D.edge x ∉ Y := by
  intro hy
  obtain ⟨X₁, X₂, hX⟩ := List.append_of_mem hx
  obtain ⟨Y₁, Y₂, hY⟩ := List.append_of_mem hy
  have hL : P :: (X ++ Q :: Y) = (P :: X₁) ++ x :: (X₂ ++ Q :: Y₁ ++ D.edge x :: Y₂) := by
    simp [hX, hY]
  obtain ⟨ψ, hne, hj, hI, hJ, hts, -⟩ := h.eq_of_chord hD hF (x := x) (I := X₂ ++ Q :: Y₁)
    (J := Y₂ ++ P :: X₁) (by
      rw [hL]
      simpa using (List.isRotated_append (l := P :: X₁)
        (l' := x :: (X₂ ++ Q :: Y₁ ++ D.edge x :: Y₂)))) h₁ h₂
  have hP : P ≠ x ∧ P ≠ D.edge x := ⟨fun e => h.ne_append (U := []) (I := X₁) (x := P)
    (V := X₂ ++ Q :: Y) (by simp [hX, e]), fun e => h.ne_append (U := []) (I := X ++ Q :: Y₁)
    (x := P) (V := Y₂) (by simp [hY, e])⟩
  have hQ : Q ≠ x ∧ Q ≠ D.edge x := ⟨fun e => h.ne_append (U := P :: X₁) (I := X₂) (x := x)
    (V := Y) (by simp [hX, e]), fun e => h.ne_append (U := P :: X) (I := Y₁)
    (x := Q) (V := Y₂) (by simp [hY, e])⟩
  have h₃ : ψ s = ψ P := by rcases hs with rfl | rfl; exacts [rfl, hj P (by simp) hP.1 hP.2]
  have h₄ : ψ t = ψ Q := by rcases ht with rfl | rfl; exacts [rfl, hj Q (by simp) hQ.1 hQ.2]
  rw [h₃, h₄, hI Q (by simp), hJ P (by simp)] at hts
  exact hne hts.symm

include hPF

omit hs in
/-- An edge that leads back to the beginning of the line is a kink. -/
theorem eq_nil_of_edge_first {X₁ X₂ : List (Fin D.numCrossings × Fin 4)}
    (hX : X = X₁ ++ D.edge P :: X₂) : X₁ = [] := by
  have hL : P :: (X ++ Q :: Y) = [] ++ P :: (X₁ ++ D.edge P :: (X₂ ++ Q :: Y)) := by simp [hX]
  refine h.eq_nil hD hL fun a ha => ?_
  obtain ⟨ψ, hne, hj, hI, hJ, hts, hN⟩ := h.eq_of_chord hD hF (x := P) (I := X₁)
    (J := X₂ ++ Q :: Y) (by rw [hL]; exact .refl _) (fun e => (hPF _ e).1 rfl)
    fun e => (hPF _ e).2.1 rfl
  obtain ⟨A, B, hA⟩ := List.append_of_mem ha
  have haP : a ≠ P ∧ a ≠ D.edge P := ⟨fun e => h.ne_append (U := []) (I := A) (x := P)
    (V := B ++ D.edge P :: (X₂ ++ Q :: Y)) (by simp [hX, hA, e]),
    fun e => h.ne_append (U := P :: A) (I := B) (x := a) (V := X₂ ++ Q :: Y) (by
      simp [hX, hA, e])⟩
  have hQ : Q ≠ P ∧ Q ≠ D.edge P := ⟨fun e => h.ne_append (U := []) (I := X) (x := P)
    (V := Y) (by simp [e]), fun e => h.ne_append (U := P :: X₁) (I := X₂) (x := Q) (V := Y) (by
      simp [hX, e])⟩
  have h₄ : ψ t = ψ Q := by rcases ht with rfl | rfl; exacts [rfl, hj Q (by simp) hQ.1 hQ.2]
  have haX : a ∈ X := hX ▸ List.mem_append_left _ ha
  have := hN a (by simp [haX]) haP.1 haP.2
  rw [← hts, h₄, hJ Q (by simp), hI a ha] at this
  exact ⟨haX, fun e => hne (this (Or.inl e)).symm, fun e => hne (this (Or.inr e)).symm⟩

omit ht in
/-- An edge that leads on to the end of the line is a kink. -/
theorem eq_nil_of_edge_last {X₁ X₂ : List (Fin D.numCrossings × Fin 4)}
    (hX : X = X₁ ++ D.edge Q :: X₂) : X₂ = [] := by
  have hL : P :: (X ++ Q :: Y) = (P :: X₁) ++ D.edge Q :: (X₂ ++ D.edge (D.edge Q) :: Y) := by
    simp [hX, D.edge_edge]
  refine h.eq_nil hD hL fun a ha => ?_
  obtain ⟨ψ, hne, hj, hI, hJ, -, hN⟩ := h.eq_of_chord hD hF (x := D.edge Q) (I := X₂)
    (J := Y ++ P :: X₁) (by
      rw [hL]
      simpa using (List.isRotated_append (l := P :: X₁)
        (l' := D.edge Q :: (X₂ ++ D.edge (D.edge Q) :: Y)))) (fun e => (hPF _ e).2.2.2 rfl)
    fun e => (hPF _ e).2.2.1 (D.edge_edge Q)
  rw [D.edge_edge] at hne hj hJ hN
  obtain ⟨A, B, hA⟩ := List.append_of_mem ha
  have haQ : a ≠ D.edge Q ∧ a ≠ Q := ⟨fun e => h.ne_append (U := P :: X₁) (I := A) (x := a)
    (V := B ++ Q :: Y) (by simp [hX, hA, e]),
    fun e => h.ne_append (U := P :: (X₁ ++ D.edge Q :: A)) (I := B) (x := a) (V := Y) (by
      simp [hX, hA, e])⟩
  have hP : P ≠ D.edge Q ∧ P ≠ Q := ⟨fun e => h.ne_append (U := []) (I := X₁) (x := P)
    (V := X₂ ++ Q :: Y) (by simp [hX, e]), fun e => h.ne_append (U := []) (I := X) (x := P)
    (V := Y) (by simp [e])⟩
  have h₃ : ψ s = ψ P := by rcases hs with rfl | rfl; exacts [rfl, hj P (by simp) hP.1 hP.2]
  have haX : a ∈ X := hX ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha)
  have := hN a (by simp [haX]) haQ.1 haQ.2
  rw [h₃, hJ P (by simp), hI a ha] at this
  exact ⟨haX, fun e => hne (this (Or.inl e)).symm, fun e => hne (this (Or.inr e)).symm⟩

omit hPF

variable (hdis : F.Pairwise fun f g => g ≠ f ∧ g ≠ D.edge f)

include hdis

/-- No edge leads from one slot between the ends of the line to a later one. -/
theorem ne_append_edge {X₁ X₂ : List (Fin D.numCrossings × Fin 4)}
    (hX : X = X₁ ++ x :: (I ++ D.edge x :: X₂)) : False := by
  have hL : P :: (X ++ Q :: Y) = (P :: X₁) ++ x :: (I ++ D.edge x :: (X₂ ++ Q :: Y)) := by
    simp [hX]
  have hrot : P :: (X ++ Q :: Y) ~r x :: (I ++ D.edge x :: (X₂ ++ Q :: (Y ++ P :: X₁))) := by
    rw [hL]
    simpa using (List.isRotated_append (l := P :: X₁)
      (l' := x :: (I ++ D.edge x :: (X₂ ++ Q :: Y))))
  have hP : P ≠ x ∧ P ≠ D.edge x := ⟨fun e => h.ne_append (U := []) (I := X₁) (x := P)
    (V := I ++ D.edge x :: (X₂ ++ Q :: Y)) (by simp [hX, e]),
    fun e => h.ne_append (U := []) (I := X₁ ++ x :: I) (x := P) (V := X₂ ++ Q :: Y) (by
      simp [hX, e])⟩
  have hQ : Q ≠ x ∧ Q ≠ D.edge x := ⟨fun e => h.ne_append (U := P :: X₁)
    (I := I ++ D.edge x :: X₂) (x := x) (V := Y) (by simp [hX, e]),
    fun e => h.ne_append (U := P :: (X₁ ++ x :: I)) (I := X₂) (x := Q) (V := Y) (by
      simp [hX, e])⟩
  by_cases hx : x ∈ F ∨ D.edge x ∈ F
  · obtain ⟨f, hfF, hf⟩ : ∃ f ∈ F, f = x ∨ f = D.edge x :=
      hx.elim (fun h => ⟨_, h, Or.inl rfl⟩) fun h => ⟨_, h, Or.inr rfl⟩
    obtain ⟨F₁, F₂, rfl⟩ := List.append_of_mem hfF
    obtain ⟨ψ, hψ, hne, hj, -, hJ⟩ := exists_separating hD h.inv hrot
    have hoff : ∀ g ∈ F₁ ++ f :: F₂, g ≠ f → g ≠ D.edge f → ψ (D.edge g) = ψ g :=
      fun g hg h₁ h₂ => hj g (h.isOpen g hg)
        (by rcases hf with rfl | rfl; exacts [h₁, by rwa [D.edge_edge] at h₂])
        (by rcases hf with rfl | rfl; exacts [h₂, h₁])
    rw [List.pairwise_append, List.pairwise_cons] at hdis
    obtain ⟨w₁, w₂⟩ := isWay_append.1 hF
    have e₁ := (w₁.eq hψ fun g hg => hoff g (List.mem_append_left _ hg)
      (fun e => (hdis.2.2 g hg f List.mem_cons_self).1 e.symm) fun e =>
        (hdis.2.2 g hg f List.mem_cons_self).2 (by rw [e, D.edge_edge])).1
    have e₂ := (w₂.eq hψ fun g hg => hoff g (by simp [hg]) (hdis.2.1.1 g hg).1
      (hdis.2.1.1 g hg).2).1
    have hjP : ψ (D.edge P) = ψ P := hj P (by simp) hP.1 hP.2
    have hjQ : ψ (D.edge Q) = ψ Q := hj Q (by simp) hQ.1 hQ.2
    have h₃ : ψ s = ψ P := by rcases hs with rfl | rfl; exacts [rfl, hjP]
    have h₄ : ψ t = ψ Q := by rcases ht with rfl | rfl; exacts [rfl, hjQ]
    rw [h₃, hJ P (by simp)] at e₁
    rw [h₄, hJ Q (by simp)] at e₂
    rcases hf with rfl | rfl
    · exact hne e₁.symm
    · rw [D.edge_edge] at e₂
      exact hne e₂
  · rw [not_or] at hx
    obtain ⟨ψ, hne, hj, hI, hJ, -, hN⟩ := h.eq_of_chord hD hF hrot hx.1 hx.2
    have h₃ : ψ s = ψ P := by rcases hs with rfl | rfl; exacts [rfl, hj P (by simp) hP.1 hP.2]
    have hnil : I = [] := h.eq_nil hD hL fun a ha => by
      obtain ⟨A, B, hA⟩ := List.append_of_mem ha
      have hax : a ≠ x ∧ a ≠ D.edge x := ⟨fun e => h.ne_append (U := P :: X₁) (I := A) (x := x)
        (V := B ++ D.edge x :: (X₂ ++ Q :: Y)) (by simp [hX, hA, e]),
        fun e => h.ne_append (U := P :: (X₁ ++ x :: A)) (I := B) (x := a) (V := X₂ ++ Q :: Y) (by
          simp [hX, hA, e])⟩
      have haX : a ∈ X := by simp [hX, ha]
      have := hN a (by simp [haX]) hax.1 hax.2
      rw [h₃, hJ P (by simp), hI a ha] at this
      exact ⟨haX, fun e => hne (this (Or.inl e)).symm, fun e => hne (this (Or.inr e)).symm⟩
    exact (h.cap X₁ x X₂ (by simp [hX, hnil])).elim hx.1 hx.2

/-- No edge leads from one slot between the ends of the line to another one. -/
theorem edge_notMem (hx : x ∈ X) : D.edge x ∉ X := by
  intro hy
  obtain ⟨A, B, hX⟩ := List.append_of_mem hx
  rw [hX, List.mem_append, List.mem_cons] at hy
  rcases hy with hy | hy | hy
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hy
    exact h.ne_append_edge hD hs ht hF hdis (X₁ := A₁) (x := D.edge x) (I := A₂) (X₂ := B) (by
      simp [hX, D.edge_edge])
  · exact D.edge_ne x hy
  · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hy
    exact h.ne_append_edge hD hs ht hF hdis hX

include hPF

/-- Apart from a kink at either end, there are at most as many slots between the ends of the line
as edges on the way. -/
theorem exists_eq_append : ∃ A X' B, X = A ++ (X' ++ B) ∧ (A = [] ∨ A = [D.edge P]) ∧
    (B = [] ∨ B = [D.edge Q]) ∧ X'.length ≤ F.length := by
  obtain ⟨A, Z, hA, hA', hZ⟩ : ∃ A Z, X = A ++ Z ∧ (A = [] ∨ A = [D.edge P]) ∧ D.edge P ∉ Z := by
    by_cases hP : D.edge P ∈ X
    · obtain ⟨X₁, X₂, hX⟩ := List.append_of_mem hP
      obtain rfl := h.eq_nil_of_edge_first hD ht hF hPF hX
      refine ⟨[D.edge P], X₂, hX, Or.inr rfl, fun hm => ?_⟩
      obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hm
      exact h.ne_append (U := [P]) (I := B₁) (x := D.edge P) (V := B₂ ++ Q :: Y) (by simp [hX])
    · exact ⟨[], X, rfl, Or.inl rfl, hP⟩
  obtain ⟨X', B, hB, hB', hX'⟩ :
      ∃ X' B, Z = X' ++ B ∧ (B = [] ∨ B = [D.edge Q]) ∧ D.edge Q ∉ X' := by
    by_cases hQ : D.edge Q ∈ Z
    · obtain ⟨Z₁, Z₂, rfl⟩ := List.append_of_mem hQ
      obtain rfl := h.eq_nil_of_edge_last hD hs hF hPF (X₁ := A ++ Z₁) (X₂ := Z₂) (by simp [hA])
      refine ⟨Z₁, [D.edge Q], rfl, Or.inr rfl, fun hm => ?_⟩
      obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hm
      exact h.ne_append (U := P :: (A ++ B₁)) (I := B₂) (x := D.edge Q) (V := Q :: Y) (by
        simp [hA])
    · exact ⟨Z, [], by simp, Or.inl rfl, hQ⟩
  refine ⟨A, X', B, by rw [hA, hB], hA', hB', ?_⟩
  have hsub : ∀ x ∈ X', x ∈ X := fun x hx => by simp [hA, hB, hx]
  have hway : ∀ x ∈ X', x ∈ F ∨ D.edge x ∈ F := fun x hx => by
    by_contra hn
    rw [not_or] at hn
    have hm := h.edge_mem (hsub x hx) hn.1 hn.2
    rw [List.mem_cons, List.mem_append, List.mem_cons] at hm
    rcases hm with e | e | e | e
    · exact hZ (by rw [← e, D.edge_edge, hB]; exact List.mem_append_left _ hx)
    · exact h.edge_notMem hD hs ht hF hdis (hsub x hx) e
    · exact hX' (by rwa [← e, D.edge_edge])
    · exact h.edge_notMem_back hD hs ht hF (hsub x hx) hn.1 hn.2 e
  classical
  let g : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x =>
    if x ∈ F then x else D.edge x
  have hg : ∀ x, g x = x ∨ g x = D.edge x := fun x => by
    by_cases hx : x ∈ F
    · exact Or.inl (if_pos hx)
    · exact Or.inr (if_neg hx)
  have hn : X'.Nodup := by
    have := h.inv.nodup
    rw [hA, hB, List.append_assoc, List.append_assoc] at this
    exact this.sublist ((List.sublist_append_left X' _).trans ((List.sublist_append_right A _).trans
      (List.sublist_cons_self P _)))
  rw [← List.length_map g]
  refine (List.subperm_of_subset (hn.map_on fun x hx y hy e => ?_) fun y hy => ?_).length_le
  · by_contra hne
    have : D.edge x = y := by
      rcases hg x with h₁ | h₁ <;> rcases hg y with h₂ | h₂ <;> rw [h₁, h₂] at e
      · exact absurd e hne
      · rw [e, D.edge_edge]
      · exact e
      · exact absurd (D.edge.injective e) hne
    exact h.edge_notMem hD hs ht hF hdis (hsub x hx) (this ▸ hsub y hy)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    show (if x ∈ F then x else D.edge x) ∈ F
    split_ifs with hxF
    · exact hxF
    · exact (hway x hx).resolve_left hxF

end IsStuck

/-- **Sweeping.**  A property of the slots passed that is kept when the line is pushed over a
crossing, and when it is closed up where it passes an edge there and back, holds for some line
that passes at most as many edges as the way, apart from a kink at either end. -/
theorem exists_swept (hD : D.IsPlanar) {P Q s t : Fin D.numCrossings × Fin 4}
    {Y : List (Fin D.numCrossings × Fin 4)} (hs : s = P ∨ s = D.edge P) (ht : t = Q ∨ t = D.edge Q)
    (hF : IsWay D s F t) (hPF : ∀ f ∈ F, f ≠ P ∧ f ≠ D.edge P ∧ f ≠ Q ∧ f ≠ D.edge Q)
    (hdis : F.Pairwise fun f g => g ≠ f ∧ g ≠ D.edge f)
    {p : Finset (Fin D.numCrossings) → List (Fin D.numCrossings × Fin 4) → Prop}
    (hjoin : ∀ S A x B, D.PeelInvariant S (P :: (A ++ x :: B ++ Q :: Y)) → (D.edge x).1 ∉ S →
      p S (A ++ x :: B) → p (insert (D.edge x).1 S) (A ++ ([((D.edge x).1, (D.edge x).2 + 3),
        ((D.edge x).1, (D.edge x).2 + 2), ((D.edge x).1, (D.edge x).2 + 1)] ++ B)))
    (hcap : ∀ S A x B, D.PeelInvariant S (P :: (A ++ x :: D.edge x :: B ++ Q :: Y)) →
      p S (A ++ x :: D.edge x :: B) → p S (A ++ B))
    {X : List (Fin D.numCrossings × Fin 4)} (h : D.PeelInvariant S (P :: (X ++ Q :: Y)))
    (hopen : ∀ f ∈ F, f.1 ∈ S → f ∈ P :: (X ++ Q :: Y)) (hp : p S X) :
    ∃ S A X' B, D.PeelInvariant S (P :: (A ++ (X' ++ B) ++ Q :: Y)) ∧ p S (A ++ (X' ++ B)) ∧
      (A = [] ∨ A = [D.edge P]) ∧ (B = [] ∨ B = [D.edge Q]) ∧ X'.length ≤ F.length := by
  induction hn : 5 * (D.numCrossings - S.card) + X.length using Nat.strong_induction_on
    generalizing S X with
  | _ n ih =>
  subst hn
  by_cases hj : ∀ x ∈ X, x ∉ F → D.edge x ∉ F → (D.edge x).1 ∈ S
  · by_cases hc : ∀ A x B, X = A ++ x :: D.edge x :: B → x ∈ F ∨ D.edge x ∈ F
    · obtain ⟨A, X', B, rfl, hA, hB, hl⟩ :=
        (⟨h, hopen, hj, hc⟩ : IsStuck D S P X Q Y F).exists_eq_append hD hs ht hF hPF hdis
      exact ⟨S, A, X', B, h, hp, hA, hB, hl⟩
    · push Not at hc
      obtain ⟨A, x, B, rfl, h₁, h₂⟩ := hc
      refine ih _ ?_ (X := A ++ B) ?_ (fun f hf hfS => ?_) (hcap S A x B h hp) rfl
      · simp
      · have := (show D.PeelInvariant S ((P :: A) ++ x :: D.edge x :: (B ++ Q :: Y)) by
          simpa using h).cap
        simpa using this
      · have := hopen f hf hfS
        have h₃ : f ≠ x := fun e => h₁ (e ▸ hf)
        have h₄ : f ≠ D.edge x := fun e => h₂ (e ▸ hf)
        simpa [h₃, h₄] using this
  · push Not at hj
    obtain ⟨x, hx, h₁, h₂, hxS⟩ := hj
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    refine ih _ ?_ ?_ (fun f hf hfS => ?_) (hjoin S A x B h hxS hp) rfl
    · have := Finset.card_lt_card (S.ssubset_univ_iff.2 fun e => hxS (e ▸ Finset.mem_univ _))
      rw [Finset.card_insert_of_notMem hxS]
      simp at this ⊢
      omega
    · have := (show D.PeelInvariant S ((P :: A) ++ x :: (B ++ Q :: Y)) by simpa using h).join hxS
      simpa using this
    · have h₃ : f ≠ x := fun e => h₁ (e ▸ hf)
      have h₄ : f ≠ D.edge x := fun e => h₂ (e ▸ hf)
      rcases Finset.mem_insert.1 hfS with hc | hfS
      · have := mem_clockwiseSlots (k := (D.edge x).2).2 hc
        rw [clockwiseSlots, List.mem_cons] at this
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (this.resolve_left h₄))))
      · have := hopen f hf hfS
        simp only [List.mem_cons, List.mem_append, h₃, false_or] at this ⊢
        rcases this with e | (e | e) | e | e <;> simp [e]

end RefinedNotions.PassMove
