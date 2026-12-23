/-
The two discs of a knot diagram in which a half twist has been pushed through one of them.
-/
import Canon.JonesUnknot.Proofs.Halves.Flype.Edges
import Canon.JonesUnknot.Proofs.Halves.Gluing
import Canon.JonesUnknot.Proofs.Halves.Symmetry

/-!
# The discs of a twisted diagram

A disc with four arcs on its rim and a crossing of two of these arcs are a part of a knot diagram.
When the half twist of the two arcs has been pushed through the disc, the diagram is made up of the
same rest, the disc turned over, and a crossing of the other two arcs.

## Main results

* `RefinedNotions.JonesUnknot.Disc.IsPlaced.map`: a disc is placed in another diagram as well.
* `RefinedNotions.JonesUnknot.Disc.AreHalves.exists_of_twistedWord`: the two discs of the new diagram.
-/

open Canon Diagram RefinedNotions.PassMove RefinedNotions.HalfTwist

namespace RefinedNotions.JonesUnknot.Disc

variable {A B T : Disc} {P P' : PD} {φ : ℕ → P.Dart} {b : Bool}

/-- A placed code is placed in another diagram as well, when a map of the darts keeps its crossings
and arcs. -/
theorem IsPlaced.map (h : A.IsPlaced P φ) {θ : P.Dart → P'.Dart}
    (hinj : ∀ c ∈ A.crossings φ, ∀ c' ∈ A.crossings φ, ∀ i j, (θ (c, i)).1 = (θ (c', j)).1 → c = c')
    (hturn : ∀ c ∈ A.crossings φ, ∀ i j : ZMod 4,
      θ (c, i + j) = ((θ (c, i)).1, (θ (c, i)).2 + j))
    (hover : ∀ c ∈ A.crossings φ, ∀ i, P'.isOver (θ (c, i)) = P.isOver (c, i))
    (hedge : ∀ e ∈ A.edges, P'.edge (θ (φ e.1)) = θ (φ e.2)) : A.IsPlaced P' (θ ∘ φ) where
  toIsWellFormed := h.toIsWellFormed
  injective c hc c' hc' e := h.injective c hc c' hc'
    (hinj _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ _ _ e)
  turn c hc i hi := by
    rw [Function.comp_apply, h.turn c hc i hi, hturn _ ⟨c, hc, rfl⟩]
    rfl
  isOver c b hb := by
    have hc : c < A.size := h.length_over ▸ (List.getElem?_eq_some_iff.1 hb).1
    rw [← h.isOver c b hb, Function.comp_apply, h.turn c hc 1 (by norm_num)]
    exact hover _ ⟨c, hc, rfl⟩ _
  edge := hedge

/-- The darts of a placed code lie at its crossings. -/
theorem IsPlaced.mem_crossings (h : A.IsPlaced P φ) {d : ℕ} (hd : d < 4 * A.size) :
    (φ d).1 ∈ A.crossings φ := by
  refine ⟨d / 4, by omega, ?_⟩
  conv_rhs => rw [← Nat.div_add_mod d 4, h.turn _ (by omega) _ (Nat.mod_lt _ four_pos)]

/-- **The diagram of the twisted word.**  Let a disc with four ends and a crossing on two of them be
a part of a diagram.  When a half twist has been pushed through the disc, the crossing lies on the
other two ends and the disc is turned over. -/
theorem AreHalves.exists_of_twistedWord {D : LinkDiagram} {hD : D.IsPlanar}
    {φ ψ : ℕ → Fin D.numCrossings × Fin 4} {t₀ t₁ t₂ t₃ : ℕ}
    (hT : T.IsWellFormed) (hl : T.rim = [t₀, t₁, t₂, t₃])
    (h : AreHalves (T.attach 2 b) B (PD.ofUnoriented D.toUnorientedDiagram hD) φ ψ)
    {w : List (Fin D.numCrossings × Bool)} (hw : IsOfWord D.gaussDiagram w D.isPositive id)
    {d : Fin D.numCrossings} (hd : (φ (4 * T.size)).1 = d) {S : Finset (Fin D.numCrossings)}
    (hS : ∀ c, c ∈ S ↔ c = d ∨ ∃ i < T.size, (φ (4 * i)).1 = c)
    {G : GaussDiagram} {e : Fin G.numArrows → Name D}
    (hG : IsOfWord G (twistedWord D b w d S [φ t₃, φ t₂]) (twistSign D b) e)
    (hne : φ t₃ ≠ φ t₂) (hn : G.numArrows = D.numCrossings) (hp : G.toLinkDiagram.IsPlanar) :
    ∃ φ' ψ', ((T.turnOver.attach 2 b).rotate 2).AreHalves B
      (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp) φ' ψ' := by
  have : NeZero G.numArrows := ⟨hn ▸ (Fin.pos (φ 0).1).ne'⟩
  obtain ⟨h1, h2, h3, h5, h6⟩ := (isPlaced_attach_iff hT (by norm_num) (by simp [hl])).1 h.left
  have hrim : B.rim.map ψ = [D.edge (φ t₃), D.edge (φ t₂), D.edge (φ (4 * T.size + 3)),
      D.edge (φ (4 * T.size + 2))] := by
    refine h.rim.trans ?_
    simp only [Disc.attach, hl]
    rfl
  have e₀₁ : [φ (4 * T.size), φ (4 * T.size + 1)] = [D.edge (φ t₁), D.edge (φ t₀)] := by
    rw [hl] at h6
    exact h6
  simp only [List.cons.injEq, and_true] at e₀₁
  have hTm : ∀ i < 4 * T.size, ∃ j < T.size, (φ (4 * j)).1 = (φ i).1 := fun i hi =>
    h1.mem_crossings hi
  have hBm : ∀ i < 4 * B.size, ∃ j < B.size, (ψ (4 * j)).1 = (ψ i).1 := fun i hi =>
    h.right.mem_crossings hi
  have hTd : ∀ i < 4 * T.size, (φ i).1 ≠ d := fun i hi e => by
    obtain ⟨j, hj, hij⟩ := hTm i hi
    exact h2 j hj (hij.trans (e.trans hd.symm))
  have hBd : ∀ i < 4 * B.size, (ψ i).1 ≠ d := fun i hi e => by
    obtain ⟨j, hj, hij⟩ := hBm i hi
    exact h.ne T.size (Nat.lt_succ_self _) j hj (hd.trans (hij.trans e).symm)
  have hBT : ∀ i < 4 * T.size, ∀ j < 4 * B.size, (φ i).1 ≠ (ψ j).1 := fun i hi j hj e => by
    obtain ⟨k, hk, hik⟩ := hTm i hi
    obtain ⟨l, hl, hjl⟩ := hBm j hj
    exact h.ne k (Nat.lt_succ_of_lt hk) l hl (hik.trans (e.trans hjl.symm))
  have hTS : ∀ i < 4 * T.size, (φ i).1 ∈ S := fun i hi => (hS _).2 (.inr (hTm i hi))
  have hBS : ∀ i < 4 * B.size, (ψ i).1 ∉ S := fun i hi e => by
    rcases (hS _).1 e with e | ⟨j, hj, hij⟩
    exacts [hBd i hi e, hBT (4 * j) (by omega) i hi hij]
  have ht : ∀ t ∈ [t₀, t₁, t₂, t₃], t < 4 * T.size := fun t ht => h1.rim_lt t (hl ▸ ht)
  have hβ : ∀ x ∈ B.rim.map ψ, ∃ r < 4 * B.size, ψ r = x := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact ⟨r, h.right.rim_lt r hr, rfl⟩
  rw [hrim] at hβ
  simp only [List.forall_mem_cons] at ht hβ
  obtain ⟨ht₀, ht₁, ht₂, ht₃, -⟩ := ht
  obtain ⟨⟨β₃, hβ₃, eβ₃⟩, ⟨β₂, hβ₂, eβ₂⟩, ⟨β₁, hβ₁, eβ₁⟩, ⟨β₀, hβ₀, eβ₀⟩, -⟩ := hβ
  -- the arcs of the new diagram
  have hL : ∀ x ∈ [φ t₃, φ t₂], x.1 ≠ d ∧ x.1 ∈ S ∧ (D.edge x).1 ∉ S := by
    simp only [List.forall_mem_cons]
    refine ⟨⟨hTd _ ht₃, hTS _ ht₃, ?_⟩, ⟨hTd _ ht₂, hTS _ ht₂, ?_⟩, by simp⟩
    · rw [← eβ₃]
      exact hBS _ hβ₃
    · rw [← eβ₂]
      exact hBS _ hβ₂
  have hLd : ∀ x ∈ [φ t₃, φ t₂], x.1 ≠ d := fun x hx => (hL x hx).1
  let θ : Fin D.numCrossings × Fin 4 → Fin G.numArrows × Fin 4 := fun x => slotAt e (turnedAt D S x)
  have arc : ∀ {x y}, D.edge x = y → x.1 ≠ d → y.1 ≠ d → (x.1 ∈ S ↔ y.1 ∈ S) →
      G.edgeFun (θ x) = θ y := by
    rintro x _ rfl h₁ h₂ h₃
    refine edgeFun_turnedAt hw hG hLd h₁ h₂ (.inl rfl) (fun hx => ?_) fun hx => ?_
    · exact (hL x hx).2.2 (h₃.1 (hL x hx).2.1)
    · have := (hL _ hx).2.2
      rw [D.edge_edge] at this
      exact this (h₃.2 (hL _ hx).2.1)
  have hmem : ∀ v, v ∈ w := fun v => (hw.mem_iff v).2 ⟨v.1, rfl⟩
  have hLn : [φ t₃, φ t₂].Nodup := by simpa using hne
  have hf : ∀ {c : Fin D.numCrossings}, c ≠ d → e (Function.invFun e (.inl c)) = .inl c :=
    fun {c} hc => Function.invFun_eq ((hG.mem_iff (.inl c, b)).1
      ((mem_twistedWord_iff hmem hLn).2 (.inl ⟨c, hc, rfl⟩)))
  have hinj : ∀ {c c' : Fin D.numCrossings}, c ≠ d → c' ≠ d → ∀ i j,
      (θ (c, i)).1 = (θ (c', j)).1 → c = c' := fun {c c'} hc hc' i j h => by
    have h' := congrArg e (show Function.invFun e (.inl c) = Function.invFun e (.inl c') from h)
    rw [hf hc, hf hc'] at h'
    exact Sum.inl_injective h'
  have right : IsPlaced B (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp) (θ ∘ ψ) := by
    have hB : ∀ c ∈ B.crossings (P := PD.ofUnoriented D.toUnorientedDiagram hD) ψ,
        (c : Fin D.numCrossings) ≠ d ∧ (c : Fin D.numCrossings) ∉ S := by
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hBd _ (by omega), hBS _ (by omega)⟩
    refine h.right.map (P' := PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp) (θ := θ)
      (fun c hc c' hc' i j => hinj (hB c hc).1 (hB c' hc').1 i j)
      (fun c hc i j => ?_) (fun c hc i => ?_) fun a ha => ?_
    · exact Prod.ext rfl ((if_neg (hB c hc).2).trans (congrArg (· + j) (if_neg (hB c hc).2).symm))
    · exact congrArg (fun k : Fin 4 => decide (k = 1 ∨ k = 3) == true) (if_neg (hB c hc).2)
    · have := h.right.edge_lt a ha
      exact arc (h.right.edge a ha) (hBd _ this.1) (hBd _ this.2)
        (iff_of_false (hBS _ this.1) (hBS _ this.2))
  have left : IsPlaced T.turnOver (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp)
      fun i => θ (φ (turnedDart i)) := by
    have h0 : ∀ c, turnedDart (4 * c) = 4 * c := fun c => by unfold turnedDart; omega
    have hC : ∀ c ∈ T.turnOver.crossings
        (turnedPlace (P := PD.ofUnoriented D.toUnorientedDiagram hD) φ),
        (c : Fin D.numCrossings) ≠ d ∧ (c : Fin D.numCrossings) ∈ S := by
      rintro _ ⟨i, hi, rfl⟩
      have := Nat.mul_lt_mul_of_pos_left (show i < T.size from hi) four_pos
      change (φ (turnedDart (4 * i))).1 ≠ d ∧ (φ (turnedDart (4 * i))).1 ∈ S
      rw [h0]
      exact ⟨hTd _ this, hTS _ this⟩
    have := h1.turnOver.map (P' := PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp)
      (θ := fun x => θ (x.1, -x.2))
      (fun c hc c' hc' i j => hinj (hC c hc).1 (hC c' hc').1 _ _)
      (fun c hc i j => ?_) (fun c hc i => ?_) fun a ha => ?_
    · exact this.congr fun n _ => congrArg θ (Prod.ext rfl (neg_neg _).symm)
    · have key : ∀ k i j : Fin 4, k - -(i + j) = k - -i + j := by decide
      exact Prod.ext rfl ((if_pos (hC c hc).2).trans ((key _ i j).trans
        (congrArg (· + j) (if_pos (hC c hc).2).symm)))
    · have key : ∀ (s : Bool) (i : Fin 4), (decide ((if s = true then 3 else 1) - -i = 1 ∨
          (if s = true then 3 else 1) - -i = 3) == true) = !(decide (-i = 1 ∨ -i = 3) == true) := by
        decide
      exact (congrArg (fun k : Fin 4 => decide (k = 1 ∨ k = 3) == true) (if_pos (hC c hc).2)).trans
        (key _ i)
    · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      have hlt := h1.edge_lt a ha'
      have hq : ∀ n, θ ((φ (turnedDart (turnedDart n))).1, - -(φ (turnedDart (turnedDart n))).2) =
          θ (φ n) := fun n => by
        rw [turnedDart_turnedDart, neg_neg]
      exact (congrArg G.edgeFun (hq a.1)).trans ((arc (h1.edge a ha') (hTd _ hlt.1) (hTd _ hlt.2)
        (iff_of_true (hTS _ hlt.1) (hTS _ hlt.2))).trans (hq a.2).symm)
  -- the new crossing
  have hdS : d ∈ S := (hS d).2 (.inl rfl)
  obtain ⟨j₃, k₃⟩ := edgeFun_joinedAt (x := φ t₃) (c := (.inr (φ t₃, φ t₂), b)) hw hG hLd
    (hTd _ ht₃) (eβ₃ ▸ hBd _ hβ₃) (.inl rfl) (fun hx => hBS _ hβ₃ (eβ₃ ▸ (hL _ hx).2.1))
    (by simp [twistVisits])
  obtain ⟨j₂, k₂⟩ := edgeFun_joinedAt (x := φ t₂) (c := (.inr (φ t₃, φ t₂), !b)) hw hG hLd
    (hTd _ ht₂) (eβ₂ ▸ hBd _ hβ₂) (.inl rfl) (fun hx => hBS _ hβ₂ (eβ₂ ▸ (hL _ hx).2.1))
    (by simp [twistVisits, hne])
  rw [joinedAt_pair] at j₃ k₃
  have hm : e (Function.invFun e (.inr (φ t₃, φ t₂))) = .inr (φ t₃, φ t₂) :=
    Function.invFun_eq ((hG.mem_iff (.inr (φ t₃, φ t₂), b)).1
      ((mem_twistedWord_iff hmem hLn).2 (.inr ⟨_, _, .refl _, rfl⟩)))
  have ho := joinedAt_pair_snd (D := D) (o := b) (x := φ t₃) (y := φ t₂)
  rw [joinedAt_pair] at ho
  have hx₀ : (joinedAt D b (φ t₂) (.inr (φ t₃, φ t₂), !b)).1 = .inr (φ t₃, φ t₂) := by
    rw [joinedAt]
    split_ifs <;> rfl
  generalize joinedAt D b (φ t₂) (.inr (φ t₃, φ t₂), !b) = x₀ at j₃ k₃ j₂ k₂ ho hx₀
  -- the strands through the old crossing
  have hthro : ∀ t, t < 4 * T.size → ∀ i : Fin 4, D.edge (φ t) = (d, i) →
      (D.edge (d, i + 2)).1 ∉ S → G.edgeFun (θ (φ t)) = θ (D.edge (d, i + 2)) := by
    intro t ht i hti hB
    refine edgeFun_turnedAt hw hG hLd (hTd _ ht) (fun e => hB (by rw [e]; exact hdS))
      (.inr ⟨by rw [hti], ?_⟩) (fun hx => ?_) fun hx => hB (hL _ hx).2.1
    · rw [hti, D.edge_edge]
      rfl
    · exact (hL _ hx).2.2 (by rw [hti]; exact hdS)
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Fin G.numArrows × Fin 4, x₁ = slotAt e x₀ := ⟨_, rfl⟩
  have hadd : ∀ i : Fin 4, slotAt e (x₀.1, x₀.2 + i) = (x₁.1, x₁.2 + i) := fun i => by
    rw [hx₁]
    rfl
  have hnx : ∀ y, y.1 ≠ d → (θ y).1 ≠ x₁.1 := fun y hy h => by
    rw [hx₁, slotAt, hx₀] at h
    have h' := congrArg e h
    rw [hm] at h'
    exact Sum.inl_ne_inr ((hf hy).symm.trans h')
  replace j₂ : G.edgeFun (θ (φ t₂)) = x₁ := j₂.trans hx₁.symm
  replace j₃ : G.edgeFun (θ (φ t₃)) = (x₁.1, x₁.2 + 1) := j₃.trans (hadd 1)
  replace k₂ : G.edgeFun (x₁.1, x₁.2 + 2) = θ (D.edge (φ t₂)) := hadd 2 ▸ k₂
  replace k₃ : G.edgeFun (x₁.1, x₁.2 + 3) = θ (D.edge (φ t₃)) := by
    have e : x₀.2 + 1 + 2 = x₀.2 + 3 := add_assoc _ _ _
    rw [← hadd, ← e]
    exact k₃
  let χ := T.turnOver.place (P := PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp)
    (fun i => θ (φ (turnedDart i))) x₁
  have hχ : ∀ t < 4 * T.size, χ (turnedDart t) = θ (φ t) := fun t ht => by
    refine (place_of_lt (A := T.turnOver) _ (turnedDart_lt ht)).trans ?_
    rw [turnedDart_turnedDart]
  have hχ' : ∀ i : Fin 4, χ (4 * T.size + i) = (x₁.1, x₁.2 + i) := fun i =>
    (place_add (A := T.turnOver) _ (i : ℕ)).trans (by fin_cases i <;> rfl)
  have hχ₀ : χ (4 * T.size) = x₁ := (hχ' 0).trans (Prod.ext rfl (add_zero _))
  have hrim' : T.turnOver.rim = [turnedDart t₃, turnedDart t₂, turnedDart t₁, turnedDart t₀] := by
    change (T.rim.map turnedDart).reverse = _
    rw [hl]
    rfl
  refine ⟨χ, θ ∘ ψ, IsPlaced.rotate ?_ 2, right, ?_, ?_, ?_⟩
  · refine (isPlaced_attach_iff hT.turnOver (by norm_num) (by simp [length_rim_turnOver, hl])).2
      ⟨left.congr fun n hn => place_of_lt _ hn, fun c hc => ?_, fun i hi => ?_, ?_, ?_⟩
    · have hc' : 4 * c < 4 * T.size := Nat.mul_lt_mul_of_pos_left hc four_pos
      have e₁ := hχ _ (turnedDart_lt hc')
      rw [turnedDart_turnedDart] at e₁
      change (χ (4 * c)).1 ≠ (χ (4 * T.size)).1
      rw [e₁, hχ₀]
      exact hnx _ (hTd _ (turnedDart_lt hc'))
    · exact (place_add (A := T.turnOver) _ i).trans (by
        change _ = ((χ (4 * T.size)).1, (χ (4 * T.size)).2 + (i : ZMod 4))
        rw [hχ₀])
    · have key : ∀ k : Fin 4, (decide (k = 1 ∨ k = 3) == true) =
          (![false, true, false, true] : Fin 4 → Bool) k := by decide
      refine (congrArg (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp).isOver
        (hχ' 1)).trans ((key _).trans ?_)
      rw [hx₁]
      exact ho
    · rw [hrim']
      change [χ (4 * T.size), χ (4 * T.size + 1)] =
        [G.edgeFun (χ (turnedDart t₂)), G.edgeFun (χ (turnedDart t₃))]
      rw [hχ _ ht₂, hχ _ ht₃, j₂, j₃, hχ₀]
      exact congrArg (fun y => [x₁, y]) (hχ' 1)
  · rintro c hc c' hc'
    have hc' : 4 * c' < 4 * B.size := Nat.mul_lt_mul_of_pos_left hc' four_pos
    change (χ (4 * c)).1 ≠ (θ (ψ (4 * c'))).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show c < T.size + 1 from hc) with hc | rfl
    · have hc : 4 * c < 4 * T.size := Nat.mul_lt_mul_of_pos_left hc four_pos
      have e₁ := hχ _ (turnedDart_lt hc)
      rw [turnedDart_turnedDart] at e₁
      rw [e₁]
      exact fun e => hBT _ (turnedDart_lt hc) _ hc'
        (hinj (hTd _ (turnedDart_lt hc)) (hBd _ hc') _ _ e)
    · rw [hχ₀]
      exact (hnx _ (hBd _ hc')).symm
  · have e : ((T.turnOver.attach 2 b).rotate 2).rim =
        [turnedDart t₁, turnedDart t₀, 4 * T.size + 2, 4 * T.size + 3] := by
      change (List.range' (4 * T.size + 2) 2 ++ T.turnOver.rim.drop 2).rotate 2 = _
      rw [hrim']
      rfl
    have e' : B.rim.map (θ ∘ ψ) = [θ (D.edge (φ t₃)), θ (D.edge (φ t₂)),
        θ (D.edge (φ (4 * T.size + 3))), θ (D.edge (φ (4 * T.size + 2)))] := by
      rw [← List.map_map, hrim]
      rfl
    rw [e]
    refine e'.trans ?_
    change _ = [G.edgeFun (χ (4 * T.size + 3)), G.edgeFun (χ (4 * T.size + 2)),
      G.edgeFun (χ (turnedDart t₀)), G.edgeFun (χ (turnedDart t₁))]
    have f₁ : φ (4 * T.size + 1) = (d, (φ (4 * T.size)).2 + 1) :=
      (h3 1 (by norm_num)).trans (hd ▸ rfl)
    have f₂ : φ (4 * T.size + 2) = (d, (φ (4 * T.size)).2 + 2) :=
      (h3 2 (by norm_num)).trans (hd ▸ rfl)
    have f₃ : φ (4 * T.size + 3) = (d, (φ (4 * T.size)).2 + 1 + 2) :=
      (h3 3 (by norm_num)).trans (Prod.ext hd (add_assoc _ 1 2).symm)
    rw [hχ _ ht₀, hχ _ ht₁, hthro t₀ ht₀ _ (e₀₁.2.symm.trans f₁) (f₃ ▸ eβ₁ ▸ hBS _ hβ₁),
      hthro t₁ ht₁ _ (e₀₁.1.symm.trans (Prod.ext hd rfl)) (f₂ ▸ eβ₀ ▸ hBS _ hβ₀), ← f₂, ← f₃, ← k₂,
      ← k₃]
    exact congrArg₂ (fun y z => [G.edgeFun y, G.edgeFun z, _, _]) (hχ' 3).symm (hχ' 2).symm
  · exact hn.trans h.card

end RefinedNotions.JonesUnknot.Disc
