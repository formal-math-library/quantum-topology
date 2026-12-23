/-
Labels of the moves of a sphere with four holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BraidVertices
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FiveHoles
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FusionParam
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.NodeLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusComplex

/-!
# Flat labels of a sphere with four holes

The markings of the two bracketings of three letters are numbered by framed braids with three
strands.  After a change by a function the fusions have trivial labels.  The labels of the half
twists and of the twists of holes then satisfy the relations of the framed braid group, since the
hexagon and the square hold, and so they are the differences of a function.

## Main definition

* `AdditionalLemmas.Lego.braidLabels`: the labels of the generators of the framed braid group.

## Main results

* `AdditionalLemmas.Lego.IsFlat.exists_braidPotential`: these labels are the differences of a function on
  the framed braid group.
* `AdditionalLemmas.Lego.IsFlat.exists_isNodePotential_four`: flat labels are the differences of a
  function along the braiding moves which keep the outer circle of a node, the twists of the holes
  and the rotations.
-/

open scoped Manifold ContDiff
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  Surface

noncomputable section

namespace AdditionalLemmas.Lego

/-! ### The exchanges of three letters -/

/-- The nodes of `(ab)c`. -/
theorem pieces_leftTree : pieces 0 leftTree = [(0, 2, 1), (0, 1, 1)] :=
  rfl

/-- The nodes of `a(bc)`. -/
theorem pieces_rightTree : pieces 0 rightTree = [(0, 1, 2), (1, 1, 1)] :=
  rfl

/-- Exchanging `a` and `b` in `(ab)c`. -/
theorem isExchange_leftTree_inner : IsExchange (0, 1, 1) leftTree leftTree :=
  ⟨by simp [pieces_leftTree], rfl, fun z => by
    simp [pieces_leftTree, exchangeNode, exchangeStart, eq_comm]⟩

/-- Exchanging `b` and `c` in `a(bc)`. -/
theorem isExchange_rightTree_inner : IsExchange (1, 1, 1) rightTree rightTree :=
  ⟨by simp [pieces_rightTree], rfl, fun z => by
    simp [pieces_rightTree, exchangeNode, exchangeStart, eq_comm]⟩

/-- Exchanging `ab` and `c` in `(ab)c`. -/
theorem isExchange_leftTree : IsExchange (0, 2, 1) leftTree rightTree :=
  ⟨by simp [pieces_leftTree], rfl, fun z => by
    simp [pieces_leftTree, pieces_rightTree, exchangeNode, exchangeStart, eq_comm]⟩

/-- Exchanging `a` and `bc` in `a(bc)`. -/
theorem isExchange_rightTree : IsExchange (0, 1, 2) rightTree leftTree :=
  ⟨by simp [pieces_rightTree], rfl, fun z => by
    simp [pieces_leftTree, pieces_rightTree, exchangeNode, exchangeStart, eq_comm]⟩

/-! ### The framed braids of the exchanges -/

/-- The half twist of the first two of three holes. -/
abbrev firstGen : FramedBraidGroup 3 :=
  framedGen 3 (.inl (0 : Fin 2))

/-- The half twist of the last two of three holes. -/
abbrev lastGen : FramedBraidGroup 3 :=
  framedGen 3 (.inl (1 : Fin 2))

/-- The framed braid of the exchange of the first two holes. -/
theorem hasBraid_first : HasBraid 3 (blockExchange 3 0 1 1) firstGen :=
  .congr (modelIsotopic_blockExchange_one (by norm_num))
    (hasBraid_adjacentTwist (k := 3) (by norm_num) (0 : Fin 2))

/-- The framed braid of the exchange of the last two holes. -/
theorem hasBraid_last : HasBraid 3 (blockExchange 3 1 1 1) lastGen :=
  .congr (modelIsotopic_blockExchange_one (by norm_num))
    (hasBraid_adjacentTwist (k := 3) (by norm_num) (1 : Fin 2))

/-- The framed braid of the exchange of the first two holes with the last one. -/
theorem hasBraid_two_one : HasBraid 3 (blockExchange 3 0 2 1) (firstGen * lastGen) :=
  .congr (modelIsotopic_blockExchange_two_one (by norm_num))
    (.mul (by norm_num) (hasBraid_adjacentTwist (k := 3) (by norm_num) (0 : Fin 2))
      (hasBraid_adjacentTwist (k := 3) (by norm_num) (1 : Fin 2)))

/-- The framed braid of the exchange of the first hole with the last two. -/
theorem hasBraid_one_two : HasBraid 3 (blockExchange 3 0 1 2) (lastGen * firstGen) :=
  .congr (modelIsotopic_blockExchange_one_two (by norm_num))
    (.mul (by norm_num) (hasBraid_adjacentTwist (k := 3) (by norm_num) (1 : Fin 2))
      (hasBraid_adjacentTwist (k := 3) (by norm_num) (0 : Fin 2)))

/-! ### Relations -/

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
  {a₀ a₁ a₂ a₃ a₄ a₅ : StandardMarkingClass X}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Every class is that of a standard marking. -/
theorem exists_cls (a : StandardMarkingClass X) : ∃ M, cls M = a :=
  let ⟨M, hM, hs⟩ := a.2
  ⟨⟨M, hs⟩, Subtype.ext hM⟩

/-- The labels along a relator of a sphere with four holes cancel. -/
theorem IsFlat.four (hθ : IsFlat θ) (hS : IsOfType S 0 4 0) {w : List Letter} (hw : IsRelator 0 4 w)
    {M : StandardMarking X} {L : List (StandardMarking X)} (hs : Spells w ((M :: L).map cls))
    (he : ((M :: L).map cls).getLast (by simp) = cls M) :
    (((M :: L).map cls).zipWith θ (L.map cls)).prod = 1 :=
  hθ.relator (hS.interior I X.finrank_eq_two) hw (fun _ _ _ _ =>
    agreeOutside_interior (isConnected_interior X hS) _ _) hs he

/-- Twists of the holes commute with moves. -/
theorem IsFlat.twist_comm (hθ : IsFlat θ) (hS : IsOfType S 0 4 0) {m : MoveKind}
    (h₀ : (Letter.fwd m).Leads a₀ a₁) (h₁ : (Letter.fwd .twist).Leads a₁ a₂)
    (h₂ : (Letter.fwd m).Leads a₃ a₂) (h₃ : (Letter.fwd .twist).Leads a₀ a₃) :
    θ a₂ a₁ * θ a₁ a₀ = θ a₂ a₃ * θ a₃ a₀ := by
  obtain ⟨A₀, rfl⟩ := exists_cls a₀
  obtain ⟨A₁, rfl⟩ := exists_cls a₁
  obtain ⟨A₂, rfl⟩ := exists_cls a₂
  obtain ⟨A₃, rfl⟩ := exists_cls a₃
  have h := hθ.four hS (.twist (.inr (.inl ⟨rfl, rfl⟩)) m) (M := A₀)
    (L := [A₁, A₂, A₃, A₀]) ⟨h₀, h₁, h₂.symm, h₃.symm, trivial⟩ rfl
  simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.prod_cons, List.prod_nil, mul_one] at h
  rw [← mul_assoc, mul_eq_one_iff_inv_eq, mul_inv_rev, hθ.inv_eq, hθ.inv_eq] at h
  exact h

/-- **The hexagon.** -/
theorem IsFlat.hexagon (hθ : IsFlat θ) (hS : IsOfType S 0 4 0)
    (h₀ : (Letter.fwd .fusion).Leads a₀ a₁) (h₁ : (Letter.fwd .braiding).Leads a₁ a₂)
    (h₂ : (Letter.fwd .fusion).Leads a₂ a₃) (h₃ : (Letter.fwd .braiding).Leads a₃ a₄)
    (h₄ : (Letter.fwd .fusion).Leads a₄ a₅) (h₅ : (Letter.fwd .braiding).Leads a₀ a₅) :
    θ a₅ a₀ = θ a₅ a₄ * θ a₄ a₃ * θ a₃ a₂ * θ a₂ a₁ * θ a₁ a₀ := by
  obtain ⟨A₀, rfl⟩ := exists_cls a₀
  obtain ⟨A₁, rfl⟩ := exists_cls a₁
  obtain ⟨A₂, rfl⟩ := exists_cls a₂
  obtain ⟨A₃, rfl⟩ := exists_cls a₃
  obtain ⟨A₄, rfl⟩ := exists_cls a₄
  obtain ⟨A₅, rfl⟩ := exists_cls a₅
  have h := hθ.four hS .hexagon (M := A₀)
    (L := [A₁, A₂, A₃, A₄, A₅, A₀])
    ⟨h₀, h₁, h₂, h₃, h₄, h₅.symm, trivial⟩ rfl
  simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at h
  rw [mul_eq_one_iff_inv_eq] at h
  simp only [← h, mul_inv_rev, hθ.inv_eq, mul_assoc]

variable {Φ : ℂ → S} (hΦ : IsParam X 3 Φ)

/-- The class of the marking of `(ab)c` for a framed braid. -/
abbrev leftVertex (b : FramedBraidGroup 3) : StandardMarkingClass X :=
  braidClass hΦ (by norm_num) b (rfl : size leftTree = 3)

/-- The class of the marking of `a(bc)` for a framed braid. -/
abbrev rightVertex (b : FramedBraidGroup 3) : StandardMarkingClass X :=
  braidClass hΦ (by norm_num) b (rfl : size rightTree = 3)

/-- **The square** of the exchange of the blocks with a half twist in the other pair of pants. -/
theorem IsFlat.square_four (hθ : IsFlat θ) (b : FramedBraidGroup 3) :
    θ (rightVertex hΦ b) (leftVertex hΦ (b * (firstGen * lastGen))) *
        θ (leftVertex hΦ (b * (firstGen * lastGen)))
          (leftVertex hΦ (b * (firstGen * lastGen) * firstGen)) =
      θ (rightVertex hΦ b) (rightVertex hΦ (b * lastGen)) *
        θ (rightVertex hΦ (b * lastGen)) (leftVertex hΦ (b * lastGen * (firstGen * lastGen))) := by
  obtain ⟨w, rfl⟩ := framedBraid_surjective 3 b
  have hk : 2 ≤ 3 := by norm_num
  have hL : size leftTree = 3 := rfl
  have hR : size rightTree = 3 := rfl
  have hb := hasBraid_wordHomeo hk w
  have hΨ := hΦ.comp_modelHomeo (isModelHomeo_wordHomeo hk w)
  have m₁ : IsModelHomeo 3 (blockExchange 3 0 2 1) :=
    isModelHomeo_blockExchange (by norm_num) (by norm_num) (by norm_num)
  have m₂ : IsModelHomeo 3 (blockExchange 3 1 1 1) :=
    isModelHomeo_blockExchange (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, hM, sM⟩ := exists_isTreeMarking hΨ hR hk
  obtain ⟨M₁, hM₁, sM₁⟩ := exists_isTreeMarking (hΨ.comp_modelHomeo m₁) hL hk
  obtain ⟨M₂, hM₂, sM₂⟩ := exists_isTreeMarking (hΨ.comp_modelHomeo m₂) hR hk
  obtain ⟨M₃, hM₃, sM₃⟩ := exists_isTreeMarking ((hΨ.comp_modelHomeo m₂).comp_modelHomeo m₁) hL hk
  -- the two ways around the square end in one parametrisation
  have e := blockExchange_mul_left (k := 3) (s := 0) (i := 0) (p := 2) (q := 1) (a := 1) (b := 1)
    le_rfl le_rfl le_rfl le_rfl le_rfl
  rw [zero_add] at e
  have hM₃' : IsTreeMarking X ((Φ ∘ wordHomeo 3 w) ∘
      (blockExchange 3 1 1 1 * blockExchange 3 0 2 1 :)) leftTree M₃ := hM₃
  rw [e] at hM₃'
  have a₁ := isExchange_leftTree.agreeOutside hL hM₁ hM hΨ hk
  have a₂ := isExchange_rightTree_inner.agreeOutside hR hM₂ hM hΨ hk
  have a₃ := isExchange_leftTree.agreeOutside hL hM₃ hM₂ (hΨ.comp_modelHomeo m₂) hk
  have a₄ := isExchange_leftTree_inner.agreeOutside hL hM₃' hM₁ (hΨ.comp_modelHomeo m₁) hk
  have hl : ((0, 1, 1) : ℕ × ℕ × ℕ) ∈ pieces 0 leftTree := isExchange_leftTree_inner.mem
  have hr : ((0, 1, 2) : ℕ × ℕ × ℕ) ∈ pieces 0 rightTree := isExchange_rightTree.mem
  have r₁ := blockExchange_nodeRegion_of_ne (k := 3) isExchange_leftTree.mem hl (by decide)
  have r₂ := blockExchange_nodeRegion_of_ne (k := 3) isExchange_rightTree_inner.mem hr (by decide)
  rw [show exchangeNode (0, 2, 1) (0, 2, 1) = (0, 1, 2) from by decide] at a₁ a₃
  rw [show exchangeNode (1, 1, 1) (1, 1, 1) = (1, 1, 1) from by decide] at a₂
  rw [show exchangeNode (0, 1, 1) (0, 1, 1) = (0, 1, 1) from by decide, image_comp, r₁,
    show exchangeNode (0, 2, 1) (0, 1, 1) = (1, 1, 1) from by decide] at a₄
  rw [image_comp, r₂, show exchangeNode (1, 1, 1) (0, 1, 2) = (0, 1, 2) from by decide] at a₃
  have hd : Disjoint ((Φ ∘ wordHomeo 3 w) '' nodeRegion 3 (0, 1, 2))
      ((Φ ∘ wordHomeo 3 w) '' nodeRegion 3 (1, 1, 1)) := by
    have hsub {x} (hx : x ∈ pieces 0 rightTree) : nodeRegion 3 x ⊆ modelDisc 3 :=
      (nodeRegion_subset_modelRegion hR hx).trans modelRegion_subset_modelDisc
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    exact disjoint_left.1 (disjoint_nodeClosure_nodeRegion hr isExchange_rightTree_inner.mem
      (by decide)) (nodeRegion_subset_nodeClosure hz)
        (hΨ.injOn (hsub isExchange_rightTree_inner.mem hz') (hsub hr hz) e ▸ hz')
  have near {m : MoveKind} {P Q : StandardMarking X} (h : m.Rel P.1 Q.1) :
      BordismPresentation.FlagWalks.Near (Surface.legoGraph X) (cls Q) (cls P) :=
    near_of_leads (l := .bwd m) ⟨Q.1, P.1, rfl, rfl, h⟩
  have b₁ := isExchange_leftTree.isBraidingBy hL hM₁ hM hΨ hk
  have b₂ := isExchange_rightTree_inner.isBraidingBy hR hM₂ hM hΨ hk
  have b₃ := isExchange_leftTree.isBraidingBy hL hM₃ hM₂ (hΨ.comp_modelHomeo m₂) hk
  have b₄ := isExchange_leftTree_inner.isBraidingBy hL hM₃' hM₁ (hΨ.comp_modelHomeo m₁) hk
  have key := hθ.square (M := ⟨M, sM⟩) (M₁ := ⟨M₁, sM₁⟩) (M₁₂ := ⟨M₃, sM₃⟩) (M₂ := ⟨M₂, sM₂⟩) hd
    (agreeOutside_symm a₁) (agreeOutside_symm a₃) (agreeOutside_symm a₂) (agreeOutside_symm a₄)
    (near (m := .braiding) b₁.isBraidingMove) (near (m := .braiding) b₃.isBraidingMove)
    (near (m := .braiding) b₂.isBraidingMove) (near (m := .braiding) b₄.isBraidingMove)
  have c₁ := hb.cls_eq hΦ hk hR (M := ⟨M, sM⟩) hM
  have c₂ := (hb.mul hk hasBraid_two_one).cls_eq hΦ hk hL (M := ⟨M₁, sM₁⟩) hM₁
  have c₃ := (hb.mul hk hasBraid_last).cls_eq hΦ hk hR (M := ⟨M₂, sM₂⟩) hM₂
  have c₄ := ((hb.mul hk hasBraid_last).mul hk hasBraid_two_one).cls_eq hΦ hk hL
    (M := ⟨M₃, sM₃⟩) hM₃
  have c₅ := ((hb.mul hk hasBraid_two_one).mul hk hasBraid_first).cls_eq hΦ hk hL
    (M := ⟨M₃, sM₃⟩) hM₃'
  rw [c₁, c₂, c₃] at key
  rw [c₄] at c₅
  rw [c₄] at key
  rw [leftVertex, leftVertex, leftVertex, ← c₅]
  exact key

/-- The labels along two words with the same value. -/
theorem label_relator {α B : Type*} [Group B] {s : α → B} {l : α → B → Γ} {v w : FreeGroup α}
    {p : B} (e : FreeGroup.lift s (v * w⁻¹) = 1) (h : label s l v p = label s l w p) :
    label s l (v * w⁻¹) p = 1 := by
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  rw [label_mul, label_inv, e, mul_inv_cancel_right, h, mul_inv_cancel]

/-- Fusions and half twists. -/
theorem leads_leftVertex (b : FramedBraidGroup 3) :
    (Letter.fwd .fusion).Leads (leftVertex hΦ b) (rightVertex hΦ b) :=
  leads_of_rotates (hΦ.comp_modelHomeo (isModelHomeo_wordHomeo (by norm_num) _)) (by norm_num) rfl
    rfl (.root _ _ _)

/-- **The first hexagon.** -/
theorem IsFlat.hexagon_left (hθ : IsFlat θ) (hS : IsOfType S 0 4 0)
    (h : ∀ b, θ (leftVertex hΦ b) (rightVertex hΦ b) = 1) (b : FramedBraidGroup 3) :
    θ (rightVertex hΦ b) (leftVertex hΦ (b * (firstGen * lastGen))) =
      θ (leftVertex hΦ b) (leftVertex hΦ (b * firstGen)) *
        θ (rightVertex hΦ (b * firstGen)) (rightVertex hΦ (b * firstGen * lastGen)) := by
  have h' (b) : θ (rightVertex hΦ b) (leftVertex hΦ b) = 1 := by rw [← hθ.inv_eq, h, inv_one]
  have key := hθ.hexagon hS (leads_leftVertex hΦ (b * firstGen * lastGen))
    (isExchange_rightTree_inner.leads hΦ (by norm_num) rfl rfl hasBraid_last (b * firstGen))
    (leads_fusion_symm (leads_leftVertex hΦ _))
    (isExchange_leftTree_inner.leads hΦ (by norm_num) rfl rfl hasBraid_first b)
    (leads_leftVertex hΦ b) (by
      rw [mul_assoc]
      exact isExchange_leftTree.leads hΦ (by norm_num) rfl rfl hasBraid_two_one b)
  rw [← mul_assoc, key, h', h, h', one_mul, mul_one, mul_one]

/-- **The second hexagon.** -/
theorem IsFlat.hexagon_right (hθ : IsFlat θ) (hS : IsOfType S 0 4 0)
    (h : ∀ b, θ (leftVertex hΦ b) (rightVertex hΦ b) = 1) (b : FramedBraidGroup 3) :
    θ (leftVertex hΦ b) (rightVertex hΦ (b * (lastGen * firstGen))) =
      θ (rightVertex hΦ b) (rightVertex hΦ (b * lastGen)) *
        θ (leftVertex hΦ (b * lastGen)) (leftVertex hΦ (b * lastGen * firstGen)) := by
  have h' (b) : θ (rightVertex hΦ b) (leftVertex hΦ b) = 1 := by rw [← hθ.inv_eq, h, inv_one]
  have key := hθ.hexagon hS (leads_fusion_symm (leads_leftVertex hΦ (b * lastGen * firstGen)))
    (isExchange_leftTree_inner.leads hΦ (by norm_num) rfl rfl hasBraid_first (b * lastGen))
    (leads_leftVertex hΦ _)
    (isExchange_rightTree_inner.leads hΦ (by norm_num) rfl rfl hasBraid_last b)
    (leads_fusion_symm (leads_leftVertex hΦ b)) (by
      rw [mul_assoc]
      exact isExchange_rightTree.leads hΦ (by norm_num) rfl rfl hasBraid_one_two b)
  rw [← mul_assoc, key, h, h', h, one_mul, mul_one, mul_one]

/-- Twists of the holes have the same labels on both sides of a fusion. -/
theorem IsFlat.twist_right (hθ : IsFlat θ) (hS : IsOfType S 0 4 0)
    (h : ∀ b, θ (leftVertex hΦ b) (rightVertex hΦ b) = 1) (b : FramedBraidGroup 3) (j : Fin 3) :
    θ (rightVertex hΦ b) (rightVertex hΦ (b * framedGen 3 (.inr j))) =
      θ (leftVertex hΦ b) (leftVertex hΦ (b * framedGen 3 (.inr j))) := by
  have h' (b) : θ (rightVertex hΦ b) (leftVertex hΦ b) = 1 := by rw [← hθ.inv_eq, h, inv_one]
  have key := hθ.twist_comm hS (leads_leftVertex hΦ (b * framedGen 3 (.inr j)))
    (leads_holeTwist hΦ (by norm_num) rfl j b) (leads_leftVertex hΦ b)
    (leads_holeTwist hΦ (by norm_num) rfl j b)
  rwa [h', h', mul_one, one_mul] at key

/-- The labels of the generators of the framed braid group. -/
def braidLabels (θ : StandardMarkingClass X → StandardMarkingClass X → Γ) (a : Fin (3 - 1) ⊕ Fin 3)
    (b : FramedBraidGroup 3) : Γ :=
  if a = .inl (1 : Fin 2) then θ (rightVertex hΦ b) (rightVertex hΦ (b * framedGen 3 a))
  else θ (leftVertex hΦ b) (leftVertex hΦ (b * framedGen 3 a))

omit [FiniteDimensional ℝ E] [Group Γ] in
/-- The labels of the first half twist. -/
theorem braidLabels_first (b : FramedBraidGroup 3) : braidLabels hΦ θ (.inl (0 : Fin 2)) b =
    θ (leftVertex hΦ b) (leftVertex hΦ (b * firstGen)) :=
  if_neg (by simp)

omit [FiniteDimensional ℝ E] [Group Γ] in
/-- The labels of the last half twist. -/
theorem braidLabels_last (b : FramedBraidGroup 3) : braidLabels hΦ θ (.inl (1 : Fin 2)) b =
    θ (rightVertex hΦ b) (rightVertex hΦ (b * lastGen)) :=
  if_pos rfl

omit [FiniteDimensional ℝ E] [Group Γ] in
/-- The labels of the twists of the holes. -/
theorem braidLabels_twist (j : Fin 3) (b : FramedBraidGroup 3) : braidLabels hΦ θ (.inr j) b =
    θ (leftVertex hΦ b) (leftVertex hΦ (b * framedGen 3 (.inr j))) :=
  if_neg (by simp)

/-- **The labels are differences** if those of the fusions are trivial. -/
theorem IsFlat.exists_braidPotential (hθ : IsFlat θ) (hS : IsOfType S 0 4 0)
    (h : ∀ b, θ (leftVertex hΦ b) (rightVertex hΦ b) = 1) :
    ∃ F : FramedBraidGroup 3 → Γ, ∀ a b, F (b * framedGen 3 a) = F b * braidLabels hΦ θ a b := by
  refine Lego.exists_potential (framedBraid_surjective 3)
    (fun w => mem_normalClosure_of_framedBraid_eq_one) (fun r => framedBraid_eq_one_of_mem)
    fun r hr b => ?_
  have hk : 2 ≤ 3 := by norm_num
  have hr1 := framedBraid_eq_one_of_mem hr
  have ht (j b) := leads_holeTwist hΦ hk (rfl : size leftTree = 3) j b
  have ht' (j b) := leads_holeTwist hΦ hk (rfl : size rightTree = 3) j b
  have hmul {a b c d : FreeGroup (Fin (3 - 1) ⊕ Fin 3)}
      (h : framedBraid 3 (a * b * (c * d)⁻¹) = 1) :
      framedBraid 3 a * framedBraid 3 b = framedBraid 3 c * framedBraid 3 d := by
    rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at h
  rcases hr with (⟨r, ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
  · omega
  · obtain rfl : i = (0 : Fin 2) := Fin.ext (show (i : ℕ) = 0 by omega)
    obtain rfl : j = (1 : Fin 2) := Fin.ext (show (j : ℕ) = 1 by omega)
    rw [map_mul, map_inv] at hr1 ⊢
    refine label_relator hr1 ?_
    simp only [map_mul, FreeGroup.map.of, label_mul, label_of, FreeGroup.lift_apply_of,
      braidLabels_first, braidLabels_last]
    have h1 := hθ.hexagon_left hΦ hS h
    rw [← h1, hθ.square_four hΦ b, h1, mul_assoc, mul_assoc]
    exact (mul_assoc _ _ _).symm
  · refine label_relator hr1 ?_
    simp only [label_mul, label_of, FreeGroup.lift_apply_of, braidLabels_twist]
    have e := hmul hr1
    simp only [framedBraid, FreeGroup.lift_apply_of] at e
    have e' : b * framedGen 3 (.inr j) * framedGen 3 (.inr i) =
        b * framedGen 3 (.inr i) * framedGen 3 (.inr j) := by rw [mul_assoc, ← e, mul_assoc]
    rw [e']
    exact hθ.twist_comm hS (m := .twist) (ht j _) (ht i b) (ht j b) (e' ▸ ht i _)
  · refine label_relator hr1 ?_
    simp only [label_mul, label_of, FreeGroup.lift_apply_of, braidLabels_twist]
    have e := hmul hr1
    simp only [framedBraid, FreeGroup.lift_apply_of] at e
    set j' := Braid.BraidGroup.adjSwap 3 i j
    have e' : b * framedGen 3 (.inr j') * framedGen 3 (.inl i) =
        b * framedGen 3 (.inl i) * framedGen 3 (.inr j) := by rw [mul_assoc, ← e, mul_assoc]
    clear_value j'
    rw [← e']
    obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    · have hs (b) := isExchange_leftTree_inner.leads hΦ hk rfl rfl hasBraid_first b
      have key := hθ.twist_comm hS (m := .braiding) (hs (b * framedGen 3 (.inr j'))) (ht j' b)
        (hs b) (e' ▸ ht j (b * firstGen))
      rw [braidLabels_first, braidLabels_first]
      exact key.symm
    · have hs (b) := isExchange_rightTree_inner.leads hΦ hk rfl rfl hasBraid_last b
      have key := hθ.twist_comm hS (m := .braiding) (hs (b * framedGen 3 (.inr j'))) (ht' j' b)
        (hs b) (e' ▸ ht' j (b * lastGen))
      have h1 := hθ.twist_right hΦ hS h (b * lastGen) j
      rw [← e'] at h1
      rw [braidLabels_last, braidLabels_last, ← hθ.twist_right hΦ hS h b j']
      exact (congrArg _ h1.symm).trans key.symm

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A function with the labels as differences after a change of the labels by another function. -/
theorem isDifference_of_gauge {F f : StandardMarkingClass X → Γ} {x y : StandardMarkingClass X}
    (h : IsDifference (fun x y => F x * θ x y * (F y)⁻¹) f x y) :
    IsDifference θ (fun x => f x * F x) x y := by
  have h' : θ x y = (F x)⁻¹ * ((f x)⁻¹ * f y) * F y := by
    rw [← show _ = (f x)⁻¹ * f y from h]
    group
  rw [IsDifference, h']
  group

end Relations

/-! ### The function -/

section Function

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {X : ESurface (𝓡∂ 2) S} {Φ : ℂ → S} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} (hΦ : IsParam X 3 Φ)

/-- **The function.** -/
theorem IsFlat.exists_function_four (hθ : IsFlat θ) (hS : IsOfType S 0 4 0) :
    ∃ f : StandardMarkingClass X → Γ, ∀ b,
      IsDifference θ f (leftVertex hΦ b) (rightVertex hΦ b) ∧
      IsDifference θ f (leftVertex hΦ (b * firstGen)) (leftVertex hΦ b) ∧
      IsDifference θ f (rightVertex hΦ (b * lastGen)) (rightVertex hΦ b) ∧
      IsDifference θ f (leftVertex hΦ (b * (firstGen * lastGen))) (rightVertex hΦ b) ∧
      IsDifference θ f (rightVertex hΦ (b * (lastGen * firstGen))) (leftVertex hΦ b) ∧
      ∀ j, IsDifference θ f (leftVertex hΦ (b * framedGen 3 (.inr j))) (leftVertex hΦ b) ∧
        IsDifference θ f (rightVertex hΦ (b * framedGen 3 (.inr j))) (rightVertex hΦ b) := by
  have hk : 2 ≤ 3 := by norm_num
  obtain ⟨β, hβ⟩ := exists_classFun hΦ hk fun b _ => b
  have hβ' {t : Bracketing Unit} (ht : size t = 3) (b) : β (braidClass hΦ hk b ht) = b :=
    (hβ _ ht).trans (Function.surjInv_eq (framedBraid_surjective 3) b)
  have hl (b) : β (leftVertex hΦ b) = b := hβ' rfl b
  have hr (b) : β (rightVertex hΦ b) = b := hβ' rfl b
  let G (x : StandardMarkingClass X) : Γ := θ (leftVertex hΦ (β x)) x
  have hG := hθ.gauge G
  have h1 (b) : (fun x y => G x * θ x y * (G y)⁻¹) (leftVertex hΦ b) (rightVertex hΦ b) = 1 := by
    simp only [G, hl, hr, hθ.self, one_mul, mul_inv_cancel]
  obtain ⟨F, hF⟩ := hG.exists_braidPotential hΦ hS h1
  refine ⟨fun x => F (β x) * G x, fun b => ?_⟩
  have key {x y : StandardMarkingClass X}
      (h : IsDifference (fun x y => G x * θ x y * (G y)⁻¹) (F ∘ β) y x) :
      IsDifference θ (fun x => F (β x) * G x) x y :=
    isDifference_of_gauge (hG.isDifference_symm h)
  have hF' (a b) : braidLabels hΦ (fun x y => G x * θ x y * (G y)⁻¹) a b =
      (F b)⁻¹ * F (b * framedGen 3 a) := by rw [hF, inv_mul_cancel_left]
  have h₀ (b) := (braidLabels_first hΦ b).symm.trans (hF' (.inl (0 : Fin 2)) b)
  have h₁ (b) := (braidLabels_last hΦ b).symm.trans (hF' (.inl (1 : Fin 2)) b)
  have ht (j b) := (braidLabels_twist hΦ j b).symm.trans (hF' (.inr j) b)
  refine ⟨?_, key ?_, key ?_, key ?_, key ?_, fun j => ⟨key ?_, key ?_⟩⟩
  · simp only [IsDifference, G, hl, hr, hθ.self, mul_one, inv_mul_cancel_left]
  · exact (h₀ b).trans (by simp only [Function.comp_apply, hl])
  · exact (h₁ b).trans (by simp only [Function.comp_apply, hr])
  · refine (hG.hexagon_left hΦ hS h1 b).trans ?_
    rw [h₀, h₁, mul_assoc, mul_inv_cancel_left]
    simp only [Function.comp_apply, hl, hr, mul_assoc]
  · refine (hG.hexagon_right hΦ hS h1 b).trans ?_
    rw [h₀, h₁, mul_assoc, mul_inv_cancel_left]
    simp only [Function.comp_apply, hl, hr, mul_assoc]
  · exact (ht j b).trans (by simp only [Function.comp_apply, hl])
  · exact (hG.twist_right hΦ hS h1 b j).trans
      ((ht j b).trans (by simp only [Function.comp_apply, hr]))

/-- Rotations of three letters. -/
theorem eq_of_rotates_three {t t' : Bracketing Unit} (ht : size t = 3) (h : t.Rotates t') :
    t = leftTree ∧ t' = rightTree := by
  rcases eq_leftTree_or_eq_rightTree ht with rfl | rfl
  · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨rfl, rfl⟩
    · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · cases h
  · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · rcases h with _ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- **Labels of a sphere with four holes.**  Flat labels are the differences of a function along the
braiding moves which keep the outer circle of a node, the twists of the holes and the rotations. -/
theorem IsFlat.exists_isNodePotential_four (hθ : IsFlat θ) (hS : IsOfType S 0 4 0)
    (hΦ : IsParam X 3 Φ) : ∃ f : StandardMarkingClass X → Γ, IsNodePotential 3 Φ θ f ∧
      ∀ g, IsModelHomeo 3 g → ∀ t t', size t = 3 → t.Rotates t' → ∀ M N : StandardMarking X,
        IsTreeMarking X (Φ ∘ g) t M.1 → IsTreeMarking X (Φ ∘ g) t' N.1 →
          IsDifference θ f (cls M) (cls N) := by
  have hk : 2 ≤ 3 := by norm_num
  have hL : size leftTree = 3 := rfl
  have hR : size rightTree = 3 := rfl
  obtain ⟨f, hf⟩ := hθ.exists_function_four hΦ hS
  have hc {t : Bracketing Unit} (ht : size t = 3) {g : ℂ ≃ₜ ℂ} {b : FramedBraidGroup 3}
      {N : StandardMarking X} (hg : HasBraid 3 g b) (hN : IsTreeMarking X (Φ ∘ g) t N.1) :
      cls N = braidClass hΦ hk b ht := hg.cls_eq hΦ hk ht hN
  refine ⟨f, ⟨fun g hg t ht x hx M N hN hb => ?_, fun i hi τ hτ M => ?_⟩,
    fun g hg t t' ht h M N hM hN => ?_⟩
  · obtain ⟨b, hgb⟩ := exists_hasBraid hk hg
    obtain ⟨t', h⟩ := exists_isExchange hx
    have hM := h.isTreeMarking (hΦ.comp_modelHomeo hg) hk ht hN hb
    have ht' := eq_leftTree_or_eq_rightTree (h.size_eq.trans ht)
    have hx' := (h.mem_iff (exchangeNode x x)).2 ⟨x, hx, rfl⟩
    rcases eq_leftTree_or_eq_rightTree ht with rfl | rfl
    · rw [pieces_leftTree, List.mem_cons, List.mem_singleton] at hx
      rcases hx with rfl | rfl
      · obtain rfl := ht'.resolve_left (by rintro rfl; revert hx'; decide)
        rw [hc hL hgb hN, hc hR (hgb.mul hk hasBraid_one_two) hM]
        exact (hf b).2.2.2.2.1
      · obtain rfl := ht'.resolve_right (by rintro rfl; revert hx'; decide)
        rw [hc hL hgb hN, hc hL (hgb.mul hk hasBraid_first) hM]
        exact (hf b).2.1
    · rw [pieces_rightTree, List.mem_cons, List.mem_singleton] at hx
      rcases hx with rfl | rfl
      · obtain rfl := ht'.resolve_right (by rintro rfl; revert hx'; decide)
        rw [hc hR hgb hN, hc hL (hgb.mul hk hasBraid_two_one) hM]
        exact (hf b).2.2.2.1
      · obtain rfl := ht'.resolve_left (by rintro rfl; revert hx'; decide)
        rw [hc hR hgb hN, hc hR (hgb.mul hk hasBraid_last) hM]
        exact (hf b).2.2.1
  · obtain ⟨g, t, hg, ht, hM⟩ := exists_isTreeMarking_comp hΦ hk M.2
    obtain ⟨j, hj, hgj⟩ := exists_image_holeCircle hg.inv hi
    obtain ⟨τ', hτ', c, hcd, htw⟩ := exists_isLeftDehnTwist_collar (hΦ.comp_modelHomeo hg) hk hj
    rw [← hgj, image_comp, ← image_comp g, show g ∘ (g⁻¹ : ℂ ≃ₜ ℂ) = id from g.self_comp_symm,
      image_id] at hcd
    have e : cls (imageStd τ M) = cls (imageStd τ' M) := Subtype.ext <| hτ.toClass_eq hS
      (.inr ⟨hΦ.isBoundaryCircle hk (holeCircle_mem_modelCircles hi), c, hcd, htw⟩) M.1
    have hg' := hg.mul (isModelHomeo_holeTwist hk hj).inv
    obtain ⟨b, hb⟩ := exists_hasBraid hk hg'
    have hb' := hb.mul hk (hasBraid_holeTwist hk ⟨j, hj⟩)
    rw [inv_mul_cancel_right] at hb'
    have hN := isTreeMarking_treeStd (hΦ.comp_modelHomeo hg') hk ht
    rw [eq_imageMarking τ' (isImage_of_eqOn ht hτ' hM hN)] at hN
    rw [e, hc ht hb' hM, hc ht (N := imageStd τ' M) hb hN]
    rcases eq_leftTree_or_eq_rightTree ht with rfl | rfl
    exacts [((hf b).2.2.2.2.2 _).1, ((hf b).2.2.2.2.2 _).2]
  · obtain ⟨rfl, rfl⟩ := eq_of_rotates_three ht h
    obtain ⟨b, hgb⟩ := exists_hasBraid hk hg
    rw [hc hL hgb hM, hc hR hgb hN]
    exact (hf b).1

end Function

end AdditionalLemmas.Lego
