/-
Formal maps of steps commute with the twists of corresponding labellings.
-/
import Canon.Bridge.Proofs.BarNatan.TwistHomogeneous
import Canon.Bridge.Proofs.BarNatan.TwistTriangle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepHomotopy

/-!
# The formal maps of steps commute with the twists

Two labellings of the pieces that a step carries into one another twist the brackets at its two
ends by maps that the formal map of the step intertwines, up to homotopy and sign: where the
change is not labelled the entries commute, and the twist by all pieces commutes with every
homogeneous map.

## Main results

* `Canon.LinkHomology.MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace MovieStep.Compat

variable {D D' : LinkDiagram}

/-- Constant colourings agree across every step. -/
theorem const (s : MovieStep D D') (b : Bool) : s.Compat (fun _ => b) fun _ => b := by
  cases s with
  | relabel M => exact fun _ => rfl
  | move m =>
    cases m with
    | one M => exact fun _ => rfl
    | two M => exact ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
    | three M => exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
    | mirrorThree M => exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | unmove m =>
    cases m with
    | one M => exact fun _ => rfl
    | two M => exact ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
    | three M => exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
    | mirrorThree M => exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | birth => exact fun _ => rfl
  | death => exact fun _ => rfl
  | saddle b => exact ⟨fun _ => rfl, rfl, rfl⟩

variable {c e : MarkedPoint D.toUnorientedDiagram → Bool}
  {c' e' : MarkedPoint D'.toUnorientedDiagram → Bool}

/-- Where two pairs of colourings agree across a move their differences do. -/
theorem _root_.Canon.LinkHomology.ReidemeisterMove.Compat.xor {m : ReidemeisterMove D D'}
    (h : m.Compat c c') (h' : m.Compat e e') :
    m.Compat (fun p => c p ^^ e p) fun p => c' p ^^ e' p := by
  cases m with
  | one M => exact fun p => congrArg₂ _ (h p) (h' p)
  | two M =>
    exact ⟨fun x => congrArg₂ _ (h.1 x) (h'.1 x),
      fun k q hq hn => congrArg₂ _ (h.2 k q hq hn) (h'.2 k q hq hn)⟩
  | three M =>
    exact ⟨fun x hx hx' => congrArg₂ _ (h.1 x hx hx') (h'.1 x hx hx'),
      fun k => congrArg₂ _ (h.2 k) (h'.2 k)⟩
  | mirrorThree M =>
    exact ⟨fun x hx hx' => congrArg₂ _ (h.1 x hx hx') (h'.1 x hx hx'),
      fun k => congrArg₂ _ (h.2 k) (h'.2 k)⟩

/-- Where two pairs of colourings agree across a step their differences do. -/
theorem xor {s : MovieStep D D'} (h : s.Compat c c') (h' : s.Compat e e') :
    s.Compat (fun p => c p ^^ e p) fun p => c' p ^^ e' p := by
  cases s with
  | relabel M => exact fun p => congrArg₂ _ (h p) (h' p)
  | move m => exact ReidemeisterMove.Compat.xor h h'
  | unmove m => exact ReidemeisterMove.Compat.xor h h'
  | birth => exact fun p => congrArg₂ _ (h p) (h' p)
  | death => exact fun p => congrArg₂ _ (h p) (h' p)
  | saddle b => exact ⟨fun p => congrArg₂ _ (h.1 p) (h'.1 p), congrArg₂ _ h.2.1 h'.2.1,
      congrArg₂ _ h.2.2 h'.2.2⟩

end MovieStep.Compat

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {δ : MarkedPoint D.toUnorientedDiagram → Bool}
  {δ' : MarkedPoint D'.toUnorientedDiagram → Bool}

/-- The label of the loop, bigon or triangle of a move. -/
def ReidemeisterMove.regionLabel (m : ReidemeisterMove D D')
    (δ : MarkedPoint D.toUnorientedDiagram → Bool)
    (δ' : MarkedPoint D'.toUnorientedDiagram → Bool) : Bool :=
  match m with
  | .one M => δ' (.inl (M.crossing, 0))
  | .two M => δ' (.inl (M.crossingA, 0))
  | .three M => δ (.inl (M.crossingA, 0))
  | .mirrorThree M => δ (mirrorPoint D (.inl (M.crossingA, 0)))

/-- A sign does not show up to sign. -/
theorem toKobUpToSign_map_units_smul (σ : ℤˣ)
    (f : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') :
    (toKobUpToSign ℤ).map ((σ : ℤ) • f) = (toKobUpToSign ℤ).map f := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · exact toKobUpToSign_map_eq (.inr ⟨Homotopy.ofEq (by simp)⟩)

/-- The sign by which cylinders commute is a unit. -/
theorem matchSign_mul_self : matchSign hD hD' δ δ' * matchSign hD hD' δ δ' = 1 := by
  simp only [matchSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The twist at a state is its own inverse. -/
theorem twistEntry_comp_self (B : Finset (Fin D.numCrossings)) :
    twistEntry hD δ B ≫ twistEntry hD δ B = 𝟙 _ := by
  simp only [twistEntry, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    _root_.BarNatan.flipCircles_comp, symmDiff_self, twistSign, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul]
  exact _root_.BarNatan.flipCircles_empty _

/-- The entries of a multiple of a map. -/
theorem chainEntry_zsmul (σ : ℤ)
    (f : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') (r : ℤ)
    (B : (ofLinkDiagram D).Layer r) (B' : (ofLinkDiagram D').Layer r) :
    chainEntry ℤ hD hD' (σ • f) r B B' = σ • chainEntry ℤ hD hD' f r B B' :=
  rfl

section Sums

variable {E : LinkDiagram} {hE : (ofLinkDiagram E).IsPlanar}
  {ε : MarkedPoint E.toUnorientedDiagram → Bool} {ι : Type*} [Fintype ι]
  {A : ι → Finset (Fin E.numCrossings)} {B : Finset (Fin D.numCrossings)}
  {C : Finset (Fin D'.numCrossings)} {σ τ : ℤ}

/-- An equation of entries that start with commuting ones holds for the entries twisted on both
sides. -/
theorem sum_comp_twisted {l : ∀ i, StateHom ℤ hD hE B (A i)}
    {e : ∀ i, StateHom ℤ hE hD' (A i) C} {x : StateHom ℤ hD hD' B C}
    (hl : ∀ i, CommutesWithTwist hD hE σ δ ε (l i))
    (hx : CommutesWithTwist hD hD' τ δ δ' x) (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (h : ∑ i, l i ≫ e i = x) :
    ∑ i, l i ≫ ((σ * τ) • (twistEntry hE ε (A i) ≫ e i ≫ twistEntry hD' δ' C)) = x := by
  have h₁ : ∀ i, l i ≫ ((σ * τ) • (twistEntry hE ε (A i) ≫ e i ≫ twistEntry hD' δ' C)) =
      τ • (twistEntry hD δ B ≫ ((l i ≫ e i) ≫ twistEntry hD' δ' C)) := fun i => by
    rw [Preadditive.comp_zsmul, ← Category.assoc, hl i, Preadditive.zsmul_comp, smul_smul,
      mul_comm σ τ, mul_assoc, hσ, mul_one]
    simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun i _ => h₁ i, ← Finset.smul_sum, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, h, hx, Preadditive.comp_zsmul, smul_smul, hτ, one_smul,
    ← Category.assoc, twistEntry_comp_self, Category.id_comp]

/-- An equation of entries that end with commuting ones holds for the entries twisted on both
sides. -/
theorem sum_twisted_comp {e : ∀ i, StateHom ℤ hD hE B (A i)}
    {l : ∀ i, StateHom ℤ hE hD' (A i) C} {x : StateHom ℤ hD hD' B C}
    (hl : ∀ i, CommutesWithTwist hE hD' σ ε δ' (l i))
    (hx : CommutesWithTwist hD hD' τ δ δ' x) (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (h : ∑ i, e i ≫ l i = x) :
    ∑ i, ((σ * τ) • (twistEntry hD δ B ≫ e i ≫ twistEntry hE ε (A i))) ≫ l i = x := by
  have h₀ : ∀ i, twistEntry hE ε (A i) ≫ l i = σ • (l i ≫ twistEntry hD' δ' C) := fun i => by
    rw [hl i, smul_smul, hσ, one_smul]
  have h₁ : ∀ i, ((σ * τ) • (twistEntry hD δ B ≫ e i ≫ twistEntry hE ε (A i))) ≫ l i =
      τ • (twistEntry hD δ B ≫ ((e i ≫ l i) ≫ twistEntry hD' δ' C)) := fun i => by
    simp only [Preadditive.zsmul_comp, Category.assoc, h₀ i, Preadditive.comp_zsmul, smul_smul]
    rw [mul_comm σ τ, mul_assoc, hσ, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h₁ i, ← Finset.smul_sum, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, h, hx, Preadditive.comp_zsmul, smul_smul, hτ, one_smul,
    ← Category.assoc, twistEntry_comp_self, Category.id_comp]

end Sums

variable {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
  (hδ : D.IsPieceLabelling δ) (hδ' : D'.IsPieceLabelling δ')

/-- A map with entries that commute with the twists commutes with them up to sign. -/
theorem toKobUpToSign_map_comp_twistHom_of_entries
    (h : ∀ r B B', CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ'
      (chainEntry ℤ hD hD' φ r B B')) :
    (toKobUpToSign ℤ).map (φ ≫ twistHom hD' δ' hδ') =
      (toKobUpToSign ℤ).map (twistHom hD δ hδ ≫ φ) := by
  rw [comp_twistHom_of_entries hD hD' hδ hδ' φ _ h, matchSign, toKobUpToSign_map_units_smul]

/-- A map to which the twisted map is homotopic up to sign commutes with the twists up to sign. -/
theorem toKobUpToSign_map_comp_twistHom_of_homotopy (σ : ℤˣ)
    (h : Nonempty (Homotopy φ ((σ : ℤ) • (twistHom hD δ hδ ≫ φ ≫ twistHom hD' δ' hδ')))) :
    (toKobUpToSign ℤ).map (φ ≫ twistHom hD' δ' hδ') =
      (toKobUpToSign ℤ).map (twistHom hD δ hδ ≫ φ) := by
  have h' := (toKobUpToSign_map_eq (.inl h)).trans (toKobUpToSign_map_units_smul σ _)
  have hz : D'.IsPieceLabelling fun p => δ' p ^^ δ' p := by
    simp only [Bool.xor_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  rw [Functor.map_comp, h', ← Functor.map_comp, Category.assoc, Category.assoc,
    twistHom_comp hD' hδ' hδ' hz]
  simp only [Bool.xor_self, twistHom_false, Category.comp_id]

/-- The twisted entries of a map. -/
theorem chainEntry_twisted (σ : ℤ) (r : ℤ) (B : (ofLinkDiagram D).Layer r)
    (B' : (ofLinkDiagram D').Layer r) :
    chainEntry ℤ hD hD' (σ • (twistHom hD δ hδ ≫ φ ≫ twistHom hD' δ' hδ')) r B B' =
      σ • (twistEntry hD δ (layerState B) ≫
        chainEntry ℤ hD hD' φ r B B' ≫ twistEntry hD' δ' (layerState B')) := by
  rw [chainEntry_zsmul, chainEntry_twistHom_comp, chainEntry_comp_twistHom]

/-- The sign of a match as a unit. -/
theorem exists_units_eq_matchSign : ∃ σ : ℤˣ, (σ : ℤ) = matchSign hD hD' δ δ' := ⟨_, rfl⟩

/-- The twisted map of a move with an unlabelled region commutes with the twists. -/
theorem ReidemeisterMove.IsFormalMoveMap.toKobUpToSign_map_comp_twistHom
    {m : ReidemeisterMove D D'} (hφ : m.IsFormalMoveMap ℤ hD hD' φ) (hc : m.Compat δ δ')
    (h₀ : m.regionLabel δ δ' = false) :
    (toKobUpToSign ℤ).map (φ ≫ twistHom hD' δ' hδ') =
      (toKobUpToSign ℤ).map (twistHom hD δ hδ ≫ φ) := by
  obtain ⟨σ, hσ⟩ := exists_units_eq_matchSign (hD := hD) (hD' := hD') (δ := δ) (δ' := δ')
  cases m with
  | one M =>
    exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
      (hφ r B B').symm ▸ commutesWithTwist_kinkFormalEntry hD hD' hδ hδ' M hc h₀ _ _
  | two M =>
    exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
      (hφ r B B').symm ▸ commutesWithTwist_bigonFormalEntry hD hD' hδ hδ' M hc h₀ _ _
  | three M =>
    refine toKobUpToSign_map_comp_twistHom_of_homotopy hδ hδ' σ
      (MovieStep.IsFormalStepMap.nonempty_homotopy (s := .move (.three M)) hφ
        fun r B B' hB => ?_)
    simp only [chainEntry_twisted]
    rw [← one_mul (σ : ℤ), hσ]
    exact sum_comp_twisted (fun A => commutesWithTwist_leftLink M hδ h₀ hD _ _)
      (commutesWithTwist_rightLink M hδ hδ' hc h₀ hD hD' _ _) (one_mul 1) matchSign_mul_self
      (hφ r B B' hB)
  | mirrorThree M =>
    obtain ⟨τ, hτ⟩ := exists_units_eq_matchSign (hD := hD') (hD' := hD) (δ := δ') (δ' := δ)
    refine toKobUpToSign_map_comp_twistHom_of_homotopy hδ hδ' τ
      (MovieStep.IsFormalStepMap.nonempty_homotopy (s := .move (.mirrorThree M)) hφ
        fun r B J hJ => ?_)
    simp only [chainEntry_twisted]
    rw [← mul_one (τ : ℤ), hτ]
    exact sum_twisted_comp (fun A => commutesWithTwist_mirrorRightLink hD hD' M hδ hδ' hc h₀ _ _)
      (commutesWithTwist_mirrorLeftLink hD M hδ h₀ _ _) matchSign_mul_self (one_mul 1)
      (hφ r B J hJ)

/-- The twisted map of the inverse of a move with an unlabelled region commutes with the twists. -/
theorem ReidemeisterMove.IsFormalInverseMoveMap.toKobUpToSign_map_comp_twistHom
    {m : ReidemeisterMove D' D} (hφ : m.IsFormalInverseMoveMap ℤ hD' hD φ) (hc : m.Compat δ' δ)
    (h₀ : m.regionLabel δ' δ = false) :
    (toKobUpToSign ℤ).map (φ ≫ twistHom hD' δ' hδ') =
      (toKobUpToSign ℤ).map (twistHom hD δ hδ ≫ φ) := by
  obtain ⟨σ, hσ⟩ := exists_units_eq_matchSign (hD := hD') (hD' := hD) (δ := δ') (δ' := δ)
  cases m with
  | one M =>
    exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
      (hφ r B B').symm ▸ commutesWithTwist_kinkRetractEntry hD' hD hδ' hδ M hc h₀ _ _
  | two M =>
    exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
      (hφ r B B').symm ▸ commutesWithTwist_bigonRetractEntry hD' hD hδ' hδ M hc h₀ _ _
  | three M =>
    refine toKobUpToSign_map_comp_twistHom_of_homotopy hδ hδ' σ
      (MovieStep.IsFormalStepMap.nonempty_homotopy (s := .unmove (.three M)) hφ
        fun r B B₁ hB => ?_)
    simp only [chainEntry_twisted]
    rw [← mul_one (σ : ℤ), hσ]
    exact sum_comp_twisted (fun A => commutesWithTwist_rightLink M hδ' hδ hc h₀ hD' hD _ _)
      (commutesWithTwist_leftLink M hδ' h₀ hD' _ _) matchSign_mul_self (one_mul 1)
      (hφ r B B₁ hB)
  | mirrorThree M =>
    obtain ⟨τ, hτ⟩ := exists_units_eq_matchSign (hD := hD) (hD' := hD') (δ := δ) (δ' := δ')
    refine toKobUpToSign_map_comp_twistHom_of_homotopy hδ hδ' τ
      (MovieStep.IsFormalStepMap.nonempty_homotopy (s := .unmove (.mirrorThree M)) hφ
        fun r B J hJ => ?_)
    simp only [chainEntry_twisted]
    rw [← one_mul (τ : ℤ), hτ]
    exact sum_twisted_comp (fun A => commutesWithTwist_mirrorLeftLink hD' M hδ' h₀ _ _)
      (commutesWithTwist_mirrorRightLink hD' hD M hδ' hδ hc h₀ _ _) (one_mul 1) matchSign_mul_self
      (hφ r B J hJ)

/-- A formal map commutes with the twists if it commutes with those by the complements. -/
theorem MovieStep.IsFormalStepMap.of_complement {s : MovieStep D D'}
    (hφ : s.IsFormalStepMap ℤ hD hD' φ) (hn : D.IsPieceLabelling fun p => !δ p)
    (hn' : D'.IsPieceLabelling fun p => !δ' p)
    (h : (toKobUpToSign ℤ).map (φ ≫ twistHom hD' _ hn') =
      (toKobUpToSign ℤ).map (twistHom hD _ hn ≫ φ)) :
    (toKobUpToSign ℤ).map (φ ≫ twistHom hD' δ' hδ') =
      (toKobUpToSign ℤ).map (twistHom hD δ hδ ≫ φ) := by
  obtain ⟨φ₀, h₀, hd⟩ := s.exists_isFormalStepMap_isHomogeneousMap ℤ hD hD'
  obtain ⟨σ, hσ⟩ := comp_twistHom_true hD hD' φ₀ hd
  have hall : (toKobUpToSign ℤ).map φ ≫
        (toKobUpToSign ℤ).map (twistHom hD' _ (isPieceLabelling_true D')) =
      (toKobUpToSign ℤ).map (twistHom hD _ (isPieceLabelling_true D)) ≫
        (toKobUpToSign ℤ).map φ := by
    rw [toKobUpToSign_map_eq (.inl (hφ.nonempty_homotopy h₀)), ← Functor.map_comp,
      ← Functor.map_comp, hσ, toKobUpToSign_map_units_smul]
  have e : ∀ {E : LinkDiagram} (hE : (ofLinkDiagram E).IsPlanar)
      (η : MarkedPoint E.toUnorientedDiagram → Bool) (hη : E.IsPieceLabelling η)
      (hη' : E.IsPieceLabelling fun p => !η p),
      twistHom hE η hη = twistHom hE _ (isPieceLabelling_true E) ≫ twistHom hE _ hη' := by
    intro E hE η hη hη'
    have hx : E.IsPieceLabelling fun p => true ^^ !η p := by
      simp only [Bool.true_xor, Bool.not_not]; exact hη
    rw [twistHom_comp hE (isPieceLabelling_true E) hη' hx]
    simp only [Bool.true_xor, Bool.not_not]
  rw [e hD δ hδ hn, e hD' δ' hδ' hn']
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  rw [← Category.assoc, hall, Category.assoc, h]

/-- **Twists are natural**: the formal map of a step commutes up to homotopy and sign with the
twists by labellings that the step carries into one another. -/
theorem MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom {s : MovieStep D D'}
    (hφ : s.IsFormalStepMap ℤ hD hD' φ) (hc : s.Compat δ δ') :
    (toKobUpToSign ℤ).map (φ ≫ twistHom hD' δ' hδ') =
      (toKobUpToSign ℤ).map (twistHom hD δ hδ ≫ φ) := by
  have hn : D.IsPieceLabelling fun p => !δ p :=
    ⟨fun x => congrArg (!·) (hδ.edge x), fun x => congrArg (!·) (hδ.turn x)⟩
  have hn' : D'.IsPieceLabelling fun p => !δ' p :=
    ⟨fun x => congrArg (!·) (hδ'.edge x), fun x => congrArg (!·) (hδ'.turn x)⟩
  have hcn : s.Compat (fun p => !δ p) fun p => !δ' p := by
    simpa only [Bool.xor_true] using hc.xor (MovieStep.Compat.const s true)
  cases s with
  | relabel M =>
    exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
      (hφ r B B').symm ▸ commutesWithTwist_relabelEntry hD hD' M hδ hδ' hc _ _
  | move m =>
    by_cases h₀ : m.regionLabel δ δ' = false
    · exact ReidemeisterMove.IsFormalMoveMap.toKobUpToSign_map_comp_twistHom hδ hδ' hφ hc h₀
    · refine hφ.of_complement hδ hδ' hn hn'
        (ReidemeisterMove.IsFormalMoveMap.toKobUpToSign_map_comp_twistHom hn hn' hφ hcn ?_)
      cases m <;> simpa [ReidemeisterMove.regionLabel] using h₀
  | unmove m =>
    by_cases h₀ : m.regionLabel δ' δ = false
    · exact ReidemeisterMove.IsFormalInverseMoveMap.toKobUpToSign_map_comp_twistHom hδ hδ' hφ hc h₀
    · refine hφ.of_complement hδ hδ' hn hn'
        (ReidemeisterMove.IsFormalInverseMoveMap.toKobUpToSign_map_comp_twistHom hn hn' hφ hcn ?_)
      cases m <;> simpa [ReidemeisterMove.regionLabel] using h₀
  | birth =>
    by_cases h₀ : δ' (.inr (Fin.last D.numFreeCircles)) = false
    · exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
        (hφ r B B').symm ▸ commutesWithTwist_birthEntry hD hD' hδ hδ' hc h₀ _ _
    · refine hφ.of_complement hδ hδ' hn hn'
        (toKobUpToSign_map_comp_twistHom_of_entries hn hn' fun r B B' =>
          (hφ r B B').symm ▸ commutesWithTwist_birthEntry hD hD' hn hn' hcn ?_ _ _)
      simpa using h₀
  | death =>
    by_cases h₀ : δ (.inr (Fin.last _)) = false
    · exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
        (hφ r B B').symm ▸ commutesWithTwist_deathEntry hD' hD hδ' hδ hc h₀ _ _
    · refine hφ.of_complement hδ hδ' hn hn'
        (toKobUpToSign_map_comp_twistHom_of_entries hn hn' fun r B B' =>
          (hφ r B B').symm ▸ commutesWithTwist_deathEntry hD' hD hn' hn hcn ?_ _ _)
      simpa using h₀
  | saddle _ b =>
    by_cases h₀ : δ b.ends.1 = false
    · exact toKobUpToSign_map_comp_twistHom_of_entries hδ hδ' fun r B B' =>
        (hφ r B B').symm ▸
          commutesWithTwist_saddleEntry hD hD' hδ hδ' hc.1 hc.2.1 hc.2.2 h₀ _ _
    · refine hφ.of_complement hδ hδ' hn hn'
        (toKobUpToSign_map_comp_twistHom_of_entries hn hn' fun r B B' =>
          (hφ r B B').symm ▸
            commutesWithTwist_saddleEntry hD hD' hn hn' hcn.1 hcn.2.1 hcn.2.2 ?_ _ _)
      simpa using h₀

end Canon.LinkHomology

end
