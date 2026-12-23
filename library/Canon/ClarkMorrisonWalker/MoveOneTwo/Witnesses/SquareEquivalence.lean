/-
A square of two states at the middle height, cancelled onto one state.
-/
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.CurlRemoval

/-!
# A square onto one state

If a diagram has four states, a square of heights `-1`, `0`, `0` and `1`, and another has one state
of height zero, maps between the states with the equations of a Gauss elimination make the two
complexes homotopy equivalent.

## Main results

* `ClarkMorrisonWalker.exists_homotopyEquiv_of_square`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum BarNatan Diagram.PD
open CurlRemoval (single single_self single_of_not)

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
  {x₀ : Fin X.numCrossings → Bool} {lo₀ md₀ fo₀ hi₀ : Fin Y.numCrossings → Bool}

set_option maxHeartbeats 800000 in
-- The entries of the two complexes and of the homotopy are found by unfolding matrices.
/-- **A square cancelled onto one state**: the entries `I` and `J` into the middle height are the
inverse of a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_square (hx₀ : ∀ t, t = x₀)
    (hX₀ : ∀ t, X.toCode.1.stateHeight X.toCode.2 t = 0)
    (hY : ∀ t, t = lo₀ ∨ t = md₀ ∨ t = fo₀ ∨ t = hi₀)
    (hY_lo : Y.toCode.1.stateHeight Y.toCode.2 lo₀ = -1)
    (hY_md : Y.toCode.1.stateHeight Y.toCode.2 md₀ = 0)
    (hY_fo : Y.toCode.1.stateHeight Y.toCode.2 fo₀ = 0)
    (hY_hi : Y.toCode.1.stateHeight Y.toCode.2 hi₀ = 1) (hne₀ : md₀ ≠ fo₀)
    (I : stateObject R ω X x₀ ⟶ stateObject R ω Y md₀)
    (J : stateObject R ω X x₀ ⟶ stateObject R ω Y fo₀)
    (G : stateObject R ω Y md₀ ⟶ stateObject R ω X x₀)
    (L : stateObject R ω Y fo₀ ⟶ stateObject R ω X x₀)
    (H₀ : stateObject R ω Y md₀ ⟶ stateObject R ω Y lo₀)
    (H₁ : stateObject R ω Y hi₀ ⟶ stateObject R ω Y md₀)
    (hI : I ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω md₀ hi₀ +
      J ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω fo₀ hi₀ = 0)
    (r₁ : Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ md₀ ≫ H₀ = 𝟙 _)
    (r₂ : H₁ ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω md₀ hi₀ = 𝟙 _)
    (r₃ : I ≫ G + J ≫ L = 𝟙 _)
    (r₄ : Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ md₀ ≫ G +
      Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ fo₀ ≫ L = 0)
    (r₅ : G ≫ I + (H₀ ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ md₀ +
      Y.toCode.1.edgeMap Y.toCode.2 R ω md₀ hi₀ ≫ H₁) = 𝟙 _)
    (r₆ : G ≫ J + H₀ ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ fo₀ = 0)
    (r₇ : L ≫ I + Y.toCode.1.edgeMap Y.toCode.2 R ω fo₀ hi₀ ≫ H₁ = 0)
    (r₈ : L ≫ J = 𝟙 _) :
    ∃ e : HomotopyEquiv (recordComplex R ω Y) (recordComplex R ω X),
      ∀ s t, chainEntry e.inv s t = single I s t + single J s t := by
  let pF := recordComplex R ω X
  let pB := recordComplex R ω Y
  let K (i j : ℤ) : pB.X i ⟶ pB.X j := fun s t => single (-H₀) s.1 t.1 + single (-H₁) s.1 t.1
  let F (r : ℤ) : pB.X r ⟶ pF.X r := fun s a => single G s.1 a.1 + single L s.1 a.1
  have hd : ∀ i, pB.d i (i + 1) =
      Y.toCode.1.cubeDifferential Y.toCode.2 R ω i :=
    fun i => CochainComplex.of_d _ _ i
  have hd₀ : pB.d 0 1 = Y.toCode.1.cubeDifferential Y.toCode.2 R ω 0 := hd 0
  have hd₁ : pB.d (-1) 0 = Y.toCode.1.cubeDifferential Y.toCode.2 R ω (-1) := hd (-1)
  have hempty : ∀ r : ℤ, r ≠ 0 →
      IsEmpty (X.toCode.1.StateLayer X.toCode.2 r) :=
    fun r hr => ⟨fun a => hr (a.2.symm.trans (hX₀ a.1))⟩
  have hcases : ∀ (r : ℤ) (s : Y.toCode.1.StateLayer Y.toCode.2 r),
      (r = -1 ∧ s.1 = lo₀) ∨
        (r = 0 ∧ (s.1 = md₀ ∨ s.1 = fo₀)) ∨
        (r = 1 ∧ s.1 = hi₀) := fun r s => by
    have hs := s.2
    rcases hY s.1 with e | e | e | e <;> rw [e] at hs
    · exact .inl ⟨hs.symm.trans hY_lo, e⟩
    · exact .inr (.inl ⟨hs.symm.trans hY_md, .inl e⟩)
    · exact .inr (.inl ⟨hs.symm.trans hY_fo, .inr e⟩)
    · exact .inr (.inr ⟨hs.symm.trans hY_hi, e⟩)
  let lo : Y.toCode.1.StateLayer Y.toCode.2 (-1) :=
    ⟨lo₀, hY_lo⟩
  let md : Y.toCode.1.StateLayer Y.toCode.2 0 :=
    ⟨md₀, hY_md⟩
  let fo : Y.toCode.1.StateLayer Y.toCode.2 0 :=
    ⟨fo₀, hY_fo⟩
  let hi : Y.toCode.1.StateLayer Y.toCode.2 1 :=
    ⟨hi₀, hY_hi⟩
  let pt : X.toCode.1.StateLayer X.toCode.2 0 :=
    ⟨x₀, hX₀ _⟩
  have hne : md ≠ fo := fun e => hne₀ (congrArg Subtype.val e)
  have hlo : ∀ s, s = lo := fun s => by
    rcases hcases (-1) s with ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [Subtype.ext e, absurd h (by decide), absurd h (by decide)]
  have hhi : ∀ s, s = hi := fun s => by
    rcases hcases 1 s with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e⟩
    exacts [absurd h (by decide), absurd h (by decide), Subtype.ext e]
  have hmid : ∀ s : Y.toCode.1.StateLayer Y.toCode.2 0, s = md ∨ s = fo := fun s => by
    rcases hcases 0 s with ⟨h, -⟩ | ⟨-, e⟩ | ⟨h, -⟩
    exacts [absurd h (by decide), e.imp Subtype.ext Subtype.ext, absurd h (by decide)]
  have hnone : ∀ r : ℤ, r ≠ -1 → r ≠ 0 → r ≠ 1 →
      IsEmpty (Y.toCode.1.StateLayer Y.toCode.2 r) := fun r a b c => ⟨fun s => by
    rcases hcases r s with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [a h, b h, c h]⟩
  have hpt : ∀ a, a = pt := fun a => Subtype.ext (hx₀ a.1)
  have hst : lo₀ ≠ md₀ ∧ lo₀ ≠ fo₀ ∧ hi₀ ≠ md₀ ∧ hi₀ ≠ fo₀ ∧ lo₀ ≠ hi₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;>
      have h' := congrArg (Y.toCode.1.stateHeight Y.toCode.2) e <;> omega
  let mat (s : Fin X.numCrossings → Bool) (t : Fin Y.numCrossings → Bool) :
      stateObject R ω X s ⟶ stateObject R ω Y t := single I s t + single J s t
  have hmat_md : mat x₀ md₀ = I := by
    show single I x₀ md₀ + single J x₀ md₀ = I
    rw [single_self, single_of_not (f := J) fun h => hne₀ h.2.symm]
    exact add_zero _
  have hmat_fo : mat x₀ fo₀ = J := by
    show single I x₀ fo₀ + single J x₀ fo₀ = J
    rw [single_self, single_of_not (f := I) fun h => hne₀ h.2]
    exact zero_add _
  have hmat_of_not : ∀ s t, ¬ (t = md₀ ∨ t = fo₀) → mat s t = 0 := fun s t h => by
    show single I s t + single J s t = 0
    rw [single_of_not (f := I) fun e => h (.inl e.2.symm),
      single_of_not (f := J) fun e => h (.inr e.2.symm)]
    exact add_zero _
  have hFm : single G md₀ x₀ + single L md₀ x₀
      = G := by
    rw [single_self, single_of_not (f := L) fun h => hne₀ h.1.symm]
    exact add_zero _
  have hFf : single G fo₀ x₀ + single L fo₀ x₀
      = L := by
    rw [single_self, single_of_not (f := G) fun h => hne₀ h.1]
    exact zero_add _
  have hKm : single (-H₀) md₀ lo₀ +
      single (-H₁) md₀ lo₀ = -H₀ := by
    rw [single_self, single_of_not (f := -H₁) fun h => hst.2.2.1 h.1]
    exact add_zero _
  have hKh : single (-H₀) hi₀ md₀ +
      single (-H₁) hi₀ md₀ = -H₁ := by
    rw [single_self, single_of_not (f := -H₀) fun h => hst.2.2.1 h.1.symm]
    exact zero_add _
  have hK₀ : ∀ x y, ¬ (x = md₀ ∧ y = lo₀) →
      ¬ (x = hi₀ ∧ y = md₀) →
      single (-H₀) x y + single (-H₁) x y = 0 := fun x y h h' => by
    rw [single_of_not (f := -H₀) fun e => h ⟨e.1.symm, e.2.symm⟩,
      single_of_not (f := -H₁) fun e => h' ⟨e.1.symm, e.2.symm⟩]
    exact add_zero _
  let In (r : ℤ) : pF.X r ⟶ pB.X r := fun a s => mat a.1 s.1
  have hFd : ∀ i, F i ≫ pF.d i (i + 1) = pB.d i (i + 1) ≫ F (i + 1) := fun i => by
    rw [hd]
    funext s a
    have ha := a.2.symm.trans (hX₀ a.1)
    obtain rfl : i = -1 := by omega
    obtain rfl : s = lo := hlo s
    obtain rfl : a = pt := hpt a
    refine ((Mat_.comp_apply _ _ _ _).trans
      (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)).trans ?_
    refine (((Mat_.comp_apply _ _ _ _).trans (Fintype.sum_eq_add md fo hne fun x hx =>
      absurd (hmid x) (fun h => h.elim hx.1 hx.2))).trans ?_).symm
    exact (congrArg₂ (· + ·) (congrArg ((Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ md₀) ≫ ·) hFm)
      (congrArg ((Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ fo₀) ≫ ·) hFf)).trans r₄
  have hId : ∀ i, In i ≫ pB.d i (i + 1) = pF.d i (i + 1) ≫ In (i + 1) := fun i => by
    rw [hd]
    funext a s
    obtain rfl : i = 0 := a.2.symm.trans (hX₀ a.1)
    obtain rfl : a = pt := hpt a
    obtain rfl : s = hi := hhi s
    refine ((Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_eq_add md fo hne fun x hx =>
      absurd (hmid x) (fun h => h.elim hx.1 hx.2)).trans ?_)).trans
      ((Mat_.comp_apply _ _ _ _).trans
        (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)).symm
    exact (congrArg₂ (· + ·)
      (congrArg (· ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω md₀ hi₀)) hmat_md)
      (congrArg (· ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω fo₀ hi₀)) hmat_fo)).trans
      (hI)
  let φ : pB ⟶ pF :=
    { f := F, comm' := fun i j hij => by obtain rfl : i + 1 = j := hij; exact hFd i }
  let ψ : pF ⟶ pB :=
    { f := In, comm' := fun i j hij => by obtain rfl : i + 1 = j := hij; exact hId i }
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    ext i a a'
    obtain rfl : i = 0 := a.2.symm.trans (hX₀ a.1)
    obtain rfl : a = pt := hpt a
    obtain rfl : a' = pt := hpt a'
    refine Eq.trans ?_ (Mat_.id_apply_self (pF.X 0) pt).symm
    refine ((Mat_.comp_apply (In 0) (F 0) pt pt).trans (Fintype.sum_eq_add md fo hne fun x hx =>
      absurd (hmid x) (fun h => h.elim hx.1 hx.2))).trans ?_
    exact (congrArg₂ (· + ·) (congrArg₂ (· ≫ ·) hmat_md hFm)
      (congrArg₂ (· ≫ ·) hmat_fo hFf)).trans r₃
  have hcomm : ∀ i, F i ≫ In i = dNext i K + prevD i K + 𝟙 _ := fun i => by
    funext s t
    obtain rfl | rfl | rfl : i = -1 ∨ i = 0 ∨ i = 1 :=
      (hcases i s).imp And.left (Or.imp And.left And.left)
    · obtain rfl : s = lo := hlo s
      obtain rfl : t = lo := hlo t
      let A := stateObject R ω Y lo₀ ⟶
        stateObject R ω Y lo₀
      have e₁ : ((F (-1) ≫ In (-1)) lo lo : A) = 0 :=
        (Mat_.comp_apply (F (-1)) (In (-1)) lo lo).trans
          (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)
      have e₂ : (dNext (-1) K lo lo : A) = (Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ md₀) ≫ (-H₀) := by
        rw [dNext_eq K (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl), hd₁]
        refine ((Mat_.comp_apply _ _ _ _).trans (Fintype.sum_eq_add md fo hne fun x hx =>
          absurd (hmid x) (fun h => h.elim hx.1 hx.2))).trans ?_
        refine (congrArg₂ (fun x y : A => x + y) (congrArg ((Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀
            md₀) ≫ ·) hKm)
          (congrArg ((Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ fo₀) ≫ ·) (hK₀ _ _
            (fun h => hne₀ h.1.symm) fun h => hst.2.2.2.1 h.1.symm))).trans ?_
        simp only [Limits.comp_zero, add_zero]
      have e₃ : (prevD (-1) K lo lo : A) = 0 := by
        rw [prevD_eq K (show (ComplexShape.up ℤ).Rel (-2) (-1) from rfl)]
        exact (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ =>
          (hnone _ (by decide) (by decide) (by decide)).elim x)
      have key : ∀ a b c : A, a = (Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ md₀) ≫ (-H₀) → b = 0 →
          c = 𝟙 _ →
          0 = a + b + c := by
        rintro a b c rfl rfl rfl
        simp only [Preadditive.comp_neg, r₁, add_zero]
        exact (neg_add_cancel _).symm
      exact e₁.trans (key _ _ _ e₂ e₃ (Mat_.id_apply_self (pB.X (-1)) lo))
    · have hF : ∀ x y : Y.toCode.1.StateLayer Y.toCode.2 0,
          (F 0 ≫ In 0) x y = (single G x.1 x₀ + single L x.1 x₀) ≫
            mat x₀ y.1 := fun x y =>
        (Mat_.comp_apply (F 0) (In 0) x y).trans
          (Fintype.sum_eq_single pt fun a ha => absurd (hpt a) ha)
      have hN : ∀ x y : Y.toCode.1.StateLayer Y.toCode.2 0, dNext 0 K x y =
          Y.toCode.1.edgeMap Y.toCode.2 R ω x.1 hi₀ ≫
            (single (-H₀) hi₀ y.1 + single (-H₁) hi₀ y.1) :=
        fun x y => by
          rw [dNext_eq K (show (ComplexShape.up ℤ).Rel 0 1 from rfl), hd₀]
          exact (Mat_.comp_apply _ _ _ _).trans
            (Fintype.sum_eq_single hi fun a ha => absurd (hhi a) ha)
      have hP : ∀ x y : Y.toCode.1.StateLayer Y.toCode.2 0, prevD 0 K x y =
          (single (-H₀) x.1 lo₀ + single (-H₁) x.1 lo₀) ≫
            Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ y.1 :=
        fun x y => by
          rw [prevD_eq K (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl), hd₁]
          exact (Mat_.comp_apply _ _ _ _).trans
            (Fintype.sum_eq_single lo fun a ha => absurd (hlo a) ha)
      have hK₁ : single (-H₀) hi₀ fo₀ +
          single (-H₁) hi₀ fo₀ = 0 :=
        hK₀ _ _ (fun h => hst.2.2.1 h.1) fun h => hne₀ h.2.symm
      have hK₂ : single (-H₀) fo₀ lo₀ +
          single (-H₁) fo₀ lo₀ = 0 :=
        hK₀ _ _ (fun h => hne₀ h.1.symm) fun h => hst.2.2.2.1 h.1.symm
      obtain rfl | rfl := hmid s <;> obtain rfl | rfl := hmid t
      · let A := stateObject R ω Y md₀ ⟶
          stateObject R ω Y md₀
        have key : ∀ w a b c : A, w = G ≫ I →
            a = (Y.toCode.1.edgeMap Y.toCode.2 R ω md₀ hi₀) ≫ (-H₁) →
            b = (-H₀) ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ md₀) → c = 𝟙 _ → w = a + b + c := by
          rintro w a b c rfl rfl rfl rfl
          rw [← r₅, Preadditive.comp_neg, Preadditive.neg_comp]
          abel
        exact key _ _ _ _ ((hF md md).trans (congrArg₂ (· ≫ ·) hFm hmat_md))
          ((hN md md).trans (congrArg (_ ≫ ·) hKh)) ((hP md md).trans (congrArg (· ≫ _) hKm))
          (Mat_.id_apply_self (pB.X 0) md)
      · let A := stateObject R ω Y md₀ ⟶
          stateObject R ω Y fo₀
        have key : ∀ w a b c : A, w = G ≫ J → a = 0 →
            b = (-H₀) ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω lo₀ fo₀) → c = 0 → w = a + b + c := by
          rintro w a b c rfl rfl rfl rfl
          simp only [zero_add, add_zero, Preadditive.neg_comp]
          exact eq_neg_of_add_eq_zero_left r₆
        exact key _ _ _ _ ((hF md fo).trans (congrArg₂ (· ≫ ·) hFm hmat_fo))
          ((hN md fo).trans ((congrArg (_ ≫ ·) hK₁).trans Limits.comp_zero))
          ((hP md fo).trans (congrArg (· ≫ _) hKm)) (Mat_.id_apply_of_ne (pB.X 0) md fo hne)
      · let A := stateObject R ω Y fo₀ ⟶
          stateObject R ω Y md₀
        have key : ∀ w a b c : A, w = L ≫ I →
            a = (Y.toCode.1.edgeMap Y.toCode.2 R ω fo₀ hi₀) ≫ (-H₁) → b = 0 → c = 0 →
                w = a + b + c := by
          rintro w a b c rfl rfl rfl rfl
          simp only [add_zero, add_zero, Preadditive.comp_neg]
          exact eq_neg_of_add_eq_zero_left r₇
        exact key _ _ _ _ ((hF fo md).trans (congrArg₂ (· ≫ ·) hFf hmat_md))
          ((hN fo md).trans (congrArg (_ ≫ ·) hKh))
          ((hP fo md).trans ((congrArg (· ≫ _) hK₂).trans Limits.zero_comp))
          (Mat_.id_apply_of_ne (pB.X 0) fo md hne.symm)
      · let A := stateObject R ω Y fo₀ ⟶
          stateObject R ω Y fo₀
        have key : ∀ w a b c : A, w = L ≫ J → a = 0 → b = 0 → c = 𝟙 _ →
            w = a + b + c := by
          rintro w a b c rfl rfl rfl rfl
          simp only [zero_add, zero_add]
          exact r₈
        exact key _ _ _ _ ((hF fo fo).trans (congrArg₂ (· ≫ ·) hFf hmat_fo))
          ((hN fo fo).trans ((congrArg (_ ≫ ·) hK₁).trans Limits.comp_zero))
          ((hP fo fo).trans ((congrArg (· ≫ _) hK₂).trans Limits.zero_comp))
          (Mat_.id_apply_self (pB.X 0) fo)
    · obtain rfl : s = hi := hhi s
      obtain rfl : t = hi := hhi t
      let A := stateObject R ω Y hi₀ ⟶
        stateObject R ω Y hi₀
      have e₁ : ((F 1 ≫ In 1) hi hi : A) = 0 :=
        (Mat_.comp_apply (F 1) (In 1) hi hi).trans
          (Finset.sum_eq_zero fun x _ => (hempty _ (by decide)).elim x)
      have e₂ : (dNext 1 K hi hi : A) = 0 := by
        rw [dNext_eq K (show (ComplexShape.up ℤ).Rel 1 2 from rfl)]
        exact (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ =>
          (hnone _ (by decide) (by decide) (by decide)).elim x)
      have e₃ : (prevD 1 K hi hi : A) = (-H₁) ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω md₀ hi₀) := by
        rw [prevD_eq K (show (ComplexShape.up ℤ).Rel 0 1 from rfl), hd₀]
        refine ((Mat_.comp_apply _ _ _ _).trans (Fintype.sum_eq_add md fo hne fun x hx =>
          absurd (hmid x) (fun h => h.elim hx.1 hx.2))).trans ?_
        refine (congrArg₂ (fun x y : A => x + y) (congrArg (· ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω
            md₀ hi₀)) hKh)
          (congrArg (· ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω fo₀ hi₀)) (hK₀ _ _
            (fun h => hst.2.2.1 h.1) fun h => hne₀ h.2.symm))).trans ?_
        simp only [Limits.zero_comp, add_zero]
      have key : ∀ a b c : A, a = 0 → b = (-H₁) ≫ (Y.toCode.1.edgeMap Y.toCode.2 R ω md₀ hi₀) →
          c = 𝟙 _ →
          0 = a + b + c := by
        rintro a b c rfl rfl rfl
        simp only [Preadditive.neg_comp, r₂, zero_add]
        exact (neg_add_cancel _).symm
      exact e₁.trans (key _ _ _ e₂ e₃ (Mat_.id_apply_self (pB.X 1) hi))
  refine ⟨{
      hom := φ
      inv := ψ
      homotopyHomInvId :=
        { hom := K
          zero := fun i j w => ?_
          comm := hcomm }
      homotopyInvHomId := Homotopy.ofEq hψφ }, fun s t => ?_⟩
  · funext x y
    refine hK₀ _ _ (fun h => w ?_) fun h => w ?_
    all_goals
      have hi' := x.2.symm.trans (congrArg _ h.1)
      have hj' := y.2.symm.trans (congrArg _ h.2)
      show j + 1 = i
      omega
  · unfold chainEntry
    by_cases hh : Y.toCode.1.stateHeight Y.toCode.2 t =
        X.toCode.1.stateHeight X.toCode.2 s
    · exact dif_pos hh
    · refine (dif_neg hh).trans ((hmat_of_not _ _ fun h => hh ?_)).symm
      rcases h with rfl | rfl
      exacts [hY_md.trans (hX₀ s).symm, hY_fo.trans (hX₀ s).symm]

end ClarkMorrisonWalker

end
