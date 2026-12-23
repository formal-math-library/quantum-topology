/-
An identity sector seen from a gluing.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.ConformalNet.Dual.UnitCollapse
import Canon.Lemmas.ConformalNet.Intertwiners

/-!
# Identity sectors seen from a gluing

A right identity sector is a vacuum sector on which only the part of the upper half at the black
end is read through a collapse. So the black gluing interval acts as on the vacuum sector, and so
does the part of the lower half that a horizontal fusion leaves; the continued upper part acts
through the collapse. The mirror holds for left identity sectors.

## Main results

* `FieldTheoryResults.ConformalNets.exists_rightIdentity_parts`,
  `FieldTheoryResults.ConformalNets.exists_leftIdentity_parts`: the actions on the parts of a gluing.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isUpper_leftPart isUpper_rightPart isLower_leftPart
  isLower_rightPart isLower_standard_reverse)

variable {A B : Net}

/-- A unitary that intertwines two representations on two pieces of an interval intertwines
them. -/
theorem intertwine_of_pieces (hB : B.IsConformal) {I J K : Interval} (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hcov : f.range ∪ g.range = K.carrier) {V W : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {π : (B.alg K).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
    {π' : (B.alg K).Elements →⋆ₐ[ℂ] (W →L[ℂ] W)} (hπ : IsNormalMap fun x => π x)
    (hπ' : IsNormalMap fun x => π' x) (U : V ≃ₗᵢ[ℂ] W)
    (hf : ∀ x v, U (π (B.map f x) v) = π' (B.map f x) (U v))
    (hg : ∀ x v, U (π (B.map g x) v) = π' (B.map g x) (U v)) (z : (B.alg K).Elements) (v : V) :
    U (π z v) = π' z (U v) :=
  DFunLike.congr_fun (Sector.comp_eq_of_generated (f₁ := B.map f) (f₂ := B.map g) hπ hπ'
    (B.map_star f) (B.map_star g) (hB.strongAdditivity f g hcov)
    (U.toContinuousLinearEquiv : V →L[ℂ] W) (fun x => ContinuousLinearMap.ext (hf x))
    (fun x => ContinuousLinearMap.ext (hg x)) z) v

/-- **A right identity sector on the parts of a gluing.** -/
theorem exists_rightIdentity_parts (hB : B.IsConformal) {D D₁ : BicolouredNet A B}
    {ρ : BicolouredNet.Fusion D (BicolouredNet.identity B) D₁} {R : Sector D₁ D}
    (h : R.IsRightIdentity ρ) :
    ∃ (Φ : ℝ → ℝ) (H : Sector D D) (U : H.space ≃ₗᵢ[ℂ] R.space)
      (l : BiInterval.Emb standard.leftPart standard.leftPart)
      (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart),
      Sector.IsRightCollapse Φ ∧ H.IsVacuum ∧
        (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
        (∀ u, (q.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) ∧
        (∀ z v, U (H.black _ isBlack_gluingBlack z v) =
          R.black _ isBlack_gluingBlack z (U v)) ∧
        (∀ x v, U (H.upper _ isUpper_leftPart (D.map l x) v) =
          R.upper _ isUpper_leftPart (ρ.left standard.leftPart x) (U v)) ∧
        (∀ m v, U (H.upper _ isUpper_leftPart (D.black q m) v) =
          R.upper _ isUpper_leftPart (ρ.right standard.leftPart m) (U v)) ∧
        ∀ x v, U (H.lower _ isLower_leftPart x v) = R.lower _ isLower_leftPart x (U v) := by
  obtain ⟨Φ, hΦ, H, U, l₀, q₀, hH, hl₀, hq₀, hUl, hUq, hlow⟩ := h
  obtain ⟨-, -, ε, hε, hlo, -⟩ := id hΦ
  have hhi : ∀ s, 2 / 3 - ε < s → Φ s = s - 1 / 3 := fun s hs => by
    have h : -Φ (- -s) = -s + 1 / 3 := hlo (-s) (by linarith)
    rw [neg_neg] at h
    linarith
  have hmΦ : StrictMono Φ := fun x y h => by
    have := (isPadCollapse_of_isRightCollapse hΦ).strictMono (add_lt_add_left h (1 / 3))
    simpa using this
  let i : BiInterval.Emb standard.leftPart standard :=
    BiInterval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  let i₁ : BiInterval.Emb standard.leftPart.leftPart standard.leftPart :=
    BiInterval.Emb.incl (J := standard.leftPart) (le_refl (-1 : ℝ)) le_rfl
  let i₂ : BiInterval.Emb standard.rightPart.leftPart standard.rightPart :=
    BiInterval.Emb.incl (J := standard.rightPart) (le_refl (-(1 / 3) : ℝ))
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hl : ∀ u : standard.leftPart.leftPart.toInterval.carrier,
      ((l₀.comp i₁).toFun u : ℝ) ≤ 1 / 3 := fun u => by
    show (l₀.toFun (i₁.toFun u) : ℝ) ≤ 1 / 3
    rw [hl₀]
    have h := hmΦ.monotone (show ((i₁.toFun u : ℝ)) - 1 / 3 ≤ 2 / 3 by
      linarith [show (i₁.toFun u : ℝ) ≤ 1 / 3 from (i₁.toFun u).2.2])
    rw [hhi (2 / 3) (by linarith)] at h
    linarith
  let l : BiInterval.Emb standard.leftPart standard.leftPart :=
    ⟨(l₀.comp i₁).toEmb.corestrict standard.leftPart.toInterval (by
      rintro _ ⟨u, rfl⟩
      exact ⟨((l₀.comp i₁).toFun u).2.1, hl u⟩), (l₀.comp i₁).eq_self_near⟩
  have hq : ∀ u : standard.rightPart.leftPart.oriented.carrier,
      ((q₀.comp i₂.oriented).toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3) := fun u => by
    show (q₀.toFun (i₂.oriented u) : ℝ) = _
    rw [hq₀]
    congr 2
    show (1 : ℝ) * (1 * (u : ℝ)) = u
    rw [one_mul, one_mul]
  let q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart :=
    ⟨(q₀.comp i₂.oriented).toEmb.corestrict standard.leftPart.toInterval (by
      rintro _ ⟨u, rfl⟩
      refine ⟨((q₀.comp i₂.oriented).toFun u).2.1, ?_⟩
      show ((q₀.comp i₂.oriented).toFun u : ℝ) ≤ 1 / 3
      rw [hq]
      have h := hmΦ.monotone (show (u : ℝ) + 1 / 3 ≤ 2 / 3 by
        linarith [show (u : ℝ) ≤ 1 / 3 from u.2.2])
      rw [hhi (2 / 3) (by linarith)] at h
      linarith), fun u => (q₀.comp i₂.oriented).pos u⟩
  refine ⟨Φ, H, U, l, q, hΦ, hH, fun u => hl₀ _, hq, fun z v => ?_, fun x v => ?_, fun m v => ?_,
    fun x v => ?_⟩
  · let P : Interval := ⟨1 / 3, 1, by norm_num⟩
    let Q : Interval := ⟨1, 5 / 3, by norm_num⟩
    have hP : P.IsBlack := ⟨by norm_num [P], by norm_num [P]⟩
    have hQ : Q.IsBlack := ⟨by norm_num [Q], by norm_num [Q]⟩
    have h₁ : gluingBlack.lo ≤ P.lo := le_rfl
    have h₂ : P.hi ≤ gluingBlack.hi := by norm_num [P, gluingBlack]
    have h₃ : gluingBlack.lo ≤ Q.lo := by norm_num [Q, gluingBlack]
    have h₄ : Q.hi ≤ gluingBlack.hi := le_rfl
    refine intertwine_of_pieces hB (Interval.Emb.incl h₁ h₂) (Interval.Emb.incl h₃ h₄) ?_
      (H.black_normal _ isBlack_gluingBlack) (R.black_normal _ _) U (fun x w => ?_) (fun x w => ?_)
      z v
    · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
      exact Icc_union_Icc_eq_Icc (by norm_num [P]) (by norm_num [Q])
    · rw [H.black_incl hP, R.black_incl hP, ← H.upper_black hP isUpper_standard (le_refl (1 : ℝ)),
        ← R.upper_black hP isUpper_standard (le_refl (1 : ℝ))]
      let g : BiInterval.BlackEmb P standard.rightPart :=
        BiInterval.BlackEmb.incl (I := standard.rightPart) hP.1 (le_refl (1 : ℝ))
      rw [← ρ.right_black (BiInterval.BlackEmb.incl (I := standard) hP.1 (le_refl (1 : ℝ))) g
        (fun _ => rfl) x]
      refine Eq.trans ?_ (hUq _ w)
      refine congrArg (fun d => U (H.upper _ isUpper_standard d w)) ?_
      show _ = D.black q₀ (B.map (standard.rightPart.toOriented.comp g.toEmb) x)
      rw [← D.black_comp]
      refine congrArg (fun e => D.black e x) (BiInterval.BlackEmb.ext (funext fun t =>
        Subtype.ext ?_))
      show (t : ℝ) = (q₀.toFun ((standard.rightPart.toOriented.comp g.toEmb) t) : ℝ)
      rw [hq₀]
      show (t : ℝ) = Φ (1 * (t : ℝ) + 1 / 3)
      rw [one_mul, hhi _ (by linarith [show (1 / 3 : ℝ) ≤ (t : ℝ) from t.2.1])]
      ring
    · have h : 2 - Q.lo ≤ standard.reverse.hi := by norm_num [Q, standard, BiInterval.reverse]
      rw [H.black_incl hQ, R.black_incl hQ, ← H.lower_black hQ isLower_standard_reverse h,
        ← R.lower_black hQ isLower_standard_reverse h]
      exact hlow _ _
  · have hi : BiInterval.IsLeftContinuation i i₁ := fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
    rw [← R.upper_incl isUpper_leftPart isUpper_standard (le_refl (-1 : ℝ))
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
    refine Eq.trans ?_ ((hUl (D.map i₁ x) v).trans
      (congrArg (fun d => R.upper _ isUpper_standard d (U v)) (ρ.left_natural i i₁ hi x)))
    refine congrArg (fun T : H.space →L[ℂ] H.space => U (T v)) ?_
    exact (H.upper_map_congr isUpper_leftPart isUpper_standard (le_refl (-1 : ℝ))
      (show (1 / 3 : ℝ) ≤ 1 by norm_num) l (l₀.comp i₁) (fun _ => rfl) x).symm.trans
        (congrArg (H.upper _ isUpper_standard) (D.map_comp l₀ i₁ x))
  · have hi : BiInterval.IsRightContinuation i i₂ := fun x' =>
      ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
    rw [← R.upper_incl isUpper_leftPart isUpper_standard (le_refl (-1 : ℝ))
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
    refine Eq.trans ?_ ((hUq _ v).trans
      (congrArg (fun d => R.upper _ isUpper_standard d (U v)) (ρ.right_natural i i₂ hi m)))
    rw [← H.upper_incl isUpper_leftPart isUpper_standard
      (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num), ← D.map_black]
    refine congrArg (fun T : H.space →L[ℂ] H.space => U (T v))
      (congrArg (H.upper _ isUpper_standard) ?_)
    show _ = D.black q₀ (B.map i₂.oriented m)
    rw [← D.black_comp]
    exact congrArg (fun e => D.black e m) (BiInterval.BlackEmb.ext (funext fun _ => rfl))
  · rw [← R.lower_incl isLower_leftPart isLower_standard_reverse (le_refl (-1 : ℝ))
      (show (1 / 3 : ℝ) ≤ 1 by norm_num),
      ← H.lower_incl isLower_leftPart isLower_standard_reverse (le_refl (-1 : ℝ))
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
    exact hlow _ v

/-- **A left identity sector on the parts of a gluing.** -/
theorem exists_leftIdentity_parts (hA : A.IsConformal) {E E₁ : BicolouredNet A B}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E E₁} {L : Sector E₁ E}
    (h : L.IsLeftIdentity ψ) :
    ∃ (Ψ : ℝ → ℝ) (H : Sector E E) (U : H.space ≃ₗᵢ[ℂ] L.space)
      (q : BiInterval.WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart)
      (p : BiInterval.Emb standard.rightPart standard.rightPart),
      Sector.IsLeftCollapse Ψ ∧ H.IsVacuum ∧
        (∀ u, (q.toFun u : ℝ) = Ψ ((u : ℝ) - 1 / 3)) ∧
        (∀ u, (p.toFun u : ℝ) = Ψ ((u : ℝ) + 1 / 3)) ∧
        (∀ z v, U (H.white _ isWhite_gluingWhite z v) =
          L.white _ isWhite_gluingWhite z (U v)) ∧
        (∀ m v, U (H.upper _ isUpper_rightPart (E.white q m) v) =
          L.upper _ isUpper_rightPart (ψ.left standard.rightPart m) (U v)) ∧
        (∀ z v, U (H.upper _ isUpper_rightPart (E.map p z) v) =
          L.upper _ isUpper_rightPart (ψ.right standard.rightPart z) (U v)) ∧
        ∀ x v, U (H.lower _ isLower_rightPart x v) = L.lower _ isLower_rightPart x (U v) := by
  obtain ⟨Ψ, hΨ, H, U, q₀, p₀, hH, hq₀, hp₀, hUq, hUp, hlow⟩ := h
  obtain ⟨-, hΨd, ε, hε, hlo, hhi⟩ := id hΨ
  have hmΨ : StrictMono Ψ := strictMono_of_deriv_pos hΨd
  let i : BiInterval.Emb standard.rightPart standard :=
    BiInterval.Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))
  let i₁ : BiInterval.Emb standard.rightPart.leftPart standard.leftPart :=
    BiInterval.Emb.incl (J := standard.leftPart) (show (-1 : ℝ) ≤ -(1 / 3) by norm_num)
      (le_refl (1 / 3 : ℝ))
  let i₂ : BiInterval.Emb standard.rightPart.rightPart standard.rightPart :=
    BiInterval.Emb.incl (J := standard.rightPart) le_rfl (le_refl (1 : ℝ))
  have hq : ∀ u : standard.rightPart.leftPart.oriented.carrier,
      ((q₀.comp i₁.oriented).toFun u : ℝ) = Ψ ((u : ℝ) - 1 / 3) := fun u => by
    show (q₀.toFun (i₁.oriented u) : ℝ) = _
    rw [hq₀]
    congr 2
    show (1 : ℝ) * (1 * (u : ℝ)) = u
    rw [one_mul, one_mul]
  have hlo' : Ψ (-(2 / 3)) = -(1 / 3) := by
    rw [hlo _ (by linarith)]
    norm_num
  let q : BiInterval.WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart :=
    ⟨(q₀.comp i₁.oriented).toEmb.corestrict standard.rightPart.toInterval (by
      rintro _ ⟨u, rfl⟩
      refine ⟨?_, ((q₀.comp i₁.oriented).toFun u).2.2⟩
      show -(1 / 3 : ℝ) ≤ ((q₀.comp i₁.oriented).toFun u : ℝ)
      rw [hq, ← hlo']
      exact hmΨ.monotone (by linarith [show -(1 / 3 : ℝ) ≤ (u : ℝ) from u.2.1])),
      fun u => (q₀.comp i₁.oriented).neg u⟩
  let p : BiInterval.Emb standard.rightPart standard.rightPart :=
    ⟨(p₀.comp i₂).toEmb.corestrict standard.rightPart.toInterval (by
      rintro _ ⟨u, rfl⟩
      refine ⟨?_, ((p₀.comp i₂).toFun u).2.2⟩
      show -(1 / 3 : ℝ) ≤ (p₀.toFun (i₂.toFun u) : ℝ)
      rw [hp₀, ← hlo']
      exact hmΨ.monotone (by linarith [show -(1 / 3 : ℝ) ≤ (i₂.toFun u : ℝ) from
        (i₂.toFun u).2.1])), (p₀.comp i₂).eq_self_near⟩
  refine ⟨Ψ, H, U, q, p, hΨ, hH, hq, fun u => hp₀ _, fun z v => ?_, fun m v => ?_, fun z v => ?_,
    fun x v => ?_⟩
  · let P : Interval := ⟨-1, -1 / 3, by norm_num⟩
    let Q : Interval := ⟨-5 / 3, -1, by norm_num⟩
    have hP : P.IsWhite := ⟨by norm_num [P], by norm_num [P]⟩
    have hQ : Q.IsWhite := ⟨by norm_num [Q], by norm_num [Q]⟩
    have h₁ : gluingWhite.lo ≤ P.lo := by norm_num [P, gluingWhite]
    have h₂ : P.hi ≤ gluingWhite.hi := le_rfl
    have h₃ : gluingWhite.lo ≤ Q.lo := le_rfl
    have h₄ : Q.hi ≤ gluingWhite.hi := by norm_num [Q, gluingWhite]
    refine intertwine_of_pieces hA (Interval.Emb.incl h₁ h₂) (Interval.Emb.incl h₃ h₄) ?_
      (H.white_normal _ isWhite_gluingWhite) (L.white_normal _ _) U (fun x w => ?_) (fun x w => ?_)
      z v
    · rw [Interval.Emb.range_incl, Interval.Emb.range_incl, union_comm]
      exact Icc_union_Icc_eq_Icc (by norm_num [Q]) (by norm_num [P])
    · have hP₀ : standard.lo ≤ P.lo := le_refl (-1 : ℝ)
      rw [H.white_incl hP, L.white_incl hP, ← H.upper_white hP isUpper_standard hP₀,
        ← L.upper_white hP isUpper_standard hP₀]
      let g : BiInterval.WhiteEmb P standard.leftPart :=
        BiInterval.WhiteEmb.incl (I := standard.leftPart) hP₀ hP.2
      rw [← ψ.left_white (BiInterval.WhiteEmb.incl (I := standard) hP₀ hP.2) g (fun _ => rfl) x]
      refine Eq.trans ?_ (hUq _ w)
      refine congrArg (fun d => U (H.upper _ isUpper_standard d w)) ?_
      show _ = E.white q₀ (A.map (standard.leftPart.toOriented.comp g.toEmb) x)
      rw [← E.white_comp]
      refine congrArg (fun e => E.white e x) (BiInterval.WhiteEmb.ext (funext fun t =>
        Subtype.ext ?_))
      show (t : ℝ) = (q₀.toFun ((standard.leftPart.toOriented.comp g.toEmb) t) : ℝ)
      rw [hq₀]
      show (t : ℝ) = Ψ (1 * (t : ℝ) - 1 / 3)
      rw [one_mul, hlo _ (by linarith [show (t : ℝ) ≤ -1 / 3 from t.2.2])]
      ring
    · have h : standard.reverse.lo ≤ -2 - Q.hi := by norm_num [Q, standard, BiInterval.reverse]
      rw [H.white_incl hQ, L.white_incl hQ, ← H.lower_white hQ isLower_standard_reverse h,
        ← L.lower_white hQ isLower_standard_reverse h]
      exact hlow _ _
  · have hi : BiInterval.IsLeftContinuation i i₁ := fun x' =>
      ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
    rw [← L.upper_incl isUpper_rightPart isUpper_standard
      (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))]
    refine Eq.trans ?_ ((hUq _ v).trans
      (congrArg (fun d => L.upper _ isUpper_standard d (U v)) (ψ.left_natural i i₁ hi m)))
    rw [← H.upper_incl isUpper_rightPart isUpper_standard
      (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)), ← E.map_white]
    refine congrArg (fun T : H.space →L[ℂ] H.space => U (T v))
      (congrArg (H.upper _ isUpper_standard) ?_)
    show _ = E.white q₀ (A.map i₁.oriented m)
    rw [← E.white_comp]
    exact congrArg (fun e => E.white e m) (BiInterval.WhiteEmb.ext (funext fun _ => rfl))
  · have hi : BiInterval.IsRightContinuation i i₂ := fun x' =>
      ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
    rw [← L.upper_incl isUpper_rightPart isUpper_standard
      (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))]
    refine Eq.trans ?_ ((hUp (E.map i₂ z) v).trans
      (congrArg (fun d => L.upper _ isUpper_standard d (U v)) (ψ.right_natural i i₂ hi z)))
    refine congrArg (fun T : H.space →L[ℂ] H.space => U (T v)) ?_
    exact (H.upper_map_congr isUpper_rightPart isUpper_standard
      (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)) p (p₀.comp i₂) (fun _ => rfl)
      z).symm.trans (congrArg (H.upper _ isUpper_standard) (E.map_comp p₀ i₂ z))
  · rw [← L.lower_incl isLower_rightPart isLower_standard_reverse
      (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)),
      ← H.lower_incl isLower_rightPart isLower_standard_reverse
      (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))]
    exact hlow _ v

end FieldTheoryResults.ConformalNets
