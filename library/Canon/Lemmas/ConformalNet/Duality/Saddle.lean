import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Duality.SaddlePieces
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# The representation of a long interval on a counit sector

For the evaluation defect `r` of a conformal net `A` and a sector `R` from a composite `r ⊛ r'`
to the identity of `A ⊗ Aᵒᵖ`, the two copies of the white half, joined at the colour change and
continued below, make one normal representation of the algebra of `J = [-3, 3]`: its outer thirds
generate the image of the lower half, the middle third acts through `r` in the upper half, and
the relative commutant of the middle third commutes with the whole upper half.

## Main results

* `ConformalNet.Saddle.exists_rep`: the representation and its three properties.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Saddle

/-- The interval `[-3, 3]` of the doubled white circle. -/
def whole : Interval := ⟨-3, 3, by norm_num⟩

/-- Its left third, the first copy of the lower half. -/
def outerLeft : Interval := ⟨-3, -1, by norm_num⟩

/-- Its right third, the second copy of the lower half. -/
def outerRight : Interval := ⟨1, 3, by norm_num⟩

/-- Its middle third, the white part of the upper left part doubled at the colour change. -/
def middle : Interval := BiInterval.standard.leftPart.mirrorWhite.oriented

/-- The middle third starts at `-1`. -/
theorem middle_lo : middle.lo = -1 := by
  simp [middle, BiInterval.oriented, BiInterval.mirrorWhite, BiInterval.leftPart,
    BiInterval.standard]

/-- The middle third ends at `1`. -/
theorem middle_hi : middle.hi = 1 := by
  simp [middle, BiInterval.oriented, BiInterval.mirrorWhite, BiInterval.leftPart,
    BiInterval.standard]

/-- The left third in the whole. -/
def leftIncl : Interval.Emb outerLeft whole :=
  Interval.Emb.incl (le_refl _) (show (-1 : ℝ) ≤ 3 by norm_num)

/-- The middle third in the whole. -/
def middleIncl : Interval.Emb middle whole :=
  Interval.Emb.incl (by rw [middle_lo]; norm_num [whole]) (by rw [middle_hi]; norm_num [whole])

/-- The right third in the whole. -/
def rightIncl : Interval.Emb outerRight whole :=
  Interval.Emb.incl (show (-3 : ℝ) ≤ 1 by norm_num) (le_refl _)

/-- The upper interval `[-3/2, 1/2]`. -/
def upperShort : BiInterval := ⟨⟨-3 / 2, 1 / 2, by norm_num⟩, by norm_num, by norm_num, true⟩

/-- The upper interval `[-3/2, 1]`. -/
def upperLong : BiInterval := ⟨⟨-3 / 2, 1, by norm_num⟩, by norm_num, by norm_num, true⟩

/-- The lower interval `[-3/2, 3/2]`. -/
def lowerWide : BiInterval := ⟨⟨-3 / 2, 3 / 2, by norm_num⟩, by norm_num, by norm_num, false⟩

/-- The lower interval `[-1/2, 3/2]`. -/
def lowerShort : BiInterval := ⟨⟨-1 / 2, 3 / 2, by norm_num⟩, by norm_num, by norm_num, false⟩

theorem isUpper_upperShort : upperShort.IsUpper :=
  ⟨rfl, by norm_num [upperShort], by norm_num [upperShort]⟩

theorem isUpper_upperLong : upperLong.IsUpper :=
  ⟨rfl, by norm_num [upperLong], by norm_num [upperLong]⟩

theorem isLower_lowerWide : lowerWide.IsLower :=
  ⟨rfl, by norm_num [lowerWide], by norm_num [lowerWide]⟩

theorem isLower_lowerShort : lowerShort.IsLower :=
  ⟨rfl, by norm_num [lowerShort], by norm_num [lowerShort]⟩

variable {A T : Net} {τ : Net.TensorProduct A A.reverse T} {r : BicolouredNet T Net.trivial}
  {r' : BicolouredNet Net.trivial T} {FG : BicolouredNet T T}

/-- **The representation on a counit sector.** With `e` the identifications of the evaluation
defect, a sector from `r ⊛ r'` to the identity carries a normal representation `π` of `A` on
`[-3, 3]` such that: on the middle third it is the action of `r` on the upper half; the outer
thirds generate the image of the lower half; what commutes with the middle third is sent into the
commutant of the upper half. -/
theorem exists_rep (hA : A.IsConformal)
    (e : ∀ I : BiInterval,
      NormalStarAlgHom (r.alg I).alg ((BicolouredNet.identity A).alg I.mirrorWhite).alg)
    (hbij : ∀ I, Function.Bijective (e I).toStarAlgHom)
    (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (G : BiInterval.Emb I.mirrorWhite J.mirrorWhite), BiInterval.IsWhiteDouble f G →
        ∀ x, e J (r.map f x) = (BicolouredNet.identity A).map G (e I x))
    (hfirst : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
      (g' : BiInterval.WhiteEmb K I.mirrorWhite), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ z x, τ.iso K z = leftFactor _ x →
          e I (r.white g z) = (BicolouredNet.identity A).white g' x)
    (hsecond : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
      (g' : BiInterval.BlackEmb K.reverse I.mirrorWhite),
      (∀ u : K.reverse.carrier,
        (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
        ∀ z y, τ.iso K z = rightFactor _ y →
          e I (r.white g z) = (BicolouredNet.identity A).black g' y)
    (φ : BicolouredNet.Fusion r r' FG) (R : Sector FG (BicolouredNet.identity T)) :
    ∃ π : (A.alg whole).Elements →⋆ₐ[ℂ] (R.space →L[ℂ] R.space), IsNormalMap (fun x => π x) ∧
      (∀ z, π (A.map middleIncl (e BiInterval.standard.leftPart z)) =
        R.upper _ BiInterval.isUpper_standard (φ.left _ z)) ∧
      generated (Set.range (fun x => π (A.map leftIncl x)) ∪
          Set.range fun y => π (A.map rightIncl y)) = R.toBimodule.rightCommutant.commutant ∧
      ∀ x : (A.alg whole).Elements, (∀ y, Commute x (A.map middleIncl y)) →
        π x ∈ R.toBimodule.leftCommutant := by
  classical
  -- the intervals of the construction
  let I₁ : Interval := ⟨-7 / 2, -1 / 2, by norm_num⟩
  let Iₘ : Interval := upperShort.leftPart.mirrorWhite.oriented
  let I₂ : Interval := ⟨1 / 2, 7 / 2, by norm_num⟩
  let K₁ : Interval := ⟨-7 / 2, 1, by norm_num⟩
  let K₂ : Interval := ⟨-7 / 2, 3, by norm_num⟩
  let L₁ : Interval := ⟨-7 / 2, -3 / 2, by norm_num⟩
  let W : Interval := ⟨-3 / 2, -1 / 2, by norm_num⟩
  let Cₗ : Interval := ⟨-3 / 2, 1 / 2, by norm_num⟩
  let L₂ : Interval := ⟨-7 / 2, 1 / 2, by norm_num⟩
  let R₂ : Interval := ⟨3 / 2, 7 / 2, by norm_num⟩
  let M₂ : Interval := ⟨1 / 2, 1, by norm_num⟩
  have hWw : W.IsWhite := ⟨by norm_num [W], by norm_num [W]⟩
  have hIlo : Iₘ.lo = -3 / 2 := by
    simp [Iₘ, BiInterval.oriented, BiInterval.mirrorWhite, BiInterval.leftPart, upperShort]
  have hIhi : Iₘ.hi = 3 / 2 := by
    simp [Iₘ, BiInterval.oriented, BiInterval.mirrorWhite, BiInterval.leftPart, upperShort]
    norm_num
  -- the three representations
  let f₁ : Interval.Emb I₁ lowerWide.oriented := Interval.Emb.shift 2
    (by norm_num [I₁, lowerWide, BiInterval.oriented])
    (by norm_num [I₁, lowerWide, BiInterval.oriented])
  let f₂ : Interval.Emb I₂ lowerWide.oriented.reverse := Interval.Emb.shift (-2)
    (by norm_num [I₂, lowerWide, BiInterval.oriented, Interval.reverse])
    (by norm_num [I₂, lowerWide, BiInterval.oriented, Interval.reverse])
  have hf₁ : f₁.IsPreserving := Interval.Emb.isPreserving_shift _ _ _
  have hf₂ : f₂.IsPreserving := Interval.Emb.isPreserving_shift _ _ _
  let π₁ := lowerFirst τ R isLower_lowerWide f₁ hf₁
  let π₂ := lowerSecond τ R isLower_lowerWide f₂ hf₂
  obtain ⟨σ, hσ, -⟩ := (e upperShort.leftPart).exists_inverse (hbij _)
  have hσ' : ∀ z, σ (e upperShort.leftPart z) = z := fun z =>
    congrFun (congrArg (fun ρ => (ρ.toStarAlgHom : _ → _)) hσ) z
  let πₘ : (A.alg Iₘ).Elements →⋆ₐ[ℂ] (R.space →L[ℂ] R.space) :=
    ((R.upper _ isUpper_upperShort).comp (φ.left upperShort).toStarAlgHom).comp σ.toStarAlgHom
  have hπₘ : IsNormalMap fun x => πₘ x :=
    ((R.upper_normal _ isUpper_upperShort).comp (φ.left upperShort)).comp σ
  have hπ₁ : IsNormalMap fun x => π₁ x := isNormalMap_lowerFirst τ R _ f₁ hf₁
  have hπ₂ : IsNormalMap fun x => π₂ x := isNormalMap_lowerSecond τ R _ f₂ hf₂
  -- commutation with the outer pieces
  have hUL : ∀ a b, Commute (R.upper _ isUpper_upperShort a) (R.lower _ isLower_lowerShort b) :=
    fun a b => R.upper_lower_comm _ _ (by norm_num [upperShort, lowerShort])
      (by norm_num [upperShort, lowerShort]) a b
  let g₁ : Interval.Emb L₁ lowerShort.oriented := Interval.Emb.shift 2
    (by norm_num [L₁, lowerShort, BiInterval.oriented])
    (by norm_num [L₁, lowerShort, BiInterval.oriented])
  let g₂ : Interval.Emb R₂ lowerShort.oriented.reverse := Interval.Emb.shift (-2)
    (by norm_num [R₂, lowerShort, BiInterval.oriented, Interval.reverse])
    (by norm_num [R₂, lowerShort, BiInterval.oriented, Interval.reverse])
  have hL₁ : ∀ (l : Interval.Emb L₁ I₁), (∀ t, (l t : ℝ) = t) → ∀ x,
      π₁ (A.map l x) =
        lowerFirst τ R isLower_lowerShort g₁ (Interval.Emb.isPreserving_shift _ _ _) x :=
    fun l hl x => lowerFirst_incl τ R isLower_lowerShort isLower_lowerWide
      (by norm_num [lowerShort, lowerWide]) (by norm_num [lowerShort, lowerWide]) g₁ _ f₁ _ l
      (fun t => by show (l t : ℝ) + 2 = (t : ℝ) + 2; rw [hl]) x
  -- the copies agree with the middle on white intervals
  let wₘ : Interval.Emb W Iₘ := Interval.Emb.incl (by rw [hIlo]) (by rw [hIhi]; norm_num [W])
  let w₁ : Interval.Emb W I₁ := Interval.Emb.incl (by norm_num [W, I₁]) (by norm_num [W, I₁])
  have hagree₁ : ∀ z, π₁ (A.map w₁ z) = πₘ (A.map wₘ z) := fun z => by
    refine Eq.trans ?_ (upperLeft_white_first R φ e isUpper_upperShort hWw
      (by norm_num [W, upperShort]) hfirst σ hσ' wₘ (fun _ => rfl) z).symm
    exact (lowerFirst_incl τ R isLower_lowerWide isLower_lowerWide le_rfl le_rfl (f₁.comp w₁)
      (hf₁.comp (Interval.Emb.isPreserving_incl _ _)) f₁ hf₁ w₁ (fun _ => rfl) z).trans
      (lowerFirst_white τ R isLower_lowerWide hWw (by norm_num [W, lowerWide]) _ _
        (fun _ => rfl) z)
  let vₘ : Interval.Emb W.reverse Iₘ := Interval.Emb.incl
    (by rw [hIlo]; norm_num [W, Interval.reverse]) (by rw [hIhi]; norm_num [W, Interval.reverse])
  let v₂ : Interval.Emb W.reverse I₂ := Interval.Emb.incl
    (by norm_num [W, I₂, Interval.reverse]) (by norm_num [W, I₂, Interval.reverse])
  have hagree₂ : ∀ z, π₂ (A.map v₂ z) = πₘ (A.map vₘ z) := fun z => by
    refine Eq.trans ?_ (upperLeft_white_second R φ e isUpper_upperShort hWw
      (by norm_num [W, upperShort]) hsecond σ hσ' vₘ (fun _ => rfl) z).symm
    exact (lowerSecond_incl τ R isLower_lowerWide isLower_lowerWide le_rfl le_rfl (f₂.comp v₂)
      (hf₂.comp (Interval.Emb.isPreserving_incl _ _)) f₂ hf₂ v₂ (fun _ => rfl) z).trans
      (lowerSecond_white τ R isLower_lowerWide hWw (by norm_num [W, lowerWide]) _ _
        (fun t => (sub_eq_add_neg (t : ℝ) 2).symm) z)
  -- the first gluing
  let l₁ : Interval.Emb L₁ I₁ := Interval.Emb.incl (le_refl _) (by norm_num [L₁, I₁])
  obtain ⟨ρ, hρ, hρ₁, hρₘ⟩ := hA.exists_glue_right (I₁ := I₁) (I₂ := Iₘ) (K := K₁) (L := L₁)
    (M := W) π₁ hπ₁ πₘ (by rw [hIlo]; norm_num [I₁]) (by rw [hIlo]; norm_num [I₁]) rfl
    (by norm_num [I₁, K₁]) (by rw [hIhi]; norm_num [K₁]) rfl (by rw [hIlo]) (by rw [hIlo]) rfl
    l₁ (fun _ => rfl) w₁ (fun _ => rfl) wₘ (fun _ => rfl) hagree₁
    (fun x y => by
      rw [hL₁ l₁ (fun _ => rfl) x]
      exact (hUL _ _).symm)
  -- the second gluing
  let l₂ : Interval.Emb L₂ K₁ := Interval.Emb.incl (le_refl _) (by norm_num [L₂, K₁])
  let m₂ : Interval.Emb M₂ K₁ := Interval.Emb.incl (by norm_num [M₂, K₁]) (le_refl _)
  let m₂' : Interval.Emb M₂ I₂ := Interval.Emb.incl (le_refl _) (by norm_num [M₂, I₂])
  have hagreeM : ∀ z, ρ (A.map m₂ z) = π₂ (A.map m₂' z) := fun z => by
    let a : Interval.Emb M₂ W.reverse := Interval.Emb.incl
      (by norm_num [M₂, W, Interval.reverse]) (by norm_num [M₂, W, Interval.reverse])
    let b : Interval.Emb M₂ Iₘ := Interval.Emb.incl
      (by rw [hIlo]; norm_num [M₂]) (by rw [hIhi]; norm_num [M₂])
    rw [hρₘ M₂ m₂ b (fun _ => rfl) (fun _ => rfl) z, ← A.map_map_eq vₘ a b (fun _ => rfl),
      ← hagree₂, A.map_map_eq v₂ a m₂' (fun _ => rfl)]
  let cₘ : Interval.Emb Cₗ Iₘ := Interval.Emb.incl (by rw [hIlo]) (by rw [hIhi]; norm_num [Cₗ])
  have hmid : ∀ x y, Commute (π₂ y) (πₘ (A.map cₘ x)) := by
    intro x y
    let a : Interval.Emb W.reverse I₂ := v₂
    let b : Interval.Emb R₂ I₂ := Interval.Emb.incl (by norm_num [R₂, I₂]) (le_refl _)
    have hcov : a.range ∪ b.range = I₂.carrier := by
      rw [Interval.Emb.range_incl, Interval.Emb.range_incl, Interval.carrier]
      norm_num [W, R₂, I₂, Interval.reverse]
    refine (hA.commute_of_pieces a b hcov π₂ hπ₂ (T := Set.range fun x => πₘ (A.map cₘ x))
      ?_ ?_ ?_ y _ ⟨x, rfl⟩).symm
    · rintro _ ⟨x, rfl⟩
      exact ⟨star x, by simp only [A.map_star, map_star]⟩
    · rintro z _ ⟨x, rfl⟩
      rw [hagree₂]
      refine (show Commute (A.map cₘ x) (A.map vₘ z) from hA.locality cₘ vₘ ?_ x z).map πₘ
      rw [Interval.Emb.range_incl, Interval.Emb.range_incl, interior_Icc, interior_Icc]
      exact Set.disjoint_left.2 fun t ht ht' => by
        have h₁ : t < 1 / 2 := ht.2
        have h₂ : (1 / 2 : ℝ) < t := by
          have := ht'.1
          norm_num [W, Interval.reverse] at this ⊢
          exact this
        linarith
    · rintro z _ ⟨x, rfl⟩
      rw [lowerSecond_incl τ R isLower_lowerShort isLower_lowerWide
        (by norm_num [lowerShort, lowerWide]) (by norm_num [lowerShort, lowerWide]) g₂
        (Interval.Emb.isPreserving_shift _ _ _) f₂ hf₂ b (fun _ => rfl) z]
      exact hUL _ _
  obtain ⟨ρ', hρ', hρ'₁, hρ'₂⟩ := hA.exists_glue_right (I₁ := K₁) (I₂ := I₂) (K := K₂) (L := L₂)
    (M := M₂) ρ hρ π₂ (by norm_num [K₁, I₂]) (by norm_num [K₁, I₂]) rfl
    (by norm_num [K₁, K₂]) (by norm_num [K₂, I₂]) rfl rfl rfl rfl
    l₂ (fun _ => rfl) m₂ (fun _ => rfl) m₂' (fun _ => rfl) hagreeM
    (fun x y => by
      let a : Interval.Emb L₁ L₂ := Interval.Emb.incl (le_refl _) (by norm_num [L₁, L₂])
      let b : Interval.Emb Cₗ L₂ := Interval.Emb.incl (by norm_num [Cₗ, L₂]) (le_refl _)
      have hcov : a.range ∪ b.range = L₂.carrier := by
        rw [Interval.Emb.range_incl, Interval.Emb.range_incl, Interval.carrier]
        norm_num [L₁, Cₗ, L₂]
      refine (hA.commute_of_pieces a b hcov (ρ.comp (A.mapHom l₂ (fun _ _ h => h)))
        (hρ.comp (A.normalMapHom l₂ (fun _ _ h => h))) (T := Set.range fun y => π₂ y)
        ?_ ?_ ?_ x _ ⟨y, rfl⟩).symm
      · rintro _ ⟨y, rfl⟩
        exact ⟨star y, map_star π₂ y⟩
      · rintro z _ ⟨y, rfl⟩
        let k : Interval.Emb I₁ K₁ := Interval.Emb.incl (le_refl _) (by norm_num [I₁, K₁])
        show Commute (π₂ y) (ρ (A.map l₂ (A.map a z)))
        rw [A.map_map_eq l₂ a (k.comp l₁) (fun _ => rfl), A.map_comp, hρ₁ k (fun _ => rfl)]
        exact (commute_lowerFirst_lowerSecond τ R _ f₁ hf₁ f₂ hf₂ _ y).symm
      · rintro z _ ⟨y, rfl⟩
        let k : Interval.Emb Cₗ K₁ := Interval.Emb.incl (by norm_num [Cₗ, K₁])
          (by norm_num [Cₗ, K₁])
        show Commute (π₂ y) (ρ (A.map l₂ (A.map b z)))
        rw [A.map_map_eq l₂ b k (fun _ => rfl), hρₘ Cₗ k cₘ (fun _ => rfl) (fun _ => rfl)]
        exact hmid z y)
  -- restriction to the whole
  let j : Interval.Emb whole K₂ := Interval.Emb.incl (by norm_num [whole, K₂]) (le_refl _)
  let π : (A.alg whole).Elements →⋆ₐ[ℂ] (R.space →L[ℂ] R.space) :=
    ρ'.comp (A.mapHom j fun _ _ h => h)
  have hπ : IsNormalMap fun x => π x := hρ'.comp (A.normalMapHom j fun _ _ h => h)
  let k₁₂ : Interval.Emb K₁ K₂ := Interval.Emb.incl (le_refl _) (by norm_num [K₁, K₂])
  -- the left third
  let o₁ : Interval.Emb outerLeft BiInterval.standard.reverse.oriented := Interval.Emb.shift 2
    (by norm_num [outerLeft, BiInterval.standard, BiInterval.reverse, BiInterval.oriented])
    (by norm_num [outerLeft, BiInterval.standard, BiInterval.reverse, BiInterval.oriented])
  have hleft : ∀ x, π (A.map leftIncl x) = R.lower _ BiInterval.isLower_standard_reverse
      (τ.first _ (A.map o₁ x)) := fun x => by
    let a : Interval.Emb outerLeft I₁ := Interval.Emb.incl (by norm_num [outerLeft, I₁])
      (by norm_num [outerLeft, I₁])
    let k : Interval.Emb I₁ K₁ := Interval.Emb.incl (le_refl _) (by norm_num [I₁, K₁])
    show ρ' (A.map j (A.map leftIncl x)) = _
    rw [A.map_map_eq j leftIncl (k₁₂.comp (k.comp a)) (fun _ => rfl), A.map_comp,
      hρ'₁ k₁₂ (fun _ => rfl), A.map_comp, hρ₁ k (fun _ => rfl)]
    exact lowerFirst_incl τ R BiInterval.isLower_standard_reverse isLower_lowerWide
      (by norm_num [BiInterval.standard, BiInterval.reverse, lowerWide])
      (by norm_num [BiInterval.standard, BiInterval.reverse, lowerWide]) o₁
      (Interval.Emb.isPreserving_shift _ _ _) f₁ hf₁ a (fun _ => rfl) x
  -- the right third
  let o₂ : Interval.Emb outerRight BiInterval.standard.reverse.oriented.reverse :=
    Interval.Emb.shift (-2)
      (by norm_num [outerRight, BiInterval.standard, BiInterval.reverse, BiInterval.oriented,
        Interval.reverse])
      (by norm_num [outerRight, BiInterval.standard, BiInterval.reverse, BiInterval.oriented,
        Interval.reverse])
  have hright : ∀ y, π (A.map rightIncl y) = R.lower _ BiInterval.isLower_standard_reverse
      (τ.second _ (A.map o₂ y)) := fun y => by
    let a : Interval.Emb outerRight I₂ := Interval.Emb.incl (by norm_num [outerRight, I₂])
      (by norm_num [outerRight, I₂])
    let k : Interval.Emb outerRight K₂ := Interval.Emb.incl (by norm_num [outerRight, K₂])
      (le_refl _)
    show ρ' (A.map j (A.map rightIncl y)) = _
    rw [A.map_map_eq j rightIncl k (fun _ => rfl),
      hρ'₂ outerRight k a (fun _ => rfl) (fun _ => rfl)]
    exact lowerSecond_incl τ R BiInterval.isLower_standard_reverse isLower_lowerWide
      (by norm_num [BiInterval.standard, BiInterval.reverse, lowerWide])
      (by norm_num [BiInterval.standard, BiInterval.reverse, lowerWide]) o₂
      (Interval.Emb.isPreserving_shift _ _ _) f₂ hf₂ a (fun _ => rfl) y
  -- the middle third
  have hmiddle : ∀ z, π (A.map middleIncl (e BiInterval.standard.leftPart z)) =
      R.upper _ BiInterval.isUpper_standard (φ.left _ z) := fun z => by
    let i : BiInterval.Emb BiInterval.standard.leftPart upperShort.leftPart :=
      BiInterval.Emb.incl (by norm_num [BiInterval.standard, BiInterval.leftPart, upperShort])
        le_rfl
    have hG₁ : upperShort.leftPart.mirrorWhite.lo ≤
        BiInterval.standard.leftPart.mirrorWhite.lo := by
      norm_num [BiInterval.standard, BiInterval.leftPart, BiInterval.mirrorWhite, upperShort]
    have hG₂ : BiInterval.standard.leftPart.mirrorWhite.hi ≤
        upperShort.leftPart.mirrorWhite.hi := by
      norm_num [BiInterval.standard, BiInterval.leftPart, BiInterval.mirrorWhite, upperShort]
    let G : BiInterval.Emb BiInterval.standard.leftPart.mirrorWhite
        upperShort.leftPart.mirrorWhite :=
      BiInterval.Emb.incl hG₁ hG₂
    let a : Interval.Emb middle Iₘ := Interval.Emb.incl
      (by rw [middle_lo, hIlo]; norm_num) (by rw [middle_hi, hIhi]; norm_num)
    let k : Interval.Emb middle K₁ := Interval.Emb.incl
      (by rw [middle_lo]; norm_num [K₁]) (by rw [middle_hi])
    have h₁ : A.map a (e BiInterval.standard.leftPart z) =
        e upperShort.leftPart (r.map i z) := by
      rw [hnat i G (fun x x' _ => ⟨fun h => h, fun h => h⟩) z]
      exact A.map_congr (fun t => (BiInterval.Emb.coe_oriented_incl
        (I := BiInterval.standard.leftPart.mirrorWhite)
        (J := upperShort.leftPart.mirrorWhite) rfl hG₁ hG₂ t).symm) _
    have key : ∀ x : (A.alg middle).Elements, π (A.map middleIncl x) = πₘ (A.map a x) :=
      fun x => by
        show ρ' (A.map j (A.map middleIncl x)) = _
        rw [A.map_map_eq j middleIncl (k₁₂.comp k) (fun _ => rfl), A.map_comp,
          hρ'₁ k₁₂ (fun _ => rfl), hρₘ middle k a (fun _ => rfl) (fun _ => rfl)]
    refine (key _).trans ((congrArg πₘ h₁).trans ?_)
    show R.upper _ _ (φ.left _ (σ _)) = _
    rw [hσ', ← upperLeft_incl R φ isUpper_upperShort isUpper_upperLong le_rfl
      (by norm_num [upperShort, upperLong]), ← upperLeft_incl R φ BiInterval.isUpper_standard
      isUpper_upperLong (by norm_num [BiInterval.standard, upperLong]) le_rfl, ← r.map_comp]
    rfl
  -- everything commutes with the right part of the upper half
  let S₀ : Set (R.space →L[ℂ] R.space) :=
    Set.range fun y => R.upper _ BiInterval.isUpper_standard (φ.right _ y)
  have hS₀ : ∀ t ∈ S₀, star t ∈ S₀ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨star y, by simp only [map_star]⟩
  have hup : ∀ a b, Commute (R.upper _ BiInterval.isUpper_standard a)
      (R.lower _ BiInterval.isLower_standard_reverse b) := fun a b =>
    R.upper_lower_comm _ _ (by norm_num [BiInterval.standard, BiInterval.reverse])
      (by norm_num [BiInterval.standard, BiInterval.reverse]) a b
  have hS : ∀ x, ∀ t ∈ S₀, Commute t (π x) := by
    let P : Interval := ⟨-3, 1, by norm_num⟩
    let p : Interval.Emb P whole := Interval.Emb.incl (le_refl _) (show (1 : ℝ) ≤ 3 by norm_num)
    let pl : Interval.Emb outerLeft P :=
      Interval.Emb.incl (le_refl _) (show (-1 : ℝ) ≤ 1 by norm_num)
    let pm : Interval.Emb middle P :=
      Interval.Emb.incl (by rw [middle_lo]; norm_num [P]) (by rw [middle_hi])
    have hcov : pl.range ∪ pm.range = P.carrier := by
      rw [Net.range_eq_Icc_of_forall_eq pl (fun _ => rfl),
        Net.range_eq_Icc_of_forall_eq pm (fun _ => rfl), middle_lo, middle_hi, Interval.carrier]
      norm_num [outerLeft, P]
    have hcov' : p.range ∪ rightIncl.range = whole.carrier := by
      rw [Net.range_eq_Icc_of_forall_eq p (fun _ => rfl),
        Net.range_eq_Icc_of_forall_eq rightIncl (fun _ => rfl), Interval.carrier]
      norm_num [outerRight, P, whole]
    refine hA.commute_of_pieces p rightIncl hcov' π hπ hS₀ ?_ ?_
    · refine hA.commute_of_pieces pl pm hcov (π.comp (A.mapHom p fun _ _ h => h))
        (hπ.comp (A.normalMapHom p fun _ _ h => h)) hS₀ ?_ ?_
      · rintro x _ ⟨y, rfl⟩
        show Commute _ (π (A.map p (A.map pl x)))
        rw [A.map_map_eq p pl leftIncl (fun _ => rfl), hleft]
        exact hup _ _
      · rintro x _ ⟨y, rfl⟩
        show Commute _ (π (A.map p (A.map pm x)))
        rw [A.map_map_eq p pm middleIncl (fun _ => rfl)]
        obtain ⟨z, rfl⟩ := (hbij BiInterval.standard.leftPart).2 x
        rw [hmiddle]
        exact ((φ.commute_left_right_standard z y).map (R.upper _ BiInterval.isUpper_standard)).symm
    · rintro x _ ⟨y, rfl⟩
      rw [hright]
      exact hup _ _
  refine ⟨π, hπ, hmiddle, le_antisymm ?_ ?_, fun x hx => ?_⟩
  · -- the outer thirds act in the lower half
    refine generated_le ?_
    have hsurj := (BicolouredNet.identity T).map_flip_surjective BiInterval.standard
    have hlow : ∀ b, R.lower _ BiInterval.isLower_standard_reverse b ∈
        R.toBimodule.rightCommutant.commutant := fun b => by
      obtain ⟨y, rfl⟩ := hsurj b
      refine mem_commutant_iff.2 fun g hg => ?_
      exact Bimodule.mem_rightCommutant.1 hg y
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · show π (A.map leftIncl x) ∈ _
      exact hleft x ▸ hlow _
    · show π (A.map rightIncl y) ∈ _
      exact hright y ▸ hlow _
  · -- and generate it
    intro w hw
    rw [← commutant_commutant (generated _), mem_commutant_iff]
    intro g hg
    refine mem_commutant_iff.1 hw g (Bimodule.mem_rightCommutant.2 fun y => ?_)
    rw [mem_commutant_generated_iff] at hg
    have hg' : ∀ t ∈ ({g, star g} : Set _),
        ∀ v ∈ Set.range (fun x => π (A.map leftIncl x)) ∪
          Set.range (fun y => π (A.map rightIncl y)), Commute t v := by
      rintro t (rfl | rfl) v hv
      · exact (hg v hv).1.symm
      · have h := congrArg star (hg v hv).2
        rw [star_mul, star_mul, star_star] at h
        exact h
    refine (τ.commute_of_factors _ (R.lower _ BiInterval.isLower_standard_reverse)
      (R.lower_normal _ _) (S := {g, star g}) ?_ ?_ ?_ _ g (by simp)).eq
    · rintro t (rfl | rfl) <;> simp
    · intro x t ht
      obtain ⟨x', rfl⟩ : ∃ x', A.map o₁ x' = x := by
        let o : Interval.Emb BiInterval.standard.reverse.oriented outerLeft :=
          Interval.Emb.shift (-2)
            (by norm_num [outerLeft, BiInterval.standard, BiInterval.reverse, BiInterval.oriented])
            (by norm_num [outerLeft, BiInterval.standard, BiInterval.reverse, BiInterval.oriented])
        refine ⟨A.map o x, (A.map_map_eq o₁ o (Interval.Emb.id _) (fun t => ?_) x).trans
          (A.map_id _ x)⟩
        show (t : ℝ) + -2 + 2 = t
        ring
      exact hleft x' ▸ hg' t ht _ (.inl ⟨x', rfl⟩)
    · intro y t ht
      obtain ⟨y', rfl⟩ : ∃ y', A.map o₂ y' = y := by
        let o : Interval.Emb BiInterval.standard.reverse.oriented.reverse outerRight :=
          Interval.Emb.shift 2
            (by norm_num [outerRight, BiInterval.standard, BiInterval.reverse,
              BiInterval.oriented, Interval.reverse])
            (by norm_num [outerRight, BiInterval.standard, BiInterval.reverse,
              BiInterval.oriented, Interval.reverse])
        refine ⟨A.map o y, (A.map_map_eq o₂ o (Interval.Emb.id _) (fun t => ?_) y).trans
          (A.map_id _ y)⟩
        show (t : ℝ) + 2 + -2 = t
        ring
      exact hright y' ▸ hg' t ht _ (.inr ⟨y', rfl⟩)
  · -- what commutes with the middle third commutes with the upper half
    have hgen := (φ.generate BiInterval.standard).2 (subset_generated _)
    have hst : ∀ t ∈ ({π x, star (π x)} : Set _), star t ∈ ({π x, star (π x)} : Set _) := by
      rintro t (rfl | rfl) <;> simp
    have hx' : ∀ y, Commute (star x) (A.map middleIncl y) := fun y => by
      simpa [A.map_star] using (hx (star y)).star_star
    refine Bimodule.mem_leftCommutant.2 fun a => ?_
    refine ((mem_ofCommutant_of_star_mem hst).1 (IsNormalMap.apply_mem_of_generators hgen
      (R.upper _ BiInterval.isUpper_standard) (R.upper_normal _ _) _ ?_ a) (π x) (by simp))
    rintro _ (⟨z, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨φ.left _ z, rfl, (mem_ofCommutant_of_star_mem hst).2 ?_⟩
      rintro t (rfl | rfl)
      · rw [← hmiddle]
        exact ((hx _).map π).eq
      · rw [← hmiddle, ← map_star]
        exact ((hx' _).map π).eq
    · refine ⟨φ.right _ y, rfl, (mem_ofCommutant_of_star_mem hst).2 ?_⟩
      rintro t (rfl | rfl)
      · exact (hS x _ ⟨y, rfl⟩).symm.eq
      · rw [← map_star]
        exact (hS (star x) _ ⟨y, rfl⟩).symm.eq

end Saddle

end ConformalNet
