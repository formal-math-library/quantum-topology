import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.Lemmas.ConformalNet.Gluing

/-!
# The pieces of the representation on a counit sector

Let `R` be a sector from the composite of an evaluation defect `r` and a defect `r'` to the
identity defect of `T = A ⊗ Aᵒᵖ`. The lower intervals give representations of `A` on the two
copies of the lower half and the upper intervals, through `r`, one of `A` on the upper left part
doubled at the colour change; on the two copies of a white interval these agree.

## Main results

* `ConformalNet.Saddle.lowerFirst`, `ConformalNet.Saddle.lowerSecond`: the two copies below.
* `ConformalNet.Saddle.lowerFirst_white`, `ConformalNet.Saddle.lowerSecond_white`,
  `ConformalNet.Saddle.upperLeft_white_first`, `ConformalNet.Saddle.upperLeft_white_second`:
  their values on white intervals.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- An inclusion of bicoloured intervals with one orientation, read between oriented segments,
keeps the coordinate. -/
theorem BiInterval.Emb.coe_oriented_incl {I J : BiInterval} (hp : I.positive = J.positive)
    (h₁ : J.lo ≤ I.lo) (h₂ : I.hi ≤ J.hi) (t : I.oriented.carrier) :
    ((BiInterval.Emb.incl (I := I) (J := J) h₁ h₂).oriented t : ℝ) = t := by
  show J.sign * (I.sign * (t : ℝ)) = t
  rw [show J.sign = I.sign by simp [BiInterval.sign, hp]]
  exact I.sign_mul_sign_mul t

namespace Saddle

variable {A T : Net} (τ : Net.TensorProduct A A.reverse T) {FG : BicolouredNet T T}
  (R : Sector FG (BicolouredNet.identity T))

/-- The first copy of the white half continued below, on an interval of the lower half. -/
def lowerFirst {K : BiInterval} (hK : K.IsLower) {I : Interval} (f : Interval.Emb I K.oriented)
    (hf : f.IsPreserving) : (A.alg I).Elements →⋆ₐ[ℂ] (R.space →L[ℂ] R.space) :=
  ((R.lower K hK).comp (τ.first K.oriented).toStarAlgHom).comp (A.mapHom f hf)

/-- The second copy of the white half continued below, on an interval of the lower half. -/
def lowerSecond {K : BiInterval} (hK : K.IsLower) {I : Interval}
    (f : Interval.Emb I K.oriented.reverse) (hf : f.IsPreserving) :
    (A.alg I).Elements →⋆ₐ[ℂ] (R.space →L[ℂ] R.space) :=
  ((R.lower K hK).comp (τ.second K.oriented).toStarAlgHom).comp (A.mapHom f hf)

variable {K K' : BiInterval} {I I' : Interval}

/-- The first copy is normal. -/
theorem isNormalMap_lowerFirst (hK : K.IsLower) (f : Interval.Emb I K.oriented)
    (hf : f.IsPreserving) : IsNormalMap fun x => lowerFirst τ R hK f hf x :=
  ((R.lower_normal K hK).comp (τ.first K.oriented)).comp (A.normalMapHom f hf)

/-- The second copy is normal. -/
theorem isNormalMap_lowerSecond (hK : K.IsLower) (f : Interval.Emb I K.oriented.reverse)
    (hf : f.IsPreserving) : IsNormalMap fun x => lowerSecond τ R hK f hf x :=
  ((R.lower_normal K hK).comp (τ.second K.oriented)).comp (A.normalMapHom f hf)

/-- The two copies commute. -/
theorem commute_lowerFirst_lowerSecond (hK : K.IsLower) (f : Interval.Emb I K.oriented)
    (hf : f.IsPreserving) (g : Interval.Emb I' K.oriented.reverse) (hg : g.IsPreserving)
    (x : (A.alg I).Elements) (y : (A.alg I').Elements) :
    Commute (lowerFirst τ R hK f hf x) (lowerSecond τ R hK g hg y) :=
  (τ.commute_first_second K.oriented (A.map f x) (A.map g y)).map (R.lower K hK)

/-- The first copy restricts along inclusions. -/
theorem lowerFirst_incl (hK : K.IsLower) (hK' : K'.IsLower) (h₁ : K'.lo ≤ K.lo)
    (h₂ : K.hi ≤ K'.hi) (f : Interval.Emb I K.oriented) (hf : f.IsPreserving)
    (f' : Interval.Emb I' K'.oriented) (hf' : f'.IsPreserving) (k : Interval.Emb I I')
    (h : ∀ t, (f' (k t) : ℝ) = f t) (x : (A.alg I).Elements) :
    lowerFirst τ R hK' f' hf' (A.map k x) = lowerFirst τ R hK f hf x := by
  have hp : K.positive = K'.positive := hK.1.trans hK'.1.symm
  show R.lower K' hK' (τ.first _ (A.map f' (A.map k x))) = _
  rw [A.map_map_eq f' k (((BiInterval.Emb.incl h₁ h₂).oriented).comp f)
      (fun t => (h t).trans (BiInterval.Emb.coe_oriented_incl hp h₁ h₂ _).symm),
    A.map_comp, ← τ.map_first]
  exact R.lower_incl hK hK' h₁ h₂ _

/-- The second copy restricts along inclusions. -/
theorem lowerSecond_incl (hK : K.IsLower) (hK' : K'.IsLower) (h₁ : K'.lo ≤ K.lo)
    (h₂ : K.hi ≤ K'.hi) (f : Interval.Emb I K.oriented.reverse) (hf : f.IsPreserving)
    (f' : Interval.Emb I' K'.oriented.reverse) (hf' : f'.IsPreserving) (k : Interval.Emb I I')
    (h : ∀ t, (f' (k t) : ℝ) = f t) (x : (A.alg I).Elements) :
    lowerSecond τ R hK' f' hf' (A.map k x) = lowerSecond τ R hK f hf x := by
  have hp : K.positive = K'.positive := hK.1.trans hK'.1.symm
  show R.lower K' hK' (τ.second _ (A.map f' (A.map k x))) = _
  rw [A.map_map_eq f' k (((BiInterval.Emb.incl h₁ h₂).oriented.reverse).comp f) (fun t => by
      show _ = -(((BiInterval.Emb.incl h₁ h₂).oriented _ : ℝ))
      rw [h t, BiInterval.Emb.coe_oriented_incl hp h₁ h₂, neg_neg]),
    A.map_comp]
  refine (congrArg (R.lower K' hK') ?_).trans (R.lower_incl hK hK' h₁ h₂ _)
  exact (τ.map_second (BiInterval.Emb.incl h₁ h₂).oriented (A.map f x)).symm

/-- The first copy on a white interval is the white action. -/
theorem lowerFirst_white (hK : K.IsLower) {W : Interval} (hW : W.IsWhite)
    (h : K.lo ≤ -2 - W.hi) (f : Interval.Emb W K.oriented) (hf : f.IsPreserving)
    (hft : ∀ t, (f t : ℝ) = t + 2) (x : (A.alg W).Elements) :
    lowerFirst τ R hK f hf x = R.white W hW (τ.first W x) := by
  refine Eq.trans ?_ (R.lower_white hW hK h (τ.first W x))
  show R.lower K hK (τ.first _ (A.map f x)) = R.lower K hK (T.map _ (τ.first W x))
  rw [τ.map_first]
  refine congrArg (fun z => R.lower K hK (τ.first _ z)) (A.map_congr (fun t => ?_) x)
  show _ = K.sign * ((-2 : ℝ) - t)
  rw [hft, BiInterval.sign, hK.1]
  simp only [Bool.false_eq_true, if_false]
  ring

/-- The second copy on the mirror image of a white interval is the white action. -/
theorem lowerSecond_white (hK : K.IsLower) {W : Interval} (hW : W.IsWhite)
    (h : K.lo ≤ -2 - W.hi) (f : Interval.Emb W.reverse K.oriented.reverse) (hf : f.IsPreserving)
    (hft : ∀ t, (f t : ℝ) = t - 2) (y : (A.alg W.reverse).Elements) :
    lowerSecond τ R hK f hf y = R.white W hW (τ.second W y) := by
  refine Eq.trans ?_ (R.lower_white hW hK h (τ.second W y))
  show R.lower K hK (τ.second _ (A.map f y)) = R.lower K hK (T.map _ (τ.second W y))
  refine Eq.trans ?_ (congrArg (R.lower K hK) (τ.map_second _ y).symm)
  refine congrArg (fun z => R.lower K hK (τ.second _ z)) (A.map_congr (fun t => ?_) y)
  show _ = -(K.sign * ((-2 : ℝ) - -(t : ℝ)))
  rw [hft, BiInterval.sign, hK.1]
  simp only [Bool.false_eq_true, if_false]
  ring

variable {τ} {r : BicolouredNet T Net.trivial} {r' : BicolouredNet Net.trivial T}
    (φ : BicolouredNet.Fusion r r' FG)

/-- The left part of an upper interval restricts along inclusions. -/
theorem upperLeft_incl {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper) (h₁ : J.lo ≤ I.lo)
    (h₂ : I.hi ≤ J.hi) (z : (r.alg I.leftPart).Elements) :
    R.upper J hJ
        (φ.left J
          (r.map (BiInterval.Emb.incl (I := I.leftPart) (J := J.leftPart) h₁ le_rfl) z)) =
      R.upper I hI (φ.left I z) := by
  rw [φ.left_natural (BiInterval.Emb.incl h₁ h₂) _
    fun x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩]
  exact R.upper_incl hI hJ h₁ h₂ _

variable (e : ∀ J : BiInterval,
  NormalStarAlgHom (r.alg J).alg ((BicolouredNet.identity A).alg J.mirrorWhite).alg)

/-- The left part of an upper interval on a white interval, first copy. -/
theorem upperLeft_white_first {I : BiInterval} (hI : I.IsUpper) {W : Interval} (hW : W.IsWhite)
    (h : I.lo ≤ W.lo) (hfirst : ∀ {K : Interval} {J : BiInterval} (g : BiInterval.WhiteEmb K J)
      (g' : BiInterval.WhiteEmb K J.mirrorWhite), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ z x, τ.iso K z = leftFactor _ x →
          e J (r.white g z) = (BicolouredNet.identity A).white g' x)
    (σ : NormalStarAlgHom ((BicolouredNet.identity A).alg I.leftPart.mirrorWhite).alg
      (r.alg I.leftPart).alg) (hσ : ∀ z, σ (e I.leftPart z) = z)
    (k : Interval.Emb W I.leftPart.mirrorWhite.oriented) (hk : ∀ t, (k t : ℝ) = t)
    (x : (A.alg W).Elements) :
    R.upper I hI (φ.left I (σ (A.map k x))) = R.white W hW (τ.first W x) := by
  let g : BiInterval.WhiteEmb W I.leftPart := BiInterval.WhiteEmb.incl h hW.2
  let g' : BiInterval.WhiteEmb W I.leftPart.mirrorWhite := BiInterval.WhiteEmb.incl h hW.2
  have he : A.map k x = e I.leftPart (r.white g (τ.first W x)) := by
    rw [hfirst g g' (fun _ => rfl) _ x (τ.iso_first W x)]
    refine A.map_congr (fun t => ?_) x
    show _ = I.leftPart.mirrorWhite.sign * (t : ℝ)
    rw [hk, BiInterval.sign]
    simp [BiInterval.mirrorWhite, BiInterval.leftPart, hI.1]
  rw [he, hσ, φ.left_white (BiInterval.WhiteEmb.incl h hW.2) g fun _ => rfl]
  exact R.upper_white hW hI h _

/-- The left part of an upper interval on a white interval, second copy. -/
theorem upperLeft_white_second {I : BiInterval} (hI : I.IsUpper) {W : Interval} (hW : W.IsWhite)
    (h : I.lo ≤ W.lo) (hsecond : ∀ {K : Interval} {J : BiInterval} (g : BiInterval.WhiteEmb K J)
      (g' : BiInterval.BlackEmb K.reverse J.mirrorWhite),
      (∀ u : K.reverse.carrier,
        (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
        ∀ z y, τ.iso K z = rightFactor _ y →
          e J (r.white g z) = (BicolouredNet.identity A).black g' y)
    (σ : NormalStarAlgHom ((BicolouredNet.identity A).alg I.leftPart.mirrorWhite).alg
      (r.alg I.leftPart).alg) (hσ : ∀ z, σ (e I.leftPart z) = z)
    (k : Interval.Emb W.reverse I.leftPart.mirrorWhite.oriented) (hk : ∀ t, (k t : ℝ) = t)
    (y : (A.alg W.reverse).Elements) :
    R.upper I hI (φ.left I (σ (A.map k y))) = R.white W hW (τ.second W y) := by
  let g : BiInterval.WhiteEmb W I.leftPart := BiInterval.WhiteEmb.incl h hW.2
  let g' : BiInterval.BlackEmb W.reverse I.leftPart.mirrorWhite :=
    BiInterval.BlackEmb.incl (neg_pos.2 hW.2) (neg_le_neg h)
  have he : A.map k y = e I.leftPart (r.white g (τ.second W y)) := by
    rw [hsecond g g' (fun u => (neg_neg (u : ℝ)).symm) _ y (τ.iso_second W y)]
    refine A.map_congr (fun t => ?_) y
    show _ = I.leftPart.mirrorWhite.sign * (t : ℝ)
    rw [hk, BiInterval.sign]
    simp [BiInterval.mirrorWhite, BiInterval.leftPart, hI.1]
  rw [he, hσ, φ.left_white (BiInterval.WhiteEmb.incl h hW.2) g fun _ => rfl]
  exact R.upper_white hW hI h _

end Saddle

end ConformalNet
