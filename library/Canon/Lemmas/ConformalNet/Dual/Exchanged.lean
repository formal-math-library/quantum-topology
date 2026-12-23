/-
Defects with the colours exchanged.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.ConformalNet.Dual.DefectIso

/-!
# Defects with the colours exchanged

A bicoloured interval with its two colours exchanged has as coordinate the negative of the old
one, so the orientation bit changes. A defect from `A` to `B` thus gives one from `B` to `A`, with
the same values.

## Main definitions

* `ConformalNet.BiInterval.exchanged`: the bicoloured interval with the colours exchanged.
* `ConformalNet.BicolouredNet.exchanged`: the defect in the other direction.
* `ConformalNet.BicolouredNet.identityExchanged`: an identity defect exchanged is that identity
defect.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

/-- The same oriented interval with the colours exchanged. -/
def exchanged (I : BiInterval) : BiInterval :=
  ⟨⟨-I.hi, -I.lo, neg_lt_neg I.lt⟩, neg_lt_zero.2 I.hi_pos, neg_pos.2 I.lo_neg, !I.positive⟩

variable {I J : BiInterval} {K : Interval}

/-- An embedding, read with the colours exchanged. -/
def Emb.exchanged (f : Emb I J) : Emb I.exchanged J.exchanged :=
  ⟨f.toEmb.reverse, by
    obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    refine ⟨ε, hε, fun x hx => ?_⟩
    show -(f.toFun ⟨-(x : ℝ), _⟩ : ℝ) = x
    rw [hf _ (by rwa [abs_neg]), neg_neg]⟩

/-- A white interval becomes black when the colours are exchanged. -/
def WhiteEmb.exchanged (g : WhiteEmb K I) : BlackEmb K I.exchanged :=
  ⟨I.toInterval.flip.comp g.toEmb, fun x => neg_pos.2 (g.neg x)⟩

/-- A black interval becomes white when the colours are exchanged. -/
def BlackEmb.exchanged (g : BlackEmb K I) : WhiteEmb K I.exchanged :=
  ⟨I.toInterval.flip.comp g.toEmb, fun x => neg_lt_zero.2 (g.pos x)⟩

/-- Exchanging colours keeps orientations. -/
theorem Emb.isPreserving_exchanged (f : Emb I J) : f.exchanged.IsPreserving ↔ f.IsPreserving := by
  show (!I.positive) = (!J.positive) ↔ I.positive = J.positive
  cases I.positive <;> cases J.positive <;> simp

/-- The sign changes when the colours are exchanged. -/
theorem sign_exchanged (I : BiInterval) : I.exchanged.sign = -I.sign := by
  cases h : I.positive <;> simp [sign, exchanged, h]

private theorem isPreserving_flip_comp (g : Interval.Emb K I.toInterval) :
    ((I.toInterval.flip.comp g).IsPreserving ↔ I.exchanged.positive) ↔
      (g.IsPreserving ↔ I.positive) := by
  rw [Interval.Emb.isPreserving_comp,
    iff_false_intro (show ¬ I.toInterval.flip.IsPreserving from fun h =>
      lt_asymm (h (Interval.Emb.lo_lt_hi I.toInterval)) (neg_lt_neg I.lt))]
  show ((False ↔ g.IsPreserving) ↔ (!I.positive) = true) ↔ _
  cases I.positive <;> simp

/-- Exchanging colours keeps orientations of white intervals. -/
theorem WhiteEmb.isPreserving_exchanged (g : WhiteEmb K I) :
    g.exchanged.IsPreserving ↔ g.IsPreserving := isPreserving_flip_comp g.toEmb

/-- Exchanging colours keeps orientations of black intervals. -/
theorem BlackEmb.isPreserving_exchanged (g : BlackEmb K I) :
    g.exchanged.IsPreserving ↔ g.IsPreserving := isPreserving_flip_comp g.toEmb

/-- Exchanging colours keeps identities. -/
theorem Emb.exchanged_id (I : BiInterval) : (Emb.id I).exchanged = Emb.id I.exchanged :=
  Emb.ext (funext fun x => Subtype.ext (neg_neg (x : ℝ)))

/-- Exchanging colours keeps composites. -/
theorem Emb.exchanged_comp {L : BiInterval} (g : Emb J L) (f : Emb I J) :
    (g.comp f).exchanged = g.exchanged.comp f.exchanged :=
  Emb.ext (funext fun _ => Subtype.ext (congrArg (fun u => -(g.toFun u : ℝ))
    (Subtype.ext (neg_neg _).symm)))

/-- A white interval carried along, with the colours exchanged. -/
theorem Emb.exchanged_compWhite (f : Emb I J) (g : WhiteEmb K I) :
    (f.compWhite g).exchanged = f.exchanged.compBlack g.exchanged :=
  BlackEmb.ext (funext fun _ => Subtype.ext (congrArg (fun u => -(f.toFun u : ℝ))
    (Subtype.ext (neg_neg _).symm)))

/-- A black interval carried along, with the colours exchanged. -/
theorem Emb.exchanged_compBlack (f : Emb I J) (g : BlackEmb K I) :
    (f.compBlack g).exchanged = f.exchanged.compWhite g.exchanged :=
  WhiteEmb.ext (funext fun _ => Subtype.ext (congrArg (fun u => -(f.toFun u : ℝ))
    (Subtype.ext (neg_neg _).symm)))

end BiInterval

variable {A B : Net}

namespace BicolouredNet

/-- The defect in the other direction: the same algebras, with the colours exchanged. -/
def exchanged (D : BicolouredNet A B) : BicolouredNet B A where
  alg I := D.alg I.exchanged
  map f := D.map f.exchanged
  white g := D.black g.exchanged
  black g := D.white g.exchanged
  map_oriented f := by
    rw [← f.isPreserving_exchanged]
    exact D.map_oriented _
  white_oriented g := by
    rw [← g.isPreserving_exchanged]
    exact D.black_oriented _
  black_oriented g := by
    rw [← g.isPreserving_exchanged]
    exact D.white_oriented _
  map_injective f := D.map_injective f.exchanged
  map_id I x := by
    rw [BiInterval.Emb.exchanged_id]
    exact D.map_id _ x
  map_comp g f x := by
    rw [BiInterval.Emb.exchanged_comp]
    exact D.map_comp _ _ x
  white_comp g f x := D.black_comp g.exchanged f x
  black_comp g f x := D.white_comp g.exchanged f x
  map_white f g x := by
    rw [BiInterval.Emb.exchanged_compWhite]
    exact D.map_black _ _ x
  map_black f g x := by
    rw [BiInterval.Emb.exchanged_compBlack]
    exact D.map_white _ _ x

/-- The oriented segment does not see the colours. -/
def orientedExchanged (I : BiInterval) : Interval.Emb I.exchanged.oriented I.oriented :=
  Interval.Emb.incl (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged, h])
    (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged, h])

/-- An identity defect with the colours exchanged is that identity defect. -/
def identityExchanged (A : Net) : DefectIso (identity A).exchanged (identity A) where
  hom I := ((A.isOrientedHom (orientedExchanged I)).toNormalStarAlgHom
    (Interval.Emb.isPreserving_incl _ _))
  bijective I := Function.bijective_iff_has_inverse.2
    ⟨A.map (Interval.Emb.incl (I := I.oriented) (J := I.exchanged.oriented)
      (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged, h])
      (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged, h])),
      fun x => (A.map_map_eq _ _ (Interval.Emb.id _) (fun _ => rfl) x).trans (A.map_id _ x),
      fun x => (A.map_map_eq _ _ (Interval.Emb.id _) (fun _ => rfl) x).trans (A.map_id _ x)⟩
  natural {I J} f x := by
    refine (A.map_comp (orientedExchanged J) f.exchanged.oriented x).symm.trans ?_
    refine (A.map_congr (g := f.oriented.comp (orientedExchanged I)) (fun t => ?_) x).trans
      (A.map_comp f.oriented (orientedExchanged I) x)
    show J.exchanged.sign * -(f.toFun ⟨-(I.exchanged.sign * (t : ℝ)), _⟩ : ℝ) =
      J.sign * (f.toFun ⟨I.sign * (t : ℝ), _⟩ : ℝ)
    simp only [BiInterval.sign_exchanged, neg_mul, mul_neg, neg_neg]
  natural_white {K I} g x := by
    refine (A.map_comp (orientedExchanged I) (I.exchanged.toOriented.comp g.exchanged.toEmb)
      x).symm.trans (A.map_congr (fun t => ?_) x)
    show I.exchanged.sign * -(g.toFun t : ℝ) = I.sign * (g.toFun t : ℝ)
    rw [BiInterval.sign_exchanged, neg_mul_neg]
  natural_black {K I} g x := by
    refine (A.map_comp (orientedExchanged I) (I.exchanged.toOriented.comp g.exchanged.toEmb)
      x).symm.trans (A.map_congr (fun t => ?_) x)
    show I.exchanged.sign * -(g.toFun t : ℝ) = I.sign * (g.toFun t : ℝ)
    rw [BiInterval.sign_exchanged, neg_mul_neg]

end BicolouredNet

end ConformalNet
