/-
Existence of the evaluation and coevaluation defects.
-/
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.ConformalNet.Dual.SplitHom
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.ConformalNet.Dual.FoldedElements
import Canon.Lemmas.ConformalNet.ElementMapComp
import Canon.Lemmas.ConformalNet.TensorFactors
import Canon.Lemmas.ConformalNet.UnitMap

/-!
# The evaluation and coevaluation functors

A conformal net has an evaluation and a coevaluation defect: the value of a bicoloured interval is
that of the net on the double of its white, or black, part, and the two factors act on the two
copies through the split property.

## Main results

* `ConformalNet.Net.exists_isEvaluation`: the evaluation functor.
* `ConformalNet.Net.exists_isCoevaluation`: the coevaluation functor.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

variable {I : BiInterval} {K : Interval}

/-- The place in a double of a white interval has its orientation. -/
theorem isPreserving_whiteInPlace (g : WhiteEmb K I) :
    (whiteInPlace g).toEmb.IsPreserving ↔ g.toEmb.IsPreserving := Iff.rfl

/-- The mirror image of a white interval has its orientation. -/
theorem isPreserving_whiteMirror (g : WhiteEmb K I) :
    (whiteMirror g).toEmb.IsPreserving ↔ g.toEmb.IsPreserving :=
  Iff.trans (Iff.rfl : _ ↔ g.toEmb.reverse.IsPreserving) Interval.Emb.isPreserving_reverse

/-- The place in a double of a black interval has its orientation. -/
theorem isPreserving_blackInPlace (g : BlackEmb K I) :
    (blackInPlace g).toEmb.IsPreserving ↔ g.toEmb.IsPreserving := Iff.rfl

/-- The mirror image of a black interval has its orientation. -/
theorem isPreserving_blackMirror (g : BlackEmb K I) :
    (blackMirror g).toEmb.IsPreserving ↔ g.toEmb.IsPreserving :=
  Iff.trans (Iff.rfl : _ ↔ g.toEmb.reverse.IsPreserving) Interval.Emb.isPreserving_reverse

/-- Intervals on the two sides of the colour change stay apart in the oriented segment. -/
theorem disjoint_toOriented {L : Interval} (f : Interval.Emb K I.toInterval)
    (g : Interval.Emb L I.toInterval)
    (h : ∀ u v, (f u : ℝ) ≠ g v) :
    Disjoint (I.toOriented.comp f).range (I.toOriented.comp g).range := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  refine h u v ?_
  have := congrArg (I.sign * ·) (show I.sign * (g v : ℝ) = I.sign * (f u : ℝ) from hv)
  simpa only [sign_mul_sign_mul] using this.symm

end BiInterval

namespace Net

variable {A T : Net}

/-- The evaluation functor, with the algebras of the doubled white parts. -/
theorem exists_isEvaluation_alg (hA : A.IsConformal) (τ : TensorProduct A A.reverse T) :
    ∃ r : BicolouredNet T trivial, (∀ I, r.alg I = (BicolouredNet.identity A).alg I.mirrorWhite) ∧
      IsEvaluation τ r := by
  have h : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
      ∃ Ψ : (T.alg K).Elements →ₗ[ℂ] ((BicolouredNet.identity A).alg I.mirrorWhite).Elements,
        IsOrientedHom g.IsPreserving Ψ ∧
          (∀ z x, τ.iso K z = leftFactor _ x →
            Ψ z = (BicolouredNet.identity A).white (BiInterval.whiteInPlace g) x) ∧
          ∀ z y, τ.iso K z = rightFactor _ y →
            Ψ z = (BicolouredNet.identity A).black (BiInterval.whiteMirror g) y := by
    intro K I g
    refine (hA.exists_splitHom (I.mirrorWhite.toOriented.comp (BiInterval.whiteInPlace g).toEmb)
      (I.mirrorWhite.toOriented.comp (BiInterval.whiteMirror g).toEmb) ?_ ?_).elim fun Φ hΦ => ?_
    · rw [BiInterval.isPreserving_toOriented_comp, BiInterval.isPreserving_toOriented_comp,
        BiInterval.isPreserving_whiteInPlace, BiInterval.isPreserving_whiteMirror]
    · refine BiInterval.disjoint_toOriented _ _ fun u v e => ?_
      exact lt_asymm ((BiInterval.whiteInPlace g).neg u) (e ▸ (BiInterval.whiteMirror g).pos v)
    refine ⟨_, hΦ.1.comp (IsOrientedHom.of_hom (N := tensorAlg _ _) (τ.iso K)) ?_, fun z x hz => ?_, fun z y hz => ?_⟩
    · rw [BiInterval.isPreserving_toOriented_comp, BiInterval.isPreserving_whiteInPlace,
        iff_true]
      exact Iff.rfl
    · exact (congrArg Φ hz).trans (hΦ.2.1 x)
    · exact (congrArg Φ hz).trans (hΦ.2.2 y)
  choose w hw hwl hwr using @h
  let r : BicolouredNet T trivial :=
    { alg := fun I => (BicolouredNet.identity A).alg I.mirrorWhite
      map := fun f => (BicolouredNet.identity A).map f.whiteDouble
      white := fun g => w g
      black := fun {_ I} _ => Exchange.unitMap ((BicolouredNet.identity A).alg I.mirrorWhite)
      map_oriented := fun f => (BicolouredNet.identity A).map_oriented f.whiteDouble
      white_oriented := fun g => hw g
      black_oriented := fun g => ⟨Exchange.unitMap_one _, Exchange.unitMap_star _,
        fun _ => Exchange.unitMap_mul _, fun _ => Exchange.unitMap_mul_rev _,
        Exchange.isNormalMap_unitMap _⟩
      map_injective := fun f => (BicolouredNet.identity A).map_injective f.whiteDouble
      map_id := fun I x => by
        rw [BiInterval.Emb.whiteDouble_id]
        exact (BicolouredNet.identity A).map_id _ x
      map_comp := fun g f x => by
        rw [BiInterval.Emb.whiteDouble_comp]
        exact (BicolouredNet.identity A).map_comp _ _ x
      white_comp := fun {K L I} g f z => by
        refine LinearMap.congr_fun (τ.hom_ext (hw (g.comp f))
          ((hw g).comp (T.isOrientedHom f) (g.isPreserving_comp f))
          (fun u x hu => ?_) fun u y hu => ?_) z
        · exact (hwl _ u x hu).trans (((BicolouredNet.identity A).white_comp
            (BiInterval.whiteInPlace g) f x).trans (hwl g _ _ (τ.map_left f u x hu)).symm)
        · refine (hwr _ u y hu).trans (Eq.trans ?_ (hwr g _ _ (τ.map_right f u y hu)).symm)
          rw [show BiInterval.whiteMirror (g.comp f) =
            (BiInterval.whiteMirror g).comp f.reverse from
              BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (by
                show -(g.toFun (f _) : ℝ) = -(g.toFun _ : ℝ)
                congr 3
                exact Subtype.ext (neg_neg _).symm))]
          exact (BicolouredNet.identity A).black_comp _ f.reverse y
      black_comp := fun g f x => rfl
      map_white := fun {K I J} f g z => by
        refine LinearMap.congr_fun (τ.hom_ext (hw (f.compWhite g))
          (((BicolouredNet.identity A).map_oriented f.whiteDouble).comp (hw g)
            (f.isPreserving_compWhite g))
          (fun u x hu => ?_) fun u y hu => ?_) z
        · refine (hwl _ u x hu).trans (Eq.trans ?_
            (congrArg ((BicolouredNet.identity A).map f.whiteDouble) (hwl g u x hu)).symm)
          rw [show BiInterval.whiteInPlace (f.compWhite g) =
            f.whiteDouble.compWhite (BiInterval.whiteInPlace g) from
              BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext
                ((BiInterval.Emb.isWhiteDouble_whiteDouble f (g.toFun t)
                  ((BiInterval.whiteInPlace g).toFun t) (g.neg t).le).1 rfl).symm)]
          exact (BicolouredNet.identity A).map_white _ _ x
        · refine (hwr _ u y hu).trans (Eq.trans ?_
            (congrArg ((BicolouredNet.identity A).map f.whiteDouble) (hwr g u y hu)).symm)
          rw [show BiInterval.whiteMirror (f.compWhite g) =
            f.whiteDouble.compBlack (BiInterval.whiteMirror g) from
              BiInterval.BlackEmb.ext (funext fun t => Subtype.ext
                ((BiInterval.Emb.isWhiteDouble_whiteDouble f
                  (g.toFun ⟨-t, Interval.neg_mem_of_reverse t.2⟩)
                  ((BiInterval.whiteMirror g).toFun t) (g.neg _).le).2 rfl).symm)]
          exact (BicolouredNet.identity A).map_black _ _ y
      map_black := fun {K I J} f g z => by
        show _ = (BicolouredNet.identity A).map f.whiteDouble (Exchange.value z • 1)
        rw [map_smul, ((BicolouredNet.identity A).map_oriented f.whiteDouble).map_one]
        rfl }
  refine ⟨r, fun _ => rfl, fun I => NormalStarAlgHom.id _, fun I => Function.bijective_id,
    fun {I J} f G hG x => ?_, fun {K I} g g' hg z x hz => ?_, fun {K I} g g' hg z y hz => ?_⟩
  · rw [BiInterval.Emb.eq_whiteDouble hG]
    rfl
  · rw [show g' = BiInterval.whiteInPlace g from
      BiInterval.WhiteEmb.ext (funext fun u => Subtype.ext (hg u))]
    exact hwl g z x hz
  · rw [show g' = BiInterval.whiteMirror g from
      BiInterval.BlackEmb.ext (funext fun u => Subtype.ext (hg u))]
    exact hwr g z y hz

/-- The coevaluation functor, with the algebras of the doubled black parts. -/
theorem exists_isCoevaluation_alg (hA : A.IsConformal) (τ : TensorProduct A.reverse A T) :
    ∃ s : BicolouredNet trivial T, (∀ I, s.alg I = (BicolouredNet.identity A).alg I.mirrorBlack) ∧
      IsCoevaluation τ s := by
  have h : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I),
      ∃ Ψ : (T.alg K).Elements →ₗ[ℂ] ((BicolouredNet.identity A).alg I.mirrorBlack).Elements,
        IsOrientedHom g.IsPreserving Ψ ∧
          (∀ z x, τ.iso K z = leftFactor _ x →
            Ψ z = (BicolouredNet.identity A).white (BiInterval.blackMirror g) x) ∧
          ∀ z y, τ.iso K z = rightFactor _ y →
            Ψ z = (BicolouredNet.identity A).black (BiInterval.blackInPlace g) y := by
    intro K I g
    refine (hA.exists_splitHom (I.mirrorBlack.toOriented.comp (BiInterval.blackMirror g).toEmb)
      (I.mirrorBlack.toOriented.comp (BiInterval.blackInPlace g).toEmb) ?_ ?_).elim fun Φ hΦ => ?_
    · rw [BiInterval.isPreserving_toOriented_comp, BiInterval.isPreserving_toOriented_comp,
        BiInterval.isPreserving_blackInPlace, BiInterval.isPreserving_blackMirror]
    · refine BiInterval.disjoint_toOriented _ _ fun u v e => ?_
      exact lt_asymm ((BiInterval.blackMirror g).neg u) (e ▸ (BiInterval.blackInPlace g).pos v)
    refine ⟨_, hΦ.1.comp (IsOrientedHom.of_hom (N := tensorAlg _ _) (τ.iso K)) ?_, fun z x hz => ?_, fun z y hz => ?_⟩
    · rw [BiInterval.isPreserving_toOriented_comp, BiInterval.isPreserving_blackMirror,
        iff_true]
      exact Iff.rfl
    · exact (congrArg Φ hz).trans (hΦ.2.1 x)
    · exact (congrArg Φ hz).trans (hΦ.2.2 y)
  choose w hw hwl hwr using @h
  let s : BicolouredNet trivial T :=
    { alg := fun I => (BicolouredNet.identity A).alg I.mirrorBlack
      map := fun f => (BicolouredNet.identity A).map f.blackDouble
      white := fun {_ I} _ => Exchange.unitMap ((BicolouredNet.identity A).alg I.mirrorBlack)
      black := fun g => w g
      map_oriented := fun f => (BicolouredNet.identity A).map_oriented f.blackDouble
      white_oriented := fun g => ⟨Exchange.unitMap_one _, Exchange.unitMap_star _,
        fun _ => Exchange.unitMap_mul _, fun _ => Exchange.unitMap_mul_rev _,
        Exchange.isNormalMap_unitMap _⟩
      black_oriented := fun g => hw g
      map_injective := fun f => (BicolouredNet.identity A).map_injective f.blackDouble
      map_id := fun I x => by
        rw [BiInterval.Emb.blackDouble_id]
        exact (BicolouredNet.identity A).map_id _ x
      map_comp := fun g f x => by
        rw [BiInterval.Emb.blackDouble_comp]
        exact (BicolouredNet.identity A).map_comp _ _ x
      white_comp := fun g f x => rfl
      black_comp := fun {K L I} g f z => by
        refine LinearMap.congr_fun (τ.hom_ext (hw (g.comp f))
          ((hw g).comp (T.isOrientedHom f) (g.isPreserving_comp f))
          (fun u x hu => ?_) fun u y hu => ?_) z
        · refine (hwl _ u x hu).trans (Eq.trans ?_ (hwl g _ _ (τ.map_left f u x hu)).symm)
          rw [show BiInterval.blackMirror (g.comp f) =
            (BiInterval.blackMirror g).comp f.reverse from
              BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (by
                show -(g.toFun (f _) : ℝ) = -(g.toFun _ : ℝ)
                congr 3
                exact Subtype.ext (neg_neg _).symm))]
          exact (BicolouredNet.identity A).white_comp _ f.reverse x
        · exact (hwr _ u y hu).trans (((BicolouredNet.identity A).black_comp
            (BiInterval.blackInPlace g) f y).trans (hwr g _ _ (τ.map_right f u y hu)).symm)
      map_white := fun {K I J} f g z => by
        show _ = (BicolouredNet.identity A).map f.blackDouble (Exchange.value z • 1)
        rw [map_smul, ((BicolouredNet.identity A).map_oriented f.blackDouble).map_one]
        rfl
      map_black := fun {K I J} f g z => by
        refine LinearMap.congr_fun (τ.hom_ext (hw (f.compBlack g))
          (((BicolouredNet.identity A).map_oriented f.blackDouble).comp (hw g)
            (f.isPreserving_compBlack g))
          (fun u x hu => ?_) fun u y hu => ?_) z
        · refine (hwl _ u x hu).trans (Eq.trans ?_
            (congrArg ((BicolouredNet.identity A).map f.blackDouble) (hwl g u x hu)).symm)
          rw [show BiInterval.blackMirror (f.compBlack g) =
            f.blackDouble.compWhite (BiInterval.blackMirror g) from
              BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext
                ((BiInterval.Emb.isBlackDouble_blackDouble f
                  (g.toFun ⟨-t, Interval.neg_mem_of_reverse t.2⟩)
                  ((BiInterval.blackMirror g).toFun t) (g.pos _).le).2 rfl).symm)]
          exact (BicolouredNet.identity A).map_white _ _ x
        · refine (hwr _ u y hu).trans (Eq.trans ?_
            (congrArg ((BicolouredNet.identity A).map f.blackDouble) (hwr g u y hu)).symm)
          rw [show BiInterval.blackInPlace (f.compBlack g) =
            f.blackDouble.compBlack (BiInterval.blackInPlace g) from
              BiInterval.BlackEmb.ext (funext fun t => Subtype.ext
                ((BiInterval.Emb.isBlackDouble_blackDouble f (g.toFun t)
                  ((BiInterval.blackInPlace g).toFun t) (g.pos t).le).1 rfl).symm)]
          exact (BicolouredNet.identity A).map_black _ _ y }
  refine ⟨s, fun _ => rfl, fun I => NormalStarAlgHom.id _, fun I => Function.bijective_id,
    fun {I J} f G hG x => ?_, fun {K I} g g' hg z x hz => ?_, fun {K I} g g' hg z y hz => ?_⟩
  · rw [BiInterval.Emb.eq_blackDouble hG]
    rfl
  · rw [show g' = BiInterval.blackMirror g from
      BiInterval.WhiteEmb.ext (funext fun u => Subtype.ext (hg u))]
    exact hwl g z x hz
  · rw [show g' = BiInterval.blackInPlace g from
      BiInterval.BlackEmb.ext (funext fun u => Subtype.ext (hg u))]
    exact hwr g z y hz

/-- **The evaluation functor of a conformal net.** -/
theorem exists_isEvaluation (hA : A.IsConformal) (τ : TensorProduct A A.reverse T) :
    ∃ r : BicolouredNet T trivial, IsEvaluation τ r :=
  (exists_isEvaluation_alg hA τ).imp fun _ h => h.2

/-- **The coevaluation functor of a conformal net.** -/
theorem exists_isCoevaluation (hA : A.IsConformal) (τ : TensorProduct A.reverse A T) :
    ∃ s : BicolouredNet trivial T, IsCoevaluation τ s :=
  (exists_isCoevaluation_alg hA τ).imp fun _ h => h.2

end Net

end ConformalNet
