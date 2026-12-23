/-
The evaluation and coevaluation of the opposite net.
-/
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.ConformalNet.Dual.Swap
import Canon.Lemmas.ConformalNet.HaagDuality
import Canon.Lemmas.VonNeumann.SpatialTensor.Assoc
import Canon.Lemmas.ConformalNet.Dual.FoldedElements

/-!
# The evaluation and coevaluation of the opposite net

Reversing twice changes an interval only in the way its ends are written. So, once the factors are
exchanged, the evaluation defect of a net is also that of its opposite, the mirror image of a
doubled interval being that interval, and likewise for the coevaluation.

## Main results

* `ConformalNet.Net.TensorProduct.exists_congrRight`: an isomorphic second factor.
* `ConformalNet.Net.TensorProduct.exists_doubleReverse`: the second factor reversed twice.
* `ConformalNet.Net.IsEvaluation.reverse`, `ConformalNet.Net.IsCoevaluation.reverse`: the defects
  of the opposite net.
* `ConformalNet.Net.satisfiesZigzag'_of_reverse`: the second zigzag of a net is the first one of
  its opposite.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Interval

variable (I : Interval)

/-- An interval inside its double reversal. -/
def toDoubleReverse : Emb I I.reverse.reverse :=
  Emb.incl (show - -I.lo ≤ I.lo from (neg_neg _).le) (show I.hi ≤ - -I.hi from (neg_neg _).ge)

/-- The double reversal inside the interval. -/
def ofDoubleReverse : Emb I.reverse.reverse I :=
  Emb.incl (show I.lo ≤ - -I.lo from (neg_neg _).ge) (show - -I.hi ≤ I.hi from (neg_neg _).le)

/-- The two identifications compose to the identity. -/
theorem toDoubleReverse_comp_ofDoubleReverse :
    I.toDoubleReverse.comp I.ofDoubleReverse = Emb.id _ := rfl

/-- The two identifications compose to the identity. -/
theorem ofDoubleReverse_comp_toDoubleReverse :
    I.ofDoubleReverse.comp I.toDoubleReverse = Emb.id _ := rfl

variable {I} {J : Interval}

/-- Double reversal of embeddings is natural. -/
theorem Emb.toDoubleReverse_comp (f : Emb I J) :
    J.toDoubleReverse.comp f = f.reverse.reverse.comp I.toDoubleReverse :=
  Emb.ext (funext fun x => Subtype.ext (by
    show (f x : ℝ) = - -(f ⟨- -(x : ℝ), _⟩ : ℝ)
    simp only [neg_neg]))

end Interval

namespace Net

variable {A B B' T : Net}

/-- A value of a net, seen in the net reversed twice. -/
def doubleReverseHom (A : Net) (I : Interval) :
    NormalStarAlgHom (A.alg I).alg (A.reverse.reverse.alg I).alg :=
  A.normalMapHom I.toDoubleReverse (Interval.Emb.isPreserving_incl _ _)

/-- A value of a net is its value in the net reversed twice. -/
theorem bijective_doubleReverseHom (A : Net) (I : Interval) :
    Function.Bijective (A.doubleReverseHom I).toStarAlgHom := by
  refine Function.bijective_iff_has_inverse.2 ⟨A.map I.ofDoubleReverse, fun x => ?_, fun x => ?_⟩
  · show A.map I.ofDoubleReverse (A.map I.toDoubleReverse x) = x
    rw [← A.map_comp, I.ofDoubleReverse_comp_toDoubleReverse, A.map_id]
  · show A.map I.toDoubleReverse (A.map I.ofDoubleReverse x) = x
    refine (A.map_comp _ _ x).symm.trans ?_
    rw [I.toDoubleReverse_comp_ofDoubleReverse]
    exact A.map_id _ x

/-- The passage to the net reversed twice is natural. -/
theorem doubleReverseHom_map {I J : Interval} (f : Interval.Emb I J) (x : (A.alg I).Elements) :
    A.doubleReverseHom J (A.map f x) = A.reverse.reverse.map f (A.doubleReverseHom I x) := by
  show A.map J.toDoubleReverse (A.map f x) = A.map f.reverse.reverse (A.map I.toDoubleReverse x)
  rw [← A.map_comp, ← A.map_comp, Interval.Emb.toDoubleReverse_comp]

section Factor

variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {N' : VonNeumannAlgebra L}

/-- A map of tensor products is `φ` on the second factor and keeps the first. -/
private def ExtendsRight (φ : NormalStarAlgHom N N')
    (Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M N')) : Prop :=
  Function.Bijective Φ.toStarAlgHom ∧ (∀ z x, Φ z = leftFactor _ x ↔ z = leftFactor _ x) ∧
    ∀ z y, Φ z = rightFactor _ (φ y) ↔ z = rightFactor _ y

/-- Such a map exists. -/
private theorem exists_extendsRight (M : VonNeumannAlgebra H) (φ : NormalStarAlgHom N N')
    (hφ : Function.Bijective φ.toStarAlgHom) :
    ∃ Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M N'), ExtendsRight φ Φ := by
  obtain ⟨Φ, hΦ, hl, hr⟩ := NormalStarAlgHom.exists_tensor_bijective (NormalStarAlgHom.id M) φ
    Function.bijective_id hφ
  exact ⟨Φ, hΦ, fun z x => ⟨fun h => hΦ.1 (h.trans (hl x).symm), fun h => h ▸ hl x⟩,
    fun z y => ⟨fun h => hΦ.1 (h.trans (hr y).symm), fun h => h ▸ hr y⟩⟩

end Factor

/-- **An isomorphic second factor gives the same tensor product.** -/
theorem TensorProduct.exists_congrRight (τ : TensorProduct A B T)
    (φ : ∀ I, NormalStarAlgHom (B.alg I).alg (B'.alg I).alg)
    (hφ : ∀ I, Function.Bijective (φ I).toStarAlgHom)
    (hn : ∀ {I J : Interval} (f : Interval.Emb I J) y, φ J (B.map f y) = B'.map f (φ I y)) :
    ∃ τ₂ : TensorProduct A B' T,
      (∀ I z x, τ₂.iso I z = leftFactor _ x ↔ τ.iso I z = leftFactor _ x) ∧
        ∀ I z y, τ₂.iso I z = rightFactor _ (φ I y) ↔ τ.iso I z = rightFactor _ y := by
  choose Φ h using fun I => exists_extendsRight (A.alg I).alg (φ I) (hφ I)
  refine ⟨
    { iso := fun I => (Φ I).comp (τ.iso I)
      bijective := fun I => (h I).1.comp (τ.bijective I)
      map_left := fun f z x hz => ((h _).2.1 _ _).2 (τ.map_left f z x (((h _).2.1 _ _).1 hz))
      map_right := fun {I J} f z u hz => ?_ }, fun I z => (h I).2.1 _, fun I z => (h I).2.2 _⟩
  obtain ⟨y, rfl⟩ := (hφ I).2 u
  exact (((h J).2.2 _ _).2 (τ.map_right f z y (((h I).2.2 _ _).1 hz))).trans
    (congrArg (rightFactor _) (hn f y))

/-- **The second factor of a tensor product may be reversed twice.** -/
theorem TensorProduct.exists_doubleReverse (τ : TensorProduct B A T) :
    ∃ τ₂ : TensorProduct B A.reverse.reverse T,
      (∀ I z x, τ₂.iso I z = leftFactor _ x ↔ τ.iso I z = leftFactor _ x) ∧
        ∀ I z y, τ₂.iso I z = rightFactor _ (A.doubleReverseHom I y) ↔
          τ.iso I z = rightFactor _ y :=
  τ.exists_congrRight A.doubleReverseHom A.bijective_doubleReverseHom
    fun f => A.doubleReverseHom_map f

end Net

namespace BiInterval

variable {I J : BiInterval}

/-- The doubled white part inside its mirror image, which is itself. -/
def whiteDoubleToReverse (I : BiInterval) :
    Interval.Emb I.mirrorWhite.oriented I.mirrorWhite.oriented.reverse :=
  Interval.Emb.incl
    (by cases h : I.positive <;> simp [oriented, mirrorWhite, Interval.reverse, h])
    (by cases h : I.positive <;> simp [oriented, mirrorWhite, Interval.reverse, h])

/-- The doubled black part inside its mirror image, which is itself. -/
def blackDoubleToReverse (I : BiInterval) :
    Interval.Emb I.mirrorBlack.oriented I.mirrorBlack.oriented.reverse :=
  Interval.Emb.incl
    (by cases h : I.positive <;> simp [oriented, mirrorBlack, Interval.reverse, h])
    (by cases h : I.positive <;> simp [oriented, mirrorBlack, Interval.reverse, h])

/-- The mirror image of the doubled white part inside it. -/
def whiteDoubleOfReverse (I : BiInterval) :
    Interval.Emb I.mirrorWhite.oriented.reverse I.mirrorWhite.oriented :=
  Interval.Emb.incl
    (by cases h : I.positive <;> simp [oriented, mirrorWhite, Interval.reverse, h])
    (by cases h : I.positive <;> simp [oriented, mirrorWhite, Interval.reverse, h])

/-- The mirror image of the doubled black part inside it. -/
def blackDoubleOfReverse (I : BiInterval) :
    Interval.Emb I.mirrorBlack.oriented.reverse I.mirrorBlack.oriented :=
  Interval.Emb.incl
    (by cases h : I.positive <;> simp [oriented, mirrorBlack, Interval.reverse, h])
    (by cases h : I.positive <;> simp [oriented, mirrorBlack, Interval.reverse, h])

/-- A white double is odd. -/
theorem IsWhiteDouble.apply_neg {f : Emb I J} {G : Emb I.mirrorWhite J.mirrorWhite}
    (hG : IsWhiteDouble f G) {x y : I.mirrorWhite.toInterval.carrier} (h : (y : ℝ) = -x) :
    (G.toFun y : ℝ) = -G.toFun x := by
  have hlo : I.lo ≤ (x : ℝ) := x.2.1
  have hlo' : I.lo ≤ (y : ℝ) := y.2.1
  rcases le_or_gt (x : ℝ) 0 with hx | hx
  · have hm : (x : ℝ) ∈ I.toInterval.carrier := ⟨hlo, hx.trans I.hi_pos.le⟩
    rw [(hG ⟨x, hm⟩ x hx).1 rfl, (hG ⟨x, hm⟩ y hx).2 h]
  · have hy : (y : ℝ) ≤ 0 := by rw [h]; linarith
    have hm : (y : ℝ) ∈ I.toInterval.carrier := ⟨hlo', hy.trans I.hi_pos.le⟩
    rw [(hG ⟨y, hm⟩ y hy).1 rfl, (hG ⟨y, hm⟩ x hy).2 (show (x : ℝ) = -y by rw [h, neg_neg]),
      neg_neg]

/-- A black double is odd. -/
theorem IsBlackDouble.apply_neg {f : Emb I J} {G : Emb I.mirrorBlack J.mirrorBlack}
    (hG : IsBlackDouble f G) {x y : I.mirrorBlack.toInterval.carrier} (h : (y : ℝ) = -x) :
    (G.toFun y : ℝ) = -G.toFun x := by
  have hhi : (x : ℝ) ≤ I.hi := x.2.2
  have hhi' : (y : ℝ) ≤ I.hi := y.2.2
  rcases le_or_gt 0 (x : ℝ) with hx | hx
  · have hm : (x : ℝ) ∈ I.toInterval.carrier := ⟨I.lo_neg.le.trans hx, hhi⟩
    rw [(hG ⟨x, hm⟩ x hx).1 rfl, (hG ⟨x, hm⟩ y hx).2 h]
  · have hy : 0 ≤ (y : ℝ) := by rw [h]; linarith
    have hm : (y : ℝ) ∈ I.toInterval.carrier := ⟨I.lo_neg.le.trans hy, hhi'⟩
    rw [(hG ⟨y, hm⟩ y hy).1 rfl, (hG ⟨y, hm⟩ x hy).2 (show (x : ℝ) = -y by rw [h, neg_neg]),
      neg_neg]

end BiInterval

namespace Net

variable {A B T : Net}

/-- An embedding with an inverse gives a bijective map. -/
theorem bijective_map_of_inverse (A : Net) {I J : Interval} (f : Interval.Emb I J)
    (g : Interval.Emb J I) (h₁ : g.comp f = Interval.Emb.id I)
    (h₂ : f.comp g = Interval.Emb.id J) : Function.Bijective (A.map f) :=
  Function.bijective_iff_has_inverse.2 ⟨A.map g,
    fun x => by rw [← A.map_comp, h₁, A.map_id], fun x => by rw [← A.map_comp, h₂, A.map_id]⟩

open BiInterval in
/-- **The evaluation defect of a net is, for exchanged factors, that of the opposite net.** -/
theorem IsEvaluation.reverse {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    (hr : IsEvaluation τ r) {τ₂ : TensorProduct A.reverse A.reverse.reverse T}
    (hl : ∀ I z y, τ₂.iso I z = leftFactor _ y → τ.iso I z = rightFactor _ y)
    (hrt : ∀ I z x, τ₂.iso I z = rightFactor _ (A.doubleReverseHom I x) →
      τ.iso I z = leftFactor _ x) :
    IsEvaluation τ₂ r := by
  obtain ⟨e, he, hmap, hleft, hright⟩ := hr
  refine ⟨fun I => (A.normalMapHom I.whiteDoubleToReverse
      (Interval.Emb.isPreserving_incl _ _)).comp (e I),
    fun I => (A.bijective_map_of_inverse _ I.whiteDoubleOfReverse rfl rfl).comp (he I),
    fun {I J} f G hG x => ?_, fun {K I} g g' hg z y hz => ?_, fun {K I} g g' hg z w hz => ?_⟩
  · show A.map J.whiteDoubleToReverse (e J (r.map f x)) =
      A.map G.oriented.reverse (A.map I.whiteDoubleToReverse (e I x))
    refine (congrArg (A.map J.whiteDoubleToReverse) (hmap f G hG x)).trans ?_
    show A.map J.whiteDoubleToReverse (A.map G.oriented (e I x)) = _
    refine ((A.map_comp _ _ _).symm.trans ?_).trans (A.map_comp _ _ _)
    refine congrArg (fun h => A.map h _) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
    show (J.mirrorWhite.sign * (G.toFun (I.mirrorWhite.ofOriented t) : ℝ) : ℝ) =
      -(J.mirrorWhite.sign *
        (G.toFun (I.mirrorWhite.ofOriented ⟨-(t : ℝ), _⟩) : ℝ))
    have hodd : ∀ u : I.mirrorWhite.oriented.carrier, (u : ℝ) = -t →
        (G.toFun (I.mirrorWhite.ofOriented u) : ℝ) = -G.toFun (I.mirrorWhite.ofOriented t) :=
      fun u hu => hG.apply_neg
        (show I.mirrorWhite.sign * (u : ℝ) = -(I.mirrorWhite.sign * t) by rw [hu, mul_neg])
    exact (neg_neg _).symm.trans (congrArg Neg.neg
      ((mul_neg _ _).symm.trans (congrArg (J.mirrorWhite.sign * ·) (hodd _ rfl).symm)))
  · show A.map I.whiteDoubleToReverse (e I (r.white g z)) =
      A.map (I.mirrorWhite.toOriented.comp g'.toEmb).reverse y
    refine (congrArg (A.map I.whiteDoubleToReverse)
      (hright g (whiteMirror g) (fun u => rfl) z y (hl K z y hz))).trans ?_
    show A.map I.whiteDoubleToReverse
      (A.map (I.mirrorWhite.toOriented.comp (whiteMirror g).toEmb) y) = _
    refine (A.map_comp _ _ _).symm.trans ?_
    refine congrArg (fun h => A.map h _) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
    show I.mirrorWhite.sign * -(g.toFun ⟨-(t : ℝ), _⟩ : ℝ) =
      -(I.mirrorWhite.sign * (g'.toFun ⟨-(t : ℝ), _⟩ : ℝ))
    rw [hg]
    ring
  · obtain ⟨x, rfl⟩ := (A.bijective_doubleReverseHom K).2 w
    show A.map I.whiteDoubleToReverse (e I (r.white g z)) =
      A.map (I.mirrorWhite.toOriented.comp g'.toEmb).reverse (A.map K.toDoubleReverse x)
    refine (congrArg (A.map I.whiteDoubleToReverse)
      (hleft g (whiteInPlace g) (fun u => rfl) z x (hrt K z x hz))).trans ?_
    show A.map I.whiteDoubleToReverse
      (A.map (I.mirrorWhite.toOriented.comp (whiteInPlace g).toEmb) x) = _
    refine ((A.map_comp _ _ _).symm.trans ?_).trans (A.map_comp _ _ _)
    refine congrArg (fun h => A.map h _) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
    show I.mirrorWhite.sign * (g.toFun t : ℝ) =
      -(I.mirrorWhite.sign * (g'.toFun ⟨-(t : ℝ), _⟩ : ℝ))
    rw [hg]
    simp only [neg_neg, mul_neg]

open BiInterval in
/-- **The coevaluation defect of a net is, for exchanged factors, that of the opposite net.** -/
theorem IsCoevaluation.reverse {τ : TensorProduct A.reverse A T} {s : BicolouredNet trivial T}
    (hs : IsCoevaluation τ s) {τ₂ : TensorProduct A.reverse.reverse A.reverse T}
    (hl : ∀ I z x, τ₂.iso I z = leftFactor _ (A.doubleReverseHom I x) →
      τ.iso I z = rightFactor _ x)
    (hrt : ∀ I z y, τ₂.iso I z = rightFactor _ y → τ.iso I z = leftFactor _ y) :
    IsCoevaluation τ₂ s := by
  obtain ⟨e, he, hmap, hleft, hright⟩ := hs
  refine ⟨fun I => (A.normalMapHom I.blackDoubleToReverse
      (Interval.Emb.isPreserving_incl _ _)).comp (e I),
    fun I => (A.bijective_map_of_inverse _ I.blackDoubleOfReverse rfl rfl).comp (he I),
    fun {I J} f G hG x => ?_, fun {K I} g g' hg z w hz => ?_, fun {K I} g g' hg z y hz => ?_⟩
  · show A.map J.blackDoubleToReverse (e J (s.map f x)) =
      A.map G.oriented.reverse (A.map I.blackDoubleToReverse (e I x))
    refine (congrArg (A.map J.blackDoubleToReverse) (hmap f G hG x)).trans ?_
    show A.map J.blackDoubleToReverse (A.map G.oriented (e I x)) = _
    refine ((A.map_comp _ _ _).symm.trans ?_).trans (A.map_comp _ _ _)
    refine congrArg (fun h => A.map h _) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
    show (J.mirrorBlack.sign * (G.toFun (I.mirrorBlack.ofOriented t) : ℝ) : ℝ) =
      -(J.mirrorBlack.sign *
        (G.toFun (I.mirrorBlack.ofOriented ⟨-(t : ℝ), _⟩) : ℝ))
    have hodd : ∀ u : I.mirrorBlack.oriented.carrier, (u : ℝ) = -t →
        (G.toFun (I.mirrorBlack.ofOriented u) : ℝ) = -G.toFun (I.mirrorBlack.ofOriented t) :=
      fun u hu => hG.apply_neg
        (show I.mirrorBlack.sign * (u : ℝ) = -(I.mirrorBlack.sign * t) by rw [hu, mul_neg])
    exact (neg_neg _).symm.trans (congrArg Neg.neg
      ((mul_neg _ _).symm.trans (congrArg (J.mirrorBlack.sign * ·) (hodd _ rfl).symm)))
  · obtain ⟨x, rfl⟩ := (A.bijective_doubleReverseHom K).2 w
    show A.map I.blackDoubleToReverse (e I (s.black g z)) =
      A.map (I.mirrorBlack.toOriented.comp g'.toEmb).reverse (A.map K.toDoubleReverse x)
    refine (congrArg (A.map I.blackDoubleToReverse)
      (hright g (blackInPlace g) (fun u => rfl) z x (hl K z x hz))).trans ?_
    show A.map I.blackDoubleToReverse
      (A.map (I.mirrorBlack.toOriented.comp (blackInPlace g).toEmb) x) = _
    refine ((A.map_comp _ _ _).symm.trans ?_).trans (A.map_comp _ _ _)
    refine congrArg (fun h => A.map h _) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
    show I.mirrorBlack.sign * (g.toFun t : ℝ) =
      -(I.mirrorBlack.sign * (g'.toFun ⟨-(t : ℝ), _⟩ : ℝ))
    rw [hg]
    simp only [neg_neg, mul_neg]
  · show A.map I.blackDoubleToReverse (e I (s.black g z)) =
      A.map (I.mirrorBlack.toOriented.comp g'.toEmb).reverse y
    refine (congrArg (A.map I.blackDoubleToReverse)
      (hleft g (blackMirror g) (fun u => rfl) z y (hrt K z y hz))).trans ?_
    show A.map I.blackDoubleToReverse
      (A.map (I.mirrorBlack.toOriented.comp (blackMirror g).toEmb) y) = _
    refine (A.map_comp _ _ _).symm.trans ?_
    refine congrArg (fun h => A.map h _) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
    show I.mirrorBlack.sign * -(g.toFun ⟨-(t : ℝ), _⟩ : ℝ) =
      -(I.mirrorBlack.sign * (g'.toFun ⟨-(t : ℝ), _⟩ : ℝ))
    rw [hg]
    ring

section Zigzag

variable {B' T' : Net} {r : BicolouredNet T trivial} {s : BicolouredNet trivial T'}

/-- Tensor products and defects as in a zigzag with the property `Q`. -/
private def ExistsZigzag (r : BicolouredNet T trivial) (s : BicolouredNet trivial T')
    (Q : ∀ (P : Net) (_ : TensorProduct A trivial A) (_ : TensorProduct trivial A A)
      (_ : TensorProduct T A P) (_ : TensorProduct A T' P) (F : BicolouredNet A A)
      (_ : Sector F (BicolouredNet.identity A)), Prop) : Prop :=
  ∃ (P : Net) (ρ : TensorProduct A trivial A) (κ : TensorProduct trivial A A)
    (π : TensorProduct T A P) (π' : TensorProduct A T' P) (X : BicolouredNet A P)
    (Y : BicolouredNet P A)
    (_ : BicolouredNet.TensorProduct ρ π' (BicolouredNet.identity A) s X)
    (_ : BicolouredNet.TensorProduct π κ r (BicolouredNet.identity A) Y) (F : BicolouredNet A A)
    (_ : BicolouredNet.Fusion X Y F) (H : Sector F (BicolouredNet.identity A)), Q P ρ κ π π' F H

/-- A zigzag depends on the two tensor products through their association alone. -/
private theorem SatisfiesZigzag.congr {τ : TensorProduct A B T} {τ' : TensorProduct B A T'}
    {σ : TensorProduct A B' T} {σ' : TensorProduct B' A T'} (h : SatisfiesZigzag τ τ' r s)
    (ha : ∀ {P : Net} {π : TensorProduct T A P} {π' : TensorProduct A T' P},
      τ.IsAssociated τ' π π' → σ.IsAssociated σ' π π') : SatisfiesZigzag σ σ' r s := by
  have key : ∀ {Q Q' : ∀ (P : Net) (_ : TensorProduct A trivial A) (_ : TensorProduct trivial A A)
      (_ : TensorProduct T A P) (_ : TensorProduct A T' P) (F : BicolouredNet A A)
      (_ : Sector F (BicolouredNet.identity A)), Prop}, (∀ {P ρ κ π π' F H}, Q P ρ κ π π' F H →
        Q' P ρ κ π π' F H) → ExistsZigzag r s Q → ExistsZigzag r s Q' :=
    fun hQ ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, h⟩ =>
      ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, hQ h⟩
  exact key (fun h => h.imp_right (And.imp_right (And.imp_left ha))) h

end Zigzag

/-- **The second zigzag of a net is the first zigzag of the opposite net.** -/
theorem satisfiesZigzag'_of_reverse {T' : Net} {τ : TensorProduct A A.reverse T}
    {τ' : TensorProduct A.reverse A T'} {r : BicolouredNet T trivial} {s : BicolouredNet trivial T'}
    (hr : IsEvaluation τ r) (hs : IsCoevaluation τ' s)
    (h : ∀ (τ₁ : TensorProduct A.reverse A.reverse.reverse T)
      (τ₁' : TensorProduct A.reverse.reverse A.reverse T'), IsEvaluation τ₁ r →
        IsCoevaluation τ₁' s → SatisfiesZigzag τ₁ τ₁' r s) :
    SatisfiesZigzag' τ τ' r s := by
  obtain ⟨τ₁, hl, hrt⟩ := τ.swap.exists_doubleReverse
  obtain ⟨τ₂, hl', hrt'⟩ := τ'.exists_doubleReverse
  refine SatisfiesZigzag.of_swap ((h τ₁ τ₂.swap
    (hr.reverse (fun I z y hz => τ.swap_iso_eq_leftFactor_iff.1 ((hl I z y).1 hz))
      fun I z x hz => τ.swap_iso_eq_rightFactor_iff.1 ((hrt I z x).1 hz))
    (hs.reverse (fun I z x hz => (hrt' I z x).1 (τ₂.swap_iso_eq_leftFactor_iff.1 hz))
      fun I z y hz => (hl' I z y).1 (τ₂.swap_iso_eq_rightFactor_iff.1 hz))).congr
    fun hass I => ⟨fun x a p ha hp => (hass I).1 x a p ((hl I a x).2 ha) hp, ?_, ?_⟩)
  · exact fun y a p b ha hp hb => (hass I).2.1 _ a p b ((hrt I a y).2 ha) hp
      (τ₂.swap_iso_eq_leftFactor_iff.2 ((hrt' I b y).2 (τ'.swap_iso_eq_leftFactor_iff.1 hb)))
  · exact fun z p b hp hb => (hass I).2.2 z p b hp
      (τ₂.swap_iso_eq_rightFactor_iff.2 ((hl' I b z).2 (τ'.swap_iso_eq_rightFactor_iff.1 hb)))

end Net

end ConformalNet
