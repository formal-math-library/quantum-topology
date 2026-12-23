/-
Tests for the units.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ColourChange
import Canon.Lemmas.FurtherNotions.FockNet.Dualizable
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityLaws
import Canon.FieldTheoryResults.ConformalNets.Basic.Sanity
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# Tests for the units

* The identity defect lies over the net on both sides, and on an interval oriented as its
  coordinate it is the value of the net.
* It is a unit: a defect fused with it, on either side, is that defect up to an invertible sector.
* Nothing sits at the colour change: the white and the black intervals, which do not contain it,
  generate the identity defect. For a net that is not constant this tells it from the same defect
  with a collar put in at the colour change, which is the composite of two identity defects.
* The net acts faithfully on both sides, and the identity defect of the trivial net has only the
  scalars.
* The net acts across the colour change: an interval that contains it acts on the identity defect,
  with its white and its black subintervals acting as the defect prescribes. The tensor product of
  the values on the two sides, whose sides do not see each other, has no such action.
* The colours are forgotten: an embedding of intervals that carries a white subinterval to a black
  one acts on the identity defect and carries the algebra along.
* The identity defect of the net of Fock spaces has larger algebras on larger intervals.
* An isomorphism of nets lies on both sides of its identity defect; the exchange of the entries
  gives a morphism of identity defects other than the identity.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.UnitsTests

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.SmallNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The trivial finite net is the trivial net. -/
theorem trivial_eq : FiniteNet.trivial = BasicTests.trivialFiniteNet := rfl

/-- The identity defect lies over the net on both sides. -/
theorem identityFunctor_comp :
    identityFunctor ⋙ DefectObj.srcFunctor = 𝟭 FiniteNet ∧
      identityFunctor ⋙ DefectObj.tgtFunctor = 𝟭 FiniteNet := ⟨rfl, rfl⟩

/-- **The unit laws.** A defect fused with the identity defect of its white net, or with the one of
its black net, is that defect up to an invertible sector. -/
theorem exists_fusion_identityFunctor :
    ∀ {A B : FiniteNet} (D : Defect A B),
      (∃ (F : Defect A B) (H : DefectSector F D), H.sector.IsInvertible ∧
          Nonempty (BicolouredNet.Fusion (identityFunctor.obj A).defect.net D.net F.net)) ∧
        ∃ (F : Defect A B) (H : DefectSector F D), H.sector.IsInvertible ∧
          Nonempty (BicolouredNet.Fusion D.net (identityFunctor.obj B).defect.net F.net) := by
  intro A B D
  obtain ⟨F, φ, L, M, V, W, -, h⟩ := exists_leftUnit D
  obtain ⟨F', φ', L', M', V', W', -, h'⟩ := exists_rightUnit D
  exact ⟨⟨F, L, ⟨M.sector, V.sector, W.sector, h⟩, ⟨φ⟩⟩,
    F', L', ⟨M'.sector, V'.sector, W'.sector, h'⟩, ⟨φ'⟩⟩

/-- On an interval oriented as its coordinate the identity defect is the value of the net. -/
theorem identityFunctor_alg (A : FiniteNet) (I : BiInterval) (h : I.positive = true) :
    (identityFunctor.obj A).defect.net.alg I = A.net.alg ⟨I.lo, I.hi, I.lt⟩ :=
  DefectTests.identity_alg_of_positive A.net I h

/-- On an interval oriented against its coordinate the identity defect is the value of the net on
the reversed interval. -/
theorem identityFunctor_alg_negative (A : FiniteNet) (I : BiInterval) (h : I.positive = false) :
    (identityFunctor.obj A).defect.net.alg I =
      A.net.alg (⟨I.lo, I.hi, I.lt⟩ : Interval).reverse :=
  DefectTests.identity_alg_of_negative A.net I h

/-- **Nothing sits at the colour change**: the images of the white and of the black intervals
generate the algebras of the identity defect. -/
theorem identityFunctor_isGeneratedBy :
    ∀ (A : FiniteNet) (I : BiInterval),
      ((identityFunctor.obj A).defect.net.alg I).alg.IsGeneratedBy
        ((⋃ (K : Interval) (g : BiInterval.WhiteEmb K I),
            Set.range fun x => ((identityFunctor.obj A).defect.net.white g x).1) ∪
          ⋃ (K : Interval) (g : BiInterval.BlackEmb K I),
            Set.range fun x => ((identityFunctor.obj A).defect.net.black g x).1) :=
  fun A I => FurtherNotions.ConformalNets.isGeneratedBy_colours A.isConformal I

/-- **The net acts faithfully on both sides of its identity defect.** -/
theorem identityFunctor_injective :
    ∀ (A : FiniteNet) {K : Interval} {I : BiInterval},
      (∀ g : BiInterval.WhiteEmb K I,
          Function.Injective ((identityFunctor.obj A).defect.net.white g)) ∧
        ∀ g : BiInterval.BlackEmb K I,
          Function.Injective ((identityFunctor.obj A).defect.net.black g) :=
  fun A _ _ => ⟨fun _ => A.net.map_injective _, fun _ => A.net.map_injective _⟩

/-- **The identity defect of the trivial net has only the scalars.** -/
theorem identityFunctor_trivial (I : BiInterval)
    (x : ((identityFunctor.obj FiniteNet.trivial).defect.net.alg I).Elements) :
    ∃! c : ℂ, x = c • 1 := by
  refine ⟨NetTests.value x, (NetTests.smul_value x).symm, fun c hc => ?_⟩
  rw [hc]
  exact (mul_one c).symm

/-- **The net acts across the colour change.** Every interval inside a bicoloured one, also if it
contains the colour change, acts on the identity defect by a homomorphism or, if it lies there with
the opposite orientation, an antihomomorphism; its white and its black subintervals act as the
defect prescribes. -/
theorem exists_identityFunctor_across :
    ∀ (A : FiniteNet) {K : Interval} {I : BiInterval} (h : Interval.Emb K I.toInterval),
      ∃ φ : (A.net.alg K).Elements →ₗ[ℂ] ((identityFunctor.obj A).defect.net.alg I).Elements,
        IsOrientedHom (h.IsPreserving ↔ I.positive = true) φ ∧ Function.Injective φ ∧
          (∀ {L : Interval} (u : Interval.Emb L K) (g : BiInterval.WhiteEmb L I),
            (∀ t, (g.toFun t : ℝ) = h (u t)) → ∀ x,
              (identityFunctor.obj A).defect.net.white g x = φ (A.net.map u x)) ∧
            ∀ {L : Interval} (u : Interval.Emb L K) (g : BiInterval.BlackEmb L I),
              (∀ t, (g.toFun t : ℝ) = h (u t)) → ∀ x,
                (identityFunctor.obj A).defect.net.black g x = φ (A.net.map u x) := by
  refine fun A K I h => ⟨A.net.map (I.toOriented.comp h), ?_, A.net.map_injective _,
    fun u g hg x => (A.net.map_map_eq _ _ _ (fun t => ?_) x).symm,
    fun u g hg x => (A.net.map_map_eq _ _ _ (fun t => ?_) x).symm⟩
  · rw [← BiInterval.isPreserving_toOriented_comp h]
    exact A.net.isOrientedHom _
  · exact congrArg (I.sign * ·) (hg t).symm
  · exact congrArg (I.sign * ·) (hg t).symm

/-- **The colours are forgotten.** An embedding of intervals acts on the identity defect wherever it
puts the colour change, and a white interval that it carries to a black one is carried along. -/
theorem exists_identityFunctor_map (A : FiniteNet) {I J : BiInterval}
    (f : Interval.Emb I.toInterval J.toInterval) :
    ∃ φ : ((identityFunctor.obj A).defect.net.alg I).Elements →ₗ[ℂ]
        ((identityFunctor.obj A).defect.net.alg J).Elements,
      Function.Injective φ ∧ ∀ {K : Interval} (g : BiInterval.WhiteEmb K I)
        (h : BiInterval.BlackEmb K J), (∀ t, (h.toFun t : ℝ) = f (g.toFun t)) → ∀ x,
          φ ((identityFunctor.obj A).defect.net.white g x) =
            (identityFunctor.obj A).defect.net.black h x := by
  refine ⟨A.net.map (J.toOriented.comp (f.comp I.ofOriented)), A.net.map_injective _,
    fun {K} g h hgh x => ?_⟩
  refine (A.net.map_comp _ (I.toOriented.comp g.toEmb) x).symm.trans
    (A.net.map_congr (fun t => ?_) x)
  show J.sign * (f ((I.ofOriented.comp I.toOriented) (g.toFun t)) : ℝ) = J.sign * (h.toFun t : ℝ)
  rw [BiInterval.ofOriented_comp_toOriented, hgh]
  rfl

/-- The net of Fock spaces has an identity defect whose algebras grow with the interval. -/
theorem exists_identityFunctor_not_surjective :
    ∃ A : FiniteNet, ∀ {I J : BiInterval} (f : BiInterval.Emb I J),
      f.oriented.range ≠ J.oriented.carrier →
        ¬ Function.Surjective ((identityFunctor.obj A).defect.net.map f) :=
  ⟨⟨FurtherNotions.FockNet.net, FurtherNotions.FockNet.isConformal, FurtherNotions.FockNet.isFinite⟩,
    fun f => FurtherNotions.FockNet.not_surjective_map f.oriented⟩

/-- The image of an isomorphism of nets is that isomorphism with the colours forgotten. -/
theorem identityFunctor_map_hom {A B : FiniteNet} (α : A ⟶ B) (I : BiInterval) :
    ∀ x, (identityFunctor.map α).iso.hom I x = (α : NetIso A.net B.net).hom I.oriented x :=
  fun _ => rfl

/-- **The exchange of the entries is kept by the identity functor.** -/
theorem identityFunctor_exchange_ne :
    identityFunctor.map (BasicTests.exchangeIso :
        BasicTests.twoPointFiniteNet ⟶ BasicTests.twoPointFiniteNet) ≠
      𝟙 (identityFunctor.obj BasicTests.twoPointFiniteNet) := fun h =>
  BasicTests.exchangeIso_ne_id (congrArg DefectHom.src h)

end FieldTheoryResults.ConformalNets.UnitsTests

end
