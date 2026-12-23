/-
Tests for tensor products of nets, evaluation defects and full dualisability.
-/
import Canon.ConformalNet.Duality
import Canon.ConformalNet.Adjunction.Sanity
import Canon.ConformalNet.Net.Sanity
import Canon.Lemmas.ConformalNet.TensorNet
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.ConformalNet.Dual.Folded
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectCoevaluation
import Canon.Lemmas.ConformalNet.Dual.FoldedUnique
import Canon.Lemmas.ConformalNet.Dual.Swap
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.ConformalNet.TrivialNet
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantDuality
import Canon.Lemmas.FurtherNotions.ConformalNets.OppositeDualizable
import Canon.Lemmas.FurtherNotions.ConformalNets.TurnedAdjunction
import Canon.Lemmas.FurtherNotions.FockNet.Dualizable
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite

/-!
# Tests for duality of nets

* A net is its tensor product with the trivial net, and equal algebras do not suffice for a
  tensor product: the diagonal operators with and without exchange are not tensor products of one
  another with the trivial net, on either side.
* A tensor product of a net with the trivial net has scalar algebras if the net has.
* Tensor products are symmetric, and an embedding acts on products by its maps on the factors.
* Any two nets have a tensor product. Two conformal nets have a conformal one, and each of their
  tensor products on separable spaces is conformal.
* Every conformal net has an evaluation and a coevaluation defect. For the trivial net both are
  its identity defect, and `ℂ²` is neither.
* For every conformal net the tensor products and the two defects exist, as defects.
* Tensor products of given nets are isomorphic compatibly with their identifications, and so are
  the evaluation, and the coevaluation, defects over a given tensor product; for a conformal net
  the isomorphism of the defects is unique.
* The trivial net is fully dualisable. A net of isomorphisms of noncommutative algebras has
  neither an evaluation nor a coevaluation defect, so it is not fully dualisable.
* Between conformal nets an adjoint defect on one side is one on the other side, with dualisable
  unit and counit if those of the given adjunction are. So a conformal net is fully dualisable as
  soon as its evaluation and coevaluation defects each have one adjoint of this kind.
* The constant net of the bounded functions on a set, a conformal net if the set is countable, is
  fully dualisable exactly when the set is finite. For every set its evaluation and coevaluation
  defects are adjoint to each other in both orders; for an infinite set no unit of such an
  adjunction is dualisable.
* Isomorphic nets are fully dualisable together, and so are a net and the opposite net.
* All operators on the Fock spaces of the square-integrable functions on intervals form a fully
  dualisable conformal net of factors in which a proper subinterval has a proper subalgebra.
-/

noncomputable section

namespace ConformalNet.DualityTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule Constant TensorUnit

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar nontrivial_scalarAlgebra

variable {A B T : Net}

/-! ### Tensor products -/

/-- A net is its tensor product with the trivial net. -/
theorem nonempty_tensor_trivial (A : Net) : Nonempty (Net.TensorProduct A Net.trivial A) :=
  ⟨unitRight A⟩

/-- **Any two nets have a tensor product**, and any two conformal nets a conformal one. -/
theorem exists_tensorProduct (A B : Net) :
    (∃ T : Net, Nonempty (Net.TensorProduct A B T)) ∧ (A.IsConformal → B.IsConformal →
      ∃ T : Net, Nonempty (Net.TensorProduct A B T) ∧ T.IsConformal) :=
  ⟨Net.exists_tensorProduct A B, FieldTheoryResults.ConformalNets.exists_tensorProduct_isConformal⟩

/-- **Tensor products are symmetric.** -/
theorem nonempty_tensorProduct_comm :
    Nonempty (Net.TensorProduct A B T) ↔ Nonempty (Net.TensorProduct B A T) :=
  ⟨fun ⟨τ⟩ => ⟨τ.swap⟩, fun ⟨τ⟩ => ⟨τ.swap⟩⟩

/-- The two factors of a tensor product of algebras commute. -/
theorem commute_factors {M N : VonNeumannAlgCat.{0}} (x : M.Elements) (y : N.Elements) :
    leftFactor N.alg x * rightFactor M.alg y = rightFactor M.alg y * leftFactor N.alg x :=
  Subtype.ext (HilbertTensor.ext fun u v => by simp [leftFactor, rightFactor])

/-- **An embedding acts on products by its maps on the two factors**, whether it preserves the
direction or reverses it. -/
theorem map_tensorProduct (τ : Net.TensorProduct A B T) {I J : Interval} (f : Interval.Emb I J)
    (x : (A.alg I).Elements) (y : (B.alg I).Elements) (z : (T.alg I).Elements)
    (h : τ.iso I z = leftFactor _ x * rightFactor _ y) :
    τ.iso J (T.map f z) = leftFactor _ (A.map f x) * rightFactor _ (B.map f y) := by
  obtain ⟨z₁, h₁⟩ := (τ.bijective I).2 (leftFactor _ x)
  obtain ⟨z₂, h₂⟩ := (τ.bijective I).2 (rightFactor _ y)
  obtain rfl : z = z₁ * z₂ := (τ.bijective I).1 (by rw [map_mul, h₁, h₂]; exact h)
  by_cases hf : f.IsPreserving
  · rw [T.map_mul f hf, ← τ.map_left f z₁ x h₁, ← τ.map_right f z₂ y h₂]
    exact map_mul (τ.iso J).toStarAlgHom _ _
  · rw [T.map_mul_rev f hf, commute_factors, ← τ.map_left f z₁ x h₁, ← τ.map_right f z₂ y h₂]
    exact map_mul (τ.iso J).toStarAlgHom _ _

/-- A tensor product of scalar algebras is scalar. -/
theorem isScalar_of_tensorProduct :
    ∀ (T : Net) (_ : Net.TensorProduct Net.trivial Net.trivial T) (I : Interval),
      IsScalar (T.alg I).alg := by
  intro T τ I z
  obtain ⟨x, hx⟩ := surjective_leftFactorHom (M := scalarAlgebra.alg) isScalar_scalarAlgebra
    (τ.iso I z)
  obtain ⟨c, rfl⟩ := isScalar_scalarAlgebra x
  let L := (leftFactorHom scalarAlgebra.alg scalarAlgebra.alg).toStarAlgHom
  let e := (τ.iso I).toStarAlgHom
  exact ⟨c, (τ.bijective I).1 (hx.symm.trans (((map_smul L c 1).trans
    (congrArg (c • ·) (map_one L))).trans
      ((map_smul e c 1).trans (congrArg (c • ·) (map_one e))).symm))⟩

/-- The diagonal operators are not the tensor product of two trivial nets. -/
theorem isEmpty_tensor_twoPoint :
    IsEmpty (Net.TensorProduct Net.trivial Net.trivial SmallNets.twoPointNet) := by
  refine ⟨fun τ => ?_⟩
  obtain ⟨c, hc⟩ := isScalar_of_tensorProduct _ τ ⟨0, 1, one_pos⟩
    ⟨Plane.first, Plane.first_mem_diag⟩
  refine Plane.swap_first_ne ?_
  rw [show Plane.first = c • (1 : Plane.Space →L[ℂ] Plane.Space) from congrArg Subtype.val hc,
    map_smul, map_one]

/-- A reflection of an interval. -/
def reflection : Interval.Emb (⟨0, 1, one_pos⟩ : Interval) ⟨0, 1, one_pos⟩ :=
  Interval.Emb.reflect 1 (by norm_num) (by norm_num)

/-- With the trivial net on the left, identifications of the algebras do not make a tensor
product: they must respect the maps of the second factor. -/
theorem exists_isos_not_tensor_right :
    ∃ (B T : Net)
      (_ : ∀ I, {e : NormalStarAlgHom (T.alg I).alg
        (spatialTensor (Net.trivial.alg I).alg (B.alg I).alg) //
          Function.Bijective e.toStarAlgHom}),
      IsEmpty (Net.TensorProduct Net.trivial B T) := by
  refine ⟨SmallNets.exchangeNet, SmallNets.twoPointNet, fun I =>
    ⟨rightFactorHom scalarAlgebra.alg (SmallNets.exchangeNet.alg I).alg, injective_rightFactorHom,
      surjective_rightFactorHom isScalar_scalarAlgebra⟩, ⟨fun τ => ?_⟩⟩
  let y : Plane.diag.toStarSubalgebra := ⟨Plane.first, Plane.first_mem_diag⟩
  obtain ⟨z, hz⟩ := (τ.bijective ⟨0, 1, one_pos⟩).2 (rightFactor _ y)
  have h : rightFactorHom scalarAlgebra.alg Plane.diag y =
      rightFactorHom scalarAlgebra.alg Plane.diag (SmallNets.exchangeNet.map reflection y) :=
    hz.symm.trans (τ.map_right reflection z y hz)
  have hn : ¬ reflection.IsPreserving := Interval.Emb.not_isPreserving_reflect _ _ _
  have h' : Plane.power (SmallNets.reverses reflection) Plane.first = Plane.first :=
    congrArg Subtype.val (injective_rightFactorHom h).symm
  rw [SmallNets.reverses_eq_true hn] at h'
  exact Plane.swap_first_ne h'

/-- With the trivial net on the right, identifications of the algebras do not make a tensor
product: they must respect the maps of the first factor. -/
theorem exists_isos_not_tensor_left :
    ∃ (A T : Net)
      (_ : ∀ I, {e : NormalStarAlgHom (T.alg I).alg
        (spatialTensor (A.alg I).alg (Net.trivial.alg I).alg) //
          Function.Bijective e.toStarAlgHom}),
      IsEmpty (Net.TensorProduct A Net.trivial T) := by
  refine ⟨SmallNets.exchangeNet, SmallNets.twoPointNet, fun I =>
    ⟨leftFactorHom (SmallNets.exchangeNet.alg I).alg scalarAlgebra.alg, injective_leftFactorHom,
      surjective_leftFactorHom isScalar_scalarAlgebra⟩, ⟨fun τ => ?_⟩⟩
  let x : Plane.diag.toStarSubalgebra := ⟨Plane.first, Plane.first_mem_diag⟩
  obtain ⟨z, hz⟩ := (τ.bijective ⟨0, 1, one_pos⟩).2 (leftFactor _ x)
  have h : leftFactorHom Plane.diag scalarAlgebra.alg x = leftFactorHom Plane.diag scalarAlgebra.alg
      (SmallNets.exchangeNet.map reflection x) :=
    hz.symm.trans (τ.map_left reflection z x hz)
  have hn : ¬ reflection.IsPreserving := Interval.Emb.not_isPreserving_reflect _ _ _
  have h' : Plane.power (SmallNets.reverses reflection) Plane.first = Plane.first :=
    congrArg Subtype.val (injective_leftFactorHom h).symm
  rw [SmallNets.reverses_eq_true hn] at h'
  exact Plane.swap_first_ne h'

/-- **A tensor product of two conformal nets is conformal.** -/
theorem isConformal_of_tensorProduct :
    ∀ A B T : Net, Net.TensorProduct A B T → A.IsConformal → B.IsConformal →
      (∀ I, TopologicalSpace.SeparableSpace (T.alg I).space) → T.IsConformal :=
  fun _ _ _ τ hA hB h => τ.isConformal hA hB h

/-! ### Evaluation and coevaluation defects -/

/-- **The evaluation defect sees the white part alone**: the double of an embedding sends the white
end where the embedding does, and the end of the second copy to the mirror image, and embeddings
that agree on the white part have the same map. -/
theorem isEvaluation_white_part :
    (∀ (I J : BiInterval) (f : BiInterval.Emb I J) (G : BiInterval.Emb I.mirrorWhite J.mirrorWhite),
      BiInterval.IsWhiteDouble f G →
        (G.toFun ⟨I.lo, I.mirrorWhite.toInterval.lo_mem⟩ : ℝ) = f.toFun ⟨I.lo, I.lo_mem⟩ ∧
          (G.toFun ⟨-I.lo, I.mirrorWhite.toInterval.hi_mem⟩ : ℝ) = -f.toFun ⟨I.lo, I.lo_mem⟩) ∧
      ∀ (A T : Net) (τ : Net.TensorProduct A A.reverse T) (r : BicolouredNet T Net.trivial),
        Net.IsEvaluation τ r → ∀ (I J : BiInterval) (f g : BiInterval.Emb I J),
          (∀ x : I.toInterval.carrier, (x : ℝ) ≤ 0 → (f.toFun x : ℝ) = g.toFun x) →
            ∀ a, r.map f a = r.map g a := by
  refine ⟨fun I _ _ _ h => ⟨(h ⟨I.lo, I.lo_mem⟩ _ I.lo_neg.le).1 rfl,
    (h ⟨I.lo, I.lo_mem⟩ _ I.lo_neg.le).2 rfl⟩, ?_⟩
  rintro A T τ r ⟨e, hb, he, -⟩ I J f g hfg a
  have h := BiInterval.Emb.isWhiteDouble_whiteDouble f
  exact (hb J).1 ((he f f.whiteDouble h a).trans (he g f.whiteDouble (fun x x' hx =>
    ⟨fun hx' => ((h x x' hx).1 hx').trans (hfg x hx),
      fun hx' => ((h x x' hx).2 hx').trans (congrArg Neg.neg (hfg x hx))⟩) a).symm)

/-- **The coevaluation defect sees the black part alone**: the double of an embedding sends the
black end where the embedding does, and the end of the first copy to the mirror image, and
embeddings that agree on the black part have the same map. -/
theorem isCoevaluation_black_part :
    (∀ (I J : BiInterval) (f : BiInterval.Emb I J) (G : BiInterval.Emb I.mirrorBlack J.mirrorBlack),
      BiInterval.IsBlackDouble f G →
        (G.toFun ⟨I.hi, I.mirrorBlack.toInterval.hi_mem⟩ : ℝ) = f.toFun ⟨I.hi, I.hi_mem⟩ ∧
          (G.toFun ⟨-I.hi, I.mirrorBlack.toInterval.lo_mem⟩ : ℝ) = -f.toFun ⟨I.hi, I.hi_mem⟩) ∧
      ∀ (A T : Net) (τ : Net.TensorProduct A.reverse A T) (s : BicolouredNet Net.trivial T),
        Net.IsCoevaluation τ s → ∀ (I J : BiInterval) (f g : BiInterval.Emb I J),
          (∀ x : I.toInterval.carrier, 0 ≤ (x : ℝ) → (f.toFun x : ℝ) = g.toFun x) →
            ∀ a, s.map f a = s.map g a := by
  refine ⟨fun I _ _ _ h => ⟨(h ⟨I.hi, I.hi_mem⟩ _ I.hi_pos.le).1 rfl,
    (h ⟨I.hi, I.hi_mem⟩ _ I.hi_pos.le).2 rfl⟩, ?_⟩
  rintro A T τ s ⟨e, hb, he, -⟩ I J f g hfg a
  have h := BiInterval.Emb.isBlackDouble_blackDouble f
  exact (hb J).1 ((he f f.blackDouble h a).trans (he g f.blackDouble (fun x x' hx =>
    ⟨fun hx' => ((h x x' hx).1 hx').trans (hfg x hx),
      fun hx' => ((h x x' hx).2 hx').trans (congrArg Neg.neg (hfg x hx))⟩) a).symm)

/-- **An arbitrary conformal net has an evaluation defect**, with whichever tensor product. -/
theorem exists_isEvaluation_isDefect :
    ∀ (A T : Net), A.IsConformal → ∀ τ : Net.TensorProduct A A.reverse T,
      ∃ r : BicolouredNet T Net.trivial, Net.IsEvaluation τ r ∧ r.IsDefect := fun _ _ hA τ =>
  (Net.exists_isEvaluation hA τ).imp fun _ h => ⟨h, h.isDefect hA⟩

/-- **An arbitrary conformal net has a coevaluation defect**, with whichever tensor product. -/
theorem exists_isCoevaluation_isDefect :
    ∀ (A T : Net), A.IsConformal → ∀ τ : Net.TensorProduct A.reverse A T,
      ∃ s : BicolouredNet Net.trivial T, Net.IsCoevaluation τ s ∧ s.IsDefect := fun _ _ hA τ =>
  (Net.exists_isCoevaluation hA τ).imp fun _ h => ⟨h, h.isDefect hA⟩

/-- **The duality data of an arbitrary conformal net exist**: the two tensor products with the
opposite net, and evaluation and coevaluation defects on them. -/
theorem exists_dualityData :
    ∀ A : Net, A.IsConformal →
      ∃ (T T' : Net) (τ : Net.TensorProduct A A.reverse T)
        (τ' : Net.TensorProduct A.reverse A T') (r : BicolouredNet T Net.trivial)
        (s : BicolouredNet Net.trivial T'),
        Net.IsEvaluation τ r ∧ Net.IsCoevaluation τ' s ∧ r.IsDefect ∧ s.IsDefect := fun A hA => by
  obtain ⟨T, ⟨τ⟩⟩ := Net.exists_tensorProduct A A.reverse
  obtain ⟨T', ⟨τ'⟩⟩ := Net.exists_tensorProduct A.reverse A
  obtain ⟨r, hr, hr'⟩ := exists_isEvaluation_isDefect A T hA τ
  obtain ⟨s, hs, hs'⟩ := exists_isCoevaluation_isDefect A T' hA τ'
  exact ⟨T, T', τ, τ', r, s, hr, hs, hr', hs'⟩

/-- **Two tensor products of given nets are isomorphic**, compatibly with the identifications. -/
theorem exists_iso_of_tensorProduct :
    ∀ (A B T T' : Net) (τ : Net.TensorProduct A B T) (τ' : Net.TensorProduct A B T'),
      ∃ φ : ∀ I, NormalStarAlgHom (T.alg I).alg (T'.alg I).alg,
        (∀ I, Function.Bijective (φ I).toStarAlgHom) ∧
          (∀ {I J : Interval} (f : Interval.Emb I J) z, φ J (T.map f z) = T'.map f (φ I z)) ∧
            ∀ I z, τ'.iso I (φ I z) = τ.iso I z := fun _ _ _ _ τ τ' =>
  τ.exists_iso τ'

/-- **An arbitrary net has only one evaluation defect** over a tensor product, up to
isomorphism. -/
theorem nonempty_iso_of_isEvaluation :
    ∀ (A T : Net) (τ : Net.TensorProduct A A.reverse T) (r r' : BicolouredNet T Net.trivial),
      Net.IsEvaluation τ r → Net.IsEvaluation τ r' → Nonempty (DefectIso r r') :=
  fun _ _ _ _ _ h h' => h.nonempty_iso h'

/-- **An arbitrary net has only one coevaluation defect** over a tensor product, up to
isomorphism. -/
theorem nonempty_iso_of_isCoevaluation :
    ∀ (A T : Net) (τ : Net.TensorProduct A.reverse A T) (s s' : BicolouredNet Net.trivial T),
      Net.IsCoevaluation τ s → Net.IsCoevaluation τ s' → Nonempty (DefectIso s s') :=
  fun _ _ _ _ _ h h' => h.nonempty_iso h'

/-- **The isomorphism of evaluation defects of an arbitrary conformal net is unique.** -/
theorem isEvaluation_iso_unique :
    ∀ (A T : Net) (τ : Net.TensorProduct A A.reverse T) (r r' : BicolouredNet T Net.trivial),
      A.IsConformal → Net.IsEvaluation τ r →
        ∀ (φ ψ : DefectIso r r') (I : BiInterval), φ.hom I = ψ.hom I :=
  fun _ _ _ _ _ hA h φ ψ I => h.iso_unique hA φ ψ I

/-- **The isomorphism of coevaluation defects of an arbitrary conformal net is unique.** -/
theorem isCoevaluation_iso_unique :
    ∀ (A T : Net) (τ : Net.TensorProduct A.reverse A T) (s s' : BicolouredNet Net.trivial T),
      A.IsConformal → Net.IsCoevaluation τ s →
        ∀ (φ ψ : DefectIso s s') (I : BiInterval), φ.hom I = ψ.hom I :=
  fun _ _ _ _ _ hA h φ ψ I => h.iso_unique hA φ ψ I

/-- The trivial identity defect is the evaluation defect of the trivial net. -/
theorem isEvaluation_line :
    Net.IsEvaluation (A := Net.trivial) (unitRight Net.trivial) lineDefect := by
  refine ⟨fun _ => NormalStarAlgHom.id _, fun _ => Function.bijective_id, fun _ _ _ _ => rfl,
      fun g g' _ z x h => ?_, fun {K I} g g' _ z y h => ?_⟩
  · exact injective_leftFactorHom (h : leftFactor scalarAlgebra.alg z = leftFactor _ x)
  · exact injective_leftFactorHom ((h.trans (unitRight_trivial K y).symm) :
      leftFactor scalarAlgebra.alg z = leftFactor _ y)

/-- The trivial identity defect is the coevaluation defect of the trivial net. -/
theorem isCoevaluation_line :
    Net.IsCoevaluation (A := Net.trivial) (unitRight Net.trivial) lineDefect := by
  refine ⟨fun _ => NormalStarAlgHom.id _, fun _ => Function.bijective_id, fun _ _ _ _ => rfl,
      fun g g' _ z x h => ?_, fun {K I} g g' _ z y h => ?_⟩
  · exact injective_leftFactorHom (h : leftFactor scalarAlgebra.alg z = leftFactor _ x)
  · exact injective_leftFactorHom ((h.trans (unitRight_trivial K y).symm) :
      leftFactor scalarAlgebra.alg z = leftFactor _ y)

/-- An evaluation defect of the trivial net has scalar algebras. -/
theorem isScalar_of_isEvaluation :
    ∀ (T : Net) (τ : Net.TensorProduct Net.trivial Net.trivial.reverse T)
      (r : BicolouredNet T Net.trivial), Net.IsEvaluation τ r → ∀ I, IsScalar (r.alg I).alg := by
  rintro T τ r ⟨e, hb, -⟩ I z
  obtain ⟨c, hc⟩ := isScalar_scalarAlgebra ((e I).toStarAlgHom z)
  refine ⟨c, (hb I).1 (hc.trans ?_)⟩
  rw [map_smul, map_one]
  rfl

/-- A coevaluation defect of the trivial net has scalar algebras. -/
theorem isScalar_of_isCoevaluation :
    ∀ (T : Net) (τ : Net.TensorProduct Net.trivial.reverse Net.trivial T)
      (s : BicolouredNet Net.trivial T), Net.IsCoevaluation τ s → ∀ I, IsScalar (s.alg I).alg := by
  rintro T τ s ⟨e, hb, -⟩ I z
  obtain ⟨c, hc⟩ := isScalar_scalarAlgebra ((e I).toStarAlgHom z)
  refine ⟨c, (hb I).1 (hc.trans ?_)⟩
  rw [map_smul, map_one]
  rfl

/-- The constant defect `ℂ²` is neither the evaluation nor the coevaluation of the trivial net. -/
theorem not_isEvaluation_diag :
    ¬ Net.IsEvaluation (A := Net.trivial) (unitRight Net.trivial) diag ∧
      ¬ Net.IsCoevaluation (A := Net.trivial) (unitRight Net.trivial) diag := by
  have key : ¬ IsScalar diagAlgebra.alg := fun h => by
    obtain ⟨c, hc⟩ := h firstProjection
    exact swap_firstProjection_ne (by rw [hc, map_smul, map_one])
  exact ⟨fun h => key (isScalar_of_isEvaluation _ _ _ h BiInterval.standard),
    fun h => key (isScalar_of_isCoevaluation _ _ _ h BiInterval.standard)⟩

/-- The white interval `[-1, -1/2]`. -/
def whiteHalf : Interval := ⟨-1, -1 / 2, by norm_num⟩

/-- The black interval `[1/2, 1]`. -/
def blackHalf : Interval := ⟨1 / 2, 1, by norm_num⟩

/-- A net of isomorphisms of noncommutative algebras has no evaluation defect. -/
theorem not_isEvaluation_of_noncommutative
    (hs : ∀ {I J : Interval} (f : Interval.Emb I J), Function.Surjective (A.map f))
    (hc : ∀ I, ∃ x y : (A.alg I).Elements, x * y ≠ y * x)
    (τ : Net.TensorProduct A A.reverse T) (r : BicolouredNet T Net.trivial) :
    ¬ Net.IsEvaluation τ r := by
  rintro ⟨e, hb, -, hw, hw'⟩
  let I := BiInterval.standard
  let g : BiInterval.WhiteEmb whiteHalf I :=
    BiInterval.WhiteEmb.incl (by norm_num [whiteHalf, I, BiInterval.standard])
      (by norm_num [whiteHalf])
  let g' : BiInterval.WhiteEmb whiteHalf I.mirrorWhite :=
    BiInterval.WhiteEmb.incl (by norm_num [whiteHalf, I, BiInterval.standard,
      BiInterval.mirrorWhite]) (by norm_num [whiteHalf])
  let g'' : BiInterval.BlackEmb whiteHalf.reverse I.mirrorWhite :=
    BiInterval.BlackEmb.incl (by norm_num [whiteHalf, Interval.reverse])
      (by norm_num [whiteHalf, Interval.reverse, I, BiInterval.standard, BiInterval.mirrorWhite])
  obtain ⟨u, v, huv⟩ := hc I.mirrorWhite.oriented
  obtain ⟨x, hx⟩ := hs (I.mirrorWhite.toOriented.comp g'.toEmb) u
  obtain ⟨y, hy⟩ := hs (I.mirrorWhite.toOriented.comp g''.toEmb) v
  obtain ⟨z₁, hz₁⟩ := (τ.bijective whiteHalf).2 (leftFactor _ x)
  obtain ⟨z₂, hz₂⟩ := (τ.bijective whiteHalf).2 (rightFactor _ y)
  have hz : z₁ * z₂ = z₂ * z₁ := (τ.bijective whiteHalf).1 (by
    rw [map_mul, map_mul, hz₁, hz₂]
    exact commute_factors x y)
  have hp : g.IsPreserving := iff_of_true (fun a b h => h) rfl
  have h₁ : (e I).toStarAlgHom (r.white g z₁) = u :=
    (hw g g' (fun _ => rfl) z₁ x hz₁).trans hx
  have h₂ : (e I).toStarAlgHom (r.white g z₂) = v :=
    (hw' g g'' (fun t => (neg_neg (t : ℝ)).symm) z₂ y hz₂).trans hy
  have hab : r.white g z₁ * r.white g z₂ = r.white g z₂ * r.white g z₁ :=
    (((r.white_oriented g).map_mul hp z₁ z₂).symm.trans (congrArg _ hz)).trans
      ((r.white_oriented g).map_mul hp z₂ z₁)
  exact huv ((congrArg₂ (· * ·) h₁ h₂).symm.trans
    (((map_mul (e I).toStarAlgHom _ _).symm.trans (congrArg (e I).toStarAlgHom hab)).trans
      ((map_mul (e I).toStarAlgHom _ _).trans (congrArg₂ (· * ·) h₂ h₁))))

/-- A net of isomorphisms of noncommutative algebras has no coevaluation defect. -/
theorem not_isCoevaluation_of_noncommutative
    (hs : ∀ {I J : Interval} (f : Interval.Emb I J), Function.Surjective (A.map f))
    (hc : ∀ I, ∃ x y : (A.alg I).Elements, x * y ≠ y * x)
    (τ : Net.TensorProduct A.reverse A T) (s : BicolouredNet Net.trivial T) :
    ¬ Net.IsCoevaluation τ s := by
  rintro ⟨e, hb, -, hw, hw'⟩
  let I := BiInterval.standard
  let g : BiInterval.BlackEmb blackHalf I :=
    BiInterval.BlackEmb.incl (by norm_num [blackHalf])
      (by norm_num [blackHalf, I, BiInterval.standard])
  let g' : BiInterval.WhiteEmb blackHalf.reverse I.mirrorBlack :=
    BiInterval.WhiteEmb.incl (by norm_num [blackHalf, Interval.reverse, I, BiInterval.standard,
      BiInterval.mirrorBlack]) (by norm_num [blackHalf, Interval.reverse])
  let g'' : BiInterval.BlackEmb blackHalf I.mirrorBlack :=
    BiInterval.BlackEmb.incl (by norm_num [blackHalf])
      (by norm_num [blackHalf, I, BiInterval.standard, BiInterval.mirrorBlack])
  obtain ⟨u, v, huv⟩ := hc I.mirrorBlack.oriented
  obtain ⟨x, hx⟩ := hs (I.mirrorBlack.toOriented.comp g'.toEmb) u
  obtain ⟨y, hy⟩ := hs (I.mirrorBlack.toOriented.comp g''.toEmb) v
  obtain ⟨z₁, hz₁⟩ := (τ.bijective blackHalf).2 (leftFactor _ x)
  obtain ⟨z₂, hz₂⟩ := (τ.bijective blackHalf).2 (rightFactor _ y)
  have hz : z₁ * z₂ = z₂ * z₁ := (τ.bijective blackHalf).1 (by
    rw [map_mul, map_mul, hz₁, hz₂]
    exact commute_factors x y)
  have hp : g.IsPreserving := iff_of_true (fun a b h => h) rfl
  have h₁ : (e I).toStarAlgHom (s.black g z₁) = u :=
    (hw g g' (fun t => (neg_neg (t : ℝ)).symm) z₁ x hz₁).trans hx
  have h₂ : (e I).toStarAlgHom (s.black g z₂) = v :=
    (hw' g g'' (fun _ => rfl) z₂ y hz₂).trans hy
  have hab : s.black g z₁ * s.black g z₂ = s.black g z₂ * s.black g z₁ :=
    (((s.black_oriented g).map_mul hp z₁ z₂).symm.trans (congrArg _ hz)).trans
      ((s.black_oriented g).map_mul hp z₂ z₁)
  exact huv ((congrArg₂ (· * ·) h₁ h₂).symm.trans
    (((map_mul (e I).toStarAlgHom _ _).symm.trans (congrArg (e I).toStarAlgHom hab)).trans
      ((map_mul (e I).toStarAlgHom _ _).trans (congrArg₂ (· * ·) h₂ h₁))))

/-! ### Full dualisability -/

/-- The trivial net is fully dualisable. -/
theorem isFullyDualizable_trivial : Net.trivial.IsFullyDualizable :=
  have h : lineDefect.IsDefect := isEvaluation_line.isDefect Net.isConformal_trivial
  ⟨Net.trivial, Net.trivial, unitRight Net.trivial, unitRight Net.trivial, lineDefect, lineDefect,
    lineDefect, lineDefect, AdjunctionTests.lineAdjunction, AdjunctionTests.lineAdjunction,
    AdjunctionTests.lineAdjunction, AdjunctionTests.lineAdjunction, isEvaluation_line,
    isCoevaluation_line, h, h, h, h, AdjunctionTests.isDualizable_lineAdjunction,
    AdjunctionTests.isDualizable_lineAdjunction, AdjunctionTests.isDualizable_lineAdjunction,
    AdjunctionTests.isDualizable_lineAdjunction⟩

/-- A net of isomorphisms of noncommutative algebras is not fully dualisable. -/
theorem not_isFullyDualizable_of_noncommutative :
    ∀ A : Net, (∀ (I J : Interval) (f : Interval.Emb I J), Function.Surjective (A.map f)) →
      (∀ I, ∃ x y : (A.alg I).Elements, x * y ≠ y * x) → ¬ A.IsFullyDualizable :=
  fun _ hs hc ⟨_, _, τ, _, r, _, _, _, _, _, _, _, h, _⟩ =>
    not_isEvaluation_of_noncommutative (fun {_ _} f => hs _ _ f) hc τ r h

/-- All operators on `ℂ²`, transposed by reversing embeddings, are not fully dualisable. -/
theorem not_isFullyDualizable_transposeNet : ¬ SmallNets.transposeNet.IsFullyDualizable :=
  not_isFullyDualizable_of_noncommutative _
    (fun _ _ f x => ⟨SmallNets.transposeMap (SmallNets.reverses f) x, Subtype.ext (by
      refine (SmallNets.transposePower_transposePower _ _ _).trans ?_
      rw [Bool.xor_self]
      rfl)⟩)
    fun _ => ⟨⟨Plane.first, mem_allOperators _⟩, ⟨Plane.lift, mem_allOperators _⟩,
      fun h => Plane.first_mul_lift_ne (congrArg Subtype.val h)⟩

/-- **Adjoint defects are adjoint on both sides**: between conformal nets an adjunction gives one in
the other order, with dualisable counit and unit if the old unit and counit are dualisable. -/
theorem exists_adjunction_on_other_side :
    ∀ (A B : Net) (F : BicolouredNet A B) (G : BicolouredNet B A), A.IsConformal → B.IsConformal →
      F.IsDefect → G.IsDefect → ∀ a : BicolouredNet.Adjunction F G,
        ∃ b : BicolouredNet.Adjunction G F, (a.unit.IsDualizable → b.counit.IsDualizable) ∧
          (a.counit.IsDualizable → b.unit.IsDualizable) :=
  fun _ _ _ _ hA hB hF hG a => FurtherNotions.ConformalNets.exists_turned_adjunction hA hB hF hG a

/-- **One adjoint of each defect suffices** for a conformal net to be fully dualisable. -/
theorem isFullyDualizable_of_adjunctions :
    ∀ (A T T' : Net) (τ : Net.TensorProduct A A.reverse T) (τ' : Net.TensorProduct A.reverse A T')
      (r : BicolouredNet T Net.trivial) (r' : BicolouredNet Net.trivial T)
      (s : BicolouredNet Net.trivial T') (s' : BicolouredNet T' Net.trivial)
      (a : BicolouredNet.Adjunction r r') (b : BicolouredNet.Adjunction s s'),
      A.IsConformal → (∀ I, TopologicalSpace.SeparableSpace (T.alg I).space) →
        (∀ I, TopologicalSpace.SeparableSpace (T'.alg I).space) → Net.IsEvaluation τ r →
          Net.IsCoevaluation τ' s → r'.IsDefect → s'.IsDefect →
            a.unit.IsDualizable ∧ a.counit.IsDualizable →
              b.unit.IsDualizable ∧ b.counit.IsDualizable → A.IsFullyDualizable :=
  fun _ _ _ _ _ _ _ _ _ a b hA hT hT' hr hs hr' hs' ha hb =>
    FurtherNotions.ConformalNets.isFullyDualizable_of_adjunctions hA hT hT' hr hs hr' hs' a b ha hb

/-! ### Nets of functions -/

open FurtherNotions.ConformalNets

/-- **The evaluation and the coevaluation defect of the functions on a set are adjoint** to each
other, in both orders. -/
theorem exists_adjunctions_constantNet :
    ∀ (ι : Type) [DecidableEq ι],
      ∃ (T : Net) (τ : Net.TensorProduct (constantNet ι) (constantNet ι).reverse T)
        (τ' : Net.TensorProduct (constantNet ι).reverse (constantNet ι) T)
        (r : BicolouredNet T Net.trivial) (s : BicolouredNet Net.trivial T),
        Net.IsEvaluation τ r ∧ Net.IsCoevaluation τ' s ∧ r.IsDefect ∧ s.IsDefect ∧
          Nonempty (BicolouredNet.Adjunction r s) ∧ Nonempty (BicolouredNet.Adjunction s r) :=
  fun ι _ => ⟨_, tensorSquare ι, tensorSquare' ι, evaluation ι, coevaluation ι,
    isEvaluation_evaluation ι, isCoevaluation_coevaluation ι, isDefect_functionDefect _ _,
    isDefect_functionDefect _ _, ⟨evaluationAdjunction ι⟩, ⟨coevaluationAdjunction ι⟩⟩

/-- **For an infinite set the unit is not dualisable**, whichever right adjoint the evaluation
defect is given. -/
theorem not_isDualizable_unit_constantNet :
    ∀ (ι : Type) [DecidableEq ι] [Infinite ι] (T : Net)
      (τ : Net.TensorProduct (constantNet ι) (constantNet ι).reverse T)
      (r : BicolouredNet T Net.trivial) (r' : BicolouredNet Net.trivial T)
      (a : BicolouredNet.Adjunction r r'), Net.IsEvaluation τ r → r.IsDefect →
        ¬ a.unit.IsDualizable :=
  fun ι _ _ _ _ _ _ a hr hd => not_isDualizable_unit ι hr hd a

/-- **The functions on a set are fully dualisable exactly when the set is finite.** -/
theorem isFullyDualizable_constantNet_iff :
    ∀ (ι : Type) [DecidableEq ι], (constantNet ι).IsFullyDualizable ↔ Finite ι :=
  fun ι _ => FurtherNotions.ConformalNets.isFullyDualizable_constantNet_iff ι

/-- **Not every conformal net is fully dualisable**: the functions on the natural numbers form one
that is not. -/
theorem not_isFullyDualizable_functions :
    (constantNet ℕ).IsConformal ∧ ¬ (constantNet ℕ).IsFullyDualizable :=
  ⟨isConformal_constantNet, fun h => not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ))
    ((isFullyDualizable_constantNet_iff ℕ).1 h)⟩

/-- **Full dualisability depends on a net only up to isomorphism.** -/
theorem isFullyDualizable_of_iso :
    ∀ (A B : Net) (φ : ∀ I, NormalStarAlgHom (A.alg I).alg (B.alg I).alg),
      (∀ I, Function.Bijective (φ I).toStarAlgHom) →
        (∀ {I J : Interval} (f : Interval.Emb I J) x, φ J (A.map f x) = B.map f (φ I x)) →
          A.IsFullyDualizable → B.IsFullyDualizable :=
  fun _ _ φ hφ hn => FurtherNotions.ConformalNets.isFullyDualizable_of_iso φ hφ hn

/-- **A net is fully dualisable exactly when the opposite net is.** -/
theorem isFullyDualizable_reverse_iff :
    ∀ A : Net, A.reverse.IsFullyDualizable ↔ A.IsFullyDualizable :=
  fun _ => FurtherNotions.ConformalNets.isFullyDualizable_reverse_iff

/-! ### The Fock net -/

/-- **There is a fully dualisable conformal net of factors in which a proper subinterval has a
proper subalgebra**: all operators on the Fock spaces of the square-integrable functions on
intervals. -/
theorem exists_isFullyDualizable_not_surjective :
    ∃ A : Net, A.IsConformal ∧ A.IsIrreducible ∧ A.IsFullyDualizable ∧
      ∀ {I J : Interval} (f : Interval.Emb I J), f.range ≠ J.carrier →
        ¬ Function.Surjective (A.map f) :=
  ⟨FurtherNotions.FockNet.net, FurtherNotions.FockNet.isConformal, FurtherNotions.FockNet.isIrreducible,
    FurtherNotions.FockNet.isFullyDualizable, FurtherNotions.FockNet.not_surjective_map⟩

end ConformalNet.DualityTests

end
