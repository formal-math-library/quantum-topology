/-
Existence of the fusion of two defects.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.Continuations
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionOperators

/-!
# The fusion of two defects exists

Given a vacuum sector of each of two defects over a common net, the fusion of the two is built on
the horizontal fusion of these sectors.  Every bicoloured interval is embedded into the standard
one; its algebra is generated there by the images of the two parts, transposed when the
orientation is negative, and an embedding acts by conjugation with a moving unitary.

## Main results

* `FieldTheoryResults.ConformalNets.fusionNet`: the fused functor.
* `FieldTheoryResults.ConformalNets.nonempty_fusion`, `exists_fusion`: it is a fusion of the two defects.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] elementsAddCommMonoid elementsModule instElementsAddCommMonoid
  instElementsModule instElementsMul instElementsOne instElementsStar instHomCoe instElementsCoe
  instElementsRepCoe

open BiInterval

variable {A B C : Net}

/-- A continuation to the left parts of a composite is the composite of continuations. -/
theorem isLeftContinuation_comp {I J L : BiInterval} {g : Emb J L} {f : Emb I J}
    {g' : Emb J.leftPart L.leftPart} {f' : Emb I.leftPart J.leftPart}
    (hg : IsLeftContinuation g g') (hf : IsLeftContinuation f f') :
    IsLeftContinuation (g.comp f) (g'.comp f') := by
  intro x'
  refine ⟨fun h => ?_, fun x hx h => ?_⟩
  · have h₁ := (hf x').1 h
    exact ((hg (f'.toFun x')).1 (h₁.symm ▸ h)).trans h₁
  · have h₁ := (hf x').2 x hx h
    refine (hg (f'.toFun x')).2 (f.toFun x) h₁.symm ?_
    rcases h.lt_or_eq with h' | h'
    · exact (f.apply_neg h').le
    · rw [← h₁, (hf x').1 (hx ▸ h'.ge), ← hx]
      exact h

/-- A continuation to the right parts of a composite is the composite of continuations. -/
theorem isRightContinuation_comp {I J L : BiInterval} {g : Emb J L} {f : Emb I J}
    {g' : Emb J.rightPart L.rightPart} {f' : Emb I.rightPart J.rightPart}
    (hg : IsRightContinuation g g') (hf : IsRightContinuation f f') :
    IsRightContinuation (g.comp f) (g'.comp f') := by
  intro x'
  refine ⟨fun h => ?_, fun x hx h => ?_⟩
  · have h₁ := (hf x').1 h
    exact ((hg (f'.toFun x')).1 (h₁.symm ▸ h)).trans h₁
  · have h₁ := (hf x').2 x hx h
    refine (hg (f'.toFun x')).2 (f.toFun x) h₁.symm ?_
    rcases h.lt_or_eq with h' | h'
    · exact (f.apply_pos h').le
    · rw [← h₁, (hf x').1 (hx ▸ h'.ge), ← hx]
      exact h

/-- The identity continues the identity to the left parts. -/
theorem isLeftContinuation_id (I : BiInterval) :
    IsLeftContinuation (Emb.id I) (Emb.id I.leftPart) :=
  fun _ => ⟨fun _ => rfl, fun _ hx _ => hx.symm⟩

/-- The identity continues the identity to the right parts. -/
theorem isRightContinuation_id (I : BiInterval) :
    IsRightContinuation (Emb.id I) (Emb.id I.rightPart) :=
  fun _ => ⟨fun _ => rfl, fun _ hx _ => hx.symm⟩

/-- A chosen embedding of a bicoloured interval into the standard one. -/
def toStandard (I : BiInterval) : Emb I standard :=
  (I.nonempty_emb (J := standard) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))).some

/-- Its continuation to the left parts. -/
def toStandardLeft (I : BiInterval) : Emb I.leftPart standard.leftPart :=
  (toStandard I).exists_isLeftContinuation.choose

/-- Its continuation to the right parts. -/
def toStandardRight (I : BiInterval) : Emb I.rightPart standard.rightPart :=
  (toStandard I).exists_isRightContinuation.choose

/-- The two orientation bits agree when the embedding preserves the orientation. -/
theorem isPreserving_iff_bits {I J : BiInterval} (f : Emb I J) :
    f.IsPreserving ↔ ((I.positive = true) ↔ (J.positive = true)) := by
  show I.positive = J.positive ↔ _
  cases I.positive <;> cases J.positive <;> simp

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {H : Sector D D} {K : Sector E E}
  (G : Sector.Gluing H K) (j : G.space ≃ₗᵢ⋆[ℂ] G.space)

/-- The first defect on an interval, among the operators of the fusion. -/
def leftGen (I : BiInterval) : (D.alg I.leftPart).Elements →ₗ[ℂ] (allOperators G.space).Elements :=
  twist j I.positive ∘ₗ ofRep (leftOp G) ∘ₗ D.map (toStandardLeft I)

/-- The second defect on an interval, among the operators of the fusion. -/
def rightGen (I : BiInterval) :
    (E.alg I.rightPart).Elements →ₗ[ℂ] (allOperators G.space).Elements :=
  twist j I.positive ∘ₗ ofRep (rightOp G) ∘ₗ E.map (toStandardRight I)

/-- The generators of the fused defect on an interval. -/
def generators (I : BiInterval) : Set (G.space →L[ℂ] G.space) :=
  Set.range (fun x => (leftGen G j I x).1) ∪ Set.range fun y => (rightGen G j I y).1

/-- The algebra of the fused defect on an interval. -/
abbrev fusedAlg (I : BiInterval) : VonNeumannAlgCat.{0} where
  space := G.space
  alg := generated (generators G j I)

/-- The algebra of the fused defect among all operators. -/
def fusedIncl (I : BiInterval) :
    (fusedAlg G j I).Elements →ₗ[ℂ] (allOperators G.space).Elements :=
  ofRep (M := fusedAlg G j I) (fusedAlg G j I).alg.toStarSubalgebra.subtype

/-- The inclusion is injective. -/
theorem injective_fusedIncl (I : BiInterval) : Function.Injective (fusedIncl G j I) :=
  injective_ofRep_subtype _

/-- The inclusion is a homomorphism. -/
theorem isOrientedHom_fusedIncl (I : BiInterval) : IsOrientedHom True (fusedIncl G j I) :=
  isOrientedHom_rep _ (isNormalMap_subtype _)

variable {j} (hj : ∀ v, j (j v) = v) (hA : A.IsConformal) (hC : C.IsConformal)
  (hD : D.IsDefect) (hE : E.IsDefect)

include hj in
/-- The first map is a homomorphism. -/
theorem isOrientedHom_leftGen (I : BiInterval) : IsOrientedHom True (leftGen G j I) :=
  ((isOrientedHom_twist hj I.positive).comp
    ((isOrientedHom_rep _ (isNormalMap_leftOp G)).comp (D.map_oriented (toStandardLeft I))
      (r := I.positive = true) (true_iff _).symm.to_iff) (iff_of_true trivial Iff.rfl))

include hj in
/-- The second map is a homomorphism. -/
theorem isOrientedHom_rightGen (I : BiInterval) : IsOrientedHom True (rightGen G j I) :=
  ((isOrientedHom_twist hj I.positive).comp
    ((isOrientedHom_rep _ (isNormalMap_rightOp G)).comp (E.map_oriented (toStandardRight I))
      (r := I.positive = true) (true_iff _).symm.to_iff) (iff_of_true trivial Iff.rfl))

include hA hC hD hE in
/-- A unitary that carries the generators of `I` to those of their images in `J`. -/
theorem exists_fusedUnitary {I J : BiInterval} (f : Emb I J) :
    ∃ V ∈ unitary (G.space →L[ℂ] G.space),
      (∀ f' : Emb I.leftPart J.leftPart, IsLeftContinuation f f' → ∀ x,
        V * leftOp G (D.map (toStandardLeft I) x) * star V =
          leftOp G (D.map (toStandardLeft J) (D.map f' x))) ∧
      ∀ f' : Emb I.rightPart J.rightPart, IsRightContinuation f f' → ∀ y,
        V * rightOp G (E.map (toStandardRight I) y) * star V =
          rightOp G (E.map (toStandardRight J) (E.map f' y)) := by
  obtain ⟨l, hl⟩ := f.exists_isLeftContinuation
  obtain ⟨r, hr⟩ := f.exists_isRightContinuation
  have hsl := fun L => (toStandard L).exists_isLeftContinuation.choose_spec
  have hsr := fun L => (toStandard L).exists_isRightContinuation.choose_spec
  obtain ⟨V, hV, hV₁, hV₂⟩ := exists_mover G hA hC hD hE (toStandardLeft I)
    ((toStandardLeft J).comp l) (toStandardRight I) ((toStandardRight J).comp r)
    (fun x hx => ((hsl I x).1 hx).trans
      ((isLeftContinuation_comp (hsl J) hl x).1 hx).symm)
    (fun x hx => ((hsr I x).1 hx).trans
      ((isRightContinuation_comp (hsr J) hr x).1 hx).symm)
  refine ⟨V, hV, fun f' hf x => ?_, fun f' hf y => ?_⟩
  · rw [hV₁, D.map_comp]
    refine congrArg (fun e => leftOp G (D.map (toStandardLeft J) (D.map e x)))
      (Emb.ext (funext fun u => Subtype.ext ?_))
    rcases le_or_gt 0 (u : ℝ) with h | h
    · exact ((hl u).1 h).trans ((hf u).1 h).symm
    · exact ((hl u).2 ⟨u, u.2.1, h.le.trans I.hi_pos.le⟩ rfl h.le).trans
        ((hf u).2 _ rfl h.le).symm
  · rw [hV₂, E.map_comp]
    refine congrArg (fun e => rightOp G (E.map (toStandardRight J) (E.map e y)))
      (Emb.ext (funext fun u => Subtype.ext ?_))
    rcases le_or_gt (u : ℝ) 0 with h | h
    · exact ((hr u).1 h).trans ((hf u).1 h).symm
    · exact ((hr u).2 ⟨u, I.lo_neg.le.trans h.le, u.2.2⟩ rfl h.le).trans
        ((hf u).2 _ rfl h.le).symm

/-- The moving unitary of an embedding. -/
def fusedUnitary {I J : BiInterval} (f : Emb I J) : G.space →L[ℂ] G.space :=
  (exists_fusedUnitary G hA hC hD hE f).choose

/-- An embedding on the operators of the fusion. -/
def fusedOperator {I J : BiInterval} (f : Emb I J) :
    (fusedAlg G j I).Elements →ₗ[ℂ] (allOperators G.space).Elements :=
  twist j J.positive ∘ₗ conjBy (fusedUnitary G hA hC hD hE f) ∘ₗ twist j I.positive ∘ₗ
    fusedIncl G j I

include hj in
/-- An embedding acts as a homomorphism or an antihomomorphism. -/
theorem isOrientedHom_fusedOperator {I J : BiInterval} (f : Emb I J) :
    IsOrientedHom f.IsPreserving (fusedOperator G (j := j) hA hC hD hE f) :=
  (isOrientedHom_twist hj J.positive).comp
    ((isOrientedHom_conjBy (exists_fusedUnitary G hA hC hD hE f).choose_spec.1).comp
      ((isOrientedHom_twist hj I.positive).comp (isOrientedHom_fusedIncl G j I)
        (r := I.positive = true) (iff_true _).symm.to_iff)
      (r := I.positive = true) (true_iff _).symm.to_iff)
    ((isPreserving_iff_bits f).trans Iff.comm)

include hj in
/-- An embedding carries the first map to the first map. -/
theorem fusedOperator_leftGen {I J : BiInterval} (f : Emb I J)
    {f' : Emb I.leftPart J.leftPart} (hf : IsLeftContinuation f f')
    (x : (D.alg I.leftPart).Elements) (hx) :
    fusedOperator G (j := j) hA hC hD hE f ⟨(leftGen G j I x).1, hx⟩ =
      leftGen G j J (D.map f' x) := by
  show twist j J.positive (conjBy (fusedUnitary G hA hC hD hE f)
    (twist j I.positive (leftGen G j I x))) = _
  refine congrArg (twist j J.positive) ?_
  rw [show leftGen G j I x = twist j I.positive
    (toOperators (X := G.space) (leftOp G (D.map (toStandardLeft I) x))) from rfl, twist_twist hj]
  exact Subtype.ext ((exists_fusedUnitary G hA hC hD hE f).choose_spec.2.1 f' hf x)

include hj in
/-- An embedding carries the second map to the second map. -/
theorem fusedOperator_rightGen {I J : BiInterval} (f : Emb I J)
    {f' : Emb I.rightPart J.rightPart} (hf : IsRightContinuation f f')
    (y : (E.alg I.rightPart).Elements) (hy) :
    fusedOperator G (j := j) hA hC hD hE f ⟨(rightGen G j I y).1, hy⟩ =
      rightGen G j J (E.map f' y) := by
  show twist j J.positive (conjBy (fusedUnitary G hA hC hD hE f)
    (twist j I.positive (rightGen G j I y))) = _
  refine congrArg (twist j J.positive) ?_
  rw [show rightGen G j I y = twist j I.positive
    (toOperators (X := G.space) (rightOp G (E.map (toStandardRight I) y))) from rfl, twist_twist hj]
  exact Subtype.ext ((exists_fusedUnitary G hA hC hD hE f).choose_spec.2.2 f' hf y)

include hj in
/-- An embedding carries the algebra of `I` into that of `J`. -/
theorem fusedOperator_mem {I J : BiInterval} (f : Emb I J) (z : (fusedAlg G j I).Elements) :
    (fusedOperator G (j := j) hA hC hD hE f z).1 ∈ (fusedAlg G j J).alg := by
  refine operator_mem (S := generators G j I) le_rfl
    (isOrientedHom_fusedOperator G hj hA hC hD hE f) ?_ z
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · obtain ⟨f', hf'⟩ := f.exists_isLeftContinuation
    refine ⟨⟨_, subset_generated _ (Or.inl ⟨x, rfl⟩)⟩, rfl, ?_⟩
    rw [fusedOperator_leftGen G hj hA hC hD hE f hf']
    exact subset_generated _ (Or.inl ⟨_, rfl⟩)
  · obtain ⟨f', hf'⟩ := f.exists_isRightContinuation
    refine ⟨⟨_, subset_generated _ (Or.inr ⟨y, rfl⟩)⟩, rfl, ?_⟩
    rw [fusedOperator_rightGen G hj hA hC hD hE f hf']
    exact subset_generated _ (Or.inr ⟨_, rfl⟩)

/-- The map of an embedding in the fused defect. -/
def fusedMap {I J : BiInterval} (f : Emb I J) :
    (fusedAlg G j I).Elements →ₗ[ℂ] (fusedAlg G j J).Elements :=
  corestrict (fusedOperator G (j := j) hA hC hD hE f) _ (fusedOperator_mem G hj hA hC hD hE f)

/-- The first map of the fusion. -/
def fusedLeft (I : BiInterval) : NormalStarAlgHom (D.alg I.leftPart).alg (fusedAlg G j I).alg :=
  ((isOrientedHom_corestrict (isOrientedHom_leftGen G hj I) (fusedAlg G j I).alg
    fun x => subset_generated _ (Or.inl ⟨x, rfl⟩))).toNormalStarAlgHom trivial

/-- The second map of the fusion. -/
def fusedRight (I : BiInterval) : NormalStarAlgHom (E.alg I.rightPart).alg (fusedAlg G j I).alg :=
  ((isOrientedHom_corestrict (isOrientedHom_rightGen G hj I) (fusedAlg G j I).alg
    fun y => subset_generated _ (Or.inr ⟨y, rfl⟩))).toNormalStarAlgHom trivial

/-- The first map, as a map into all operators. -/
theorem coe_fusedLeft (I : BiInterval) (x : (D.alg I.leftPart).Elements) :
    (fusedLeft G hj I x).1 = (leftGen G j I x).1 :=
  coe_corestrict_hom (isOrientedHom_leftGen G hj I) _ _ _ _

/-- The second map, as a map into all operators. -/
theorem coe_fusedRight (I : BiInterval) (y : (E.alg I.rightPart).Elements) :
    (fusedRight G hj I y).1 = (rightGen G j I y).1 :=
  coe_corestrict_hom (isOrientedHom_rightGen G hj I) _ _ _ _

/-- The map of an embedding, as a map into all operators. -/
theorem coe_fusedMap {I J : BiInterval} (f : Emb I J) (z : (fusedAlg G j I).Elements) :
    (fusedMap G hj hA hC hD hE f z).1 = (fusedOperator G (j := j) hA hC hD hE f z).1 :=
  coe_corestrict _ _ _ _

/-- The first map is natural. -/
theorem fusedLeft_natural {I J : BiInterval} (f : Emb I J) (f' : Emb I.leftPart J.leftPart)
    (hf : IsLeftContinuation f f') (x : (D.alg I.leftPart).Elements) :
    fusedLeft G hj J (D.map f' x) = fusedMap G hj hA hC hD hE f (fusedLeft G hj I x) :=
  have hx := coe_fusedLeft G hj I x
  Subtype.ext ((coe_fusedLeft G hj J _).trans ((congrArg Subtype.val
    ((congrArg (fusedOperator G hA hC hD hE f) (Subtype.ext hx)).trans
      (fusedOperator_leftGen G hj hA hC hD hE f hf x (hx ▸ (fusedLeft G hj I x).2))).symm).trans
    (coe_fusedMap G hj hA hC hD hE f _).symm))

/-- The second map is natural. -/
theorem fusedRight_natural {I J : BiInterval} (f : Emb I J) (f' : Emb I.rightPart J.rightPart)
    (hf : IsRightContinuation f f') (y : (E.alg I.rightPart).Elements) :
    fusedRight G hj J (E.map f' y) = fusedMap G hj hA hC hD hE f (fusedRight G hj I y) :=
  have hy := coe_fusedRight G hj I y
  Subtype.ext ((coe_fusedRight G hj J _).trans ((congrArg Subtype.val
    ((congrArg (fusedOperator G hA hC hD hE f) (Subtype.ext hy)).trans
      (fusedOperator_rightGen G hj hA hC hD hE f hf y (hy ▸ (fusedRight G hj I y).2))).symm).trans
    (coe_fusedMap G hj hA hC hD hE f _).symm))

include hj in
/-- Two oriented homomorphisms out of the fused algebra that agree on both maps are equal. -/
theorem fused_ext {I J : BiInterval} {p : Prop}
    {φ ψ : (fusedAlg G j I).Elements →ₗ[ℂ] (fusedAlg G j J).Elements}
    (hφ : IsOrientedHom p φ) (hψ : IsOrientedHom p ψ)
    (hl : ∀ x, φ (fusedLeft G hj I x) = ψ (fusedLeft G hj I x))
    (hr : ∀ y, φ (fusedRight G hj I y) = ψ (fusedRight G hj I y)) : φ = ψ := by
  have hp : p ↔ (True ↔ p) := (true_iff _).symm.to_iff
  have h := operator_ext (S := generators G j I) le_rfl
    ((isOrientedHom_fusedIncl G j J).comp hφ hp) ((isOrientedHom_fusedIncl G j J).comp hψ hp) (by
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨fusedLeft G hj I x, coe_fusedLeft G hj I x, congrArg (fusedIncl G j J) (hl x)⟩
      · exact ⟨fusedRight G hj I y, coe_fusedRight G hj I y, congrArg (fusedIncl G j J) (hr y)⟩)
  exact LinearMap.ext fun z => injective_fusedIncl G j J (DFunLike.congr_fun h z)

/-- The fused algebra is generated by the values of both maps. -/
theorem isGeneratedBy_fused (I : BiInterval) : (fusedAlg G j I).alg.IsGeneratedBy
    (Set.range (fun x => (fusedLeft G hj I x).1) ∪ Set.range fun y => (fusedRight G hj I y).1) :=
  (congrArg (fusedAlg G j I).alg.IsGeneratedBy (congrArg₂ (fun s t => Set.range s ∪ Set.range t)
    (funext (coe_fusedLeft G hj I)) (funext (coe_fusedRight G hj I)))).mpr
    (isGeneratedBy_generated _)

/-- A white interval of `I` in its left part. -/
def whiteLift {L : Interval} {I : BiInterval} (g : WhiteEmb L I) : WhiteEmb L I.leftPart :=
  ⟨⟨fun u => ⟨g.toFun u, (g.toFun u).2.1,
    (g.neg u).le.trans (show (0 : ℝ) ≤ 1 / 3 by norm_num)⟩, g.toEmb.exists_extension⟩, g.neg⟩

/-- A black interval of `I` in its right part. -/
def blackLift {L : Interval} {I : BiInterval} (g : BlackEmb L I) : BlackEmb L I.rightPart :=
  ⟨⟨fun u => ⟨g.toFun u, (show (-(1 / 3) : ℝ) ≤ 0 by norm_num).trans (g.pos u).le,
    (g.toFun u).2.2⟩, g.toEmb.exists_extension⟩, g.pos⟩

include hj in
/-- The maps of embeddings are oriented homomorphisms. -/
theorem isOrientedHom_fusedMap {I J : BiInterval} (f : Emb I J) :
    IsOrientedHom f.IsPreserving (fusedMap G hj hA hC hD hE f) :=
  isOrientedHom_corestrict (isOrientedHom_fusedOperator G hj hA hC hD hE f) _ _

/-- **The fused functor of two defects**, on the fusion of two sectors. -/
def fusionNet : BicolouredNet A C where
  alg := fusedAlg G j
  map := fusedMap G hj hA hC hD hE
  white {_ I} g := (fusedLeft G hj I).toLinear ∘ₗ D.white (whiteLift g)
  black {_ I} g := (fusedRight G hj I).toLinear ∘ₗ E.black (blackLift g)
  map_oriented := isOrientedHom_fusedMap G hj hA hC hD hE
  white_oriented {_ I} g :=
    (IsOrientedHom.of_hom (fusedLeft G hj I)).comp (D.white_oriented (whiteLift g))
      (true_iff _).symm.to_iff
  black_oriented {_ I} g :=
    (IsOrientedHom.of_hom (fusedRight G hj I)).comp (E.black_oriented (blackLift g))
      (true_iff _).symm.to_iff
  map_injective {I J} f := by
    intro a b h
    have hv := (exists_fusedUnitary G hA hC hD hE f).choose_spec.1
    have h' : fusedOperator G (j := j) hA hC hD hE f a =
        fusedOperator G (j := j) hA hC hD hE f b :=
      Subtype.ext ((coe_fusedMap G hj hA hC hD hE f a).symm.trans
        ((congrArg Subtype.val h).trans (coe_fusedMap G hj hA hC hD hE f b)))
    have h₁ := (twist_twist hj J.positive _).symm.trans
      ((congrArg (twist j J.positive) h').trans (twist_twist hj J.positive _))
    have h₂ : twist j I.positive (fusedIncl G j I a) = twist j I.positive (fusedIncl G j I b) :=
      Subtype.ext (conj_cancel hv (congrArg Subtype.val h₁))
    have h₃ := (twist_twist hj I.positive _).symm.trans
      ((congrArg (twist j I.positive) h₂).trans (twist_twist hj I.positive _))
    exact injective_fusedIncl G j I h₃
  map_id I := by
    refine DFunLike.congr_fun (fused_ext G hj (I := I) (J := I)
      (isOrientedHom_fusedMap G hj hA hC hD hE (Emb.id I))
      (ψ := LinearMap.id) ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => absurd rfl h,
        isNormalMap_subtype (fusedAlg G j I).alg⟩ (fun x => ?_) fun y => ?_)
    · rw [← fusedLeft_natural G hj hA hC hD hE _ _ (isLeftContinuation_id I), D.map_id]
      rfl
    · rw [← fusedRight_natural G hj hA hC hD hE _ _ (isRightContinuation_id I), E.map_id]
      rfl
  map_comp {I J L} g f := by
    refine DFunLike.congr_fun (fused_ext G hj (isOrientedHom_fusedMap G hj hA hC hD hE (g.comp f))
      ((isOrientedHom_fusedMap G hj hA hC hD hE g).comp (isOrientedHom_fusedMap G hj hA hC hD hE f)
        ?_) (fun x => ?_) fun y => ?_)
    · show I.positive = L.positive ↔ (J.positive = L.positive ↔ I.positive = J.positive)
      cases I.positive <;> cases J.positive <;> cases L.positive <;> simp
    · obtain ⟨f', hf⟩ := f.exists_isLeftContinuation
      obtain ⟨g', hg⟩ := g.exists_isLeftContinuation
      rw [← fusedLeft_natural G hj hA hC hD hE _ _ (isLeftContinuation_comp hg hf), D.map_comp,
        LinearMap.comp_apply, ← fusedLeft_natural G hj hA hC hD hE _ _ hf,
        ← fusedLeft_natural G hj hA hC hD hE _ _ hg]
    · obtain ⟨f', hf⟩ := f.exists_isRightContinuation
      obtain ⟨g', hg⟩ := g.exists_isRightContinuation
      rw [← fusedRight_natural G hj hA hC hD hE _ _ (isRightContinuation_comp hg hf), E.map_comp,
        LinearMap.comp_apply, ← fusedRight_natural G hj hA hC hD hE _ _ hf,
        ← fusedRight_natural G hj hA hC hD hE _ _ hg]
  white_comp g f x := congrArg (fusedLeft G hj _) (D.white_comp (whiteLift g) f x)
  black_comp g f x := congrArg (fusedRight G hj _) (E.black_comp (blackLift g) f x)
  map_white {_ I J} f g x := by
    obtain ⟨f', hf⟩ := f.exists_isLeftContinuation
    show fusedLeft G hj J (D.white (whiteLift (f.compWhite g)) x) =
      fusedMap G hj hA hC hD hE f (fusedLeft G hj I (D.white (whiteLift g) x))
    rw [← fusedLeft_natural G hj hA hC hD hE f f' hf, ← D.map_white]
    exact congrArg (fun e => fusedLeft G hj J (D.white e x)) (WhiteEmb.ext (funext fun u =>
      Subtype.ext ((hf ((whiteLift g).toFun u)).2 (g.toFun u) rfl (g.neg u).le).symm))
  map_black {_ I J} f g x := by
    obtain ⟨f', hf⟩ := f.exists_isRightContinuation
    show fusedRight G hj J (E.black (blackLift (f.compBlack g)) x) =
      fusedMap G hj hA hC hD hE f (fusedRight G hj I (E.black (blackLift g) x))
    rw [← fusedRight_natural G hj hA hC hD hE f f' hf, ← E.map_black]
    exact congrArg (fun e => fusedRight G hj J (E.black e x)) (BlackEmb.ext (funext fun u =>
      Subtype.ext ((hf ((blackLift g).toFun u)).2 (g.toFun u) rfl (g.pos u).le).symm))

/-- **The fused functor is a fusion** when it is built from two vacuum sectors. -/
theorem nonempty_fusion (hH : H.IsVacuum) (hK : K.IsVacuum) :
    Nonempty (BicolouredNet.Fusion D E (fusionNet G hj hA hC hD hE)) := by
  refine ⟨{
    left := fusedLeft G hj
    right := fusedRight G hj
    left_natural := fusedLeft_natural G hj hA hC hD hE
    right_natural := fusedRight_natural G hj hA hC hD hE
    left_white := fun g g' h x => congrArg (fun e => fusedLeft G hj _ (D.white e x))
      (WhiteEmb.ext (funext fun u => Subtype.ext (h u)) : g' = whiteLift g)
    right_black := fun g g' h x => congrArg (fun e => fusedRight G hj _ (E.black e x))
      (BlackEmb.ext (funext fun u => Subtype.ext (h u)) : g' = blackLift g)
    generate := fun I => isGeneratedBy_fused G hj I
    realised := ⟨H, K, hH, hK, G, ?_⟩ }⟩
  obtain ⟨V, hV, hV₁, hV₂⟩ := exists_mover G hA hC hD hE (toStandardLeft standard)
    (Emb.id standard.leftPart) (toStandardRight standard) (Emb.id standard.rightPart)
    (fun x hx => ((toStandard standard).exists_isLeftContinuation.choose_spec x).1 hx)
    (fun x hx => ((toStandard standard).exists_isRightContinuation.choose_spec x).1 hx)
  let e : G.space ≃ₗᵢ[ℂ] G.space := Unitary.linearIsometryEquiv ⟨V, hV⟩
  have he : ∀ z, conjRep (fusedAlg G j standard).alg e z = V * z.1 * star V := fun z =>
    ContinuousLinearMap.ext fun v => rfl
  refine ⟨conjRep (fusedAlg G j standard).alg e, fun a b h => ?_,
    isNormalMap_conjRep _ e, fun x => ?_, fun y => ?_⟩
  · exact Subtype.ext (conj_cancel hV ((he a).symm.trans (h.trans (he b))))
  · refine (congrArg (G.ActsOnFirst _) (he (fusedLeft G hj standard x))).mpr ?_
    show G.ActsOnFirst _ (V * leftOp G (D.map (toStandardLeft standard) x) * star V)
    rw [hV₁, D.map_id]
    exact actsOnFirst_leftOp G x
  · refine (congrArg (G.ActsOnSecond _) (he (fusedRight G hj standard y))).mpr ?_
    show G.ActsOnSecond _ (V * rightOp G (E.map (toStandardRight standard) y) * star V)
    rw [hV₂, E.map_id]
    exact actsOnSecond_rightOp G y

omit hj hA hC hD hE in
/-- **Existence of the fusion of defects.** Two defects between conformal nets with vacuum
sectors have a fusion over the middle net. -/
theorem exists_fusion (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (hD : D.IsDefect) (hE : E.IsDefect) (hH : H.IsVacuum) (hK : K.IsVacuum) :
    ∃ F : BicolouredNet A C, Nonempty (BicolouredNet.Fusion D E F) := by
  have := hB.separable gluingInterval
  obtain ⟨S⟩ := nonempty_standardForm (B.alg gluingInterval).alg
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.firstBimodule K.secondBimodule
  let G : Sector.Gluing H K := ⟨S, R⟩
  obtain ⟨j, hj⟩ := exists_conjugation G.space
  exact ⟨_, nonempty_fusion G hj hA hC hD hE hH hK⟩

end FieldTheoryResults.ConformalNets
