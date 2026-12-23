/-
The two maps into the zigzag of the evaluation and the coevaluation of a net.
-/
import Canon.Lemmas.ConformalNet.Dual.ReadOriented
import Canon.Lemmas.ConformalNet.Dual.Stretched
import Canon.Lemmas.ConformalNet.HaagDuality
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.ConformalNet.Fusion

/-!
# The maps into a zigzag

A path that goes out, folds back and folds forward again is, straightened, an interval with a
segment of length `2` put in at the colour change. Its four pieces are a white end, the fold of
the second defect, the fold of the first defect and a black end. The first defect of the zigzag
owns the first and third piece and the second defect the others, so by the split property both map
into the stretched identity defect; the four pieces generate it by strong additivity.

## Main definitions

* `ConformalNet.BiInterval.zigzagFirst`, `zigzagSecond`, `zigzagThird`, `zigzagFourth`: the four
  pieces.

## Main results

* `ConformalNet.Net.IsConformal.exists_zigzagLeft`, `exists_zigzagRight`: the two maps, natural
  and compatible with white, respectively black, intervals.
* `ConformalNet.Net.IsConformal.isGeneratedBy_zigzag`: their images generate.
-/

open VonNeumannAlgebra Set

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- The image of a translated inclusion. -/
theorem Interval.Emb.range_eq_Icc_add {I J : Interval} (f : Interval.Emb I J) {c : ℝ}
    (h : ∀ t, (f t : ℝ) = t + c) : f.range = Icc (I.lo + c) (I.hi + c) := by
  rw [Interval.Emb.range, funext h, ← image_add_const_Icc, ← Subtype.range_coe (s := Icc I.lo I.hi),
    ← range_comp]
  rfl

namespace BiInterval

variable (I : BiInterval)

/-- The white end of a zigzag. -/
def zigzagFirst : Interval.Emb I.leftPart.toInterval I.stretch.toInterval :=
  Interval.Emb.incl (le_refl I.lo) (show (1 / 3 : ℝ) ≤ I.hi + 2 by linarith [I.hi_pos])

/-- The fold of the second defect of a zigzag. -/
def zigzagSecond : Interval.Emb I.rightPart.mirrorWhite.toInterval I.stretch.toInterval :=
  Interval.Emb.shift (2 / 3) (show I.lo ≤ -(1 / 3) + 2 / 3 by linarith [I.lo_neg])
    (show - -(1 / 3 : ℝ) + 2 / 3 ≤ I.hi + 2 by linarith [I.hi_pos])

/-- The fold of the first defect of a zigzag. -/
def zigzagThird : Interval.Emb I.leftPart.mirrorBlack.toInterval I.stretch.toInterval :=
  Interval.Emb.shift (4 / 3) (show I.lo ≤ -(1 / 3) + 4 / 3 by linarith [I.lo_neg])
    (show (1 / 3 : ℝ) + 4 / 3 ≤ I.hi + 2 by linarith [I.hi_pos])

/-- The black end of a zigzag. -/
def zigzagFourth : Interval.Emb I.rightPart.toInterval I.stretch.toInterval :=
  Interval.Emb.shift 2 (show I.lo ≤ -(1 / 3) + 2 by linarith [I.lo_neg]) (le_refl (I.hi + 2))

/-- The two pieces of the first defect stay apart. -/
theorem disjoint_zigzagFirst_zigzagThird :
    Disjoint I.zigzagFirst.range I.zigzagThird.range := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hu : (u : ℝ) ≤ 1 / 3 := u.2.2
  have hv' : -(1 / 3 : ℝ) ≤ v := v.2.1
  have hv'' : (v : ℝ) + 4 / 3 = u := hv
  linarith

/-- The two pieces of the second defect stay apart. -/
theorem disjoint_zigzagSecond_zigzagFourth :
    Disjoint I.zigzagSecond.range I.zigzagFourth.range := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hu : (u : ℝ) ≤ - -(1 / 3) := u.2.2
  have hv' : -(1 / 3 : ℝ) ≤ v := v.2.1
  have hv'' : (v : ℝ) + 2 = u + 2 / 3 := hv
  linarith

variable {I} {J : BiInterval}

/-- The white end is natural. -/
theorem zigzagFirst_natural {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') (x : I.leftPart.toInterval.carrier) :
    (J.zigzagFirst (f'.toFun x) : ℝ) = f.stretch.toFun (I.zigzagFirst x) := by
  show (f'.toFun x : ℝ) = _
  obtain ⟨h₁, h₂⟩ : I.lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 / 3 := x.2
  rcases le_or_gt (x : ℝ) 0 with hx | hx
  · rw [(h x).2 ⟨x, h₁, hx.trans I.hi_pos.le⟩ rfl hx,
      Emb.stretch_apply_nonpos f (I.zigzagFirst x) ⟨x, h₁, hx.trans I.hi_pos.le⟩ hx rfl]
  · rw [(h x).1 hx.le, Emb.stretch_apply_mid f (I.zigzagFirst x) hx.le
      (show (x : ℝ) ≤ 2 by linarith)]
    rfl

/-- The black end is natural. -/
theorem zigzagFourth_natural {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') (x : I.rightPart.toInterval.carrier) :
    (J.zigzagFourth (f'.toFun x) : ℝ) = f.stretch.toFun (I.zigzagFourth x) := by
  show (f'.toFun x : ℝ) + 2 = _
  obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ (x : ℝ) ∧ (x : ℝ) ≤ I.hi := x.2
  rcases lt_or_ge (x : ℝ) 0 with hx | hx
  · rw [(h x).1 hx.le, Emb.stretch_apply_mid f (I.zigzagFourth x)
      (show (0 : ℝ) ≤ (x : ℝ) + 2 by linarith) (show (x : ℝ) + 2 ≤ 2 by linarith)]
    rfl
  · rw [(h x).2 ⟨x, I.lo_neg.le.trans hx, h₂⟩ rfl hx,
      Emb.stretch_apply_nonneg f (I.zigzagFourth x) ⟨x, I.lo_neg.le.trans hx, h₂⟩ hx rfl]

/-- The fold of the first defect is natural: the continuation is the identity there. -/
theorem zigzagThird_natural {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') (x : I.leftPart.mirrorBlack.toInterval.carrier) :
    (J.zigzagThird (f'.blackDouble.toFun x) : ℝ) = f.stretch.toFun (I.zigzagThird x) := by
  obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 / 3 := x.2
  have hm : |(x : ℝ)| ∈ I.leftPart.toInterval.carrier :=
    ⟨(I.lo_neg.le.trans (abs_nonneg _) : I.lo ≤ |(x : ℝ)|), abs_le.2 ⟨h₁, h₂⟩⟩
  have e := (h ⟨_, hm⟩).1 (abs_nonneg (x : ℝ))
  have d := Emb.isBlackDouble_blackDouble f' ⟨_, hm⟩ x (abs_nonneg (x : ℝ))
  have hx : (f'.blackDouble.toFun x : ℝ) = x := by
    rcases le_or_gt 0 (x : ℝ) with hx | hx
    · rw [d.1 (abs_of_nonneg hx).symm, e]
      exact abs_of_nonneg hx
    · rw [d.2 (show (x : ℝ) = -|(x : ℝ)| by rw [abs_of_neg hx, neg_neg]), e]
      show -|(x : ℝ)| = x
      rw [abs_of_neg hx, neg_neg]
  show (f'.blackDouble.toFun x : ℝ) + 4 / 3 = _
  rw [hx, Emb.stretch_apply_mid f (I.zigzagThird x) (show (0 : ℝ) ≤ (x : ℝ) + 4 / 3 by linarith)
    (show (x : ℝ) + 4 / 3 ≤ 2 by linarith)]
  rfl

/-- The fold of the second defect is natural: the continuation is the identity there. -/
theorem zigzagSecond_natural {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') (x : I.rightPart.mirrorWhite.toInterval.carrier) :
    (J.zigzagSecond (f'.whiteDouble.toFun x) : ℝ) = f.stretch.toFun (I.zigzagSecond x) := by
  obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ (x : ℝ) ∧ (x : ℝ) ≤ - -(1 / 3) := x.2
  rw [neg_neg] at h₂
  have hm : -|(x : ℝ)| ∈ I.rightPart.toInterval.carrier :=
    ⟨(neg_le_neg (abs_le.2 ⟨h₁, h₂⟩) : -(1 / 3 : ℝ) ≤ -|(x : ℝ)|),
      ((neg_nonpos.2 (abs_nonneg _)).trans I.hi_pos.le : -|(x : ℝ)| ≤ I.hi)⟩
  have e := (h ⟨_, hm⟩).1 (neg_nonpos.2 (abs_nonneg (x : ℝ)))
  have d := Emb.isWhiteDouble_whiteDouble f' ⟨_, hm⟩ x (neg_nonpos.2 (abs_nonneg (x : ℝ)))
  have hx : (f'.whiteDouble.toFun x : ℝ) = x := by
    rcases le_or_gt (x : ℝ) 0 with hx | hx
    · rw [d.1 (show (x : ℝ) = -|(x : ℝ)| by rw [abs_of_nonpos hx, neg_neg]), e]
      show -|(x : ℝ)| = x
      rw [abs_of_nonpos hx, neg_neg]
    · rw [d.2 (show (x : ℝ) = - -|(x : ℝ)| by rw [neg_neg, abs_of_pos hx]), e]
      show - -|(x : ℝ)| = x
      rw [neg_neg, abs_of_pos hx]
  show (f'.whiteDouble.toFun x : ℝ) + 2 / 3 = _
  rw [hx, Emb.stretch_apply_mid f (I.zigzagSecond x) (show (0 : ℝ) ≤ (x : ℝ) + 2 / 3 by linarith)
    (show (x : ℝ) + 2 / 3 ≤ 2 by linarith)]
  rfl

end BiInterval

namespace Net

open BiInterval

variable {A P : Net}

/-- A map of coordinates that commutes with an embedding does so between oriented segments. -/
private theorem oriented_comm {M N M' N' : BiInterval} {s : Interval.Emb M.toInterval N.toInterval}
    {s' : Interval.Emb M'.toInterval N'.toInterval} {f : BiInterval.Emb M M'}
    {g : BiInterval.Emb N N'} (h : ∀ x, (s' (f.toFun x) : ℝ) = g.toFun (s x)) :
    (readOriented s').comp f.oriented = g.oriented.comp (readOriented s) :=
  (readOriented_comp s' f.toEmb).symm.trans
    ((readOriented_congr h).trans (readOriented_comp g.toEmb s))

/-- **The map of the first defect into a zigzag**: the white end and a fold. -/
theorem IsConformal.exists_zigzagLeft (hA : A.IsConformal) {X : BicolouredNet A P}
    (e : ∀ I, NormalStarAlgHom (X.alg I).alg
      (spatialTensor (A.alg I.oriented).alg (A.alg I.mirrorBlack.oriented).alg))
    (he : ∀ I, Function.Bijective (e I).toStarAlgHom)
    (hl : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) z x, e I z = leftFactor _ x →
      e J (X.map f z) = leftFactor _ (A.map f.oriented x))
    (hr : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) z y, e I z = rightFactor _ y →
      e J (X.map f z) = rightFactor _ (A.map f.blackDouble.oriented y))
    (hw : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) x,
      e I (X.white g x) = leftFactor _ (A.map (I.toOriented.comp g.toEmb) x)) :
    ∃ l : ∀ I : BiInterval, NormalStarAlgHom (X.alg I.leftPart).alg
        ((BicolouredNet.identity A).stretched.alg I).alg,
      (∀ I z x, e _ z = leftFactor _ x → l I z = A.map (readOriented I.zigzagFirst) x) ∧
      (∀ I z y, e _ z = rightFactor _ y → l I z = A.map (readOriented I.zigzagThird) y) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (f' : BiInterval.Emb I.leftPart J.leftPart), IsLeftContinuation f f' →
          ∀ x, l J (X.map f' x) = (BicolouredNet.identity A).stretched.map f (l I x)) ∧
      ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
        (g' : BiInterval.WhiteEmb K I.leftPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
          ∀ x, l I (X.white g' x) = (BicolouredNet.identity A).stretched.white g x := by
  have h : ∀ I : BiInterval, ∃ l : NormalStarAlgHom (X.alg I.leftPart).alg
      (A.alg I.stretch.oriented).alg,
      (∀ z x, e _ z = leftFactor _ x → l z = A.map (readOriented I.zigzagFirst) x) ∧
        ∀ z y, e _ z = rightFactor _ y → l z = A.map (readOriented I.zigzagThird) y := fun I => by
    obtain ⟨Φ, hΦl, hΦr⟩ := hA.split (readOriented I.zigzagFirst) (readOriented I.zigzagThird)
      (isPreserving_readOriented (Interval.Emb.isPreserving_incl _ _) rfl)
      (isPreserving_readOriented (Interval.Emb.isPreserving_shift _ _ _) rfl)
      (disjoint_range_readOriented I.disjoint_zigzagFirst_zigzagThird)
    exact ⟨Φ.comp (e I.leftPart), fun z x hz => (congrArg Φ hz).trans (hΦl x),
      fun z y hz => (congrArg Φ hz).trans (hΦr y)⟩
  choose l hl₁ hl₂ using h
  refine ⟨l, hl₁, hl₂, fun {I J} f f' hf x => ?_, fun {K I} g g' hg x => ?_⟩
  · have hiff : f'.IsPreserving ↔ (True ↔ f'.IsPreserving) :=
      ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩
    have hiff' : f'.IsPreserving ↔ (f.stretch.oriented.IsPreserving ↔ True) := by
      rw [BiInterval.Emb.isPreserving_oriented, iff_true]
      exact Iff.rfl
    refine LinearMap.congr_fun (IsOrientedHom.ext_of_tensor
      ((IsOrientedHom.of_hom (l J)).comp (X.map_oriented f') hiff)
      ((A.isOrientedHom f.stretch.oriented).comp (IsOrientedHom.of_hom (l I)) hiff')
      (e I.leftPart) (he _) (fun z u hz => ?_) fun z u hz => ?_) x
    · show l J (X.map f' z) = A.map f.stretch.oriented (l I z)
      rw [hl₁ J _ _ (hl f' z u hz), hl₁ I z u hz, ← A.map_comp, ← A.map_comp,
        oriented_comm (zigzagFirst_natural hf)]
    · show l J (X.map f' z) = A.map f.stretch.oriented (l I z)
      rw [hl₂ J _ _ (hr f' z u hz), hl₂ I z u hz, ← A.map_comp, ← A.map_comp,
        oriented_comm (zigzagThird_natural hf)]
  · refine (hl₁ I _ _ (hw g' x)).trans ?_
    rw [← A.map_comp, readOriented_comp_toOriented]
    exact congrArg (fun h => A.map (I.stretch.toOriented.comp h) x)
      (Interval.Emb.ext (funext fun u => Subtype.ext (hg u)))

/-- **The map of the second defect into a zigzag**: a fold and the black end. -/
theorem IsConformal.exists_zigzagRight (hA : A.IsConformal) {Y : BicolouredNet P A}
    (e : ∀ I, NormalStarAlgHom (Y.alg I).alg
      (spatialTensor (A.alg I.mirrorWhite.oriented).alg (A.alg I.oriented).alg))
    (he : ∀ I, Function.Bijective (e I).toStarAlgHom)
    (hl : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) z x, e I z = leftFactor _ x →
      e J (Y.map f z) = leftFactor _ (A.map f.whiteDouble.oriented x))
    (hr : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) z y, e I z = rightFactor _ y →
      e J (Y.map f z) = rightFactor _ (A.map f.oriented y))
    (hb : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) x,
      e I (Y.black g x) = rightFactor _ (A.map (I.toOriented.comp g.toEmb) x)) :
    ∃ r : ∀ I : BiInterval, NormalStarAlgHom (Y.alg I.rightPart).alg
        ((BicolouredNet.identity A).stretched.alg I).alg,
      (∀ I z x, e _ z = leftFactor _ x → r I z = A.map (readOriented I.zigzagSecond) x) ∧
      (∀ I z y, e _ z = rightFactor _ y → r I z = A.map (readOriented I.zigzagFourth) y) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (f' : BiInterval.Emb I.rightPart J.rightPart), IsRightContinuation f f' →
          ∀ x, r J (Y.map f' x) = (BicolouredNet.identity A).stretched.map f (r I x)) ∧
      ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
        (g' : BiInterval.BlackEmb K I.rightPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
          ∀ x, r I (Y.black g' x) = (BicolouredNet.identity A).stretched.black g x := by
  have h : ∀ I : BiInterval, ∃ r : NormalStarAlgHom (Y.alg I.rightPart).alg
      (A.alg I.stretch.oriented).alg,
      (∀ z x, e _ z = leftFactor _ x → r z = A.map (readOriented I.zigzagSecond) x) ∧
        ∀ z y, e _ z = rightFactor _ y → r z = A.map (readOriented I.zigzagFourth) y := fun I => by
    obtain ⟨Φ, hΦl, hΦr⟩ := hA.split (readOriented I.zigzagSecond) (readOriented I.zigzagFourth)
      (isPreserving_readOriented (Interval.Emb.isPreserving_shift _ _ _) rfl)
      (isPreserving_readOriented (Interval.Emb.isPreserving_shift _ _ _) rfl)
      (disjoint_range_readOriented I.disjoint_zigzagSecond_zigzagFourth)
    exact ⟨Φ.comp (e I.rightPart), fun z x hz => (congrArg Φ hz).trans (hΦl x),
      fun z y hz => (congrArg Φ hz).trans (hΦr y)⟩
  choose r hr₁ hr₂ using h
  refine ⟨r, hr₁, hr₂, fun {I J} f f' hf x => ?_, fun {K I} g g' hg x => ?_⟩
  · have hiff : f'.IsPreserving ↔ (True ↔ f'.IsPreserving) :=
      ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩
    have hiff' : f'.IsPreserving ↔ (f.stretch.oriented.IsPreserving ↔ True) := by
      rw [BiInterval.Emb.isPreserving_oriented, iff_true]
      exact Iff.rfl
    refine LinearMap.congr_fun (IsOrientedHom.ext_of_tensor
      ((IsOrientedHom.of_hom (r J)).comp (Y.map_oriented f') hiff)
      ((A.isOrientedHom f.stretch.oriented).comp (IsOrientedHom.of_hom (r I)) hiff')
      (e I.rightPart) (he _) (fun z u hz => ?_) fun z u hz => ?_) x
    · show r J (Y.map f' z) = A.map f.stretch.oriented (r I z)
      rw [hr₁ J _ _ (hl f' z u hz), hr₁ I z u hz, ← A.map_comp, ← A.map_comp,
        oriented_comm (zigzagSecond_natural hf)]
    · show r J (Y.map f' z) = A.map f.stretch.oriented (r I z)
      rw [hr₂ J _ _ (hr f' z u hz), hr₂ I z u hz, ← A.map_comp, ← A.map_comp,
        oriented_comm (zigzagFourth_natural hf)]
  · refine (hr₂ I _ _ (hb g' x)).trans ?_
    rw [← A.map_comp, readOriented_comp_toOriented]
    refine congrArg (fun h => A.map (I.stretch.toOriented.comp h) x)
      (Interval.Emb.ext (funext fun u => Subtype.ext ?_))
    show (g'.toFun u : ℝ) + 2 = (g.toFun u : ℝ) + 2
    rw [hg]

/-- A von Neumann algebra with the images of two pieces of an interval has that of the
interval. -/
theorem IsConformal.mem_of_cover (hA : A.IsConformal) {I J K L : Interval}
    (f : Interval.Emb I K) (g : Interval.Emb J K) (hcov : f.range ∪ g.range = K.carrier)
    (h : Interval.Emb K L) (hh : h.IsPreserving) (R : VonNeumannAlgebra (A.alg L).space)
    (hf : ∀ x, (A.map (h.comp f) x).1 ∈ R) (hg : ∀ y, (A.map (h.comp g) y).1 ∈ R)
    (z : (A.alg K).Elements) : (A.map h z).1 ∈ R := by
  refine IsNormalMap.apply_mem_of_generators (hA.le_generated f g hcov)
    (A.normalMapHom h hh).rep (A.normalMapHom h hh).isNormalMap_rep R ?_ z
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨A.map f x, rfl, Set.mem_of_eq_of_mem (congrArg Subtype.val (A.map_comp h f x)).symm (hf x)⟩
  · exact ⟨A.map g y, rfl, Set.mem_of_eq_of_mem (congrArg Subtype.val (A.map_comp h g y)).symm (hg y)⟩

/-- An algebra that holds the four pieces holds the whole zigzag. -/
theorem IsConformal.mem_of_zigzag (hA : A.IsConformal) (I : BiInterval)
    (R : VonNeumannAlgebra (A.alg I.stretch.oriented).space)
    (h₁ : ∀ x, (A.map (readOriented I.zigzagFirst) x).1 ∈ R)
    (h₂ : ∀ x, (A.map (readOriented I.zigzagSecond) x).1 ∈ R)
    (h₃ : ∀ x, (A.map (readOriented I.zigzagThird) x).1 ∈ R)
    (h₄ : ∀ x, (A.map (readOriented I.zigzagFourth) x).1 ∈ R)
    (z : (A.alg I.stretch.oriented).Elements) : z.1 ∈ R := by
  have hlo := I.lo_neg
  have hhi := I.hi_pos
  let Q₀ : BiInterval := ⟨⟨I.lo, 1, by linarith⟩, hlo, one_pos, I.positive⟩
  let Q₁ : BiInterval := ⟨⟨I.lo, 5 / 3, by linarith⟩, hlo, by norm_num, I.positive⟩
  let a : Interval.Emb I.leftPart.toInterval Q₀.toInterval :=
    Interval.Emb.incl (le_refl I.lo) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  let b : Interval.Emb I.rightPart.mirrorWhite.toInterval Q₀.toInterval :=
    Interval.Emb.shift (2 / 3) (show I.lo ≤ -(1 / 3) + 2 / 3 by linarith)
      (show - -(1 / 3 : ℝ) + 2 / 3 ≤ 1 by norm_num)
  let u : Interval.Emb Q₀.toInterval Q₁.toInterval :=
    Interval.Emb.incl (le_refl I.lo) (show (1 : ℝ) ≤ 5 / 3 by norm_num)
  let c : Interval.Emb I.leftPart.mirrorBlack.toInterval Q₁.toInterval :=
    Interval.Emb.shift (4 / 3) (show I.lo ≤ -(1 / 3) + 4 / 3 by linarith)
      (show (1 / 3 : ℝ) + 4 / 3 ≤ 5 / 3 by norm_num)
  let v : Interval.Emb Q₁.toInterval I.stretch.toInterval :=
    Interval.Emb.incl (le_refl I.lo) (show (5 / 3 : ℝ) ≤ I.hi + 2 by linarith)
  have ha : a.range = Icc I.lo (1 / 3) :=
    (range_eq_Icc_of_forall_eq a fun _ => rfl)
  have hu : u.range = Icc I.lo 1 := range_eq_Icc_of_forall_eq u fun _ => rfl
  have hv : v.range = Icc I.lo (5 / 3) := range_eq_Icc_of_forall_eq v fun _ => rfl
  have hab : a.range ∪ b.range = Q₀.toInterval.carrier := by
    rw [ha, b.range_eq_Icc_add fun _ => rfl,
      show I.rightPart.mirrorWhite.lo + 2 / 3 = 1 / 3 by
        norm_num [BiInterval.mirrorWhite, BiInterval.rightPart],
      show I.rightPart.mirrorWhite.hi + 2 / 3 = 1 by
        norm_num [BiInterval.mirrorWhite, BiInterval.rightPart]]
    exact Icc_union_Icc_eq_Icc (by linarith) (by norm_num)
  have huc : u.range ∪ c.range = Q₁.toInterval.carrier := by
    rw [hu, c.range_eq_Icc_add fun _ => rfl,
      show I.leftPart.mirrorBlack.lo + 4 / 3 = 1 by
        norm_num [BiInterval.mirrorBlack, BiInterval.leftPart],
      show I.leftPart.mirrorBlack.hi + 4 / 3 = 5 / 3 by
        norm_num [BiInterval.mirrorBlack, BiInterval.leftPart]]
    exact Icc_union_Icc_eq_Icc (by linarith) (by norm_num)
  have hvd : v.range ∪ I.zigzagFourth.range = I.stretch.toInterval.carrier := by
    rw [hv, I.zigzagFourth.range_eq_Icc_add fun _ => rfl,
      show I.rightPart.lo + 2 = 5 / 3 by norm_num [BiInterval.rightPart]]
    exact Icc_union_Icc_eq_Icc (by linarith) (show (5 / 3 : ℝ) ≤ I.hi + 2 by linarith)
  have hvp : (readOriented v).IsPreserving :=
    isPreserving_readOriented (Interval.Emb.isPreserving_incl _ _) rfl
  have hu' := hA.mem_of_cover (readOriented a) (readOriented b) (union_range_readOriented hab)
    ((readOriented v).comp (readOriented u))
    ((Interval.Emb.isPreserving_comp _ _).2
      (iff_of_true hvp (isPreserving_readOriented (Interval.Emb.isPreserving_incl _ _) rfl))) R
    (fun x => by
      rw [← readOriented_comp, ← readOriented_comp,
        readOriented_congr (f := (v.comp u).comp a) (g := I.zigzagFirst) fun _ => rfl]
      exact h₁ x)
    fun x => by
      rw [← readOriented_comp, ← readOriented_comp,
        readOriented_congr (f := (v.comp u).comp b) (g := I.zigzagSecond) fun _ => rfl]
      exact h₂ x
  have hv' := hA.mem_of_cover (readOriented u) (readOriented c) (union_range_readOriented huc)
    (readOriented v) hvp R hu' fun x => by
      rw [← readOriented_comp, readOriented_congr (f := v.comp c) (g := I.zigzagThird) fun _ => rfl]
      exact h₃ x
  rw [← A.map_id _ z]
  exact hA.mem_of_cover (readOriented v) (readOriented I.zigzagFourth)
    (union_range_readOriented hvd) (Interval.Emb.id _) Interval.Emb.isPreserving_id R hv' h₄ z

/-- **The images of the two maps into a zigzag generate it.** -/
theorem IsConformal.isGeneratedBy_zigzag (hA : A.IsConformal) {I : BiInterval}
    {M N : VonNeumannAlgCat.{0}}
    (eM : NormalStarAlgHom M.alg
      (spatialTensor (A.alg I.leftPart.oriented).alg (A.alg I.leftPart.mirrorBlack.oriented).alg))
    (heM : Function.Surjective eM.toStarAlgHom)
    (eN : NormalStarAlgHom N.alg
      (spatialTensor (A.alg I.rightPart.mirrorWhite.oriented).alg
        (A.alg I.rightPart.oriented).alg))
    (heN : Function.Surjective eN.toStarAlgHom)
    (l : NormalStarAlgHom M.alg (A.alg I.stretch.oriented).alg)
    (r : NormalStarAlgHom N.alg (A.alg I.stretch.oriented).alg)
    (hl₁ : ∀ z x, eM z = leftFactor _ x → l z = A.map (readOriented I.zigzagFirst) x)
    (hl₂ : ∀ z y, eM z = rightFactor _ y → l z = A.map (readOriented I.zigzagThird) y)
    (hr₁ : ∀ z x, eN z = leftFactor _ x → r z = A.map (readOriented I.zigzagSecond) x)
    (hr₂ : ∀ z y, eN z = rightFactor _ y → r z = A.map (readOriented I.zigzagFourth) y) :
    (A.alg I.stretch.oriented).alg.IsGeneratedBy
      (Set.range (fun x => (l x).1) ∪ Set.range fun y => (r y).1) := by
  refine ⟨by rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩) <;> exact SetLike.coe_mem _, fun R hR w hw => ?_⟩
  refine hA.mem_of_zigzag I R (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) ⟨w, hw⟩
  · obtain ⟨z, hz⟩ := heM (leftFactor _ x)
    rw [← hl₁ z x hz]
    exact hR (Or.inl ⟨z, rfl⟩)
  · obtain ⟨z, hz⟩ := heN (leftFactor _ x)
    rw [← hr₁ z x hz]
    exact hR (Or.inr ⟨z, rfl⟩)
  · obtain ⟨z, hz⟩ := heM (rightFactor _ x)
    rw [← hl₂ z x hz]
    exact hR (Or.inl ⟨z, rfl⟩)
  · obtain ⟨z, hz⟩ := heN (rightFactor _ x)
    rw [← hr₂ z x hz]
    exact hR (Or.inr ⟨z, rfl⟩)

end Net

end ConformalNet
