import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.LocalisationSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus

/-!
# New smooth points from old ones

Smooth points pull back along maps of prestacks, compose with smooth points of another prestack,
and stay smooth after inverting an element, in each case as far as the new affine exists.

## Main results

* `DerivedGeometry.Prestack.exists_smooth_pullback`: base change along a map from an affine.
* `DerivedGeometry.Prestack.isSmoothPoint_of_isPullback`: base change.
* `DerivedGeometry.Prestack.isSmoothPoint_comp`: composition.
* `DerivedGeometry.Prestack.isSmoothPoint_localisation`: inverting an element.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open CategoryTheory.Limits (pullbackLeftPullbackSndIso pullbackLeftPullbackSndIso_hom_fst)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} [Quasicategory Y.points]

omit [Quasicategory Y.points] in
/-- Smoothness of a composite in a complex over the points of a prestack. -/
private theorem isSmooth_of_compStruct {P : SSet.{u + 1}} (φ : P ⟶ Y.points) {a b c : P _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge b c} {e : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₁ e₂ e)
    (h₁ : animatedAlgebras.IsSmooth ((e₁.map φ).map Y.proj).edge)
    (h₂ : animatedAlgebras.IsSmooth ((e₂.map φ).map Y.proj).edge) :
    animatedAlgebras.IsSmooth ((e.map φ).map Y.proj).edge :=
  animatedAlgebras.IsSmooth.comp ((t.map φ).map Y.proj) h₁ h₂

/-- The class at the end of a factored edge is the image of the class at its middle. -/
private theorem pointMap_hom_eq {P Q : SSet.{u + 1}} (g : P ⟶ Q) (pA : Q ⟶ animatedAlgebras k)
    {a : Q _⦋0⦌} {v w : P _⦋0⦌} {e₀ : SSet.Edge a (g.app _ v)} {ε : SSet.Edge v w}
    {e₁ : SSet.Edge a (g.app _ w)} (t : SSet.Edge.CompStruct e₀ (ε.map g) e₁)
    (r : pointRing (animatedAlgebras.piZero k) pA a) :
    (pointMap (animatedAlgebras.piZero k) pA e₁).hom r =
      (pointMap (animatedAlgebras.piZero k) (g ≫ pA) ε).hom
        ((pointMap (animatedAlgebras.piZero k) pA e₀).hom r) :=
  (congrArg (fun F ↦ F.hom r)
    (nerve.homEquiv_comp (t.map (pA ≫ animatedAlgebras.piZero k)))).symm

/-- The base change of a smooth point along a map from an affine is affine and smooth. -/
theorem exists_smooth_pullback {y₀ : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y₀)
    {P : SSet.{u + 1}} (m : P ⟶ Y.points) (hm : leftFibrations (m ≫ Y.proj)) {c : P _⦋0⦌}
    (hc : IsStronglyInitial c) :
    ∃ d : (Limits.pullback m (altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial d ∧ ∀ e : SSet.Edge c ((Limits.pullback.fst m _).app _ d),
        animatedAlgebras.IsSmooth (Y.proj.app _ (e.map m).edge) := by
  have := animatedAlgebras.quasicategory k
  let σ := altSlice.forget (SSet.const (m.app _ c) : Δ[0] ⟶ Y.points)
  let σ₀ := altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσ₀ : leftFibrations σ₀ := altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) (m.app _ c)
  obtain ⟨h, hh, hhc⟩ := hσ.exists_map_of_isStronglyInitial m hc (altSlice.coconeVertexOf
    (p := (SSet.const (m.app _ c) : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)) (SSet.const (m.app _ c))
    (m.app _ c) (SSet.comp_const _ _) (SSet.comp_const _ _)) (SSet.yonedaEquiv_const _)
  have heq : InfinityCat.IsEquivalence h :=
    hm.isEquivalence_of_isStronglyInitial (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      hσ Y.2) h (by rw [← Category.assoc, hh]) hc (hhc ▸ hid)
  obtain ⟨w, hw, hws⟩ := exists_smooth_baseChange hσ₀
    (InfinityCat.HomInitial.isStronglyInitial_identity y₀)
    (Eq.mpr (congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const y₀)) hy) hσ hid
  let top : Limits.pullback m σ₀ ⟶ Limits.pullback σ σ₀ :=
    Limits.pullback.lift (Limits.pullback.fst m σ₀ ≫ h) (Limits.pullback.snd m σ₀)
      (by rw [Category.assoc, hh, Limits.pullback.condition])
  have sq : IsPullback top (Limits.pullback.fst m σ₀) (Limits.pullback.fst σ σ₀) h := by
    refine IsPullback.of_right (h₁₂ := Limits.pullback.snd σ σ₀) (h₂₂ := σ) (v₁₃ := σ₀) ?_ ?_
      (IsPullback.of_hasPullback σ σ₀).flip
    · rw [Limits.pullback.lift_snd, hh]
      exact (IsPullback.of_hasPullback m σ₀).flip
    · exact Limits.pullback.lift_fst _ _ _
  have hpr : leftFibrations (Limits.pullback.fst σ σ₀) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) σ σ₀ hσ₀
  obtain ⟨-, _, G, -, hG⟩ := id heq
  obtain ⟨htop, j, -, hj⟩ := (leftFibrations.isCoCartesianFibration hpr)
    |>.exists_isEquivalence_lift_of_isPullback sq heq hG.symm
  have := quasicategory_of_leftFibrations hσ
  have := quasicategory_of_leftFibrations hpr
  refine ⟨_, hj.isStronglyInitial_app hw, fun e ↦ ?_⟩
  have hw' := htop.isStronglyInitial_app (hj.isStronglyInitial_app hw)
  obtain ⟨ω⟩ := hw.nonempty_edge (top.app _ (j.app _ w))
  obtain ⟨e₀⟩ := hid.nonempty_edge ((Limits.pullback.fst σ σ₀).app _ w)
  let e' : SSet.Edge _ ((Limits.pullback.fst σ σ₀).app _ (top.app _ (j.app _ w))) :=
    (e.map h).ofEq hhc (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) _).symm
  obtain ⟨τ⟩ := hid.nonempty_compStruct e₀ (ω.map (Limits.pullback.fst σ σ₀)) e'
  have he : animatedAlgebras.IsSmooth ((e'.map σ).map Y.proj).edge :=
    animatedAlgebras.IsSmooth.comp ((τ.map σ).map Y.proj) (hws e₀)
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _
        ((((hw.isInvertibleEdge hw' ω).map _).map _).map _))
  exact Eq.mpr (congrArg (fun φ : P ⟶ Y.points ↦
    animatedAlgebras.IsSmooth (Y.proj.app _ (φ.app _ e.edge))) hh.symm) he

/-- **Base change.**  The affine base change of a smooth point along a map of prestacks is a
smooth point. -/
theorem isSmoothPoint_of_isPullback {Z : Prestack k} [Quasicategory Z.points]
    (G : Z.points ⟶ Y.points) (hG : G ≫ Y.proj = Z.proj) {y₀ : Y.points _⦋0⦌}
    (hy : IsSmoothPoint Y y₀) {A : SSet.{u + 1}}
    {r : A ⟶ altSlice (SSet.const y₀ : Δ[0] ⟶ Y.points)} {p : A ⟶ Z.points}
    (sq : IsPullback r p (altSlice.forget _) G) {a : A _⦋0⦌} (ha : IsStronglyInitial a) :
    IsSmoothPoint Z (p.app _ a) := by
  have hp : leftFibrations p := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    sq (altSlice.leftFibrations_forget _)
  refine isSmoothPoint_of_baseChanges hp ha fun b ↦ ?_
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ Z.points)
  have hb : leftFibrations σb := altSlice.leftFibrations_forget _
  obtain ⟨d, hd, hds⟩ := exists_smooth_pullback hy (σb ≫ G)
    (by rw [Category.assoc, hG]
        exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hb Z.2)
    (InfinityCat.HomInitial.isStronglyInitial_identity b)
  let ι := ((IsPullback.of_hasPullback σb p).paste_vert sq.flip).isoIsPullback _ _
    (IsPullback.of_hasPullback (σb ≫ G) (altSlice.forget _))
  refine ⟨ι.inv.app _ d, (InfinityCat.isStronglyInitial_app_iff_of_isIso ι.inv d).2 hd,
    fun e ↦ ?_⟩
  have h₁ : (Limits.pullback.fst σb p).app _ (ι.inv.app _ d) =
      (Limits.pullback.fst (σb ≫ G) (altSlice.forget _)).app _ d := by
    have h : ι.inv ≫ Limits.pullback.fst σb p =
        Limits.pullback.fst (σb ≫ G) (altSlice.forget _) :=
      IsPullback.isoIsPullback_inv_fst _ _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) d
  exact Eq.mpr (congrArg (fun φ : Z.points ⟶ animatedAlgebras k ↦
    animatedAlgebras.IsSmooth (φ.app _ (e.map σb).edge)) hG.symm) (hds (e.ofEq rfl h₁))

/-- **Composition.**  An affine over the affine of a smooth point, base changed from a smooth
point of another prestack, has a smooth point. -/
theorem isSmoothPoint_comp {X : Prestack k} [Quasicategory X.points] (G : Y.points ⟶ X.points)
    (hG : G ≫ X.proj = Y.proj) {x₀ : X.points _⦋0⦌} (hx : IsSmoothPoint X x₀)
    {y₀ : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y₀) {A : SSet.{u + 1}}
    {r : A ⟶ altSlice (SSet.const x₀ : Δ[0] ⟶ X.points)}
    {π : A ⟶ altSlice (SSet.const y₀ : Δ[0] ⟶ Y.points)}
    (sq : IsPullback r π (altSlice.forget _) (altSlice.forget _ ≫ G)) {a : A _⦋0⦌}
    (ha : IsStronglyInitial a) :
    IsSmoothPoint Y ((π ≫ altSlice.forget _).app _ a) := by
  let σ₀ := altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points)
  have hσ₀ : leftFibrations σ₀ := altSlice.leftFibrations_forget _
  have hπ : leftFibrations π := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    sq (altSlice.leftFibrations_forget _)
  refine isSmoothPoint_of_baseChanges (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hπ hσ₀)
    ha fun b ↦ ?_
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points)
  have hb : leftFibrations σb := altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) b
  obtain ⟨v, hv, hvs⟩ := exists_smooth_baseChange hσ₀
    (InfinityCat.HomInitial.isStronglyInitial_identity y₀)
    (Eq.mpr (congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const y₀)) hy) hb hid
  obtain ⟨m, hm⟩ : ∃ m : Limits.pullback σb σ₀ ⟶ X.points,
      m = Limits.pullback.snd σb σ₀ ≫ σ₀ ≫ G := ⟨_, rfl⟩
  have hmX : m ≫ X.proj = (Limits.pullback.fst σb σ₀ ≫ σb) ≫ Y.proj := by
    rw [hm, Category.assoc, Category.assoc, hG, Category.assoc, Limits.pullback.condition_assoc]
  obtain ⟨d, hd, hds⟩ := exists_smooth_pullback hx m (by
    rw [hmX, Category.assoc]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) σb σ₀ hσ₀)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hb Y.2)) hv
  have sqm : IsPullback (Limits.pullback.fst (Limits.pullback.snd σb σ₀) π)
      (Limits.pullback.snd (Limits.pullback.snd σb σ₀) π ≫ r) m (altSlice.forget _) := by
    rw [hm]
    exact (IsPullback.of_hasPullback (Limits.pullback.snd σb σ₀) π).paste_vert sq.flip
  let ι := pullbackLeftPullbackSndIso σb σ₀ π
  let ι' := sqm.isoIsPullback _ _ (IsPullback.of_hasPullback m (altSlice.forget _))
  refine ⟨ι.hom.app _ (ι'.inv.app _ d),
    (InfinityCat.isStronglyInitial_app_iff_of_isIso ι.hom _).2
      ((InfinityCat.isStronglyInitial_app_iff_of_isIso ι'.inv d).2 hd), fun e ↦ ?_⟩
  obtain ⟨a₂⟩ := hv.nonempty_edge ((Limits.pullback.fst m (altSlice.forget _)).app _ d)
  obtain ⟨a₁⟩ := hid.nonempty_edge ((Limits.pullback.fst σb σ₀).app _ v)
  have h₁ : (Limits.pullback.fst σb (π ≫ σ₀)).app _ (ι.hom.app _ (ι'.inv.app _ d)) =
      (Limits.pullback.fst σb σ₀).app _ ((Limits.pullback.fst m (altSlice.forget _)).app _ d) := by
    have h := congrArg (fun φ ↦ ι'.inv ≫ φ) (pullbackLeftPullbackSndIso_hom_fst σb σ₀ π)
    simp only [ι', IsPullback.isoIsPullback_inv_fst_assoc] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) d
  obtain ⟨τ⟩ := hid.nonempty_compStruct a₁ (a₂.map (Limits.pullback.fst σb σ₀)) (e.ofEq rfl h₁)
  have h₂ : animatedAlgebras.IsSmooth ((m ≫ X.proj).app _ a₂.edge) := hds a₂
  rw [hmX] at h₂
  have h₃ : animatedAlgebras.IsSmooth
      (((a₂.map (Limits.pullback.fst σb σ₀)).map σb).map Y.proj).edge := h₂
  have h₄ : animatedAlgebras.IsSmooth (((e.ofEq rfl h₁).map σb).map Y.proj).edge :=
    isSmooth_of_compStruct σb τ (hvs a₁) h₃
  exact h₄

set_option maxHeartbeats 600000 in
/-- **Inverting an element.**  A smooth point pushed along a map that inverts an element
universally and is coCartesian over `π₀` is smooth. -/
theorem isSmoothPoint_localisation [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A : SSet.{u + 1}} {p : A ⟶ Y.points} (hp : leftFibrations p) {a a' : A _⦋0⦌}
    (ha : IsStronglyInitial a) (hy : IsSmoothPoint Y (p.app _ a)) (l : SSet.Edge a a')
    (hco : IsCoCartesianEdge (animatedAlgebras.piZero k) ((p ≫ Y.proj).app _ l.edge))
    {r : pointRing (animatedAlgebras.piZero k) (p ≫ Y.proj) a}
    (hr : InvertsUniversally (pointMap (animatedAlgebras.piZero k) (p ≫ Y.proj) l) r) :
    IsSmoothPoint Y (p.app _ a') := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (animatedAlgebras.piZero k) := innerFibration_of_quasicategory_nerve _
  let pA := p ≫ Y.proj
  have hpA : leftFibrations pA := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp Y.2
  obtain ⟨ha', hi⟩ := exists_isStronglyInitial_unitLocus _ hpA ha l hco hr.1 hr.2
  let S := unitPoints (animatedAlgebras.piZero k) pA a r
  have hS : leftFibrations (InfinityCat.fullSubcomplex A S).ι :=
    InfinityCat.leftFibrations_fullSubcomplex_ι _ fun y z w hy e ↦ by
      obtain ⟨e₁⟩ := ha.nonempty_edge y
      obtain ⟨t⟩ := ha.nonempty_compStruct e₁ w e
      rw [← show pointMap (animatedAlgebras.piZero k) pA e₁ ≫ pointMap _ pA w = pointMap _ pA e
        from nerve.homEquiv_comp (t.map (pA ≫ animatedAlgebras.piZero k))]
      exact IsUnit.map (pointMap (animatedAlgebras.piZero k) pA w).hom (hy e₁)
  have hpt : ((InfinityCat.fullSubcomplex A S).ι ≫ p).app _ ⟨a', ha'⟩ = p.app _ a' := rfl
  refine Eq.mp (congrArg (IsSmoothPoint Y) hpt)
    (isSmoothPoint_of_baseChanges (p := (InfinityCat.fullSubcomplex A S).ι ≫ p)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hS hp) hi fun b ↦ ?_)
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points)
  have hb : leftFibrations σb := altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) b
  obtain ⟨v, hv, hvs⟩ := exists_smooth_baseChange hp ha hy hb hid
  let q := Limits.pullback.snd σb p ≫ pA
  have hsnd : leftFibrations (Limits.pullback.snd σb p) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) σb p hb
  have hq : leftFibrations q := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hsnd hpA
  obtain ⟨e₀⟩ := ha.nonempty_edge ((Limits.pullback.snd σb p).app _ v)
  let r' : pointRing (animatedAlgebras.piZero k) q v := (pointMap _ pA e₀).hom r
  obtain ⟨t, ε, hεc, hεu, hεs⟩ := exists_smooth_localisation hT (q.app _ v) r'
  obtain ⟨z, l', hz, hl'⟩ := hq.exists_edge_lift v ε
  have hmap : InvertsUniversally (pointMap (animatedAlgebras.piZero k) q l') r' := by
    subst hz
    obtain rfl : l'.map q = ε := SSet.Edge.ext hl'
    exact hεu
  obtain ⟨hz', hzi⟩ := exists_isStronglyInitial_unitLocus _ hq hv l' (hl'.symm ▸ hεc) hmap.1 hmap.2
  obtain ⟨f', -, sq⟩ := InfinityCat.exists_isPullback_fullSubcomplex_preimage (Limits.pullback.snd σb p) S
  have hset : {w | (Limits.pullback.snd σb p).app _ w ∈ S} =
      unitPoints (animatedAlgebras.piZero k) q v r' := Set.ext fun w ↦ by
    obtain ⟨ε'⟩ := hv.nonempty_edge w
    obtain ⟨e₁⟩ := ha.nonempty_edge ((Limits.pullback.snd σb p).app _ w)
    have key : ∀ (e₁ : SSet.Edge a ((Limits.pullback.snd σb p).app _ w)) (ε' : SSet.Edge v w),
        (pointMap _ pA e₁).hom r = (pointMap (animatedAlgebras.piZero k) q ε').hom r' :=
      fun e₁ ε' ↦ by
        obtain ⟨t⟩ := ha.nonempty_compStruct e₀ (ε'.map (Limits.pullback.snd σb p)) e₁
        exact pointMap_hom_eq _ pA t r
    exact ⟨fun hw ε'' ↦ (congrArg IsUnit (key e₁ ε'')).mp (hw e₁),
      fun hw e' ↦ (congrArg IsUnit (key e' ε')).mpr (hw ε')⟩
  have transport : ∀ T : Set ((Limits.pullback σb p : SSet.{u + 1}) _⦋0⦌),
      T = unitPoints (animatedAlgebras.piZero k) q v r' →
      ∃ h, IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ T).toSSet) ⟨z, h⟩ := by
    rintro T rfl
    exact ⟨hz', hzi⟩
  obtain ⟨hzS, hzSi⟩ := transport _ hset
  let ι := (sq.paste_horiz (IsPullback.of_hasPullback σb p)).isoIsPullback _ _
    (IsPullback.of_hasPullback σb ((InfinityCat.fullSubcomplex A S).ι ≫ p))
  refine ⟨_, (InfinityCat.isStronglyInitial_app_iff_of_isIso ι.hom _).2 hzSi, fun e ↦ ?_⟩
  have h₁ : (Limits.pullback.fst σb ((InfinityCat.fullSubcomplex A S).ι ≫ p)).app _
      (ι.hom.app _ ⟨z, hzS⟩) = (Limits.pullback.fst σb p).app _ z := by
    have h : ι.hom ≫ Limits.pullback.fst σb ((InfinityCat.fullSubcomplex A S).ι ≫ p) =
        (InfinityCat.fullSubcomplex _ _).ι ≫ Limits.pullback.fst σb p :=
      IsPullback.isoIsPullback_hom_fst _ _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _
  obtain ⟨a₁⟩ := hid.nonempty_edge ((Limits.pullback.fst σb p).app _ v)
  obtain ⟨τ⟩ := hid.nonempty_compStruct a₁ (l'.map (Limits.pullback.fst σb p)) (e.ofEq rfl h₁)
  have hqY : q = (Limits.pullback.fst σb p ≫ σb) ≫ Y.proj := by
    rw [Category.assoc, Limits.pullback.condition_assoc]
  have h₂ : animatedAlgebras.IsSmooth (q.app _ l'.edge) := hl'.symm ▸ hεs
  rw [hqY] at h₂
  have h₃ : animatedAlgebras.IsSmooth
      (((l'.map (Limits.pullback.fst σb p)).map σb).map Y.proj).edge := h₂
  have h₄ : animatedAlgebras.IsSmooth (((e.ofEq rfl h₁).map σb).map Y.proj).edge :=
    isSmooth_of_compStruct σb τ (hvs a₁) h₃
  exact h₄

end DerivedGeometry.Prestack
