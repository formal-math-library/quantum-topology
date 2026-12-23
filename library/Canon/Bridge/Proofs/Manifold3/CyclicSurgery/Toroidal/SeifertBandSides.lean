/-
The two sides of a band at the tori at its ends.
-/
import Canon.Bridge.Proofs.Manifold3.CutHNN
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertBandCut
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertTorusClass
import Canon.Lemmas.FundamentalGroup.PathClassCancel

/-!
# The two sides of a band at the tori at its ends

On the torus at the beginning of a band paths off the cut lead to both sides of it and carry one
class of the fibre to the loops of fibres there.  At the torus at the other end the same class, and
the crossing followed by a class of the complement, are the two classes of a basis of that torus.

## Main results

* `Manifold3.CyclicSurgery.exists_sidePaths`: the paths to the two sides.
* `Manifold3.CyclicSurgery.exists_endClasses`: the classes at the other end.
-/

open Set Topology Function CategoryTheory
open FundamentalGroup (map mapOfEq circleClass fundamentalGroupMulEquivOfPath fromPath)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped unitInterval

noncomputable section

namespace Manifold3.CyclicSurgery

/-- A map carries a class led along a path to a loop to the class led to the image of the loop. -/
theorem fundamentalGroupMulEquivOfPath_mapOfEq_circleClass {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y : Y} (hx : f x = y) {γ : C(Circle, X)}
    {γ' : C(Circle, Y)} (hγ : f.comp γ = γ') (p : Path x (γ 1)) {g : FundamentalGroup X x}
    (h : fundamentalGroupMulEquivOfPath p g = circleClass γ) :
    fundamentalGroupMulEquivOfPath
      ((p.map f.continuous).cast hx.symm (congrArg (fun φ : C(Circle, Y) => φ 1) hγ).symm)
      (mapOfEq f hx g) = circleClass γ' := by
  subst hx hγ
  rw [NormalSurfaces.SeifertClass.mapOfEq_rfl]
  show fundamentalGroupMulEquivOfPath (p.map f.continuous) (map f x g) = _
  rw [← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, h]
  rfl

/-- The track of a free homotopy carries the one loop to the other. -/
theorem fundamentalGroupMulEquivOfPath_evalAt {X : Type*} [TopologicalSpace X]
    {γ γ' : C(Circle, X)} (F : γ.Homotopy γ') :
    fundamentalGroupMulEquivOfPath (F.evalAt 1) (circleClass γ) = circleClass γ' := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_comp]
  show Groupoid.inv _ ≫ _ ≫ _ = FundamentalGroup.toArrow (circleClass γ')
  rw [FundamentalGroup.circleClass_comp_evalAt F, ← Category.assoc,
    Groupoid.inv_comp, Category.id_comp]

variable {P : Type} [TopologicalSpace P] (C : Canon.TwoSidedCut P)
  (hA : Icc (-1 : ℝ) 1 × Circle ≃ₜ C.surface)

/-- The circle of the cut over a point of the interval. -/
def bandCore (z₀ : Icc (-1 : ℝ) 1) : C(Circle, C.surface) :=
  ⟨fun θ => hA (z₀, θ), by fun_prop⟩

variable {e : Circle × Circle ≃ₜ Circle × Circle} {τ : C(Circle × Circle, P)}
  {c : C(ℝ × Circle, Circle × Circle)} {z₀ : Icc (-1 : ℝ) 1}

/-- **Paths to the two sides** of the cut inside the torus, with one class led to the loops of
fibres on both. -/
theorem exists_sidePaths (hc : ∀ r θ, τ (e (c (r, θ))) = C.collar (hA (z₀, θ), r))
    (hfst : ∀ r θ, (c (r, θ)).1 = (c (r, 1)).1) (hinj : ∀ r, Injective fun θ => (c (r, θ)).2)
    (hne : ∀ r ≠ 0, (c (r, 1)).1 ≠ (c (0, 1)).1)
    (hoff : ∀ a : Circle × Circle, a.1 ≠ (c (0, 1)).1 → τ (e a) ∉ C.surface)
    {v : ℤ × ℤ} (hv : ∀ c : C(Circle, Circle × Circle),
      (∀ θ, (c θ).1 = (c 1).1) → Injective (fun θ => (c θ).2) →
      ∀ ρ : Path ((1 : Circle), (1 : Circle)) (e (c 1)), ∃ ε : ℤ, ε.natAbs = 1 ∧
        fundamentalGroupMulEquivOfPath ρ (slopeClass (ε • v)) =
          circleClass ((e : C(Circle × Circle, Circle × Circle)).comp c))
    (hbase : (e.symm (1, 1)).1 ≠ (c (0, 1)).1) (hx₀ : τ (1, 1) ∈ C.surfaceᶜ) :
    ∃ (σa : Path (⟨τ (1, 1), hx₀⟩ : ↥C.surfaceᶜ)
        (C.sideMap (one_ne_zero (α := ℝ)) (bandCore C hA z₀ 1)))
      (σb : Path (⟨τ (1, 1), hx₀⟩ : ↥C.surfaceᶜ)
        (C.sideMap (neg_ne_zero.2 (one_ne_zero (α := ℝ))) (bandCore C hA z₀ 1)))
      (g : FundamentalGroup ↥C.surfaceᶜ ⟨τ (1, 1), hx₀⟩) (ε : ℤ), ε.natAbs = 1 ∧
      fundamentalGroupMulEquivOfPath σa g =
        circleClass ((C.sideMap one_ne_zero).comp (bandCore C hA z₀)) ∧
      fundamentalGroupMulEquivOfPath σb g =
        circleClass ((C.sideMap (neg_ne_zero.2 one_ne_zero)).comp (bandCore C hA z₀)) ∧
      C.complHom hx₀ g = torusClassHom τ (Multiplicative.ofAdd (ε • v)) ∧
      (∀ t, (σa t : P) ∈ range τ) ∧ ∀ t, (σb t : P) ∈ range τ := by
  set u₀ := (c (0, 1)).1
  have : PathConnectedSpace ↥({u₀}ᶜ : Set Circle) :=
    isPathConnected_iff_pathConnectedSpace.1 (Circle.isPathConnected_compl_singleton u₀)
  let J : C(↥({u₀}ᶜ : Set Circle) × Circle, Circle × Circle) := ⟨fun d => e (d.1.1, d.2), by fun_prop⟩
  let Λ : C(↥({u₀}ᶜ : Set Circle) × Circle, ↥C.surfaceᶜ) :=
    ⟨fun d => ⟨τ (J d), hoff (d.1.1, d.2) d.1.2⟩,
      (τ.continuous.comp J.continuous).subtype_mk _⟩
  let a₀ : ↥({u₀}ᶜ : Set Circle) × Circle := (⟨(e.symm (1, 1)).1, hbase⟩, (e.symm (1, 1)).2)
  have hJ : J a₀ = (1, 1) := e.apply_symm_apply _
  have hΛ : Λ a₀ = ⟨τ (1, 1), hx₀⟩ := Subtype.ext (congrArg τ hJ)
  have hsnd : Continuous fun q : ℝ × Circle => (c q).2 := by fun_prop
  let L : (r : ℝ) → r ≠ 0 → C(Circle, ↥({u₀}ᶜ : Set Circle) × Circle) := fun r hr =>
    ⟨fun θ => (⟨(c (r, 1)).1, hne r hr⟩, (c (r, θ)).2),
      continuous_const.prodMk (hsnd.comp (by fun_prop))⟩
  have hL : ∀ r (hr : r ≠ 0), Λ.comp (L r hr) = (C.sideMap hr).comp (bandCore C hA z₀) :=
    fun r hr => ContinuousMap.ext fun θ => Subtype.ext (by
      show τ (e ((c (r, 1)).1, (c (r, θ)).2)) = C.collar (hA (z₀, θ), r)
      rw [← hfst r θ, ← hc])
  let Lb := L (-1) (neg_ne_zero.2 one_ne_zero)
  let La := L 1 one_ne_zero
  let pD : Path (⟨(c (-1, 1)).1, hne (-1) (by norm_num)⟩ : ↥({u₀}ᶜ : Set Circle))
      ⟨(c (1, 1)).1, hne 1 one_ne_zero⟩ := PathConnectedSpace.somePath _ _
  let F : Lb.Homotopy La :=
    { toFun := fun q => (pD q.1, (c (2 * (q.1 : ℝ) - 1, q.2)).2)
      continuous_toFun := (pD.continuous.comp continuous_fst).prodMk (hsnd.comp (by fun_prop))
      map_zero_left := fun θ => Prod.ext pD.source (by norm_num [Lb, L])
      map_one_left := fun θ => Prod.ext pD.target (by norm_num [La, L]) }
  let ρ : Path a₀ (Lb 1) := PathConnectedSpace.somePath _ _
  set g := (fundamentalGroupMulEquivOfPath ρ).symm (circleClass Lb) with hg
  have hb : fundamentalGroupMulEquivOfPath ρ g = circleClass Lb := MulEquiv.apply_symm_apply _ _
  have ha : fundamentalGroupMulEquivOfPath (ρ.trans (F.evalAt 1)) g = circleClass La := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hb,
      fundamentalGroupMulEquivOfPath_evalAt]
  -- the class in the torus
  let cb : C(Circle, Circle × Circle) := c.comp ⟨fun θ => ((-1 : ℝ), θ), by fun_prop⟩
  have hJL : J.comp Lb = (e : C(Circle × Circle, Circle × Circle)).comp cb :=
    ContinuousMap.ext fun θ => congrArg e (Prod.ext (hfst (-1) θ).symm rfl)
  have hJb := fundamentalGroupMulEquivOfPath_mapOfEq_circleClass J hJ hJL ρ hb
  obtain ⟨ε, hε, hεc⟩ := hv cb (fun θ => hfst (-1) θ) (hinj (-1)) _
  refine ⟨_, _, mapOfEq Λ hΛ g, ε, hε,
    fundamentalGroupMulEquivOfPath_mapOfEq_circleClass Λ hΛ (hL 1 one_ne_zero) _ ha,
    fundamentalGroupMulEquivOfPath_mapOfEq_circleClass Λ hΛ (hL (-1) (by norm_num)) _ hb, ?_,
    fun t => ⟨_, rfl⟩, fun t => ⟨_, rfl⟩⟩
  rw [torusClassHom_ofAdd,
    (fundamentalGroupMulEquivOfPath _).injective (hεc.trans hJb.symm),
    ← NormalSurfaces.SeifertClass.mapOfEq_rfl τ, NormalSurfaces.SeifertClass.mapOfEq_mapOfEq,
    Canon.TwoSidedCut.complHom, ← NormalSurfaces.SeifertClass.mapOfEq_rfl,
    NormalSurfaces.SeifertClass.mapOfEq_mapOfEq]
  rfl

variable {z₁ : Icc (-1 : ℝ) 1}

/-- The square of the band between the fibres over the heights `-1` and `1`. -/
theorem fibrePath_trans_side {s s' : C.surface} (p : Path s s') :
    (qmk (C.fibrePath s (-1) 1)).trans
        (qmk ((p.map (C.sideMap (one_ne_zero (α := ℝ))).continuous).map continuous_subtype_val)) =
      (qmk ((p.map (C.sideMap (neg_ne_zero.2 (one_ne_zero (α := ℝ)))).continuous).map
        continuous_subtype_val)).trans (qmk (C.fibrePath s' (-1) 1)) := by
  have h := C.map_collar_eq
    (qmk (((Path.refl s).prod (Path.segment (-1 : ℝ) 1)).trans (p.prod (Path.refl 1))))
    (qmk ((p.prod (Path.refl (-1))).trans ((Path.refl s').prod (Path.segment (-1 : ℝ) 1)))) (by
      rw [Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.projLeft,
        ← Path.Homotopic.Quotient.mk_map]
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      exact (Path.Homotopic.Quotient.refl_trans (qmk p)).trans
        (Path.Homotopic.Quotient.trans_refl (qmk p)).symm)
  change qmk (Path.map _ C.collarMap.continuous) = qmk (Path.map _ C.collarMap.continuous) at h
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  exact h

/-- A loop out along one side, over the band and back along the other, led to the far end. -/
private theorem conj_band_loop {Y : Type*} [TopologicalSpace Y] {x p q p' q' y : Y}
    (A : Path.Homotopic.Quotient x q) (B : Path.Homotopic.Quotient x p)
    (F : Path.Homotopic.Quotient p q) (b : Path.Homotopic.Quotient p p')
    (b' : Path.Homotopic.Quotient q q') (f : Path.Homotopic.Quotient p' q')
    (Q : Path.Homotopic.Quotient q' p') (R : Path.Homotopic.Quotient y p')
    (hsq : F.trans b' = b.trans f) :
    (R.trans (B.trans b).symm).trans (((B.trans (F.trans A.symm)).trans
      (A.trans (b'.trans (Q.trans (b.symm.trans B.symm))))).trans ((B.trans b).trans R.symm)) =
      R.trans (f.trans (Q.trans R.symm)) := by
  have hs : (B.trans b).symm = b.symm.trans B.symm := by
    induction B using Path.Homotopic.Quotient.ind with | mk B =>
    induction b using Path.Homotopic.Quotient.ind with | mk b =>
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
  simp only [hs, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc F, hsq]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]

/-- **The classes at the other end of the band**: the class of the fibre, and the crossing followed
by a class of the complement. -/
theorem exists_endClasses (hc : ∀ r θ, τ (e (c (r, θ))) = C.collar (hA (z₁, θ), r))
    (hfst : ∀ r θ, (c (r, θ)).1 = (c (r, 1)).1) (hinj : ∀ r, Injective fun θ => (c (r, θ)).2)
    (hne : ∀ r ≠ 0, (c (r, 1)).1 ≠ (c (0, 1)).1)
    (hoff : ∀ a : Circle × Circle, a.1 ≠ (c (0, 1)).1 → τ (e a) ∉ C.surface) (hτ : IsEmbedding τ)
    {x₀ : P} (hx₀ : x₀ ∈ C.surfaceᶜ)
    (σa : Path (⟨x₀, hx₀⟩ : ↥C.surfaceᶜ) (C.sideMap (one_ne_zero (α := ℝ)) (bandCore C hA z₀ 1)))
    (σb : Path (⟨x₀, hx₀⟩ : ↥C.surfaceᶜ)
      (C.sideMap (neg_ne_zero.2 (one_ne_zero (α := ℝ))) (bandCore C hA z₀ 1)))
    {g : FundamentalGroup ↥C.surfaceᶜ ⟨x₀, hx₀⟩}
    (hg : fundamentalGroupMulEquivOfPath σb g =
      circleClass ((C.sideMap (neg_ne_zero.2 one_ne_zero)).comp (bandCore C hA z₀))) :
    ∃ (γ : Path x₀ (τ (1, 1))) (g' : FundamentalGroup ↥C.surfaceᶜ ⟨x₀, hx₀⟩) (v w : ℤ × ℤ),
      IsCoprime v.1 v.2 ∧
      fundamentalGroupMulEquivOfPath γ (C.complHom hx₀ g) =
        torusClassHom τ (Multiplicative.ofAdd v) ∧
      fundamentalGroupMulEquivOfPath γ (C.complHom hx₀ g' *
        C.crossing hx₀ one_ne_zero (neg_ne_zero.2 one_ne_zero) σa σb) =
        torusClassHom τ (Multiplicative.ofAdd w) := by
  set u₀ := (c (0, 1)).1
  have : PathConnectedSpace ↥({u₀}ᶜ : Set Circle) :=
    isPathConnected_iff_pathConnectedSpace.1 (Circle.isPathConnected_compl_singleton u₀)
  have : PathConnectedSpace (Icc (-1 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (-1 : ℝ) 1).isPathConnected ⟨-1, by norm_num⟩)
  have hn : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  -- the band between the two ends
  let pI : Path z₀ z₁ := PathConnectedSpace.somePath _ _
  let pA : Path (bandCore C hA z₀ 1) (bandCore C hA z₁ 1) :=
    pI.map (f := fun z => hA (z, (1 : Circle))) (by fun_prop)
  let β := pA.map (C.sideMap hn).continuous
  let β' := pA.map (C.sideMap (one_ne_zero (α := ℝ))).continuous
  let F : ((C.sideMap hn).comp (bandCore C hA z₀)).Homotopy
      ((C.sideMap hn).comp (bandCore C hA z₁)) :=
    { toFun := fun q => C.sideMap hn (hA (pI q.1, q.2))
      continuous_toFun := (C.sideMap hn).continuous.comp (by fun_prop)
      map_zero_left := fun θ => by rw [pI.source]; rfl
      map_one_left := fun θ => by rw [pI.target]; rfl }
  have hβ : fundamentalGroupMulEquivOfPath (σb.trans β) g =
      circleClass ((C.sideMap hn).comp (bandCore C hA z₁)) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hg]
    exact fundamentalGroupMulEquivOfPath_evalAt F
  -- the loop of a fibre at the other end in the torus
  obtain ⟨v, hv, hvc⟩ := exists_fibreSlope e
  let cb : C(Circle, Circle × Circle) := c.comp ⟨fun θ => ((-1 : ℝ), θ), by fun_prop⟩
  let ρ : Path ((1 : Circle), (1 : Circle)) (e (cb 1)) := PathConnectedSpace.somePath _ _
  obtain ⟨ε, hε, hεc⟩ := hvc cb (fun θ => hfst (-1) θ) (hinj (-1)) ρ
  let M : C(Circle, P) := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, P)).comp
    ((C.sideMap hn).comp (bandCore C hA z₁))
  let R : Path (τ (1, 1)) (M 1) := (ρ.map τ.continuous).cast rfl (hc (-1) 1).symm
  have hR : fundamentalGroupMulEquivOfPath R (torusClassHom τ (Multiplicative.ofAdd (ε • v))) =
      circleClass M := by
    rw [torusClassHom_ofAdd, ← NormalSurfaces.SeifertClass.mapOfEq_rfl τ]
    exact fundamentalGroupMulEquivOfPath_mapOfEq_circleClass τ rfl
      (γ := (e : C(Circle × Circle, Circle × Circle)).comp cb) (γ' := M)
      (ContinuousMap.ext fun θ => hc (-1) θ) ρ hεc
  let B : Path x₀ (M 1) := (σb.trans β).map continuous_subtype_val
  have hB : fundamentalGroupMulEquivOfPath B (C.complHom hx₀ g) = circleClass M := by
    show fundamentalGroupMulEquivOfPath ((σb.trans β).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, P)).continuous) (map _ _ g) = _
    rw [← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hβ]
    rfl
  -- back from the one side to the other inside the torus
  let Λ : C(↥({u₀}ᶜ : Set Circle) × Circle, ↥C.surfaceᶜ) :=
    ⟨fun d => ⟨τ (e (d.1.1, d.2)), hoff (d.1.1, d.2) d.1.2⟩,
      (τ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hend : ∀ r (hr : r ≠ 0),
      C.sideMap hr (bandCore C hA z₁ 1) = Λ (⟨(c (r, 1)).1, hne r hr⟩, (c (r, 1)).2) :=
    fun r hr => Subtype.ext (hc r 1).symm
  let q : Path (C.sideMap (one_ne_zero (α := ℝ)) (bandCore C hA z₁ 1))
      (C.sideMap hn (bandCore C hA z₁ 1)) :=
    ((PathConnectedSpace.somePath _ _).map Λ.continuous).cast (hend 1 one_ne_zero) (hend (-1) hn)
  let g' : FundamentalGroup ↥C.surfaceᶜ ⟨x₀, hx₀⟩ :=
    fromPath (qmk (σa.trans (β'.trans (q.trans (β.symm.trans σb.symm)))))
  let seg : Path (M 1) (C.collar (bandCore C hA z₁ 1, (1 : ℝ))) :=
    C.fibrePath (bandCore C hA z₁ 1) (-1) 1
  let η : Path (τ (1, 1)) (τ (1, 1)) :=
    R.trans (seg.trans ((q.map continuous_subtype_val).trans R.symm))
  have hη : ∀ t, η t ∈ range τ := by
    have hseg : range seg ⊆ range τ := by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, hc _ 1⟩
    have hq : range (q.map continuous_subtype_val) ⊆ range τ := by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    have hR' : range R ⊆ range τ := by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    have htr : ∀ {a b c : P} (p : Path a b) (p' : Path b c), range p ⊆ range τ →
        range p' ⊆ range τ → range (p.trans p') ⊆ range τ := fun p p' h h' => by
      rw [Path.trans_range]
      exact union_subset h h'
    exact fun t => htr _ _ hR' (htr _ _ hseg (htr _ _ hq (by rw [Path.symm_range]; exact hR')))
      (mem_range_self t)
  obtain ⟨w, hw⟩ := exists_torusClassHom_eq hτ η hη
  refine ⟨B.trans R.symm, g', ε • v, w, ?_, ?_, hw.symm ▸ ?_⟩
  · rcases Int.natAbs_eq ε with e' | e' <;> rw [e', hε]
    · simpa using hv
    · simpa using hv.neg_neg
  · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hB, ← hR,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  -- the pieces of the loop
  let Aq : Path.Homotopic.Quotient x₀ (C.collar (bandCore C hA z₀ 1, (1 : ℝ))) :=
    qmk (C.sidePath hx₀ one_ne_zero σa)
  let Bq : Path.Homotopic.Quotient x₀ (C.collar (bandCore C hA z₀ 1, (-1 : ℝ))) :=
    qmk (C.sidePath hx₀ hn σb)
  let bq : Path.Homotopic.Quotient (C.collar (bandCore C hA z₀ 1, (-1 : ℝ))) (M 1) :=
    qmk (β.map continuous_subtype_val)
  let bq' : Path.Homotopic.Quotient (C.collar (bandCore C hA z₀ 1, (1 : ℝ)))
      (C.collar (bandCore C hA z₁ 1, (1 : ℝ))) := qmk (β'.map continuous_subtype_val)
  let Cq : Path.Homotopic.Quotient (C.collar (bandCore C hA z₁ 1, (1 : ℝ))) (M 1) :=
    qmk (q.map continuous_subtype_val)
  have e1 : qmk B = Bq.trans bq := by
    show qmk ((σb.trans β).map continuous_subtype_val) = _
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    rfl
  have e2 : C.complHom hx₀ g' =
      fromPath (Aq.trans (bq'.trans (Cq.trans (bq.symm.trans Bq.symm)))) := by
    show qmk ((σa.trans (β'.trans (q.trans (β.symm.trans σb.symm)))).map continuous_subtype_val) = _
    simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    rfl
  have e3 : C.crossing hx₀ one_ne_zero hn σa σb = fromPath
      (Bq.trans ((qmk (C.fibrePath (bandCore C hA z₀ 1) (-1) 1)).trans Aq.symm)) := rfl
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, FundamentalGroup.mul_def, e2, e3,
    ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, e1]
  refine (conj_band_loop Aq Bq _ bq bq' (qmk seg) Cq (qmk R) (fibrePath_trans_side C pA)).trans ?_
  show _ = qmk η
  simp only [η, Path.Homotopic.Quotient.mk_trans]
  rfl

end Manifold3.CyclicSurgery
