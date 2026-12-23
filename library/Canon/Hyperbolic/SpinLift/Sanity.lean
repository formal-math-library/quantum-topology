/-
Properties and examples of the spin lift of the holonomy.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Hyperbolic.SpinLift.Annulus
import Canon.Lemmas.Hyperbolic.SpinLift.Unique
import Canon.Lemmas.Hyperbolic.SpinLift.FrameTransport

/-!
# Tests for the spin lift

* there is exactly one spin lift, and its Möbius transformations are the holonomy;
* every loop of positive frames with orthonormal developed frames has a path of isometries, and
  the products of the value of the spin structure with the ends of the lifts do not depend on the
  frames;
* on a null-homotopic loop the end of the lift is the value of the spin structure, and both
  values occur: turning a frame once around ends at `-1`;
* twisting the spin structure by a mod 2 class twists the spin lift by this class, and changing
  the developing map by an isometry conjugates it; when the fundamental group is trivial the
  spin lift is trivial;
* on the thickened annulus `(ℂ ∖ {0}) × (0, 1)`, with the spin structure that extends over the
  axis, the structure with parabolic monodromy `z ↦ z + 1` has spin lift `-(1, 1; 0, 1)`, so the
  lift `(1, 1; 0, 1)` of the monodromy is not the spin lift, and the structure with trivial
  monodromy has trivial spin lift.
-/

namespace Hyperbolic

noncomputable section

open Filter Topology
open scoped Manifold MatrixGroups
open Module Manifold

namespace DevelopingPair

open UpperHalfSpace OrientedFrameBundle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [ConnectedSpace X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {o : Manifold.Orientation I X}
  {p₀ : OrientedFrameBundle o} {P : DevelopingPair e} {σ : SpinStructureB o p₀} {q₀ : E}
  {ρ : Γ →* SL(2, ℂ)}

/-- An immersed developing pair has exactly one spin lift for every spin structure and every
point over the base point. -/
theorem existsUnique_spinLift (hP : P.IsImmersion I) (σ : SpinStructureB o p₀) (q₀ : E) :
    ∃! ρ : Γ →* SL(2, ℂ), P.IsSpinLift σ q₀ ρ :=
  existsUnique_isSpinLift hP σ q₀

/-- The spin lift lifts the holonomy. -/
theorem IsSpinLift.moebius_eq (h : P.IsSpinLift σ q₀ ρ) (γ : Γ) :
    moebius (ρ γ) = P.hol γ := by
  obtain ⟨x, hxq, hxM, ⟨c⟩⟩ := exists_holPath h.1 o q₀ γ
  obtain ⟨p, -, hp, -⟩ := exists_standardFrame h.1 o q₀
  have hv := h.apply_eq_signedEnd p hp c hxq hxM
  rcases Int.units_eq_one_or (SpinStructureB.loopSign σ (movedLoop h.1 p hp c
    (transportFrame_eq_self h.1 p hp x hxq hxM))) with hs | hs
  · rw [signedEnd, hs, Units.val_one, one_smul] at hv
    rw [Subtype.ext hv, hxM]
  · rw [signedEnd, hs, Units.val_neg, Units.val_one, neg_smul, one_smul] at hv
    rw [show ρ γ = -x.1.2 from Subtype.ext hv, moebius_neg, hxM]

/-- The holonomy of an oriented immersed developing pair is orientation preserving. -/
theorem IsSpinLift.hol_mem (h : P.IsSpinLift σ q₀ ρ) (γ : Γ) :
    P.hol γ ∈ orientationPreserving :=
  ⟨ρ γ, h.moebius_eq γ⟩

/-- Every closed path of positive frames over a loop, with orthonormal developed frames, is moved
by a path of matrices from the identity to a matrix over the holonomy, and the spin lift is the
value of the spin structure times that matrix. -/
theorem IsSpinLift.exists_lift_eq (h : P.IsSpinLift σ q₀ ρ) {γ : Γ} (q : Path q₀ (γ • q₀))
    {p : OrientedFrameBundle o} (F : Path p p)
    (hproj : ∀ t, OrientedFrameBundle.proj (F t) = e.symm (Quotient.mk _ (q t)))
    (horth : ∀ t, IsHyperbolicOrthonormal (P.dev (q t)) (P.developedFrame (q t) (F t)))
    (k : Path p p₀) :
    ∃ (M : SL(2, ℂ)) (A : Path 1 M), moebius M = P.hol γ ∧
      (∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev (q t))
        (P.developedFrame (q t) (F t))) ∧
      (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) =
        (σ.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath k
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk F))) : ℤ) •
            (M : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨A, hA0, hA⟩ := exists_path_mapsFrame h.1 q.toContinuousMap F.toContinuousMap q.source
    hproj horth
  have hA' : ∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev (q t))
      (P.developedFrame (q t) (F t)) := fun t => by
    have h1 := hA t
    rw [show (F.toContinuousMap : unitInterval → OrientedFrameBundle o) 0 = p from F.source] at h1
    exact h1
  let A' : Path 1 (A 1) := ⟨A, hA0, rfl⟩
  obtain ⟨-, x, -, -, -, hxM, hM, -⟩ := eq_movedLoop h.1 q F A' hproj hA'
  exact ⟨A 1, A', hM ▸ hxM, hA', h.2 γ q p F (A 1) A' hproj horth hA' k⟩

/-- The product of the sign and the end of the lift does not depend on the loop of frames. -/
theorem IsSpinLift.sign_smul_eq (h : P.IsSpinLift σ q₀ ρ) {γ : Γ} {q q' : Path q₀ (γ • q₀)}
    {p p' : OrientedFrameBundle o} {F : Path p p} {F' : Path p' p'} {M M' : SL(2, ℂ)}
    {A : Path 1 M} {A' : Path 1 M'}
    (hproj : ∀ t, OrientedFrameBundle.proj (F t) = e.symm (Quotient.mk _ (q t)))
    (hproj' : ∀ t, OrientedFrameBundle.proj (F' t) = e.symm (Quotient.mk _ (q' t)))
    (horth : ∀ t, IsHyperbolicOrthonormal (P.dev (q t)) (P.developedFrame (q t) (F t)))
    (horth' : ∀ t, IsHyperbolicOrthonormal (P.dev (q' t)) (P.developedFrame (q' t) (F' t)))
    (hA : ∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev (q t))
      (P.developedFrame (q t) (F t)))
    (hA' : ∀ t, MapsFrame (A' t) (P.dev q₀) (P.developedFrame q₀ p') (P.dev (q' t))
      (P.developedFrame (q' t) (F' t))) :
    (SpinStructureB.loopSign σ F : ℤ) • (M : Matrix (Fin 2) (Fin 2) ℂ) =
      (SpinStructureB.loopSign σ F' : ℤ) • (M' : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [SpinStructureB.loopSign_eq σ F (OrientedFrameBundle.joined p p₀).somePath,
    SpinStructureB.loopSign_eq σ F' (OrientedFrameBundle.joined p' p₀).somePath,
    ← h.2 γ q p F M A hproj horth hA, ← h.2 γ q' p' F' M' A' hproj' horth' hA']

/-- The spin lift of the trivial class is the identity, so on a null-homotopic loop the end of the
lift is the value of the spin structure on the frames. -/
theorem IsSpinLift.end_of_nullHomotopic (h : P.IsSpinLift σ q₀ ρ) {q : Path q₀ ((1 : Γ) • q₀)}
    {p : OrientedFrameBundle o} {F : Path p p} {M : SL(2, ℂ)} {A : Path 1 M}
    (hproj : ∀ t, OrientedFrameBundle.proj (F t) = e.symm (Quotient.mk _ (q t)))
    (horth : ∀ t, IsHyperbolicOrthonormal (P.dev (q t)) (P.developedFrame (q t) (F t)))
    (hA : ∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev (q t))
      (P.developedFrame (q t) (F t))) :
    (M : Matrix (Fin 2) (Fin 2) ℂ) = (SpinStructureB.loopSign σ F : ℤ) • 1 := by
  have h1 := h.2 1 q p F M A hproj horth hA (OrientedFrameBundle.joined p p₀).somePath
  rw [map_one, Matrix.SpecialLinearGroup.coe_one, ← SpinStructureB.loopSign_eq σ F] at h1
  rcases Int.units_eq_one_or (SpinStructureB.loopSign σ F) with hs | hs <;> rw [hs] at h1 ⊢
  · simpa using h1.symm
  · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h1 ⊢
    rw [h1, neg_neg]

/-- Turning a frame once around at `q₀` is a closed path of orthonormal frames with sign `-1`
whose lift ends at `-1`. -/
theorem exists_turn (hP : P.IsImmersion I) (σ : SpinStructureB o p₀) (q₀ : E) :
    ∃ (p : OrientedFrameBundle o) (F : Path p p)
      (A : Path (1 : SL(2, ℂ)) (-1)),
      (∀ t, OrientedFrameBundle.proj (F t) = e.symm (Quotient.mk _ q₀)) ∧
      (∀ t, IsHyperbolicOrthonormal (P.dev q₀) (P.developedFrame q₀ (F t))) ∧
      (∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev q₀)
        (P.developedFrame q₀ (F t))) ∧
      SpinStructureB.loopSign σ F = -1 :=
  exists_turnLoop hP σ q₀

/-- Twisting the spin structure by a class `α` multiplies the spin lift at `γ` by the value of
`α` on the projection of a path from `q₀` to `γ • q₀`, carried to the base point. -/
theorem IsSpinLift.twist_apply {α : FundamentalGroup X (OrientedFrameBundle.proj p₀) →* ℤˣ}
    {ρ' : Γ →* SL(2, ℂ)} (h : P.IsSpinLift σ q₀ ρ)
    (h' : P.IsSpinLift (SpinStructureB.twist α σ) q₀ ρ') {γ : Γ} (q : Path q₀ (γ • q₀))
    (r : Path (e.symm (Quotient.mk _ q₀)) (OrientedFrameBundle.proj p₀)) :
    (ρ' γ : Matrix (Fin 2) (Fin 2) ℂ) =
      (α (FundamentalGroup.fundamentalGroupMulEquivOfPath r
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((q.map P.isQuotientCoveringMap_proj.continuous).cast rfl
            (P.proj_smul_eq γ q₀).symm)))) : ℤ) • (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨x, hxq, hxM, ⟨c⟩⟩ := exists_holPath h.1 o q₀ γ
  obtain ⟨p, -, hp, -⟩ := exists_standardFrame h.1 o q₀
  set F := movedLoop h.1 p hp c (transportFrame_eq_self h.1 p hp x hxq hxM) with hF
  let k : Path p p₀ := (OrientedFrameBundle.joined p p₀).somePath
  rw [h.apply_eq_signedEnd p hp c hxq hxM, h'.apply_eq_signedEnd p hp c hxq hxM]
  unfold signedEnd
  rw [← hF, SpinStructureB.loopSign_twist α σ F k, smul_smul, ← Units.val_mul,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  congr 2
  rw [mul_comm]
  congr 1
  let q' : Path q₀ (γ • q₀) := ⟨⟨fun t => (c t).1.1,
      continuous_fst.comp (continuous_subtype_val.comp c.continuous)⟩,
    by show (c 0).1.1 = q₀; rw [c.source]; rfl,
    by show (c 1).1.1 = γ • q₀; rw [c.target, hxq]⟩
  have := P.simplyConnectedSpace
  have hqq : Path.Homotopic (q.map P.isQuotientCoveringMap_proj.continuous)
      (q'.map P.isQuotientCoveringMap_proj.continuous) :=
    (SimplyConnectedSpace.paths_homotopic q q').map
      ⟨_, P.isQuotientCoveringMap_proj.continuous⟩
  have key : ∀ (y : X) (hy : y = e.symm (Quotient.mk _ q₀)) (k' : Path y _) (G : Path y y)
      (_ : ∀ t, G t = e.symm (Quotient.mk _ (q' t))),
      α (FundamentalGroup.fundamentalGroupMulEquivOfPath k'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk G))) =
      α (FundamentalGroup.fundamentalGroupMulEquivOfPath r
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((q.map P.isQuotientCoveringMap_proj.continuous).cast rfl
            (P.proj_smul_eq γ q₀).symm)))) := by
    rintro y rfl k' G hG
    rw [FundamentalGroup.monoidHom_mulEquivOfPath_eq α k' r]
    congr 3
    refine Quotient.sound ?_
    have h1 : G = (q'.map P.isQuotientCoveringMap_proj.continuous).cast rfl
        (P.proj_smul_eq γ q₀).symm := Path.ext (funext hG)
    rw [h1]
    have aux : ∀ {a b a' b' : X} (f f' : Path a b) (ha : a' = a) (hb : b' = b),
        f.Homotopic f' → (f.cast ha hb).Homotopic (f'.cast ha hb) := by
      rintro a b a' b' f f' rfl rfl h
      exact h
    exact aux _ _ _ _ hqq.symm
  exact key _ hp _ _ fun t => rfl

/-- Changing the developing map by a Möbius transformation conjugates the spin lift. -/
theorem IsSpinLift.postcomp (h : P.IsSpinLift σ q₀ ρ) (B : SL(2, ℂ)) :
    (P.postcomp (moebius B)).IsSpinLift σ q₀ ((MulAut.conj B).toMonoidHom.comp ρ) := by
  have hmap : ∀ q, (P.postcomp (moebius B)).developedMap q =
      coordinateMap (moebius B) ∘ P.developedMap q := fun q => funext fun x =>
    (coordinateMap_coords (moebius B) _).symm
  have hDinv : ∀ (z : UpperHalfSpace) (v : ℂ × ℝ),
      fderiv ℝ (coordinateMap (moebius B⁻¹)) (coords (moebius B z))
        (fderiv ℝ (coordinateMap (moebius B)) (coords z) v) = v := fun z v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_coordinateMap_mul, ← map_mul, inv_mul_cancel,
      map_one, fderiv_coordinateMap_one]
    rfl
  have hBinv : ∀ z, moebius B⁻¹ (moebius B z) = z := fun z => by
    rw [map_inv]
    exact IsometryEquiv.symm_apply_apply _ _
  have hdev : ∀ q (p : OrientedFrameBundle o), p.1.1 = e.symm (Quotient.mk _ q) → ∀ i,
      (P.postcomp (moebius B)).developedFrame q p i =
        fderiv ℝ (coordinateMap (moebius B)) (coords (P.dev q)) (P.developedFrame q p i) := by
    intro q p hp i
    rw [developedFrame_eq, developedFrame_eq, hmap, hp]
    have hg : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (coordinateMap (moebius B))
        (P.developedMap q (e.symm (Quotient.mk _ q)))
        (fderiv ℝ (coordinateMap (moebius B)) (coords (P.dev q))) := by
      rw [P.developedMap_proj]
      exact (differentiableAt_coordinateMap (moebius B) (P.dev q)).hasFDerivAt.hasMFDerivAt
    rw [(hg.comp _ ((h.1 q).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv]
    rfl
  refine ⟨fun q => ?_, fun γ q p F M A hproj horth hA k => ?_⟩
  · rw [hmap]
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (h.1 q)
      (isLocalDiffeomorphAt_coordinateMap B
        (by rw [P.developedMap_proj]; exact (P.dev q).t_pos))
  have hp : p.1.1 = e.symm (Quotient.mk _ q₀) := by
    have h1 := hproj 0
    rwa [F.source, q.source] at h1
  let A' : Path (1 : SL(2, ℂ)) (B⁻¹ * M * B) :=
    (A.map ((continuous_const.mul continuous_id).mul continuous_const :
      Continuous fun N : SL(2, ℂ) => B⁻¹ * N * B)).cast (by simp) rfl
  have horth' : ∀ t, IsHyperbolicOrthonormal (P.dev (q t)) (P.developedFrame (q t) (F t)) :=
    fun t => by
      have h1 := isHyperbolicOrthonormal_fderiv_iso (moebius B⁻¹) (horth t)
      simp only [postcomp_dev, hBinv, hdev _ _ (hproj t), hDinv] at h1
      exact h1
  have hA' : ∀ t, MapsFrame (A' t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev (q t))
      (P.developedFrame (q t) (F t)) := fun t => by
    obtain ⟨h1, h2⟩ := hA t
    simp only [postcomp_dev] at h1 h2
    refine ⟨?_, fun i => ?_⟩
    · show moebius (B⁻¹ * A t * B) _ = _
      rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, h1, hBinv]
    · show fderiv ℝ (coordinateMap (moebius (B⁻¹ * A t * B))) _ _ = _
      have h3 := h2 i
      rw [hdev _ _ hp, hdev _ _ (hproj t)] at h3
      rw [map_mul, map_mul, fderiv_coordinateMap_mul, fderiv_coordinateMap_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h3, h1]
      exact hDinv _ _
  have h1 := h.2 γ q p F _ A' hproj horth' hA' k
  show (B : Matrix (Fin 2) (Fin 2) ℂ) * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *
    ((B⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul]
  rw [show B * (B⁻¹ * M * B) * B⁻¹ = M by group]

/-- When the fundamental group is trivial the spin lift is trivial. -/
theorem IsSpinLift.eq_one_of_subsingleton [Subsingleton Γ] (_h : P.IsSpinLift σ q₀ ρ) : ρ = 1 :=
  MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]

end DevelopingPair

namespace ThickenedAnnulus

open UpperHalfSpace OrientedFrameBundle DevelopingPair

attribute [local instance] deckAction

/-- The translation `z ↦ z + s`. -/
def shiftMatrix (s : ℂ) : SL(2, ℂ) :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The translation in coordinates. -/
theorem coordinateMap_shiftMatrix (s : ℂ) {y : ℂ × ℝ} (hy : 0 < y.2) :
    coordinateMap (moebius (shiftMatrix s)) y = y + (s, 0) := by
  rw [coordinateMap, dif_pos hy]
  show coords (shiftMatrix s • UpperHalfSpace.mk y.1 y.2 hy) = _
  refine Prod.ext ?_ ?_
  · rw [coords_fst, UpperHalfSpace.smul_z]
    simp [shiftMatrix, UpperHalfSpace.denom]
  · rw [coords_snd, UpperHalfSpace.smul_t]
    simp [shiftMatrix, UpperHalfSpace.denom]

/-- The differential of a translation is the identity. -/
theorem fderiv_shiftMatrix (s : ℂ) (z : UpperHalfSpace) (v : ℂ × ℝ) :
    fderiv ℝ (coordinateMap (moebius (shiftMatrix s))) (coords z) v = v := by
  have h : coordinateMap (moebius (shiftMatrix s)) =ᶠ[𝓝 (coords z)] fun y => y + (s, (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < (coords z).2 from z.t_pos)] with y hy
    exact coordinateMap_shiftMatrix s hy
  rw [h.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  rfl

/-- The translations depend continuously on the vector. -/
theorem continuous_shiftMatrix : Continuous shiftMatrix := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

/-- The frame `(1, 0)`, `(i, 0)`, `(0, 1)` at a point of the annulus. -/
def flatFrame (x : space) : OrientedFrameBundle (opensOrientation space) :=
  ⟨(x, fun i => ⟨x, (halfSpaceBasis.reindex (finCongr finrank_halfSpace.symm) i : ℂ × ℝ)⟩),
    halfSpaceBasis.reindex (finCongr finrank_halfSpace.symm), rfl, fun _ => rfl⟩

/-- The vectors of the flat frame. -/
theorem ambientVec_flatFrame (x : space) (j : Fin 3) :
    ambientVec (flatFrame x) j = halfSpaceBasis j := by
  rw [ambientVec_eq]
  show (halfSpaceBasis.reindex (finCongr finrank_halfSpace.symm))
    (finCongr finrank_halfSpace.symm j) = _
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]

/-- The lifted generating loop, from `(0, 1/2)` to `(1, 1/2)`. -/
def lift (t : ℝ) : slab :=
  ⟨((t : ℂ), 1 / 2), by norm_num, by norm_num⟩

/-- The lifted loop is continuous. -/
theorem continuous_lift : Continuous lift :=
  (Complex.continuous_ofReal.prodMk continuous_const).subtype_mk _

/-- The lifted loop starts at the base point. -/
theorem lift_zero : lift 0 = basePoint :=
  Subtype.ext (Prod.ext (by simp [lift, basePoint]) rfl)

/-- The lifted loop ends at the translate of the base point. -/
theorem lift_one : lift 1 = Multiplicative.ofAdd (1 : ℤ) • basePoint :=
  Subtype.ext (Prod.ext (by simp [lift, basePoint, smul_val]) rfl)

/-- The vectors of the differential of the projection along the lifted loop. -/
theorem fderiv_wrapMap_lift (t : ℝ) (v : ℂ × ℝ) :
    fderiv ℝ wrapMap (lift t).1 v =
      ((Circle.exp (2 * Real.pi * t) : ℂ) * (fderiv ℝ wrapMap basePoint.1 v).1,
        (fderiv ℝ wrapMap basePoint.1 v).2) := by
  rw [fderiv_wrapMap, fderiv_wrapMap, Circle.coe_exp]
  refine Prod.ext ?_ rfl
  show 2 * (Real.pi : ℂ) * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * v.1 = _
  simp only [basePoint, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [show 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I = 2 * Real.pi * Complex.I * t by ring]
  ring

/-- With respect to the spin structure that extends over the axis, the spin lift of the parabolic
monodromy is `-(1, 1; 0, 1)` at the generator and that of the trivial monodromy is trivial. -/
theorem exists_spinStructure_values (p₀ : OrientedFrameBundle (opensOrientation space)) :
    ∃ σ : SpinStructureB (opensOrientation space) p₀,
      (∀ ρ, parabolicPair.IsSpinLift σ basePoint ρ →
        ρ (Multiplicative.ofAdd 1) = -translationMatrix (Multiplicative.ofAdd 1)) ∧
      (∀ ρ, trivialPair.IsSpinLift σ basePoint ρ → ρ = 1) := by
  obtain ⟨σ, hflat⟩ := exists_flatSpinStructure space p₀
  refine ⟨σ, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · -- the parabolic structure
    have hmove : ∀ t : ℝ,
        moebius (shiftMatrix t) (parabolicPair.dev basePoint) = parabolicPair.dev (lift t) :=
      fun t => by
        refine coords_injective ((coordinateMap_coords _ _).symm.trans ?_)
        refine (coordinateMap_shiftMatrix _ (parabolicPair.dev basePoint).t_pos).trans ?_
        show ((0 : ℂ), (1 / 2 : ℝ)) + ((t : ℂ), (0 : ℝ)) = ((t : ℂ), (1 / 2 : ℝ))
        simp
    let x : transporters parabolicPair basePoint := ⟨(lift 1, shiftMatrix (1 : ℝ)), hmove 1⟩
    let c : Path (baseTransporter parabolicPair basePoint) x :=
      ⟨⟨fun t => ⟨(lift t, shiftMatrix (t : ℝ)), hmove t⟩,
        Continuous.subtype_mk ((continuous_lift.comp continuous_subtype_val).prodMk
          (continuous_shiftMatrix.comp
            (Complex.continuous_ofReal.comp continuous_subtype_val))) _⟩,
        Subtype.ext (Prod.ext lift_zero (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [shiftMatrix, baseTransporter])), rfl⟩
    have hT : translationMatrix (Multiplicative.ofAdd 1) = shiftMatrix (1 : ℝ) :=
      Subtype.ext (by simp [coe_translationMatrix, shiftMatrix])
    have hM : moebius x.1.2 = parabolicPair.hol (Multiplicative.ofAdd 1) := by
      show moebius (shiftMatrix (1 : ℝ)) = moebius (translationMatrix (Multiplicative.ofAdd 1))
      rw [hT]
    let p := flatFrame (wrap basePoint)
    have hv := hρ.apply_eq_signedEnd p rfl c lift_one hM
    set F := movedLoop hρ.1 p rfl c (transportFrame_eq_self hρ.1 p rfl x lift_one hM) with hF
    let i₀ : Fin (finrank ℝ (ℂ × ℝ)) := finCongr finrank_halfSpace.symm 0
    let i₁ : Fin (finrank ℝ (ℂ × ℝ)) := finCongr finrank_halfSpace.symm 1
    have h01 : i₀ ≠ i₁ := fun h =>
      absurd ((finCongr finrank_halfSpace.symm).injective h) (by decide)
    have hone := (rotationLoop_one p i₀ i₁ h01).symm
    have hsign : SpinStructureB.loopSign σ F = -1 := by
      rw [← SpinStructureB.loopSign_circleLoop_rotationLoop σ p i₀ i₁ h01,
        ← SpinStructureB.loopSign_cast σ
          (FundamentalGroup.circleLoop (rotationLoop p i₀ i₁ h01)) hone]
      refine hflat p F _ fun t j => ?_
      have hdev : parabolicPair.developedFrame (lift t) (F t) (finCongr finrank_halfSpace.symm j) =
          parabolicPair.developedFrame basePoint p (finCongr finrank_halfSpace.symm j) :=
        (congrFun (developedFrame_transportFrame hρ.1 p rfl (c t)) _).trans
          (fderiv_shiftMatrix _ _ _)
      rw [← developedFrame_parabolicPair (lift t) (F t) rfl j, hdev, fderiv_wrapMap_lift,
        developedFrame_parabolicPair basePoint p rfl j, Path.cast_coe]
      show _ = ambientVec (rotationLoop p i₀ i₁ h01 (Circle.exp (2 * Real.pi * t))) j
      rw [ambientVec_rotationLoop]
      simp only [ambientVec_flatFrame, p]
      fin_cases j
      · refine Prod.ext ?_ ?_ <;>
          simp [halfSpaceBasis_zero, halfSpaceBasis_one, Complex.re_add_im]
      · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [halfSpaceBasis_zero, halfSpaceBasis_one]
      · simp [halfSpaceBasis_two]
    refine Subtype.ext ?_
    rw [hv]; simp only [signedEnd]; rw [← hF, hsign, hT, Matrix.SpecialLinearGroup.coe_neg]
    simp [x]
  · -- the trivial structure
    have hmove : ∀ t : ℝ,
        moebius (shiftMatrix ((Circle.exp (2 * Real.pi * t) : ℂ) - 1))
          (trivialPair.dev basePoint) = trivialPair.dev (lift t) := fun t => by
      refine coords_injective ((coordinateMap_coords _ _).symm.trans ?_)
      refine (coordinateMap_shiftMatrix _ (trivialPair.dev basePoint).t_pos).trans ?_
      show wrapMap basePoint.1 + (_, (0 : ℝ)) = wrapMap (lift t).1
      refine Prod.ext ?_ ?_
      · simp [wrapMap, basePoint, lift, Circle.coe_exp]
        ring_nf
      · simp [wrapMap, basePoint, lift]
    let s : ℝ → ℂ := fun t => (Circle.exp (2 * Real.pi * t) : ℂ) - 1
    have hs1 : shiftMatrix (s 1) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shiftMatrix, s]
    have hs0 : shiftMatrix (s 0) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shiftMatrix, s]
    let x : transporters trivialPair basePoint := ⟨(lift 1, shiftMatrix (s 1)), hmove 1⟩
    let c : Path (baseTransporter trivialPair basePoint) x :=
      ⟨⟨fun t => ⟨(lift t, shiftMatrix (s t)), hmove t⟩,
        Continuous.subtype_mk ((continuous_lift.comp continuous_subtype_val).prodMk
          (continuous_shiftMatrix.comp ((continuous_subtype_val.comp
            ((Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))).sub
              continuous_const))) _⟩,
        Subtype.ext (Prod.ext lift_zero hs0), rfl⟩
    have hM : moebius x.1.2 = trivialPair.hol (Multiplicative.ofAdd 1) := by
      show moebius (shiftMatrix (s 1)) = 1
      rw [hs1, map_one]
    let p := flatFrame (wrap basePoint)
    have hv := hρ.apply_eq_signedEnd p rfl c lift_one hM
    set F := movedLoop hρ.1 p rfl c (transportFrame_eq_self hρ.1 p rfl x lift_one hM) with hF
    have hsign : SpinStructureB.loopSign σ F = 1 := by
      rw [← SpinStructureB.loopSign_refl σ p]
      refine hflat p F _ fun t j => ?_
      show _ = ambientVec p j
      rw [← developedFrame_trivialPair (lift t) (F t) rfl j,
        ← developedFrame_trivialPair basePoint p rfl j]
      exact (congrFun (developedFrame_transportFrame hρ.1 p rfl (c t)) _).trans
        (fderiv_shiftMatrix _ _ _)
    have h1 : ρ (Multiplicative.ofAdd 1) = 1 := by
      refine Subtype.ext ?_
      rw [hv]; simp only [signedEnd]; rw [← hF, hsign]
      simp [x, hs1]
    refine MonoidHom.ext fun n => ?_
    rw [show n = Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd n from
      Multiplicative.toAdd.injective (by simp), map_zpow, h1, _root_.one_zpow]
    rfl

/-- The spin lift of the parabolic structure exists; for the spin structure that extends over the
axis it is not the lift of trace `2` of the monodromy. -/
theorem not_isSpinLift_translationMatrix (p₀ : OrientedFrameBundle (opensOrientation space)) :
    ∃ σ : SpinStructureB (opensOrientation space) p₀,
      (∃ ρ, parabolicPair.IsSpinLift σ basePoint ρ) ∧
        ¬ parabolicPair.IsSpinLift σ basePoint translationMatrix := by
  obtain ⟨σ, hσ, -⟩ := exists_spinStructure_values p₀
  exact ⟨σ, (existsUnique_isSpinLift isImmersion_parabolicPair σ basePoint).exists,
    fun h => ne_neg_self _ (hσ _ h)⟩

/-- Every spin structure on the thickened annulus has a spin lift of the parabolic structure. -/
theorem exists_isSpinLift_parabolicPair (p₀ : OrientedFrameBundle (opensOrientation space))
    (σ : SpinStructureB (opensOrientation space) p₀) :
    ∃ ρ, parabolicPair.IsSpinLift σ basePoint ρ :=
  (existsUnique_isSpinLift isImmersion_parabolicPair σ basePoint).exists

/-- The thickened annulus has frames, so the examples are not vacuous. -/
theorem nonempty_frame : Nonempty (OrientedFrameBundle (opensOrientation space)) :=
  ⟨flatFrame (wrap basePoint)⟩

end ThickenedAnnulus

end

end Hyperbolic
