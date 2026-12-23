/-
Filling the tubes of a stack gives the tangle dug evidently to the composite.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.EvidentDig
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.StackedDomain

/-!
# Stacked fillings

Let two tangles be dug evidently to cobordisms and be filled by tubes in cubes.  The tubes of the
stack fill a tangle dug evidently to the composite: in each half the filling is followed by the
push away from the seam tubes, and the lens between the two pushed sides is the solid torus glued
to a seam circle.

## Main results

* `FiniteTypeFoundations.IsStackedTubes.exists_filling`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g k f : ℕ}

/-- The swelling is symmetric. -/
theorem marginHeight_symm (t : I) : marginHeight (σ t) = marginHeight t := by
  unfold marginHeight
  rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Real.sin_pi_sub]

/-- The push commutes with running backwards. -/
theorem pushParam_symm (p : TubeDomain) :
    pushParam (σ p.1, p.2) = (σ (pushParam p).1, (pushParam p).2) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show (1 + marginHeight (σ p.1) * _) • (p.2 : ℂ) = _
  rw [marginHeight_symm]
  rfl

namespace BottomTopTangle

variable {T : BottomTopTangle g f} {M : Cobordism g f} {j : C(M.carrier, T.carrier)}

/-- A map of what is dug is one of the exterior. -/
theorem IsEvidentDig.exists_lift (h : T.IsEvidentDig M j) {X : Type} [TopologicalSpace X]
    (i : C(M.carrier, X)) (hi : Function.Injective i) :
    ∃ lam : C(T.exterior, X), Function.Injective lam ∧
      (∀ a (ha : j a ∈ T.exterior), lam ⟨j a, ha⟩ = i a) ∧
      ∀ x : T.exterior, ∃ a, j a = x ∧ lam x = i a := by
  let e : M.carrier ≃ₜ T.exterior :=
    h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)
  have he : ∀ a, (e a : T.carrier) = j a := fun a => rfl
  refine ⟨i.comp ⟨e.symm, e.symm.continuous⟩, hi.comp e.symm.injective, fun a ha => ?_,
    fun x => ⟨e.symm x, by rw [← he, e.apply_symm_apply], rfl⟩⟩
  show i (e.symm ⟨j a, ha⟩) = i a
  rw [show (⟨j a, ha⟩ : T.exterior) = e a from Subtype.ext (he a).symm, e.symm_apply_apply]

/-- The bottom surface is carried onto the dug bottom face. -/
theorem IsEvidentDig.range_bottom (h : T.IsEvidentDig M j) :
    range (fun x => j (M.bottom x)) = T.dugFace false := by
  obtain ⟨D, -, hf, ht, -, hR⟩ := T.isFaceArcs_bottom.exists_map T
  rw [← hR]
  exact congrArg range (funext (h.bottom_eq hf ht))

/-- The top surface is carried onto the dug top face. -/
theorem IsEvidentDig.range_top (h : T.IsEvidentDig M j) :
    range (fun x => j (M.top x)) = T.dugFace true := by
  obtain ⟨D, -, hf, ht, -, hR⟩ := T.isFaceArcs_top.exists_map T
  rw [← hR]
  exact congrArg range (funext (h.top_eq hf ht))

/-- A point of the bottom face off the feet is under a flat point of the surface. -/
theorem IsEvidentDig.exists_flat_bottom (h : T.IsEvidentDig M j) (q : modelSurface 0 0)
    (hq : (q : Space) 2 = -1) (he : T.param q ∈ T.exterior) :
    ∃ x ∈ flatPart f, faceUnder false x = q ∧ j (M.bottom x) = T.param q := by
  obtain ⟨D, -, hf, ht, hread, hR⟩ := T.isFaceArcs_bottom.exists_map T
  obtain ⟨x, hx⟩ := hR.symm.subset (Or.inl ⟨⟨q, hq, rfl⟩, he⟩)
  obtain ⟨hxf, e⟩ := hread x q hx
  exact ⟨x, hxf, e.symm, by rw [h.bottom_flat x hxf, ← e]⟩

/-- A point of the top face off the feet is under a flat point of the surface. -/
theorem IsEvidentDig.exists_flat_top (h : T.IsEvidentDig M j) (q : modelSurface 0 0)
    (hq : (q : Space) 2 = 1) (he : T.param q ∈ T.exterior) :
    ∃ x ∈ flatPart g, faceUnder true x = q ∧ j (M.top x) = T.param q := by
  obtain ⟨D, -, hf, ht, hread, hR⟩ := T.isFaceArcs_top.exists_map T
  obtain ⟨x, hx⟩ := hR.symm.subset (Or.inl ⟨⟨q, hq, rfl⟩, he⟩)
  obtain ⟨hxf, e⟩ := hread x q hx
  exact ⟨x, hxf, e.symm, by rw [h.top_flat x hxf, ← e]⟩

/-- A point at most at the height of the swelling lies on a dug face only on the side. -/
theorem norm_eq_one_of_mem_dugFace (T : BottomTopTangle g f) {top : Bool} {a : ArcIndex g f}
    {p : TubeDomain} (h : T.tube a p ∈ T.dugFace top)
    (hp : ‖(p.2 : ℂ)‖ ≤ 1 + marginHeight p.1) : ‖(p.2 : ℂ)‖ = 1 := by
  rcases h with ⟨⟨q, -, hq⟩, hE⟩ | h
  · have hb : T.tube a p ∈ TopManifold.manifoldBoundary 3 T.carrier := by
      rw [← T.range_param, ← hq]
      exact mem_range_self q
    rw [marginHeight_eq_zero_iff.2 ((T.tube_mem_boundary_iff a p).1 hb), add_zero] at hp
    exact le_antisymm hp ((T.tube_mem_exterior_iff a p).1 hE)
  · obtain ⟨b, -, q, hq, e⟩ := mem_iUnion₂.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (b, q)) (a₂ := (a, p)) e)
    exact hq

/-- In the half domain the points of the boundary off the other face are off the open tubes. -/
theorem param_mem_exterior_of_mem_halfDomain (T : BottomTopTangle g f) {l : ℕ}
    {S : FramedTangleB (g + f) l} {K : ArcIndex g f → ℝ × ℂ → Space}
    {J : Fin l → ℝ × ℂ → Space} (hT : AreTubesOf S K J) {top : Bool} (q : modelSurface 0 0)
    (hq : (q : Space) ∈ halfDomain K J top) (h2 : (q : Space) 2 = faceHeight top) :
    T.param q ∈ T.exterior := by
  by_contra hc
  obtain ⟨a, e, w, hw, rfl⟩ := T.exists_endPoint_of_notMem hc
  rw [endPoint, facePoint_apply_two] at h2
  refine hq.2 a (eq_of_faceHeight_eq h2) ⟨(if e then 1 else 0, (w : ℂ)), ⟨?_, hw⟩, ?_⟩
  · cases e <;> simp
  · obtain ⟨h0, h1⟩ := hT.2.2.1 a (w : ℂ) (mem_closedBall_zero_iff.1 w.2)
    cases e
    · exact h0
    · exact h1

end BottomTopTangle

open BottomTopTangle

theorem upperHalf_eq_self {q : Space} (h : q 2 = 1) : upperHalf q = q := by
  ext i; fin_cases i <;> simp [upperHalf, h]

theorem lowerHalf_eq_self {q : Space} (h : q 2 = -1) : lowerHalf q = q := by
  ext i; fin_cases i <;> simp [lowerHalf, h]; norm_num

namespace IsStackedTubes

variable {l m n : ℕ} {KA : ArcIndex g k → ℝ × ℂ → Space} {JA : Fin l → ℝ × ℂ → Space}
  {KB : ArcIndex k f → ℝ × ℂ → Space} {JB : Fin m → ℝ × ℂ → Space}
  {e : Fin k ⊕ (Fin l ⊕ Fin m) ≃ Fin n} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin n → ℝ × ℂ → Space} {SA : FramedTangleB (g + k) l} {SB : FramedTangleB (k + f) m}
  {TA : BottomTopTangle g k} {TB : BottomTopTangle k f} {A : Cobordism g k} {B : Cobordism k f}
  {P : Cobordism g f} {jA : C(A.carrier, TA.carrier)} {jB : C(B.carrier, TB.carrier)}

/-- **The stack fills the tangle of the composite.** If the tubes of two cubes fill tangles dug
evidently to `A` and `B`, the stacked tubes fill one dug evidently to a composite `P` of them. -/
theorem exists_filling (h : IsStackedTubes KA JA KB JB e K J) (hTA : AreTubesOf SA KA JA)
    (hTB : AreTubesOf SB KB JB) (hFA : IsFilledBy KA JA TA) (hFB : IsFilledBy KB JB TB)
    (hA : TA.IsEvidentDig A jA) (hB : TB.IsEvidentDig B jB)
    (hP : Cobordism.IsComposite A B P) :
    ∃ (TP : BottomTopTangle g f) (jP : C(P.carrier, TP.carrier)),
      TP.IsEvidentDig P jP ∧ IsFilledBy K J TP := by
  classical
  obtain ⟨iA, iB, hiA, hiB, hcovP, hmeetP, hPtop, hPbot, hPup, hPlo⟩ := hP
  obtain ⟨TP, jP, hjP⟩ := P.exists_isEvidentDig
  have hjPi := hjP.isEmbedding.injective
  obtain ⟨lamA, hlamA, hlamA_j, hlamA_x⟩ := hA.exists_lift (jP.comp iA) (hjPi.comp hiA.injective)
  obtain ⟨lamB, hlamB, hlamB_j, hlamB_x⟩ := hB.exists_lift (jP.comp iB) (hjPi.comp hiB.injective)
  have hoff : ∀ z a p, ‖(p.2 : ℂ)‖ < 1 → jP z ≠ TP.tube a p := fun z a p hp e => by
    have := hjP.range_eq.subset (mem_range_self z)
    rw [e, TP.tube_mem_exterior_iff] at this
    linarith
  have hlamA_off : ∀ x a p, ‖(p.2 : ℂ)‖ < 1 → lamA x ≠ TP.tube a p := fun x a p hp e => by
    obtain ⟨z, -, hz⟩ := hlamA_x x
    exact hoff _ a p hp (hz.symm.trans e)
  have hlamB_off : ∀ x a p, ‖(p.2 : ℂ)‖ < 1 → lamB x ≠ TP.tube a p := fun x a p hp e => by
    obtain ⟨z, -, hz⟩ := hlamB_x x
    exact hoff _ a p hp (hz.symm.trans e)
  have hsep : ∀ x x', lamA x = lamB x' →
      (x : TA.carrier) ∈ TA.dugFace false ∧ (x' : TB.carrier) ∈ TB.dugFace true := fun x x' e => by
    obtain ⟨a, ha, hax⟩ := hlamA_x x
    obtain ⟨b, hb, hbx⟩ := hlamB_x x'
    obtain ⟨z, rfl, rfl⟩ := (hmeetP a b).1 (hjPi (hax.symm.trans (e.trans hbx)))
    exact ⟨hA.range_bottom.subset ⟨z, ha⟩, hB.range_top.subset ⟨z, hb⟩⟩
  -- the discs off the seam
  let uA : ArcIndex g k → C(TubeDomain, TP.carrier) := Sum.elim (fun a => TP.tube (.inl a))
    fun j => ContinuousMap.const _ (TP.param (endPoint (Sum.inr j : ArcIndex g k) false 0))
  let uB : ArcIndex k f → C(TubeDomain, TP.carrier) := Sum.elim
    (fun j => ContinuousMap.const _ (TP.param (endPoint (Sum.inl j : ArcIndex k f) false 0)))
    fun a => TP.tube (.inr a)
  obtain ⟨mA, μA, hmAi, hμAi, hmAu, hmAs, hmAp, hmAd, hμAd, hμAr, hmμA, hgA, hcA, hrA, hxA⟩ :=
    exists_halfFilling hTA hFA false lamA hlamA uA
      (fun a p hp ha hn => by
        rcases a with a | a
        swap
        · exact absurd rfl ha
        obtain ⟨t, w⟩ := p
        let ζ : Circle := ⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hn⟩
        have e1 : jA (A.top (handleTube g (a, σ t, ζ))) = TA.tube (.inl a) (t, w) := by
          rw [hA.top_tube, unitInterval.symm_symm]; rfl
        show TP.tube (.inl a) (t, w) = _
        rw [show (⟨_, hp⟩ : TA.exterior) = ⟨_, e1.symm ▸ hp⟩ from Subtype.ext e1.symm,
          hlamA_j _ _]
        show _ = jP (iA (A.top _))
        rw [← hPtop, hjP.top_tube, unitInterval.symm_symm]
        rfl)
      (fun a p ha hn => by
        rcases a with a | a
        · rintro ⟨x, hx⟩
          exact hlamA_off x _ p hn hx
        · exact absurd rfl ha)
      (fun a a' p p' ha ha' hp hp' e => by
        rcases a with a | a
        swap
        · exact absurd rfl ha
        rcases a' with a' | a'
        swap
        · exact absurd rfl ha'
        obtain ⟨e1, e2⟩ := Prod.mk.inj (TP.isEmbedding_tube.injective
          (a₁ := (Sum.inl a, p)) (a₂ := (Sum.inl a', p')) e)
        exact ⟨by rw [Sum.inl.inj e1], e2⟩)
  obtain ⟨mB, μB, hmBi, hμBi, hmBu, hmBs, hmBp, hmBd, hμBd, hμBr, hmμB, hgB, hcB, hrB, hxB⟩ :=
    exists_halfFilling hTB hFB true lamB hlamB uB
      (fun a p hp ha hn => by
        rcases a with a | a
        · exact absurd rfl ha
        obtain ⟨t, w⟩ := p
        let ζ : Circle := ⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hn⟩
        have e1 : jB (B.bottom (handleTube f (a, t, ζ))) = TB.tube (.inr a) (t, w) := by
          rw [hB.bottom_tube]; rfl
        show TP.tube (.inr a) (t, w) = _
        rw [show (⟨_, hp⟩ : TB.exterior) = ⟨_, e1.symm ▸ hp⟩ from Subtype.ext e1.symm,
          hlamB_j _ _]
        show _ = jP (iB (B.bottom _))
        rw [← hPbot, hjP.bottom_tube]
        rfl)
      (fun a p ha hn => by
        rcases a with a | a
        · exact absurd rfl ha
        · rintro ⟨x, hx⟩
          exact hlamB_off x _ p hn hx)
      (fun a a' p p' ha ha' hp hp' e => by
        rcases a with a | a
        · exact absurd rfl ha
        rcases a' with a' | a'
        · exact absurd rfl ha'
        obtain ⟨e1, e2⟩ := Prod.mk.inj (TP.isEmbedding_tube.injective
          (a₁ := (Sum.inr a, p)) (a₂ := (Sum.inr a', p')) e)
        exact ⟨by rw [Sum.inr.inj e1], e2⟩)
  -- the two halves agree on the seam
  have hseam : ∀ (y : halfDomain KA JA false) (y' : halfDomain KB JB true),
      upperHalf y = lowerHalf y' → mA y = mB y' := by
    intro y y' ey
    have h2 : ((y : Space) 2 + 1) / 2 = ((y' : Space) 2 - 1) / 2 :=
      congrArg (fun v : Space => v 2) ey
    have hy2 : (y : Space) 2 = -1 := by
      linarith [(abs_le.1 y.2.1.1.2.2).1, (abs_le.1 y'.2.1.1.2.2).2]
    have hy2' : (y' : Space) 2 = 1 := by linarith
    let q : modelSurface 0 0 := ⟨y, mem_modelSurface_zero.2 ⟨y.2.1.1, fun h => by
      have := h.2.2; rw [hy2] at this; norm_num at this⟩⟩
    let q' : modelSurface 0 0 := ⟨y', mem_modelSurface_zero.2 ⟨y'.2.1.1, fun h => by
      have := h.2.2; rw [hy2'] at this; norm_num at this⟩⟩
    have hq := TA.param_mem_exterior_of_mem_halfDomain hTA q y.2
      (show (y : Space) 2 = _ by rw [hy2]; rfl)
    have hq' := TB.param_mem_exterior_of_mem_halfDomain hTB q' y'.2
      (show (y' : Space) 2 = _ by rw [hy2']; rfl)
    obtain ⟨x, hx, exq, ejx⟩ := hA.exists_flat_bottom q hy2 hq
    obtain ⟨x', hx', exq', ejx'⟩ := hB.exists_flat_top q' hy2' hq'
    have hxx : x = x' := by
      have c := congrArg Subtype.val exq
      have c' := congrArg Subtype.val exq'
      rw [coe_faceUnder] at c c'
      have h0 : (y : Space) 0 = (y' : Space) 0 := (congrArg (fun v : Space => v 0) ey :)
      have h1 : (y : Space) 1 = (y' : Space) 1 := (congrArg (fun v : Space => v 1) ey :)
      refine Subtype.ext (eq_iff_coord.2 ⟨?_, ?_, hx.trans hx'.symm⟩)
      · exact ((congrArg (fun v : Space => v 0) c).trans h0).trans
          (congrArg (fun v : Space => v 0) c').symm
      · exact ((congrArg (fun v : Space => v 1) c).trans h1).trans
          (congrArg (fun v : Space => v 1) c').symm
    subst hxx
    rw [hmAp y q hq rfl, hmBp y' q' hq' rfl,
      show (⟨_, hq⟩ : TA.exterior) = ⟨_, ejx.symm ▸ hq⟩ from Subtype.ext ejx.symm,
      show (⟨_, hq'⟩ : TB.exterior) = ⟨_, ejx'.symm ▸ hq'⟩ from Subtype.ext ejx'.symm,
      hlamA_j _ _, hlamB_j _ _]
    exact congrArg jP ((hmeetP _ _).2 ⟨x, rfl, rfl⟩)
  have hup := h.image_upperHalf hTB
  have hlo := h.image_lowerHalf hTA
  have hupI : ∀ q ∈ cubeExterior J, 0 ≤ q 2 → upperInv q ∈ halfDomain KA JA false :=
    fun q hq hz => by
      obtain ⟨y, hy, rfl⟩ := hup.symm.subset ⟨hq, hz⟩
      rwa [upperInv_upperHalf]
  have hloI : ∀ q ∈ cubeExterior J, q 2 ≤ 0 → lowerInv q ∈ halfDomain KB JB true :=
    fun q hq hz => by
      obtain ⟨y, hy, rfl⟩ := hlo.symm.subset ⟨hq, hz⟩
      rwa [lowerInv_lowerHalf]
  let φ : cubeExterior J → TP.carrier := fun q =>
    if hz : 0 ≤ (q : Space) 2 then mA ⟨_, hupI q q.2 hz⟩
    else mB ⟨_, hloI q q.2 (not_le.1 hz).le⟩
  have hφA : ∀ (q : cubeExterior J) (y : halfDomain KA JA false),
      upperHalf y = q → φ q = mA y := fun q y ey => by
    have hz : 0 ≤ (q : Space) 2 := ey ▸ (upperHalf_mem_cube_iff.1 y.2.1.1).2
    refine (dif_pos hz).trans (congrArg mA (Subtype.ext ?_))
    show upperInv q = y
    rw [← ey, upperInv_upperHalf]
  have hφB : ∀ (q : cubeExterior J) (y : halfDomain KB JB true),
      lowerHalf y = q → φ q = mB y := fun q y ey => by
    by_cases hz : 0 ≤ (q : Space) 2
    · rw [hφA q ⟨_, hupI q q.2 hz⟩ (upperHalf_upperInv _)]
      exact hseam _ _ ((upperHalf_upperInv _).trans ey.symm)
    · refine (dif_neg hz).trans (congrArg mB (Subtype.ext ?_))
      show lowerInv q = y
      rw [← ey, lowerInv_lowerHalf]
  have hφc : Continuous φ := by
    have hz : Continuous fun q : cubeExterior J => (q : Space) 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
    have c1 : ContinuousOn φ {q | 0 ≤ (q : Space) 2} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (mA.continuous.comp ((continuous_upperInv.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          fun q : {q : cubeExterior J | 0 ≤ (q : Space) 2} => hupI q.1 q.1.2 q.2)).congr
        fun q => (hφA q.1 ⟨_, hupI q.1 q.1.2 q.2⟩ (upperHalf_upperInv _)).symm
    have c2 : ContinuousOn φ {q | (q : Space) 2 ≤ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (mB.continuous.comp ((continuous_lowerInv.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          fun q : {q : cubeExterior J | (q : Space) 2 ≤ 0} => hloI q.1 q.1.2 q.2)).congr
        fun q => (hφB q.1 ⟨_, hloI q.1 q.1.2 q.2⟩ (lowerHalf_lowerInv _)).symm
    rw [← continuousOn_univ, show (univ : Set (cubeExterior J)) =
      {q : cubeExterior J | 0 ≤ (q : Space) 2} ∪ {q : cubeExterior J | (q : Space) 2 ≤ 0} from
        (eq_univ_of_forall fun q : cubeExterior J => le_total 0 ((q : Space) 2)).symm]
    exact c1.union_of_isClosed c2 (isClosed_le continuous_const hz)
      (isClosed_le hz continuous_const)
  have hupM : ∀ y : halfDomain KA JA false, upperHalf y ∈ cubeExterior J := fun y =>
    (hup.subset (mem_image_of_mem _ y.2)).1
  have hloM : ∀ y : halfDomain KB JB true, lowerHalf y ∈ cubeExterior J := fun y =>
    (hlo.subset (mem_image_of_mem _ y.2)).1
  -- where the two halves meet
  have hUL : ∀ y x', mA y = lamB x' → ∃ y' : halfDomain KB JB true,
      upperHalf y = lowerHalf y' ∧ mA y = mB y' := fun y x' e => by
    rcases hrA y with ⟨x, hx⟩ | ⟨a, p, ha, hp, hu⟩
    · have hz : upperHalf (y : Space) 2 ≤ 0 := by
        show ((y : Space) 2 + 1) / 2 ≤ 0
        rw [hmAd y x hx.symm (hsep x x' (hx.trans e)).1]
        norm_num [faceHeight]
      refine ⟨⟨_, hloI _ (hupM y) hz⟩, (lowerHalf_lowerInv _).symm, ?_⟩
      exact hseam _ _ (lowerHalf_lowerInv _).symm
    · rcases a with a | a
      · exact absurd (e.symm.trans hu) (hlamB_off x' _ p hp)
      · exact absurd rfl ha
  have hLU : ∀ y' x, mB y' = lamA x → ∃ y : halfDomain KA JA false,
      upperHalf y = lowerHalf y' ∧ mA y = mB y' := fun y' x e => by
    rcases hrB y' with ⟨x', hx'⟩ | ⟨a, p, ha, hp, hu⟩
    · have hz : 0 ≤ lowerHalf (y' : Space) 2 := by
        show 0 ≤ ((y' : Space) 2 - 1) / 2
        rw [hmBd y' x' hx'.symm (hsep x x' (e.symm.trans hx'.symm)).2]
        norm_num [faceHeight]
      refine ⟨⟨_, hupI _ (hloM y') hz⟩, upperHalf_upperInv _, ?_⟩
      exact hseam _ _ (upperHalf_upperInv _)
    · rcases a with a | a
      · exact absurd rfl ha
      · exact absurd (e.symm.trans hu) (hlamA_off x _ p hp)
  have hcross : ∀ (y : halfDomain KA JA false) (y' : halfDomain KB JB true),
      mA y = mB y' → upperHalf (y : Space) = lowerHalf y' := fun y y' e => by
    rcases hrB y' with ⟨x', hx'⟩ | ⟨b, q, hb, hq, hub⟩
    · obtain ⟨y'', e1, e2⟩ := hUL y x' (e.trans hx'.symm)
      rw [e1, hmBi (e2.symm.trans e)]
    · rcases b with b | b
      · exact absurd rfl hb
      rcases hrA y with ⟨x, hx⟩ | ⟨a, p, ha, hp, hua⟩
      · exact absurd (hx.trans (e.trans hub)) (hlamA_off x _ q hq)
      · rcases a with a | a
        · exact absurd (congrArg Prod.fst (TP.isEmbedding_tube.injective
            (a₁ := (Sum.inl a, p)) (a₂ := (Sum.inr b, q))
            (hua.symm.trans (e.trans hub)))) Sum.inl_ne_inr
        · exact absurd rfl ha
  have hcases : ∀ q : cubeExterior J,
      (∃ y : halfDomain KA JA false, upperHalf (y : Space) = q ∧ φ q = mA y) ∨
      ∃ y : halfDomain KB JB true, lowerHalf (y : Space) = q ∧ φ q = mB y := fun q => by
    rcases le_total 0 ((q : Space) 2) with hz | hz
    · exact Or.inl ⟨⟨_, hupI q q.2 hz⟩, upperHalf_upperInv _, hφA q _ (upperHalf_upperInv _)⟩
    · exact Or.inr ⟨⟨_, hloI q q.2 hz⟩, lowerHalf_lowerInv _, hφB q _ (lowerHalf_lowerInv _)⟩
  have hφi : Function.Injective φ := fun q q' e => by
    rcases hcases q with ⟨y, ey, hy⟩ | ⟨y, ey, hy⟩ <;>
      rcases hcases q' with ⟨z, ez, hz⟩ | ⟨z, ez, hz⟩ <;> rw [hy, hz] at e <;>
      refine Subtype.ext (ey.symm.trans (Eq.trans ?_ ez))
    · rw [hmAi e]
    · exact hcross y z e
    · exact (hcross z y e.symm).symm
    · rw [hmBi e]
  -- the lenses
  let LA : Fin k → Circle × closedBall (0 : ℂ) 1 → TA.exterior := fun j p =>
    ⟨TA.tube (.inr j) (lensParam p.2 p.1), TA.tube_mem_exterior _ _ (by
      rw [norm_lensParam]; linarith [abs_nonneg (p.2 : ℂ).im])⟩
  let LB : Fin k → Circle × closedBall (0 : ℂ) 1 → TB.exterior := fun j p =>
    ⟨TB.tube (.inl j) (σ (lensTime p.2), (lensParam p.2 p.1).2), TB.tube_mem_exterior _ _ (by
      rw [norm_lensParam]; linarith [abs_nonneg (p.2 : ℂ).im])⟩
  have hLB_le : ∀ p : Circle × closedBall (0 : ℂ) 1, ‖((lensParam p.2 p.1).2 : ℂ)‖ ≤
      1 + marginHeight (σ (lensTime p.2)) := fun p => by
    rw [norm_lensParam, marginHeight_symm]; linarith [(abs_im_le_marginHeight p.2).1]
  have hLA_le : ∀ p : Circle × closedBall (0 : ℂ) 1, ‖((lensParam p.2 p.1).2 : ℂ)‖ ≤
      1 + marginHeight (lensTime p.2) := fun p => by
    rw [norm_lensParam]; linarith [(abs_im_le_marginHeight p.2).1]
  have him : ∀ p : Circle × closedBall (0 : ℂ) 1,
      ‖((lensParam p.2 p.1).2 : ℂ)‖ = 1 → (p.2 : ℂ).im = 0 := fun p hp => by
    rw [norm_lensParam] at hp
    exact abs_eq_zero.1 (by linarith)
  have hmid : ∀ j p, (p.2 : ℂ).im = 0 → lamA (LA j p) = lamB (LB j p) := fun j p hp => by
    have hside : lensParam p.2 p.1 = sideParam (lensTime p.2) p.1 := by
      refine Prod.ext rfl (Subtype.ext ?_)
      show (1 + |(p.2 : ℂ).im| / 2) • (p.1 : ℂ) = (p.1 : ℂ)
      rw [hp, abs_zero, zero_div, add_zero, one_smul]
    have ea : jA (A.bottom (handleTube k (j, lensTime p.2, p.1))) = LA j p := by
      rw [hA.bottom_tube, ← hside]
    have eb : jB (B.top (handleTube k (j, lensTime p.2, p.1))) = LB j p := by
      rw [hB.top_tube]
      show _ = TB.tube (.inl j) (σ (lensTime p.2), (lensParam p.2 p.1).2)
      rw [hside]
      rfl
    rw [show LA j p = ⟨_, ea.symm ▸ (LA j p).2⟩ from Subtype.ext ea.symm,
      show LB j p = ⟨_, eb.symm ▸ (LB j p).2⟩ from Subtype.ext eb.symm, hlamA_j _ _, hlamB_j _ _]
    exact congrArg jP ((hmeetP _ _).2 ⟨_, rfl, rfl⟩)
  have hLAc : ∀ j, Continuous (LA j) := fun j => Continuous.subtype_mk
    ((TA.tube (.inr j)).continuous.comp continuous_lensParam) _
  have hLBc : ∀ j, Continuous (LB j) := fun j => Continuous.subtype_mk
    ((TB.tube (.inl j)).continuous.comp ((unitInterval.continuous_symm.comp
      (continuous_lensTime.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_lensParam))) _
  let lens : Fin k → C(Circle × closedBall (0 : ℂ) 1, TP.carrier) := fun j =>
    ⟨fun p => if 0 ≤ (p.2 : ℂ).im then lamA (LA j p) else lamB (LB j p),
      continuous_if_le continuous_const
        (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))
        (lamA.continuous.comp (hLAc j)).continuousOn (lamB.continuous.comp (hLBc j)).continuousOn
        fun p hp => hmid j p hp.symm⟩
  have hlensA : ∀ j p, 0 ≤ (p.2 : ℂ).im → lens j p = lamA (LA j p) := fun j p hp => if_pos hp
  have hlensB : ∀ j p, (p.2 : ℂ).im ≤ 0 → lens j p = lamB (LB j p) := fun j p hp => by
    rcases hp.lt_or_eq with hp | hp
    · exact if_neg (not_le.2 hp)
    · rw [hlensA j p hp.ge, hmid j p hp]
  have hLAi : ∀ j j' p p', 0 ≤ (p.2 : ℂ).im → 0 ≤ (p'.2 : ℂ).im →
      lamA (LA j p) = lamA (LA j' p') → j = j' ∧ p = p' := fun j j' p p' hp hp' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (TA.isEmbedding_tube.injective
      (a₁ := (Sum.inr j, lensParam p.2 p.1)) (a₂ := (Sum.inr j', lensParam p'.2 p'.1))
      (congrArg Subtype.val (hlamA e) :))
    obtain ⟨hre, hi, hζ⟩ := lensParam_eq e2
    rw [abs_of_nonneg hp, abs_of_nonneg hp'] at hi
    exact ⟨Sum.inr.inj e1, Prod.ext hζ (Subtype.ext (Complex.ext hre hi))⟩
  have hLBi : ∀ j j' p p', (p.2 : ℂ).im ≤ 0 → (p'.2 : ℂ).im ≤ 0 →
      lamB (LB j p) = lamB (LB j' p') → j = j' ∧ p = p' := fun j j' p p' hp hp' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (TB.isEmbedding_tube.injective
      (a₁ := (Sum.inl j, (σ (lensTime p.2), (lensParam p.2 p.1).2)))
      (a₂ := (Sum.inl j', (σ (lensTime p'.2), (lensParam p'.2 p'.1).2)))
      (congrArg Subtype.val (hlamB e) :))
    obtain ⟨et, ew⟩ := Prod.mk.inj e2
    obtain ⟨hre, hi, hζ⟩ := lensParam_eq (z := p.2) (z' := p'.2) (ζ := p.1) (ζ' := p'.1)
      (Prod.ext (unitInterval.symmHomeomorph.injective et) ew)
    rw [abs_of_nonpos hp, abs_of_nonpos hp', neg_inj] at hi
    exact ⟨Sum.inl.inj e1, Prod.ext hζ (Subtype.ext (Complex.ext hre hi))⟩
  have hLmix : ∀ j j' p p', lamA (LA j p) = lamB (LB j' p') → (p.2 : ℂ).im = 0 :=
    fun j j' p p' e => him p (TA.norm_eq_one_of_mem_dugFace (hsep _ _ e).1 (hLA_le p))
  -- the glued solid tori
  let ν : Fin n → C(Circle × closedBall (0 : ℂ) 1, TP.carrier) := fun i =>
    Sum.elim lens (Sum.elim μA μB) (e.symm i)
  have hν : ∀ s, ν (e s) = Sum.elim lens (Sum.elim μA μB) s := fun s => by simp [ν]
  have hA_B : ∀ i i' p p', μA i p ≠ μB i' p' := fun i i' p p' eq => by
    obtain ⟨x, hx⟩ := hμAr i p
    obtain ⟨x', hx'⟩ := hμBr i' p'
    exact hμAd i p x (hsep x x' (hx.trans (eq.trans hx'.symm))).1 hx.symm
  have hA_L : ∀ i j p p', μA i p ≠ lens j p' := fun i j p p' eq => by
    rcases le_total 0 (p'.2 : ℂ).im with him' | him'
    · rw [hlensA j p' him'] at eq
      exact (hxA (.inr j) (lensParam p'.2 p'.1) (LA j p') rfl rfl).2 i p eq
    · rw [hlensB j p' him'] at eq
      obtain ⟨x, hx⟩ := hμAr i p
      exact hμAd i p x (hsep x _ (hx.trans eq)).1 hx.symm
  have hB_L : ∀ i j p p', μB i p ≠ lens j p' := fun i j p p' eq => by
    rcases le_total (p'.2 : ℂ).im 0 with him' | him'
    · rw [hlensB j p' him'] at eq
      exact (hxB (.inl j) (σ (lensTime p'.2), (lensParam p'.2 p'.1).2) (LB j p') rfl rfl).2 i p eq
    · rw [hlensA j p' him'] at eq
      obtain ⟨x, hx⟩ := hμBr i p
      exact hμBd i p x (hsep _ x (eq.symm.trans hx.symm)).2 hx.symm
  have hνi : Function.Injective
      (fun p : Fin n × (Circle × closedBall (0 : ℂ) 1) => ν p.1 p.2) := by
    rintro ⟨i, p⟩ ⟨i', p'⟩ eq
    obtain ⟨s, rfl⟩ := e.surjective i
    obtain ⟨s', rfl⟩ := e.surjective i'
    simp only [hν] at eq
    rcases s with j | i | i <;> rcases s' with j' | i' | i' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at eq
    · suffices key : j = j' ∧ p = p' by rw [key.1, key.2]
      rcases le_total 0 (p.2 : ℂ).im with hp | hp <;>
        rcases le_total 0 (p'.2 : ℂ).im with hp' | hp'
      · exact hLAi j j' p p' hp hp' (by rw [← hlensA j p hp, ← hlensA j' p' hp', eq])
      · have e' : lamA (LA j p) = lamB (LB j' p') := by
          rw [← hlensA j p hp, ← hlensB j' p' hp', eq]
        have h0 := hLmix j j' p p' e'
        exact hLBi j j' p p' h0.le hp' (by rw [← hlensB j p h0.le, ← hlensB j' p' hp', eq])
      · have e' : lamA (LA j' p') = lamB (LB j p) := by
          rw [← hlensA j' p' hp', ← hlensB j p hp, eq]
        have h0 := hLmix j' j p' p e'
        exact hLBi j j' p p' hp h0.le (by rw [← hlensB j p hp, ← hlensB j' p' h0.le, eq])
      · exact hLBi j j' p p' hp hp' (by rw [← hlensB j p hp, ← hlensB j' p' hp', eq])
    · exact absurd eq.symm (hA_L i' j p' p)
    · exact absurd eq.symm (hB_L i' j p' p)
    · exact absurd eq (hA_L i j' p p')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hμAi (a₁ := (i, p)) (a₂ := (i', p')) eq); rfl
    · exact absurd eq (hA_B i i' p p')
    · exact absurd eq (hB_L i j' p p')
    · exact absurd eq.symm (hA_B i' i p' p)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hμBi (a₁ := (i, p)) (a₂ := (i', p')) eq); rfl
  -- the meeting of the cube and the tori
  have hstrictA : ∀ j p y, ‖(p.2 : ℂ)‖ < 1 → mA y ≠ lamA (LA j p) := fun j p y hlt =>
    (hxA (.inr j) (lensParam p.2 p.1) (LA j p) rfl rfl).1 (by
      show _ < 1 + marginHeight (lensTime p.2)
      rw [norm_lensParam]; linarith [(abs_im_le_marginHeight p.2).2 hlt]) y
  have hstrictB : ∀ j p y, ‖(p.2 : ℂ)‖ < 1 → mB y ≠ lamB (LB j p) := fun j p y hlt =>
    (hxB (.inl j) (σ (lensTime p.2), (lensParam p.2 p.1).2) (LB j p) rfl rfl).1 (by
      show _ < 1 + marginHeight (σ (lensTime p.2))
      rw [norm_lensParam, marginHeight_symm]; linarith [(abs_im_le_marginHeight p.2).2 hlt]) y
  have hmA_ν : ∀ (y : halfDomain KA JA false) s p,
      mA y = Sum.elim lens (Sum.elim μA μB) s p → ‖(p.2 : ℂ)‖ = 1 := by
    intro y s p eq
    rcases s with j | i | i
    · simp only [Sum.elim_inl] at eq
      refine le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 fun hlt => ?_)
      rcases le_total 0 (p.2 : ℂ).im with hp | hp
      · exact hstrictA j p y hlt (eq.trans (hlensA j p hp))
      · obtain ⟨y', -, e'⟩ := hUL y _ (eq.trans (hlensB j p hp))
        exact hstrictB j p y' hlt (e'.symm.trans (eq.trans (hlensB j p hp)))
    · exact (hmμA y i p eq).1
    · obtain ⟨x', hx'⟩ := hμBr i p
      obtain ⟨y', -, e'⟩ := hUL y x' (eq.trans hx'.symm)
      exact (hmμB y' i p (e'.symm.trans eq)).1
  have hmB_ν : ∀ (y' : halfDomain KB JB true) s p,
      mB y' = Sum.elim lens (Sum.elim μA μB) s p → ‖(p.2 : ℂ)‖ = 1 := by
    intro y' s p eq
    rcases s with j | i | i
    · simp only [Sum.elim_inl] at eq
      refine le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 fun hlt => ?_)
      rcases le_total (p.2 : ℂ).im 0 with hp | hp
      · exact hstrictB j p y' hlt (eq.trans (hlensB j p hp))
      · obtain ⟨y, -, e'⟩ := hLU y' _ (eq.trans (hlensA j p hp))
        exact hstrictA j p y hlt (e'.trans (eq.trans (hlensA j p hp)))
    · obtain ⟨x, hx⟩ := hμAr i p
      obtain ⟨y, -, e'⟩ := hLU y' x (eq.trans hx.symm)
      exact (hmμA y i p (e'.trans eq)).1
    · exact (hmμB y' i p eq).1
  have hφν : ∀ q i p, φ q = ν i p → ‖(p.2 : ℂ)‖ = 1 := by
    intro q i p eq
    obtain ⟨s, rfl⟩ := e.surjective i
    rw [hν] at eq
    rcases hcases q with ⟨y, -, hy⟩ | ⟨y', -, hy⟩ <;> rw [hy] at eq
    · exact hmA_ν y s p eq
    · exact hmB_ν y' s p eq
  -- everything is covered
  have hcov : ∀ z, z ∈ range φ ∨ ∃ i p, ν i p = z := by
    intro z
    have hin : ∀ w : P.carrier, jP w ∈ range φ ∨ ∃ i p, ν i p = jP w := by
      intro w
      rcases hcovP.symm.subset (mem_univ w) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : jA a ∈ TA.exterior := hA.range_eq.subset (mem_range_self a)
        rw [show jP (iA a) = lamA ⟨jA a, ha⟩ from (hlamA_j a ha).symm]
        rcases hcA ⟨jA a, ha⟩ with ⟨y, hy⟩ | ⟨i, p, hp⟩ | ⟨c, p, hc, hp, hx⟩
        · exact Or.inl ⟨⟨_, hupM y⟩, (hφA _ y rfl).trans hy⟩
        · exact Or.inr ⟨e (.inr (.inl i)), p, by rw [hν]; exact hp⟩
        · rcases c with c | j
          · cases hc
          have h1 : 1 ≤ ‖(p.2 : ℂ)‖ := (TA.tube_mem_exterior_iff _ p).1 (by
            rw [← hx]; exact ha)
          obtain ⟨u, ζ, hu, hup'⟩ := exists_lensParam_eq h1 hp.le true
          refine Or.inr ⟨e (.inl j), (ζ, u), ?_⟩
          rw [hν, Sum.elim_inl, hlensA j _ (by simpa using hup')]
          exact congrArg lamA (Subtype.ext ((congrArg (TA.tube (.inr j)) hu).trans hx.symm))
      · have hb : jB b ∈ TB.exterior := hB.range_eq.subset (mem_range_self b)
        rw [show jP (iB b) = lamB ⟨jB b, hb⟩ from (hlamB_j b hb).symm]
        rcases hcB ⟨jB b, hb⟩ with ⟨y, hy⟩ | ⟨i, p, hp⟩ | ⟨c, p, hc, hp, hx⟩
        · exact Or.inl ⟨⟨_, hloM y⟩, (hφB _ y rfl).trans hy⟩
        · exact Or.inr ⟨e (.inr (.inr i)), p, by rw [hν]; exact hp⟩
        · rcases c with j | c
          swap
          · cases hc
          have h1 : 1 ≤ ‖(p.2 : ℂ)‖ := (TB.tube_mem_exterior_iff _ p).1 (by
            rw [← hx]; exact hb)
          obtain ⟨u, ζ, hu, hup'⟩ := exists_lensParam_eq (p := (σ p.1, p.2)) h1
            (by rw [marginHeight_symm]; exact hp.le) false
          refine Or.inr ⟨e (.inl j), (ζ, u), ?_⟩
          rw [hν, Sum.elim_inl, hlensB j _ (by simpa using hup')]
          refine congrArg lamB (Subtype.ext ?_)
          show TB.tube (.inl j) (σ (lensTime u), (lensParam u ζ).2) = jB b
          rw [show lensTime u = σ p.1 from (congrArg Prod.fst hu :),
            show (lensParam u ζ).2 = p.2 from (congrArg Prod.snd hu :), unitInterval.symm_symm]
          exact hx.symm
    by_cases hz : z ∈ TP.exterior
    · obtain ⟨w, rfl⟩ := hjP.range_eq.symm.subset hz
      exact hin w
    · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hz)
      rcases a with a | a
      · let y : halfDomain KA JA false :=
          ⟨_, hTA.mem_halfDomain (.inl a) p (Or.inl Bool.noConfusion)⟩
        exact Or.inl ⟨⟨_, hupM y⟩, (hφA _ y rfl).trans
          (hmAu y (.inl a) p Bool.noConfusion (le_of_lt hp) rfl)⟩
      · let y : halfDomain KB JB true :=
          ⟨_, hTB.mem_halfDomain (.inr a) p (Or.inl Bool.noConfusion)⟩
        exact Or.inl ⟨⟨_, hloM y⟩, (hφB _ y rfl).trans
          (hmBu y (.inr a) p Bool.noConfusion (le_of_lt hp) rfl)⟩
  -- the boundary
  have hparam : ∀ (q : cubeExterior J) (q' : modelSurface 0 0), (q : Space) = q' →
      φ q = TP.param q' := by
    intro q q' eq
    obtain ⟨hcube, hnot⟩ := mem_modelSurface_zero.1 q'.2
    rcases le_total 0 ((q : Space) 2) with hz | hz
    · let y : halfDomain KA JA false := ⟨_, hupI q q.2 hz⟩
      rw [hφA q y (upperHalf_upperInv _)]
      let r : modelSurface 0 0 := ⟨upperInv q, mem_modelSurface_zero.2 ⟨y.2.1.1, fun hh => by
        refine hnot ?_
        rw [← eq]
        exact ⟨hh.1, hh.2.1, abs_lt.2 ⟨by linarith,
          by linarith [(abs_lt.1 (show |2 * (q : Space) 2 - 1| < 1 from hh.2.2)).2]⟩⟩⟩⟩
      by_cases hr : TA.param r ∈ TA.exterior
      · rw [hmAp y r hr rfl]
        by_cases hside : max |(q : Space) 0| |(q : Space) 1| = 1
        · let p : sideFaces := ⟨q, hside, q.2.1.2.2⟩
          let p' : sideFaces := ⟨upperInv q, hside, y.2.1.1.2.2⟩
          have e1 : jA (A.side p') = TA.param r := hA.side_eq p'
          rw [show (⟨_, hr⟩ : TA.exterior) = ⟨_, e1.symm ▸ hr⟩ from Subtype.ext e1.symm,
            hlamA_j _ _]
          show jP (iA (A.side p')) = _
          rw [← hPup p p' rfl rfl rfl, hjP.side_eq]
          exact congrArg TP.param (Subtype.ext eq)
        · have h2 : (q : Space) 2 = 1 := by
            by_contra hne
            refine hnot ?_
            rw [← eq]
            have hlt := lt_of_le_of_ne (max_le q.2.1.1 q.2.1.2.1) hside
            exact ⟨(max_lt_iff.1 hlt).1, (max_lt_iff.1 hlt).2, abs_lt.2
              ⟨by linarith, lt_of_le_of_ne (abs_le.1 q.2.1.2.2).2 hne⟩⟩
          obtain ⟨x, hx, exr, ejx⟩ := hA.exists_flat_top r
            (show 2 * (q : Space) 2 - 1 = 1 by rw [h2]; norm_num) hr
          rw [show (⟨_, hr⟩ : TA.exterior) = ⟨_, ejx.symm ▸ hr⟩ from Subtype.ext ejx.symm,
            hlamA_j _ _]
          show jP (iA (A.top x)) = _
          rw [← hPtop, hjP.top_flat x hx]
          refine congrArg TP.param (Subtype.ext ?_)
          have c : (faceUnder true x : Space) = upperInv q := congrArg Subtype.val exr
          rw [coe_faceUnder] at c ⊢
          rw [c, ← eq]
          refine upperHalf_injective ?_
          rw [upperHalf_upperInv, upperHalf_eq_self h2]
      · obtain ⟨a, b, w, hw, er⟩ := TA.exists_endPoint_of_notMem hr
        have ey : (y : Space) = (endPoint a b (w : ℂ) : Space) := congrArg Subtype.val er
        rcases a with a | a
        · have hy2 : (y : Space) 2 = 1 := by
            rw [ey, endPoint, facePoint_apply_two]; rfl
          have hK : (y : Space) = KA (.inl a) (((if b then 1 else 0 : I) : ℝ), (w : ℂ)) := by
            obtain ⟨h0, h1⟩ := hTA.2.2.1 (.inl a) (w : ℂ) (mem_closedBall_zero_iff.1 w.2)
            cases b
            · exact ey.trans h0.symm
            · exact ey.trans h1.symm
          rw [hmAu y (.inl a) (if b then 1 else 0, w) Bool.noConfusion hw.le hK]
          show TP.tube (.inl a) (if b then 1 else 0, w) = _
          rw [TP.tube_end]
          refine congrArg TP.param (Subtype.ext ?_)
          rw [← eq, ← upperHalf_upperInv (q : Space), show upperInv (q : Space) = y from rfl,
            upperHalf_eq_self hy2, ey]
          rfl
        · refine absurd ?_ (y.2.2 (.inr a) rfl)
          obtain ⟨h0, h1⟩ := hTA.2.2.1 (.inr a) (w : ℂ) (mem_closedBall_zero_iff.1 w.2)
          rw [ey]
          cases b
          · exact ⟨(0, (w : ℂ)), ⟨⟨le_rfl, zero_le_one⟩, hw⟩, h0⟩
          · exact ⟨(1, (w : ℂ)), ⟨⟨zero_le_one, le_rfl⟩, hw⟩, h1⟩
    · let y : halfDomain KB JB true := ⟨_, hloI q q.2 hz⟩
      rw [hφB q y (lowerHalf_lowerInv _)]
      let r : modelSurface 0 0 := ⟨lowerInv q, mem_modelSurface_zero.2 ⟨y.2.1.1, fun hh => by
        refine hnot ?_
        rw [← eq]
        exact ⟨hh.1, hh.2.1, abs_lt.2 ⟨by
          linarith [(abs_lt.1 (show |2 * (q : Space) 2 + 1| < 1 from hh.2.2)).1], by linarith⟩⟩⟩⟩
      by_cases hr : TB.param r ∈ TB.exterior
      · rw [hmBp y r hr rfl]
        by_cases hside : max |(q : Space) 0| |(q : Space) 1| = 1
        · let p : sideFaces := ⟨q, hside, q.2.1.2.2⟩
          let p' : sideFaces := ⟨lowerInv q, hside, y.2.1.1.2.2⟩
          have e1 : jB (B.side p') = TB.param r := hB.side_eq p'
          rw [show (⟨_, hr⟩ : TB.exterior) = ⟨_, e1.symm ▸ hr⟩ from Subtype.ext e1.symm,
            hlamB_j _ _]
          show jP (iB (B.side p')) = _
          rw [← hPlo p p' rfl rfl rfl, hjP.side_eq]
          exact congrArg TP.param (Subtype.ext eq)
        · have h2 : (q : Space) 2 = -1 := by
            by_contra hne
            refine hnot ?_
            rw [← eq]
            have hlt := lt_of_le_of_ne (max_le q.2.1.1 q.2.1.2.1) hside
            exact ⟨(max_lt_iff.1 hlt).1, (max_lt_iff.1 hlt).2, abs_lt.2
              ⟨lt_of_le_of_ne (abs_le.1 q.2.1.2.2).1 (Ne.symm hne), by linarith⟩⟩
          obtain ⟨x, hx, exr, ejx⟩ := hB.exists_flat_bottom r
            (show 2 * (q : Space) 2 + 1 = -1 by rw [h2]; norm_num) hr
          rw [show (⟨_, hr⟩ : TB.exterior) = ⟨_, ejx.symm ▸ hr⟩ from Subtype.ext ejx.symm,
            hlamB_j _ _]
          show jP (iB (B.bottom x)) = _
          rw [← hPbot, hjP.bottom_flat x hx]
          refine congrArg TP.param (Subtype.ext ?_)
          have c : (faceUnder false x : Space) = lowerInv q := congrArg Subtype.val exr
          rw [coe_faceUnder] at c ⊢
          rw [c, ← eq]
          refine lowerHalf_injective ?_
          rw [lowerHalf_lowerInv, lowerHalf_eq_self h2]
      · obtain ⟨a, b, w, hw, er⟩ := TB.exists_endPoint_of_notMem hr
        have ey : (y : Space) = (endPoint a b (w : ℂ) : Space) := congrArg Subtype.val er
        rcases a with a | a
        · refine absurd ?_ (y.2.2 (.inl a) rfl)
          obtain ⟨h0, h1⟩ := hTB.2.2.1 (.inl a) (w : ℂ) (mem_closedBall_zero_iff.1 w.2)
          rw [ey]
          cases b
          · exact ⟨(0, (w : ℂ)), ⟨⟨le_rfl, zero_le_one⟩, hw⟩, h0⟩
          · exact ⟨(1, (w : ℂ)), ⟨⟨zero_le_one, le_rfl⟩, hw⟩, h1⟩
        · have hy2 : (y : Space) 2 = -1 := by
            rw [ey, endPoint, facePoint_apply_two]; rfl
          have hK : (y : Space) = KB (.inr a) (((if b then 1 else 0 : I) : ℝ), (w : ℂ)) := by
            obtain ⟨h0, h1⟩ := hTB.2.2.1 (.inr a) (w : ℂ) (mem_closedBall_zero_iff.1 w.2)
            cases b
            · exact ey.trans h0.symm
            · exact ey.trans h1.symm
          rw [hmBu y (.inr a) (if b then 1 else 0, w) Bool.noConfusion hw.le hK]
          show TP.tube (.inr a) (if b then 1 else 0, w) = _
          rw [TP.tube_end]
          refine congrArg TP.param (Subtype.ext ?_)
          rw [← eq, ← lowerHalf_lowerInv (q : Space), show lowerInv (q : Space) = y from rfl,
            lowerHalf_eq_self hy2, ey]
          rfl
  -- the cylinders
  let yA : Fin g → TubeDomain → halfDomain KA JA false := fun a p =>
    ⟨_, hTA.mem_halfDomain (.inl a) p (Or.inl Bool.noConfusion)⟩
  let yB : Fin f → TubeDomain → halfDomain KB JB true := fun a p =>
    ⟨_, hTB.mem_halfDomain (.inr a) p (Or.inl Bool.noConfusion)⟩
  have hpc : Continuous fun p : TubeDomain => ((p.1 : ℝ), (p.2 : ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  let τ : ArcIndex g f → C(TubeDomain, TP.carrier) := Sum.elim
    (fun a => mA.comp ⟨yA a, ((hTA.1 (.inl a)).1.continuous.comp hpc).subtype_mk _⟩)
    fun a => mB.comp ⟨yB a, ((hTB.1 (.inr a)).1.continuous.comp hpc).subtype_mk _⟩
  have hK : ∀ a (p : TubeDomain), ∃ hm : K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ cubeExterior J,
      φ ⟨_, hm⟩ = τ a p := by
    rintro (a | a) p
    · have ek := h.upper_arc a _ _ p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
      exact ⟨ek ▸ hupM (yA a p), hφA _ (yA a p) ek.symm⟩
    · have ek := h.lower_arc a _ _ p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
      exact ⟨ek ▸ hloM (yB a p), hφB _ (yB a p) ek.symm⟩
  have hτ1 : ∀ a p, ‖(p.2 : ℂ)‖ ≤ 1 → τ a p = TP.tube a p := by
    rintro (a | a) p hp
    · exact hmAu (yA a p) (.inl a) p Bool.noConfusion hp rfl
    · exact hmBu (yB a p) (.inr a) p Bool.noConfusion hp rfl
  have hτend : ∀ a (b : Bool) (w : closedBall (0 : ℂ) 2),
      τ a (if b then 1 else 0, w) = TP.param (endPoint a b w) := by
    intro a b w
    obtain ⟨hm, hmK⟩ := hK a (if b then 1 else 0, w)
    rw [← hmK]
    refine hparam _ _ ?_
    rcases a with a | a
    · obtain ⟨h0, h1⟩ := hTA.2.2.1 (.inl a) (w : ℂ) (mem_closedBall_zero_iff.1 w.2)
      show K (.inl a) _ = _
      rw [h.upper_arc a _ _ (if b then (1 : I) else 0).2 (mem_closedBall_zero_iff.1 w.2)]
      cases b
      · exact (congrArg upperHalf h0).trans
          (upperHalf_eq_self (by rw [endPoint, facePoint_apply_two]; rfl))
      · exact (congrArg upperHalf h1).trans
          (upperHalf_eq_self (by rw [endPoint, facePoint_apply_two]; rfl))
    · obtain ⟨h0, h1⟩ := hTB.2.2.1 (.inr a) (w : ℂ) (mem_closedBall_zero_iff.1 w.2)
      show K (.inr a) _ = _
      rw [h.lower_arc a _ _ (if b then (1 : I) else 0).2 (mem_closedBall_zero_iff.1 w.2)]
      cases b
      · exact (congrArg lowerHalf h0).trans
          (lowerHalf_eq_self (by rw [endPoint, facePoint_apply_two]; rfl))
      · exact (congrArg lowerHalf h1).trans
          (lowerHalf_eq_self (by rw [endPoint, facePoint_apply_two]; rfl))
  have hopen : ∀ a (p : TubeDomain), p.1 ≠ 0 → p.1 ≠ 1 → K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ openCube := by
    intro a p h0 h1
    have ht : (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne p.1.2.1 fun e => h0 (Subtype.ext e.symm),
        lt_of_le_of_ne p.1.2.2 fun e => h1 (Subtype.ext e)⟩
    have hw := mem_closedBall_zero_iff.1 p.2.2
    rcases a with a | a
    · obtain ⟨c0, c1, c2⟩ := hTA.2.2.2.1 (.inl a) _ ht _ hw
      rw [abs_lt] at c2
      rw [h.upper_arc a _ _ p.1.2 hw]
      refine ⟨c0, c1, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
        show _ <;> simp only [upperHalf, Matrix.cons_val] <;> linarith
    · obtain ⟨c0, c1, c2⟩ := hTB.2.2.2.1 (.inr a) _ ht _ hw
      rw [abs_lt] at c2
      rw [h.lower_arc a _ _ p.1.2 hw]
      refine ⟨c0, c1, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
        show _ <;> simp only [lowerHalf, Matrix.cons_val] <;> linarith
  have hτi : Function.Injective fun p : ArcIndex g f × TubeDomain => τ p.1 p.2 := by
    have inj : ∀ {g' f' l' : ℕ} {S : FramedTangleB (g' + f') l'}
        {K' : ArcIndex g' f' → ℝ × ℂ → Space} {J' : Fin l' → ℝ × ℂ → Space},
        AreTubesOf S K' J' → ∀ a a' (p p' : TubeDomain),
        K' a ((p.1 : ℝ), (p.2 : ℂ)) = K' a' ((p'.1 : ℝ), (p'.2 : ℂ)) → a = a' ∧ p = p' :=
      fun hT a a' p p' e => by
        have e' := hT.2.2.2.2.2.1 (x₁ := (a, (p.1 : ℝ), (p.2 : ℂ)))
          (x₂ := (a', (p'.1 : ℝ), (p'.2 : ℂ)))
          ⟨p.1.2, mem_closedBall_zero_iff.1 p.2.2⟩ ⟨p'.1.2, mem_closedBall_zero_iff.1 p'.2.2⟩ e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e'
        obtain ⟨e3, e4⟩ := Prod.mk.inj e2
        exact ⟨e1, Prod.ext (Subtype.ext e3) (Subtype.ext e4)⟩
    have mixed : ∀ a b p p', mA (yA a p) ≠ mB (yB b p') := fun a b p p' e => by
      have h2 : (((yA a p : Space)) 2 + 1) / 2 = ((yB b p' : Space) 2 - 1) / 2 :=
        congrArg (fun v : Space => v 2) (hcross _ _ e)
      have hb := abs_le.1 (yB b p').2.1.1.2.2
      have ha : -1 < (yA a p : Space) 2 := by
        rcases eq_or_ne p.1 0 with h0 | h0
        · show -1 < KA (.inl a) ((p.1 : ℝ), (p.2 : ℂ)) 2
          rw [h0, Icc.coe_zero, (hTA.2.2.1 _ _ (mem_closedBall_zero_iff.1 p.2.2)).1, endPoint,
            facePoint_apply_two]
          norm_num [faceHeight, ArcIndex.isTop]
        rcases eq_or_ne p.1 1 with h1 | h1
        · show -1 < KA (.inl a) ((p.1 : ℝ), (p.2 : ℂ)) 2
          rw [h1, Icc.coe_one, (hTA.2.2.1 _ _ (mem_closedBall_zero_iff.1 p.2.2)).2, endPoint,
            facePoint_apply_two]
          norm_num [faceHeight, ArcIndex.isTop]
        exact (abs_lt.1 (hTA.2.2.2.1 (.inl a) _ ⟨lt_of_le_of_ne p.1.2.1
          fun e => h0 (Subtype.ext e.symm), lt_of_le_of_ne p.1.2.2
            fun e => h1 (Subtype.ext e)⟩ _ (mem_closedBall_zero_iff.1 p.2.2)).2.2).1
      linarith
    rintro ⟨a | a, p⟩ ⟨b | b, p'⟩ e
    · obtain ⟨e1, rfl⟩ := inj hTA _ _ p p' (congrArg Subtype.val (hmAi e) :)
      rw [Sum.inl.inj e1]
    · exact absurd e (mixed a b p p')
    · exact absurd e.symm (mixed b a p' p)
    · obtain ⟨e1, rfl⟩ := inj hTB _ _ p p' (congrArg Subtype.val (hmBi e) :)
      rw [Sum.inr.inj e1]
  let TQ : BottomTopTangle g f :=
    { TP with
      tube := τ
      isEmbedding_tube := ((continuous_prod_of_discrete_left.2 fun a =>
        (τ a).continuous).isClosedEmbedding hτi).isEmbedding
      tube_zero := fun a w => hτend a false w
      tube_one := fun a w => hτend a true w
      tube_notMem := fun a t w h0 h1 hb => by
        obtain ⟨q', hq'⟩ := TP.range_param.symm.subset hb
        obtain ⟨hm, hmK⟩ := hK a (t, w)
        have hqJ : (q' : Space) ∈ cubeExterior J :=
          ⟨(mem_modelSurface_zero.1 q'.2).1, fun hc => by
            obtain ⟨i, ⟨s, v⟩, hv, ev⟩ := mem_iUnion.1 hc
            exact (mem_modelSurface_zero.1 q'.2).2
              (ev ▸ h.mem_openCube hTA hTB i s ((show ‖v‖ < 1 from hv).le.trans one_le_two))⟩
        have e1 := hφi ((hmK.trans hq'.symm).trans (hparam ⟨_, hqJ⟩ q' rfl).symm)
        have e2 : K a ((t : ℝ), (w : ℂ)) = (q' : Space) := congrArg Subtype.val e1
        exact (mem_modelSurface_zero.1 q'.2).2 (e2 ▸ hopen a (t, w) h0 h1) }
  have hext : TQ.exterior = TP.exterior := by
    show (⋃ a, τ a '' _)ᶜ = (⋃ a, TP.tube a '' _)ᶜ
    exact congrArg _ (iUnion_congr fun a => image_congr fun p hp => hτ1 a p (le_of_lt hp))
  refine ⟨TQ, jP, ⟨hjP.isEmbedding, hjP.range_eq.trans hext.symm, hjP.side_eq, hjP.top_flat,
    fun j t ζ => (hjP.top_tube j t ζ).trans (hτ1 _ _ (Circle.norm_coe ζ).le).symm,
    hjP.bottom_flat,
    fun j t ζ => (hjP.bottom_tube j t ζ).trans (hτ1 _ _ (Circle.norm_coe ζ).le).symm⟩,
    ⟨φ, hφc⟩, ν, hφi, hνi, ?_, hφν, hparam, ?_, ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases hcov z with hz | ⟨i, p, hp⟩
    · exact Or.inl hz
    · exact Or.inr (mem_iUnion.2 ⟨i, p, hp⟩)
  · intro q a p eq
    obtain ⟨hm, hmK⟩ := hK a p
    rw [show q = ⟨_, hm⟩ from Subtype.ext eq]
    exact hmK
  · intro q i t θ eq
    obtain ⟨s, rfl⟩ := e.surjective i
    have h2 : ‖(Circle.exp θ : ℂ)‖ ≤ 2 := (Circle.norm_coe _).trans_le one_le_two
    rw [← h.apply_fract _ t h2] at eq
    have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * Int.fract t) :=
      Circle.exp_eq_exp.2 ⟨⌊t⌋, by rw [Int.fract]; ring⟩
    simp only [hexp]
    rw [hν]
    set u : ℝ := Int.fract t
    have hu0 : 0 ≤ u := Int.fract_nonneg t
    have hu1 : u < 1 := Int.fract_lt_one t
    show φ q = _
    rcases s with j | i | i
    · simp only [Sum.elim_inl]
      let z : closedBall (0 : ℂ) 1 :=
        ⟨Circle.exp (2 * Real.pi * u), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩
      have hre : (z : ℂ).re = Real.cos (2 * Real.pi * u) := Complex.exp_ofReal_mul_I_re _
      have hsin : (z : ℂ).im = Real.sin (2 * Real.pi * u) := Complex.exp_ofReal_mul_I_im _
      rcases le_total u (1 / 2) with hu | hu
      · rw [h.upper_seam j u _ ⟨hu0, hu⟩ h2] at eq
        have ht : (2 * u) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        let p : TubeDomain := sideParam ⟨2 * u, ht⟩ (Circle.exp θ)
        let y : halfDomain KA JA false :=
          ⟨_, hTA.mem_halfDomain (.inr j) p (Or.inr (Circle.norm_coe _).ge)⟩
        have hp : TA.tube (.inr j) (pushParam p) ∈ TA.exterior := TA.tube_mem_exterior _ _
          ((le_add_of_nonneg_right (marginHeight_nonneg _)).trans
            (one_le_norm_pushParam (Circle.norm_coe _).ge))
        rw [hφA q y eq.symm, hmAs y (.inr j) p hp rfl rfl]
        have hφ' : 2 * Real.pi * u ∈ Icc 0 Real.pi :=
          ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        have him0 : 0 ≤ (z : ℂ).im := by
          rw [hsin]; exact Real.sin_nonneg_of_nonneg_of_le_pi hφ'.1 hφ'.2
        rw [hlensA j _ him0]
        refine congrArg lamA (Subtype.ext (congrArg (TA.tube (.inr j)) ?_))
        have hdiv : 2 * Real.pi * u / Real.pi = 2 * u := by field_simp
        rw [lensParam_exp (z := z) (Circle.exp θ) hφ' ⟨hre, by rw [abs_of_nonneg him0, hsin]⟩
          (hdiv ▸ ht)]
        simp only [hdiv]
        rfl
      · rw [h.lower_seam j u _ ⟨hu, hu1.le⟩ h2] at eq
        have ht : (2 * u - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        let p : TubeDomain := sideParam ⟨2 * u - 1, ht⟩ (Circle.exp θ)
        let y : halfDomain KB JB true :=
          ⟨_, hTB.mem_halfDomain (.inl j) p (Or.inr (Circle.norm_coe _).ge)⟩
        have hp : TB.tube (.inl j) (pushParam p) ∈ TB.exterior := TB.tube_mem_exterior _ _
          ((le_add_of_nonneg_right (marginHeight_nonneg _)).trans
            (one_le_norm_pushParam (Circle.norm_coe _).ge))
        rw [hφB q y eq.symm, hmBs y (.inl j) p hp rfl rfl]
        set φ' := 2 * Real.pi - 2 * Real.pi * u with hφd
        have hφ' : φ' ∈ Icc 0 Real.pi :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hc : Real.cos (2 * Real.pi * u) = Real.cos φ' := (Real.cos_two_pi_sub _).symm
        have hs : Real.sin (2 * Real.pi * u) = -Real.sin φ' := by
          rw [hφd, Real.sin_two_pi_sub, neg_neg]
        have hs0 : 0 ≤ Real.sin φ' := Real.sin_nonneg_of_nonneg_of_le_pi hφ'.1 hφ'.2
        have him0 : (z : ℂ).im ≤ 0 := by rw [hsin, hs]; linarith
        rw [hlensB j _ him0]
        refine congrArg lamB (Subtype.ext (congrArg (TB.tube (.inl j)) ?_))
        have hdiv : φ' / Real.pi = 1 - (2 * u - 1) := by rw [hφd]; field_simp; ring
        have hl := lensParam_exp (z := z) (Circle.exp θ) hφ'
          ⟨hre.trans hc, by rw [abs_of_nonpos him0, hsin, hs, neg_neg]⟩
          (by rw [hdiv]; exact ⟨by linarith, by linarith⟩)
        have hσ : (⟨φ' / Real.pi, by rw [hdiv]; exact ⟨by linarith, by linarith⟩⟩ : I) =
            σ ⟨2 * u - 1, ht⟩ := Subtype.ext hdiv
        rw [hσ] at hl
        show pushParam p = (σ (lensTime z), (lensParam z (Circle.exp θ)).2)
        rw [show (lensParam z (Circle.exp θ)).2 = _ from congrArg Prod.snd hl,
          show lensTime z = _ from congrArg Prod.fst hl]
        rw [show sideParam (σ ⟨2 * u - 1, ht⟩) (Circle.exp θ) = (σ p.1, p.2) from rfl,
          pushParam_symm, unitInterval.symm_symm]
    · rw [h.upper_circle i u _ h2] at eq
      let y : halfDomain KA JA false := ⟨_, hTA.circle_mem_halfDomain i u (Circle.exp θ)⟩
      rw [hφA q y eq.symm]
      exact hgA y i u θ rfl
    · rw [h.lower_circle i u _ h2] at eq
      let y : halfDomain KB JB true := ⟨_, hTB.circle_mem_halfDomain i u (Circle.exp θ)⟩
      rw [hφB q y eq.symm]
      exact hgB y i u θ rfl

end IsStackedTubes

end FiniteTypeFoundations

end
