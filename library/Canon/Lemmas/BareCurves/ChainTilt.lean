/-
Lemmas only: displacements of six-space that turn the directions in which a four-chain leaves a
threefold.
-/
import Canon.Lemmas.BareCurves.CurveValue
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.BareCurves.RoomOrientation
import Canon.Lemmas.BareCurves.Tilt
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece

/-!
# Turning the directions of a four-chain

A four-chain leaves a threefold in the directions `J v` and `-J v`, for a vector field `v` on the
threefold.  Small displacements of six-space fix the threefold and turn these directions; composed
with them, the chain leaves the threefold along the fields near `v`.

## Main results

* `BareCurves.det_halves_comp_neg`: the orientation of six-space by a totally real threefold.
* `BareCurves.contMDiff_normalMap`: the normal vectors depend smoothly on the point and on the
  almost complex structure.
* `BareCurves.exists_chainTilt`: the displacements.
-/

open Filter Function Manifold Metric Module Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Determinant

private theorem halves_pairBasis (k : Fin 6) : halves (pairBasis 2 4 k) = pairBasis 3 3 k := by
  fin_cases k
  · refine (congrArg halves (pairBasis_inl 0)).trans (Eq.trans ?_ (pairBasis_inl 0).symm)
    ext i <;> fin_cases i <;> simp [halves]
  · refine (congrArg halves (pairBasis_inl 1)).trans (Eq.trans ?_ (pairBasis_inl 1).symm)
    ext i <;> fin_cases i <;> simp [halves]
  · refine (congrArg halves (pairBasis_inr 0)).trans (Eq.trans ?_ (pairBasis_inl 2).symm)
    ext i <;> fin_cases i <;> simp [halves]
  · refine (congrArg halves (pairBasis_inr 1)).trans (Eq.trans ?_ (pairBasis_inr 0).symm)
    ext i <;> fin_cases i <;> simp [halves]
  · refine (congrArg halves (pairBasis_inr 2)).trans (Eq.trans ?_ (pairBasis_inr 1).symm)
    ext i <;> fin_cases i <;> simp [halves]
  · refine (congrArg halves (pairBasis_inr 3)).trans (Eq.trans ?_ (pairBasis_inr 2).symm)
    ext i <;> fin_cases i <;> simp [halves]

/-- The order `x₁, y₁, x₂, y₂, x₃, y₃` of the coordinates. -/
private def shuffle : Equiv.Perm (Fin 6) where
  toFun := ![0, 3, 1, 4, 2, 5]
  invFun := ![0, 2, 4, 1, 3, 5]
  left_inv := by decide
  right_inv := by decide

private theorem sign_shuffle : Equiv.Perm.sign shuffle = -1 := by decide

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {room : X → Room}

/-- The orientation of six-space by a totally real threefold and its normal directions. -/
theorem det_halves_comp_neg {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {x : X}
    (ho : (almostComplexOrientation hJ).PreservesAt roomOrientation room x) {A : R3 →L[ℝ] E}
    (hA : ∀ a b, A a = (show E →L[ℝ] E from J x) (A b) → a = 0) {L : E →L[ℝ] Room}
    (hL : L = (show E →L[ℝ] Room from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room x)) :
    (halves.comp ((L.comp A).coprod (L.comp ((show E →L[ℝ] E from J x).comp A)))).det < 0 := by
  obtain ⟨T, hT, hTo⟩ := ho
  set Jx : E →L[ℝ] E := J x with hJx
  have hJJ (v : E) : Jx (Jx v) = -v := congrArg (fun T : E →L[ℝ] E => T v) (hJ.comp_self x)
  have h6 : finrank ℝ E = 6 := T.finrank_eq.trans finrank_room.symm
  -- the complex frame of the threefold
  let Q : R3 × R3 →ₗ[ℝ] E := (A.coprod (Jx.comp A)).toLinearMap
  have hQ (a b : R3) : Q (a, b) = A a + Jx (A b) := rfl
  have hQi : Injective Q := by
    refine (injective_iff_map_eq_zero Q).2 fun p hp => ?_
    obtain ⟨a, b⟩ := p
    rw [hQ] at hp
    have ha : a = 0 := hA a (-b) (by rw [map_neg, map_neg]; exact eq_neg_of_add_eq_zero_left hp)
    subst ha
    have hb : b = 0 := hA b 0 (by
      rw [map_zero, zero_add] at hp
      have := hJJ (A b)
      rw [hp, map_zero] at this
      rw [map_zero, map_zero]
      exact neg_eq_zero.1 this.symm)
    rw [hb]
    rfl
  let Q' : (R3 × R3) ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveOfFinrankEq Q hQi (by
    simp [Module.finrank_prod, h6])
  have hQ' (p : R3 × R3) : Q' p = Q p := rfl
  let c : Basis (Fin 6) ℝ (R3 × R3) := (pairBasis 3 3).reindex shuffle.symm
  have hc (k : Fin 6) : c k = pairBasis 3 3 (shuffle k) := Basis.reindex_apply ..
  have hcJ (k l : Fin 6) (hk : Even (k : ℕ)) (hl : (l : ℕ) = k + 1) : Q (c l) = Jx (Q (c k)) := by
    have key (a : Fin 3) : Q (pairBasis 3 3 (finSumFinEquiv (Sum.inr a))) =
        Jx (Q (pairBasis 3 3 (finSumFinEquiv (Sum.inl a)))) := by
      rw [pairBasis_inl, pairBasis_inr, hQ, hQ]
      simp
    rw [hc, hc]
    fin_cases k <;> fin_cases l <;>
      first | exact absurd hl (by decide) | exact absurd hk (by decide) | skip
    · exact key 0
    · exact key 1
    · exact key 2
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (c.map Q').reindex (finCongr h6.symm)
  have hbk (k : Fin (finrank ℝ E)) : b k = Q (c (finCongr h6 k)) :=
    (Basis.reindex_apply (c.map Q') (finCongr h6.symm) k).trans (Basis.map_apply c Q' _)
  have hb : AlmostComplex.IsComplexFrame (J x).toLinearMap b := fun k l hk hl => by
    rw [hbk, hbk]
    exact hcJ (finCongr h6 k) (finCongr h6 l) hk hl
  have ho1 : (almostComplexOrientation hJ).toFun x = b.orientation :=
    AlmostComplex.frame_orientation_eq hJ (AlmostComplex.exists_frame hJ x).choose_spec hb
  let T' : E ≃ₗ[ℝ] Room := T
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := b
  have h0 : _root_.Orientation.reindex ℝ Room (finCongr T'.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) T' b'.orientation) =
      ((pairBasis 2 4).reindex (finCongr finrank_room)).orientation := by
    rw [← roomOrientation_eq (room x), ← hTo, ho1]
    rfl
  rw [← Basis.orientation_map, ← Basis.orientation_reindex] at h0
  have h1 := (Basis.orientation_eq_iff_det_pos _ _).1 h0.symm
  rw [Basis.det_reindex] at h1
  -- in the coordinates of the two halves
  let α : Basis (Fin 6) ℝ Room := pairBasis 2 4
  let β : Basis (Fin 6) ℝ (R3 × R3) := pairBasis 3 3
  let e : Room ≃ₗ[ℝ] R3 × R3 := α.equiv β (Equiv.refl _)
  have he : (e : Room →ₗ[ℝ] R3 × R3) = halves.toLinearMap :=
    α.ext fun k => (α.equiv_apply k β (Equiv.refl _)).trans (halves_pairBasis k).symm
  have he' : α.map e = β := Basis.eq_of_apply_eq fun k => by
    rw [Basis.map_apply]
    exact α.equiv_apply k β (Equiv.refl _)
  set P : R3 × R3 →L[ℝ] R3 × R3 := halves.comp ((L.comp A).coprod (L.comp (Jx.comp A))) with hP
  have h2 : β.det (P ∘ c) = α.det fun k => T' (Q (c k)) := by
    rw [← he', Basis.det_map]
    congr 1
    funext k
    have h3 : T' (Q (c k)) = L (Q (c k)) := by rw [hL]; exact hT _
    have h4 : P (c k) = e (T' (Q (c k))) := by
      rw [h3]
      refine Eq.trans ?_ (LinearMap.congr_fun he _).symm
      simp [hP, Q]
    rw [comp_apply, comp_apply, h4, e.symm_apply_apply]
  have h3 : β.det c = -1 := by
    have h4 : (c : Fin 6 → R3 × R3) = β ∘ shuffle := funext hc
    rw [h4, AlternatingMap.map_perm, sign_shuffle, β.det_self]
    simp
  have h5 : β.det (P ∘ c) = P.det * β.det c := β.det_comp P.toLinearMap c
  have h6 : 0 < α.det fun k => T' (Q (c k)) := by
    refine h1.trans_eq (congrArg α.det (funext fun k => ?_))
    rw [comp_apply, Basis.reindex_apply, Basis.map_apply]
    exact congrArg T' (hbk _)
  rw [← h2, h5, h3] at h6
  linarith

end Determinant

section Tilt

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Opens R3}

/-- A smooth family of functions on an open part of three-space. -/
theorem exists_contDiffOn_eq {g : ℝ × U → W}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ g) :
    ∃ G : ℝ × R3 → W, ContDiffOn ℝ ∞ G (univ ×ˢ U) ∧ ∀ t (m : U), G (t, m) = g (t, m) := by
  classical
  refine ⟨fun q => if h : q.2 ∈ U then g (q.1, ⟨q.2, h⟩) else 0, fun q hq => ?_,
    fun t m => dif_pos m.2⟩
  obtain ⟨t, m⟩ := q
  have hm : m ∈ U := hq.2
  obtain ⟨s, hs⟩ : ∃ s : R3 → U, ∀ x (h : x ∈ U), s x = ⟨x, h⟩ :=
    ⟨fun x => if h : x ∈ U then ⟨x, h⟩ else ⟨m, hm⟩, fun x h => dif_pos h⟩
  have hs' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ s m := by
    refine (ContMDiffAt.subtypeVal_comp_iff U s m).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [U.isOpen.mem_nhds hm] with x hx
    simp [hs x hx]
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × R3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × R3 => (q.1, s q.2)) (t, m) :=
    contDiffAt_fst.contMDiffAt.prodMk (hs'.comp (t, m) contDiffAt_snd.contMDiffAt)
  have h2 := (hg.contMDiffAt.comp (t, m) h1).contDiffAt
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(continuous_snd.continuousAt (x := (t, m))).preimage_mem_nhds
    (U.isOpen.mem_nhds hm)] with q hq
  have hq' : q.2 ∈ U := hq
  simp [hs q.2 hq', hq']

/-- A smooth function on an open part of three-space. -/
theorem exists_contDiffOn_fderiv_eq {g : U → W} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ g) :
    ∃ G : R3 → W, ContDiffOn ℝ ∞ G U ∧
      ∀ m : U, G m = g m ∧ fderiv ℝ G m = (show R3 →L[ℝ] W from mfderiv (𝓡 3) 𝓘(ℝ, W) g m) := by
  classical
  obtain ⟨G, h0⟩ : ∃ G : R3 → W, ∀ m : U, G m = g m :=
    ⟨fun x => if h : x ∈ U then g ⟨x, h⟩ else 0, fun m => dif_pos m.2⟩
  have h1 (m : U) : ContMDiffAt (𝓡 3) 𝓘(ℝ, W) ∞ G m :=
    contMDiffAt_subtype_iff.1 (hg.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall h0))
  refine ⟨G, fun x hx => (h1 ⟨x, hx⟩).contDiffAt.contDiffWithinAt, fun m => ⟨h0 m, ?_⟩⟩
  have h2 : g = G ∘ Subtype.val := funext fun m => (h0 m).symm
  rw [h2, mfderiv_comp m ((h1 m).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), mfderiv_opens_subtype_val,
    mfderiv_eq_fderiv]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {room : X → Room}

/-- The normal vectors of a threefold depend smoothly on the point and on the almost complex
structure. -/
theorem contMDiff_normalMap {U : Opens R3} {i : U → X} (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room) {J : ℝ → EndoField E X}
    (hJ : ∀ t, IsSmoothFamily J t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3 →L[ℝ] Room) ∞
      fun q : ℝ × U => normalMap room (J q.1) i q.2 := by
  have key (x : R3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Room) ∞
      fun q : ℝ × U => normalMap room (J q.1) i q.2 x := by
    have h1 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m : U => (⟨m, x⟩ : TangentBundle (𝓡 3) U) :=
      contMDiff_opens_vectorField (v := fun _ => x)
        (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
    have h2 := (hi.contMDiff_tangentMap (m := ∞) (by simp)).comp h1
    intro q
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : ℝ × U => Bundle.TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
          (i q.2) (J q.1 (i q.2))) q := by
      obtain ⟨O, hO, -, h⟩ := hJ q.1
      have h4 := h.contMDiffAt (x := (q.1, i q.2)) (prod_mem_nhds hO univ_mem)
      exact h4.comp q (contMDiffAt_fst.prodMk (hi.contMDiffAt.comp q contMDiffAt_snd))
    have h4 := h3.clm_bundle_apply (b := fun q : ℝ × U => i q.2)
      (h2.contMDiffAt.comp q contMDiffAt_snd)
    have h5 := (hr.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp q h4
    exact (contMDiff_snd_tangentBundle_modelSpace Room 𝓘(ℝ, Room)).contMDiffAt.comp q h5
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h1 : (fun q : ℝ × U => normalMap room (J q.1) i q.2) = fun q => ∑ k,
      (b.coord k).toContinuousLinearMap.smulRight (normalMap room (J q.1) i q.2 (b k)) := by
    funext q
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp
  rw [h1]
  exact contMDiff_finsetSum fun k _ => (ContinuousLinearMap.smulRightL ℝ R3 Room
    (b.coord k).toContinuousLinearMap).contMDiff.comp (key _)


/-- **Displacements of six-space** that fix a threefold and change given normal vectors of it. -/
theorem exists_chainTilt {i : U → X} (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hic : IsClosed (range i)) (hr : IsOpenEmbedding room)
    (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room)
    (hri : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room x)) {J : ℝ → EndoField E X}
    (hJ : ∀ t, IsSmoothFamily J t)
    (hL : ∀ t m (x y : R3), (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) =
      (show E from J t (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m y)) → x = 0)
    {v : ℝ × R3 → R3} (hv : ContDiffOn ℝ ∞ v (univ ×ˢ U)) (hv0 : ∀ t, ∀ m ∈ U, v (t, m) ≠ 0) :
    ∃ (ρ : ℝ × R3 → ℝ) (T : ℝ × Room → R3 →L[ℝ] Room), ContDiffOn ℝ ∞ ρ (univ ×ˢ U) ∧
      ContDiffOn ℝ ∞ T (univ ×ˢ range room) ∧
      (∀ t (m : U), 0 < ρ (t, m) ∧ ρ (t, m) < ‖v (t, m)‖ ∧ T (t, room (i m)) = 0 ∧
        fderiv ℝ (fun r => T (t, r)) (room (i m)) (normalMap room (J t) i m (v (t, m))) =
          ρ (t, m) • normalMap room (J t) i m) ∧
      ∀ t, ∀ r ∈ range room, ‖T (t, r)‖ ≤ 1 ∧
        ∀ s, s ∈ range (room ∘ i) ∨ s ∉ range room → ‖T (t, r)‖ ≤ ‖r - s‖ / 2 := by
  have his := hi.contMDiff
  have hj : ContMDiff (𝓡 3) 𝓘(ℝ, Room) ∞ (room ∘ i) := hrs.comp his
  have hjd (m : U) (x : R3) : (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (room ∘ i) m) x =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) := by
    rw [mfderiv_comp m (hrs.mdifferentiableAt (by simp)) (his.mdifferentiableAt (by simp))]
    rfl
  have hid (t : ℝ) (m : U) (x : R3) (h : (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) = 0) : x = 0 :=
    hL t m x 0 (h.trans (show (0 : E) = (show E →L[ℝ] E from J t (i m))
      ((show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m) 0) by rw [map_zero, map_zero]))
  have hrange : range (room ∘ i) = room '' range i := range_comp room i
  have hcl : ∀ r ∈ range room \ range (room ∘ i), ∀ᶠ s in 𝓝 r, s ∉ range (room ∘ i) := by
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [hrange] at hx ⊢
    have h1 : (range i)ᶜ ∈ 𝓝 x := hic.isOpen_compl.mem_nhds fun h => hx ⟨x, h, rfl⟩
    filter_upwards [hr.image_mem_nhds.2 h1] with s hs h
    obtain ⟨y, hy, rfl⟩ := hs
    obtain ⟨z, hz, hzy⟩ := h
    exact hy (hr.injective hzy ▸ hz)
  obtain ⟨q, hq, hqj⟩ := exists_contDiffOn_factor hj (hr.isEmbedding.comp hi.isEmbedding)
    (fun m => by
      refine (injective_iff_map_eq_zero (show R3 →L[ℝ] Room from
        mfderiv (𝓡 3) 𝓘(ℝ, Room) (room ∘ i) m)).2 fun x hx => hid 0 m x (hri (i m) ?_)
      rw [hjd] at hx
      exact hx.trans (map_zero _).symm)
    contMDiff_subtype_val hr.isOpen_range (fun m => mem_range_self _) hcl
  obtain ⟨j, hjs, hj'⟩ := exists_contDiffOn_fderiv_eq hj
  obtain ⟨N, hN, hN'⟩ := exists_contDiffOn_eq (contMDiff_normalMap his hrs hJ)
  have hjU : j '' U = range (room ∘ i) := by
    ext r
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, hm⟩, (hj' ⟨m, hm⟩).1.symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, m.2, (hj' m).1⟩
  have hNv (t : ℝ) (m : R3) (hm : m ∈ U) (x : R3) : fderiv ℝ j m x ≠ N (t, m) (v (t, m)) := by
    intro h
    let m' : U := ⟨m, hm⟩
    let A : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m'
    let K : E →L[ℝ] E := J t (i m')
    have hK (e : E) : K (K e) = -e := congrArg (fun T : E →L[ℝ] E => T e)
      ((hJ t).isAlmostComplexStructure.comp_self (i m'))
    have h1 : A x = K (A (v (t, m))) := by
      refine hri (i m') ((hjd m' x).symm.trans ?_)
      rw [← (hj' m').2]
      exact h.trans (congrArg (fun T : R3 →L[ℝ] Room => T (v (t, m))) (hN' t m'))
    refine hv0 t m hm (hL t m' _ (-x) (show A (v (t, m)) = K (A (-x)) from ?_))
    rw [map_neg, h1, map_neg, hK, neg_neg]
  obtain ⟨ρ, T, h1, h2, h3, h4⟩ := exists_tilt (P := ℝ) U.isOpen hr.isOpen_range hjs
    (fun m hm => by rw [(hj' ⟨m, hm⟩).1]; exact mem_range_self _) hq
    (fun m hm => by rw [(hj' ⟨m, hm⟩).1]; exact hqj _) (by rwa [hjU]) hN (hN.clm_apply hv)
    hNv hv.continuousOn.norm (fun t m hm => norm_pos_iff.2 (hv0 t m hm))
  refine ⟨ρ, T, h1, h2, fun t m => ?_, fun t r hr => ?_⟩
  · obtain ⟨h5, h6, h7, h8⟩ := h3 t m m.2
    rw [(hj' m).1] at h7 h8
    rw [hN'] at h8
    exact ⟨h5, h6, h7, h8⟩
  · rw [← hjU]
    exact h4 t r hr

end Tilt

end BareCurves
