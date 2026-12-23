/-
A twist cut by one map of the nodes.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.PieceMaps

/-!
# The match of nodes of a twist

Where two blocks meet in a node, one map of the plane has to carry the node, for both sides at
once.  A twist with a cut gives one: move the map of the cut along the circles until it translates
the slots, or turns them half round if the sides are exchanged, take it on one side and reflect
it to the other.  What it moved is undone by motions keeping every piece, so that the turns of the
circles stay.

## Main definitions

* `Canon.CraneYetter.halfTurn`: the coordinates of a slot carried to the next;
* `Canon.CraneYetter.NodeMatch`: a twist cut with one map of the plane.

## Main results

* `Canon.CraneYetter.TwistCut.nonempty_nodeMatch`: every twist cut gives one;
* `Canon.CraneYetter.nonempty_shiftMatch`: that of the shift: a place across the tube of a slot
  keeps its sign, `a` to `a`.
-/

open Set Function Metric
open unitInterval

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

private abbrev Ball : Type := closedBall (0 : ℂ) 1

private abbrev Circ : Type := sphere (0 : ℂ) 1

/-- The disc of a slot carried to the next, half turned if the sides are exchanged. -/
def halfTurn (s : Bool) (e : ℂ) : ℂ := cond s (-e) e

/-- A twist cut by a map that on the two sides of a node comes from one map of the plane. -/
structure NodeMatch (twist : ℂ × ℝ → ℂ × ℝ) (next : Fin 4 → Fin 4) (swap : Bool)
    (turn : Fin 4 → ℝ) extends TwistCut twist next swap turn where
  /-- The map of the plane, relative to the fingers. -/
  plane : ℝ × ℝ → ℝ × ℝ
  continuousOn_plane : ContinuousOn plane (nodePatch ∅)
  bijOn_plane : ∀ S : Finset (Fin 4), BijOn plane (nodePatch S) (nodePatch (S.image next))
  face_coord : ∀ (S : Finset (Fin 4)) b, ∀ p ∈ nodePatch S,
    face (usedNodeCoord S b p) = usedNodeCoord (S.image next) (xor b swap) (plane p)
  face_point : ∀ m e, ‖e‖ ≤ 1 →
    face (slotPoint m e, -1) = (slotPoint (next m) (halfTurn swap e), -1)
  plane_foot : ∀ (S : Finset (Fin 4)), ∀ m ∈ S, ∀ a : ℝ, |a| ≤ 1 →
    plane (nodeFoot S m a) = nodeFoot (S.image next) (next m) (cond swap (-a) a)

theorem norm_halfTurn (s : Bool) (e : ℂ) : ‖halfTurn s e‖ = ‖e‖ := by
  cases s <;> simp [halfTurn]

theorem halfTurn_halfTurn (s : Bool) (e : ℂ) : halfTurn s (halfTurn s e) = e := by
  cases s <;> simp [halfTurn]

theorem halfTurn_im (s b : Bool) (e : ℂ) :
    sideSign (xor b s) * (halfTurn s e).im = sideSign b * e.im := by
  cases s <;> cases b <;> simp [halfTurn, sideSign]

theorem halfTurn_conj (s : Bool) (e : ℂ) :
    starRingEnd ℂ (halfTurn s e) = halfTurn s (starRingEnd ℂ e) := by
  cases s <;> simp [halfTurn]

/-- The half turn of the ball. -/
def halfTurnBall (s : Bool) : Ball ≃ₜ Ball where
  toFun z := ⟨halfTurn s z, mem_closedBall_zero_iff.2
    ((norm_halfTurn s _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
  invFun z := ⟨halfTurn s z, mem_closedBall_zero_iff.2
    ((norm_halfTurn s _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
  left_inv z := Subtype.ext (halfTurn_halfTurn s z)
  right_inv z := Subtype.ext (halfTurn_halfTurn s z)
  continuous_toFun := Continuous.subtype_mk (by cases s <;> simp [halfTurn] <;> fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by cases s <;> simp [halfTurn] <;> fun_prop) _

theorem circle_im_eq_zero {u : Circ} (h : (u : ℂ).im = 0) : (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  have hn := Complex.sq_norm (u : ℂ)
  rw [mem_sphere_zero_iff_norm.1 u.2, Complex.normSq_apply, h] at hn
  rcases mul_self_eq_one_iff.1 (by linarith : (u : ℂ).re * (u : ℂ).re = 1) with h1 | h1
  · exact .inl (Complex.ext (by simpa using h1) (by simpa using h))
  · exact .inr (Complex.ext (by simpa using h1) (by simpa using h))

variable {twist : ℂ × ℝ → ℂ × ℝ} {next : Fin 4 → Fin 4} {swap : Bool} {turn : Fin 4 → ℝ}

theorem TwistCut.faceInv_slot (C : TwistCut twist next swap turn)
    (hinj : InjOn twist (coneBoundaryModel false))
    (htwist : ∀ m e, ‖e‖ ≤ 1 → twist (slotPoint m e, -1) = (slotPoint (next m) e, -1))
    (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) : ∃ e', ‖e'‖ ≤ 1 ∧
      C.faceInv (slotPoint (next m) e, -1) = (slotPoint m e', -1) := by
  have hx := (slotPoint_mem (next m) he).2
  obtain ⟨e', he', -, h⟩ := (C.keepsSlot 1 (next m)).1 e he
  rw [C.isotopy_one _ hx, ← htwist m e' he'] at h
  exact ⟨e', he', hinj (C.mapsTo_faceInv hx) (slotPoint_mem m he').2 h⟩

theorem TwistCut.face_one (C : TwistCut twist next swap turn)
    (hinj : InjOn twist (coneBoundaryModel false))
    (htwist : ∀ m e, ‖e‖ ≤ 1 → twist (slotPoint m e, -1) = (slotPoint (next m) e, -1))
    (hturn : ∀ m, Complex.exp (turn m * Complex.I) = halfTurn swap 1) (m : Fin 4) :
    C.face (slotPoint m (halfTurn swap 1), -1) = (slotPoint (next m) 1, -1) := by
  have hx := (slotPoint_mem (next m) (e := 1) (by simp)).2
  have h := C.isotopy_angle (next m) 1 ⟨zero_le_one, le_rfl⟩
  have hn : ‖halfTurn swap 1‖ ≤ 1 := by rw [norm_halfTurn]; simp
  rw [C.angle_one, hturn, C.isotopy_one _ hx, ← htwist m _ hn] at h
  rw [← hinj (C.mapsTo_faceInv hx) (slotPoint_mem m hn).2 h]
  exact C.face_faceInv hx

/-- **A twist with a cut gives a match of nodes.** -/
theorem TwistCut.nonempty_nodeMatch (C : TwistCut twist next swap turn) (hnext : Bijective next)
    (hinj : InjOn twist (coneBoundaryModel false))
    (htwist : ∀ m e, ‖e‖ ≤ 1 → twist (slotPoint m e, -1) = (slotPoint (next m) e, -1))
    (hturn : ∀ m, Complex.exp (turn m * Complex.I) = halfTurn swap 1) :
    Nonempty (NodeMatch twist next swap turn) := by
  -- the map of the cut on the boundary
  obtain ⟨F, hF⟩ : ∃ F : Shell ≃ₜ Shell, ∀ x : Shell, (F x : ℂ × ℝ) = C.face x :=
    ⟨{ toFun := C.mapsTo_face.restrict _ _ _
       invFun := C.mapsTo_faceInv.restrict _ _ _
       left_inv := fun x => Subtype.ext (C.faceInv_face x.2)
       right_inv := fun x => Subtype.ext (C.face_faceInv x.2)
       continuous_toFun := C.continuousOn_face.mapsToRestrict _
       continuous_invFun := C.continuousOn_faceInv.mapsToRestrict _ }, fun _ => rfl⟩
  set π : Bool ⊕ Fin 4 → Bool ⊕ Fin 4 := Sum.map (fun b => xor b swap) next with hπdef
  have hπ : Bijective π := (Sum.map_bijective).2
    ⟨⟨fun a b h => by cases a <;> cases b <;> cases swap <;> simp at h ⊢,
      fun b => ⟨xor b swap, by cases b <;> cases swap <;> rfl⟩⟩, hnext⟩
  have hdisc : ∀ m (x : Shell),
      (F x : ℂ × ℝ) ∈ slotDisc (next m) ↔ (x : ℂ × ℝ) ∈ slotDisc m := fun m x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨e, he, hx⟩ := mem_slotDisc_iff.1 h
      obtain ⟨e', he', hx'⟩ := C.faceInv_slot hinj htwist m he
      rw [← hx, hF, C.faceInv_face x.2] at hx'
      exact mem_slotDisc_iff.2 ⟨e', he', hx'⟩
    · obtain ⟨e, he, hx⟩ := mem_slotDisc_iff.1 h
      obtain ⟨e', he', hx'⟩ := C.face_slot m e he
      exact mem_slotDisc_iff.2 ⟨e', he'.trans_le he, by rw [hF, hx, hx']⟩
  have hopen : ∀ m (x : Shell),
      (F x : ℂ × ℝ) ∈ slotOpenDisc (next m) ↔ (x : ℂ × ℝ) ∈ slotOpenDisc m := fun m x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨e, he, hx⟩ :=
        mem_slotDisc_iff.1 ((hdisc m x).1 (slotOpenDisc_subset _ h))
      obtain ⟨e', he', hx'⟩ := C.face_slot m e he
      obtain ⟨d, hd, hxd⟩ := mem_slotOpenDisc_iff.1 h
      rw [hF, hx, hx'] at hxd
      rw [slotPoint_injective _ (Prod.ext_iff.1 hxd).1] at he'
      exact mem_slotOpenDisc_iff.2 ⟨e, he' ▸ hd, hx⟩
    · obtain ⟨e, he, hx⟩ := mem_slotOpenDisc_iff.1 h
      obtain ⟨e', he', hx'⟩ := C.face_slot m e he.le
      exact mem_slotOpenDisc_iff.2 ⟨e', he'.trans_lt he, by rw [hF, hx, hx']⟩
  have hhalf : ∀ b (x : Shell),
      (F x : ℂ × ℝ) ∈ coneHalf (xor b swap) ↔ (x : ℂ × ℝ) ∈ coneHalf b := fun b x => by
    refine ⟨fun h => ?_, fun h => hF x ▸ (C.bijOn_half b).mapsTo h⟩
    obtain ⟨y, hy, e⟩ := (C.bijOn_half b).surjOn h
    rw [hF] at e
    have := congrArg C.faceInv e
    rw [C.faceInv_face (coneHalf_subset b hy), C.faceInv_face x.2] at this
    rwa [← this]
  have hFp : ∀ i (x : Shell), (F x : ℂ × ℝ) ∈ pieceSet (π i) ↔ (x : ℂ × ℝ) ∈ pieceSet i := by
    rintro (b | m) x
    · show (F x : ℂ × ℝ) ∈ sideHoles _ (xor b swap) ↔ (x : ℂ × ℝ) ∈ sideHoles _ b
      simp only [sideHoles_eq_inter, mem_inter_iff, hhalf, slotHoles, mem_ofPred_eq, (F x).2, x.2,
        true_and, Finset.mem_univ, forall_const]
      exact and_congr_right fun _ => ⟨fun h m hm => h (next m) ((hopen m x).2 hm), fun h m => by
        obtain ⟨n, rfl⟩ := hnext.2 m
        exact fun hm => h n ((hopen n x).1 hm)⟩
    · exact hdisc m x
  -- on the circle of each slot
  have hker : ∀ (m : Fin 4) (u : Circ), ∃ v : Circ,
      C.face (slotPoint m (halfTurn swap u), -1) = (slotPoint (next m) v, -1) := fun m u => by
    have hn : ‖halfTurn swap (u : ℂ)‖ = 1 := by rw [norm_halfTurn, mem_sphere_zero_iff_norm.1 u.2]
    obtain ⟨e, he, h⟩ := C.face_slot m _ hn.le
    exact ⟨⟨e, mem_sphere_zero_iff_norm.2 (he.trans hn)⟩, h⟩
  choose κ hκ using hker
  have hin : ∀ (m : Fin 4) (u : Circ),
      (slotPoint m (halfTurn swap u), (-1 : ℝ)) ∈ coneBoundaryModel false := fun m u =>
    (slotPoint_mem m (by rw [norm_halfTurn, mem_sphere_zero_iff_norm.1 u.2])).2
  have hκc : ∀ m, Continuous (κ m) := fun m => by
    have h1 : Continuous fun u : Circ => (slotPoint m (halfTurn swap u), (-1 : ℝ)) :=
      (continuous_slotPoint m).comp (by cases swap <;> simp [halfTurn] <;> fun_prop)
    refine continuous_induced_rng.2 (((continuous_slotCoord (next m)).comp
      (C.continuousOn_face.comp_continuous h1 (hin m))).congr fun u => ?_)
    simp only [comp_apply, hκ, slotCoord_slotPoint]
  have hκi : ∀ m, Injective (κ m) := fun m u v e => by
    have h' : C.face (slotPoint m (halfTurn swap u), -1) =
        C.face (slotPoint m (halfTurn swap v), -1) := by rw [hκ, hκ, e]
    have := congrArg C.faceInv h'
    rw [C.faceInv_face (hin m u), C.faceInv_face (hin m v)] at this
    have h2 := congrArg (halfTurn swap) (slotPoint_injective m (Prod.ext_iff.1 this).1)
    rw [halfTurn_halfTurn, halfTurn_halfTurn] at h2
    exact Subtype.ext h2
  have hκs : ∀ m (u : Circ) (c : Bool), 0 ≤ sideSign c * (u : ℂ).im →
      0 ≤ sideSign c * (κ m u : ℂ).im := fun m u c h => by
    have hu : (slotPoint m (halfTurn swap u), (-1 : ℝ)) ∈ coneHalf (xor c swap) := by
      refine (slotPoint_mem_half_iff m
        (by rw [norm_halfTurn, mem_sphere_zero_iff_norm.1 u.2]) _).2 ?_
      rwa [halfTurn_im]
    have := (C.bijOn_half _).mapsTo hu
    rw [hκ, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this
    exact (slotPoint_mem_half_iff (next m) (mem_sphere_zero_iff_norm.1 (κ m u).2).le c).1 this
  have hκ1 : ∀ m (u : Circ), (u : ℂ) = 1 → κ m u = u := fun m u h => by
    have := hκ m u
    rw [h, C.face_one hinj htwist hturn m] at this
    exact Subtype.ext ((slotPoint_injective _ (Prod.ext_iff.1 this).1).symm.trans h.symm)
  have hκ0 : ∀ m (u : Circ), (u : ℂ).im = 0 → κ m u = u := fun m u h => by
    rcases circle_im_eq_zero h with h1 | h1
    · exact hκ1 m u h1
    have e1 := hκs m u true (by rw [h, mul_zero])
    have e2 := hκs m u false (by rw [h, mul_zero])
    simp [sideSign] at e1 e2
    rcases circle_im_eq_zero (le_antisymm e2 e1) with h2 | h2
    · exfalso
      let v : Circ := ⟨1, by simp⟩
      have : u = v := hκi m (by rw [hκ1 m v rfl]; exact Subtype.ext h2)
      rw [this] at h1
      norm_num [v] at h1
    · exact Subtype.ext (h2.trans h1.symm)
  choose k hkc hk0 hk1 hks using fun m => exists_semicircleFamily (κ m) (hκc m) (hκi m)
    (fun u h => by simpa [sideSign] using hκs m u true (by simpa [sideSign] using h))
    (fun u h => by simpa [sideSign] using hκs m u false (by simpa [sideSign] using h))
    (hκ0 m)
  set ν : Fin 4 ≃ Fin 4 := Equiv.ofBijective next hnext
  obtain ⟨Q, hQc, hQ0, hQp, hQk⟩ := exists_circleMotion (fun t n => k (ν.symm n) t)
    (fun n => hkc _) (fun t n => hks _ t) (fun n u => hk0 _ u)
  -- the map moved along the circles
  set P : Shell ≃ₜ Shell := (Q 1)⁻¹ * F with hPdef
  have hPp : ∀ i (x : Shell), (P x : ℂ × ℝ) ∈ pieceSet (π i) ↔ (x : ℂ × ℝ) ∈ pieceSet i :=
    fun i x => by
    rw [← hFp i x, ← hQp 1 (π i) (P x),
      show Q 1 (P x) = F x from (Q 1).apply_symm_apply (F x)]
  choose χ hχ using fun i => exists_chartMap P (hPp i)
  have hPc : ∀ m (u : Circ), P (piecePoint (.inr m, rimBall u)) =
      piecePoint (.inr (next m), halfTurnBall swap (rimBall u)) := fun m u => by
    set v : Circ := ⟨halfTurn swap u, mem_sphere_zero_iff_norm.2
      (by rw [norm_halfTurn, mem_sphere_zero_iff_norm.1 u.2])⟩
    refine (Q 1).symm_apply_eq.2 (Eq.symm ?_)
    rw [show halfTurnBall swap (rimBall u) = rimBall v from rfl, hQk,
      Equiv.ofBijective_symm_apply_apply next hnext m, hk1]
    refine Subtype.ext ?_
    show (piecePoint (.inr (next m), rimBall (κ m v)) : ℂ × ℝ) =
      (F (piecePoint (.inr m, rimBall u)) : ℂ × ℝ)
    rw [hF]
    show (slotPoint (next m) (κ m v : ℂ), (-1 : ℝ)) = C.face (slotPoint m u, -1)
    rw [← hκ m v]
    simp only [v, halfTurn_halfTurn]
  let φ : Bool ⊕ Fin 4 → Ball ≃ₜ Ball :=
    Sum.elim (fun _ => χ (.inl true)) fun _ => halfTurnBall swap
  have hsphere : ∀ (i : Bool ⊕ Fin 4) (z : Ball), ‖(z : ℂ)‖ = 1 →
      P (piecePoint (i, z)) = piecePoint (π i, φ i z) := by
    rintro (b | m) z hz
    swap
    · exact hPc m ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    cases b
    swap
    · exact hχ (.inl true) z
    show P (piecePoint (.inl false, z)) =
      piecePoint (.inl (xor false swap), χ (.inl true) z)
    have hχt : P (piecePoint (.inl true, z)) =
      piecePoint (.inl (xor true swap), χ (.inl true) z) := hχ (.inl true) z
    have hflip : xor false swap = !(xor true swap) := by cases swap <;> rfl
    rcases node_cases (S := Finset.univ) (b := false) hz with hcut | ⟨m, -, hm⟩
    · have e : piecePoint (.inl true, z) = piecePoint (.inl false, z) :=
        Subtype.ext (node_flip (S := Finset.univ) hcut)
      rw [← e, hχt, hflip]
      refine Subtype.ext (node_flip (S := Finset.univ) ?_).symm
      show (piecePoint (.inl (xor true swap), χ (.inl true) z) : ℂ × ℝ) ∈ coneHalf _
      rw [← hflip, ← hχt, e]
      exact ((sideHoles_eq_inter _ _).subset
        ((hPp (.inl false) _).2 (piecePoint_mem (.inl false) z))).1
    · obtain ⟨u, hu⟩ := exists_rim_of_circle (x := piecePoint (.inl false, z)) hm
      set w : Circ := ⟨starRingEnd ℂ u, mem_sphere_zero_iff_norm.2
        (by rw [Complex.norm_conj, mem_sphere_zero_iff_norm.1 u.2])⟩
      have hx : piecePoint (.inl true, z) = piecePoint (.inr m, rimBall w) :=
        Subtype.ext (node_conj (S := Finset.univ) (b := false) (norm_rimBall u).le
          (congrArg Subtype.val hu))
      have h1 : (piecePoint (.inl (xor true swap), χ (.inl true) z) : ℂ × ℝ) =
          (slotPoint (next m) (halfTurn swap (w : ℂ)), -1) := by
        rw [← hχt, hx, hPc]
        rfl
      rw [hu, hPc, hflip]
      refine Subtype.ext ?_
      refine Eq.symm ((node_conj (S := Finset.univ)
        (by rw [norm_halfTurn]; exact (norm_rimBall w).le) h1).trans ?_)
      rw [halfTurn_conj]
      simp only [w, Complex.conj_conj]
      rfl
  -- the match
  obtain ⟨G, -, hG'⟩ := exists_pieceMap hπ (fun _ => φ)
    (fun i => (φ i).continuous.comp continuous_snd) fun t q q' h1 h2 => by
      rw [← hsphere q.1 q.2 h1, ← hsphere q'.1 q'.2 h2]
      exact P.injective.eq_iff
  set R := G 0
  have hR : ∀ i z, R (piecePoint (i, z)) = piecePoint (π i, φ i z) := fun i z => hG' 0 (i, z)
  set ρ := Equiv.ofBijective π hπ
  obtain ⟨A, hAc, hA0, hA1, hAp, hAfix⟩ := exists_rimFixedMotion
    (fun j => (φ (ρ.symm j)).symm.trans (χ (ρ.symm j))) fun j w hw => by
      set i := ρ.symm j
      set z := (φ i).symm w
      have hz : ‖(z : ℂ)‖ = 1 := Homeomorph.norm_apply_closedBall_eq_one _ w hw
      have := piecePoint_inj ((hχ i z).symm.trans (hsphere i z hz))
      rw [Homeomorph.trans_apply, this]
      exact (φ i).apply_symm_apply w
  have hend : ∀ x, A 1 (R x) = P x := fun x => by
    obtain ⟨⟨i, z⟩, rfl⟩ := surjective_piecePoint x
    rw [hR, hA1, Homeomorph.trans_apply, show ρ.symm (π i) = i from ρ.symm_apply_apply i,
      Homeomorph.symm_apply_apply, hχ]
  set τ : ℝ → I := projIcc 0 1 zero_le_one
  set M : I → Shell ≃ₜ Shell := fun t => Q t * A t with hMdef
  have hMc : Continuous fun q : I × Shell => M q.1 q.2 :=
    continuous_family_mul (F := Q) (G := A) hQc hAc
  have hMp : ∀ t i x, (M t x : ℂ × ℝ) ∈ pieceSet i ↔ (x : ℂ × ℝ) ∈ pieceSet i := fun t i x =>
    (hQp t i (A t x)).trans (hAp t i x)
  have hMk : ∀ t m, KeepsSlot (shellExtend (M t)) m ∧ KeepsSlot (shellExtend (M t)⁻¹) m := by
    intro t m
    obtain ⟨μ, hμ⟩ := exists_chartMap (M t) (hMp t (.inr m))
    have key : ∀ (N : Shell ≃ₜ Shell) (μ : Ball ≃ₜ Ball),
        (∀ z, N (piecePoint (.inr m, z)) = piecePoint (.inr m, μ z)) →
          KeepsSlot (shellExtend N) m := fun N μ hN e he => by
      refine ⟨μ ⟨e, mem_closedBall_zero_iff.2 he⟩, mem_closedBall_zero_iff.1 (μ _).2,
        fun h => Homeomorph.norm_apply_closedBall_eq_one μ _ h, ?_⟩
      rw [shellExtend_of_mem _ (slotPoint_mem m he).2]
      exact congrArg Subtype.val (hN ⟨e, mem_closedBall_zero_iff.2 he⟩)
    refine ⟨key _ μ hμ, key _ μ.symm fun z => (M t).symm_apply_eq.2 ?_⟩
    rw [hμ, μ.apply_symm_apply]
  have hRF : ∀ x, M 1 (R x) = F x := fun x => by
    rw [hMdef, Homeomorph.mul_apply, hend]
    exact (Q 1).apply_symm_apply (F x)
  have hpoint : ∀ m e, ‖e‖ ≤ 1 →
      shellExtend R (slotPoint m e, -1) = (slotPoint (next m) (halfTurn swap e), -1) :=
    fun m e he => by
    rw [shellExtend_of_mem _ (slotPoint_mem m he).2]
    exact congrArg Subtype.val (hR (.inr m) ⟨e, mem_closedBall_zero_iff.2 he⟩)
  have hRhalf : ∀ b (x : Shell),
      (R x : ℂ × ℝ) ∈ coneHalf (xor b swap) ↔ (x : ℂ × ℝ) ∈ coneHalf b := fun b x => by
    obtain ⟨⟨i, z⟩, rfl⟩ := surjective_piecePoint x
    rw [hR]
    rcases i with c | m
    · have hx := (sideHoles_eq_inter Finset.univ c).subset (piecePoint_mem (.inl c) z)
      have hy := (sideHoles_eq_inter _ _).subset (piecePoint_mem (π (.inl c)) (φ (.inl c) z))
      rcases eq_or_ne b c with rfl | hbc
      · exact iff_of_true hy.1 hx.1
      obtain rfl : b = !c := by cases b <;> cases c <;> simp at hbc ⊢
      have hn : xor (!c) swap = !(xor c swap) := by cases c <;> cases swap <;> rfl
      constructor <;> intro h
      · have h1 := norm_eq_one_of_node (S := Finset.univ) (b := xor c swap) (z := φ (.inl c) z)
          (.inl (hn ▸ h))
        have h2 := Homeomorph.norm_apply_closedBall_eq_one (φ (.inl c)).symm _ h1
        rw [Homeomorph.symm_apply_apply] at h2
        refine ((sideHoles_eq_inter _ _).subset ((hPp (.inl (!c)) _).1 ?_)).1
        rw [hsphere _ _ h2]
        exact (sideHoles_eq_inter _ _).symm.subset ⟨h, hy.2⟩
      · have h1 := norm_eq_one_of_node (S := Finset.univ) (b := c) (z := z) (.inl h)
        rw [← hsphere _ _ h1]
        exact ((sideHoles_eq_inter _ _).subset ((hPp (.inl (!c)) _).2
          ((sideHoles_eq_inter _ _).symm.subset ⟨h, hx.2⟩))).1
    · exact (slotPoint_mem_half_iff (next m) (mem_closedBall_zero_iff.1 (halfTurnBall swap z).2) _
        ).trans ((by rw [show ((halfTurnBall swap z : Ball) : ℂ) = halfTurn swap z from rfl,
          halfTurn_im] : _ ↔ _).trans
            (slotPoint_mem_half_iff m (mem_closedBall_zero_iff.1 z.2) b).symm)
  have hface : ∀ b, BijOn (shellExtend R) (coneHalf b) (coneHalf (xor b swap)) := fun b => by
    refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · rw [shellExtend_of_mem _ (coneHalf_subset b hx)]
      exact (hRhalf b ⟨x, _⟩).2 hx
    · rw [shellExtend_of_mem _ (coneHalf_subset b hx),
        shellExtend_of_mem _ (coneHalf_subset b hy)] at e
      exact congrArg Subtype.val (R.injective (Subtype.ext e))
    · obtain ⟨x, hx⟩ := R.surjective ⟨y, coneHalf_subset _ hy⟩
      refine ⟨x, (hRhalf b x).1 (by rw [hx]; exact hy), ?_⟩
      rw [shellExtend_of_mem _ x.2]
      exact congrArg Subtype.val hx
  -- the map of the plane
  set plane : ℝ × ℝ → ℝ × ℝ := fun p => invFunOn (usedNodeCoord ∅ (xor true swap)) (nodePatch ∅)
    (shellExtend R (usedNodeCoord ∅ true p)) with hplane
  have himg : ∀ p ∈ nodePatch ∅, shellExtend R (usedNodeCoord ∅ true p) ∈
      usedNodeCoord ∅ (xor true swap) '' nodePatch ∅ := fun p hp => by
    rw [(bijOn_nodeCoord_half _).image_eq]
    exact (hface true).mapsTo ((bijOn_nodeCoord_half true).mapsTo hp)
  have hpl : ∀ p ∈ nodePatch ∅, plane p ∈ nodePatch ∅ ∧
      usedNodeCoord ∅ (xor true swap) (plane p) = shellExtend R (usedNodeCoord ∅ true p) :=
    fun p hp => ⟨invFunOn_mem (himg p hp), invFunOn_eq (himg p hp)⟩
  have hfb : xor false swap = !(xor true swap) := by cases swap <;> rfl
  have hboth : ∀ b, ∀ p ∈ nodePatch ∅,
      shellExtend R (usedNodeCoord ∅ b p) = usedNodeCoord ∅ (xor b swap) (plane p) := by
    intro b p hp
    cases b
    swap
    · exact ((hpl p hp).2).symm
    by_cases hu : p ∈ nodePatch Finset.univ
    · obtain ⟨z, hz, rfl⟩ := (bijOn_nodeChart Finset.univ).surjOn hu
      set w := φ (.inl true) ⟨z, hz⟩
      have hw : nodeChart Finset.univ w ∈ nodePatch Finset.univ :=
        (bijOn_nodeChart _).mapsTo w.2
      have key : ∀ c, shellExtend R (usedNodeCoord ∅ c (nodeChart Finset.univ z)) =
          usedNodeCoord ∅ (xor c swap) (nodeChart Finset.univ w) := fun c => by
        rw [← usedNodeCoord_eq hu, ← usedNodeCoord_eq hw, shellExtend_of_mem _
          (coneHalf_subset c (((sideHoles_eq_inter _ _).subset
            ((bijOn_usedNodeCoord _ c).mapsTo hu)).1))]
        exact congrArg Subtype.val (hR (.inl c) ⟨z, hz⟩)
      rw [key false, (bijOn_nodeCoord_half (xor true swap)).injOn (hpl _ hp).1
        (nodePatch_subset _ hw) ((hpl _ hp).2.trans (key true))]
    · obtain ⟨m, hm⟩ : ∃ m, usedNodeCoord ∅ true p ∈ slotOpenDisc m := by
        by_contra! h
        exact hu ((mem_nodePatch_iff_holes hp true).2
          ⟨coneHalf_subset _ ((bijOn_nodeCoord_half true).mapsTo hp), fun m _ => h m⟩)
      obtain ⟨e, he, hpe⟩ := mem_slotOpenDisc_iff.1 hm
      have h1 := (hpl p hp).2
      rw [hpe, hpoint m e he.le] at h1
      rw [show usedNodeCoord ∅ false p = (slotPoint m (starRingEnd ℂ e), -1) from
          usedNodeCoord_conj hp he.le hpe, hpoint m _ (by rw [Complex.norm_conj]; exact he.le),
        hfb, usedNodeCoord_conj (hpl p hp).1 (by rw [norm_halfTurn]; exact he.le) h1,
        halfTurn_conj]
  have hhole : ∀ m (x : Shell), (R x : ℂ × ℝ) ∈ slotOpenDisc (next m) ↔
      (x : ℂ × ℝ) ∈ slotOpenDisc m := fun m x => by
    constructor <;> intro h
    · obtain ⟨d, hd, hx⟩ := mem_slotOpenDisc_iff.1 h
      have hd' : ‖halfTurn swap d‖ < 1 := by rwa [norm_halfTurn]
      refine mem_slotOpenDisc_iff.2 ⟨halfTurn swap d, hd', ?_⟩
      have h2 := hpoint m _ hd'.le
      rw [halfTurn_halfTurn, shellExtend_of_mem _ (slotPoint_mem m hd'.le).2, ← hx] at h2
      exact congrArg Subtype.val (R.injective (Subtype.ext h2)).symm
    · obtain ⟨d, hd, hx⟩ := mem_slotOpenDisc_iff.1 h
      have h2 := hpoint m d hd.le
      rw [← hx, shellExtend_of_mem _ x.2] at h2
      exact mem_slotOpenDisc_iff.2 ⟨_, by rwa [norm_halfTurn], h2⟩
  have hnode : ∀ (S : Finset (Fin 4)), ∀ p ∈ nodePatch ∅,
      (plane p ∈ nodePatch (S.image next) ↔ p ∈ nodePatch S) := fun S p hp => by
    rw [mem_nodePatch_iff_holes (hpl p hp).1 (xor true swap), (hpl p hp).2,
      mem_nodePatch_iff_holes hp true]
    have hx := coneHalf_subset _ ((bijOn_nodeCoord_half true).mapsTo hp)
    rw [shellExtend_of_mem _ hx]
    simp only [slotHoles, mem_ofPred_eq, hx, Subtype.coe_prop, true_and, Finset.forall_mem_image]
    exact forall₂_congr fun m _ => not_congr (hhole m _)
  have hbij : ∀ S : Finset (Fin 4), BijOn plane (nodePatch S) (nodePatch (S.image next)) := by
    intro S
    refine ⟨fun p hp => (hnode S p (nodePatch_subset S hp)).2 hp, fun p hp q hq e => ?_,
      fun y hy => ?_⟩
    · have h1 := (hpl p (nodePatch_subset S hp)).2
      rw [e, (hpl q (nodePatch_subset S hq)).2] at h1
      exact (bijOn_nodeCoord_half true).injOn (nodePatch_subset S hp) (nodePatch_subset S hq)
        ((hface true).injOn ((bijOn_nodeCoord_half true).mapsTo (nodePatch_subset S hp))
          ((bijOn_nodeCoord_half true).mapsTo (nodePatch_subset S hq)) h1.symm)
    · obtain ⟨x, hx, hxy⟩ := (hface true).surjOn
        ((bijOn_nodeCoord_half (xor true swap)).mapsTo (nodePatch_subset _ hy))
      obtain ⟨p, hp, rfl⟩ := (bijOn_nodeCoord_half true).surjOn hx
      have e : plane p = y := (bijOn_nodeCoord_half _).injOn (hpl p hp).1 (nodePatch_subset _ hy)
        ((hpl p hp).2.trans hxy)
      exact ⟨p, (hnode S p hp).1 (by rw [e]; exact hy), e⟩
  refine ⟨{
    face := shellExtend R, faceInv := shellExtend R⁻¹,
    isotopy := fun t x => C.isotopy t (shellExtend (M (τ t)) x),
    isotopyInv := fun t x => shellExtend (M (τ t))⁻¹ (C.isotopyInv t x),
    mapsTo_face := mapsTo_shellExtend R, mapsTo_faceInv := mapsTo_shellExtend R⁻¹,
    faceInv_face := leftInvOn_shellExtend R,
    face_faceInv := by simpa using leftInvOn_shellExtend R⁻¹,
    continuousOn_face := continuousOn_shellExtend R,
    continuousOn_faceInv := continuousOn_shellExtend R⁻¹,
    bijOn_half := hface,
    face_slot := fun m e he => ⟨_, norm_halfTurn swap e, hpoint m e he⟩,
    mapsTo_isotopy := fun t => (C.mapsTo_isotopy t).comp (mapsTo_shellExtend _),
    mapsTo_isotopyInv := fun t => (mapsTo_shellExtend _).comp (C.mapsTo_isotopyInv t),
    isotopyInv_isotopy := fun t x hx => by
      dsimp only
      rw [C.isotopyInv_isotopy t (mapsTo_shellExtend _ hx)]
      exact leftInvOn_shellExtend _ hx,
    isotopy_isotopyInv := fun t x hx => by
      have h := leftInvOn_shellExtend (M (τ t))⁻¹ (C.mapsTo_isotopyInv t hx)
      rw [inv_inv] at h
      dsimp only
      rw [h]
      exact C.isotopy_isotopyInv t hx,
    continuousOn_isotopy := C.continuousOn_isotopy.comp
      (continuousOn_fst.prodMk (continuousOn_shellExtend_family hMc))
      (fun p hp => ⟨trivial, mapsTo_shellExtend _ hp.2⟩),
    continuousOn_isotopyInv :=
      (continuousOn_shellExtend_family (F := fun u => (M u)⁻¹)
        (continuous_family_inv (F := M) hMc)).comp
        (continuousOn_fst.prodMk C.continuousOn_isotopyInv)
        (fun p hp => ⟨trivial, C.mapsTo_isotopyInv p.1 hp.2⟩),
    isotopy_zero := fun x hx => ?_,
    isotopy_one := fun x hx => ?_,
    keepsSlot := fun t m => ⟨fun e he => ?_, fun e he => ?_⟩,
    angle := C.angle, continuous_angle := C.continuous_angle, angle_zero := C.angle_zero,
    angle_one := C.angle_one,
    isotopy_angle := fun m t ht => ?_,
    plane := plane,
    continuousOn_plane := ?_,
    bijOn_plane := hbij,
    face_coord := fun S b p hp => ?_,
    face_point := hpoint,
    plane_foot := fun S m hm a ha => ?_ }⟩
  · rw [show τ 0 = 0 from projIcc_left _, shellExtend_of_mem _ hx, hMdef, Homeomorph.mul_apply,
      hA0, hQ0]
    exact C.isotopy_zero x hx
  · rw [show τ 1 = 1 from projIcc_right _, C.isotopy_one _ (mapsTo_shellExtend _ hx),
      shellExtend_of_mem _ hx, shellExtend_of_mem _ hx]
    refine congrArg twist ?_
    have h := hRF (R⁻¹ ⟨x, hx⟩)
    rw [show R (R⁻¹ ⟨x, hx⟩) = ⟨x, hx⟩ from R.apply_symm_apply _] at h
    rw [h, hF, C.faceInv_face (R⁻¹ ⟨x, hx⟩).2]
  · obtain ⟨e₁, h1, h2, h3⟩ := (hMk (τ t) m).1 e he
    obtain ⟨e₂, h4, h5, h6⟩ := (C.keepsSlot t m).1 e₁ h1
    exact ⟨e₂, h4, fun h => h5 (h2 h), by dsimp only; rw [h3, h6]⟩
  · obtain ⟨e₁, h1, h2, h3⟩ := (C.keepsSlot t m).2 e he
    obtain ⟨e₂, h4, h5, h6⟩ := (hMk (τ t) m).2 e₁ h1
    exact ⟨e₂, h4, fun h => h5 (h2 h), by dsimp only; rw [h3, h6]⟩
  · let u : Circ := ⟨1, by simp⟩
    have h : M (τ t) (piecePoint (.inr m, rimBall u)) = piecePoint (.inr m, rimBall u) := by
      rw [hMdef, Homeomorph.mul_apply, hAfix _ _ _ (norm_rimBall u), hQk,
        (hks _ _ u).2.2 (by simp [u])]
    have h' : shellExtend (M (τ t)) (slotPoint m 1, -1) = (slotPoint m 1, -1) := by
      rw [shellExtend_of_mem _ (slotPoint_mem m (e := 1) (by simp)).2]
      exact congrArg Subtype.val h
    rw [h']
    exact C.isotopy_angle m t ht
  · have hc : IsCompact (nodePatch ∅) := by
      rw [← (bijOn_nodeChart ∅).image_eq]
      exact (isCompact_closedBall (0 : ℂ) 1).image (continuous_nodeChart ∅)
    exact (Jordan.continuousOn_invFunOn hc (continuous_usedNodeCoord ∅ _).continuousOn
      (bijOn_nodeCoord_half _).injOn).comp ((continuousOn_shellExtend R).comp
        (continuous_usedNodeCoord ∅ true).continuousOn
        fun p hp => coneHalf_subset _ ((bijOn_nodeCoord_half true).mapsTo hp)) himg
  · rw [usedNodeCoord_eq hp, usedNodeCoord_eq ((hbij S).mapsTo hp)]
    exact hboth b p (nodePatch_subset S hp)
  · obtain ⟨hmem, hval⟩ := usedNodeCoord_foot hm ha true
    have hm' : next m ∈ S.image next := Finset.mem_image_of_mem _ hm
    obtain ⟨hmem', hval'⟩ := usedNodeCoord_foot hm'
      (a := cond swap (-a) a) (by cases swap <;> simp [ha]) (xor true swap)
    refine (bijOn_usedNodeCoord _ (xor true swap)).injOn ((hbij S).mapsTo hmem) hmem' ?_
    rw [hval', usedNodeCoord_eq ((hbij S).mapsTo hmem), (hpl _ (nodePatch_subset S hmem)).2,
      ← usedNodeCoord_eq hmem, hval, hpoint m _ (by
        rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
        simp only [sideSign, cond_true, one_mul]
        rw [Real.mul_self_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one a).2 ha))]
        linarith)]
    cases swap <;> simp [halfTurn, sideSign, slotPoint]

theorem exp_shiftTurn (m : Fin 4) :
    Complex.exp (((if m = 0 then 2 * Real.pi else 0 : ℝ) : ℂ) * Complex.I) = halfTurn false 1 := by
  split_ifs <;> simp [halfTurn]

/-- **The match of nodes of the shift.** -/
theorem nonempty_shiftMatch :
    Nonempty (NodeMatch shiftTwist (· + 1) false fun m => if m = 0 then 2 * Real.pi else 0) :=
  nonempty_shiftCut.some.nonempty_nodeMatch
    ⟨fun a b h => by simpa using h, fun m => ⟨m - 1, by simp⟩⟩ bijOn_shiftTwist.injOn
    (fun m _ he => shiftTwist_slot m he) exp_shiftTurn

end Canon.CraneYetter

end
