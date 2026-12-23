/-
A homeomorphism of the boundary of a cone less slot discs as a slot symmetry.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Tori.Agree
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockMirror

/-!
# Faces and slot symmetries

The coordinates of a used picture put a face onto the boundary of the cone less the open discs of
the used slots, the circles of the slots coming from the rims.  A homeomorphism of the boundary
less these discs that keeps each circle extends, by cones over the circles, to a symmetry of the
boundary keeping the slots.

## Main results

* `Canon.CraneYetter.exists_isSlotSymmetry_of_holes`: the extension.
* `Canon.CraneYetter.UsedPicture.exists_faceHomeomorph`: the face as a boundary less discs.
* `Canon.CraneYetter.UsedPicture.mem_rim_of_slotCircle`: the circles come from the rims.
* `Canon.CraneYetter.mirrorHoles`: the mirror between boundaries less mirrored discs.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open SphereThree

variable {S : Finset (Fin 4)} {m : Fin 4}

/-- In one disc the trace of a homeomorphism on the circle extends by the cone over it. -/
theorem exists_coneDiscs (hm : m ∈ S) (φ : slotHoles S ≃ₜ slotHoles S)
    (hφ : ∀ x, (φ x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m) :
    ∃ D D' : slotDisc m → slotDisc m, Continuous D ∧ Continuous D' ∧ LeftInverse D' D ∧
      LeftInverse D D' ∧ (∀ (x : slotDisc m) (hx : (x : ℂ × ℝ) ∈ slotHoles S),
        (D x : ℂ × ℝ) = φ ⟨x, hx⟩) ∧
      ∀ (x : slotDisc m) (hx : (x : ℂ × ℝ) ∈ slotHoles S), (D' x : ℂ × ℝ) = φ.symm ⟨x, hx⟩ := by
  have hφ' : ∀ x, (φ.symm x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m := fun x => by
    rw [← hφ, φ.apply_symm_apply]
  let pt : sphere (0 : ℂ) 1 → slotHoles S := fun u => ⟨(slotPoint m u, -1),
    slotCircle_subset_holes m (mem_slotCircle_iff.2 ⟨u, mem_sphere_zero_iff_norm.1 u.2, rfl⟩)⟩
  have hpt : ∀ u, (pt u : ℂ × ℝ) ∈ slotCircle m := fun u =>
    mem_slotCircle_iff.2 ⟨u, mem_sphere_zero_iff_norm.1 u.2, rfl⟩
  have hptc : Continuous pt := ((continuous_slotPoint m).comp continuous_subtype_val).subtype_mk _
  have hcoord : ∀ x ∈ slotCircle m, slotCoord m x ∈ sphere (0 : ℂ) 1 := fun x hx => by
    obtain ⟨e, he, rfl⟩ := mem_slotCircle_iff.1 hx
    rw [slotCoord_slotPoint, mem_sphere_zero_iff_norm, he]
  -- the trace of a homeomorphism on the circle
  let tr : ∀ ψ : slotHoles S ≃ₜ slotHoles S,
      (∀ x, (ψ x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m) →
      sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun ψ hψ u =>
    ⟨slotCoord m (ψ (pt u)), hcoord _ ((hψ _).2 (hpt u))⟩
  have htr : ∀ ψ hψ u, pt (tr ψ hψ u) = ψ (pt u) := fun ψ hψ u =>
    Subtype.ext (slotPoint_slotCoord (slotCircle_subset m ((hψ _).2 (hpt u))))
  have hinj : Injective pt := fun u v h =>
    Subtype.ext (slotPoint_injective m (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).1)
  have htrc : ∀ ψ hψ, Continuous (tr ψ hψ) := fun ψ hψ =>
    ((continuous_slotCoord m).comp
      (continuous_subtype_val.comp (ψ.continuous.comp hptc))).subtype_mk _
  let k : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := tr φ hφ
      invFun := tr φ.symm hφ'
      left_inv := fun u => hinj (by rw [htr φ.symm hφ', htr φ hφ, φ.symm_apply_apply])
      right_inv := fun u => hinj (by rw [htr φ hφ, htr φ.symm hφ', φ.apply_symm_apply])
      continuous_toFun := htrc φ hφ
      continuous_invFun := htrc φ.symm hφ' }
  let e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := Homeomorph.SphereCone.coneHomeomorph k
  let q : slotDisc m → closedBall (0 : ℂ) 1 := fun x =>
    ⟨slotCoord m x, mem_closedBall_zero_iff.2 (norm_slotCoord_le x.2)⟩
  let r : closedBall (0 : ℂ) 1 → slotDisc m := fun z =>
    ⟨(slotPoint m z, -1), mem_slotDisc_iff.2 ⟨z, mem_closedBall_zero_iff.1 z.2, rfl⟩⟩
  have hqr : ∀ z, q (r z) = z := fun z => Subtype.ext (slotCoord_slotPoint m z)
  have hrq : ∀ x, r (q x) = x := fun x => Subtype.ext (slotPoint_slotCoord x.2)
  have hqc : Continuous q := ((continuous_slotCoord m).comp continuous_subtype_val).subtype_mk _
  have hrc : Continuous r := ((continuous_slotPoint m).comp continuous_subtype_val).subtype_mk _
  refine ⟨fun x => r (e (q x)), fun x => r (e.symm (q x)), hrc.comp (e.continuous.comp hqc),
    hrc.comp (e.symm.continuous.comp hqc), fun x => by simp [hqr, hrq],
    fun x => by simp [hqr, hrq], fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have hc := mem_slotCircle_of_mem_holes hm hx x.2
    set u : sphere (0 : ℂ) 1 := ⟨slotCoord m x, hcoord _ hc⟩ with hu
    have hpu : pt u = ⟨x, hx⟩ := Subtype.ext (slotPoint_slotCoord x.2)
    have hu1 : ‖slotCoord m x‖ = 1 := mem_sphere_zero_iff_norm.1 (hcoord _ hc)
  · show (slotPoint m (Homeomorph.SphereCone.cone k (slotCoord m x)), (-1 : ℝ)) = _
    rw [Homeomorph.SphereCone.cone_of_norm_eq_one _ hu1, ← hpu, ← htr φ hφ]
    rfl
  · show (slotPoint m (Homeomorph.SphereCone.cone k.symm (slotCoord m x)), (-1 : ℝ)) = _
    rw [Homeomorph.SphereCone.cone_of_norm_eq_one _ hu1, ← hpu, ← htr φ.symm hφ']
    rfl

/-- **A homeomorphism off the discs that keeps each circle extends to a symmetry.** -/
theorem exists_isSlotSymmetry_of_holes (φ : slotHoles S ≃ₜ slotHoles S)
    (hφ : ∀ m ∈ S, ∀ x, (φ x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m) :
    ∃ g g', IsSlotSymmetry S g g' ∧ ∀ x : slotHoles S, g x = φ x := by
  classical
  choose D D' hD hD' hl hr hDφ hD'φ using fun m : S => exists_coneDiscs m.2 φ (hφ m m.2)
  obtain ⟨K, hKc, hKd, hKh⟩ := exists_glued_family (fun _ => φ) (φ.continuous.comp continuous_snd)
    (fun m p => D m p.2) (fun m => (hD m).comp continuous_snd) fun m _ x hx => hDφ m x hx
  obtain ⟨L, hLc, hLd, hLh⟩ := exists_glued_family (fun _ => φ.symm)
    (φ.symm.continuous.comp continuous_snd)
    (fun m p => D' m p.2) (fun m => (hD' m).comp continuous_snd) fun m _ x hx => hD'φ m x hx
  have hcover : ∀ x : coneBoundaryModel false,
      (∃ m : S, (x : ℂ × ℝ) ∈ slotDisc m) ∨ (x : ℂ × ℝ) ∈ slotHoles S :=
    fun x => or_iff_not_imp_left.2 fun hd =>
      ⟨x.2, fun m hm hn => hd ⟨⟨m, hm⟩, slotOpenDisc_subset m hn⟩⟩
  have hLK : ∀ x, L 0 (K 0 x) = x := fun x => Subtype.ext <| by
    rcases hcover x with ⟨m, hm⟩ | hx
    · have e := hKd 0 x m hm
      have hmem : (K 0 x : ℂ × ℝ) ∈ slotDisc m := e ▸ Subtype.coe_prop _
      rw [hLd 0 _ m hmem,
        show (⟨(K 0 x : ℂ × ℝ), hmem⟩ : slotDisc m) = D m ⟨x, hm⟩ from Subtype.ext e, hl m]
    · have e := hKh 0 x hx
      have hmem : (K 0 x : ℂ × ℝ) ∈ slotHoles S := e ▸ Subtype.coe_prop _
      rw [hLh 0 _ hmem,
        show (⟨(K 0 x : ℂ × ℝ), hmem⟩ : slotHoles S) = φ ⟨x, hx⟩ from Subtype.ext e,
        φ.symm_apply_apply]
  have hKL : ∀ x, K 0 (L 0 x) = x := fun x => Subtype.ext <| by
    rcases hcover x with ⟨m, hm⟩ | hx
    · have e := hLd 0 x m hm
      have hmem : (L 0 x : ℂ × ℝ) ∈ slotDisc m := e ▸ Subtype.coe_prop _
      rw [hKd 0 _ m hmem,
        show (⟨(L 0 x : ℂ × ℝ), hmem⟩ : slotDisc m) = D' m ⟨x, hm⟩ from Subtype.ext e, hr m]
    · have e := hLh 0 x hx
      have hmem : (L 0 x : ℂ × ℝ) ∈ slotHoles S := e ▸ Subtype.coe_prop _
      rw [hKh 0 _ hmem,
        show (⟨(L 0 x : ℂ × ℝ), hmem⟩ : slotHoles S) = φ.symm ⟨x, hx⟩ from Subtype.ext e,
        φ.apply_symm_apply]
  let ext : (coneBoundaryModel false → coneBoundaryModel false) → ℂ × ℝ → ℂ × ℝ :=
    fun f x => if hx : x ∈ coneBoundaryModel false then f ⟨x, hx⟩ else x
  have hext : ∀ f (x : coneBoundaryModel false), ext f x = f x := fun f x => dif_pos x.2
  have hcont : ∀ f, Continuous f → ContinuousOn (ext f) (coneBoundaryModel false) := fun f hf => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hf).congr fun x => (hext f x).symm
  have hmaps : ∀ f, MapsTo (ext f) (coneBoundaryModel false) (coneBoundaryModel false) :=
    fun f x hx => by rw [hext f ⟨x, hx⟩]; exact Subtype.coe_prop _
  have hat : ∀ {F : unitInterval → coneBoundaryModel false → coneBoundaryModel false},
      (Continuous fun p : unitInterval × coneBoundaryModel false => F p.1 p.2) →
      Continuous (F 0) := fun hF => hF.comp (continuous_const.prodMk continuous_id)
  refine ⟨ext (K 0), ext (L 0), ⟨hmaps _, hmaps _, fun x hx => ?_, fun x hx => ?_,
    hcont _ (hat hKc), hcont _ (hat hLc), fun m hm => ⟨?_, ?_⟩⟩, fun x => ?_⟩
  · rw [hext _ ⟨x, hx⟩, hext, hLK]
  · rw [hext _ ⟨x, hx⟩, hext, hKL]
  · refine keepsSlot_of_mapsTo (fun x hx => ?_) fun x hx => ?_
    · rw [hext _ ⟨x, slotDisc_mem_cone hx⟩, hKd 0 _ ⟨m, hm⟩ hx]
      exact Subtype.coe_prop _
    · rw [hext _ ⟨x, slotDisc_mem_cone (slotCircle_subset m hx)⟩,
        hKh 0 _ (slotCircle_subset_holes m hx)]
      exact (hφ m hm _).2 hx
  · refine keepsSlot_of_mapsTo (fun x hx => ?_) fun x hx => ?_
    · rw [hext _ ⟨x, slotDisc_mem_cone hx⟩, hLd 0 _ ⟨m, hm⟩ hx]
      exact Subtype.coe_prop _
    · rw [hext _ ⟨x, slotDisc_mem_cone (slotCircle_subset m hx)⟩,
        hLh 0 _ (slotCircle_subset_holes m hx), ← hφ m hm, φ.apply_symm_apply]
      exact hx
  · rw [hext _ ⟨x, x.2.1⟩, hKh 0 _ x.2]

/-! ### The mirror -/

theorem fingerMirror_mem_cone {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false) :
    fingerMirror x ∈ coneBoundaryModel false := by
  simpa [coneBoundaryModel, norm_fingerMirror] using hx

theorem fingerMirror_mem_slotDisc {x : ℂ × ℝ} (hx : x ∈ slotDisc m) :
    fingerMirror x ∈ slotDisc m.rev := by
  obtain ⟨e, he, rfl⟩ := mem_slotDisc_iff.1 hx
  exact mem_slotDisc_iff.2 ⟨_, by simpa using he, fingerMirror_slotPoint m e⟩

theorem fingerMirror_mem_slotCircle {x : ℂ × ℝ} (hx : x ∈ slotCircle m) :
    fingerMirror x ∈ slotCircle m.rev := by
  obtain ⟨e, he, rfl⟩ := mem_slotCircle_iff.1 hx
  exact mem_slotCircle_iff.2 ⟨_, by simpa using he, fingerMirror_slotPoint m e⟩

theorem fingerMirror_mem_slotCircle_iff {x : ℂ × ℝ} :
    fingerMirror x ∈ slotCircle m ↔ x ∈ slotCircle m.rev := by
  refine ⟨fun h => ?_, fun h => by simpa using fingerMirror_mem_slotCircle h⟩
  simpa [fingerMirror_fingerMirror] using fingerMirror_mem_slotCircle h

theorem fingerMirror_mem_slotHoles {T : Finset (Fin 4)} (hT : ∀ n, n ∈ T ↔ n.rev ∈ S) {x : ℂ × ℝ}
    (hx : x ∈ slotHoles T) : fingerMirror x ∈ slotHoles S := by
  refine ⟨fingerMirror_mem_cone hx.1, fun m hm hn => hx.2 m.rev ((hT _).2 (by simpa using hm)) ?_⟩
  have hd := fingerMirror_mem_slotDisc (slotOpenDisc_subset m hn)
  rw [fingerMirror_fingerMirror] at hd
  refine ⟨hd.1, lt_of_le_of_ne hd.2 fun he => hn.2.ne ?_⟩
  exact (fingerMirror_mem_slotCircle_iff.2 (show x ∈ slotCircle m.rev from ⟨hd.1, he⟩)).2

/-- The mirror between the boundaries less mirrored discs. -/
def mirrorHoles {T : Finset (Fin 4)} (hT : ∀ n, n ∈ T ↔ n.rev ∈ S) :
    slotHoles T ≃ₜ slotHoles S where
  toFun x := ⟨fingerMirror x, fingerMirror_mem_slotHoles hT x.2⟩
  invFun x := ⟨fingerMirror x,
    fingerMirror_mem_slotHoles (S := T) (fun n => by rw [hT, Fin.rev_rev]) x.2⟩
  left_inv x := Subtype.ext (fingerMirror_fingerMirror _)
  right_inv x := Subtype.ext (fingerMirror_fingerMirror _)
  continuous_toFun := by unfold fingerMirror; fun_prop
  continuous_invFun := by unfold fingerMirror; fun_prop

@[simp]
theorem coe_mirrorHoles {T : Finset (Fin 4)} (hT : ∀ n, n ∈ T ↔ n.rev ∈ S) (x : slotHoles T) :
    (mirrorHoles hT x : ℂ × ℝ) = fingerMirror x :=
  rfl

/-! ### The face of a picture -/

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*} [TopologicalSpace X]
  {A : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
  {angle : Fin 10 → X → Circle} {k : Fin 5}

/-- A point of the disc of a slot in the bottom is in the tube of the arc ending there. -/
theorem fingerPoint_slotPoint_eq {j : Fin 10} {up : Bool} (he : B.endAt j up = (k, m)) (e : ℂ) :
    fingerPoint k (slotPoint m e, -1) =
      ribbonTube (B.arc j) (uprightParam up (24 - 1 / 16), slotFlip up e) := by
  rw [ribbonTube_upright B j up (by norm_num), he]
  ext i
  cases up <;> fin_cases i <;> simp [fingerPoint, slotPoint, slotFlip, strandShift] <;> ring

/-- A point of a face on the circle of a slot is on the rim of the arc ending there. -/
theorem UsedPicture.mem_rim_of_slotCircle (P : UsedPicture B K J A face coord rim angle)
    (hk : k ∈ K) {j : Fin 10} (hj : j ∈ J) {up : Bool} (he : B.endAt j up = (k, m)) {y : X}
    (hy : y ∈ A ∩ face k) (hc : coord k y ∈ slotCircle m) : y ∈ rim j := by
  obtain ⟨e, he1, hc⟩ := mem_slotCircle_iff.1 hc
  refine (P.mem_rim_iff j hj y hy.1).2
    ⟨(uprightParam up (24 - 1 / 16), slotFlip up e), by rw [norm_slotFlip, he1], ?_, ?_⟩
  · rw [← fingerPoint_slotPoint_eq he e]
    norm_num [fingerPoint]
  · rw [P.picture_face k hk y hy, hc, fingerPoint_slotPoint_eq he e]

/-- The coordinates at a finger keep off the open discs of the used slots there. -/
theorem UsedPicture.coord_mem_slotHoles (P : UsedPicture B K J A face coord rim angle) (hk : k ∈ K)
    (hS : ∀ m ∈ S, ∃ j ∈ J, ∃ up, B.endAt j up = (k, m)) {y : X} (hy : y ∈ A ∩ face k) :
    coord k y ∈ slotHoles S := by
  refine ⟨?_, fun m hm hn => ?_⟩
  · have h := (P.mem_face_iff k hk y hy.1).1 hy.2
    rw [P.picture_face k hk y hy, modelConeBoundary,
      toSphereThree_injective.mem_set_image, (fingerPoint_injective k).mem_set_image] at h
    exact h
  · obtain ⟨j, hj, up, he⟩ := hS m hm
    obtain ⟨e, he1, hc⟩ := mem_slotDisc_iff.1 (slotOpenDisc_subset m hn)
    have he2 : ‖e‖ < 1 := he1.lt_of_ne fun e1 =>
      hn.2.ne (hc ▸ (mem_slotCircle_iff.2 ⟨e, e1, rfl⟩ : (slotPoint m e, -1) ∈ slotCircle m)).2
    have h : P.picture y ∈ P.picture '' A := mem_image_of_mem _ hy.1
    rw [P.image_picture] at h
    refine h ⟨_, .inr ⟨?_, j, hj, (uprightParam up (24 - 1 / 16), slotFlip up e),
      by rw [norm_slotFlip]; exact he2, (fingerPoint_slotPoint_eq he e).symm⟩, ?_⟩
    · norm_num [fingerPoint]
    · rw [P.picture_face k hk y hy, hc]

/-- **The face of a picture is the boundary of the cone less the open discs of its slots.** -/
theorem UsedPicture.exists_faceHomeomorph [T2Space X]
    (P : UsedPicture B K J A face coord rim angle) (hA : IsCompact A) (hk : k ∈ K)
    (hsub : face k ⊆ A) (hS : ∀ m ∈ S, ∃ j ∈ J, ∃ up, B.endAt j up = (k, m))
    (hsurj : slotHoles S ⊆ coord k '' face k) :
    ∃ e : face k ≃ₜ slotHoles S, ∀ y, (e y : ℂ × ℝ) = coord k y := by
  have hcl : IsClosed (toSphereThree '' modelConeBoundary k) :=
    ((isCompact_coneBoundaryModel_false.image (fingerChart k).continuous).image
      continuous_toSphereThree).isClosed
  have hface : IsCompact (face k) := by
    rw [show face k = A ∩ P.picture ⁻¹' (toSphereThree '' modelConeBoundary k) from
      Set.ext fun y => ⟨fun h => ⟨hsub h, (P.mem_face_iff k hk y (hsub h)).1 h⟩,
        fun h => (P.mem_face_iff k hk y h.1).2 h.2⟩]
    exact hA.of_isClosed_subset (P.continuousOn_picture.preimage_isClosed_of_isClosed hA.isClosed
      hcl) inter_subset_left
  have : CompactSpace (face k) := isCompact_iff_compactSpace.1 hface
  have hc : ContinuousOn (coord k) (face k) := by
    refine (((fingerChart k).symm.continuous.comp_continuousOn
      (continuousOn_ofSphereThree.comp (P.continuousOn_picture.mono hsub) fun y hy => ?_)).congr
        fun y hy => ?_)
    · rw [P.picture_face k hk y ⟨hsub hy, hy⟩]
      exact toSphereThree_ne_northPole _
    · simp only [comp_apply]
      rw [P.picture_face k hk y ⟨hsub hy, hy⟩, ofSphereThree_toSphereThree]
      exact ((fingerChart k).symm_apply_apply (coord k y)).symm
  let f : face k → slotHoles S := fun y =>
    ⟨coord k y, P.coord_mem_slotHoles hk hS ⟨hsub y.2, y.2⟩⟩
  have hf : Bijective f := by
    refine ⟨fun y z h => Subtype.ext (P.injOn_picture (hsub y.2) (hsub z.2) ?_), fun x => ?_⟩
    · rw [P.picture_face k hk y ⟨hsub y.2, y.2⟩, P.picture_face k hk z ⟨hsub z.2, z.2⟩,
        show coord k y = coord k z from congrArg Subtype.val h]
    · obtain ⟨y, hy, e⟩ := hsurj x.2
      exact ⟨⟨y, hy⟩, Subtype.ext e⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _), fun y => rfl⟩

/-- Two faces of a picture do not meet. -/
theorem UsedPicture.eq_of_mem_faces (P : UsedPicture B K J A face coord rim angle) {l : Fin 5}
    (hk : k ∈ K) (hl : l ∈ K) {y : X} (hy : y ∈ A) (hyk : y ∈ face k) (hyl : y ∈ face l) :
    k = l := by
  have h1 := (P.mem_face_iff k hk y hy).1 hyk
  have h2 := (P.mem_face_iff l hl y hy).1 hyl
  rw [P.picture_face k hk y ⟨hy, hyk⟩, modelConeBoundary, toSphereThree_injective.mem_set_image,
    (fingerPoint_injective k).mem_set_image] at h1
  rw [P.picture_face k hk y ⟨hy, hyk⟩, modelConeBoundary,
    toSphereThree_injective.mem_set_image] at h2
  obtain ⟨x, hx, e⟩ := h2
  have key : ∀ (i : Fin 5) {u : ℂ × ℝ}, u ∈ coneBoundaryModel false →
      |fingerPoint i u 0 - 16 * (i : ℕ)| ≤ 1 := fun i u hu => by
    have := (Complex.abs_re_le_norm u.1).trans (coneModel_bounds (.inr hu)).1
    simp [fingerPoint, abs_mul]
    linarith
  exact finger_unique (key k h1) (e ▸ key l hx)

end Canon.CraneYetter

end
