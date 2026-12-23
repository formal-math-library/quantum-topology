/-
The picture of the pairing with equidistant ports and side vectors on its bands.
-/
import Canon.Bridge.Proofs.CGP.Graph.Realisation
import Canon.Homfly.GraphBasis.Proofs.Pairing.Picture
import Canon.Homfly.GraphBasis.Proofs.Pairing.Ports

/-!
# The realisation of the picture

The ports of the picture are equidistant and its curves run straight across the bases, so the
squares need no reparametrisation.  The side vectors have normal coordinate zero and point to the
left of the directed velocity in the drawing.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.pictureRealisation`: the realisation.

## Main results

* `SkeinStructure.GraphBasis.Pairing.pictureRealisation_left`: its sides point to the left.
-/

open scoped ContDiff Topology Manifold
open RibbonGraphB Set CategoryTheory MonoidalCategory
open DGGPR.Spanning (legPlace rowObj legPlace_mem_Ioo strictMono_legPlace)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} {G : ℕ}

/-- The number of places on a coupon. -/
theorem length_portList (G n : ℕ) : (portList G n).length = n + 2 * G := by
  simp [portList, List.length_flatten, List.map_ofFn, Function.comp_def, mul_comm]

/-- The ports are the equidistant places, in their order. -/
theorem portList_eq_ofFn (G n : ℕ) : portList G n = List.ofFn (legPlace (n + 2 * G)) := by
  have h1 := sortedLT_portList G n
  have h2 : (List.ofFn (legPlace (n + 2 * G))).SortedLT :=
    List.sortedLT_ofFn_iff.2 (strictMono_legPlace _)
  refine List.Perm.eq_of_pairwise' ((List.sortedLT_iff_pairwise.1 h1).imp le_of_lt)
    ((List.sortedLT_iff_pairwise.1 h2).imp le_of_lt) ?_
  refine (List.subperm_of_subset h1.nodup fun x hx => ?_).perm_of_length_le
    (by simp [length_portList])
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact List.mem_ofFn.2 ⟨_, rfl⟩
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.1 h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact List.mem_ofFn.2 ⟨_, rfl⟩

/-- A leg of the picture is attached at its equidistant place. -/
theorem isLegAt_portAt (row : List (C × Bool)) (ℓ : (pictureGraph G row).Leg) :
    IsLegAt (pictureCurve G row.length ((pictureGraph G row).legEnd ℓ).1)
      (pictureNormal G row.length ((pictureGraph G row).legEnd ℓ).1)
      (pictureSquare G ℓ.coupon) ((pictureGraph G row).legEnd ℓ).2 ℓ.top (portAt ℓ).1 := by
  have key : ∀ (b : Fin 2) (top : Bool), List.Forall₂
      (fun (p : Fin (row.length + (G + G)) × Bool) x =>
        IsLegAt (pictureCurve G row.length p.1) (pictureNormal G row.length p.1)
          (pictureSquare G b) p.2 top x)
      ((pictureGraph G row).legs b top)
      (List.ofFn fun k : Fin ((pictureGraph G row).legs b top).length =>
        ((k : ℝ) + 1) / (((pictureGraph G row).legs b top).length + 1)) := by
    intro b top
    have conv : ∀ L : List (Fin (row.length + (G + G)) × Bool), L.length = row.length + 2 * G →
        (List.ofFn fun k : Fin L.length => ((k : ℝ) + 1) / ((L.length : ℝ) + 1)) =
          portList G row.length := fun L hL => by
      rw [portList_eq_ofFn]
      refine List.ext_getElem (by simp [hL]) fun k h₁ h₂ => ?_
      simp [legPlace, hL]
    by_cases h₀ : b = 0 ∧ top = true
    · obtain ⟨rfl, rfl⟩ := h₀
      rw [legs_pictureGraph_lower]
      have h := forall₂_legList (G := G) (n := row.length) (e := false)
        (f := pictureLeg row.length G) (g := pictureLoop row.length G)
        (P := fun p x => IsLegAt (pictureCurve G row.length p.1) (pictureNormal G row.length p.1)
          (pictureSquare G 0) p.2 true x)
        isLegAt_pictureSquare_lower.1 fun j e => isLegAt_pictureSquare_lower.2 j e
      rwa [conv _ (h.length_eq.trans (length_portList G _))]
    · by_cases h₁ : b = 1 ∧ top = false
      · obtain ⟨rfl, rfl⟩ := h₁
        rw [legs_pictureGraph_upper]
        have h := forall₂_legList (G := G) (n := row.length) (e := true)
          (f := pictureLeg row.length G) (g := pictureHook row.length G)
          (P := fun p x => IsLegAt (pictureCurve G row.length p.1) (pictureNormal G row.length p.1)
            (pictureSquare G 1) p.2 false x)
          isLegAt_pictureSquare_upper.1 fun j e => isLegAt_pictureSquare_upper.2 j e
        rwa [conv _ (h.length_eq.trans (length_portList G _))]
      · simp [pictureGraph, h₀, h₁]
  have h := (List.forall₂_iff_get.1 (key ℓ.coupon ℓ.top)).2 ℓ.idx ℓ.idx.2 (by simp)
  simpa [portAt, legEnd] using h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (row : List (C × Bool)) (l m : Fin G → C) (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l))
  (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C) {c : ℝ}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The sign of the velocity of a ribbon is that of its direction. -/
theorem velocitySign_eq_outward (r : Fin (row.length + (G + G))) :
    velocitySign (G := G) (fun i => (row.get i).2) r = outward ((pictureGraph G row).dir r) := by
  induction r using pictureRibbon_cases with
  | hleg i => simp [velocitySign, pictureCases_leg]
  | hloop j => simp [velocitySign, pictureCases_loop, outward]
  | hhook j => simp [velocitySign, pictureCases_hook, outward]

variable (hc : c ∈ Icc (0 : ℝ) 1)

/-- The directed velocity of the picture. -/
theorem dirVel_pictureDiagram (r : Fin (row.length + (G + G))) (s : ℝ) :
    (pictureDiagram G row l m φ ψ c hc).dirVel r s =
      tiltLinear G c (pictureVelocity G (fun i => (row.get i).2) r s) := by
  rw [pictureVelocity, velocitySign_eq_outward, map_smul]
  exact congrArg (_ • ·)
    (deriv_tiltCube_comp ((contDiff_pictureCurve r).differentiable (by simp) s))

/-- The place of a leg on its base is that of its port. -/
theorem legX_pictureDiagram (ℓ : (pictureGraph G row).Leg) :
    (pictureDiagram G row l m φ ψ c hc).legX ℓ = (portAt ℓ).1 := by
  set D := pictureDiagram G row l m φ ψ c hc
  have h1 : tiltCube G c (pictureCurve G row.length ((pictureGraph G row).legEnd ℓ).1
      (level ((pictureGraph G row).legEnd ℓ).2)) =
        tiltCube G c (pictureSquare G ℓ.coupon (D.legBase ℓ)) := D.strand_legEnd ℓ
  rw [(isLegAt_portAt row ℓ).1] at h1
  exact (congrArg Prod.fst (pictureSquare_injective (portAt_mem ℓ)
    (D.legBase_mem_unitSquare ℓ) (injective_tiltCube G c h1)).2).symm

/-- The squares of the picture are straight. -/
theorem isSquareShear_pictureDiagram :
    (pictureDiagram G row l m φ ψ c hc).IsSquareShear fun _ q => q.1 where
  contDiff _ := contDiff_fst
  side _ _ := ⟨rfl, rfl⟩
  pos _ p _ := by simp [fderiv_fst]
  port ℓ := (legX_pictureDiagram row l m φ ψ hc ℓ).symm
  slope ℓ := by
    obtain ⟨a, ha⟩ := exists_deriv_pictureCurve_level (G := G) (n := row.length)
      ((pictureGraph G row).legEnd ℓ).1 ((pictureGraph G row).legEnd ℓ).2
    have key : ∀ (r : Fin (row.length + (G + G))) (s : ℝ) (b : Fin 2) (q : ℝ × ℝ),
        deriv (pictureCurve G row.length r) s = (0, a, 0) →
        deriv (fun t => tiltCube G c (pictureCurve G row.length r t)) s =
          (10 * a) • fderiv ℝ (fun q => tiltCube G c (pictureSquare G b q)) q (0, 1) := by
      intro r s b q h
      rw [deriv_tiltCube_comp ((contDiff_pictureCurve _).differentiable (by simp) _),
        fderiv_tiltCube_comp ((contDiff_pictureSquare _).differentiable (by simp) _), ← map_smul]
      refine congrArg _ (h.trans ?_)
      rw [fderiv_pictureSquare]
      simp
      ring
    exact ⟨10 * a, key _ _ _ _ ha⟩

/-- The gain of the side vectors. -/
def sideGain (hc' : IsSmallTilt G c) (n : ℕ) : ℝ := (exists_sideGain (n := n) hc').choose

/-- The gain is positive and large enough along every hook. -/
theorem sideGain_spec (hc' : IsSmallTilt G c) (n : ℕ) :
    0 < sideGain hc' n ∧ ∀ j : Fin G, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < sideGain hc' n * (deriv (hook G n j) s).1 ^ 2 + (deriv (hook G n j) s).2.1 *
        ((deriv (hook G n j) s).2.1 + c * (deriv (hook G n j) s).2.2) :=
  (exists_sideGain (n := n) hc').choose_spec

variable (hc' : IsSmallTilt G c)

/-- The side vectors make positive frames with the velocity and the framing. -/
theorem side_pos_aux (r : Fin (row.length + (G + G))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < det3 ((pictureDiagram G row l m φ ψ c hc).dirVel r s)
      (tiltLinear G c (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s))
      ((pictureDiagram G row l m φ ψ c hc).framing r s) := by
  rw [dirVel_pictureDiagram]
  show 0 < det3 _ _ (tiltLinear G c (pictureNormal G row.length r s))
  rw [det3_map]
  exact mul_pos (det3_tiltLinear_pos G c)
    (det3_pictureSide_pos hc' _ (sideGain_spec hc' _).1 r hs)

/-- At the ports the side vectors are along the bases. -/
theorem side_leg_aux (ℓ : (pictureGraph G row).Leg) : ∃ b > (0 : ℝ),
    tiltLinear G c (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2)
      ((pictureGraph G row).legEnd ℓ).1 (level ((pictureGraph G row).legEnd ℓ).2)) =
      b • Diagram.baseSide (pictureDiagram G row l m φ ψ c hc) (fun _ q => q.1) ℓ := by
  obtain ⟨b, hb, e⟩ : ∃ b > (0 : ℝ), (pictureDiagram G row l m φ ψ c hc).dirVel
      ((pictureGraph G row).legEnd ℓ).1 (level ((pictureGraph G row).legEnd ℓ).2) =
        (legSign (pictureGraph G row) ℓ * b) • fderiv ℝ
          (fun q : ℝ × ℝ => tiltCube G c (pictureSquare G ℓ.coupon (q.1, q.2))) (portAt ℓ) (0, 1) :=
    (isSquareShear_pictureDiagram row l m φ ψ hc).dirVel_leg ℓ
  have hR : 0 < couponRight G + 3 / 4 := by linarith [(couponRight_mem G).1]
  have hd : ∀ v : ℝ × ℝ, fderiv ℝ
      (fun q : ℝ × ℝ => tiltCube G c (pictureSquare G ℓ.coupon (q.1, q.2))) (portAt ℓ) v =
        tiltLinear G c ((couponRight G + 3 / 4) * v.1, v.2 / 10, 0) := fun v => by
    rw [fderiv_tiltCube_comp ((contDiff_pictureSquare _).differentiable (by simp) _),
      fderiv_pictureSquare]
  rw [dirVel_pictureDiagram, hd, ← map_smul] at e
  replace e := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) (injective_tiltLinear G c e)
  simp at e
  refine ⟨b / (10 * (couponRight G + 3 / 4)), by positivity, ?_⟩
  show _ = _ • (-legSign (pictureGraph G row) ℓ) • fderiv ℝ
    (fun q : ℝ × ℝ => tiltCube G c (pictureSquare G ℓ.coupon (q.1, q.2))) (portAt ℓ) (1, 0)
  rw [hd, pictureSide_level, ← map_smul, ← map_smul]
  refine congrArg _ ?_
  simp only [mul_one, zero_div, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, and_true]
  refine (congrArg Neg.neg e).trans ?_
  have : couponRight G * 4 + 3 ≠ 0 := by linarith
  field_simp

/-- **The realisation of the picture.** -/
def pictureRealisation : (pictureDiagram G row l m φ ψ c hc).Realisation where
  g _ q := q.1
  side r s := tiltLinear G c
    (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s)
  isSquareShear := isSquareShear_pictureDiagram row l m φ ψ hc
  side_contDiff r := (tiltLinear G c).contDiff.comp (contDiff_pictureSide _ _ _ r)
  side_periodic _ h := nomatch h
  side_pos r _ hs := side_pos_aux row l m φ ψ hc hc' r hs
  side_leg ℓ := side_leg_aux row l m φ ψ hc hc' ℓ

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The sides point to the left**: read in space a side vector has normal coordinate zero, and
in the drawing it is on the left of the directed velocity. -/
theorem pictureRealisation_left (r : Fin (row.length + (G + G))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s).2.2 = 0 ∧
      0 < (pictureVelocity G (fun i => (row.get i).2) r s).1 *
          (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s).2.1 -
        ((pictureVelocity G (fun i => (row.get i).2) r s).2.1 +
            c * (pictureVelocity G (fun i => (row.get i).2) r s).2.2) *
          (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s).1 :=
  pictureSide_left hc' _ (sideGain_spec hc' _).1 (sideGain_spec hc' _).2 r hs

end SkeinStructure.GraphBasis.Pairing

end
