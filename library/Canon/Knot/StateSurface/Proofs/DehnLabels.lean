/-
Dehn labels of an adequate code with no meridian power at any slot.
-/
import Canon.Knot.StateSurface.Proofs.BandRuns
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Group

/-!
# Dehn labels and the meridians of all slots

`Canon.UnorientedDiagram.IsPlanar.exists_dehnLabels` labels the faces of a planar adequate code so
that the meridian of the slot `1` at each crossing reads outside the group of the state surface.
The same amalgamated group does this at every slot, and so for every component of a link, also one
that passes only through slots of the other kind. Nor is the quotient of the faces at two bands
which leave a side for linked circles in that group.

## Main results

* `SkeinStructure.StateSurface.exists_dehnLabels`
* `SkeinStructure.StateSurface.exists_dehnLabels_linked`
-/

noncomputable section

open Canon Canon.UnorientedDiagram

namespace SkeinStructure.StateSurface

variable {D : UnorientedDiagram}

/-- At every slot the two faces beside it, between the two sides of its edge, and the two sides
alone lie outside the bands of the cover. -/
theorem notMem_range_surfaceMaps (hD : D.IsPlanar) (hA : D.IsAAdequate)
    (x : Fin D.numCrossings × Fin 4) :
    betweenSides (D.side x) ((FreeGroup.of (D.leftFace Finset.univ x))⁻¹ *
        FreeGroup.of (D.leftFace Finset.univ (D.edge x))) (D.side (D.edge x)) ∉
        (D.surfaceMaps false).range ∧
      betweenSides (D.side (D.edge x)) (1 : FreeGroup (D.SurfaceLetter true)) (D.side x) ∉
        (D.surfaceMaps true).range := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, L, y, hz, hy, hjoin, hn, hv⟩ :=
      hD.exists_run_of_mem_range hA (side_edge_ne x).symm h
    refine side_edge_ne x (hD.pathsInject hA Finset.univ x (z :: L) (D.edge x)
      (List.cons_ne_nil _ _) ((hjoin.congr_right hy).congr_left hz.symm) hn
      (fun w _ => Finset.mem_univ _) (circleAt_edge x).symm ?_).1.symm
    rw [reading_eq_runValue, show runValue D.faceStep (z :: L) = _ from hv]
    simp
  · obtain ⟨z, L, y, -, -, hjoin, hn, hv⟩ := hD.exists_run_of_mem_range hA (side_edge_ne x) h
    exact hjoin.runValue_crossingStep_ne_one hn (List.cons_ne_nil _ _) hv

/-- Values given on the sides become, by a function on the faces of the state without bands, one
value on each circle. -/
theorem exists_circleFrame (hD : D.IsPlanar) {G : Type*} [Group G] (τ : D.Side → G) :
    ∃ u : D.GluedFace ∅ → G, ∀ x y, D.circleAt x = D.circleAt y →
      u (D.leftFace ∅ x) * (τ (D.side x))⁻¹ = u (D.leftFace ∅ y) * (τ (D.side y))⁻¹ := by
  classical
  let slot : {v // ∃ x, D.circleAt x = v} → Fin D.numCrossings × Fin 4 := fun v => v.2.choose
  have hslot : ∀ v, D.circleAt (slot v) = v.1 := fun v => v.2.choose_spec
  choose ψ hψ using fun v => hD.exists_sidePotential (D.side (slot v))
  have : Fintype {v // ∃ x, D.circleAt x = v} := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := exists_potential_of_separated (fun v => Quotient.mk _ (slot v))
    (fun v => D.leftFace ∅ (slot v)) ψ
    (fun v h => by simpa [h, side_edge_ne] using hψ v (slot v))
    (fun v w hw => by
      have hne : D.circleAt (slot w) ≠ D.circleAt (slot v) := fun h =>
        hw (Subtype.ext ((hslot w).symm.trans (h.trans (hslot v))))
      have h := hψ v (slot w)
      rw [if_neg fun hs => hne (circleAt_eq_of_side_eq hs),
        if_neg fun hs => hne ((circleAt_edge _).symm.trans (circleAt_eq_of_side_eq hs))] at h
      linarith)
    (fun v => (τ (D.side (D.edge (slot v))))⁻¹ * τ (D.side (slot v))) Finset.univ
  let f := fun x => u (D.leftFace ∅ x) * (τ (D.side x))⁻¹
  have hside : ∀ x y, D.side x = D.side y → f x = f y := fun x y h => by
    simp only [f, h, leftFace_eq_of_side_eq h fun z _ _ => Finset.notMem_empty _]
  have hrep : ∀ x, f x = f (slot ⟨D.circleAt x, x, rfl⟩) := fun x => by
    set v : {v // ∃ x, D.circleAt x = v} := ⟨D.circleAt x, x, rfl⟩
    have hedge : f (D.edge (slot v)) = f (slot v) := by
      simp only [f, hu v (Finset.mem_univ _), leftFace_eq_edge ∅ (D.edge (slot v)), D.edge_edge]
      group
    rcases circleAt_eq_iff.1 (hslot v) with h | h
    exacts [hside _ _ h, (hside _ _ h).trans hedge]
  refine ⟨u, fun x y h => ?_⟩
  show f x = f y
  rw [hrep x, hrep y]
  simp only [h]

/-- Two faces on a side at bands with different far circles, linked avoiding their own, give
between that side and itself a value outside the bands of the cover. -/
theorem notMem_range_surfaceMaps_of_linked (hD : D.IsPlanar) (hA : D.IsAAdequate)
    {a b : Fin D.numCrossings × Fin 4} (ha : D.FacesBand a) (hb : D.FacesBand b)
    (hab : D.side a = D.side b)
    (hfar : D.circleAt (D.arcPartner true a) ≠ D.circleAt (D.arcPartner true b))
    (hl : Linked Finset.univ (D.circleAt a) (D.arcPartner true a) (D.arcPartner true b)) :
    betweenSides (D.side a) ((FreeGroup.of (D.leftFace Finset.univ a))⁻¹ *
        FreeGroup.of (D.leftFace Finset.univ b)) (D.side a) ∉ (D.surfaceMaps false).range := by
  classical
  set g : FreeGroup (D.GluedFace Finset.univ) := (FreeGroup.of (D.leftFace Finset.univ a))⁻¹ *
    FreeGroup.of (D.leftFace Finset.univ b) with hgdef
  have hg : g ≠ 1 := fun h => leftFace_ne_of_linked hD hA ha hb (Finset.mem_univ _)
    (Finset.mem_univ _) hab (fun e => hfar (by rw [e])) hl
    (FreeGroup.of_injective (inv_mul_eq_one.1 h))
  rintro ⟨v, hv⟩
  rw [← FreeGroup.mk_toWord (x := v), surfaceMaps_mk] at hv
  have hne : v.toWord.map D.coverSlot ≠ [] := by
    intro he
    rw [he] at hv
    refine hg (FreeGroup.map_injective (Sum.inl_injective (β := D.Side)) ?_)
    simp only [bandsValue, betweenSides, List.map_nil, List.prod_nil] at hv
    rw [map_one]
    exact conj_eq_one_iff.1 hv.symm
  have hn := noBacktrack_map_coverSlot (D := D) (L := v.toWord) FreeGroup.isReduced_toWord
  obtain ⟨x, L, y, hL, hx, hy, hj, hr⟩ := exists_run_of_bandsValue_eq
    (hD.noTrivialRun hA false) hne hn (fun h => absurd h hg) hv
  refine reading_ne_one_of_linked hD hA ha hb (Finset.mem_univ _) (Finset.mem_univ _) hab hfar hl
    (L := x :: L) ((SidesJoin.congr_right (hL ▸ hj) (hy.trans hab)).congr_left hx.symm) (hL ▸ hn)
    (fun _ _ => Finset.mem_univ _) ?_
  rw [reading_eq_runValue, show runValue D.faceStep (x :: L) = g from hL ▸ hr, hgdef]
  group

/-- **Dehn labels.** A planar adequate code has labels of its faces in a group that satisfy Dehn's
relation and read the crossings, between frames at the circles, as free generators, such that at
no slot a non-zero power of the meridian is, at the circle there, a word in these generators, and
neither is the quotient of the faces at two bands leaving a side for linked circles. -/
theorem exists_dehnLabels_linked (hD : D.IsPlanar) (hA : D.IsAAdequate) :
    ∃ (G : Type) (_ : Group G) (R κ : Fin D.numCrossings × Fin 4 → G)
      (ι : FreeGroup (Fin D.numCrossings) →* G), Function.Injective ι ∧
      (∀ x, R (D.turn (D.edge x)) = R x) ∧
      (∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹) ∧
      (∀ x y, D.circleAt x = D.circleAt y → κ x = κ y) ∧
      (∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹) ∧
      (∀ x (j : ℤ) w, j ≠ 0 →
        ((R (D.turn x))⁻¹ * R x) ^ j ≠ κ x * ι w * (κ x)⁻¹) ∧
      ∀ a b, D.FacesBand a → D.FacesBand b → D.side a = D.side b →
        D.circleAt (D.arcPartner true a) ≠ D.circleAt (D.arcPartner true b) →
        Linked Finset.univ (D.circleAt a) (D.arcPartner true a) (D.arcPartner true b) →
        ∀ w, (R (D.turn a))⁻¹ * R (D.turn b) ≠ κ a * ι w * (κ a)⁻¹ := by
  classical
  let φ := D.surfaceMaps
  have hφ := hD.surfaceMaps_injective hA
  let G := Monoid.PushoutI φ
  let inF : FreeGroup (D.SurfaceLetter false ⊕ D.Side) →* G := Monoid.PushoutI.of (φ := φ) false
  let inT : FreeGroup (D.SurfaceLetter true ⊕ D.Side) →* G := Monoid.PushoutI.of (φ := φ) true
  let face : D.GluedFace Finset.univ → G := fun p => inF (FreeGroup.of (Sum.inl p))
  let left : D.Side → G := fun s => inT (FreeGroup.of (Sum.inr s))
  let τ : D.Side → G := fun s => (left s)⁻¹ * inF (FreeGroup.of (Sum.inr s))
  let ι : FreeGroup (Fin D.numCrossings) →* G := inT.comp (FreeGroup.map Sum.inl)
  obtain ⟨u, hκ⟩ := exists_circleFrame hD τ
  let κ : Fin D.numCrossings × Fin 4 → G := fun x => u (D.leftFace ∅ x) * (τ (D.side x))⁻¹
  let R : Fin D.numCrossings × Fin 4 → G := fun x =>
    face (Quotient.mk _ x) * (u (Quotient.mk _ x))⁻¹
  -- passing a band from one frame to the other reads its crossing
  have hband : ∀ x, τ (D.side x) * (face (D.leftFace _ x))⁻¹ *
      face (D.leftFace _ (D.arcPartner true x)) * (τ (D.side (D.arcPartner true x)))⁻¹ =
        ι (D.crossingStep x) := fun x => by
    obtain ⟨l, hl⟩ := exists_coverSlot x
    have h : ∀ P, Monoid.PushoutI.of (φ := φ) P (bandValue (D.surfaceStep P) x) =
        Monoid.PushoutI.base φ (FreeGroup.mk [l]) := fun P => by
      rw [← Monoid.PushoutI.of_apply_eq_base φ P]
      exact congrArg _ (by rw [surfaceMaps_mk]; simp [bandsValue, hl])
    let σ : D.Side → G := fun s => inF (FreeGroup.of (Sum.inr s))
    let p := D.arcPartner true x
    have e : σ (D.side x) * ((face (D.leftFace _ x))⁻¹ * face (D.leftFace _ p)) *
        (σ (D.side p))⁻¹ =
          left (D.side x) * ι (D.crossingStep x) * (left (D.side p))⁻¹ := by
      have e' := (h false).trans (h true).symm
      simp only [bandValue, betweenSides, surfaceStep, faceStep, map_mul, map_inv,
        FreeGroup.map.of] at e'
      exact e'
    calc
      _ = (left (D.side x))⁻¹ * (σ (D.side x) * ((face (D.leftFace _ x))⁻¹ *
            face (D.leftFace _ p)) * (σ (D.side p))⁻¹) * left (D.side p) := by
        simp only [τ, σ, p]
        group
      _ = _ := by
        rw [e]
        group
  have hframe : ∀ x, u (D.leftFace ∅ x) = κ x * τ (D.side x) := fun x =>
    (inv_mul_cancel_right _ _).symm
  -- the meridian at a slot, conjugated, is a product of elements outside the amalgamated group
  have hmer : ∀ x, (R (D.turn x))⁻¹ * R x = κ x * (left (D.side x))⁻¹ *
      (inF (betweenSides (D.side x) ((FreeGroup.of (D.leftFace Finset.univ x))⁻¹ *
          FreeGroup.of (D.leftFace Finset.univ (D.edge x))) (D.side (D.edge x))) *
        inT (betweenSides (D.side (D.edge x)) 1 (D.side x))) *
      (κ x * (left (D.side x))⁻¹)⁻¹ := fun x => by
    have hr : ∀ S, (Quotient.mk _ x : D.GluedFace S) = D.leftFace S (D.edge x) := fun S =>
      (mk_turn_edge x).symm
    have e : u (D.leftFace ∅ (D.edge x)) = κ x * τ (D.side (D.edge x)) := by
      rw [hframe]
      exact congrArg (· * _) (hκ (D.edge x) x (circleAt_edge x))
    simp only [R, hr]
    show (face (D.leftFace _ x) * (u (D.leftFace ∅ x))⁻¹)⁻¹ * _ = _
    rw [hframe x, e]
    simp only [τ, left, face, betweenSides, map_mul, map_inv, map_one, mul_one, FreeGroup.map.of]
    group
  -- at a band the two frames differ by its crossing
  have hcross : ∀ x, κ (D.arcPartner true x) * (ι (D.crossingStep x))⁻¹ * (κ x)⁻¹ =
      (R (D.turn (D.arcPartner true x)))⁻¹ * R (D.turn x) := fun x => by
    rw [← hband]
    simp only [κ, R]
    show _ = (face (D.leftFace _ (D.arcPartner true x)) *
      (u (D.leftFace ∅ (D.arcPartner true x)))⁻¹)⁻¹ *
      (face (D.leftFace _ x) * (u (D.leftFace ∅ x))⁻¹)
    group
  have h0 : ∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹ :=
    fun c => by simpa [turn, arcPartner_true_apply, crossingStep, FreeGroup.of] using
      (hcross (c, 0)).symm
  refine ⟨G, inferInstance, R, κ, ι,
    (Monoid.PushoutI.of_injective hφ true).comp (FreeGroup.map_injective Sum.inl_injective),
    fun x => by simp only [R, mk_turn_edge], fun c => ?_, hκ, h0, fun x j w hj h => ?_,
    fun a b ha hb hab hfar hl w h => ?_⟩
  · have h2 : (R (c, 3))⁻¹ * R (c, 2) = (R (c, 0))⁻¹ * R (c, 1) := by
      rw [h0, show κ (c, 0) = κ (c, 1) from
          hκ _ _ (by simpa [arcPartner_false_apply] using (circleAt_arcPartner (c, 0)).symm),
        show κ (c, 3) = κ (c, 2) from
          hκ _ _ (by simpa [arcPartner_false_apply] using circleAt_arcPartner (c, 2))]
      simpa [turn, arcPartner_true_apply, crossingStep, FreeGroup.of] using (hcross (c, 1)).symm
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h2, mul_inv_cancel_left]
  swap
  · have hκab : κ b = κ a := hκ b a (circleAt_eq_of_side_eq hab.symm)
    let g : FreeGroup (D.GluedFace Finset.univ) := (FreeGroup.of (D.leftFace Finset.univ a))⁻¹ *
      FreeGroup.of (D.leftFace Finset.univ b)
    have e : (R (D.turn a))⁻¹ * R (D.turn b) = κ a * (left (D.side a))⁻¹ *
        inF (betweenSides (D.side a) g (D.side a)) * left (D.side a) * (κ a)⁻¹ := by
      show (face (D.leftFace _ a) * (u (D.leftFace ∅ a))⁻¹)⁻¹ *
        (face (D.leftFace _ b) * (u (D.leftFace ∅ b))⁻¹) = _
      rw [hframe a, hframe b, hκab, ← hab]
      simp only [τ, left, face, g, betweenSides, map_mul, map_inv, FreeGroup.map.of]
      group
    have e' : inF (betweenSides (D.side a) g (D.side a)) =
        inT (betweenSides (D.side a) w (D.side a)) := by
      calc inF (betweenSides (D.side a) g (D.side a))
          = left (D.side a) * (κ a)⁻¹ * ((R (D.turn a))⁻¹ * R (D.turn b)) * κ a *
              (left (D.side a))⁻¹ := by rw [e]; group
        _ = left (D.side a) * ι w * (left (D.side a))⁻¹ := by rw [h]; group
        _ = _ := by simp only [left, ι, betweenSides, map_mul, map_inv, MonoidHom.comp_apply]
    obtain ⟨z, hz⟩ : inF (betweenSides (D.side a) g (D.side a)) ∈
        (Monoid.PushoutI.base φ).range := by
      rw [← Monoid.PushoutI.inf_of_range_eq_base_range hφ (i := false) (j := true) (by decide)]
      exact ⟨⟨_, rfl⟩, e' ▸ ⟨_, rfl⟩⟩
    exact notMem_range_surfaceMaps_of_linked hD hA ha hb hab hfar hl
      ⟨z, Monoid.PushoutI.of_injective hφ false
        ((Monoid.PushoutI.of_apply_eq_base φ false z).trans hz)⟩
  obtain ⟨ha, hb⟩ := notMem_range_surfaceMaps hD hA x
  set a : FreeGroup (D.SurfaceLetter false ⊕ D.Side) := betweenSides (D.side x)
    ((FreeGroup.of (D.leftFace Finset.univ x))⁻¹ *
      FreeGroup.of (D.leftFace Finset.univ (D.edge x))) (D.side (D.edge x))
  set b : FreeGroup (D.SurfaceLetter true ⊕ D.Side) := betweenSides (D.side (D.edge x)) 1 (D.side x)
  let g : G := inF a * inT b
  let v : G := κ x * (left (D.side x))⁻¹
  have hv : (R (D.turn x))⁻¹ * R x = v * g * v⁻¹ := hmer x
  rw [hv] at h
  replace h : v * g ^ j * v⁻¹ = κ x * ι w * (κ x)⁻¹ := conj_zpow.symm.trans h
  have hg : g ^ j = inT (FreeGroup.of (Sum.inr (D.side x)) * FreeGroup.map Sum.inl w *
      (FreeGroup.of (Sum.inr (D.side x)))⁻¹) := by
    rw [map_mul, map_mul, map_inv]
    show g ^ j = left (D.side x) * ι w * (left (D.side x))⁻¹
    calc g ^ j = v⁻¹ * (v * g ^ j * v⁻¹) * v := by group
      _ = _ := by rw [h]; simp only [v]; group
  obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
  all_goals
    rcases m with _ | m
    · simp at hj
  · rw [zpow_natCast] at hg
    exact Monoid.PushoutI.pow_ne_of hφ (by decide) ha hb m _ hg
  · rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, ← map_inv] at hg
    exact Monoid.PushoutI.pow_ne_of hφ (by decide) ha hb m _ hg

/-- The Dehn labels with the meridians of all slots alone. -/
theorem exists_dehnLabels (hD : D.IsPlanar) (hA : D.IsAAdequate) :
    ∃ (G : Type) (_ : Group G) (R κ : Fin D.numCrossings × Fin 4 → G)
      (ι : FreeGroup (Fin D.numCrossings) →* G), Function.Injective ι ∧
      (∀ x, R (D.turn (D.edge x)) = R x) ∧
      (∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹) ∧
      (∀ x y, D.circleAt x = D.circleAt y → κ x = κ y) ∧
      (∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹) ∧
      ∀ x (j : ℤ) w, j ≠ 0 →
        ((R (D.turn x))⁻¹ * R x) ^ j ≠ κ x * ι w * (κ x)⁻¹ := by
  obtain ⟨G, hG, R, κ, ι, h1, h2, h3, h4, h5, h6, -⟩ := exists_dehnLabels_linked hD hA
  exact ⟨G, hG, R, κ, ι, h1, h2, h3, h4, h5, h6⟩

end SkeinStructure.StateSurface

end
