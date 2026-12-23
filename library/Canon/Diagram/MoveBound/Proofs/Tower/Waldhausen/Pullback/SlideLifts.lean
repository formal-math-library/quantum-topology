/-
Slide walks between the images of twins lift to the cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceBinding
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts

/-!
# Lifts of slide walks

On the first side a chain of slides is a walk of middles, which lifts to the triangulated surface
and from there by walks of band vertices to the cut, with the same value.  The other side follows
by the walks of the twins.  Every crossed edge is reached by slides from the image of twins.

## Main results

* `LowDimensionalTopology.Tower.IsSurfaceBinding.exists_slideLifts`: **slide walks between twins lift, and
  reach every crossed edge.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s j w : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
  {X : Set (EuclideanSpace ℝ (Fin 3))}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  {G : Type} [Group G] {σ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → G}
  {T : Finset (Finset (Fin (d.1 + 1) → ℝ))} {R : Finset (Finset (Fin (dY.1 + 1) → ℝ))}
  {κ : (Fin (dY.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
  {A A' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1)}
  {F : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
  {π : (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → List (Fin (dY.1 + 1) → ℝ)}

/-- Twins lie over the surface. -/
theorem IsPulledCut.mem_band_of_isTwin (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {a a' : Fin (d₁.1 + 1)} (ha : (a : ℕ) ∈ d₁.2.flatten) (ha' : (a' : ℕ) ∈ d₁.2.flatten)
    (hne : a ≠ a') (htw : IsTwin q a a') : q (Pi.single a 1) ∈ placedBand Vd x {0} := by
  by_contra hn
  refine hne ?_
  have h := hU.injOn_collapse ⟨single_mem_tetrahedraSpace ha, hn⟩
    ⟨single_mem_tetrahedraSpace ha', show q _ ∉ _ from htw ▸ hn⟩ htw
  by_contra hab
  simpa [hab] using congrFun h a

/-- A twin on the first side is a band vertex of that side. -/
theorem IsPulledCut.single_mem_endSheet_of_pos
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {a a' : Fin (d₁.1 + 1)} (ha : (a : ℕ) ∈ d₁.2.flatten) (ha' : (a' : ℕ) ∈ d₁.2.flatten)
    (hne : a ≠ a') (htw : IsTwin q a a') (hpos : pos (f₁ a) (f₁ a')) :
    (Pi.single a 1 : Fin (d₁.1 + 1) → ℝ) ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos := by
  have hq := hU.mem_band_of_isTwin ha ha' hne htw
  refine ⟨single_mem_tetrahedraSpace ha, hq, fun c c' hc hnc hc' htc => ?_⟩
  obtain rfl : c = a := by
    by_contra h
    simp [h] at hc
  rwa [← hU.twin_unique ha hq ha' hne htw hc' hnc htc]

namespace IsSurfaceBinding

variable (hB : IsSurfaceBinding w dY d Vd (placedBand Vd x {0}) d₁ q f₁ π₁ pos σ T R κ A A' F π)
  (hcover : (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0})
  (htetra : ∀ t ∈ T, ∃ u : Fin (tetraList d).length, ∀ z ∈ t, ∀ i, z i ≠ 0 → i ∈ range (Vd u))
include hB hcover htetra

/-- Over a walk of the surface there is a walk of band vertices with the value of its image. -/
theorem exists_sheetLift :
    ∀ {v : List (Fin (d.1 + 1) → ℝ)} {z z' : Fin (d.1 + 1) → ℝ}, v.head? = some z →
      v.getLast? = some z' → v.IsChain (fun p r => triangleFill T p p r) →
      z ∈ placedBand Vd x {0} →
      ∃ M : List (Fin (d₁.1 + 1)), M.head? = some (A z) ∧ M.getLast? = some (A z') ∧
        M.IsChain (fun i i' => listFace d₁ i i i') ∧
        (∀ c ∈ M, q (Pi.single c 1) ∈ placedBand Vd x {0}) ∧
        walkProd (fun i i' => walkProd σ (π₁ i i')) M =
          walkProd (fun p r => walkProd σ ((π p r).map fun e => (κ e).1)) v
  | [], _, _, h, _, _, _ => by simp at h
  | [p], z, z', h, h', _, hz => by
    obtain rfl : p = z := by simpa using h
    obtain rfl : p = z' := by simpa using h'
    refine ⟨[A p], rfl, rfl, List.isChain_singleton _, fun c hc => ?_,
      by simp [walkProd_singleton]⟩
    rw [List.mem_singleton.1 hc]
    exact (hB.lift p hz).2.2.2.2.1.2.1
  | p :: p' :: v, z, z', h, h', hc, hz => by
    obtain rfl : p = z := by simpa using h
    obtain ⟨hpp, hc'⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨t, ht, hp, -, hp'⟩ := id hpp
    obtain ⟨u, hu⟩ := htetra t ht
    have hsub : convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ placedBand Vd x {0} :=
      hcover ▸ subset_biUnion_of_mem (u := fun t : Finset (Fin (d.1 + 1) → ℝ) =>
        convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) ht
    have hz' : p' ∈ placedBand Vd x {0} := hsub (subset_convexHull ℝ _ hp')
    obtain ⟨v₀, hv₀, -⟩ := hB.connected p hz p' hz'
      ((segment_subset_convexHull hp hp').trans hsub)
    have hsupp : ∀ i, p i ≠ 0 ∨ p' i ≠ 0 → i ∈ range (Vd u) := fun i hi =>
      hi.elim (hu p hp i) (hu p' hp' i)
    have hval := hB.value p p' hpp u v₀ hsupp
      ⟨hv₀.head, hv₀.last, hv₀.chain, hv₀.sheet, fun c hc i hi => hsupp i (hv₀.support c hc i hi)⟩
    obtain ⟨M, hM₀, hM₁, hMc, hMU, hMv⟩ := exists_sheetLift (v := p' :: v) rfl
      (by simpa [List.getLast?_cons_cons] using h') hc' hz'
    obtain ⟨M', rfl⟩ := exists_eq_cons hM₀
    refine ⟨v₀ ++ M', ?_, ?_, ?_, fun c hc => ?_, ?_⟩
    · rw [List.head?_append, hv₀.head]
      rfl
    · rw [List.getLast?_append, hv₀.last]
      cases M' with
      | nil => simpa using hM₁
      | cons i M' =>
        rw [List.getLast?_cons_cons] at hM₁
        simp [hM₁]
    · refine hv₀.chain.append (List.isChain_cons.1 hMc).2 fun i hi i' hi' => ?_
      rw [hv₀.last, Option.mem_def, Option.some.injEq] at hi
      exact hi ▸ (List.isChain_cons.1 hMc).1 i' hi'
    · rcases List.mem_append.1 hc with hc | hc
      · exact (hv₀.sheet c hc).2.1
      · exact hMU c (List.mem_cons_of_mem _ hc)
    · rw [walkProd_join _ _ hv₀.last, hMv, walkProd_cons_cons, hval]

variable (hσ : IsWalkValue (listFace dY) σ)
  (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
include hσ hU

omit htetra hcover in
/-- Over a segment of the surface there is a walk of band vertices with that of the middles, and
the two have one value. -/
theorem exists_segmentWalk
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hκ : ∀ a b, IsCrossed V y a b → pos a b → κ (edgeMiddle (a, b)) = (a, b))
    (hstep : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → pos p.1 p.2 →
      triangleFill R (edgeMiddle p) (edgeMiddle p) (edgeMiddle r))
    {z z' : Fin (d.1 + 1) → ℝ} (hz : z ∈ placedBand Vd x {0}) (hz' : z' ∈ placedBand Vd x {0})
    (hseg : segment ℝ z z' ⊆ placedBand Vd x {0}) :
    ∃ (v : List (Fin (d₁.1 + 1))) (W : List (Fin (dY.1 + 1) → ℝ)),
      v.head? = some (A z) ∧ v.getLast? = some (A z') ∧
      v.IsChain (fun i i' => listFace d₁ i i i') ∧
      (∀ i ∈ v, q (Pi.single i 1) ∈ placedBand Vd x {0}) ∧
      W.head? = some (F z) ∧ W.getLast? = some (F z') ∧
      W.IsChain (fun p p' => triangleFill R p p p') ∧
      walkProd σ (W.map fun p => (κ p).1) = walkProd (fun i i' => walkProd σ (π₁ i i')) v := by
  obtain ⟨v, hv, -⟩ := hB.connected z hz z' hz' hseg
  obtain ⟨hf, hf', hn, htw, -, -⟩ := hB.lift z hz
  obtain ⟨gf, gf', gn, gtw, -, -⟩ := hB.lift z' hz'
  obtain ⟨W, hW₀, hW₁, hWc, -, hWv⟩ := hU.exists_surfaceWalk hσ hside hκ hstep hv.head hv.last
    hv.chain hv.sheet hf gf hf' hn htw gf' gn gtw
  exact ⟨v, W, hv.head, hv.last, hv.chain, fun i hi => (hv.sheet i hi).2.1,
    by rw [hW₀, hB.middle], by rw [hW₁, hB.middle], hWc, hWv⟩

omit htetra hσ in
/-- A twin on the first side is the lift of its point, and near it is a vertex of the surface. -/
theorem exists_near_vertex {c c' : Fin (d₁.1 + 1)} (hc : (c : ℕ) ∈ d₁.2.flatten)
    (hc' : (c' : ℕ) ∈ d₁.2.flatten) (hne : c ≠ c') (htw : IsTwin q c c')
    (hpos : pos (f₁ c) (f₁ c')) :
    q (Pi.single c 1) ∈ placedBand Vd x {0} ∧ A (q (Pi.single c 1)) = c ∧
      F (q (Pi.single c 1)) = edgeMiddle (f₁ c, f₁ c') ∧
      ∃ z ∈ TriangleSurface.vertices T, z ∈ placedBand Vd x {0} ∧
        segment ℝ (q (Pi.single c 1)) z ⊆ placedBand Vd x {0} := by
  have hS := hU.single_mem_endSheet_of_pos hc hc' hne htw hpos
  have hAc := hB.lift_vertex c hS
  obtain ⟨-, hf', hn, ht, -, -⟩ := hB.lift _ hS.2.1
  rw [hAc] at hn ht
  have hAc' := hU.twin_unique hc hS.2.1 hf' hn ht hc' hne htw
  obtain ⟨t, ht', hzt⟩ := mem_iUnion₂.1 (hcover.symm ▸ hS.2.1)
  obtain ⟨z, hz⟩ := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hzt⟩)
  have hsub : convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ placedBand Vd x {0} :=
    hcover ▸ subset_biUnion_of_mem (u := fun t : Finset (Fin (d.1 + 1) → ℝ) =>
      convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) ht'
  exact ⟨hS.2.1, hAc, by rw [hB.middle, hAc, hAc'], z, mem_vertices.2 ⟨t, ht', hz⟩,
    hsub (subset_convexHull ℝ _ hz),
    ((convex_convexHull ℝ _).segment_subset hzt (subset_convexHull ℝ _ hz)).trans hsub⟩

/-- A slide walk on the first side lifts to a walk of band vertices with the value of its left
side. -/
theorem exists_sideLift
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hκ : ∀ a b, IsCrossed V y a b → pos a b →
      edgeMiddle (a, b) ∈ TriangleSurface.vertices R ∧ κ (edgeMiddle (a, b)) = (a, b))
    (hstep : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → pos p.1 p.2 →
      triangleFill R (edgeMiddle p) (edgeMiddle p) (edgeMiddle r))
    (hface : ∀ z₁ z₂ z₃, triangleFill R z₁ z₂ z₃ → listFace dY (κ z₁).1 (κ z₂).1 (κ z₃).1)
    (hlift : ∀ z ∈ TriangleSurface.vertices T, ∀ z' ∈ TriangleSurface.vertices T,
      ∀ u : List (Fin (dY.1 + 1) → ℝ), u.head? = some (F z) → u.getLast? = some (F z') →
      u.IsChain (fun p q => triangleFill R p p q) →
      ∃ v : List (Fin (d.1 + 1) → ℝ), v.head? = some z ∧ v.getLast? = some z' ∧
        v.IsChain (fun p q => triangleFill T p p q) ∧
        ∃ n, MovesWithin (triangleFill R) n (walkImage F π v) u)
    {a a' b b' : Fin (d₁.1 + 1)} {k : ℕ} {l r : List (Fin (dY.1 + 1))}
    (ha : (a : ℕ) ∈ d₁.2.flatten) (ha' : (a' : ℕ) ∈ d₁.2.flatten)
    (hb : (b : ℕ) ∈ d₁.2.flatten) (hb' : (b' : ℕ) ∈ d₁.2.flatten)
    (hna : a ≠ a') (hnb : b ≠ b') (hta : IsTwin q a a') (htb : IsTwin q b b')
    (hsl : SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') (f₁ b, f₁ b') k l r)
    (hpos : pos (f₁ a) (f₁ a')) :
    ∃ m : List (Fin (d₁.1 + 1)), m.head? = some a ∧ m.getLast? = some b ∧
      m.IsChain (fun i i' => listFace d₁ i i i') ∧
      (∀ c ∈ m, q (Pi.single c 1) ∈ placedBand Vd x {0}) ∧
      walkProd (fun i i' => walkProd σ (π₁ i i')) m = walkProd σ l := by
  set τ := fun i i' => walkProd σ (π₁ i i')
  have hposb : pos (f₁ b) (f₁ b') := (hsl.side_iff hside).1 hpos
  obtain ⟨haU, hAa, hFa, z₀, hz₀, hz₀U, hseg₀⟩ :=
    hB.exists_near_vertex hcover hU ha ha' hna hta hpos
  obtain ⟨hbU, hAb, hFb, z₁, hz₁, hz₁U, hseg₁⟩ :=
    hB.exists_near_vertex hcover hU hb hb' hnb htb hposb
  have hκ' := fun i i' h h' => (hκ i i' h h').2
  obtain ⟨v₀, W₀, hv₀, hv₀', hv₀c, hv₀U, hW₀, hW₀', hW₀c, hW₀v⟩ := hB.exists_segmentWalk
    hσ hU hside hκ' hstep hz₀U haU (segment_symm ℝ (q (Pi.single a 1)) z₀ ▸ hseg₀)
  obtain ⟨v₁, W₁, hv₁, hv₁', hv₁c, hv₁U, hW₁, hW₁', hW₁c, hW₁v⟩ := hB.exists_segmentWalk
    hσ hU hside hκ' hstep hbU hz₁U hseg₁
  rw [hAa] at hv₀'
  rw [hFa] at hW₀'
  rw [hAb] at hv₁
  rw [hFb] at hW₁
  -- the middles of the slides
  obtain ⟨ps, hp₀, hp₁, hpc, -, hpl, -⟩ := hsl.exists_chain
  obtain ⟨hm₁, hm₂⟩ := exists_middleWalk hside (fun i i' h h' => (hκ i i' h h').2) hstep hp₀ hpc
    hpos hsl.cross.1
  have hvert : ∀ {c c'}, IsCrossed V y c c' → pos c c' →
      triangleFill R (edgeMiddle (c, c')) (edgeMiddle (c, c')) (edgeMiddle (c, c')) :=
    fun h h' => by
      obtain ⟨t, ht, hm⟩ := mem_vertices.1 (hκ _ _ h h').1
      exact ⟨t, ht, hm, hm, hm⟩
  set u := W₀ ++ (ps.map edgeMiddle ++ W₁) with hu
  have hmid₀ : (ps.map edgeMiddle).head? = some (edgeMiddle (f₁ a, f₁ a')) := by simp [hp₀]
  have hmid₁ : (ps.map edgeMiddle).getLast? = some (edgeMiddle (f₁ b, f₁ b')) := by
    simp [List.getLast?_map, hp₁]
  have hhead : (ps.map edgeMiddle ++ W₁).head? = some (edgeMiddle (f₁ a, f₁ a')) := by
    simp [List.head?_append, hmid₀]
  have hu₀ : u.head? = some (F z₀) := by
    rw [hu, List.head?_append, hW₀]
    rfl
  have hu₁ : u.getLast? = some (F z₁) := by
    rw [hu, List.getLast?_append, List.getLast?_append, hW₁']
    rfl
  have huc : u.IsChain fun p p' => triangleFill R p p p' := by
    refine hW₀c.append (hm₁.append hW₁c fun p hp p' hp' => ?_) fun p hp p' hp' => ?_
    · rw [hmid₁, Option.mem_def, Option.some.injEq] at hp
      rw [hW₁, Option.mem_def, Option.some.injEq] at hp'
      exact hp ▸ hp' ▸ hvert hsl.cross.2 hposb
    · rw [hW₀', Option.mem_def, Option.some.injEq] at hp
      rw [hhead, Option.mem_def, Option.some.injEq] at hp'
      exact hp ▸ hp' ▸ hvert hsl.cross.1 hpos
  obtain ⟨v, hv, hv', hvc, n, hn⟩ := hlift z₀ hz₀ z₁ hz₁ u hu₀ hu₁ huc
  obtain ⟨M, hM₀, hM₁, hMc, hMU, hMv⟩ := hB.exists_sheetLift hcover htetra hv hv' hvc hz₀U
  have hval : walkProd τ M = walkProd τ v₀ * walkProd σ l * walkProd τ v₁ := by
    obtain ⟨N, hN⟩ := hB.isWalkMap
    have hmoves := hσ.eq_of_moves (hn.map hface)
    rw [walkProd_map, walkProd_image_steps hN] at hmoves
    rw [hMv]
    simp only [walkProd_map]
    rw [hmoves, hu, List.map_append, List.map_append, ← hW₀v, ← hW₁v, hm₂, hpl,
      hσ.walkProd_append (a := f₁ a), hσ.walkProd_append (a := f₁ b), mul_assoc]
    · exact hsl.ends.2.1
    · rw [List.head?_map, hW₁, Option.map_some, (hκ _ _ hsl.cross.2 hposb).2]
    · rw [List.getLast?_map, hW₀', Option.map_some, (hκ _ _ hsl.cross.1 hpos).2]
    · rw [List.head?_append, hsl.ends.1]
      rfl
  have hrev : ∀ {v : List (Fin (d₁.1 + 1))}, v.IsChain (fun i i' => listFace d₁ i i i') →
      v.reverse.IsChain (fun i i' => listFace d₁ i i i') := fun h =>
    List.isChain_reverse.2 (h.imp fun i i' ⟨m, hm, hi, _, hi'⟩ => ⟨m, hm, hi', hi', hi⟩)
  obtain ⟨M', rfl⟩ := exists_eq_cons hM₀
  obtain ⟨v₂, hv₂⟩ := exists_eq_cons (w := v₁.reverse) (a := A z₁) (by simp [hv₁'])
  have hlast : (v₀.reverse).getLast? = some (A z₀) := by simp [hv₀]
  have hlast' : (v₀.reverse ++ M').getLast? = some (A z₁) := by
    rw [List.getLast?_append, hlast]
    cases M' with
    | nil => simpa using hM₁
    | cons i M' =>
      rw [List.getLast?_cons_cons] at hM₁
      simp [hM₁]
  have hrev₁ := hv₂ ▸ hrev hv₁c
  refine ⟨v₀.reverse ++ M' ++ v₂, ?_, ?_, ?_, fun c hc => ?_, ?_⟩
  · rw [List.head?_append, List.head?_append, List.head?_reverse, hv₀']
    rfl
  · have := congrArg List.getLast? hv₂
    rw [List.getLast?_reverse, hv₁] at this
    rw [List.getLast?_append, hlast']
    cases v₂ with
    | nil => simpa using this.symm
    | cons i v₂ =>
      rw [List.getLast?_cons_cons] at this
      simp [← this]
  · refine ((hrev hv₀c).append (List.isChain_cons.1 hMc).2 fun i hi i' hi' => ?_).append
      (List.isChain_cons.1 hrev₁).2 fun i hi i' hi' => ?_
    · rw [hlast, Option.mem_def, Option.some.injEq] at hi
      exact hi ▸ (List.isChain_cons.1 hMc).1 i' hi'
    · rw [hlast', Option.mem_def, Option.some.injEq] at hi
      exact hi ▸ (List.isChain_cons.1 hrev₁).1 i' hi'
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact hv₀U c (List.mem_reverse.1 hc)
      · exact hMU c (List.mem_cons_of_mem _ hc)
    · exact hv₁U c (List.mem_reverse.1 (hv₂ ▸ List.mem_cons_of_mem _ hc))
  · rw [walkProd_join _ _ hlast', walkProd_join _ _ hlast, ← hv₂, hB.value_reverse v₀ hv₀c,
      hB.value_reverse v₁ hv₁c, hval]
    simp only [τ]
    group

omit hσ hU htetra hcover in
/-- The image of a point of the surface is a vertex of the surface of the target. -/
theorem triangleFill_middle (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hκ : ∀ a b, IsCrossed V y a b → pos a b →
      edgeMiddle (a, b) ∈ TriangleSurface.vertices R ∧ κ (edgeMiddle (a, b)) = (a, b))
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ placedBand Vd x {0}) :
    triangleFill R (F z) (F z) (F z) := by
  obtain ⟨hf, hf', hn, htw, hS, -⟩ := hB.lift z hz
  obtain ⟨t, ht, hm⟩ := mem_vertices.1
    (hκ _ _ (hU.twin _ _ hf hf' hn htw).1 (hS.2.2 _ _ (by simp) hn hf' htw)).1
  rw [hB.middle]
  exact ⟨t, ht, hm, hm, hm⟩

end IsSurfaceBinding

/-- **Slide walks between the images of twins lift, and reach every crossed edge.** -/
theorem IsSurfaceBinding.exists_slideLifts
    (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hσ : IsWalkValue (listFace dY) σ)
    (hB : IsSurfaceBinding w dY d Vd (placedBand Vd x {0}) d₁ q f₁ π₁ pos σ T R κ A A' F π)
    (hcover : (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0})
    (htetra : ∀ t ∈ T, ∃ u : Fin (tetraList d).length, ∀ z ∈ t, ∀ i, z i ≠ 0 → i ∈ range (Vd u))
    (hκ : ∀ a b, IsCrossed V y a b → pos a b →
      edgeMiddle (a, b) ∈ TriangleSurface.vertices R ∧ κ (edgeMiddle (a, b)) = (a, b))
    (hstep : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → pos p.1 p.2 →
      triangleFill R (edgeMiddle p) (edgeMiddle p) (edgeMiddle r))
    (hface : ∀ z₁ z₂ z₃, triangleFill R z₁ z₂ z₃ → listFace dY (κ z₁).1 (κ z₂).1 (κ z₃).1)
    (hwalk : ∀ v : List (Fin (dY.1 + 1) → ℝ), ∀ z z', triangleFill R z z z → v.head? = some z →
      v.getLast? = some z' → v.IsChain (fun p q => triangleFill R p p q) →
      ∃ k ≤ 2 * v.length, ∃ l r, SlideWalk (listFace dY) (IsCrossed V y) (κ z) (κ z') k l r ∧
        ∃ n, MovesWithin (listFace dY) n (v.map fun p => (κ p).1) l)
    (hlift : ∀ z ∈ TriangleSurface.vertices T, ∀ z' ∈ TriangleSurface.vertices T,
      ∀ u : List (Fin (dY.1 + 1) → ℝ), u.head? = some (F z) → u.getLast? = some (F z') →
      u.IsChain (fun p q => triangleFill R p p q) →
      ∃ v : List (Fin (d.1 + 1) → ℝ), v.head? = some z ∧ v.getLast? = some z' ∧
        v.IsChain (fun p q => triangleFill T p p q) ∧
        ∃ n, MovesWithin (triangleFill R) n (walkImage F π v) u)
    (hreach : ∀ r ∈ TriangleSurface.vertices R, ∃ z ∈ TriangleSurface.vertices T,
      ∃ u : List (Fin (dY.1 + 1) → ℝ), u.head? = some (F z) ∧ u.getLast? = some r ∧
        u.IsChain (fun p q => triangleFill R p p q)) :
    (∀ (a a' b b' : Fin (d₁.1 + 1)) (k : ℕ) (l r : List (Fin (dY.1 + 1))),
      a ≠ a' → b ≠ b' → IsTwin q a a' → IsTwin q b b' →
      (a : ℕ) ∈ d₁.2.flatten → (a' : ℕ) ∈ d₁.2.flatten → (b : ℕ) ∈ d₁.2.flatten →
      (b' : ℕ) ∈ d₁.2.flatten →
      SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') (f₁ b, f₁ b') k l r →
      ∃ m, (a :: m).IsChain (fun u v => listFace d₁ u u v) ∧ (a :: m).getLast? = some b ∧
        ∃ n, MovesWithin (listFace dY) n (walkImage f₁ π₁ (a :: m)) l) ∧
    ∀ i i', IsCrossed V y i i' → ∃ (a a' : Fin (d₁.1 + 1)) (k : ℕ)
      (l r : List (Fin (dY.1 + 1))), a ≠ a' ∧ IsTwin q a a' ∧ (a : ℕ) ∈ d₁.2.flatten ∧
        (a' : ℕ) ∈ d₁.2.flatten ∧
        SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') (i, i') k l r := by
  have hmark := hy.isMarking hY
  have hedge : ∀ a b, IsCrossed V y a b → listFace dY a a b := fun a b =>
    hy.listFace_of_isCrossed hY
  refine ⟨fun a a' b b' k l r hna hnb hta htb ha ha' hb hb' hsl => ?_, ?_⟩
  · obtain ⟨m, hm₀, hm₁, hmc, hmv⟩ : ∃ m : List (Fin (d₁.1 + 1)), m.head? = some a ∧
        m.getLast? = some b ∧ m.IsChain (fun i i' => listFace d₁ i i i') ∧
        walkProd (fun i i' => walkProd σ (π₁ i i')) m = walkProd σ l := by
      by_cases hpos : pos (f₁ a) (f₁ a')
      · obtain ⟨m, h₀, h₁, h₂, -, h₃⟩ := hB.exists_sideLift hcover htetra hσ hU hside hκ hstep
          hface hlift ha ha' hb hb' hna hnb hta htb hsl hpos
        exact ⟨m, h₀, h₁, h₂, h₃⟩
      · -- the other side: the walk of the twins
        obtain ⟨m, h₀, h₁, h₂, hband, h₃⟩ := hB.exists_sideLift hcover htetra hσ hU hside hκ
          hstep hface hlift ha' ha hb' hb hna.symm hnb.symm hta.symm htb.symm (hsl.swap hmark)
          ((hswap _ _ hsl.cross.1).2 hpos)
        obtain ⟨m', h₀', h₁', h₂', h₃'⟩ := hU.exists_twinWalk hσ hmark hedge h₀ h₁ h₂ hband
          ha' hb' ha hna.symm hta.symm hb hnb.symm htb.symm
        refine ⟨m', h₀', h₁', h₂', ?_⟩
        obtain ⟨r', hr'⟩ := exists_eq_cons hsl.ends.2.2.1
        rw [h₃', h₃, hσ.eq_of_moves (hsl.moves_left hmark hedge),
          walkProd_join σ (x := f₁ b') [f₁ b]
            (by rw [List.getLast?_cons, hsl.ends.2.2.2]; rfl),
          hr', walkProd_cons_cons, walkProd_cons_cons, walkProd_singleton, mul_one]
    obtain ⟨m', rfl⟩ := exists_eq_cons hm₀
    refine ⟨m', hmc, hm₁, hσ.moves (a := f₁ a) (b := f₁ b) ?_
      (hU.isWalkMap.head?_walkImage a m') hsl.ends.1 ?_ hsl.ends.2.1
      ((hU.isWalkMap.isChain_walkImage _ hmc).imp fun _ _ h => h.1)
      (hsl.isChain_left hσ.isFaceRel) ?_⟩
    · exact hσ.isFaceRel.dup (hedge _ _ hsl.cross.1)
    · obtain ⟨u, hu⟩ := exists_eq_concat hm₁
      rw [hu, hU.isWalkMap.getLast?_walkImage]
    · rw [walkProd_image_steps hU.isWalkMap, hmv]
  · have key : ∀ i i', IsCrossed V y i i' → pos i i' → ∃ (a a' : Fin (d₁.1 + 1)) (k : ℕ)
        (l r : List (Fin (dY.1 + 1))), a ≠ a' ∧ IsTwin q a a' ∧ (a : ℕ) ∈ d₁.2.flatten ∧
          (a' : ℕ) ∈ d₁.2.flatten ∧
          SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') (i, i') k l r := by
      intro i i' hi hpos
      obtain ⟨hr, hκr⟩ := hκ i i' hi hpos
      obtain ⟨z, hz, u, hu₀, hu₁, huc⟩ := hreach _ hr
      obtain ⟨t, ht, hzt⟩ := mem_vertices.1 hz
      have hzU : z ∈ placedBand Vd x {0} :=
        hcover ▸ mem_biUnion ht (subset_convexHull ℝ _ hzt)
      obtain ⟨hf, hf', hn, htw, -, -⟩ := hB.lift z hzU
      obtain ⟨k, -, l, r, hsl, -⟩ := hwalk u (F z) _ (hB.triangleFill_middle hU hκ hzU) hu₀ hu₁ huc
      rw [hB.middle_pair z hzU, hκr] at hsl
      exact ⟨A z, A' z, k, l, r, hn, htw, hf, hf', hsl⟩
    intro i i' hi
    by_cases hpos : pos i i'
    · exact key i i' hi hpos
    · obtain ⟨a, a', k, l, r, hn, htw, hf, hf', hsl⟩ :=
        key i' i (hmark.symm hi) ((hswap _ _ hi).2 hpos)
      exact ⟨a', a, k, r, l, hn.symm, htw.symm, hf', hf, hsl.swap hmark⟩

end LowDimensionalTopology.Tower
