/-
Walks of band vertices of a cut read in the surface of the target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.BandFaces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.WalkValues
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopPairing

/-!
# Transfer of walks to the surface

A walk of band vertices of one side slides along the crossed edges of the target, so it gives a
walk of the surface of the target through the middles of these edges, with the same value as the
image of the walk in the target.  The walk of the twins has the value moved across the two ends.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_surfaceWalk`: **the walk of the surface.**
* `LowDimensionalTopology.Tower.IsPulledCut.exists_twinWalk`: the walk of the twins.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The middle of the edge of two labels. -/
abbrev edgeMiddle {N : ℕ} (p : Fin N × Fin N) : Fin N → ℝ :=
  (1 / 2 : ℝ) • Pi.single p.1 1 + (1 / 2 : ℝ) • Pi.single p.2 1

section Walks

variable {U V G : Type*} [Group G]

/-- The product over a mapped walk. -/
theorem walkProd_map (σ : V → V → G) (h : U → V) :
    ∀ w : List U, walkProd σ (w.map h) = walkProd (fun a b => σ (h a) (h b)) w
  | [] => rfl
  | [a] => by simp [walkProd_singleton]
  | a :: b :: w => by
    have ih := walkProd_map σ h (b :: w)
    simp only [List.map_cons] at ih ⊢
    rw [walkProd_cons_cons, walkProd_cons_cons, ih]

/-- The product over an image is that of the values of the images of the steps. -/
theorem walkProd_image_steps {F : U → U → U → Prop} {F' : V → V → V → Prop} {L A : ℕ} {f : U → V}
    {π : U → U → List V} (hπ : IsWalkMap F F' L A f π) (σ : V → V → G) :
    ∀ w : List U, walkProd σ (walkImage f π w) = walkProd (fun a b => walkProd σ (π a b)) w
  | [] => rfl
  | [a] => by simp [walkImage, walkProd_singleton]
  | a :: b :: w => by
    obtain ⟨v, hv⟩ := exists_eq_cons (hπ.head?_walkImage b w)
    rw [walkImage, walkProd_join σ _ (hπ.ends a b).2, walkProd_cons_cons,
      ← walkProd_image_steps hπ σ (b :: w), hv]
    rfl

end Walks

/-- The left side of a walk in the surface is a walk. -/
theorem SlideWalk.isChain_left {V : Type*} {F : V → V → V → Prop} {X : V → V → Prop}
    (hF : IsFaceRel F) {p q : V × V} {k : ℕ} {L R : List V} (h : SlideWalk F X p q k L R) :
    L.IsChain fun a b => F a a b := by
  induction h with
  | single a b _ => exact List.isChain_singleton a
  | @cons a b p q k L R hs h' ih =>
    refine List.isChain_cons.2 ⟨fun y hy => ?_, ih⟩
    rw [h'.ends.1, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rcases hs.2.2 with ⟨e, hF'⟩ | ⟨-, hF'⟩
    · simp only at e
      rw [← e]
      exact hF.dup (hF.dup hF')
    · exact hF.dup hF'

variable {w s j : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
  {G : Type} [Group G] {σ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → G}

/-- A crossed edge of a target is an edge of a tetrahedron. -/
theorem IsTargetCut.listFace_of_isCrossed (hy : IsTargetCut s j dY V y)
    (hY : IsTetrahedronList dY) {a b : Fin (dY.1 + 1)} (h : IsCrossed V y a b) :
    listFace dY a a b := by
  obtain ⟨t, i, i', rfl, rfl, -⟩ := h
  exact (listFace_iff_exists hY hy.label).2 ⟨t, ⟨i, rfl⟩, ⟨i, rfl⟩, ⟨i', rfl⟩⟩

/-- A chain of slides from a pair on the first side gives a walk of the middles. -/
theorem exists_middleWalk {R : Finset (Finset (Fin (dY.1 + 1) → ℝ))}
    {κ : (Fin (dY.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hκ : ∀ a b, IsCrossed V y a b → pos a b → κ (edgeMiddle (a, b)) = (a, b))
    (hstep : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → pos p.1 p.2 →
      triangleFill R (edgeMiddle p) (edgeMiddle p) (edgeMiddle r)) :
    ∀ {l : List (Fin (dY.1 + 1) × Fin (dY.1 + 1))} {p : Fin (dY.1 + 1) × Fin (dY.1 + 1)},
      l.head? = some p → l.IsChain (IsSlide (listFace dY) (IsCrossed V y)) → pos p.1 p.2 →
      IsCrossed V y p.1 p.2 →
      (l.map edgeMiddle).IsChain (fun z z' => triangleFill R z z z') ∧
        (l.map edgeMiddle).map (fun z => (κ z).1) = l.map Prod.fst
  | [], _, h, _, _, _ => by simp at h
  | [z], p, hp, _, hpos, hX => by
    obtain rfl : z = p := by simpa using hp
    simp [hκ _ _ hX hpos]
  | z :: z' :: l, p, hp, hl, hpos, hX => by
    obtain rfl : z = p := by simpa using hp
    obtain ⟨hs, hl'⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨h₁, h₂⟩ := exists_middleWalk hside hκ hstep (l := z' :: l) rfl hl'
      ((hside _ _ hs).1 hpos) hs.2.1
    simp only [List.map_cons] at h₁ h₂ ⊢
    exact ⟨List.isChain_cons_cons.2 ⟨hstep _ _ hs hpos, h₁⟩,
      by rw [show κ (edgeMiddle z) = z from hκ _ _ hX hpos, h₂]⟩

include hU

/-- The value of a step over the surface is that of its walk of slides. -/
theorem IsPulledCut.exists_slide_value (hσ : IsWalkValue (listFace dY) σ)
    {b b' c c' : Fin (d₁.1 + 1)} (hbc : listFace d₁ b b c)
    (hb : q (Pi.single b 1) ∈ placedBand Vd x {0}) (hc : q (Pi.single c 1) ∈ placedBand Vd x {0})
    (hb' : (b' : ℕ) ∈ d₁.2.flatten) (hne : b ≠ b') (htw : IsTwin q b b')
    (hc' : (c' : ℕ) ∈ d₁.2.flatten) (hnc : c ≠ c') (htc : IsTwin q c c')
:
    ∃ k ≤ w, ∃ l r, SlideWalk (listFace dY) (IsCrossed V y) (f₁ b, f₁ b') (f₁ c, f₁ c') k l r ∧
      walkProd σ (π₁ b c) = walkProd σ l ∧ walkProd σ (π₁ b' c') = walkProd σ r := by
  obtain ⟨k, hk, l, r, hsl, hl, hr⟩ := hU.slide b b' c c' hne htw htc hnc hbc
    (hU.twin_listFace hbc hb hc hb' hne htw hc' hnc htc)
  exact ⟨k, hk, l, r, hsl, hσ.eq_of_moves (hl.imp fun a b c h => h.1),
    hσ.eq_of_moves (hr.imp fun a b c h => h.1)⟩

variable (hσ : IsWalkValue (listFace dY) σ)

include hσ

/-- **The walk of the surface** of a walk of band vertices of the first side: it has at most
`w + 1` vertices for each and the value of the image. -/
theorem IsPulledCut.exists_surfaceWalk {R : Finset (Finset (Fin (dY.1 + 1) → ℝ))}
    {κ : (Fin (dY.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hκ : ∀ a b, IsCrossed V y a b → pos a b → κ (edgeMiddle (a, b)) = (a, b))
    (hstep : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → pos p.1 p.2 →
      triangleFill R (edgeMiddle p) (edgeMiddle p) (edgeMiddle r)) :
    ∀ {v : List (Fin (d₁.1 + 1))} {b b' e e' : Fin (d₁.1 + 1)}, v.head? = some b →
      v.getLast? = some e → v.IsChain (fun i i' => listFace d₁ i i i') →
      (∀ c ∈ v, (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈
        endSheet d₁ q (placedBand Vd x {0}) f₁ pos) →
      (b : ℕ) ∈ d₁.2.flatten → (e : ℕ) ∈ d₁.2.flatten →
      (b' : ℕ) ∈ d₁.2.flatten → b ≠ b' → IsTwin q b b' →
      (e' : ℕ) ∈ d₁.2.flatten → e ≠ e' → IsTwin q e e' →
      ∃ W : List (Fin (dY.1 + 1) → ℝ), W.head? = some (edgeMiddle (f₁ b, f₁ b')) ∧
        W.getLast? = some (edgeMiddle (f₁ e, f₁ e')) ∧
        W.IsChain (fun z z' => triangleFill R z z z') ∧ W.length ≤ (w + 1) * v.length ∧
        walkProd σ (W.map fun z => (κ z).1) =
          walkProd (fun i i' => walkProd σ (π₁ i i')) v
  | [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | [c], b, b', e, e', hb, he, _, hS, hbf, _, hb', hne, htw, he', hne', htw' => by
    obtain rfl : c = b := by simpa using hb
    obtain rfl : c = e := by simpa using he
    obtain rfl := hU.twin_unique hbf (hS c (by simp)).2.1 hb' hne htw he' hne' htw'
    refine ⟨[edgeMiddle (f₁ c, f₁ b')], rfl, rfl, List.isChain_singleton _, ?_,
      by simp [walkProd_singleton]⟩
    simp only [List.length_singleton, mul_one]
    omega
  | c :: c' :: v, b, b', e, e', hb, he, hch, hS, hbf, hef, hb', hne, htw, he', hne', htw' => by
    obtain rfl : c = b := by simpa using hb
    obtain ⟨hcc, hch'⟩ := List.isChain_cons_cons.1 hch
    have hcf : (c' : ℕ) ∈ d₁.2.flatten := by
      obtain ⟨m, hm, -, -, hc'⟩ := hcc
      exact List.mem_flatten.2 ⟨m, hm, hc'⟩
    obtain ⟨c'', hc'', hn', ht', -⟩ := hU.exists_twin_vertex hcf (hS c' (by simp)).2.1
    obtain ⟨k, hk, l, r, hsl, hval, -⟩ := hU.exists_slide_value hσ hcc (hS c (by simp)).2.1
      (hS c' (by simp)).2.1 hb' hne htw hc'' hn' ht'
    obtain ⟨W, hW₀, hW₁, hWc, hWl, hWv⟩ := IsPulledCut.exists_surfaceWalk hside hκ hstep
      (v := c' :: v) rfl (by simpa [List.getLast?_cons_cons] using he) hch'
      (fun z hz => hS z (List.mem_cons_of_mem _ hz)) hcf hef hc'' hn' ht' he' hne' htw'
    obtain ⟨ps, hp₀, hp₁, hpc, hplen, hpl, -⟩ := hsl.exists_chain
    have hpos : pos (f₁ c) (f₁ b') := (hS c (by simp)).2.2 c b' (by simp) hne hb' htw
    obtain ⟨hm₁, hm₂⟩ := exists_middleWalk hside hκ hstep hp₀ hpc hpos hsl.cross.1
    have hlast : (ps.map edgeMiddle).getLast? = some (edgeMiddle (f₁ c', f₁ c'')) := by
      simp [List.getLast?_map, hp₁]
    obtain ⟨W', rfl⟩ := exists_eq_cons hW₀
    refine ⟨ps.map edgeMiddle ++ W', ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.head?_append, hp₀]
    · rw [List.getLast?_append, hlast]
      cases W' with
      | nil => simpa using hW₁
      | cons z W' =>
        rw [List.getLast?_cons_cons] at hW₁
        simp [hW₁]
    · refine hm₁.append (List.isChain_cons.1 hWc).2 fun z hz z' hz' => ?_
      rw [hlast, Option.mem_def, Option.some.injEq] at hz
      exact hz ▸ (List.isChain_cons.1 hWc).1 z' hz'
    · simp only [List.length_append, List.length_map, hplen, List.length_cons] at hWl ⊢
      nlinarith
    · have hjoin : ((ps.map edgeMiddle).map fun z => (κ z).1).getLast? =
          some (κ (edgeMiddle (f₁ c', f₁ c''))).1 := by
        rw [List.getLast?_map, hlast, Option.map_some]
      rw [List.map_append, walkProd_join σ _ hjoin, hm₂, hpl, walkProd_cons_cons, hval,
        ← hWv, List.map_cons]

variable (hmark : IsMarking (listFace dY) (IsCrossed V y))
  (hedge : ∀ a b, IsCrossed V y a b → listFace dY a a b)

include hmark hedge

/-- **The walk of the twins** of a walk over the surface: the value of its image is that of the
walk moved across the two ends. -/
theorem IsPulledCut.exists_twinWalk :
    ∀ {v : List (Fin (d₁.1 + 1))} {b b' e e' : Fin (d₁.1 + 1)}, v.head? = some b →
      v.getLast? = some e → v.IsChain (fun i i' => listFace d₁ i i i') →
      (∀ c ∈ v, q (Pi.single c 1) ∈ placedBand Vd x {0}) →
      (b : ℕ) ∈ d₁.2.flatten → (e : ℕ) ∈ d₁.2.flatten →
      (b' : ℕ) ∈ d₁.2.flatten → b ≠ b' → IsTwin q b b' →
      (e' : ℕ) ∈ d₁.2.flatten → e ≠ e' → IsTwin q e e' →
      ∃ v' : List (Fin (d₁.1 + 1)), v'.head? = some b' ∧ v'.getLast? = some e' ∧
        v'.IsChain (fun i i' => listFace d₁ i i i') ∧
        walkProd (fun i i' => walkProd σ (π₁ i i')) v' =
          σ (f₁ b') (f₁ b) * walkProd (fun i i' => walkProd σ (π₁ i i')) v * σ (f₁ e) (f₁ e')
  | [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | [c], b, b', e, e', hb, he, _, hS, hbf, _, hb', hne, htw, he', hne', htw' => by
    obtain rfl : c = b := by simpa using hb
    obtain rfl : c = e := by simpa using he
    obtain rfl := hU.twin_unique hbf (hS c (by simp)) hb' hne htw he' hne' htw'
    refine ⟨[b'], rfl, rfl, List.isChain_singleton _, ?_⟩
    rw [walkProd_singleton, walkProd_singleton, mul_one, hσ.inv (f₁ c) (f₁ b'), inv_mul_cancel]
  | c :: c' :: v, b, b', e, e', hb, he, hch, hS, hbf, hef, hb', hne, htw, he', hne', htw' => by
    obtain rfl : c = b := by simpa using hb
    obtain ⟨hcc, hch'⟩ := List.isChain_cons_cons.1 hch
    have hcf : (c' : ℕ) ∈ d₁.2.flatten := by
      obtain ⟨m, hm, -, -, hc'⟩ := hcc
      exact List.mem_flatten.2 ⟨m, hm, hc'⟩
    obtain ⟨c'', hc'', hn', ht', -⟩ := hU.exists_twin_vertex hcf (hS c' (by simp))
    obtain ⟨k, hk, l, r, hsl, hval, hval'⟩ := hU.exists_slide_value hσ hcc (hS c (by simp))
      (hS c' (by simp)) hb' hne htw hc'' hn' ht'
    obtain ⟨W, hW₀, hW₁, hWc, hWv⟩ := IsPulledCut.exists_twinWalk (v := c' :: v) rfl
      (by simpa [List.getLast?_cons_cons] using he) hch'
      (fun z hz => hS z (List.mem_cons_of_mem _ hz)) hcf hef hc'' hn' ht' he' hne' htw'
    have hface : listFace d₁ b' b' c'' :=
      hU.twin_listFace hcc (hS c (by simp)) (hS c' (by simp)) hb' hne htw hc'' hn' ht'
    obtain ⟨W', rfl⟩ := exists_eq_cons hW₀
    refine ⟨b' :: c'' :: W', rfl, by rw [List.getLast?_cons_cons]; exact hW₁,
      List.isChain_cons_cons.2 ⟨hface, hWc⟩, ?_⟩
    rw [walkProd_cons_cons, hWv, walkProd_cons_cons, hval, hval']
    -- the left side is the right one between the crossed ends
    have hr := hsl.swap hmark
    obtain ⟨r', hr'⟩ : ∃ r', r = f₁ b' :: r' := exists_eq_cons hr.ends.1
    rw [hσ.eq_of_moves (hsl.moves_left hmark hedge),
      walkProd_join σ (x := f₁ c'') [f₁ c']
        (by rw [List.getLast?_cons, hsl.ends.2.2.2]; rfl),
      hr', walkProd_cons_cons, walkProd_cons_cons, walkProd_singleton, hσ.inv (f₁ c) (f₁ b'),
      hσ.inv (f₁ c') (f₁ c'')]
    group

end LowDimensionalTopology.Tower
