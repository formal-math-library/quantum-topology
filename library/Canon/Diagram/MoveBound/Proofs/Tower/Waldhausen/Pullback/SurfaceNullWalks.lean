/-
Null walks of the surface of a pulled cut mapped by walks.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FlatLifts
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NullInSurface
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceBinding
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.WalkValues
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetFilling

/-!
# Null walks of the mapped surface

A walk of band vertices lies over every walk of the surface and has the value of its image.  If
that image is null, the band vertices are null with twins identified, so the walk is null in the
space of the piece, and as discs retreat into the surface it is null there.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.moves_of_null_image`: **null walks from null images.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s w j : ℕ} {dY d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π₀ : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ} {d₁ : ℕ × List (List ℕ)}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  {G : Type} [Group G] {σ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → G}

/-- The labels of three vertices of a member are in one tetrahedron under a collapse, twins
counting as one. -/
theorem IsPulledCut.exists_member_of_twinFace
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) {a b c : Fin (d₁.1 + 1)}
    (h : twinFace d₁ q a b c) : ∃ l ∈ d.2, ∀ i : Fin (d.1 + 1),
      q (Pi.single a 1) i ≠ 0 ∨ q (Pi.single b 1) i ≠ 0 ∨ q (Pi.single c 1) i ≠ 0 →
        (i : ℕ) ∈ l := by
  obtain ⟨a', b', c', ha, hb, hc, m, hm, ha', hb', hc'⟩ := h
  have hmem : ∀ e : Fin (d₁.1 + 1), (e : ℕ) ∈ m →
      (Pi.single e 1 : Fin (d₁.1 + 1) → ℝ) ∈ tetrahedraSpace d₁ := fun e he =>
    single_mem_tetrahedraSpace (List.mem_flatten.2 ⟨m, hm, he⟩)
  set u : Fin (d₁.1 + 1) → ℝ := (1 / 3 : ℝ) • Pi.single a' 1 + (1 / 3 : ℝ) • Pi.single b' 1 +
    (1 / 3 : ℝ) • Pi.single c' 1 with hu
  have hus : u ∈ tetrahedraSpace d₁ := by
    refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · simp only [u, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> norm_num
    · simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true]
      norm_num
    · have hne : ∀ e : Fin (d₁.1 + 1), (e : ℕ) ∈ m →
          (Pi.single e 1 : Fin (d₁.1 + 1) → ℝ) i = 0 := fun e he =>
        Pi.single_eq_of_ne (M := fun _ => ℝ) (fun h : i = e => hi (h ▸ he)) _
      simp [u, hne a' ha', hne b' hb', hne c' hc']
  obtain ⟨l, hl, -, hsupp⟩ :=
    NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hU.mapsTo_collapse hus)
  refine ⟨l, hl, fun i hi => by_contra fun hil => ?_⟩
  have h0 := hsupp i hil
  have hna := (hU.mapsTo_collapse (hmem a' ha'))
  have hnb := (hU.mapsTo_collapse (hmem b' hb'))
  have hnc := (hU.mapsTo_collapse (hmem c' hc'))
  obtain ⟨-, -, hma, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hna
  obtain ⟨-, -, hmb, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hnb
  obtain ⟨-, -, hmc, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hnc
  simp only [u, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [ha, hb, hc] at hi
  have := hma.1 i
  have := hmb.1 i
  have := hmc.1 i
  rcases hi with hi | hi | hi <;> exact hi (by linarith)

/-- The support of a vertex of a lift lies in the support of the lifted point. -/
theorem IsPulledCut.support_of_lift (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {z : Fin (d.1 + 1) → ℝ} {u : Fin (d₁.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d₁)
    (huz : q u = z) {a : Fin (d₁.1 + 1)} (hua : u a ≠ 0) {i : Fin (d.1 + 1)}
    (hi : q (Pi.single a 1) i ≠ 0) : z i ≠ 0 := by
  obtain ⟨m, hm, hu1, hsupp⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  have hnn : ∀ c, u c ≠ 0 → 0 ≤ q (Pi.single c 1) i := fun c hc => by
    obtain ⟨-, -, h, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hU.mapsTo_collapse
      (single_mem_tetrahedraSpace (List.mem_flatten.2 ⟨m, hm, not_not.1 fun h => hc (hsupp c h)⟩)))
    exact h.1 i
  rw [← huz, pi_eq_sum_univ' u]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Finset.sum_pos' (fun c _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩).ne'
  · by_cases hc : u c = 0
    · simp [hc]
    · exact mul_nonneg (hu1.1 c) (hnn c hc)
  · exact mul_pos ((hu1.1 _).lt_of_ne' hua) ((hnn a hua).lt_of_ne' hi)

/-- **Null walks from null images.**  Under a binding, a closed walk of the surface whose image is
null in the surface of the target is itself null. -/
theorem IsPulledCut.moves_of_null_image (hd : IsTetrahedronList d)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) (hσ : IsWalkValue (listFace dY) σ)
    {T : Finset (Finset (Fin (d.1 + 1) → ℝ))} (hTP : HasUniqueWeights T)
    (hcover : (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0})
    (htetra : ∀ t ∈ T, ∃ u : Fin (tetraList d).length, ∀ z ∈ t, ∀ i, z i ≠ 0 → i ∈ range (Vd u))
    {R : Finset (Finset (Fin (dY.1 + 1) → ℝ))}
    {κ : (Fin (dY.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
    (hface : ∀ z₁ z₂ z₃, triangleFill R z₁ z₂ z₃ → listFace dY (κ z₁).1 (κ z₂).1 (κ z₃).1)
    {A A' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1)}
    {F : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
    {π : (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → List (Fin (dY.1 + 1) → ℝ)}
    (hB : IsSurfaceBinding w dY d Vd (placedBand Vd x {0}) d₁ q f₁ π₁ pos σ T R κ A A' F π)
    (hFdiag : ∀ z ∈ placedBand Vd x {0}, triangleFill R (F z) (F z) (F z))
    {u : List (Fin (d.1 + 1) → ℝ)} {z : Fin (d.1 + 1) → ℝ} (hu₀ : u.head? = some z)
    (hu₁ : u.getLast? = some z) (hz : triangleFill T z z z)
    (hu : u.IsChain fun p q => triangleFill T p p q) {n : ℕ}
    (hn : MovesWithin (triangleFill R) n (walkImage F π u) [F z]) :
    ∃ n, MovesWithin (triangleFill T) n u [z] := by
  classical
  set U := placedBand Vd x {0} with hUdef
  set S := endSheet d₁ q U f₁ pos with hS
  set ψ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → G := fun a b => walkProd σ (π₁ a b) with hψ
  set ι : (Fin (dY.1 + 1) → ℝ) → (Fin (dY.1 + 1) → ℝ) → G :=
    fun a b => σ (κ a).1 (κ b).1 with hι
  obtain ⟨_, hwm⟩ := hB.isWalkMap
  have hπ₁ := hU.isWalkMap.of_offFaces
  have hTU : ∀ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ U :=
    fun t ht z hz => hcover.subset (mem_biUnion ht hz)
  have hA := hB.lift
  have hfill : ∀ {z z'}, triangleFill T z z z' → z ∈ U ∧ z' ∈ U ∧ segment ℝ z z' ⊆ U :=
    fun ⟨t, ht, hz, _, hz'⟩ =>
      ⟨hTU t ht (subset_convexHull ℝ _ hz), hTU t ht (subset_convexHull ℝ _ hz'),
        ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hz)
          (subset_convexHull ℝ _ hz')).trans (hTU t ht)⟩
  have hιmap : ∀ W, walkProd σ (W.map fun r => (κ r).1) = walkProd ι W :=
    fun W => walkProd_map σ _ W
  -- a walk of band vertices over the walk
  obtain ⟨GD, _, σD, hσD⟩ := exists_walkValue (isFaceRel_listFace (c := d))
  let σ₀ : (Fin (d.1 + 1) → ℝ) → Fin (d.1 + 1) := fun p =>
    if h : ∃ i, p i ≠ 0 then h.choose else 0
  have hσ₀ : ∀ {p}, p ∈ tetrahedraSpace d → p (σ₀ p) ≠ 0 := fun {p} hp => by
    obtain ⟨-, -, h, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hp
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.2.trans_ne one_ne_zero)
    simp only [σ₀, dif_pos (show ∃ i, p i ≠ 0 from ⟨i, hi⟩)]
    exact (show ∃ i, p i ≠ 0 from ⟨i, hi⟩).choose_spec
  let θ : Fin (d₁.1 + 1) → Fin (d.1 + 1) := fun c => σ₀ (q (Pi.single c 1))
  let σd : (Fin (d.1 + 1) → ℝ) → Fin (d.1 + 1) := fun p => θ (A p)
  have hθ : ∀ {c : Fin (d₁.1 + 1)}, (c : ℕ) ∈ d₁.2.flatten → q (Pi.single c 1) (θ c) ≠ 0 :=
    fun hc => hσ₀ (hU.mapsTo_collapse (single_mem_tetrahedraSpace hc))
  have hSflat : ∀ {c : Fin (d₁.1 + 1)}, (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈ S →
      (c : ℕ) ∈ d₁.2.flatten := fun {c} hc => by
    obtain ⟨k, hk, -, hks⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hc.1
    exact List.mem_flatten.2 ⟨k, hk, not_not.1 fun h => by simpa using hks c h⟩
  have hchain : ∀ (u : List (Fin (d.1 + 1) → ℝ)) (a : Fin (d.1 + 1) → ℝ), u.head? = some a →
      triangleFill T a a a → u.IsChain (fun p q => triangleFill T p p q) →
      ∀ b, u.getLast? = some b →
      ∃ v : List (Fin (d₁.1 + 1)), v.head? = some (A a) ∧ v.getLast? = some (A b) ∧
        v.IsChain (fun i i' => listFace d₁ i i i') ∧
        walkProd ι (walkImage F π u) = walkProd ψ v ∧
        walkProd σD (v.map θ) = walkProd σD (u.map σd) := by
    intro u
    induction u with
    | nil => simp
    | cons c u ih =>
      intro a ha haa hc b hb
      obtain rfl : c = a := by simpa using ha
      cases u with
      | nil =>
        obtain rfl : c = b := by simpa using hb
        exact ⟨[A c], rfl, rfl, List.isChain_singleton _,
          by simp [walkImage, walkProd_singleton], by simp [σd, walkProd_singleton]⟩
      | cons c' u =>
        obtain ⟨hcc, hc'⟩ := List.isChain_cons_cons.1 hc
        have hcc' : triangleFill T c' c' c' := by
          obtain ⟨t, ht, -, -, h⟩ := hcc
          exact ⟨t, ht, h, h, h⟩
        obtain ⟨v', h₀', h₁', hvc', hv', hd'⟩ := ih c' rfl hcc' hc' b
          (by simpa [List.getLast?_cons_cons] using hb)
        obtain ⟨hcU, hcU', hseg⟩ := hfill hcc
        obtain ⟨v, hv, -⟩ := hB.connected c hcU c' hcU' hseg
        obtain ⟨t, ht, hct, -, hct'⟩ := hcc
        obtain ⟨t₀, ht₀⟩ := htetra t ht
        have hsupp : ∀ i, c i ≠ 0 ∨ c' i ≠ 0 → i ∈ range (Vd t₀) := fun i hi =>
          hi.elim (ht₀ c hct i) (ht₀ c' hct' i)
        have hvt : IsSheetWalk d₁ q U f₁ pos (range (Vd t₀)) v (A c) (A c') :=
          ⟨hv.head, hv.last, hv.chain, hv.sheet, fun e he i hi => hsupp i (hv.support e he i hi)⟩
        refine ⟨v ++ v'.tail, by rw [List.head?_append, hv.head]; rfl,
          getLast?_join hv.last h₀' h₁', isChain_join hv.chain hv.last hvc' h₀', ?_, ?_⟩
        · obtain ⟨r, hr⟩ := exists_eq_cons (hwm.head?_walkImage c' u)
          rw [walkImage, walkProd_join_tail ι (hwm.ends c c').2 (by rw [hr]; rfl), hv',
            walkProd_join_tail ψ hv.last h₀',
            ← hιmap, hB.value c c' ⟨t, ht, hct, hct, hct'⟩ t₀ v hsupp hvt]
        · rw [List.map_append, List.map_tail,
            walkProd_join_tail σD (a := θ (A c')) (by rw [List.getLast?_map, hv.last]; rfl)
              (by rw [List.head?_map, h₀']; rfl), hd', List.map_cons, List.map_cons,
            List.map_cons, walkProd_cons_cons]
          congr 1
          exact hσD.eq_filled (S := range (Vd t₀))
            (fun a ha b hb e he => (listFace_iff_exists hd hU.label).2 ⟨t₀, ha, hb, he⟩)
            (fun e he => by
              obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 he
              exact hvt.support c₀ hc₀ _ (hθ (hSflat (hv.sheet c₀ hc₀))))
            (by rw [List.head?_map, hv.head]; rfl) (by rw [List.getLast?_map, hv.last]; rfl)
  obtain ⟨v, hv₀, hv₁, hvc, hvψ, hvθ⟩ := hchain u z hu₀ hz hu z hu₁
  -- its image is null
  have hzU : z ∈ U := (hfill hz).1
  have hone : walkProd σ (walkImage f₁ π₁ v) = 1 := by
    rw [walkProd_image_steps hπ₁, ← hvψ, ← hιmap, hσ.eq_of_moves (hn.map hface)]
    exact walkProd_singleton σ _
  obtain ⟨l, rfl⟩ := exists_eq_cons hv₀
  have hfA : listFace dY (f₁ (A z)) (f₁ (A z)) (f₁ (A z)) := by
    have h := hB.middle_pair z hzU ▸ hface _ _ _ (hFdiag z hzU)
    exact h
  have hlast : (walkImage f₁ π₁ (A z :: l)).getLast? = some (f₁ (A z)) := by
    obtain ⟨l', hl'⟩ := exists_eq_concat hv₁
    rw [hl']
    exact hπ₁.getLast?_walkImage l' (A z)
  have hnullY : IsNullPath dY (walkImage f₁ π₁ (A z :: l)) :=
    ⟨f₁ (A z), hπ₁.head?_walkImage _ _,
      hσ.moves hfA (hπ₁.head?_walkImage _ _) rfl hlast rfl
        (hπ₁.isChain_walkImage _ hvc) (List.isChain_singleton _)
        (by rw [hone, walkProd_singleton])⟩
  obtain ⟨k, hk⟩ := hU.null_of_image (A z) l (hvc.imp fun a b h => Or.inl h) hv₁ hnullY
  -- so it is null in the piece
  have hmap : ∀ a b c, twinFace d₁ q a b c → listFace d (θ a) (θ b) (θ c) := by
    intro a b c h
    obtain ⟨l', hl', hmem⟩ := hU.exists_member_of_twinFace h
    obtain ⟨a', b', c', ha, hb, hc, m, hm, ha', hb', hc'⟩ := h
    have hne : ∀ {e e' : Fin (d₁.1 + 1)}, IsTwin q e e' → (e' : ℕ) ∈ m →
        q (Pi.single e 1) (θ e) ≠ 0 := fun {e e'} he he' => by
      have := hθ (List.mem_flatten.2 ⟨m, hm, he'⟩)
      simp only [θ] at this ⊢
      rwa [he]
    exact ⟨l', hl', hmem _ (Or.inl (hne ha ha')), hmem _ (Or.inr (Or.inl (hne hb hb'))),
      hmem _ (Or.inr (Or.inr (hne hc hc')))⟩
  have hDone : walkProd σD (u.map σd) = 1 := by
    rw [← hvθ, hσD.eq_of_moves (hk.map hmap)]
    exact walkProd_singleton σD _
  -- and null in the surface, as discs retreat into it
  have hσd : ∀ t ∈ T, ∀ p ∈ t, p (σd p) ≠ 0 := fun t ht p hp => by
    obtain ⟨h1, -, -, -, -, u', hu', huz, hua⟩ := hA p (hTU t ht (subset_convexHull ℝ _ hp))
    exact hU.support_of_lift hu'.1 huz hua (hθ h1)
  refine exists_movesWithin_of_null_in_space (S := U) (fun p hp => ?_) hU.discsRetreat hTP hcover
    σd hσd (fun t ht => ?_) hz hu₀ hu₁ hu ?_
  · obtain ⟨-, -, -, -, -, u', hu', rfl, -⟩ := hA p hp
    exact hU.mapsTo_collapse hu'.1
  · obtain ⟨t₀, ht₀⟩ := htetra t ht
    obtain ⟨m, hm, hmem⟩ := exists_member_of_tetrahedron hd hU.label t₀
    exact ⟨m, hm, fun p hp i hi => (hmem i).2 (ht₀ p hp i hi)⟩
  · refine hσD.moves (a := σd z) (b := σd z) ?_ (by rw [List.head?_map, hu₀]; rfl) rfl
      (by rw [List.getLast?_map, hu₁]; rfl) rfl ?_ (List.isChain_singleton _)
      (by rw [hDone, walkProd_singleton])
    · obtain ⟨t, ht, hzt, -, -⟩ := hz
      obtain ⟨t₀, ht₀⟩ := htetra t ht
      have hi := ht₀ z hzt _ (hσd t ht z hzt)
      exact (listFace_iff_exists hd hU.label).2 ⟨t₀, hi, hi, hi⟩
    · refine List.isChain_map_of_isChain σd (fun a b h => ?_) hu
      obtain ⟨t, ht, ha, -, hb⟩ := h
      obtain ⟨t₀, ht₀⟩ := htetra t ht
      have hi := ht₀ a ha _ (hσd t ht a ha)
      exact (listFace_iff_exists hd hU.label).2 ⟨t₀, hi, hi, ht₀ b hb _ (hσd t ht b hb)⟩

end LowDimensionalTopology.Tower
