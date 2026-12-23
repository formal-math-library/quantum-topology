/-
The coarse cover of the frontier of a cut piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.TwinSigns
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SubdividedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.SignSubdivision

/-!
# The coarse cover of the frontier of a cut piece

The points of the list of a cut over the old frontier make faces of at most three vertices, on
which the straightened map is the linear one of the piece.  A triangle of the surface lifts into
one member on each side, as the band ends of one sign in a member are convex, and there the
straightened map is affine.  So these faces and lifts cover all that goes to the new frontier.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_coarse_cover`: the cover.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s w : ℕ} {dY d d₁ : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}

/-- The map back is monotone on supports. -/
theorem IsPulledCut.collapse_support_mono (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {u v : Fin (d₁.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d₁)
    (hsupp : ∀ b, u b = 0 → v b = 0) {i : Fin (d.1 + 1)} (hi : q u i = 0) : q v i = 0 := by
  classical
  obtain ⟨m, hm, hu1, hum⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  have hnn : ∀ b, u b ≠ 0 → 0 ≤ q (Pi.single b 1) i := fun b hb => by
    obtain ⟨_, -, h, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hU.mapsTo_collapse
      (single_mem_tetrahedraSpace (List.mem_flatten.2 ⟨m, hm, not_not.1 fun h => hb (hum b h)⟩)))
    exact h.1 i
  rw [pi_eq_sum_univ' u] at hi
  rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
    by_cases hb : u b = 0
    · simp [hb]
    · exact mul_nonneg (hu1.1 b) (hnn b hb)).1 hi
  refine Finset.sum_eq_zero fun b hb => ?_
  rcases mul_eq_zero.1 (h0 b hb) with h | h
  · rw [hsupp b h, zero_mul]
  · rw [h, mul_zero]

/-- A point over the old frontier is on a face of at most three vertices. -/
theorem IsPulledCut.card_support_le_three (hp : IsMatchedPiece s dY X g d P f π)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) {u : Fin (d₁.1 + 1) → ℝ}
    (hu : u ∈ tetrahedraSpace d₁) (hfr : P (q u) ∈ frontier X) :
    (Finset.univ.filter fun b => u b ≠ 0).card ≤ 3 := by
  classical
  by_contra hcard
  obtain ⟨m, hm, hu1, hum⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  obtain ⟨hlen, hnd, hbd⟩ := hU.isList m hm
  let b : Fin 4 → Fin (d₁.1 + 1) := fun a =>
    ⟨m[(a : ℕ)]'(by omega), Nat.lt_succ_of_le (hbd _ (List.getElem_mem _)).2⟩
  have hb : Injective b := fun a a' h => Fin.ext (hnd.getElem_inj_iff.1 (congrArg Fin.val h))
  have hbm : ∀ a, (b a : ℕ) ∈ m := fun a => List.getElem_mem _
  have hsupp : Finset.univ.filter (fun c => u c ≠ 0) = Finset.univ.image b := by
    refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_
    · obtain ⟨a, ha, he⟩ := List.getElem_of_mem
        (not_not.1 fun h => (Finset.mem_filter.1 hc).2 (hum c h))
      exact Finset.mem_image.2 ⟨⟨a, by omega⟩, Finset.mem_univ _, Fin.ext he⟩
    · rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
      omega
  obtain ⟨M, c, hcM, -, -, hMmem⟩ := exists_tetrahedronChart b hb
  set O : Set (EuclideanSpace ℝ (Fin 3)) := {z | (∀ j, 0 < z j) ∧ ∑ j, z j < 1}
  have hO : IsOpen O := by
    simp only [O, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hL : ∀ {v}, v ∈ tetrahedraSpace d₁ → L v ∈ tetrahedraSpace d := fun hv =>
    cutComplement_subset_space hp.isList hU.label x (hU.image_place.subset (mem_image_of_mem L hv))
  have hspace : ∀ z ∈ O, M z ∈ tetrahedraSpace d₁ ∧ P (L (M z)) ∈ frontier X := by
    intro z hz
    obtain ⟨h1, h0⟩ := hMmem z hz.1 hz.2
    have hmem : M z ∈ tetrahedraSpace d₁ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2
      ⟨m, hm, h1, fun i hi => h0 i fun ⟨a, ha⟩ => hi (ha ▸ hbm a)⟩
    refine ⟨hmem, hp.frontier_faces _ (hU.mapsTo_collapse hu) _
      (hL hmem)
      (fun i hi =>
        (hU.supp_collapse _ hmem i).1 (hU.collapse_support_mono hu (fun e he => ?_) hi))
      hfr⟩
    refine h0 e ?_
    rintro ⟨a, rfl⟩
    exact (Finset.mem_filter.1 (hsupp.symm.subset
      (Finset.mem_image_of_mem b (Finset.mem_univ a)))).2 he
  have hXc : IsClosed X := by
    have := NormalSurfaces.compactSpace_tetrahedraSpace (d := d)
    exact hp.image_eq ▸ ((isCompact_iff_compactSpace.2 this).image
      P.continuous_of_finiteDimensional).isClosed
  have hinj : InjOn (fun z => P (L (M z))) O := fun z hz z' hz' h => by
    rw [← hcM z, hU.injOn_place (hspace z hz).1 (hspace z' hz').1
      (hp.injOn (hL (hspace z hz).1) (hL (hspace z' hz').1) h), hcM z']
  have hopen := Brouwer.isOpen_image_of_injOn hO
    (P.continuous_of_finiteDimensional.comp (L.continuous_of_finiteDimensional.comp
      M.continuous_of_finiteDimensional)).continuousOn hinj
  have hsub := interior_maximal
    (show (fun z => P (L (M z))) '' O ⊆ frontier X by
      rintro _ ⟨z, hz, rfl⟩
      exact (hspace z hz).2) hopen
  rw [interior_frontier hXc, subset_empty_iff, image_eq_empty] at hsub
  exact (hsub ▸ show (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ O from
    ⟨fun j => by norm_num, by norm_num [Fin.sum_univ_three]⟩).elim

open scoped Classical in
/-- **The coarse cover.**  The frontier of the cut piece is covered by boundedly many triangles of
the list of the cut on which the straightened map is affine, each over the old frontier or in one
sheet over one triangle of the surface. -/
theorem IsPulledCut.exists_coarse_cover (hp : IsMatchedPiece s dY X g d P f π)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {G : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    (hG : IsStraightenedCut w dY V y X g d P (placedBand Vd x {0}) d₁ q f₁ π₁ G)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    {T : Finset (Finset (Fin (d.1 + 1) → ℝ))}
    (hcover : (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0})
    (hmem : ∀ t ∈ T, t.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : t → Fin (d.1 + 1) → ℝ) ∧
      ∃ m ∈ d₁.2, ∀ z ∈ t, ∃ c : Fin (d₁.1 + 1) → ℝ, c ∈ stdSimplex ℝ (Fin (d₁.1 + 1)) ∧
        (∀ b : Fin (d₁.1 + 1), (b : ℕ) ∉ m → c b = 0) ∧ q c = z)
    (haff : ∀ t ∈ T, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin (dY.1 + 1) → ℝ),
      EqOn G A (P '' convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)))) :
    ∃ Tc : Finset (Finset (Fin (d₁.1 + 1) → ℝ)), Tc.card ≤ 2 * T.card + 16 * w ∧
      (⋃ C ∈ Tc, convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ))) =
        {u | u ∈ tetrahedraSpace d₁ ∧ (q u ∈ placedBand Vd x {0} ∨ P (q u) ∈ frontier X)} ∧
      ∀ C ∈ Tc, C.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : C → Fin (d₁.1 + 1) → ℝ) ∧
        (∃ A : (Fin (d₁.1 + 1) → ℝ) →ᵃ[ℝ] Fin (dY.1 + 1) → ℝ,
          EqOn (fun v => G (P (q v))) A (convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)))) ∧
        ((∀ v ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)), P (q v) ∈ frontier X) ∨
          ∃ t ∈ T, ∃ p, (p = pos ∨ p = swap pos) ∧
            convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) ⊆
              endSheet d₁ q (placedBand Vd x {0}) f₁ p ∧
            q '' convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)) ⊆
              convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) := by
  set U := placedBand Vd x {0}
  set S := endSheet d₁ q U f₁
  -- one lift in every sheet
  have hsigns : ∀ {p}, p = pos ∨ p = swap pos → ∀ a b, IsCrossed V y a b → (p b a ↔ ¬ p a b) := by
    rintro p (rfl | rfl) a b h
    · exact hswap a b h
    · have := hswap a b h
      simp only [swap]
      tauto
  have huniq : ∀ {p}, p = pos ∨ p = swap pos → ∀ {u v}, u ∈ S p → v ∈ S p → q u = q v → u = v := by
    intro p hp' u v hu hv huv
    obtain ⟨o, ho, hou, -⟩ := hU.exists_twinPoint hu
    obtain ⟨e, e', -, heq⟩ := Set.ncard_eq_two.1 (hU.two_collapse _ hu.2.1)
    have hor : ∀ {r}, r ∈ tetrahedraSpace d₁ → q r = q u → r = e ∨ r = e' := fun hr h =>
      (Set.ext_iff.1 heq _).1 ⟨hr, h⟩
    have hnu : o ≠ u := fun h => hU.notMem_endSheet_swap (hsigns hp') hu (h ▸ ho)
    have hnv : o ≠ v := fun h => hU.notMem_endSheet_swap (hsigns hp') hv (h ▸ ho)
    rcases hor ho.1 hou with h1 | h1 <;> rcases hor hu.1 rfl with h2 | h2 <;>
      rcases hor hv.1 huv.symm with h3 | h3 <;>
      first
      | exact h2.trans h3.symm
      | exact absurd (h1.trans h2.symm) hnu
      | exact absurd (h1.trans h3.symm) hnv
  have hlift : ∀ p, p = pos ∨ p = swap pos → ∀ z ∈ U, ∃ u ∈ S p, q u = z := by
    intro p hp' z hz
    obtain ⟨u, ⟨hu, huz⟩, -⟩ := hU.existsUnique_endSheet hside hswap hz
    rcases hp' with rfl | rfl
    · exact ⟨u, hu, huz⟩
    · obtain ⟨o, ho, hou, -⟩ := hU.exists_twinPoint hu
      exact ⟨o, ho, hou.trans huz⟩
  choose! ℓ hℓS hℓq using hlift
  have hband : ∀ {t}, t ∈ T → convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ⊆ U := fun {t} ht z hz =>
    hcover ▸ mem_iUnion₂.2 ⟨t, ht, hz⟩
  have htU : ∀ {t z}, t ∈ T → z ∈ t → z ∈ U := fun ht hz =>
    hband ht (subset_convexHull ℝ _ hz)
  -- the lifts of a triangle in one member
  have hmember : ∀ t ∈ T, ∀ p, p = pos ∨ p = swap pos →
      ∃ m ∈ d₁.2, ∀ z ∈ t, ℓ p z ∈ faceSet d₁.1 m := by
    intro t ht p hp'
    obtain ⟨-, -, m, hm, hc⟩ := hmem t ht
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨m, hm, by simp⟩
    choose! c hc1 hc0 hcq using hc
    have hcard : (0 : ℝ) < t.card := by exact_mod_cast hne.card_pos
    set ū : Fin (d₁.1 + 1) → ℝ := ∑ z ∈ t, (1 / (t.card : ℝ)) • c z
    have hwt : ∑ _z ∈ t, (1 / (t.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcard.ne']
    have hū : ū ∈ faceSet d₁.1 m := (convex_faceSet d₁.1 m).sum_mem
      (fun _ _ => one_div_nonneg.2 hcard.le) hwt fun z hz => mem_faceSet.2 ⟨hc1 z hz, hc0 z hz⟩
    have hqū : q ū ∈ U := by
      refine hband ht ?_
      rw [map_sum]
      simp only [map_smul]
      exact (convex_convexHull ℝ _).sum_mem (fun _ _ => one_div_nonneg.2 hcard.le) hwt
        fun z hz => subset_convexHull ℝ _ (by rw [hcq z hz]; exact hz)
    have hle : ∀ z ∈ t, ∀ b, c z b ≠ 0 → ū b ≠ 0 := fun z hz b hb => by
      simp only [ū, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine fun h0 => hb ?_
      simpa [hcard.ne'] using (Finset.sum_eq_zero_iff_of_nonneg fun z' hz' =>
        mul_nonneg (one_div_nonneg.2 hcard.le) ((hc1 z' hz').1 b)).1 h0 z hz
    obtain ⟨p₁, hp₁, hūp⟩ : ∃ p₁, (p₁ = pos ∨ p₁ = swap pos) ∧ ū ∈ S p₁ := by
      rcases hU.mem_endSheet_or hside hswap (faceSet_member_subset hm hū) hqū with h | h
      exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
    have hcS : ∀ z ∈ t, c z ∈ S p₁ := fun z hz =>
      ⟨faceSet_member_subset hm (mem_faceSet.2 ⟨hc1 z hz, hc0 z hz⟩),
        by rw [hcq z hz]; exact htU ht hz,
        fun b b' hb => hūp.2.2 b b' (hle z hz b hb)⟩
    by_cases hsame : p = p₁
    · refine ⟨m, hm, fun z hz => ?_⟩
      rw [hsame, huniq hp₁ (hℓS p₁ hp₁ z (htU ht hz)) (hcS z hz)
        ((hℓq p₁ hp₁ z (htU ht hz)).trans (hcq z hz).symm)]
      exact mem_faceSet.2 ⟨hc1 z hz, hc0 z hz⟩
    have hpp : p = swap p₁ := by
      rcases hp' with rfl | rfl <;> rcases hp₁ with rfl | rfl
      exacts [absurd rfl hsame, rfl, rfl, absurd rfl hsame]
    subst hpp
    obtain ⟨ū', hū', -, hsup'⟩ := hU.exists_twinPoint hūp
    obtain ⟨m', hm', -, hum'⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hū'.1
    refine ⟨m', hm', fun z hz => ?_⟩
    have hv := hℓS _ hp' z (htU ht hz)
    obtain ⟨m'', hm'', hv1, hv0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hv.1
    refine mem_faceSet.2 ⟨hv1, fun e he => not_not.1 fun hve => ?_⟩
    obtain ⟨o, ho, hoq, hsup⟩ := hU.exists_twinPoint hv
    obtain rfl : o = c z := huniq hp₁ ho (hcS z hz)
      (hoq.trans ((hℓq _ hp' z (htU ht hz)).trans (hcq z hz).symm))
    have hef : (e : ℕ) ∈ d₁.2.flatten :=
      List.mem_flatten.2 ⟨m'', hm'', not_not.1 fun h => hve (hv0 e h)⟩
    obtain ⟨m₂, hm₂, hface⟩ := hU.twin_face m'' hm''
    obtain ⟨e', he', hne', htw⟩ := hface e (not_not.1 fun h => hve (hv0 e h))
      (hU.band_vertex hv.1 hv.2.1 hve)
    exact hsup' e' e (hle z hz e' (hsup e e' hve hne'.symm
      (List.mem_flatten.2 ⟨m₂, hm₂, he'⟩) htw)) hne' hef htw.symm (hum' e he)
  -- the two kinds of triangles
  let TB := (T ×ˢ ({pos, swap pos} : Finset (Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop))).image
    fun tp => tp.1.image (ℓ tp.2)
  let centre : Finset (Fin (d₁.1 + 1)) → Fin (d₁.1 + 1) → ℝ := fun F =>
    ∑ b ∈ F, (1 / (F.card : ℝ)) • Pi.single b 1
  let TF := (((tetraList d₁).toFinset.biUnion fun l =>
      (Finset.univ.filter fun b : Fin (d₁.1 + 1) => (b : ℕ) ∈ l).powerset).filter
    fun F => F.Nonempty ∧ F.card ≤ 3 ∧ P (q (centre F)) ∈ frontier X).image
      fun F => F.image fun b => (Pi.single b 1 : Fin (d₁.1 + 1) → ℝ)
  have hsheet : ∀ t ∈ T, ∀ p, p = pos ∨ p = swap pos →
      ∀ v ∈ convexHull ℝ ((t.image (ℓ p) : Finset _) : Set (Fin (d₁.1 + 1) → ℝ)),
        v ∈ S p ∧ q v ∈ convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) := by
    intro t ht p hp' v hv
    obtain ⟨m, hm, hℓm⟩ := hmember t ht p hp'
    obtain ⟨r, hr0, hr1, rfl⟩ := Finset.mem_convexHull'.1 hv
    have hl : ∀ a ∈ t.image (ℓ p), a ∈ faceSet d₁.1 m ∧ a ∈ S p ∧ q a ∈ t := fun a ha => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨hℓm z hz, hℓS p hp' z (htU ht hz), (hℓq p hp' z (htU ht hz)).symm ▸ hz⟩
    have hqv : q (∑ a ∈ t.image (ℓ p), r a • a) ∈
        convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) := by
      rw [map_sum]
      simp only [map_smul]
      exact (convex_convexHull ℝ _).sum_mem hr0 hr1 fun a ha =>
        subset_convexHull ℝ _ (hl a ha).2.2
    refine ⟨⟨faceSet_member_subset hm ((convex_faceSet d₁.1 m).sum_mem hr0 hr1 fun a ha =>
      (hl a ha).1), hband ht hqv, fun b b' hb => ?_⟩, hqv⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hb
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact (hl a ha).2.1.2.2 b b' (right_ne_zero_of_mul hne)
  have hface : ∀ C ∈ TF, ∀ v ∈ convexHull ℝ (C : Set (Fin (d₁.1 + 1) → ℝ)),
      v ∈ tetrahedraSpace d₁ ∧ P (q v) ∈ frontier X := by
    intro C hC v hv
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨hFmem, hFne, -, hFfr⟩ := Finset.mem_filter.1 hF
    obtain ⟨l, hl, hFl⟩ := Finset.mem_biUnion.1 hFmem
    obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 (List.mem_toFinset.1 hl)
    have hFk : ∀ b ∈ F, (b : ℕ) ∈ k := fun b hb =>
      (mem_sortLabels.1 (Finset.mem_filter.1 (Finset.mem_powerset.1 hFl hb)).2).2
    rw [Finset.coe_image] at hv
    have hvl : v ∈ faceSet d₁.1 k := convexHull_min (by
      rintro _ ⟨b, hb, rfl⟩
      exact single_mem_faceSet (hFk b hb)) (convex_faceSet d₁.1 k) hv
    have hcl : centre F ∈ faceSet d₁.1 k := (convex_faceSet d₁.1 k).sum_mem
      (fun _ _ => by positivity) (by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div,
          div_self (Nat.cast_ne_zero.2 hFne.card_pos.ne')])
      fun b hb => single_mem_faceSet (hFk b hb)
    refine ⟨faceSet_member_subset hk hvl, hp.frontier_faces _
      (hU.mapsTo_collapse (faceSet_member_subset hk hcl)) _
      (hU.mapsTo_collapse (faceSet_member_subset hk hvl)) (fun i hi => ?_) hFfr⟩
    refine hU.collapse_support_mono (faceSet_member_subset hk hcl) (fun b hb => ?_) hi
    by_contra hvb
    refine hvb ((convexHull_min (s := (fun b => (Pi.single b 1 : Fin (d₁.1 + 1) → ℝ)) ''
      (F : Set (Fin (d₁.1 + 1)))) (t := {v | v b = 0}) ?_ ?_) hv)
    · rintro _ ⟨e, he, rfl⟩
      refine Pi.single_eq_of_ne (fun h => ?_) _
      subst h
      simp [centre, Finset.sum_apply, Pi.single_apply, Finset.mem_coe.1 he,
        hFne.card_pos.ne'] at hb
    · exact convex_hyperplane (LinearMap.proj b).isLinear 0
  refine ⟨TB ∪ TF, ?_, subset_antisymm (iUnion₂_subset fun C hC v hv => ?_) ?_, fun C hC => ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, mul_comm]
      exact Nat.mul_le_mul_right _ Finset.card_le_two
    · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
        (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 16 fun l hl => ?_).trans ?_)))
      · rw [Finset.card_powerset, show (16 : ℕ) = 2 ^ 4 by norm_num]
        obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 (List.mem_toFinset.1 hl)
        refine Nat.pow_le_pow_right (by norm_num) ?_
        obtain ⟨hlen, -, hbd⟩ := hU.isList k hk
        refine (Finset.card_le_card_of_injOn (t := k.toFinset) Fin.val (fun b hb => ?_)
          Fin.val_injective.injOn).trans ((List.toFinset_card_le _).trans hlen.le)
        simpa [mem_sortLabels, Nat.lt_succ_iff.1 b.isLt] using hb
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans hU.card_tetraList_le)
  rotate_left
  -- covering
  · rintro u ⟨hu, hor⟩
    obtain ⟨m, hm, hu1, hum⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
    rcases hor with hb | hf
    · obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hcover ▸ hb : q u ∈ _)
      obtain ⟨p, hp', hup⟩ : ∃ p, (p = pos ∨ p = swap pos) ∧ u ∈ S p := by
        rcases hU.mem_endSheet_or hside hswap hu hb with h | h
        exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
      refine mem_iUnion₂.2 ⟨t.image (ℓ p), Finset.mem_union_left _ (Finset.mem_image.2
        ⟨(t, p), by simp [ht, hp'], rfl⟩), ?_⟩
      obtain ⟨r, hr0, hr1, hrz⟩ := Finset.mem_convexHull'.1 hzt
      obtain ⟨m', hm', hℓm⟩ := hmember t ht p hp'
      set v := ∑ z ∈ t, r z • ℓ p z
      have hvm : v ∈ faceSet d₁.1 m' := (convex_faceSet d₁.1 m').sum_mem hr0 hr1 hℓm
      have hqv : q v = q u := by
        rw [← hrz, map_sum]
        exact Finset.sum_congr rfl fun z hz => by rw [map_smul, hℓq p hp' z (htU ht hz)]
      have hvS : v ∈ S p := ⟨faceSet_member_subset hm' hvm, hqv ▸ hb, fun b b' hb' => by
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hb'
        obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb'
        exact (hℓS p hp' z (htU ht hz)).2.2 b b' (right_ne_zero_of_mul hne)⟩
      rw [← huniq hp' hvS hup hqv, Finset.coe_image]
      exact (convex_convexHull ℝ _).sum_mem hr0 hr1 fun z hz =>
        subset_convexHull ℝ _ (mem_image_of_mem _ hz)
    · set F := Finset.univ.filter fun b => u b ≠ 0 with hF
      have hFu : ∀ b, b ∈ F ↔ u b ≠ 0 := fun b => by simp [F]
      have hFs : ∑ b ∈ F, u b = 1 := (Finset.sum_filter_ne_zero _).trans hu1.2
      have hFne : F.Nonempty := Finset.nonempty_of_sum_ne_zero (hFs.trans_ne one_ne_zero)
      have hcen : centre F ∈ tetrahedraSpace d₁ := faceSet_member_subset hm
        ((convex_faceSet d₁.1 m).sum_mem (fun _ _ => by positivity) (by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div,
            div_self (Nat.cast_ne_zero.2 hFne.card_pos.ne')])
          fun b hb => single_mem_faceSet (not_not.1 fun h => (hFu b).1 hb (hum b h)))
      refine mem_iUnion₂.2 ⟨F.image fun b => Pi.single b 1, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨F, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
          ⟨sortLabels d₁.1 m, List.mem_toFinset.2 (mem_tetraList.2 ⟨m, hm, rfl⟩), ?_⟩,
          hFne, hU.card_support_le_three hp hu hf, ?_⟩, rfl⟩), ?_⟩
      · refine Finset.mem_powerset.2 fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        exact mem_sortLabels.2
          ⟨Nat.lt_succ_iff.1 b.isLt, not_not.1 fun h => (hFu b).1 hb (hum b h)⟩
      · refine hp.frontier_faces _ (hU.mapsTo_collapse hu) _ (hU.mapsTo_collapse hcen)
          (fun i hi => hU.collapse_support_mono hu (fun b hb => ?_) hi) hf
        simp only [centre, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [Pi.single_eq_of_ne (fun h => (hFu e).1 he (by subst h; exact hb)), mul_zero]
      · rw [Finset.coe_image, pi_eq_sum_univ' u, ← Finset.sum_subset (Finset.subset_univ F)
          fun b _ hb => by simp [show u b = 0 from not_not.1 (mt (hFu b).2 hb)]]
        exact (convex_convexHull ℝ _).sum_mem (fun b _ => hu1.1 b) hFs
          fun b hb => subset_convexHull ℝ _ (mem_image_of_mem _ hb)
  -- a triangle in a sheet or over the old frontier
  · rcases Finset.mem_union.1 hC with hC | hC
    · obtain ⟨⟨t, p⟩, htp, rfl⟩ := Finset.mem_image.1 hC
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at htp
      obtain ⟨ht, hp'⟩ := htp
      obtain ⟨h3, hind, -⟩ := hmem t ht
      obtain ⟨A, hA⟩ := haff t ht
      refine ⟨Finset.card_image_le.trans h3, ?_,
        ⟨A.comp (P.comp q).toAffineMap, fun v hv =>
          hA (mem_image_of_mem P (hsheet t ht p hp' v hv).2)⟩,
        Or.inr ⟨t, ht, p, hp', fun v hv => (hsheet t ht p hp' v hv).1,
          image_subset_iff.2 fun v hv => (hsheet t ht p hp' v hv).2⟩⟩
      refine AffineIndependent.of_comp q.toAffineMap ?_
      let e : (t.image (ℓ p) : Finset _) → t := fun a => ⟨q a, by
        obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 a.2
        rw [← hza, hℓq p hp' z (htU ht hz)]
        exact hz⟩
      have he : Injective e := fun a a' h => by
        obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 a.2
        obtain ⟨z', hz', hza'⟩ := Finset.mem_image.1 a'.2
        have := congrArg Subtype.val h
        simp only [e, ← hza, ← hza', hℓq p hp' z (htU ht hz), hℓq p hp' z' (htU ht hz')] at this
        exact Subtype.ext (by rw [← hza, ← hza', this])
      exact hind.comp_embedding ⟨e, he⟩
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hC
      let G₀ := ∑ i, (LinearMap.proj i : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight
        (g (P (Pi.single i 1)))
      refine ⟨Finset.card_image_le.trans (Finset.mem_filter.1 hF).2.2.1, ?_,
        ⟨(G₀.comp q).toAffineMap, fun v hv => ?_⟩, Or.inl fun v hv => (hface _ hC v hv).2⟩
      · have hli := (Pi.basisFun ℝ (Fin (d₁.1 + 1))).linearIndependent.affineIndependent ℝ
        have heq : ⇑(Pi.basisFun ℝ (Fin (d₁.1 + 1))) = fun b => Pi.single b (1 : ℝ) :=
          funext fun b => Pi.basisFun_apply ℝ _ b
        rw [heq] at hli
        refine hli.range.mono ?_
        rw [Finset.coe_image]
        exact image_subset_range _ _
      · obtain ⟨hv, hfr⟩ := hface _ hC v hv
        simp only [hG.eqOn hfr, hp.linear_frontier _ (hU.mapsTo_collapse hv) hfr]
        simp [G₀]
  -- inside
  rcases Finset.mem_union.1 hC with hC | hC
  · obtain ⟨⟨t, p⟩, htp, rfl⟩ := Finset.mem_image.1 hC
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at htp
    have h := (hsheet t htp.1 p htp.2 v hv).1
    exact ⟨h.1, Or.inl h.2.1⟩
  · exact ⟨(hface C hC v hv).1, Or.inr (hface C hC v hv).2⟩

end LowDimensionalTopology.Tower
