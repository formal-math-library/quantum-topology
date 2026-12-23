/-
The two sheets of the band ends of a pulled cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PulledCut
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Lemmas.NormalSurfaces.Conjugacy.Interface

/-!
# Signs of twins

The twins over the surface of a pulled cut go across crossed edges of the target, and along a face
these edges slide.  So a two-sided marking of the crossed edges gives every point of a band end a
sign, the same on a face and opposite on twins, and over every point of the surface there is one
point of each sign.

## Main definitions

* `LowDimensionalTopology.Tower.endSheet`: the band ends of one sign; the other sign is that of the swapped
  marking.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.mem_endSheet_or`: a band end has a sign.
* `LowDimensionalTopology.Tower.IsPulledCut.existsUnique_endSheet`: **one point of each sign over the
  surface.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The points over `U` whose vertices are on the first side of their crossed edge of twins. -/
def endSheet {Y N : ℕ} (d : ℕ × List (List ℕ)) (q : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin N → ℝ)
    (U : Set (Fin N → ℝ)) (f : Fin (d.1 + 1) → Fin Y) (pos : Fin Y → Fin Y → Prop) :
    Set (Fin (d.1 + 1) → ℝ) :=
  {u | u ∈ tetrahedraSpace d ∧ q u ∈ U ∧ ∀ b b' : Fin (d.1 + 1),
    u b ≠ 0 → b ≠ b' → (b' : ℕ) ∈ d.2.flatten → IsTwin q b b' → pos (f b) (f b')}

/-- A vertex of a list is a point of its space. -/
theorem single_mem_tetrahedraSpace {d : ℕ × List (List ℕ)} {b : Fin (d.1 + 1)}
    (hb : (b : ℕ) ∈ d.2.flatten) : (Pi.single b 1 : Fin (d.1 + 1) → ℝ) ∈ tetrahedraSpace d := by
  obtain ⟨m, hm, hbm⟩ := List.mem_flatten.1 hb
  exact NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm, single_mem_stdSimplex ℝ b,
    fun v hv => Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : v = b => hv (e ▸ hbm)) _⟩

section

variable {w : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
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
  {m : List ℕ} {b b' c c' : Fin (d₁.1 + 1)} {u : Fin (d₁.1 + 1) → ℝ}

include hU

/-- A vertex over the surface has just one twin. -/
theorem IsPulledCut.twin_unique (hb : (b : ℕ) ∈ d₁.2.flatten)
    (hband : q (Pi.single b 1) ∈ placedBand Vd x {0}) (hb' : (b' : ℕ) ∈ d₁.2.flatten)
    (hne : b ≠ b') (htw : IsTwin q b b') (hc' : (c' : ℕ) ∈ d₁.2.flatten) (hnc : b ≠ c')
    (htc : IsTwin q b c') : b' = c' := by
  have h2 := hU.two_collapse _ hband
  obtain ⟨p, r, -, heq⟩ := Set.ncard_eq_two.1 h2
  have hmem : ∀ v : Fin (d₁.1 + 1), (v : ℕ) ∈ d₁.2.flatten → IsTwin q b v →
      (Pi.single v 1 : Fin (d₁.1 + 1) → ℝ) = p ∨ (Pi.single v 1 : Fin (d₁.1 + 1) → ℝ) = r :=
    fun v hv hbv => (Set.ext_iff.1 heq _).1 ⟨single_mem_tetrahedraSpace hv, hbv.symm⟩
  have hi : ∀ {v v' : Fin (d₁.1 + 1)},
      (Pi.single v 1 : Fin (d₁.1 + 1) → ℝ) = Pi.single v' 1 → v = v' := fun {v _} h => by
    by_contra hne
    simpa [hne] using congrFun h v
  rcases hmem b hb rfl with h | h <;> rcases hmem b' hb' htw with h' | h' <;>
    rcases hmem c' hc' htc with h'' | h'' <;>
    first
    | exact hi (h'.trans h''.symm)
    | exact absurd (hi (h.trans h'.symm)) hne
    | exact absurd (hi (h.trans h''.symm)) hnc

/-- The vertices of a point over the surface lie over the surface. -/
theorem IsPulledCut.band_vertex (hu : u ∈ tetrahedraSpace d₁)
    (hband : q u ∈ placedBand Vd x {0}) (hb : u b ≠ 0) :
    q (Pi.single b 1) ∈ placedBand Vd x {0} :=
  (hU.band_collapse u hu).2.1 hband b hb

/-- The points over the surface are those of its vertices. -/
theorem IsPulledCut.isClosed_end :
    IsClosed (tetrahedraSpace d₁ ∩ q ⁻¹' placedBand Vd x {0}) := by
  have he : tetrahedraSpace d₁ ∩ q ⁻¹' placedBand Vd x {0} = tetrahedraSpace d₁ ∩
      ⋂ b ∈ {b | q (Pi.single b 1) ∉ placedBand Vd x {0}}, {u | u b = 0} := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_iInter₂, mem_ofPred_eq]
    exact and_congr_right fun hu => (hU.band_collapse u hu).2.trans
      ⟨fun h b hb => not_not.1 fun h0 => hb (h b h0),
        fun h b hb => not_not.1 fun h0 => hb (h b h0)⟩
  rw [he]
  exact (isCompact_iff_compactSpace.2 compactSpace_tetrahedraSpace).isClosed.inter
    (isClosed_biInter fun b _ => isClosed_eq (continuous_apply b) continuous_const)

/-- Faces of band ends have faces of twins. -/
theorem IsPulledCut.twin_listFace (hbc : listFace d₁ b b c)
    (hb : q (Pi.single b 1) ∈ placedBand Vd x {0}) (hc : q (Pi.single c 1) ∈ placedBand Vd x {0})
    (hb' : (b' : ℕ) ∈ d₁.2.flatten) (hne : b ≠ b') (htw : IsTwin q b b')
    (hc' : (c' : ℕ) ∈ d₁.2.flatten) (hnc : c ≠ c') (htc : IsTwin q c c') :
    listFace d₁ b' b' c' := by
  obtain ⟨m, hm, hbm, -, hcm⟩ := hbc
  obtain ⟨m', hm', hface⟩ := hU.twin_face m hm
  obtain ⟨b₁, hb₁, hn₁, ht₁⟩ := hface b hbm hb
  obtain ⟨c₁, hc₁, hn₂, ht₂⟩ := hface c hcm hc
  obtain rfl := hU.twin_unique (List.mem_flatten.2 ⟨m, hm, hbm⟩) hb hb' hne htw
    (List.mem_flatten.2 ⟨m', hm', hb₁⟩) hn₁.symm ht₁
  obtain rfl := hU.twin_unique (List.mem_flatten.2 ⟨m, hm, hcm⟩) hc hc' hnc htc
    (List.mem_flatten.2 ⟨m', hm', hc₁⟩) hn₂.symm ht₂
  exact ⟨m', hm', hb₁, hb₁, hc₁⟩

variable (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))

include hside

/-- The sign is the same on a face. -/
theorem IsPulledCut.sign_face (hbc : listFace d₁ b b c)
    (hb : q (Pi.single b 1) ∈ placedBand Vd x {0}) (hc : q (Pi.single c 1) ∈ placedBand Vd x {0})
    (hb' : (b' : ℕ) ∈ d₁.2.flatten) (hne : b ≠ b') (htw : IsTwin q b b')
    (hc' : (c' : ℕ) ∈ d₁.2.flatten) (hnc : c ≠ c') (htc : IsTwin q c c') :
    pos (f₁ b) (f₁ b') ↔ pos (f₁ c) (f₁ c') := by
  obtain ⟨k, -, l, r, hsl, -⟩ := hU.slide b b' c c' hne htw htc hnc hbc
    (hU.twin_listFace hbc hb hc hb' hne htw hc' hnc htc)
  exact hsl.side_iff hside

/-- **A band end has a sign.** -/
theorem IsPulledCut.mem_endSheet_or
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hu : u ∈ tetrahedraSpace d₁) (hband : q u ∈ placedBand Vd x {0}) :
    u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos ∨
      u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) := by
  obtain ⟨m, hm, hu1, hum'⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  have hum : ∀ v, u v ≠ 0 → (v : ℕ) ∈ m := fun v hv => not_not.1 fun h => hv (hum' v h)
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu1.2.trans_ne one_ne_zero)
  obtain ⟨m', hm', hface⟩ := hU.twin_face m hm
  have hq₀ := hU.band_vertex hu hband hb₀
  obtain ⟨b₀', hb₀', hn₀, ht₀⟩ := hface b₀ (hum b₀ hb₀) hq₀
  have hflat : (b₀' : ℕ) ∈ d₁.2.flatten := List.mem_flatten.2 ⟨m', hm', hb₀'⟩
  have hcross := (hU.twin b₀ b₀' (List.mem_flatten.2 ⟨m, hm, hum b₀ hb₀⟩) hflat hn₀.symm ht₀).1
  have key : ∀ b b' : Fin (d₁.1 + 1), u b ≠ 0 → b ≠ b' → (b' : ℕ) ∈ d₁.2.flatten →
      IsTwin q b b' → IsCrossed V y (f₁ b) (f₁ b') ∧
        (pos (f₁ b) (f₁ b') ↔ pos (f₁ b₀) (f₁ b₀')) := fun b b' hb hne hb' htw =>
    ⟨(hU.twin b b' (List.mem_flatten.2 ⟨m, hm, hum b hb⟩) hb' hne htw).1,
      hU.sign_face hside ⟨m, hm, hum b hb, hum b hb, hum b₀ hb₀⟩ (hU.band_vertex hu hband hb) hq₀
        hb' hne htw hflat hn₀.symm ht₀⟩
  by_cases h : pos (f₁ b₀) (f₁ b₀')
  · exact Or.inl ⟨hu, hband, fun b b' hb hne hb' htw => (key b b' hb hne hb' htw).2.2 h⟩
  · exact Or.inr ⟨hu, hband, fun b b' hb hne hb' htw =>
      (hswap _ _ (key b b' hb hne hb' htw).1).2 fun hp => h ((key b b' hb hne hb' htw).2.1 hp)⟩

omit hside in
/-- A band end has one sign only. -/
theorem IsPulledCut.notMem_endSheet_swap
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hu : u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos) :
    u ∉ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) := fun hu' => by
  obtain ⟨hu0, hband, hpos⟩ := hu
  obtain ⟨m, hm, hu1, hum'⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu0
  have hum : ∀ v, u v ≠ 0 → (v : ℕ) ∈ m := fun v hv => not_not.1 fun h => hv (hum' v h)
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu1.2.trans_ne one_ne_zero)
  obtain ⟨m', hm', hface⟩ := hU.twin_face m hm
  obtain ⟨b', hb', hne, htw⟩ := hface b (hum b hb) (hU.band_vertex hu0 hband hb)
  have hflat : (b' : ℕ) ∈ d₁.2.flatten := List.mem_flatten.2 ⟨m', hm', hb'⟩
  exact (hswap _ _ (hU.twin b b' (List.mem_flatten.2 ⟨m, hm, hum b hb⟩) hflat hne.symm htw).1).1
    (hu'.2.2 b b' hb hne.symm hflat htw) (hpos b b' hb hne.symm hflat htw)

omit hside in
/-- **The twin of a band end** has the twins as vertices and lies over the same point. -/
theorem IsPulledCut.exists_twinPoint
    (hu : u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos) :
    ∃ u' ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos), q u' = q u ∧
      ∀ b b', u b ≠ 0 → b ≠ b' → (b' : ℕ) ∈ d₁.2.flatten → IsTwin q b b' → u' b' ≠ 0 := by
  classical
  obtain ⟨hu0, hband, hpos⟩ := hu
  obtain ⟨m, hm, hu1, hum'⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu0
  have hum : ∀ v, u v ≠ 0 → (v : ℕ) ∈ m := fun v hv => not_not.1 fun h => hv (hum' v h)
  obtain ⟨m', hm', hface⟩ := hU.twin_face m hm
  have hch : ∀ b, ∃ b' : Fin (d₁.1 + 1), u b ≠ 0 → (b' : ℕ) ∈ m' ∧ b' ≠ b ∧
      IsTwin q b b' := fun b => by
    by_cases hb : u b = 0
    · exact ⟨b, fun h => absurd hb h⟩
    · obtain ⟨b', h⟩ := hface b (hum b hb) (hU.band_vertex hu0 hband hb)
      exact ⟨b', fun _ => h⟩
  choose τ hτ using hch
  set u' : Fin (d₁.1 + 1) → ℝ := ∑ b, u b • Pi.single (τ b) 1
  have hnn : ∀ v b, 0 ≤ u b * (Pi.single (τ b) (1 : ℝ) : Fin (d₁.1 + 1) → ℝ) v := fun v b =>
    mul_nonneg (hu1.1 b) ((single_mem_stdSimplex ℝ (τ b)).1 v)
  have hsupp : ∀ v, u' v ≠ 0 → ∃ b, u b ≠ 0 ∧ τ b = v := fun v hv => by
    simp only [u', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact ⟨b, left_ne_zero_of_mul hb, (Classical.not_not.1 fun h => right_ne_zero_of_mul hb
      (Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : v = τ b => h e.symm) _))⟩
  have hq : q u' = q u := by
    conv_rhs => rw [pi_eq_sum_univ' u]
    simp only [u', map_sum, map_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : u b = 0
    · simp [hb]
    · rw [(hτ b hb).2.2]
  have hu' : u' ∈ tetrahedraSpace d₁ := by
    refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨m', hm',
      (convex_stdSimplex ℝ _).sum_mem (fun b _ => hu1.1 b) hu1.2
        (fun b _ => single_mem_stdSimplex ℝ _), fun v hv => not_not.1 fun hv0 => ?_⟩
    obtain ⟨b, hb, rfl⟩ := hsupp v hv0
    exact hv (hτ b hb).1
  refine ⟨u', ⟨hu', hq ▸ hband, fun v v' hv hne hv' htw => ?_⟩, hq, fun b b' hb hne hb' htw => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := hsupp v hv
    obtain ⟨hτm, hτne, hτtw⟩ := hτ b hb
    obtain rfl := hU.twin_unique (List.mem_flatten.2 ⟨m', hm', hτm⟩)
      (hτtw ▸ hU.band_vertex hu0 hband hb) hv' hne htw (List.mem_flatten.2 ⟨m, hm, hum b hb⟩)
      hτne hτtw.symm
    exact hpos v' (τ v') hb hτne.symm (List.mem_flatten.2 ⟨m', hm', hτm⟩) hτtw
  · obtain ⟨hτm, hτne, hτtw⟩ := hτ b hb
    rw [hU.twin_unique (List.mem_flatten.2 ⟨m, hm, hum b hb⟩) (hU.band_vertex hu0 hband hb) hb'
      hne htw (List.mem_flatten.2 ⟨m', hm', hτm⟩) hτne.symm hτtw]
    simp only [u', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine fun h0 => hb ?_
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hnn (τ b) c).1 h0 b (Finset.mem_univ b)

/-- **Over the surface there is one point of each sign.** -/
theorem IsPulledCut.existsUnique_endSheet
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ placedBand Vd x {0}) :
    ∃! u, u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos ∧ q u = z := by
  obtain ⟨p, r, hpr, heq⟩ := Set.ncard_eq_two.1 (hU.two_collapse z hz)
  have hmem : ∀ {u}, u ∈ tetrahedraSpace d₁ → q u = z → u = p ∨ u = r := fun hu he =>
    (Set.ext_iff.1 heq _).1 ⟨hu, he⟩
  obtain ⟨hp, hpz⟩ : p ∈ tetrahedraSpace d₁ ∧ q p = z := (Set.ext_iff.1 heq p).2 (Or.inl rfl)
  obtain ⟨e, he, hez, o, ho, hoz⟩ : ∃ e, e ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos ∧
      q e = z ∧ ∃ o, o ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ (swap pos) ∧ q o = z := by
    rcases hU.mem_endSheet_or hside hswap hp (hpz ▸ hz) with h | h
    · obtain ⟨o, ho, hoz, -⟩ := hU.exists_twinPoint h
      exact ⟨p, h, hpz, o, ho, hoz.trans hpz⟩
    · obtain ⟨e, he, hez, -⟩ := hU.exists_twinPoint h
      exact ⟨e, he, hez.trans hpz, p, h, hpz⟩
  refine ⟨e, ⟨he, hez⟩, fun u ⟨hu, huz⟩ => ?_⟩
  by_contra hne
  have hoe : o ≠ e := fun h => hU.notMem_endSheet_swap hswap he (h ▸ ho)
  rcases hmem he.1 hez with h1 | h1 <;> rcases hmem ho.1 hoz with h2 | h2 <;>
    rcases hmem hu.1 huz with h3 | h3 <;>
    first
    | exact hoe (h2.trans h1.symm)
    | exact hne (h3.trans h1.symm)
    | exact hU.notMem_endSheet_swap hswap hu ((h3.trans h2.symm) ▸ ho)

omit hside in
/-- Each sign is closed. -/
theorem IsPulledCut.isClosed_endSheet :
    IsClosed (endSheet d₁ q (placedBand Vd x {0}) f₁ pos) := by
  set bad := {b : Fin (d₁.1 + 1) |
    ∃ b', b ≠ b' ∧ (b' : ℕ) ∈ d₁.2.flatten ∧ IsTwin q b b' ∧ ¬ pos (f₁ b) (f₁ b')}
  have he : endSheet d₁ q (placedBand Vd x {0}) f₁ pos =
      (tetrahedraSpace d₁ ∩ q ⁻¹' placedBand Vd x {0}) ∩ ⋂ b ∈ bad, {u | u b = 0} := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_iInter₂, mem_ofPred_eq, endSheet, bad]
    constructor
    · rintro ⟨hu, hband, h⟩
      refine ⟨⟨hu, hband⟩, fun b ⟨b', hne, hb', htw, hn⟩ => ?_⟩
      exact not_not.1 fun h0 => hn (h b b' h0 hne hb' htw)
    · rintro ⟨⟨hu, hband⟩, h⟩
      exact ⟨hu, hband, fun b b' hb hne hb' htw =>
        not_not.1 fun hn => hb (h b ⟨b', hne, hb', htw, hn⟩)⟩
  exact he ▸ hU.isClosed_end.inter
    (isClosed_biInter fun b _ => isClosed_eq (continuous_apply b) continuous_const)

end

end LowDimensionalTopology.Tower
