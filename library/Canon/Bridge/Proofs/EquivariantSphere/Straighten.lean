/-
Straightening a realisation of a placed pattern.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Places
import Canon.Lemmas.Manifold3.EquivariantSphere.CellTransport
import Canon.Lemmas.Manifold3.EquivariantSphere.TriangleStraighten
import Canon.Lemmas.Topology.FiniteClosedPieces
import Canon.Lemmas.Topology.UnitIntervalKnots

/-!
# Straightening

A trace which realises a placed pattern without returning arcs is carried onto the straight chords
of the same pattern, at any places, by a map which is a homeomorphism of every simplex and is
radial in every tetrahedron: the places are moved along the edges, the arcs are straightened in
each triangle and the tetrahedra are coned.

## Main results

* `EquivariantSphere.exists_straightening`: the straightening map.
* `EquivariantSphere.IsBadPattern.hasBadFill_chordSet`: a bad pattern without returns has a bad
  fill at any places.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {T : Set (Finset V)} {K : TetraComplex V} {P : K.Pattern}
  {u v : Finset V × ℤ → ℝ} {τ : Set (V → ℝ)}

/-- The places on one edge are moved to any others in the same order. -/
theorem exists_edge_map (hu : IsPlacing P u) (hv : IsPlacing P v) {e : Finset V}
    (he : e.card = 2) :
    ∃ φ : (V → ℝ) → V → ℝ, BijOn φ (cell e) (cell e) ∧ ContinuousOn φ (cell e) ∧
      EqOn φ id (rim e) ∧ ∀ x ∈ P.pts, x.1 = e → φ (place u x) = place v x := by
  obtain ⟨a, b, hab, rfl⟩ := exists_lt_of_card_two he
  have : Finite {x // x ∈ P.pts ∧ x.1 = {a, b}} :=
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : P.pts))
      fun x z h => Subtype.ext (congrArg (fun y : P.pts => y.1) h)
  obtain ⟨ψ, hc, hmono, h0, h1, hval⟩ := Knots.exists_strictMonoOn_unitInterval
    (ι := {x // x ∈ P.pts ∧ x.1 = {a, b}}) (p := fun x => u x.1) (q := fun x => v x.1)
    (fun x => ⟨hu.pos _ x.2.1, hu.lt_one _ x.2.1⟩) (fun x => ⟨hv.pos _ x.2.1, hv.lt_one _ x.2.1⟩)
    (fun x z h => by
      rcases lt_trichotomy x.1.2 z.1.2 with hl | hl | hl
      · exact hv.strictMono _ x.2.1 _ z.2.1 (x.2.2.trans z.2.2.symm) hl
      · exact absurd (congrArg u (Prod.ext (x.2.2.trans z.2.2.symm) hl)) h.ne
      · exact absurd (hu.strictMono _ z.2.1 _ x.2.1 (z.2.2.trans x.2.2.symm) hl) h.not_gt)
    (fun x z h => congrArg v (hu.eq_of_eq x.2.1 z.2.1 (x.2.2.trans z.2.2.symm) h))
  have hmap : MapsTo ψ (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨h0 ▸ hmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      h1 ▸ hmono.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hb : ∀ w ∈ cell ({a, b} : Finset V), w b ∈ Icc (0 : ℝ) 1 :=
    fun w hw => ⟨hw.2.1 b, le_one_of_mem_cell hw b⟩
  refine ⟨fun w => location {a, b} (ψ (w b)),
    ⟨fun w hw => location_mem_cell he (hmap (hb w hw)), fun w hw z hz h => ?_, fun y hy => ?_⟩,
    ?_, fun w hw => ?_, fun x hx hxe => ?_⟩
  · have h' := congrFun h b
    simp only [location_upper hab] at h'
    rw [eq_location hab hw, eq_location hab hz, hmono.injOn (hb w hw) (hb z hz) h']
  · obtain ⟨t, ht, hty⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show y b ∈ Icc (ψ 0) (ψ 1) by rw [h0, h1]; exact hb y hy)
    refine ⟨location {a, b} t, location_mem_cell he ht, ?_⟩
    simp only [location_upper hab, hty, ← eq_location hab hy]
  · refine continuous_pi (fun z => ?_) |>.continuousOn
    simp only [location]
    split_ifs <;> fun_prop
  · obtain ⟨z, hz, hwz⟩ := hw.2
    have hs := hw.1.2.2
    rw [Finset.sum_pair hab.ne] at hs
    have : ψ (w b) = w b := by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [show w b = 1 by linarith, h1]
      · rw [Finset.mem_singleton] at hz
        rw [← hz, hwz, h0]
    simp only [this, id, ← eq_location hab hw.1]
  · simp only [place, hxe, location_upper hab, hval ⟨x, hx, hxe⟩]

/-- A map of the edges taking each place of a placed pattern to another one. -/
theorem exists_edge_homeo (hu : IsPlacing P u) (hv : IsPlacing P v) :
    ∃ h : (V → ℝ) → V → ℝ, IsCellHomeo 2 h ∧ ∀ x ∈ P.pts, h (place u x) = place v x := by
  choose φ hφ using fun e : {e : Finset V // e.card = 2} => exists_edge_map hu hv e.2
  classical
  let ψ : Finset V → (V → ℝ) → V → ℝ := fun e => if he : e.card = 2 then φ ⟨e, he⟩ else id
  refine ⟨extendStep 2 id ψ, (isCellHomeo_id 1).extendStep fun e he => ?_, fun x hx => ?_⟩
  · rw [show ψ e = φ ⟨e, he⟩ from dif_pos he]
    exact ⟨(hφ _).1, (hφ _).2.1, (hφ _).2.2.1⟩
  · have he := P.card_fst hx
    have hψ : ψ x.1 = φ ⟨x.1, he⟩ := dif_pos he
    rw [extendStep_of_card_eq (hψ ▸ (hφ _).2.2.1) (place_mem_cell hu hx) he, hψ]
    exact (hφ _).2.2.2 x hx rfl

/-- The straight chords of a placed pattern in one triangle. -/
def chordsIn (P : K.Pattern) (v : Finset V × ℤ → ℝ) (F : Finset V) : Set (V → ℝ) :=
  {p | ∃ x, P.IsIncidence F x ∧ p ∈ segment ℝ (place v x) (place v (P.partner F x))}

/-- The chords are those in the triangles. -/
theorem mem_chordSet_iff {p : V → ℝ} :
    p ∈ chordSet P v ↔ ∃ F, p ∈ chordsIn P v F := by
  simp only [chordSet, mem_iUnion, Pattern.mem_incidences, chordsIn, mem_ofPred_eq, exists_prop,
    Prod.exists]

/-- **The arcs of a realisation in one triangle**: the trace is the disjoint union of finitely
many arcs, their ends are the places of partners, and every incidence is such an end. -/
theorem Realises.exists_arcs (hfull : IsFull T P) (hu : IsPlacing P u) (hτ : IsTrace T τ)
    (hR : Realises T P u τ) {F : Finset V} (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s) :
    ∃ (S : Set (Set (V → ℝ))) (γ : S → ℝ → V → ℝ) (x : S → Finset V × ℤ),
      S.Finite ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = τ ∩ cell F ∧
      (∀ A : S, ContinuousOn (γ A) (Icc 0 1) ∧ InjOn (γ A) (Icc 0 1) ∧
        γ A '' Icc 0 1 = A ∧ (A : Set (V → ℝ)) ⊆ cell F ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ A t ∈ rim F ↔ t = 0 ∨ t = 1) ∧
      (∀ A, P.IsIncidence F (x A) ∧ place u (x A) = γ A 0 ∧
        place u (P.partner F (x A)) = γ A 1) ∧
      ∀ y, P.IsIncidence F y → ∃ A, y = x A ∨ y = P.partner F (x A) := by
  classical
  obtain ⟨s, hs, hFs⟩ := hFT
  obtain ⟨S, hSfin, hSpc, hSdis, hSeq⟩ := hτ.exists_pieces F hF ⟨s, hs, hFs⟩
  have hconn : ∀ A ∈ S, IsPreconnected A ∧ IsClosed A := fun A hA => by
    rcases hSpc A hA with ⟨γ, hc, -, rfl, -⟩ | ⟨f, hf, rfl, -⟩
    · exact ⟨isPreconnected_Icc.image γ hc, (isCompact_Icc.image_of_continuousOn hc).isClosed⟩
    · exact ⟨isPreconnected_range hf.continuous, (isCompact_range hf.continuous).isClosed⟩
  have hcomp : ∀ A ∈ S, ∀ p ∈ A, connectedComponentIn (τ ∩ cell F) p = A := fun A hA p hp => by
    rw [← hSeq]
    exact hSfin.connectedComponentIn_sUnion (fun B hB => (hconn B hB).2)
      (fun B hB => (hconn B hB).1) hSdis hA hp
  have hsub : ∀ A ∈ S, A ⊆ τ ∩ cell F := fun A hA => hSeq ▸ subset_sUnion_of_mem hA
  -- every piece is an arc
  have harc : ∀ A : S, ∃ γ : ℝ → V → ℝ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = A ∧ (A : Set (V → ℝ)) ⊆ cell F ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ rim F ↔ t = 0 ∨ t = 1 := fun A => by
    rcases hSpc A A.2 with h | ⟨f, -, hfA, hfr⟩
    · exact h
    · have hp : f 1 ∈ (A : Set (V → ℝ)) := hfA ▸ mem_range_self _
      obtain ⟨y, hy, hyr⟩ := hR.meets_rim F hF _ (hsub A A.2 hp)
      rw [hcomp A A.2 _ hp] at hy
      exact absurd hyr (hfr hy).2
  choose γ hγc hγi hγA hγF hγr using harc
  have hγm : ∀ A, MapsTo (γ A) (Icc 0 1) (cell F) := fun A =>
    mapsTo_iff_image_subset.2 (by rw [hγA A]; exact hγF A)
  -- the two ends of an arc are partners
  have hend : ∀ (A : S), ∀ t ∈ Icc (0 : ℝ) 1, γ A t ∈ rim F →
      ∃ x, P.IsIncidence F x ∧ place u x = γ A t := by
    intro A t ht hr
    obtain ⟨hc, z, hz, h0⟩ := hr
    have hA : γ A t ∈ τ ∩ cell F := hsub A A.2 (hγA A ▸ mem_image_of_mem _ ht)
    obtain ⟨x, hx, hxp⟩ : γ A t ∈ place u '' P.pts := hR.edge_points ▸
      ⟨hA.1, F.erase z, (by rw [Finset.card_erase_of_mem hz, hF]),
        ⟨s, hs, (Finset.erase_subset z F).trans hFs⟩,
        mem_cell_of_subset hc (Finset.erase_subset z F) fun y hy => by
          by_cases hyz : y = z
          · rw [hyz, h0]
          · exact hc.1 y fun h => hy (Finset.mem_erase.2 ⟨hyz, h⟩)⟩
    have hxF : x.1 ⊆ F := subset_of_place_mem_cell hu hx (hxp ▸ hc)
    exact ⟨x, ⟨K.mem_triangles.2 ⟨s, hfull.complete x hx s hs (hxF.trans hFs), hFs, hF⟩, hx, hxF⟩,
      hxp⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpair : ∀ A : S, ∃ x, P.IsIncidence F x ∧ place u x = γ A 0 ∧
      place u (P.partner F x) = γ A 1 := by
    intro A
    obtain ⟨x, hi, hx0⟩ := hend A 0 h01 ((hγr A 0 h01).2 (Or.inl rfl))
    refine ⟨x, hi, hx0, ?_⟩
    have hmem := hR.partner_mem F x hi
    rw [hcomp A A.2 _ (hx0 ▸ hγA A ▸ mem_image_of_mem _ h01), ← hγA A] at hmem
    obtain ⟨t, ht, hte⟩ := hmem
    have hrim : γ A t ∈ rim F := hte ▸
      place_mem_rim hu hi.partner.2.1 hi.partner.2.2 (by omega)
    rcases (hγr A t ht).1 hrim with rfl | rfl
    · exact absurd (injOn_place hu hi.partner.2.1 hi.2.1 (hte.symm.trans hx0.symm)) hi.partner_ne
    · exact hte.symm
  choose x hxi hx0 hx1 using hpair
  refine ⟨S, γ, x, hSfin, hSdis, hSeq, fun A => ⟨hγc A, hγi A, hγA A, hγF A, hγr A⟩,
    fun A => ⟨hxi A, hx0 A, hx1 A⟩, fun y hy => ?_⟩
  have hyF : place u y ∈ rim F := place_mem_rim hu hy.2.1 hy.2.2 (by omega)
  have hyτ : place u y ∈ τ := (hR.edge_points.ge (mem_image_of_mem _ hy.2.1)).1
  obtain ⟨A, hA, hyA⟩ : place u y ∈ ⋃₀ S := hSeq.ge ⟨hyτ, hyF.1⟩
  rw [show A = _ from (hγA ⟨A, hA⟩).symm] at hyA
  obtain ⟨t, ht, hte⟩ := hyA
  refine ⟨⟨A, hA⟩, ?_⟩
  rcases (hγr _ t ht).1 (hte ▸ hyF) with rfl | rfl
  · exact Or.inl (injOn_place hu hy.2.1 (hxi _).2.1 (hte.symm.trans (hx0 _).symm))
  · exact Or.inr (injOn_place hu hy.2.1 (hxi _).partner.2.1 (hte.symm.trans (hx1 _).symm))

/-- The arcs of a realisation in one triangle are straightened. -/
theorem exists_triangle_map (hfull : IsFull T P) (hu : IsPlacing P u) (hτ : IsTrace T τ)
    (hR : Realises T P u τ) (hnr : HasNoReturn P) (hv : IsPlacing P v) {F : Finset V}
    (hF : F.card = 3) (hFT : ∃ s ∈ T, F ⊆ s) {h : (V → ℝ) → V → ℝ} (hh : IsCellHomeo 2 h)
    (hpl : ∀ x ∈ P.pts, h (place u x) = place v x) :
    ∃ φ : (V → ℝ) → V → ℝ, BijOn φ (cell F) (cell F) ∧ ContinuousOn φ (cell F) ∧
      EqOn φ h (rim F) ∧ φ '' (τ ∩ cell F) = chordsIn P v F := by
  classical
  obtain ⟨S, γ, x, hSfin, hSdis, hSeq, hγ, hx, hall⟩ := hR.exists_arcs hfull hu hτ hF hFT
  choose hγc hγi hγA hγF hγr using hγ
  choose hxi hx0 hx1 using hx
  have hsub : ∀ A ∈ S, A ⊆ τ ∩ cell F := fun A hA => hSeq ▸ subset_sUnion_of_mem hA
  have hγm : ∀ A, MapsTo (γ A) (Icc 0 1) (cell F) := fun A =>
    mapsTo_iff_image_subset.2 (by rw [hγA A]; exact hγF A)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set c := coneMap F h with hcdef
  have hcb : BijOn c (cell F) (cell F) := hh.bijOn_coneMap hF.le
  obtain ⟨-, hcc, hcr⟩ : _ ∧ ContinuousOn c (cell F) ∧ EqOn c h (rim F) :=
    hh.isCellMap.coneMap (k := 2) hF.le
  have hrr := hh.bijOn_rim (k := 2) hF.le
  have hγ0 : ∀ A, c (γ A 0) = place v (x A) := fun A => by
    rw [hcr ((hγr A 0 h01).2 (Or.inl rfl)), ← hx0 A, hpl _ (hxi A).2.1]
  have hγ1 : ∀ A, c (γ A 1) = place v (P.partner F (x A)) := fun A => by
    rw [hcr ((hγr A 1 h11).2 (Or.inr rfl)), ← hx1 A, hpl _ (hxi A).partner.2.1]
  have := hSfin.to_subtype
  obtain ⟨g, hgb, hgc, hgr, hgseg⟩ := exists_triangle_straightening hF
    (γ := fun A => c ∘ γ A) (fun A => hcc.comp (hγc A) (hγm A))
    (fun A => hcb.injOn.comp (hγi A) (hγm A)) (fun A t ht => hcb.mapsTo (hγm A ht))
    (fun A t ht => by
      refine Iff.trans ⟨fun hr => ?_, fun hr => ?_⟩ (hγr A t ht)
      · obtain ⟨y, hy, hye⟩ := hrr.surjOn hr
        rw [← hcr hy] at hye
        rwa [← hcb.injOn hy.1 (hγm A ht) hye]
      · change c (γ A t) ∈ rim F
        rw [hcr hr]
        exact hrr.mapsTo hr)
    (fun A z hz h0 h1 => by
      simp only [Function.comp_apply, hγ0, hγ1, place_eq_zero_iff hv (hxi A).2.1,
        place_eq_zero_iff hv (hxi A).partner.2.1] at h0 h1
      have key : ∀ y, P.IsIncidence F y → z ∉ y.1 → y.1 = F.erase z := fun y hy hzy =>
        Finset.eq_of_subset_of_card_le (fun a ha => Finset.mem_erase.2
          ⟨fun e => hzy (e ▸ ha), hy.2.2 ha⟩)
          (by rw [Finset.card_erase_of_mem hz, hF, P.card_fst hy.2.1])
      exact hnr F (x A) (hxi A)
        ((key _ (hxi A).partner h1).trans (key _ (hxi A) h0).symm))
    (fun A B hAB => by
      change Disjoint ((c ∘ γ A) '' Icc 0 1) ((c ∘ γ B) '' Icc 0 1)
      rw [image_comp, image_comp, hγA, hγA, disjoint_iff_inter_eq_empty,
        ← hcb.injOn.image_inter (hγF A) (hγF B),
        (show Disjoint (A : Set (V → ℝ)) B from hSdis A.2 B.2 fun e => hAB (Subtype.ext e)).inter_eq, image_empty])
  refine ⟨g ∘ c, hgb.comp hcb, hgc.comp hcc hcb.mapsTo,
    fun w hw => ?_, ?_⟩
  · change g (c w) = h w
    rw [hcr hw]
    exact hgr (hrr.mapsTo hw)
  have himg : ∀ A : S, (g ∘ c) '' A =
      segment ℝ (place v (x A)) (place v (P.partner F (x A))) := fun A => by
    rw [← hγA A, ← hγ0, ← hγ1, image_comp, ← image_comp c]
    exact hgseg A
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← hSeq] at hw
    obtain ⟨A, hA, hwA⟩ := hw
    exact ⟨x ⟨A, hA⟩, hxi _, himg ⟨A, hA⟩ ▸ mem_image_of_mem _ hwA⟩
  · rintro ⟨y, hy, hp⟩
    obtain ⟨A, hyA⟩ := hall y hy
    have hseg : segment ℝ (place v y) (place v (P.partner F y)) =
        segment ℝ (place v (x A)) (place v (P.partner F (x A))) := by
      rcases hyA with rfl | rfl
      · rfl
      · rw [(hxi A).partner_partner, segment_symm]
    rw [hseg, ← himg A] at hp
    exact image_mono (hsub A A.2) hp

omit [LinearOrder V] in
/-- Homeomorphisms of the edges and of the triangles of `T` are continued by cones over the
tetrahedra. -/
theorem exists_cellHomeo_of_triangles (hT : IsManifoldComplex T) {h₂ : (V → ℝ) → V → ℝ}
    (hh₂ : IsCellHomeo 2 h₂)
    (φ : {F : Finset V // F.card = 3 ∧ ∃ s ∈ T, F ⊆ s} → (V → ℝ) → V → ℝ)
    (hφ : ∀ F, BijOn (φ F) (cell F.1) (cell F.1) ∧ ContinuousOn (φ F) (cell F.1) ∧
      EqOn (φ F) h₂ (rim F.1)) :
    ∃ h : (V → ℝ) → V → ℝ, IsCellHomeo 4 h ∧
      (∀ s ∈ T, ∀ p ∈ rim s, ∀ t ∈ Icc (0 : ℝ) 1, h (radial s t p) = radial s t (h p)) ∧
      (∀ e : Finset V, e.card ≤ 2 → EqOn h h₂ (cell e)) ∧
      ∀ F, EqOn h (φ F) (cell F.1) := by
  classical
  let ψ : Finset V → (V → ℝ) → V → ℝ := fun F =>
    if hF : F.card = 3 ∧ ∃ s ∈ T, F ⊆ s then φ ⟨F, hF⟩ else coneMap F h₂
  have hψ : ∀ F : Finset V, F.card = 2 + 1 → BijOn (ψ F) (cell F) (cell F) ∧
      ContinuousOn (ψ F) (cell F) ∧ EqOn (ψ F) h₂ (rim F) := fun F hF => by
    by_cases h : F.card = 3 ∧ ∃ s ∈ T, F ⊆ s
    · rw [show ψ F = φ ⟨F, h⟩ from dif_pos h]
      exact hφ _
    · rw [show ψ F = coneMap F h₂ from dif_neg h]
      exact ⟨hh₂.bijOn_coneMap hF.le, (hh₂.isCellMap.coneMap hF.le).2⟩
  set h₃ := extendStep 3 h₂ ψ
  have hh₃ : IsCellHomeo 3 h₃ := hh₂.extendStep hψ
  set h₄ := extendStep 4 h₃ fun s => coneMap s h₃
  refine ⟨h₄, hh₃.extendStep fun s hs =>
      ⟨hh₃.bijOn_coneMap hs.le, (hh₃.isCellMap.coneMap hs.le).2⟩,
    fun s hs p hp t ht => ?_, fun e he w hw => ?_, fun F w hw => ?_⟩
  · have h4 := hT.card_eq s hs
    have hcone : ∀ w ∈ cell s, h₄ w = coneMap s h₃ w := fun w hw =>
      extendStep_of_card_eq (hh₃.isCellMap.coneMap h4.le).2.2 hw h4
    rw [hcone _ (radial_mem_cell hp.1 ht.1 ht.2), hcone p hp.1, coneMap_radial hp ht.1,
      coneMap_of_mem_rim hp]
  · exact (extendStep_of_card_le hw (by omega)).trans (extendStep_of_card_le hw (by omega))
  · exact (extendStep_of_card_le hw F.2.1.le).trans
      ((extendStep_of_card_eq (hψ F.1 F.2.1).2.2 hw F.2.1).trans (congrFun (dif_pos F.2) w))

/-- **Straightening.** -/
theorem exists_straightening (hT : IsManifoldComplex T) (hfull : IsFull T P) (hu : IsPlacing P u)
    (hτ : IsTrace T τ) (hR : Realises T P u τ) (hnr : HasNoReturn P) (hv : IsPlacing P v) :
    ∃ h : (V → ℝ) → V → ℝ, IsCellHomeo 4 h ∧
      (∀ s ∈ T, ∀ p ∈ rim s, ∀ t ∈ Icc (0 : ℝ) 1, h (radial s t p) = radial s t (h p)) ∧
      (∀ x ∈ P.pts, h (place u x) = place v x) ∧ h '' τ = chordSet P v := by
  classical
  obtain ⟨h₂, hh₂, hpl⟩ := exists_edge_homeo hu hv
  choose φ hφ using fun F : {F : Finset V // F.card = 3 ∧ ∃ s ∈ T, F ⊆ s} =>
    exists_triangle_map hfull hu hτ hR hnr hv F.2.1 F.2.2 hh₂ hpl
  obtain ⟨h₄, hh₄, hrad, hedge, htri'⟩ := exists_cellHomeo_of_triangles hT hh₂ φ
    fun F => ⟨(hφ F).1, (hφ F).2.1, (hφ F).2.2.1⟩
  have htri : ∀ F : Finset V, (hF : F.card = 3 ∧ ∃ s ∈ T, F ⊆ s) → ∀ w ∈ cell F,
      h₄ w = φ ⟨F, hF⟩ w := fun F hF w hw => htri' ⟨F, hF⟩ hw
  refine ⟨h₄, hh₄, hrad, fun x hx => ?_, ?_⟩
  · exact (hedge _ (P.card_fst hx).le (place_mem_cell hu hx)).trans (hpl x hx)
  · ext p
    rw [mem_chordSet_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨G, hG, ⟨s, hs, hGs⟩, hwG⟩ := hτ.subset_skeleton hw
      obtain ⟨F, hGF, hFs, hF⟩ :=
        Finset.exists_subsuperset_card_eq hGs hG (by rw [hT.card_eq s hs]; norm_num)
      have hF' : F.card = 3 ∧ ∃ s ∈ T, F ⊆ s := ⟨hF, s, hs, hFs⟩
      refine ⟨F, ?_⟩
      rw [htri F hF' w (cell_mono hGF hwG), ← (hφ ⟨F, hF'⟩).2.2.2]
      exact mem_image_of_mem _ ⟨hw, cell_mono hGF hwG⟩
    · rintro ⟨F, hp⟩
      obtain ⟨x, hx, -⟩ := id hp
      obtain ⟨s, hs, hFs, hF⟩ := K.mem_triangles.1 hx.1
      have hF' : F.card = 3 ∧ ∃ s ∈ T, F ⊆ s := ⟨hF, s, hfull.subset s hs, hFs⟩
      rw [← (hφ ⟨F, hF'⟩).2.2.2] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      exact ⟨w, hw.1, htri F hF' w hw.2⟩

/-- A cell homeomorphism which takes places to places carries a realisation to a realisation. -/
theorem Realises.image (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hR : Realises T P u τ) (hu : IsPlacing P u) {h : (V → ℝ) → V → ℝ} (hh : IsCellHomeo 4 h)
    (hpl : ∀ x ∈ P.pts, h (place u x) = place v x) : Realises T P v (h '' τ) := by
  have hcard : ∀ t ∈ T, t.card ≤ 4 := fun t ht => (hT.card_eq t ht).le
  have hsub : τ ⊆ polyhedron T := fun p hp => (hτ.subset_interior hp).1
  refine ⟨?_, fun F x hi => ?_, fun F hF p hp => ?_⟩
  · rw [← image_congr hpl, ← image_image h (place u), ← hR.edge_points]
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hm⟩
      exact mem_image_of_mem h ⟨hp, (hh.apply_mem_skeleton_iff hcard (hsub hp) 2).1 hm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem h hp.1, (hh.apply_mem_skeleton_iff hcard (hsub hp.1) 2).2 hp.2⟩
  · obtain ⟨s, hs, hFs, hF⟩ := K.mem_triangles.1 hi.1
    rw [← hpl _ hi.2.1, ← hpl _ hi.partner.2.1, ← hh.image_inter_cell hcard hsub (by omega),
      ← hh.image_connectedComponentIn (by omega) inter_subset_right _
        (cell_mono hi.2.2 (place_mem_cell hu hi.2.1))]
    exact mem_image_of_mem h (hR.partner_mem F x hi)
  · obtain ⟨q, hq, rfl⟩ := (hh.image_inter_cell hcard hsub (s := F) (by omega)).ge hp
    obtain ⟨y, hy, hyr⟩ := hR.meets_rim F hF q hq
    refine ⟨h y, ?_, (hh.apply_mem_rim_iff (by omega) hyr.1).2 hyr⟩
    rw [← hh.image_inter_cell hcard hsub (by omega),
      ← hh.image_connectedComponentIn (by omega) inter_subset_right q hq.2]
    exact mem_image_of_mem h hy

/-- **A bad pattern at other places**: without returns, at any places the chords are a trace
realising the pattern and have a bad fill. -/
theorem IsBadPattern.hasBadFill_chordSet (hT : IsManifoldComplex T) (hP : IsBadPattern T K P)
    (hnr : HasNoReturn P) (hv : IsPlacing P v) :
    IsTrace T (chordSet P v) ∧ Realises T P v (chordSet P v) ∧ HasBadFill T (chordSet P v) := by
  obtain ⟨hfull, -, u, τ, hu, hτ, hR, hb⟩ := hP
  obtain ⟨h, hh, hrad, hpl, he⟩ := exists_straightening hT hfull hu hτ hR hnr hv
  rw [← he]
  exact ⟨hh.isTrace_image hT hτ, hR.image hT hτ hu hh hpl,
    hh.hasBadFill_image hT hrad hτ hb⟩

end EquivariantSphere

end
