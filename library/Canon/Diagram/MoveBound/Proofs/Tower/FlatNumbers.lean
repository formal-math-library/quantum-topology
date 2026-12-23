/-
The flat numbers of a normal surface are bounded by its coordinates.
-/
import Canon.Manifold3.Hierarchy.Proofs.First.FlatOfNormal
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.ElementaryDisc

/-!
# The size of flat numbers

The discs of a normal surface in a tetrahedron of a listed manifold are connected and disjoint, so
the pieces that they form there are no more.  So the numbers of the flat surface that the normal
surface is carried to are bounded by the coordinates, up to the sixteen parts of a tetrahedron.
The homeomorphism that carries it there keeps the supports of the points.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_flat_of_normal`.
-/

open Set Function Topology Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)}

/-- A point of the simplex of the numbers of a member is read from the tetrahedron. -/
theorem exists_placeMap_comp
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)} (hV : ∀ t, Injective (V t))
    {t : Fin (tetraList d).length} {l : List ℕ}
    (hlV : ∀ v, v ∈ range (V t) ↔ (v : ℕ) ∈ l) {w : Fin (usedLabels d).length → ℝ}
    (hw : w ∈ Canon.closedSimplex (memberNumbers l)) :
    ∃ a : stdSimplex ℝ (Fin 4), placeMap V t a ∘ labelAt = w := by
  classical
  obtain ⟨⟨h0, h1⟩, hz⟩ := hw
  have hout : ∀ x, x ∉ range (V t) → spreadWeights w x = 0 := fun x hx =>
    Finset.sum_eq_zero fun i hi => hz i fun hil => hx ((hlV x).2
      ((Finset.mem_filter.1 hi).2 ▸ (Finset.mem_filter.1 hil).2))
  let a : stdSimplex ℝ (Fin 4) := ⟨fun b => spreadWeights w (V t b),
    fun b => Finset.sum_nonneg fun i _ => h0 i, by
      rw [← Finset.sum_image (f := spreadWeights w) fun a _ b _ e => hV t e,
        Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hout x fun ⟨b, hb⟩ =>
          hx (Finset.mem_image.2 ⟨b, Finset.mem_univ b, hb⟩), ← h1]
      exact Finset.sum_fiberwise Finset.univ labelAt w⟩
  refine ⟨a, funext fun i => ?_⟩
  rw [comp_apply, ← spreadWeights_labelAt w i]
  by_cases h : labelAt i ∈ range (V t)
  · obtain ⟨b, hb⟩ := h
    rw [← hb]
    exact placeMap_apply_label hV t _ b
  · rw [hout _ h]
    exact placeMap_apply_of_notMem t _ fun b e => h ⟨b, e⟩

/-- There are no more pieces of a normal surface in a tetrahedron than discs there. -/
theorem apply_le_of_pieces (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)} (hV : ∀ t, Injective (V t))
    (hmem : ∀ t, ∃ l ∈ d.2, ∀ v, v ∈ range (V t) ↔ (v : ℕ) ∈ l) {B : ℕ}
    {D : Set (tetrahedraSpace d)} {v : (listTriangulation d).NormalDiscType → ℕ}
    (hB : ∀ τ, v τ ≤ B) (hD : (listTriangulation d).IsNormalSurfaceWithCoordinates D v)
    (t : Fin (tetraList d).length) {y : Fin (tetraList d).length × Fin 10 → ℕ}
    (hoct : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0)
    (hP : ∃ P : (Σ k : Fin 10, Fin (y (t, k))) → Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsPieceOfType p.1 (P p)) ∧ Pairwise (fun p q => Disjoint (P p) (P q)) ∧
          {z : stdSimplex ℝ (Fin 4) |
            ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D} = ⋃ p, P p)
    (k : Fin 10) : y (t, k) ≤ 16 * B := by
  classical
  obtain ⟨P, hPt, hPd, hPU⟩ := hP
  obtain ⟨l, hl, hlV⟩ := hmem t
  set F : Finset (Fin (usedLabels d).length) := memberNumbers l with hFdef
  have hF : F ∈ (listTriangulation d).simplicesOfDim 3 :=
    (mem_tets_listTriangulation hd).2 ⟨l, hl, rfl⟩
  obtain ⟨E, hE, -, hEU⟩ := hD.exists_discs F hF
  let u : stdSimplex ℝ (Fin 4) → Fin (usedLabels d).length → ℝ := fun z =>
    placeMap V t z ∘ labelAt
  have hmemz : ∀ z : stdSimplex ℝ (Fin 4), placeMap V t z ∈ tetrahedraSpace d := fun z =>
    mem_iUnion₂.2 ⟨l, hl, placeMap_mem_stdSimplex t hV z, fun w hw =>
      placeMap_apply_of_notMem t _ fun b e => hw
        (Finset.mem_filter.2 ⟨Finset.mem_univ w, (hlV w).1 ⟨b, e⟩⟩)⟩
  have hspread : ∀ z, spreadWeights (u z) = placeMap V t z := fun z =>
    (comp_labelAt_mem (hmemz z)).2
  have huinj : Injective u := fun z z' h => Subtype.ext
    (placeMap_injective hV t
      ((hspread z).symm.trans ((congrArg spreadWeights h).trans (hspread z'))))
  have hu : Continuous u := continuous_pi fun i => (continuous_apply (labelAt i)).comp
    ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hnormal : ∀ p, IsNormalDisc (P p) := fun p => by
    have h7 : p.1.val < 7 := by
      by_contra h
      have h0 : y (t, p.1) = 0 := hoct t p.1 (not_lt.1 h)
      exact absurd p.2.isLt (by omega)
    have hp := hPt p
    rw [show p.1 = (⟨p.1, h7⟩ : Fin 7).castLE (by norm_num) from Fin.ext rfl,
      isPieceOfType_disc] at hp
    have hne := (by decide : ∀ k : Fin 7, (separatedCorners k).Nonempty ∧
      separatedCorners k ≠ Finset.univ) ⟨p.1, h7⟩
    exact hp.isNormalDisc hne.1 hne.2
  have := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have hclosedu : ∀ p, IsClosed (u '' P p) := fun p =>
    ((hnormal p).isClosed.isCompact.image hu).isClosed
  have hsub : ∀ p, ∀ z ∈ P p, u z ∈ ⋃ i, E i := fun p z hz => by
    obtain ⟨hz', hzD⟩ := hPU.superset (mem_iUnion_of_mem p hz)
    rw [hEU]
    refine ⟨⟨⟨u z, (comp_labelAt_mem (hmemz z)).1⟩, ?_, rfl⟩, ?_⟩
    · show (listTriangulation d).homeo ⟨u z, _⟩ ∈ D
      rwa [show (listTriangulation d).homeo ⟨u z, (comp_labelAt_mem (hmemz z)).1⟩ = ⟨_, hz'⟩
        from Subtype.ext (hspread z)]
    · refine ⟨?_, fun i hi => placeMap_apply_of_notMem t _ fun b e => hi
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, (hlV _).1 ⟨b, e⟩⟩)⟩
      obtain ⟨s, -, hs, -⟩ := mem_iUnion₂.1 (comp_labelAt_mem (hmemz z)).1
      exact hs
  choose z hz using fun p => (hnormal p).nonempty
  choose f hf using fun p => mem_iUnion.1 (hsub p (z p) (hz p))
  -- a disc meets only one piece
  have hinj : Injective f := fun p q h => by
    by_contra hne
    have hcover : E (f p) ⊆ u '' P p ∪ ⋃ r : {r // r ≠ p}, u '' P r := fun w hw => by
      obtain ⟨⟨⟨w', hw'⟩, hwD, rfl⟩, hwF⟩ := hEU.subset (mem_iUnion_of_mem (f p) hw)
      obtain ⟨a, ha⟩ : ∃ a : stdSimplex ℝ (Fin 4), u a = w' := exists_placeMap_comp hV hlV hwF
      have haD : a ∈ ⋃ r, P r := hPU ▸ ⟨hmemz a, by
        have e : (⟨placeMap V t a, hmemz a⟩ : tetrahedraSpace d) =
            (listTriangulation d).homeo ⟨w', hw'⟩ :=
          Subtype.ext ((hspread a).symm.trans (congrArg spreadWeights ha))
        rw [e]; exact hwD⟩
      obtain ⟨r, hr⟩ := mem_iUnion.1 haD
      rcases eq_or_ne r p with rfl | hrp
      · exact Or.inl ⟨a, hr, ha⟩
      · exact Or.inr (mem_iUnion_of_mem ⟨r, hrp⟩ ⟨a, hr, ha⟩)
    have hdisj : Disjoint (u '' P p) (⋃ r : {r // r ≠ p}, u '' P r) :=
      disjoint_iUnion_right.2 fun r => (disjoint_image_iff huinj).2 (hPd r.2.symm)
    obtain ⟨w, -, hwp, hwr⟩ := isPreconnected_closed_iff.1
      (Canon.Triangulation.IsElementaryDisc.isPreconnected (hE (f p)))
      (u '' P p) (⋃ r : {r // r ≠ p}, u '' P r) (hclosedu p)
      (isClosed_iUnion_of_finite fun r => hclosedu r.1) hcover
      ⟨u (z p), hf p, mem_image_of_mem u (hz p)⟩
      ⟨u (z q), h ▸ hf q, mem_iUnion_of_mem ⟨q, Ne.symm hne⟩ (mem_image_of_mem u (hz q))⟩
    exact disjoint_left.1 hdisj hwp hwr
  have hcard :
      Fintype.card {τ : (listTriangulation d).NormalDiscType // τ.tetrahedron = F} ≤ 16 := by
    have hF4 : F.card = 4 := card_memberNumbers hd hl
    refine (Fintype.card_le_of_injective
      (fun τ => (⟨τ.1.1.2, Finset.mem_powerset.2 (τ.1.2.2.1.trans τ.2.le)⟩ : F.powerset))
      fun a b h => Subtype.ext (Subtype.ext
        (Prod.ext (a.2.trans b.2.symm) (congrArg Subtype.val h)))).trans ?_
    rw [Fintype.card_coe, Finset.card_powerset, hF4]
    norm_num
  calc y (t, k) ≤ Fintype.card (Σ k : Fin 10, Fin (y (t, k))) := by
        simpa using Fintype.card_le_of_injective
          (fun j : Fin (y (t, k)) => (⟨k, j⟩ : Σ k : Fin 10, Fin (y (t, k))))
          fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
    _ ≤ _ := Fintype.card_le_of_injective f hinj
    _ ≤ 16 * B := by
        simp only [Fintype.card_sigma, Fintype.card_fin]
        exact (Finset.sum_le_card_nsmul _ _ B fun τ _ => hB _).trans
          (Nat.mul_le_mul hcard le_rfl)

/-- A map of a double that keeps the simplices keeps the labels without weight. -/
theorem fold_apply_eq_zero_of_keeps {m N : ℕ} {V : Fin m → Fin 4 → Fin N}
    (hV : ∀ t, Injective (V t)) {g : TetrahedralGluing (Fin (m + m))}
    {fold : g.space → Fin N → ℝ}
    (hfold : ∀ t z, fold (Quot.mk g.Glued ⟨sideCopy false t, z⟩) = placeMap V t z)
    {f : g.space ≃ₜ g.space} (hf : ∀ t F, f '' g.simplexSet t F = g.simplexSet t F)
    {p : g.space} (hp : ∃ t z, p = Quot.mk g.Glued ⟨sideCopy false t, z⟩) {w : Fin N}
    (hw : fold p w = 0) : fold (f p) w = 0 := by
  classical
  obtain ⟨t, z, rfl⟩ := hp
  have h := mem_image_of_mem f (show Quot.mk g.Glued ⟨sideCopy false t, z⟩ ∈
    g.simplexSet (sideCopy false t) {b | (z : Fin 4 → ℝ) b ≠ 0} from
      ⟨z, fun i hi => by simpa using hi, rfl⟩)
  rw [hf] at h
  obtain ⟨z', hz', he⟩ := h
  rw [← he, hfold]
  rw [hfold] at hw
  by_cases h : w ∈ range (V t)
  · obtain ⟨b, rfl⟩ := h
    rw [placeMap_apply_label hV] at hw ⊢
    exact hz' b (by simpa using hw)
  · exact placeMap_apply_of_notMem t _ fun b e => h ⟨b, e⟩

/-- **A normal surface is carried to the flat surface of bounded numbers** by a homeomorphism
that keeps the supports. -/
theorem exists_bounded_flat_of_normal (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d)) {D : Set (tetrahedraSpace d)}
    {v : (listTriangulation d).NormalDiscType → ℕ}
    (hD : (listTriangulation d).IsNormalSurfaceWithCoordinates D v) {B : ℕ} (hB : ∀ τ, v τ ≤ B) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ) (φ : tetrahedraSpace d ≃ₜ tetrahedraSpace d),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ i, y i ≤ 16 * B) ∧
      (∀ x w, (φ x : Fin (d.1 + 1) → ℝ) w = 0 ↔ (x : Fin (d.1 + 1) → ℝ) w = 0) ∧
      Subtype.val '' (φ '' D) = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
        flatBand y t {0} := by
  classical
  obtain ⟨V, hlab, hV, hrange, hmem, hspace⟩ := exists_memberLabels hd
  obtain ⟨y, hoct, hpieces⟩ :=
    exists_pieces_of_normal hd (strictMono_of_cornerLabel hd hlab) hmem hD
  have hbound : ∀ i, y i ≤ 16 * B := fun i => by
    rcases Nat.lt_or_ge i.2.val 7 with hk | hk
    · exact apply_le_of_pieces hd hV hmem hB hD i.1 hoct (hpieces i.1) i.2
    · exact (hoct i.1 i.2 hk).trans_le (Nat.zero_le _)
  have hsp : (tetraSpan V).space = tetrahedraSpace d := by
    ext x
    rw [space_tetraSetComplex, mem_iUnion, hspace]
    refine exists_congr fun t => ?_
    rw [← image_placeMap_eq_closedFace hV, image_univ]
    rfl
  let u : (tetraSpan V).space ≃ₜ tetrahedraSpace d := Homeomorph.setCongr hsp
  have hM : TopManifold.IsTopologicalManifold 3 (tetraSpan V).space :=
    (TopManifold.IsTopologicalManifold.ofOther hX.1).of_homeomorph u.symm
  have hset : Injective (tetraSet V) := fun t t' h => hrange t t' (by
    simpa [tetraSet] using congrArg (fun s : Finset _ => (s : Set (Fin (d.1 + 1)))) h)
  obtain ⟨g, hg, hsame, -, -⟩ := exists_doublePairing hV (degree_triangle hV hset hM).1
  obtain ⟨fold, sec, hfold, hsecfold, hsec, -⟩ := exists_fold_sections hV hset hM hg hsame
  let q : Bool → Fin (tetraList d).length → stdSimplex ℝ (Fin 4) → g.space := fun k t z =>
    Quot.mk g.Glued ⟨sideCopy k t, z⟩
  set S : Set g.space := (fun p => u (fold p)) ⁻¹' D
  let y₂ : Fin ((tetraList d).length + (tetraList d).length) × Fin 10 → ℕ :=
    fun p => y ((sideOf p.1).2, p.2)
  have hZ : ∀ k t, g.tetrahedronPart (sideCopy k t) S =
      {z : stdSimplex ℝ (Fin 4) | ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D} :=
    fun k t => Set.ext fun z => by
      have e : (u (fold (q k t z)) : Fin (d.1 + 1) → ℝ) = placeMap V t z := hfold k t z
      refine ⟨fun (h : u (fold (q k t z)) ∈ D) => ⟨e ▸ (u (fold (q k t z))).2, ?_⟩,
        fun ⟨hz, h⟩ => show u (fold (q k t z)) ∈ D from ?_⟩
      · exact Set.mem_of_eq_of_mem (Subtype.ext e.symm) h
      · exact Set.mem_of_eq_of_mem (Subtype.ext e) h
  have hS : g.HasPieceCoordinates S y₂ := by
    intro w
    obtain ⟨k, t, rfl⟩ : ∃ k t, sideCopy k t = w := ⟨_, _, sideCopy_sideOf w⟩
    rw [hZ]
    have key : ∀ t', t' = t → ∃ P : (Σ i : Fin 10, Fin (y (t', i))) → Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsPieceOfType p.1 (P p)) ∧ Pairwise (fun p p' => Disjoint (P p) (P p')) ∧
          {z : stdSimplex ℝ (Fin 4) |
            ∃ hz : placeMap V t z ∈ tetrahedraSpace d, ⟨_, hz⟩ ∈ D} = ⋃ p, P p :=
      fun t' e => by subst e; exact hpieces _
    exact key _ (congrArg Prod.snd (sideOf_sideCopy k t))
  have hy : IsLabelledNumbers V y :=
    isLabelledNumbers_of_pieces hV hrange hoct hS (hZ false)
  have hy₂ : IsFlatCoordinates g y₂ :=
    hy.isFlatCoordinates_fold (π := fun w => (sideOf w).2) fun f b hb => (hg f.1 f.2).2 b hb
  obtain ⟨H, -, -, himg, hsimp⟩ :=
    hS.isNormallyIsotopic (hasPieceCoordinates_flatSurface hy₂)
  have hrep : ∀ x, ∃ t z, sec false x = q false t z := fun x => by
    obtain ⟨t, z, hz⟩ := (hspace _).1 (u x).2
    refine ⟨t, z, ?_⟩
    rw [show x = fold (q false t z) from Subtype.ext (hz.symm.trans (hfold false t z).symm)]
    exact hsecfold false t z
  have hkeep : ∀ f : g.space ≃ₜ g.space,
      (∀ t F, f '' g.simplexSet t F = g.simplexSet t F) → ∀ x,
        ∃ t z, f (sec false x) = q false t z := fun f hf x => exists_mk_of_keeps hf (hrep x)
  have hback : ∀ f : g.space ≃ₜ g.space,
      (∀ t F, f '' g.simplexSet t F = g.simplexSet t F) → ∀ x,
        sec false (fold (f (sec false x))) = f (sec false x) := fun f hf x => by
    obtain ⟨t, z, hx⟩ := hkeep f hf x
    rw [hx]
    exact hsecfold false t z
  have hsymm : ∀ t F, (H 1).symm '' g.simplexSet t F = g.simplexSet t F := fun t F => by
    conv_lhs => rw [← hsimp 1 t F]
    exact (H 1).symm_image_image _
  obtain ⟨φ₀, hφ₀⟩ := exists_homeomorph_of_retraction fold (sec false) (hsec false) (H 1)
    (hback (H 1) (hsimp 1)) (hback (H 1).symm hsymm)
  let φ : tetrahedraSpace d ≃ₜ tetrahedraSpace d := u.symm.trans (φ₀.trans u)
  have hφ : ∀ x, φ x = u (fold (H 1 (sec false (u.symm x)))) := fun x =>
    congrArg u (hφ₀ (u.symm x))
  have hband : ∀ t, flatBand y₂ (sideCopy false t) {0} = flatBand y t {0} := fun t => by
    ext z
    simp [flatBand, discLevel, cornerLevel, squareLevel, edgeGaps, edgeCount, arcSum, y₂]
  have hsupp : ∀ x w, (φ x : Fin (d.1 + 1) → ℝ) w = 0 ↔ (x : Fin (d.1 + 1) → ℝ) w = 0 :=
    fun x w => by
      have key : ∀ f : g.space ≃ₜ g.space, (∀ t F, f '' g.simplexSet t F = g.simplexSet t F) →
          ∀ p, (∃ t z, p = q false t z) → (fold p : Fin (d.1 + 1) → ℝ) w = 0 →
            (fold (f p) : Fin (d.1 + 1) → ℝ) w = 0 := fun f hf p hp =>
        fold_apply_eq_zero_of_keeps (fold := fun p => (fold p : Fin (d.1 + 1) → ℝ)) hV
          (hfold false) hf hp
      have e : (fold (sec false (u.symm x)) : Fin (d.1 + 1) → ℝ) = x :=
        congrArg Subtype.val (hsec false (u.symm x))
      rw [hφ]
      refine ⟨fun h => ?_, fun h => key (H 1) (hsimp 1) _ (hrep _) (e ▸ h)⟩
      have := key (H 1).symm hsymm _ (hkeep (H 1) (hsimp 1) _) h
      rwa [Homeomorph.symm_apply_apply, e] at this
  refine ⟨V, y, φ, hlab, hy, hbound, hsupp, ?_⟩
  ext p
  simp only [mem_iUnion, image_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxS : sec false (u.symm x) ∈ S := by
      show u (fold (sec false (u.symm x))) ∈ D
      rwa [hsec, u.apply_symm_apply]
    obtain ⟨t, z, hz⟩ := hkeep (H 1) (hsimp 1) (u.symm x)
    refine ⟨t, z, ?_, ?_⟩
    · rw [← hband, ← hy₂.tetrahedronPart_flatSurface]
      show q false t z ∈ flatSurface y₂ g
      rw [← hz, ← himg]
      exact mem_image_of_mem _ hxS
    · show placeMap V t z = (φ x : Fin (d.1 + 1) → ℝ)
      rw [hφ]
      rw [hz]
      exact (hfold false t z).symm
  · rintro ⟨t, z, hz, rfl⟩
    rw [← hband, ← hy₂.tetrahedronPart_flatSurface] at hz
    obtain ⟨s, hs, hsq⟩ := himg.symm ▸ (show q false t z ∈ flatSurface y₂ g from hz)
    have hs' : sec false (fold s) = s := by
      have h := hback (H 1).symm hsymm (fold (q false t z))
      rwa [hsecfold, show Quot.mk g.Glued ⟨sideCopy false t, z⟩ = H 1 s from hsq.symm,
        Homeomorph.symm_apply_apply] at h
    refine ⟨u (fold s), hs, ?_⟩
    show (φ (u (fold s)) : Fin (d.1 + 1) → ℝ) = _
    rw [hφ]
    rw [u.symm_apply_apply, hs', hsq]
    exact hfold false t z

end LowDimensionalTopology.Tower
