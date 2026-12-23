/-
The space of a composite of decorated bordisms and a gluing of manifolds.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.Lemmas.DefectTQFT.Bord.Staircase
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.CompositeHalves
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndCollapse

/-!
# The space of a composite in a gluing

Two decorated bordisms realised by bordisms of manifolds, so that their common end goes to the
ends, have their composite realised by a gluing of the two manifolds: the bordisms lie in it
pushed away from the seam, and the cylinder between them fills the band of the two rooms at the
seam, each stratum of the common end times an interval.

## Main results

* `FieldTheoryResults.RTDefect.exists_band`: the cylinder in the space of a composite.
* `FieldTheoryResults.RTDefect.exists_homeomorph_comp_gluing`: the homeomorphism.
-/

open Set Filter Topology Function Manifold BordismPresentation
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

/-- Two maps of a compact space onto Hausdorff spaces with the same fibres differ by a
homeomorphism. -/
theorem exists_homeomorph_of_fibres {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] [CompactSpace A] [T2Space B] [T2Space Y] {a : A → B} {b : A → Y}
    (ha : Continuous a) (hb : Continuous b) (hsa : Surjective a) (hsb : Surjective b)
    (h : ∀ p q, a p = a q ↔ b p = b q) : ∃ g : B ≃ₜ Y, ∀ p, g (a p) = b p := by
  have hqa : IsQuotientMap a := ha.isClosedMap.isQuotientMap ha hsa
  have : CompactSpace B := hsa.compactSpace ha
  let g : B → Y := fun c => b (surjInv hsa c)
  have hg : ∀ p, g (a p) = b p := fun p => (h _ _).1 (surjInv_eq hsa (a p))
  have hinj : Injective g := fun c c' hcc => by
    have := (h _ _).2 hcc
    rwa [surjInv_eq hsa, surjInv_eq hsa] at this
  have hsurj : Surjective g := fun y => by
    obtain ⟨p, rfl⟩ := hsb y
    exact ⟨a p, hg p⟩
  have hc : Continuous g := hqa.continuous_iff.2 (by
    convert hb using 1
    exact funext hg)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hc, hg⟩

variable {D : DefectData.{u} 3} {M N K : DefectObj D} (W : DefectBordism M N)
  (V : DefectBordism N K)

/-- A point is the marked point of its coordinates. -/
theorem markPoint_support_eq {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
    (z : P.Space) (f : ℕ → ℕ) :
    markPoint f (P.support z.1) z.1 = markPoint f P.vertexFinset z.1 :=
  funext fun _ => Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    fun _ hv hv' => eq_zero_of_support_subset z subset_rfl fun hvs =>
      hv' (Finset.mem_filter.2 ⟨hvs, (Finset.mem_filter.1 hv).2⟩)

/-- Points of two subcomplexes at one place have the same coordinates. -/
theorem val_eq_of_point_eq {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c}
    (hQ : Sub Q P) (hR : Sub R P) {y : Q.Space} {y' : R.Space} (h : hQ.point y = hR.point y') :
    y.1 = y'.1 :=
  congrArg (fun x : P.Space => x.1) h

/-- **The band in a composite**: the common end times an interval, meeting the two bordisms
in its two faces only, covering the rest, with the strata of the common end. -/
theorem exists_band :
    ∃ β : N.complex.Space × Icc (0 : ℝ) 2 → (W.comp V).complex.Space, Continuous β ∧
      Injective β ∧ (∀ p, (W.comp V).complex.labelAt (β p) = N.complex.labelAt p.1) ∧
      (∀ z, β (z, ⟨0, by norm_num⟩) =
        leftPoint W V (markedPoint W.injOn_out (image_outMap_mem_faces W) z)) ∧
      (∀ z, β (z, ⟨2, by norm_num⟩) =
        rightPoint W V (markedPoint V.injOn_in (image_inMap_mem_faces V) z)) ∧
      (∀ p q, leftPoint W V p = β q →
        ∃ z, p = markedPoint W.injOn_out (image_outMap_mem_faces W) z) ∧
      (∀ p q, rightPoint W V p = β q →
        ∃ z, p = markedPoint V.injOn_in (image_inMap_mem_faces V) z) ∧
      (∀ p q, leftPoint W V p ≠ rightPoint W V q) ∧
      ∀ x, (∃ p, leftPoint W V p = x) ∨ (∃ q, β q = x) ∨ ∃ p, rightPoint W V p = x := by
  classical
  have hW := W.hasEnds
  have hV := V.hasEnds
  have hN := hasEnds_cylinder N
  have hP := isProduct_prism (M := N.complex) (a := 0) (b := 2) two_pos
  set r := collarMap W.toPrebordism V.toPrebordism
  set C := (prism N.complex).map r with hC
  have hmA := meet_right (W := W.toPrebordism) (V := V.toPrebordism) hW hV
  have hmL := meet_left (W := W.toPrebordism) (V := V.toPrebordism) hW hV
  have hmR := meet_right' (W := W.toPrebordism) (V := V.toPrebordism) hW hV
  have hCs : Sub C (W.comp V).complex :=
    (Sub.union_right hmL.label_eq hmL.orient_eq).trans (Sub.union_left _ _)
  have hW₁s : Sub (W.complex.map (3 * ·)) (W.comp V).complex :=
    (Sub.union_left _ _).trans (Sub.union_left _ _)
  have hV₂s : Sub (V.complex.map (3 * · + 2)) (W.comp V).complex :=
    Sub.union_right hmA.label_eq hmA.orient_eq
  have hr : Set.InjOn r (prism N.complex).vertices := injOn_collarMap hW hV
  have hrs : ∀ s ∈ (prism N.complex).faces, s.image r ∈ (W.comp V).complex.faces := fun s hs =>
    hCs.mem_faces ((mem_faces_map hr).2 ⟨s, hs, rfl⟩)
  let φ : (prism N.complex).Space → N.complex.Space × Icc (0 : ℝ) 2 := fun x =>
    (⟨(evalAt (prism N.complex) (prismPlace 0 2) x).1,
      (hP.range_eq.subset (mem_range_self x)).1⟩,
      ⟨(evalAt (prism N.complex) (prismPlace 0 2) x).2,
        (hP.range_eq.subset (mem_range_self x)).2⟩)
  have hφc : Continuous φ := by
    have he : Continuous fun x : (prism N.complex).Space =>
        evalAt (prism N.complex) (prismPlace 0 2) x :=
      continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp continuous_subtype_val).smul continuous_const
    exact ((continuous_fst.comp he).subtype_mk _).prodMk ((continuous_snd.comp he).subtype_mk _)
  have hφi : Injective φ := fun x x' h => hP.injective (Prod.ext
    (congrArg (fun q : N.complex.Space × Icc (0 : ℝ) 2 => q.1.1) h)
    (congrArg (fun q : N.complex.Space × Icc (0 : ℝ) 2 => (q.2 : ℝ)) h))
  have hφs : Surjective φ := fun ⟨z, t⟩ => by
    obtain ⟨x, hx⟩ := hP.range_eq.symm.subset (mk_mem_prod z.2 t.2)
    exact ⟨x, Prod.ext (Subtype.ext (congrArg Prod.fst hx)) (Subtype.ext (congrArg Prod.snd hx))⟩
  let Φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩) hφc
  have hlevel : ∀ (z : N.complex.Space) (e : ℕ → ℕ) (he : Set.InjOn e N.complex.vertices)
      (hes : ∀ s ∈ N.complex.faces, s.image e ∈ (prism N.complex).faces) (r₀ : Icc (0 : ℝ) 2),
      (∀ v ∈ N.complex.vertices, e v ∈ (prism N.complex).vertices ∧
        prismPlace 0 2 (e v) = (Pi.single v 1, (r₀ : ℝ))) →
      (∀ p ∈ (prism N.complex).vertices, (prismPlace 0 2 p).2 = (r₀ : ℝ) →
        ∃ v ∈ N.complex.vertices, e v = p) →
      ((∀ p ∈ (prism N.complex).vertices, (r₀ : ℝ) ≤ (prismPlace 0 2 p).2) ∨
        ∀ p ∈ (prism N.complex).vertices, (prismPlace 0 2 p).2 ≤ (r₀ : ℝ)) →
      Φ.symm (z, r₀) = markedPoint he hes z := by
    intro z e he hes r₀ h1 h2 h3
    obtain ⟨x, hx, hxe⟩ := hP.exists_end r₀.2 h1 h2 h3 z.2.2.2.1 z.1 z.2.1
      (sum_eq_one _ z (Finset.filter_subset _ _) subset_rfl)
    obtain rfl : x = markedPoint he hes z :=
      Subtype.ext (hx.trans (markPoint_support_eq z e))
    rw [Φ.symm_apply_eq]
    refine (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · refine Eq.trans ?_ (congrArg Prod.fst hxe).symm
      funext v
      show z.1 v = if v ∈ N.complex.support z.1 then z.1 v else 0
      split_ifs with hv
      · rfl
      · exact eq_zero_of_support_subset z subset_rfl hv
    · exact (congrArg Prod.snd hxe).symm
  let β : N.complex.Space × Icc (0 : ℝ) 2 → (W.comp V).complex.Space := fun p =>
    markedPoint hr hrs (Φ.symm p)
  have ho : Set.InjOn (fun v => 3 * W.outMap v) N.complex.vertices :=
    (injOn_three Set.univ).comp hW.injOn_out (Set.mapsTo_univ _ _)
  have hi : Set.InjOn (fun v => 3 * V.inMap v + 2) N.complex.vertices :=
    (injOn_three_add_two Set.univ).comp hV.injOn_in (Set.mapsTo_univ _ _)
  have hoW : ∀ s ∈ N.complex.faces,
      s.image (fun v => 3 * W.outMap v) ∈ (W.complex.map (3 * ·)).faces := fun s hs =>
    (mem_faces_map (injOn_three _)).2
      ⟨_, image_outMap_mem_faces W _ hs, by rw [Finset.image_image]; rfl⟩
  have hiV : ∀ s ∈ N.complex.faces,
      s.image (fun v => 3 * V.inMap v + 2) ∈ (V.complex.map (3 * · + 2)).faces := fun s hs =>
    (mem_faces_map (injOn_three_add_two _)).2
      ⟨_, image_inMap_mem_faces V _ hs, by rw [Finset.image_image]; rfl⟩
  have hlow : (fun v => r (3 * v)) = fun v => 3 * W.outMap v := funext fun v => by
    show collarMap _ _ (3 * v) = _
    rw [collarMap_low _ _ (by omega), show 3 * v / 3 = v by omega]
    rfl
  have hhigh : (fun v => r (3 * v + 2)) = fun v => 3 * V.inMap v + 2 :=
    funext fun v => collarMap_three_mul_add_two _ _ v
  have hleft : ∀ p, leftPoint W V p = hW₁s.point (pushPoint (injOn_three _) p) := fun _ => rfl
  have hright : ∀ p, rightPoint W V p = hV₂s.point (pushPoint (injOn_three_add_two _) p) :=
    fun _ => rfl
  have hβ : ∀ q, β q = hCs.point (pushPoint hr (Φ.symm q)) := fun _ => rfl
  have hlin : ∀ s ∈ N.complex.faces, s.image (3 * ·) ∈ (prism N.complex).faces :=
    fun _ hs => image_in_mem_faces hN hs
  have hlout : ∀ s ∈ N.complex.faces, s.image (3 * · + 2) ∈ (prism N.complex).faces :=
    fun _ hs => image_out_mem_faces hN hs
  refine ⟨β, (continuous_markedPoint hr hrs).comp Φ.symm.continuous,
    (injective_markedPoint hr hrs).comp Φ.symm.injective, fun p => ?_, fun z => ?_, fun z => ?_,
    fun p q hpq => ?_, fun p q hpq => ?_, fun p q hpq => ?_, fun x => ?_⟩
  · rw [hβ, hCs.labelAt_point, labelAt_pushPoint]
    refine hP.labelAt_eq _ p.1 ?_
    exact congrArg (fun q : N.complex.Space × Icc (0 : ℝ) 2 => q.1.1) (Φ.apply_symm_apply p)
  · show markedPoint hr hrs (Φ.symm _) = _
    rw [hlevel z (3 * ·) hN.injOn_in hlin ⟨0, by norm_num⟩
      hP.left_apply hP.exists_left hP.left_side]
    refine Subtype.ext ?_
    show markPoint r (prism N.complex).vertexFinset (markPoint (3 * ·) N.complex.vertexFinset z.1) =
      markPoint (3 * ·) W.complex.vertexFinset (markPoint W.outMap N.complex.vertexFinset z.1)
    rw [markPoint_markPoint fun v _ hne => subset_vertexFinset
        (hlin _ z.2.2.2.1)
        (Finset.mem_image_of_mem _ ((ne_zero_iff_mem_support z v).1 hne)),
      markPoint_markPoint fun v _ hne => subset_vertexFinset
        (image_outMap_mem_faces W _ z.2.2.2.1)
        (Finset.mem_image_of_mem _ ((ne_zero_iff_mem_support z v).1 hne))]
    exact congrArg (fun f => markPoint f N.complex.vertexFinset z.1) hlow
  · show markedPoint hr hrs (Φ.symm _) = _
    rw [hlevel z (3 * · + 2) hN.injOn_out hlout
      ⟨2, by norm_num⟩ hP.right_apply hP.exists_right hP.right_side]
    refine Subtype.ext ?_
    show markPoint r (prism N.complex).vertexFinset
        (markPoint (3 * · + 2) N.complex.vertexFinset z.1) =
      markPoint (3 * · + 2) V.complex.vertexFinset (markPoint V.inMap N.complex.vertexFinset z.1)
    rw [markPoint_markPoint fun v _ hne => subset_vertexFinset
        (hlout _ z.2.2.2.1)
        (Finset.mem_image_of_mem _ ((ne_zero_iff_mem_support z v).1 hne)),
      markPoint_markPoint fun v _ hne => subset_vertexFinset
        (image_inMap_mem_faces V _ z.2.2.2.1)
        (Finset.mem_image_of_mem _ ((ne_zero_iff_mem_support z v).1 hne))]
    exact congrArg (fun f => markPoint f N.complex.vertexFinset z.1) hhigh
  · rw [hleft, hβ] at hpq
    set y := pushPoint (injOn_three _) p
    set y' := pushPoint hr (Φ.symm q)
    have hval : y.1 = y'.1 := val_eq_of_point_eq hW₁s hCs hpq
    obtain ⟨t, ht, hts, -⟩ := hmL.exists_image _ y.2.2.2.1
      (support_eq_of_val_eq y y' hval ▸ y'.2.2.2.1)
    obtain ⟨z, hz⟩ := exists_markedPoint_eq ho hoW y ht hts.ge
    refine ⟨z, injective_markedPoint (injOn_three _) (image_left_mem_comp W V) ?_⟩
    exact (hleft p).trans ((congrArg hW₁s.point hz.symm).trans (markedPoint_markedPoint
      W.injOn_out (image_outMap_mem_faces W) (injOn_three _) (image_left_mem_comp W V)
      ho (fun s hs => hW₁s.mem_faces (hoW s hs)) z).symm)
  · rw [hright, hβ] at hpq
    set y := pushPoint (injOn_three_add_two _) p
    set y' := pushPoint hr (Φ.symm q)
    have hval : y.1 = y'.1 := val_eq_of_point_eq hV₂s hCs hpq
    obtain ⟨t, ht, hts, -⟩ := hmR.exists_image _
      (support_eq_of_val_eq y y' hval ▸ y'.2.2.2.1) y.2.2.2.1
    obtain ⟨z, hz⟩ := exists_markedPoint_eq hi hiV y ht hts.ge
    refine ⟨z, injective_markedPoint (injOn_three_add_two _) (image_right_mem_comp W V) ?_⟩
    exact (hright p).trans ((congrArg hV₂s.point hz.symm).trans (markedPoint_markedPoint
      V.injOn_in (image_inMap_mem_faces V) (injOn_three_add_two _) (image_right_mem_comp W V)
      hi (fun s hs => hV₂s.mem_faces (hiV s hs)) z).symm)
  · rw [hleft, hright] at hpq
    set y := pushPoint (injOn_three _) p
    set y' := pushPoint (injOn_three_add_two _) q
    have hval : y.1 = y'.1 := val_eq_of_point_eq hW₁s hV₂s hpq
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces y.2.2.2.1
    have h1 := mod_of_mem_map_three (mem_vertices_of_mem y.2.2.2.1 hv)
    rw [support_eq_of_val_eq y y' hval] at hv
    have h2 := mod_of_mem_map_three_add_two (mem_vertices_of_mem y'.2.2.2.1 hv)
    omega
  · have hcov : (W.comp V).complex.support x.1 ∈
        (W.complex.map (3 * ·)).faces ∪ C.faces ∪ (V.complex.map (3 * · + 2)).faces := by
      rw [← faces_union, ← faces_union]
      exact x.2.2.2.1
    rcases hcov with (h | h) | h
    · obtain ⟨p, hp⟩ := pushPoint_surjective (injOn_three _)
        ⟨x.1, hW₁s.mem_points_of_support x h subset_rfl⟩
      exact Or.inl ⟨p, (hleft p).trans ((congrArg hW₁s.point hp).trans (Subtype.ext rfl))⟩
    · obtain ⟨p, hp⟩ := pushPoint_surjective hr ⟨x.1, hCs.mem_points_of_support x h subset_rfl⟩
      refine Or.inr (Or.inl ⟨Φ p, ?_⟩)
      rw [hβ, Φ.symm_apply_apply, hp]
      rfl
    · obtain ⟨p, hp⟩ := pushPoint_surjective (injOn_three_add_two _)
        ⟨x.1, hV₂s.mem_points_of_support x h subset_rfl⟩
      exact Or.inr (Or.inr ⟨p, (hright p).trans ((congrArg hV₂s.point hp).trans (Subtype.ext rfl))⟩)

variable {W V} {A B E : BordismB.ClosedOrientedManifold 2} {X₁ : BordismB A B} {X₂ : BordismB B E}
  {X : BordismB A E} {j₁ : X₁.carrier → X.carrier} {j₂ : X₂.carrier → X.carrier}

/-- **The composite in the gluing.**  The two bordisms lie in the gluing pushed away from the
seam, and in the rooms at the seam the strata are those of the common end. -/
theorem exists_homeomorph_comp_gluing (hj : BordismB.IsGluing X₁ X₂ X j₁ j₂)
    (h₁ : W.complex.Space ≃ₜ X₁.carrier) (h₂ : V.complex.Space ≃ₜ X₂.carrier)
    (s : N.complex.Space ≃ₜ B.carrier)
    (hs₁ : ∀ z, h₁ (markedPoint W.injOn_out (image_outMap_mem_faces W) z) = X₁.outEnd (s z))
    (hs₂ : ∀ z, h₂ (markedPoint V.injOn_in (image_inMap_mem_faces V) z) = X₂.inEnd (s z)) :
    ∃ g : (W.comp V).complex.Space ≃ₜ X.carrier,
      (∀ p, g (leftPoint W V p) = j₁ (collarTwist X₁.outCollar (insetProfile 1) (h₁ p))) ∧
      (∀ p, g (rightPoint W V p) = j₂ (collarTwist X₂.inCollar (insetProfile 1) (h₂ p))) ∧
      (∀ q : EuclideanHalfSpace 1 × B.carrier, q.1.1 0 ≤ 1 →
        (W.comp V).complex.labelAt (g.symm (j₁ (X₁.outCollar q))) =
          N.complex.labelAt (s.symm q.2)) ∧
      ∀ q : EuclideanHalfSpace 1 × B.carrier, q.1.1 0 ≤ 1 →
        (W.comp V).complex.labelAt (g.symm (j₂ (X₂.inCollar q))) =
          N.complex.labelAt (s.symm q.2) := by
  classical
  obtain ⟨β, hβc, hβi, hβl, hβ0, hβ2, hLβ, hRβ, hLR, hcov⟩ := exists_band W V
  set f₁ := collarTwist X₁.outCollar (insetProfile 1)
  set f₂ := collarTwist X₂.inCollar (insetProfile 1)
  have hf₁c : Continuous f₁ :=
    continuous_collarTwist_insetProfile X₁.isOpenEmbedding_outCollar 1
  have hf₂c : Continuous f₂ :=
    continuous_collarTwist_insetProfile X₂.isOpenEmbedding_inCollar 1
  have hf₁ : ∀ {q : EuclideanHalfSpace 1 × B.carrier}, q.1.1 0 ≤ 1 → ∀ {x},
      (X₁.outCollar q = f₁ x ↔ q.1.1 0 = 1 ∧ x = X₁.outEnd q.2) := fun {q} hq {x} =>
    collarTwist_insetProfile_eq_iff X₁.isOpenEmbedding_outCollar one_pos hq
  have hf₂ : ∀ {q : EuclideanHalfSpace 1 × B.carrier}, q.1.1 0 ≤ 1 → ∀ {x},
      (X₂.inCollar q = f₂ x ↔ q.1.1 0 = 1 ∧ x = X₂.inEnd q.2) := fun {q} hq {x} =>
    collarTwist_insetProfile_eq_iff X₂.isOpenEmbedding_inCollar one_pos hq
  have hf₁i : Injective f₁ := fun x y h => by
    have := congrArg (collarTwist X₁.outCollar collapseProfile) h
    rwa [collarTwist_collapseProfile_inset X₁.isOpenEmbedding_outCollar,
      collarTwist_collapseProfile_inset X₁.isOpenEmbedding_outCollar] at this
  have hf₂i : Injective f₂ := fun x y h => by
    have := congrArg (collarTwist X₂.inCollar collapseProfile) h
    rwa [collarTwist_collapseProfile_inset X₂.isOpenEmbedding_inCollar,
      collarTwist_collapseProfile_inset X₂.isOpenEmbedding_inCollar] at this
  have hmk : ∀ t : ℝ, 0 ≤ t → ((halfLineMk t : EuclideanHalfSpace 1).1 0) = t :=
    fun t ht => halfLineCoord_mk_of_nonneg ht
  let γ : N.complex.Space × Icc (0 : ℝ) 2 → X.carrier := fun p =>
    if (p.2 : ℝ) ≤ 1 then j₁ (X₁.outCollar (halfLineMk (1 - p.2), s p.1))
    else j₂ (X₂.inCollar (halfLineMk (p.2 - 1), s p.1))
  have hγc : Continuous γ := by
    have hmkc : Continuous halfLineMk := continuous_halfLineMk
    refine Continuous.if_le (hj.continuous_left.comp (X₁.continuous_outCollar.comp ?_))
      (hj.continuous_right.comp (X₂.continuous_inCollar.comp ?_))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp => ?_
    · exact (hmkc.comp (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).prodMk
        (s.continuous.comp continuous_fst)
    · exact (hmkc.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).prodMk
        (s.continuous.comp continuous_fst)
    · exact (hj.eq_iff _ _).2 ⟨s p.1, by rw [hp, sub_self], by rw [hp, sub_self]⟩
  have hγlo : ∀ {z t}, (t : Icc (0 : ℝ) 2).1 ≤ 1 →
      γ (z, t) = j₁ (X₁.outCollar (halfLineMk (1 - t), s z)) := fun h => if_pos h
  have hγhi : ∀ {z t}, ¬ (t : Icc (0 : ℝ) 2).1 ≤ 1 →
      γ (z, t) = j₂ (X₂.inCollar (halfLineMk (t - 1), s z)) := fun h => if_neg h
  have hle₁ : ∀ (t : Icc (0 : ℝ) 2), (t : ℝ) ≤ 1 →
      ((halfLineMk (1 - t) : EuclideanHalfSpace 1).1 0) ≤ 1 := fun t h => by
    rw [hmk _ (by linarith)]
    linarith [t.2.1]
  have hle₂ : ∀ (t : Icc (0 : ℝ) 2), ¬ (t : ℝ) ≤ 1 →
      ((halfLineMk ((t : ℝ) - 1) : EuclideanHalfSpace 1).1 0) ≤ 1 := fun t h => by
    rw [hmk _ (by linarith)]
    linarith [t.2.2]
  have hmki : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (halfLineMk a : EuclideanHalfSpace 1) = halfLineMk b → a = b := fun ha hb h => by
    rw [← hmk _ ha, ← hmk _ hb, h]
  have hγi : Injective γ := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    have key : ∀ {z z'} {t t' : Icc (0 : ℝ) 2}, (t : ℝ) ≤ 1 → ¬ (t' : ℝ) ≤ 1 →
        γ (z, t) ≠ γ (z', t') := fun {z z' t t'} ht ht' h => by
      rw [hγlo ht, hγhi ht'] at h
      obtain ⟨y, -, h'⟩ := (hj.eq_iff _ _).1 h
      have := hmki (by linarith) le_rfl (congrArg Prod.fst (X₂.injective_inCollar h'))
      linarith
    by_cases ht : (t : ℝ) ≤ 1 <;> by_cases ht' : (t' : ℝ) ≤ 1
    · rw [hγlo ht, hγlo ht'] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (X₁.injective_outCollar (hj.injective_left h))
      have := hmki (by linarith) (by linarith) h1
      exact Prod.ext (s.injective h2) (Subtype.ext (by linarith))
    · exact absurd h (key ht ht')
    · exact absurd h.symm (key ht' ht)
    · rw [hγhi ht, hγhi ht'] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (X₂.injective_inCollar (hj.injective_right h))
      have := hmki (by linarith) (by linarith) h1
      exact Prod.ext (s.injective h2) (Subtype.ext (by linarith))
  have h0 : ∀ z, γ (z, ⟨0, by norm_num⟩) = j₁ (f₁ (X₁.outEnd (s z))) := fun z => by
    rw [hγlo zero_le_one]
    refine congrArg j₁ ((hf₁ ?_).2 ⟨?_, rfl⟩) <;> simp [hmk]
  have h2 : ∀ z, γ (z, ⟨2, by norm_num⟩) = j₂ (f₂ (X₂.inEnd (s z))) := fun z => by
    rw [hγhi (by norm_num)]
    refine congrArg j₂ ((hf₂ ?_).2 ⟨?_, rfl⟩) <;> norm_num [hmk]
  -- the fibres agree
  have k12 : ∀ p q, leftPoint W V p = β q ↔ j₁ (f₁ (h₁ p)) = γ q := by
    refine fun p ⟨z, t⟩ => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z', rfl⟩ := hLβ _ _ h
      rw [← hβ0] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hβi h)
      rw [hs₁, h0]
    · by_cases ht : (t : ℝ) ≤ 1
      · rw [hγlo ht] at h
        obtain ⟨h1, h2⟩ := (hf₁ (hle₁ t ht)).1 (hj.injective_left h).symm
        simp only at h1 h2
        rw [hmk _ (by linarith)] at h1
        obtain rfl : t = ⟨0, by norm_num⟩ := Subtype.ext (by linarith)
        rw [hβ0]
        exact congrArg _ (h₁.injective (h2.trans (hs₁ z).symm))
      · rw [hγhi ht] at h
        obtain ⟨y, h', -⟩ := (hj.eq_iff _ _).1 h
        obtain ⟨h1, -⟩ := (hf₁ (q := (halfLineMk 0, y)) (by simp [hmk])).1 h'.symm
        simp [hmk] at h1
  have k32 : ∀ p q, rightPoint W V p = β q ↔ j₂ (f₂ (h₂ p)) = γ q := by
    refine fun p ⟨z, t⟩ => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z', rfl⟩ := hRβ _ _ h
      rw [← hβ2] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hβi h)
      rw [hs₂, h2]
    · by_cases ht : (t : ℝ) ≤ 1
      · rw [hγlo ht] at h
        obtain ⟨y, -, h'⟩ := (hj.eq_iff _ _).1 h.symm
        obtain ⟨h1, -⟩ := (hf₂ (q := (halfLineMk 0, y)) (by simp [hmk])).1 h'.symm
        simp [hmk] at h1
      · rw [hγhi ht] at h
        obtain ⟨h1, h2'⟩ := (hf₂ (hle₂ t ht)).1 (hj.injective_right h).symm
        simp only at h1 h2'
        rw [hmk _ (by linarith)] at h1
        obtain rfl : t = ⟨2, by norm_num⟩ := Subtype.ext (by linarith)
        rw [hβ2]
        exact congrArg _ (h₂.injective (h2'.trans (hs₂ z).symm))
  have k13 : ∀ p q, j₁ (f₁ (h₁ p)) ≠ j₂ (f₂ (h₂ q)) := fun p q h => by
    obtain ⟨y, h', -⟩ := (hj.eq_iff _ _).1 h
    obtain ⟨h1, -⟩ := (hf₁ (q := (halfLineMk 0, y)) (by simp [hmk])).1 h'.symm
    simp [hmk] at h1
  let a : W.complex.Space ⊕ (N.complex.Space × Icc (0 : ℝ) 2) ⊕ V.complex.Space →
      (W.comp V).complex.Space := Sum.elim (leftPoint W V) (Sum.elim β (rightPoint W V))
  let b : W.complex.Space ⊕ (N.complex.Space × Icc (0 : ℝ) 2) ⊕ V.complex.Space → X.carrier :=
    Sum.elim (fun p => j₁ (f₁ (h₁ p))) (Sum.elim γ fun p => j₂ (f₂ (h₂ p)))
  have hsa : Surjective a := fun x => by
    rcases hcov x with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
    exacts [⟨.inl p, hp⟩, ⟨.inr (.inl p), hp⟩, ⟨.inr (.inr p), hp⟩]
  have hsb : Surjective b := fun x => by
    rcases hj.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases mem_room_or_mem_range_collarTwist X₁.isOpenEmbedding_outCollar one_pos w with
        ⟨q, hq, rfl⟩ | ⟨w', rfl⟩
      · have hq0 := halfLineCoord_nonneg q.1
        have hq' : halfLineCoord q.1 ≤ 1 := hq
        refine ⟨.inr (.inl (s.symm q.2, ⟨1 - halfLineCoord q.1, by
          constructor <;> linarith⟩)), (hγlo (by simp only; linarith)).trans ?_⟩
        simp only [sub_sub_cancel, s.apply_symm_apply]
        exact congrArg (fun r => j₁ (X₁.outCollar (r, q.2)))
          (halfLine_ext (halfLineCoord_mk_of_nonneg hq0))
      · exact ⟨.inl (h₁.symm w'), by simp [b, f₁]⟩
    · rcases mem_room_or_mem_range_collarTwist X₂.isOpenEmbedding_inCollar one_pos w with
        ⟨q, hq, rfl⟩ | ⟨w', rfl⟩
      · have hq0 := halfLineCoord_nonneg q.1
        have hq' : halfLineCoord q.1 ≤ 1 := hq
        by_cases hz : halfLineCoord q.1 = 0
        · refine ⟨.inr (.inl (s.symm q.2, ⟨1, by norm_num⟩)), (hγlo le_rfl).trans ?_⟩
          simp only [sub_self, s.apply_symm_apply]
          refine (hj.eq_iff _ _).2 ⟨q.2, rfl, congrArg X₂.inCollar (Prod.ext (halfLine_ext ?_) rfl)⟩
          rw [hz, halfLineCoord_mk_of_nonneg le_rfl]
        · have : 0 < halfLineCoord q.1 := lt_of_le_of_ne hq0 (Ne.symm hz)
          refine ⟨.inr (.inl (s.symm q.2, ⟨1 + halfLineCoord q.1, by
            constructor <;> linarith⟩)), (hγhi (by simp only; linarith)).trans ?_⟩
          simp only [add_sub_cancel_left, s.apply_symm_apply]
          exact congrArg (fun r => j₂ (X₂.inCollar (r, q.2)))
            (halfLine_ext (halfLineCoord_mk_of_nonneg hq0))
      · exact ⟨.inr (.inr (h₂.symm w')), by simp [b, f₂]⟩
  have hLi : Injective (leftPoint W V) := injective_markedPoint _ _
  have hRi : Injective (rightPoint W V) := injective_markedPoint _ _
  have hfib : ∀ p q, a p = a q ↔ b p = b q := by
    rintro (p | p | p) (q | q | q) <;> simp only [a, b, Sum.elim_inl, Sum.elim_inr]
    · exact hLi.eq_iff.trans (hj.injective_left.comp (hf₁i.comp h₁.injective)).eq_iff.symm
    · exact k12 p q
    · exact iff_of_false (hLR p q) (k13 p q)
    · exact eq_comm.trans ((k12 q p).trans eq_comm)
    · exact hβi.eq_iff.trans hγi.eq_iff.symm
    · exact eq_comm.trans ((k32 q p).trans eq_comm)
    · exact iff_of_false (hLR q p).symm (k13 q p).symm
    · exact k32 p q
    · exact hRi.eq_iff.trans (hj.injective_right.comp (hf₂i.comp h₂.injective)).eq_iff.symm
  have hac : Continuous a := (continuous_markedPoint _ _).sumElim
    (hβc.sumElim (continuous_markedPoint _ _))
  have hbc : Continuous b := (hj.continuous_left.comp (hf₁c.comp h₁.continuous)).sumElim
    (hγc.sumElim (hj.continuous_right.comp (hf₂c.comp h₂.continuous)))
  obtain ⟨g, hg⟩ := exists_homeomorph_of_fibres hac hbc hsa hsb hfib
  refine ⟨g, fun p => hg (.inl p), fun p => hg (.inr (.inr p)), fun q hq => ?_, fun q hq => ?_⟩
  · have hq0 := halfLineCoord_nonneg q.1
    have hq' : halfLineCoord q.1 ≤ 1 := hq
    let i : W.complex.Space ⊕ (N.complex.Space × Icc (0 : ℝ) 2) ⊕ V.complex.Space :=
      .inr (.inl (s.symm q.2, ⟨1 - halfLineCoord q.1, by constructor <;> linarith⟩))
    have hi : b i = j₁ (X₁.outCollar q) := by
      refine (hγlo (by simp only; linarith)).trans ?_
      simp only [sub_sub_cancel, s.apply_symm_apply]
      exact congrArg (fun r => j₁ (X₁.outCollar (r, q.2)))
        (halfLine_ext (halfLineCoord_mk_of_nonneg hq0))
    rw [← hi, ← hg, g.symm_apply_apply]
    exact hβl _
  · have hq0 := halfLineCoord_nonneg q.1
    have hq' : halfLineCoord q.1 ≤ 1 := hq
    by_cases hz : halfLineCoord q.1 = 0
    · let i : W.complex.Space ⊕ (N.complex.Space × Icc (0 : ℝ) 2) ⊕ V.complex.Space :=
        .inr (.inl (s.symm q.2, ⟨1, by norm_num⟩))
      have hi : b i = j₂ (X₂.inCollar q) := by
        refine (hγlo le_rfl).trans ?_
        simp only [sub_self, s.apply_symm_apply]
        refine (hj.eq_iff _ _).2 ⟨q.2, rfl, congrArg X₂.inCollar (Prod.ext (halfLine_ext ?_) rfl)⟩
        rw [hz, halfLineCoord_mk_of_nonneg le_rfl]
      rw [← hi, ← hg, g.symm_apply_apply]
      exact hβl _
    · have : 0 < halfLineCoord q.1 := lt_of_le_of_ne hq0 (Ne.symm hz)
      let i : W.complex.Space ⊕ (N.complex.Space × Icc (0 : ℝ) 2) ⊕ V.complex.Space :=
        .inr (.inl (s.symm q.2, ⟨1 + halfLineCoord q.1, by constructor <;> linarith⟩))
      have hi : b i = j₂ (X₂.inCollar q) := by
        refine (hγhi (by simp only; linarith)).trans ?_
        simp only [add_sub_cancel_left, s.apply_symm_apply]
        exact congrArg (fun r => j₂ (X₂.inCollar (r, q.2)))
          (halfLine_ext (halfLineCoord_mk_of_nonneg hq0))
      rw [← hi, ← hg, g.symm_apply_apply]
      exact hβl _

end FieldTheoryResults.RTDefect

end
