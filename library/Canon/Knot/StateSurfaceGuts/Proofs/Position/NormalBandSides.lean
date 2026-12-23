/-
The sides of the bands of a family as side curves.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSideCurve
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.Closed
import Mathlib.Analysis.Convex.Contractible

/-!
# The sides of bands

A band is cut out by a product neighbourhood, so it meets the boundary of the manifold in the
frame of its parameters alone, and the circles of an annulus avoid the parabolic part.  Hence the
horizontal side of a square off its ends and the universal cover of a circle of an annulus are
side curves of the union of the family.

## Main results

* `SkeinStructure.Guts.IsBandFamily.annulus_boundary`,
  `SkeinStructure.Guts.IsBandFamily.square_boundary`: where the bands meet the boundary.
* `SkeinStructure.Guts.IsBandFamily.isSideCurve_annulus`,
  `SkeinStructure.Guts.IsBandFamily.isSideCurve_square`: the side curves.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The boundary of the unit square is its frame. -/
theorem boundary_unitSquare : TopManifold.boundary 2 (I × I) =
    {p | (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1} := by
  ext ⟨u, s⟩
  have h := TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := 1) (y := u) (x := s)
    (TopManifold.exists_halfSpaceChart_unitInterval u)
    (TopManifold.exists_halfSpaceChart_unitInterval s)
  change (u, s) ∈ TopManifold.boundary 2 (I × I) ↔ _ at h
  rw [h, TopManifold.boundary_unitInterval]
  rfl

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- Two embeddings with one range differ by a homeomorphism. -/
private theorem exists_homeomorph_of_range_eq {Y : Type*} [TopologicalSpace Y] {f g : Y → X}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (h : range f = range g) :
    ∃ e : Y ≃ₜ Y, ∀ y, g (e y) = f y := by
  refine ⟨hf.toHomeomorph.trans ((Homeomorph.setCongr h).trans hg.toHomeomorph.symm), fun y => ?_⟩
  exact congrArg Subtype.val
    (hg.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr h) (hf.toHomeomorph y)))

/-- The middle of a product neighbourhood lies in the boundary over the boundary only. -/
private theorem middle_mem_boundary_iff {Y : Type*} [TopologicalSpace Y] {c : Y × ℝ → X}
    (hc : IsOpenEmbedding c)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace 2), y ∈ ψ.source) (y : Y) :
    c (y, 0) ∈ TopManifold.boundary 3 X ↔ y ∈ TopManifold.boundary 2 Y :=
  (TopManifold.mem_boundary_iff_of_isOpenEmbedding hc _).trans
    (TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (hY y)
      ⟨(Homeomorph.toOpenPartialHomeomorph
        ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ))).symm, by simp⟩)

variable {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

/-- An annulus of a family meets the boundary in its circles. -/
theorem IsBandFamily.annulus_boundary (H : IsBandFamily P a q) (i : Fin k) (p : Circle × I) :
    a i p ∈ TopManifold.boundary 3 X ↔ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨hemb, ⟨c, hc, hrange, -⟩, -⟩ := H.annulus i
  obtain ⟨e, he⟩ := exists_homeomorph_of_range_eq hemb
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hrange.symm
  rw [← he p, Function.comp_apply, middle_mem_boundary_iff hc fun y =>
      TopManifold.exists_halfSpaceChart_prod' (k := 1) (m := 1)
        (TopManifold.exists_chart_circle y.1) (TopManifold.exists_halfSpaceChart_unitInterval y.2),
    ← TopManifold.image_boundary e, e.injective.mem_set_image,
    TopManifold.boundary_circle_prod_unitInterval]
  rfl

/-- The circles of an annulus of a family lie in `P` off the parabolic part. -/
theorem IsBandFamily.annulus_end (H : IsBandFamily P a q) (i : Fin k) {p : Circle × I}
    (hp : p.2 = 0 ∨ p.2 = 1) : a i p ∈ P \ parabolic P := by
  obtain ⟨hemb, ⟨c, hc, hrange, hends, -⟩, -⟩ := H.annulus i
  obtain ⟨e, he⟩ := exists_homeomorph_of_range_eq hemb
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hrange.symm
  have hep : (e p).2 = 0 ∨ (e p).2 = 1 := by
    have hb : e p ∈ TopManifold.boundary 2 (Circle × I) := by
      rw [← TopManifold.image_boundary e, TopManifold.boundary_circle_prod_unitInterval]
      exact mem_image_of_mem e hp
    rwa [TopManifold.boundary_circle_prod_unitInterval] at hb
  rw [← he p]
  rcases hz : e p with ⟨z, s⟩
  rw [hz] at hep
  rcases hep with h | h <;> dsimp only at h <;> subst h
  exacts [(hends z).1, (hends z).2]

/-- A square of a family meets the boundary in its frame. -/
theorem IsBandFamily.square_boundary (H : IsBandFamily P a q) (j : Fin l) (p : I × I) :
    q j p ∈ TopManifold.boundary 3 X ↔ (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨hemb, ⟨c, hc, hrange, -⟩, -⟩ := H.square j
  obtain ⟨e, he⟩ := exists_homeomorph_of_range_eq hemb
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hrange.symm
  rw [← he p, Function.comp_apply, middle_mem_boundary_iff hc fun y => by
      obtain ⟨ψ, hψ⟩ := TopManifold.exists_halfSpaceChart_unitInterval y.1
      obtain ⟨φ, hφ⟩ := TopManifold.exists_halfSpaceChart_unitInterval y.2
      obtain ⟨Θ, hΘ, -⟩ := TopManifold.exists_chart_prod_of_halfSpace_charts ψ hψ φ hφ
      exact ⟨Θ, hΘ⟩,
    ← TopManifold.image_boundary e, e.injective.mem_set_image, boundary_unitSquare]
  rfl

/-- The two vertical sides of a square of a family, corners included, lie on the parabolic
part. -/
theorem IsBandFamily.vertical_mem_parabolic (H : IsBandFamily P a q) (j : Fin l) {p : I × I}
    (h1 : p.1 = 0 ∨ p.1 = 1) : q j p ∈ parabolic P := by
  have hmid : Ioo (0 : ℝ) 1 ⊆ (fun r => (projIcc 0 1 zero_le_one r : ℝ)) ⁻¹' Ioo 0 1 :=
    fun r hr => by
      show (projIcc 0 1 zero_le_one r : ℝ) ∈ Ioo (0 : ℝ) 1
      rwa [projIcc_of_mem _ (Ioo_subset_Icc_self hr)]
  have hc : Continuous fun r : ℝ => q j (p.1, projIcc 0 1 zero_le_one r) :=
    (q j).continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hpar : Ioo (0 : ℝ) 1 ⊆ (fun r : ℝ => q j (p.1, projIcc 0 1 zero_le_one r)) ⁻¹'
      (TopManifold.boundary 3 X \ P) := fun r hr => by
    refine ⟨(H.square_boundary j _).2 (Or.inl h1), fun hP => ?_⟩
    rcases ((H.square j).2.2 _).1 hP with h | h <;> dsimp only at h
    · exact (hmid hr).1.ne' (congrArg Subtype.val h)
    · exact (hmid hr).2.ne (congrArg Subtype.val h)
  have h0 : (p.2 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact p.2.2
  have := hc.continuousOn.image_closure.trans (closure_mono (image_subset_iff.2 hpar))
    (mem_image_of_mem _ h0)
  simpa [parabolic, projIcc_val] using this

variable [T2Space X]

/-- The union of a family is closed. -/
theorem isClosed_bandUnion (a : Fin k → C(Circle × I, X)) (q : Fin l → C(I × I, X)) :
    IsClosed (bandUnion a q) :=
  (isClosed_iUnion_of_finite fun i => (isCompact_range (a i).continuous).isClosed).union
    (isClosed_iUnion_of_finite fun j => (isCompact_range (q j).continuous).isClosed)

/-- A piece of one band is open in the boundary part of a closed set made of it and a closed
rest. -/
private theorem exists_isOpen_piece {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : Y → X}
    (hf : IsEmbedding f) {T R : Set X} (hR : IsClosed R) (hfR : Disjoint (range f) R)
    (hT : range f ⊆ T) (hTR : T ⊆ range f ∪ R) {S W V : Set Y} (hS : IsClosed S)
    (hSb : ∀ y, f y ∈ TopManifold.boundary 3 X ↔ y ∈ S) (hW : IsOpen W) (hWS : W ∩ S = V) :
    ∃ O, IsOpen O ∧ O ∩ (T ∩ TopManifold.boundary 3 X) = f '' V := by
  refine ⟨(R ∪ f '' (S \ W))ᶜ,
    (hR.union ((hS.sdiff hW).isCompact.image hf.continuous).isClosed).isOpen_compl, ?_⟩
  subst hWS
  ext x
  refine ⟨fun ⟨hO, hxT, hxb⟩ => ?_, ?_⟩
  · rcases hTR hxT with ⟨y, rfl⟩ | hxR
    · exact ⟨y, ⟨by_contra fun hy => hO (Or.inr ⟨y, ⟨(hSb y).1 hxb, hy⟩, rfl⟩), (hSb y).1 hxb⟩,
        rfl⟩
    · exact absurd (Or.inl hxR) hO
  · rintro ⟨y, ⟨hyW, hyS⟩, rfl⟩
    refine ⟨fun h => ?_, hT (mem_range_self y), (hSb y).2 hyS⟩
    rcases h with h | ⟨y', hy', he⟩
    · exact disjoint_left.1 hfR (mem_range_self y) h
    · exact hy'.2 (hf.injective he ▸ hyW)

/-- A path which starts in a piece closed apart from the rest stays in the piece. -/
private theorem mapsTo_piece {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) {c : ℝ → X} (hc : ContinuousOn c (Icc (-1) 1))
    (hcAB : MapsTo c (Icc (-1) 1) (A ∪ B)) (h0 : c 0 ∈ A) : MapsTo c (Icc (-1) 1) A := by
  intro u hu
  have hpre : IsPreconnected (c '' Icc (-1 : ℝ) 1) := isPreconnected_Icc.image c hc
  refine ((isPreconnected_iff_subset_of_fully_disjoint_closed
    (isCompact_Icc.image_of_continuousOn hc).isClosed).1 hpre A B hA hB
    (image_subset_iff.2 hcAB) hAB).resolve_right (fun h => ?_) (mem_image_of_mem c hu)
  exact disjoint_left.1 hAB h0 (h (mem_image_of_mem c ⟨by norm_num, by norm_num⟩))

/-- The rest of a family, apart from one band. -/
private def bandRest (a : Fin k → C(Circle × I, X)) (q : Fin l → C(I × I, X)) (o : Fin k ⊕ Fin l) :
    Set X :=
  ⋃ o' ∈ {o' | o' ≠ o}, Sum.elim (fun i => range (a i)) (fun j => range (q j)) o'

private theorem bandRest_spec (H : IsBandFamily P a q) (o : Fin k ⊕ Fin l) :
    IsClosed (bandRest a q o) ∧
      Disjoint (Sum.elim (fun i => range (a i)) (fun j => range (q j)) o) (bandRest a q o) ∧
      Sum.elim (fun i => range (a i)) (fun j => range (q j)) o ⊆ bandUnion a q ∧
      bandUnion a q ⊆
        Sum.elim (fun i => range (a i)) (fun j => range (q j)) o ∪ bandRest a q o := by
  refine ⟨(toFinite {o' | o' ≠ o}).isClosed_biUnion fun o' _ => ?_,
    disjoint_iUnion₂_right.2 fun o' ho' => H.disjoint ho'.symm, ?_, fun x hx => ?_⟩
  · cases o' with
    | inl i => exact (isCompact_range (a i).continuous).isClosed
    | inr j => exact (isCompact_range (q j).continuous).isClosed
  · cases o with
    | inl i => exact (subset_iUnion (fun i => range (a i)) i).trans subset_union_left
    | inr j => exact (subset_iUnion (fun j => range (q j)) j).trans subset_union_right
  · obtain ⟨o', ho'⟩ : ∃ o', x ∈ Sum.elim (fun i => range (a i)) (fun j => range (q j)) o' := by
      rcases hx with hx | hx <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exacts [⟨.inl i, hi⟩, ⟨.inr i, hi⟩]
    by_cases h : o' = o
    · exact Or.inl (h ▸ ho')
    · exact Or.inr (mem_iUnion₂.2 ⟨o', h, ho'⟩)

/-- Apart from one of its bands the union of a family is a closed set disjoint from the band. -/
theorem IsBandFamily.exists_rest (H : IsBandFamily P a q) (o : Fin k ⊕ Fin l) :
    ∃ R : Set X, IsClosed R ∧
      Disjoint (Sum.elim (fun i => range (a i)) (fun j => range (q j)) o) R ∧
      Sum.elim (fun i => range (a i)) (fun j => range (q j)) o ⊆ bandUnion a q ∧
      bandUnion a q ⊆ Sum.elim (fun i => range (a i)) (fun j => range (q j)) o ∪ R :=
  ⟨_, bandRest_spec H o⟩

/-- **The circles of an annulus**, unrolled, are side curves. -/
theorem IsBandFamily.isSideCurve_annulus (H : IsBandFamily P a q) (i : Fin k) {e : I}
    (he : e = 0 ∨ e = 1) :
    IsSideCurve P (bandUnion a q) (fun s => a i (Circle.exp s, e)) univ := by
  obtain ⟨hRc, hdisj, hsub, hcov⟩ := bandRest_spec H (.inl i)
  simp only [Sum.elim_inl] at hdisj hsub hcov
  have hemb := (H.annulus i).1
  have hσ : σ e ≠ e := by rcases he with rfl | rfl <;> simp
  have hend : ∀ z : Circle, a i (z, e) ∈ P \ parabolic P := fun z =>
    H.annulus_end i (p := (z, e)) he
  refine ⟨isOpen_univ, ordConnected_univ,
    ((a i).continuous.comp (Circle.exp.continuous.prodMk continuous_const)).continuousOn,
    fun s _ => ⟨hsub (mem_range_self _), hend _⟩, fun s _ t _ hst => ?_, fun U _ hU => ?_,
    fun c hc hcT s _ hcs => ?_⟩
  · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Prod.mk.inj (hemb.injective hst)).1
    refine Or.inr ⟨rfl, fun u => ?_⟩
    have : Circle.exp (u + (t - s)) = Circle.exp u :=
      Circle.exp_eq_exp.2 ⟨-n, by push_cast; linarith⟩
    simp only [this]
  · obtain ⟨O, hO, hOe⟩ := exists_isOpen_piece hemb hRc hdisj hsub hcov
      (S := {p | p.2 = 0 ∨ p.2 = 1})
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const))
      (H.annulus_boundary i) (W := (Circle.exp '' U) ×ˢ {σ e}ᶜ)
      ((Circle.isCoveringMap_exp.isOpenMap U hU).prod isOpen_compl_singleton) rfl
    refine ⟨O, hO, hOe.trans ?_⟩
    ext x
    constructor
    · rintro ⟨⟨z, r⟩, ⟨⟨⟨s, hs, rfl⟩, hr⟩, hr'⟩, rfl⟩
      obtain rfl : r = e := by
        rcases he with rfl | rfl <;> rcases hr' with h | h <;>
          first | exact h | exact absurd (show r = σ _ from by simpa using h) hr
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(Circle.exp s, e), ⟨⟨mem_image_of_mem _ hs, hσ.symm⟩, he⟩, rfl⟩
  · -- the path stays in the circle
    have hA : IsClosed (range fun z => a i (z, e)) :=
      (isCompact_range ((a i).continuous.comp (Continuous.prodMk_left e))).isClosed
    have hB : IsClosed (range (fun z => a i (z, σ e)) ∪ bandRest a q (.inl i)) :=
      (isCompact_range ((a i).continuous.comp (Continuous.prodMk_left _))).isClosed.union hRc
    have hAB : Disjoint (range fun z => a i (z, e))
        (range (fun z => a i (z, σ e)) ∪ bandRest a q (.inl i)) := by
      refine disjoint_union_right.2 ⟨disjoint_left.2 ?_,
        hdisj.mono_left (range_comp_subset_range (fun z => (z, e)) (a i))⟩
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact hσ (Prod.mk.inj (hemb.injective hw)).2
    have hcA : MapsTo c (Icc (-1) 1) (range fun z => a i (z, e)) := by
      refine mapsTo_piece hA hB hAB hc (fun u hu => ?_) ⟨_, hcs.symm⟩
      obtain ⟨hT, hP⟩ := hcT hu
      rcases hcov hT with ⟨⟨z, r⟩, hzr⟩ | hR
      · rcases ((H.annulus i).2.2 (z, r)).1 (hzr ▸ hP.1) with rfl | rfl <;> rcases he with rfl | rfl
        all_goals first
          | exact Or.inl ⟨z, hzr⟩
          | exact Or.inr (Or.inl ⟨z, by simpa using hzr⟩)
      · exact Or.inr (Or.inr hR)
    have hcl : ∀ u, max (-1 : ℝ) (min 1 u) ∈ Icc (-1 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    choose g hg using fun u : ℝ => hcA (hcl u)
    have hcont : Continuous g := by
      rw [(hemb.comp (isEmbedding_prodMkLeft e)).continuous_iff]
      exact (hc.comp_continuous (by fun_prop) hcl).congr fun u => (hg u).symm
    have hg0 : Circle.exp s = g 0 := (Prod.mk.inj (hemb.injective ((show c 0 = a i (g 0, e) by
      simpa using (hg 0).symm).symm.trans hcs))).1.symm
    obtain ⟨F, ⟨hF0, hFexp⟩, -⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨g, hcont⟩ 0 s hg0
    refine ⟨F, F.continuous.continuousOn, mapsTo_univ _ _, hF0, fun u hu => ?_⟩
    have h1 : Circle.exp (F u) = g u := congrFun hFexp u
    show a i (Circle.exp (F u), e) = c u
    rw [h1]
    simpa [min_eq_right hu.2, max_eq_right hu.1] using hg u

/-- **A horizontal side of a square**, off its ends, is a side curve. -/
theorem IsBandFamily.isSideCurve_square (H : IsBandFamily P a q) (j : Fin l) {e : I}
    (he : e = 0 ∨ e = 1) :
    IsSideCurve P (bandUnion a q) (fun s => q j (projIcc 0 1 zero_le_one s, e)) (Ioo 0 1) := by
  obtain ⟨hRc, hdisj, hsub, hcov⟩ := bandRest_spec H (.inr j)
  simp only [Sum.elim_inr] at hdisj hsub hcov
  have hemb := (H.square j).1
  have hσ : σ e ≠ e := by rcases he with rfl | rfl <;> simp
  have hproj : ∀ s ∈ Ioo (0 : ℝ) 1, (projIcc 0 1 zero_le_one s : ℝ) = s := fun s hs =>
    congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hs))
  have hends : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) → ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) := fun p hp =>
    hp.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1,
      q j (projIcc 0 1 zero_le_one s, e) ∈ P \ parabolic P := fun s hs => by
    have hP := ((H.square j).2.2 (projIcc 0 1 zero_le_one s, e)).2 he
    refine ⟨hP, fun hpar => ?_⟩
    rcases hends (_, e) (H.corner j _ hP hpar) with h | h <;> rw [hproj s hs] at h
    exacts [hs.1.ne' h, hs.2.ne h]
  refine ⟨isOpen_Ioo, ordConnected_Ioo,
    ((q j).continuous.comp (continuous_projIcc.prodMk continuous_const)).continuousOn,
    fun s hs => ⟨hsub (mem_range_self _), hin s hs⟩, fun s hs t ht hst => ?_, fun U hUJ hU => ?_,
    fun c hc hcT s hs hcs => ?_⟩
  · refine Or.inl ?_
    rw [← hproj s hs, ← hproj t ht, (Prod.mk.inj (hemb.injective hst)).1]
  · obtain ⟨O, hO, hOe⟩ := exists_isOpen_piece hemb hRc hdisj hsub hcov
      (S := {p | (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1})
      (((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_fst continuous_const)).union
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const)))
      (H.square_boundary j) (W := {p | (p.1 : ℝ) ∈ U} ∩ {p | p.2 ≠ σ e})
      ((hU.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_ne_fun continuous_snd continuous_const)) rfl
    refine ⟨O, hO, hOe.trans ?_⟩
    ext x
    constructor
    · rintro ⟨⟨u, r⟩, ⟨⟨hu, hr⟩, hf⟩, rfl⟩
      rcases hf with h | hr'
      · rcases hends (u, r) h with h | h
        exacts [absurd h (hUJ hu).1.ne', absurd h (hUJ hu).2.ne]
      obtain rfl : r = e := by
        rcases he with rfl | rfl <;> rcases hr' with h | h <;>
          first | exact h | exact absurd (show r = σ _ from by simpa using h) hr
      exact ⟨u, hu, by simp [projIcc_val]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(_, e), ⟨⟨show (projIcc 0 1 zero_le_one s : ℝ) ∈ U by rwa [hproj s (hUJ hs)],
        hσ.symm⟩, Or.inr he⟩, rfl⟩
  · have hA : IsClosed (range fun u => q j (u, e)) :=
      (isCompact_range ((q j).continuous.comp (Continuous.prodMk_left e))).isClosed
    have hB : IsClosed (range (fun u => q j (u, σ e)) ∪ bandRest a q (.inr j)) :=
      (isCompact_range ((q j).continuous.comp (Continuous.prodMk_left _))).isClosed.union hRc
    have hAB : Disjoint (range fun u => q j (u, e))
        (range (fun u => q j (u, σ e)) ∪ bandRest a q (.inr j)) := by
      refine disjoint_union_right.2 ⟨disjoint_left.2 ?_,
        hdisj.mono_left (range_comp_subset_range (fun u => (u, e)) (q j))⟩
      rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
      exact hσ (Prod.mk.inj (hemb.injective hw)).2
    have hcA : MapsTo c (Icc (-1) 1) (range fun u => q j (u, e)) := by
      refine mapsTo_piece hA hB hAB hc (fun u hu => ?_) ⟨_, hcs.symm⟩
      obtain ⟨hT, hP⟩ := hcT hu
      rcases hcov hT with ⟨⟨z, r⟩, hzr⟩ | hR
      · rcases ((H.square j).2.2 (z, r)).1 (hzr ▸ hP.1) with rfl | rfl <;> rcases he with rfl | rfl
        all_goals first
          | exact Or.inl ⟨z, hzr⟩
          | exact Or.inr (Or.inl ⟨z, by simpa using hzr⟩)
      · exact Or.inr (Or.inr hR)
    have hcl : ∀ u, max (-1 : ℝ) (min 1 u) ∈ Icc (-1 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    choose g hg using fun u : ℝ => hcA (hcl u)
    have hcont : Continuous g := by
      rw [(hemb.comp (isEmbedding_prodMkLeft e)).continuous_iff]
      exact (hc.comp_continuous (by fun_prop) hcl).congr fun u => (hg u).symm
    have hmem : ∀ u, (g u : ℝ) ∈ Ioo (0 : ℝ) 1 := fun u => by
      obtain ⟨hT, hP⟩ := hcT (hcl u)
      refine ⟨(g u).2.1.lt_of_ne fun h => hP.2 ?_, (g u).2.2.lt_of_ne fun h => hP.2 ?_⟩
      all_goals
        rw [← hg u]
        refine H.vertical_mem_parabolic j (p := (g u, e)) ?_
      · exact Or.inl (Subtype.ext h.symm)
      · exact Or.inr (Subtype.ext h)
    refine ⟨fun u => g u, (continuous_subtype_val.comp hcont).continuousOn, fun u _ => hmem u,
      ?_, fun u hu => ?_⟩
    · have : q j (g 0, e) = q j (projIcc 0 1 zero_le_one s, e) := by
        rw [← hcs]
        simpa using hg 0
      show (g 0 : ℝ) = s
      rw [(Prod.mk.inj (hemb.injective this)).1, hproj s hs]
    · dsimp only
      rw [projIcc_val]
      simpa [min_eq_right hu.2, max_eq_right hu.1] using hg u

end SkeinStructure.Guts

end
