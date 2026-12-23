/-
Isotopies of a punctured surface between homotopic curves, and pushing a curve off itself.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.MarkedSurface.Parallel.SlideCircle
import Canon.Lemmas.Surface.CurveFlat

/-!
# Homotopic curves and ambient isotopy

Homotopic smooth curves of an oriented surface, not null-homotopic, are carried to each other by
an isotopy of the surface; so a curve homotopic to an essential one is essential and isotopic to
it, and a loop which misses one of them is carried to a homotopic loop which misses the other.
An essential curve of an open piece of a closed surface is isotopic to a smooth one which lies
in a given neighbourhood of it, misses it and is transverse to given curves.

## Main results

* `BordismPresentation.CurveComplex.exists_family_of_isHomotopicTo`: the isotopy.
* `BordismPresentation.CurveComplex.exists_avoiding_of_isHomotopicTo`: the moved loop.
* `BordismPresentation.CurveComplex.exists_homeomorph_push`: the curve carried off.
* `BordismPresentation.CurveComplex.exists_push`: the curve pushed off.
-/

noncomputable section

open Set Function Filter Topology Surface FurtherProofs
open scoped Manifold ContDiff unitInterval

namespace BordismPresentation.CurveComplex

open Canon (SimpleClosedCurve ManifoldOrientation)

section Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Homotopic curves, one not null-homotopic, are carried to each other by an isotopy of the
surface. -/
theorem exists_family_of_isHomotopicTo (o : ManifoldOrientation (𝓡 2) F)
    {a c : SimpleClosedCurve (𝓡 2) F} (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (h : c.IsHomotopicTo a) :
    ∃ G : I → F ≃ₜ F, Continuous (fun p : I × F => G p.1 p.2) ∧ G 0 = Homeomorph.refl F ∧
      G 1 '' a.range = c.range := by
  obtain ⟨ε, hε, hh⟩ := h.symm
  obtain ⟨M, _, _, _, _, _, o', ⟨Φ⟩⟩ := Canon.exists_overHalfSpace_two o
  have hsys : ∀ (d : SimpleClosedCurve (𝓡 2) F) (δ : ℝ), (δ = 1 ∨ δ = -1) →
      IsCurveSystem fun (_ : Fin 1) s => Φ (d (δ * s)) := fun d δ hδ =>
    Canon.isCurveSystem_comp Φ (z := fun _ : Fin 1 => d)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => δ) fun _ => hδ
  obtain ⟨-, Ψ, hΨ, hΨ0, him⟩ := CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o'
    (hsys a 1 (.inl rfl)) (hsys c ε hε) (fun _ y hy => ha (Φ.symm y) (by
      have := hy.comp Φ.symm.continuous
      simpa [Function.comp_def] using this))
    fun _ => by simpa [Function.comp_def] using hh.comp Φ.continuous
  simp only [iUnion_const, a.range_comp_mul Φ (.inl rfl), c.range_comp_mul Φ hε] at him
  refine ⟨fun t => (Φ.toHomeomorph.trans (Skein.SurfaceDiagram.timeMap Ψ.toHomeomorph hΨ t)).trans
    Φ.toHomeomorph.symm, ?_, ?_, ?_⟩
  · exact Φ.symm.continuous.comp (continuous_snd.comp (Ψ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (Φ.continuous.comp continuous_snd))))
  · refine Homeomorph.ext fun x => ?_
    show Φ.symm (Ψ (((0 : I) : ℝ), Φ x)).2 = x
    rw [Set.Icc.coe_zero, hΨ0]
    exact Φ.symm_apply_apply x
  · show (fun x => Φ.symm (Ψ (((1 : I) : ℝ), Φ x)).2) '' a.range = c.range
    have e : (fun x => Φ.symm (Ψ (((1 : I) : ℝ), Φ x)).2) =
        ⇑Φ.symm ∘ ((fun p => (Ψ (1, p)).2) ∘ ⇑Φ) := funext fun x => by
      show Φ.symm (Ψ (((1 : I) : ℝ), Φ x)).2 = Φ.symm (Ψ ((1 : ℝ), Φ x)).2
      rw [Set.Icc.coe_one]
    rw [e, image_comp, image_comp, him, ← image_comp,
      show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, image_id]

/-- A curve homotopic to an essential one is essential and isotopic to it. -/
theorem isEssentialCurve_of_isHomotopicTo (o : ManifoldOrientation (𝓡 2) F)
    {a c : SimpleClosedCurve (𝓡 2) F} (ha : IsEssentialCurve a.range) (h : c.IsHomotopicTo a) :
    IsEssentialCurve c.range ∧ IsotopicB a.range c.range := by
  obtain ⟨G, hG, h0, h1⟩ := exists_family_of_isHomotopicTo o
    (a.not_loopHomotopic_const_of_not_boundsDisk o ha.2.1) h
  exact ⟨h1 ▸ ha.image (G 1), h1 ▸ isotopicB_image_of_family hG h0 a.range⟩

/-- If a loop homotopic to `φ` misses a curve, then one misses each curve homotopic to it. -/
theorem exists_avoiding_of_isHomotopicTo (o : ManifoldOrientation (𝓡 2) F)
    {a c : SimpleClosedCurve (𝓡 2) F} (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (h : c.IsHomotopicTo a) {φ ψ : ℝ → F} (hψ : LoopHomotopic φ ψ)
    (hoff : ∀ t, ψ t ∉ a.range) :
    ∃ ψ', LoopHomotopic φ ψ' ∧ ∀ t, ψ' t ∉ c.range := by
  obtain ⟨G, hG, h0, h1⟩ := exists_family_of_isHomotopicTo o ha h
  refine ⟨fun t => G 1 (ψ t), hψ.trans ?_, fun t ht => hoff t ?_⟩
  · obtain ⟨H, hH, -, hH1, hHp⟩ := hψ
    have hψc : Continuous ψ := by
      rw [show ψ = fun t => H (1, t) from funext fun t => (hH1 t).symm]
      fun_prop
    refine ⟨fun q => G (projIcc (0 : ℝ) 1 (zero_le_one' ℝ) q.1) (ψ q.2),
      ?_, fun t => ?_, fun t => ?_, fun u t => congrArg _ ?_⟩
    · exact hG.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
        (hψc.comp continuous_snd))
    · show G (projIcc (0 : ℝ) 1 zero_le_one 0) (ψ t) = ψ t
      rw [projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, h0]
      rfl
    · show G (projIcc (0 : ℝ) 1 zero_le_one 1) (ψ t) = G 1 (ψ t)
      rw [projIcc_right]
      rfl
    · rw [← hH1, ← hH1, hHp]
  · rw [← h1] at ht
    exact (G 1).injective.mem_set_image.1 ht

end Surface

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {U : TopologicalSpace.Opens M}

/-- A simple closed curve of an open piece of a closed surface is carried to a smooth one inside a
given neighbourhood by an isotopy of the piece. -/
private theorem exists_smooth_image {C O : Set U} (hC : IsSimpleClosedCurve C) (hO : IsOpen O)
    (hCO : C ⊆ O) :
    ∃ (c : SimpleClosedCurve (𝓡 2) U) (G : I → U ≃ₜ U), Continuous (fun p : I × U => G p.1 p.2) ∧
      G 0 = Homeomorph.refl U ∧ G 1 '' C = c.range ∧ c.range ⊆ O := by
  set P : Set M := (Subtype.val '' O)ᶜ with hP
  have hPc : IsClosed P := (U.isOpen.isOpenMap_subtype_val O hO).isClosed_compl
  obtain ⟨x, G, hG, h0, hfix, h1⟩ := exists_isotopy_image_eq_smooth hPc
    (hC.image U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding)
    (disjoint_compl_right_iff_subset.2 (image_mono hCO))
  have hmem : ∀ t (y : M), y ∈ (U : Set M) ↔ G t y ∈ (U : Set M) := by
    have key : ∀ y : M, y ∉ (U : Set M) → y ∈ P := fun y hy => by
      rintro ⟨u, -, rfl⟩
      exact hy u.2
    refine fun t y => ⟨fun hy => by_contra fun h => ?_, fun hy => by_contra fun h => ?_⟩
    · exact h (by rw [(G t).injective (hfix t _ (key _ h))]; exact hy)
    · exact h (by rwa [hfix t y (key y h)] at hy)
  have hxO : ∀ t, x t ∈ Subtype.val '' O := fun t => by
    obtain ⟨y, hy, hyt⟩ : x t ∈ G 1 '' (Subtype.val '' C) := h1.symm ▸ ⟨t, rfl⟩
    by_contra h
    have := (G 1).injective (hyt.trans (hfix 1 _ h).symm)
    exact h (this ▸ image_mono hCO hy)
  have hxU : ∀ t, x t ∈ U := fun t => by
    obtain ⟨u, -, hu⟩ := hxO t
    exact hu ▸ u.2
  let f : ℝ → U := fun t => ⟨x t, hxU t⟩
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff U f t).1 (x.contMDiff_toFun t)
  let c : SimpleClosedCurve (𝓡 2) U :=
    { toFun := f
      contMDiff_toFun := hcs
      periodic := fun t => Subtype.ext (x.periodic t)
      injective_mod := fun s t h => x.injective_mod s t (congrArg Subtype.val h)
      immersion := fun t hz => x.immersion t (by
        rw [show x.toFun = Subtype.val ∘ f from rfl,
          mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
            (hcs.mdifferentiableAt (n := ∞) (by simp))]
        show mfderiv (𝓡 2) (𝓡 2) Subtype.val _ (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) _ t (1 : ℝ)) = 0
        rw [hz, map_zero]) }
  refine ⟨c, fun t => (G t).subtype (hmem t), ?_, ?_, ?_, ?_⟩
  · exact (hG.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact Homeomorph.ext fun y => Subtype.ext (DFunLike.congr_fun h0 (y : M))
  · refine Subtype.val_injective.image_injective ?_
    show Subtype.val '' ((fun y : U => (⟨G 1 y, _⟩ : U)) '' C) = Subtype.val '' c.range
    rw [← image_comp]
    show (fun y : U => G 1 y) '' C = Subtype.val '' Set.range (fun t => (⟨x t, hxU t⟩ : U))
    rw [← range_comp, show (Subtype.val ∘ fun t => (⟨x t, hxU t⟩ : U)) = x.toFun from rfl,
      ← image_image (G 1) Subtype.val]
    exact h1
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, hut⟩ := hxO t
    exact (Subtype.ext hut : u = c t) ▸ hu

/-- A homeomorphism of an open piece of a closed oriented surface carries an essential curve to an
isotopic smooth one in a given neighbourhood which misses it and is transverse to given curves. -/
theorem exists_homeomorph_push (o : ManifoldOrientation (𝓡 2) U) {C O : Set U}
    (hC : IsEssentialCurve C) (hO : IsOpen O) (hCO : C ⊆ O) {κ : Type*} [Finite κ]
    (g : κ → SimpleClosedCurve (𝓡 2) U) :
    ∃ (c : SimpleClosedCurve (𝓡 2) U) (h : U ≃ₜ U), h '' C = c.range ∧ c.range ⊆ O ∧
      Disjoint C c.range ∧ IsotopicB C c.range ∧ ∀ i, c.IsTransverse (g i) := by
  obtain ⟨η, hη, hηC⟩ := hC.1
  have hchart : ∀ x : U, ∃ e : OpenPartialHomeomorph U ℂ, x ∈ e.source := fun x =>
    let ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  obtain ⟨b, hb, hbi, hbo, hbO, hb0⟩ := MarkedSurface.exists_collar_circle
    (Manifold.Orientation.ofOther o) (by simp) hη
    (fun z => hηC.symm ▸ hC.1.planarAt hchart (hηC ▸ mem_range_self z)) hO (hηC.symm ▸ hCO)
  obtain ⟨Φ, hΦ, hΦ0, -, hΦc⟩ := MarkedSurface.exists_isotopy_of_collar_circle hb hbi hbo
  have hC₁ : Disjoint C (Φ 1 '' C) ∧ Φ 1 '' C ⊆ O := by
    constructor
    · rw [disjoint_left, ← hηC]
      rintro _ ⟨z, rfl⟩ ⟨_, ⟨w, rfl⟩, hw⟩
      rw [← hb0, ← hb0, hΦc] at hw
      have := congrArg Prod.snd (hbi ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩ hw)
      norm_num at this
    · rw [← hηC]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact hbO ⟨(z, 1 / 2), ⟨mem_univ _, by norm_num⟩, by rw [← hb0, hΦc]; norm_num⟩
  have hCc : IsClosed C := hC.1.isCompact.isClosed
  obtain ⟨x, G, hG, hG0, hG1, hxO⟩ := exists_smooth_image
    (hC.image (Φ 1)).1 (hO.sdiff hCc) fun z hz =>
      ⟨hC₁.2 hz, fun h => disjoint_left.1 hC₁.1 h hz⟩
  have hx : IsEssentialCurve x.range := hG1 ▸ (hC.image (Φ 1)).image (G 1)
  have hxiso : IsotopicB C x.range := (isotopicB_image_of_family hΦ hΦ0 C).trans
    (hG1 ▸ isotopicB_image_of_family hG hG0 _)
  obtain ⟨e, he, hex, heO⟩ := Canon.exists_annularBand_subset o (hO.sdiff hCc) hxO
  obtain ⟨s, -, -, hs⟩ := he.exists_isTransverse_parallel g one_pos finite_empty
  have hhom : (he.parallel s).IsHomotopicTo x := hex ▸ ⟨1, .inl rfl,
    fun q => e (q.2, (1 - q.1) * s), he.contMDiff.continuous.comp (by fun_prop),
    fun t => by simp; rfl, fun t => by simp; rfl, fun _ t => he.periodic t _⟩
  obtain ⟨K, hK, hK0, hK1⟩ := exists_family_of_isHomotopicTo o
    (x.not_loopHomotopic_const_of_not_boundsDisk o hx.2.1) hhom
  have hsub : (he.parallel s).range ⊆ O \ C := fun z ⟨t, ht⟩ => heO ⟨(t, s), ht⟩
  refine ⟨he.parallel s, ((Φ 1).trans (G 1)).trans (K 1), ?_, fun z hz => (hsub hz).1,
    disjoint_right.2 fun z hz => (hsub hz).2,
    hxiso.trans (hK1 ▸ isotopicB_image_of_family hK hK0 x.range), hs⟩
  rw [← hK1, ← hG1, ← image_comp, ← image_comp]
  rfl

/-- An essential curve of an open piece of a closed oriented surface is isotopic to a smooth one
in a given neighbourhood which misses it and is transverse to given curves. -/
theorem exists_push (o : ManifoldOrientation (𝓡 2) U) {C O : Set U} (hC : IsEssentialCurve C)
    (hO : IsOpen O) (hCO : C ⊆ O) {κ : Type*} [Finite κ] (g : κ → SimpleClosedCurve (𝓡 2) U) :
    ∃ c : SimpleClosedCurve (𝓡 2) U, c.range ⊆ O ∧ Disjoint C c.range ∧
      IsEssentialCurve c.range ∧ IsotopicB C c.range ∧ ∀ i, c.IsTransverse (g i) := by
  obtain ⟨c, h, hc, hcO, hCc, hiso, ht⟩ := exists_homeomorph_push o hC hO hCO g
  exact ⟨c, hcO, hCc, hc ▸ hC.image h, hiso, ht⟩

end BordismPresentation.CurveComplex
