/-
Representatives of finitely many vertices of the curve graph of a closed surface at once.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Surface.Basic.Witnesses.Genus
import Canon.Surface.CurveGraph

/-!
# Simultaneous representatives in the curve graph

Finitely many classes of essential curves of the standard closed surface have smooth members of
which the adjacent ones are disjoint.

## Main results

* `Surface.EssentialCurveClass.mk_eq_mk_iff`: equal classes are isotopic members.
* `Surface.exists_disjoint_members`: the representatives.
-/

noncomputable section

open Set Function Topology FurtherProofs
open scoped Manifold ContDiff unitInterval

/-- A smooth curve of an oriented surface which bounds no disc is not freely homotopic to a
constant. -/
theorem Canon.SimpleClosedCurve.not_loopHomotopic_const_of_not_boundsDisk {F : Type}
    [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Canon.ManifoldOrientation (𝓡 2) F)
    (γ : Canon.SimpleClosedCurve (𝓡 2) F) (hγ : ¬ Surface.BoundsDisk γ.range) (x : F) :
    ¬ Surface.LoopHomotopic γ.toFun fun _ => x := by
  obtain ⟨M, _, _, _, _, _, o', ⟨Φ⟩⟩ := Canon.exists_overHalfSpace_two o
  intro hnull
  have hs := Canon.isCurveSystem_comp Φ (z := fun _ : Fin 1 => γ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => 1) fun _ => .inl rfl
  have hmulti : Surface.IsSmoothMulticurve (⋃ _i : Fin 1, Set.range fun s => Φ (γ (1 * s))) :=
    ⟨1, _, fun i => ⟨CurveIsotopy.isSmoothSimpleClosedCurve hs i, fun h => hγ (by
      rw [γ.range_comp_mul _ (.inl rfl)] at h
      exact (Surface.boundsDisk_image_homeomorph Φ.toHomeomorph _).1 h.boundsDisk)⟩,
      CurveIsotopy.pairwise_disjoint_range hs, rfl⟩
  refine CurveIsotopy.not_nullHomotopic o' hs hmulti 0 (Φ x) ?_
  have := hnull.comp Φ.contMDiff.continuous
  simpa [Function.comp_def] using this

namespace Surface

/-- Two essential curves have one class exactly when they are isotopic. -/
theorem EssentialCurveClass.mk_eq_mk_iff {S : Type*} [TopologicalSpace S] {C D : Set S}
    (hC : IsEssentialCurve C) (hD : IsEssentialCurve D) :
    EssentialCurveClass.mk C hC = EssentialCurveClass.mk D hD ↔ IsotopicB C D := by
  refine ⟨fun h => ?_, fun h => Subtype.ext (Quot.sound h)⟩
  exact (IsotopicB.equivalence.comap
    (Subtype.val : {C : Set S // IsMulticurve C} → Set S)).eqvGen_iff.1
      (Quot.eqvGen_exact (congrArg Subtype.val h))

/-- The members of one class are isotopic. -/
theorem EssentialCurveClass.isotopicB_of_mem {S : Type*} [TopologicalSpace S]
    {a : EssentialCurveClass S} {C D : Set S} (hC : C ∈ a) (hD : D ∈ a) : IsotopicB C D := by
  obtain ⟨hC, rfl⟩ := hC
  obtain ⟨hD, h⟩ := hD
  exact ((EssentialCurveClass.mk_eq_mk_iff hD hC).1 h).symm

/-- An essential curve isotopic to a member of a class is a member. -/
theorem EssentialCurveClass.mem_of_isotopicB {S : Type*} [TopologicalSpace S]
    {a : EssentialCurveClass S} {C D : Set S} (hC : C ∈ a) (hD : IsEssentialCurve D)
    (h : IsotopicB C D) : D ∈ a := by
  obtain ⟨hC, rfl⟩ := hC
  exact ⟨hD, (EssentialCurveClass.mk_eq_mk_iff hD hC).2 h.symm⟩

/-- A closed curve on a set which bounds a disc is freely homotopic to a constant. -/
theorem BoundsDisk.exists_loopHomotopic_const {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : BoundsDisk C) {γ : ℝ → X} (hγ : Continuous γ) (hp : Periodic γ 1)
    (hm : ∀ t, γ t ∈ C) : ∃ z, LoopHomotopic γ fun _ => z := by
  obtain ⟨f, hf, rfl⟩ := hC
  choose w hw hwt using hm
  have hwc : Continuous w := hf.continuous_iff.2 (by rwa [show f ∘ w = γ from funext hwt])
  have hmem : ∀ q : ℝ × ℝ, ((1 - (projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) : ℝ) : ℂ) * (w q.2 : ℂ) ∈
      Metric.closedBall (0 : ℂ) 1 := fun q => by
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one q.1).2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) (mem_closedBall_zero_iff.1 (w q.2).2)
  have hwp : ∀ t, w (t + 1) = w t := fun t => hf.injective (by rw [hwt, hwt]; exact hp t)
  refine ⟨f ⟨0, by simp⟩, fun q => f ⟨_, hmem q⟩, hf.continuous.comp (by fun_prop), fun t => ?_,
    fun t => ?_, fun u t => by simp only [hwp]⟩
  · refine (congrArg f (Subtype.ext ?_)).trans (hwt t)
    show ((1 - (projIcc (0 : ℝ) 1 zero_le_one (0 : ℝ) : ℝ) : ℝ) : ℂ) * (w t : ℂ) = w t
    simp
  · refine congrArg f (Subtype.ext ?_)
    show ((1 - (projIcc (0 : ℝ) 1 zero_le_one (1 : ℝ) : ℝ) : ℝ) : ℂ) * (w t : ℂ) = 0
    simp

/-- Parametrisations of isotopic simple closed curves are freely homotopic up to direction. -/
theorem exists_sign_loopHomotopic_of_isotopicB {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ δ : ℝ → X} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) (hδ : Continuous δ) (hδp : Periodic δ 1)
    (hδi : ∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n) (h : IsotopicB (range γ) (range δ)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ fun t => δ (ε * t) := by
  obtain ⟨F, hF, hemb, h0, h1⟩ := h
  let γ' : ℝ → range γ := fun t => ⟨γ t, mem_range_self t⟩
  have hγ' : Continuous γ' := hγ.subtype_mk _
  have hp : ∀ t, γ' (t + 1) = γ' t := fun t => Subtype.ext (hγp t)
  have hi : ∀ s t, F (1, γ' s) = F (1, γ' t) → ∃ n : ℤ, t = s + n := fun s t e =>
    hγi s t (congrArg Subtype.val ((hemb 1).injective e))
  obtain ⟨ε, hε, hh⟩ := exists_sign_loopHomotopic hδ hδp hδi
    (δ := fun t => F (1, γ' t)) (hF.comp (by fun_prop)) (fun t => congrArg _ (by rw [hp])) hi
    (range_subset_iff.2 fun t => h1.subset ⟨γ' t, rfl⟩)
  refine ⟨ε, hε, LoopHomotopic.trans ⟨fun q => F (projIcc 0 1 zero_le_one q.1, γ' q.2),
    hF.comp (by fun_prop), fun t => ?_, fun t => ?_, fun u t => congrArg _ (by rw [hp])⟩ hh⟩
  · show F (projIcc (0 : ℝ) 1 zero_le_one 0, γ' t) = γ t
    rw [projIcc_left]
    exact h0 (γ' t)
  · show F (projIcc (0 : ℝ) 1 zero_le_one 1, γ' t) = F (1, γ' t)
    rw [projIcc_right]
    rfl

/-- The end of an isotopy of the space carries a subset to an isotopic one. -/
theorem isotopicB_image_of_family {X : Type*} [TopologicalSpace X] {G : I → X ≃ₜ X}
    (hG : Continuous fun p : I × X => G p.1 p.2) (h0 : G 0 = Homeomorph.refl X) (C : Set X) :
    IsotopicB C (G 1 '' C) :=
  ⟨fun p => G p.1 p.2, hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun t => (G t).isEmbedding.comp IsEmbedding.subtypeVal,
    fun x => DFunLike.congr_fun h0 (x : X), by
      rw [image_eq_range]⟩

variable {g : ℕ}

/-- The standard surface presents itself as a closed surface. -/
theorem isPuncturedSurface_id_standard (g : ℕ) :
    IsPuncturedSurface (id : standard g → standard g) g 0 :=
  ⟨isOfType_standard_iff.2 rfl, IsOpenEmbedding.id, by simp, by simp⟩

/-- A member of a class of the standard surface is carried by isotopy, fixing a closed set that
it misses, onto a smooth member. -/
theorem exists_smooth_mem {a : EssentialCurveClass (standard g)} {C P : Set (standard g)}
    (hC : C ∈ a) (hP : IsClosed P) (hCP : Disjoint C P) :
    ∃ c : Canon.SimpleClosedCurve (𝓡 2) (standard g), c.range ∈ a ∧ Disjoint c.range P := by
  have : CompactSpace (standard g) := (isOfType_standard_iff.2 rfl).compactSpace
  obtain ⟨hCe, -⟩ := id hC
  obtain ⟨c, G, hG, h0, hfix, h1⟩ := exists_isotopy_image_eq_smooth hP hCe.1 hCP
  refine ⟨c, h1 ▸ EssentialCurveClass.mem_of_isotopicB hC (hCe.image (G 1))
    (isotopicB_image_of_family hG h0 C), h1 ▸ disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hxP
  exact disjoint_left.1 hCP hx ((G 1).injective ((hfix 1 _ hxP)) ▸ hxP)

/-- Smooth members of one class are freely homotopic up to direction, and none is null-homotopic. -/
theorem isHomotopicTo_of_mem {a : EssentialCurveClass (standard g)}
    {c d : Canon.SimpleClosedCurve (𝓡 2) (standard g)} (hc : c.range ∈ a) (hd : d.range ∈ a) :
    c.IsHomotopicTo d ∧ ∀ z, ¬ LoopHomotopic c.toFun fun _ => z :=
  ⟨exists_sign_loopHomotopic_of_isotopicB c.contMDiff_toFun.continuous c.periodic c.injective_mod
    d.contMDiff_toFun.continuous d.periodic d.injective_mod
    (EssentialCurveClass.isotopicB_of_mem hc hd),
    c.not_loopHomotopic_const_of_not_boundsDisk (Manifold.Orientation.toOther
      (standardOrientation g)) hc.1.2.1⟩

/-- A curve freely homotopic up to direction to a member of a class is a member. -/
theorem mem_of_isHomotopicTo {a : EssentialCurveClass (standard g)}
    {c d : Canon.SimpleClosedCurve (𝓡 2) (standard g)} (hc : c.range ∈ a)
    (h : d.IsHomotopicTo c) : d.range ∈ a := by
  have : CompactSpace (standard g) := (isOfType_standard_iff.2 rfl).compactSpace
  obtain ⟨ε, hε, hh⟩ := h.symm
  have hr : range (fun t => d (ε * t)) = d.range := by
    simpa using d.range_comp_mul id hε
  have hiso : IsotopicB c.range d.range := hr ▸
    (isPuncturedSurface_id_standard g).isotopicB_of_loopHomotopic c.contMDiff_toFun.continuous
      c.periodic c.injective_mod (d.contMDiff_toFun.continuous.comp (by fun_prop))
      (fun t => by
        rcases hε with rfl | rfl
        · simpa using d.periodic t
        · show d.toFun ((-1) * (t + 1)) = d.toFun ((-1) * t)
          rw [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring]
          exact d.periodic.sub_eq _)
      (fun s t e => by
        obtain ⟨n, hn⟩ := d.injective_mod _ _ e
        rcases hε with rfl | rfl
        · exact ⟨n, by linarith⟩
        · exact ⟨-n, by push_cast; linarith⟩)
      (isHomotopicTo_of_mem hc hc).2 hh
  refine EssentialCurveClass.mem_of_isotopicB hc
    ⟨d.isSimpleClosedCurve_range, fun hd => ?_, not_isPeripheralLoop_of_compactSpace _⟩ hiso
  obtain ⟨z, hz⟩ := hd.exists_loopHomotopic_const d.contMDiff_toFun.continuous d.periodic
    fun t => mem_range_self t
  exact h.not_null (isHomotopicTo_of_mem hc hc).2 z hz

/-- Finitely many classes of the standard closed surface have smooth members of which the
adjacent ones are disjoint. -/
theorem exists_disjoint_members (V : Finset (EssentialCurveClass (standard g))) :
    ∃ c : EssentialCurveClass (standard g) → Canon.SimpleClosedCurve (𝓡 2) (standard g),
      (∀ a, (c a).range ∈ a) ∧ ∀ a ∈ V, ∀ b ∈ V, (curveGraph (standard g)).Adj a b →
        Disjoint (c a).range (c b).range := by
  classical
  have : CompactSpace (standard g) := (isOfType_standard_iff.2 rfl).compactSpace
  have : ConnectedSpace (standard g) := (isOfType_standard_iff.2 rfl).connectedSpace
  have hex : ∀ a : EssentialCurveClass (standard g),
      ∃ c : Canon.SimpleClosedCurve (𝓡 2) (standard g), c.range ∈ a := fun a => by
    obtain ⟨C, hC, rfl⟩ := a.exists_mk
    exact (exists_smooth_mem ⟨hC, rfl⟩ isClosed_empty (disjoint_empty _)).imp fun c h => h.1
  choose c₀ hc₀ using hex
  obtain ⟨d, hd, hdis⟩ := Canon.SimpleClosedCurve.exists_disjoint_of_homotopicTo
    (Manifold.Orientation.toOther (standardOrientation g))
    (fun i => c₀ (V.equivFin.symm i).1) fun i => (isHomotopicTo_of_mem (hc₀ _) (hc₀ _)).2
  let c : EssentialCurveClass (standard g) → Canon.SimpleClosedCurve (𝓡 2) (standard g) :=
    fun a => if h : a ∈ V then d (V.equivFin ⟨a, h⟩) else c₀ a
  refine ⟨c, fun a => ?_, fun a ha b hb hab => ?_⟩
  · by_cases h : a ∈ V
    · simp only [c, dif_pos h]
      exact mem_of_isHomotopicTo (hc₀ a) (by simpa using hd (V.equivFin ⟨a, h⟩))
    · simp only [c, dif_neg h]
      exact hc₀ a
  · simp only [c, dif_pos ha, dif_pos hb]
    obtain ⟨hne, X, Y, hX, hY, hXY⟩ := hab
    obtain ⟨x, hx, hxY⟩ := exists_smooth_mem hX
      ((hY.1.1.isCompact).isClosed) hXY
    obtain ⟨y, hy, hyx⟩ := exists_smooth_mem hY x.isCompact_range.isClosed hxY.symm
    exact hdis _ _ (fun e => hne (by simpa using V.equivFin.injective e)) x y
      (by simpa using (isHomotopicTo_of_mem hx (hc₀ a)).1)
      (by simpa using (isHomotopicTo_of_mem hy (hc₀ b)).1) hyx.symm

end Surface
