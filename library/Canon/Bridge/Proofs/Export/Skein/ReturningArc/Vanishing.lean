/-
A returning arc with both states plus kills the class of its tangle.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Clear
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.HalfDisc
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Sweep
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.Wall.Spectator
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Skein.StatedAlgebra

/-!
# Returning arcs kill classes

A returning arc is isotopic, past nothing else, to an arc over a half-plane through its ends.
With straight ends the heights between those of its ends are cleared by height exchanges, and the
arc is inserted from the half-plane, where a plus-stated arc is zero.

## Main statements

* `Export.exists_isotopicB_intoHalfPlane`: the isotopy.
* `Export.mk_eq_zero_of_returningArc`: the vanishing.
-/

noncomputable section

open Set Function Topology Filter
open Skein (halfPlanePt)
open scoped Manifold ContDiff

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {L : Type*}

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A band over the complement of the other shadows meets no other band. -/
theorem ne_of_fst_notMem_otherShadows
    (h : Skein.IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {i : Fin m} {p : F × ℝ}
    (hp : p.1 ∉ otherShadows c a i) :
    p ∉ Skein.bandSet c ∧ ∀ j, j ≠ i → ∀ q ∈ Skein.bandRect, p ≠ a j q := by
  constructor
  · rintro ⟨k, s, t, ht, rfl⟩
    refine hp (mem_iUnion₂.2 ⟨.inl k, Sum.inl_ne_inr, Int.fract s,
      ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩)
    have hper : Periodic (fun s => (c k (s, 0)).1) 1 := fun s =>
      congrArg Prod.fst (h.1.1.1.2.1 k s 0)
    show (c k (Int.fract s, 0)).1 = _
    rw [h.2.1 k s t (abs_le.1 ht), Int.fract]
    simpa using hper.sub_int_mul_eq (x := s) ⌊s⌋
  · rintro j hj q hq rfl
    exact hp (mem_iUnion₂.2 ⟨.inr j, fun e => hj (Sum.inr.inj e), q.1, hq.1,
      (h.2.2.1 j q hq).symm⟩)

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The points of the other bands lie over the other shadows. -/
theorem fst_mem_otherShadows {k : ℕ} {a : Fin (k + 1) → ℝ × ℝ → F × ℝ}
    (h : Skein.IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {i : Fin (k + 1)} {p : F × ℝ}
    (hp : p ∈ Skein.bandSystemSet c fun l => a (i.succAbove l)) :
    p.1 ∈ otherShadows c a i := by
  by_contra hn
  obtain ⟨hc, ha⟩ := ne_of_fst_notMem_otherShadows h hn
  rcases hp with hp | hp
  · exact hc hp
  · obtain ⟨l, q, hq, e⟩ := mem_iUnion.1 hp
    exact ha _ (Fin.succAbove_ne i l) q hq e.symm

/-- **Into the half-plane.**  The component `i` is moved by an isotopy past nothing else into a
band over the range of a half-plane through its ends, with heights near those of its ends. -/
theorem exists_isotopicB_intoHalfPlane {o : Manifold.Orientation (𝓡∂ 2) F} {i : Fin m}
    (h : Skein.IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hinj : ∀ κ, ∀ t ∈ Skein.coreDomain n m κ, ∀ t' ∈ Icc (0 : ℝ) 1,
      Skein.coreShadow c a κ t = Skein.coreShadow c a (.inr i) t' → κ = .inr i ∧ t = t')
    {D : TopologicalSpace.Opens F}
    (Φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (EuclideanSpace ℝ (Fin 2)) D ∞)
    (hDW : (D : Set F) ⊆ (otherShadows c a i)ᶜ)
    (hxD : (fun t => (a i (t, 0)).1) '' Ioo 0 1 ⊆ D) {f : EuclideanHalfSpace 2 → F}
    (hf : Canon.Skein.IsPositiveHalfPlaneChart o.toOther f)
    (hfD : ∀ p : EuclideanHalfSpace 2, 0 < p.1 0 → f p ∈ D)
    (hx0 : (a i (0, 0)).1 ∈ range f) (hx1 : (a i (1, 0)).1 ∈ range f)
    (hxO : ∀ t ∈ Icc (0 : ℝ) 1, (a i (t, 0)).1 ∉ otherShadows c a i)
    (hh : (a i (0, 0)).2 ≠ (a i (1, 0)).2)
    (T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) L) (τ : Fin m → Bool → L)
    (hT : T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a τ)) :
    ∃ (P : ℝ × ℝ → F × ℝ) (T₀ : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) L)
      (hP : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c (update a i P)),
      Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun k : Fin 0 => k.elim0)
        (fun _ : Fin 1 => P) ∧
      T.IsotopicB T₀ ∧ T₀.IsotopicB (Skein.StatedTangle.ofParam hP τ) ∧
      (∀ t, t = 0 ∨ t = 1 → (P (t, 0)).1 = (a i (t, 0)).1) ∧
      ∀ p ∈ Skein.bandRect, (P p).1 ∈ range f := by
  set x : ℝ → F := fun t => (a i (t, 0)).1 with hx
  set h₀ := (a i (0, 0)).2
  set h₁ := (a i (1, 0)).2
  have hxs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1) := contMDiff_fst.comp_contMDiffOn
    ((h.1.1.2.1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)))).contMDiffOn fun t ht => ⟨ht, by simp⟩)
  have hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) := fun t ht =>
    (Skein.TangleStack.mem_boundary_prod_real_iff (p := a i (t, 0))).symm.trans
      (h.1.1.2.2.2.2.1 i (t, 0) ⟨ht, by simp⟩)
  obtain ⟨A, hfam, hA0, hAend, hAD, -, hA1⟩ := exists_germFamily_sweep Φ hf hfD hxs hxb
    (fun t ht => h.2.2.2.1 (.inr i) t ht) (fun t ht => hxD (mem_image_of_mem x ht)) hx0 hx1 hh
  obtain ⟨w₀, hw₀, hstraight⟩ := exists_straightened (L := L) h i hinj hx
  obtain ⟨ε₁, hε₁, hparam⟩ := hfam.exists_pos_forall_isTangleParam_thinBand
  -- the last member stays over the half-plane
  set K : Set (F × ℝ) := (range f ×ˢ univ)ᶜ with hK
  have hfam1 := hfam.comp (τ := fun _ => (1 : ℝ)) contDiff_const fun _ _ => by simp
  obtain ⟨ε₂, hε₂, hdisj⟩ := hfam1.exists_pos_forall_disjoint_thinBand (K := K)
    (hf.1.isOpen_range.prod isOpen_univ).isClosed_compl fun u _ k t ht => by
      rcases k with k | j
      · exact k.elim0
      · rw [hK, notMem_compl_iff]
        exact ⟨hA1 t ht, mem_univ _⟩
  obtain ⟨w, hw, hww, hwε₁, hwε₂⟩ : ∃ w > 0, w ≤ w₀ ∧ w ≤ ε₁ ∧ w ≤ ε₂ :=
    ⟨min w₀ (min ε₁ ε₂), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set P : ℝ → ℝ × ℝ → F × ℝ := fun u p => A u (p.1, w * p.2) with hP
  have hthin : ∀ u, Skein.thinBand w (fun _ : Fin 1 => A u) = fun _ : Fin 1 => P u := fun u => by
    funext j p
    exact Skein.thinBand_apply w _ j p.1 p.2
  obtain ⟨hends, hP0, hiso⟩ := hstraight w hw hww (P 0) (fun p hp => hA0 p.1 hp.1 (w * p.2)) τ T hT
  have hsingle : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun k : Fin 0 => k.elim0) fun _ : Fin 1 => P u := fun u hu => by
    have := hparam u hu w hw hwε₁
    rwa [hthin, Subsingleton.elim (Skein.thinBand w fun k : Fin 0 => k.elim0)
      (fun k : Fin 0 => k.elim0)] at this
  have hPu : ∀ u ∈ Icc (0 : ℝ) 1,
      Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c (update a i (P u)) := fun u hu => by
    have havoid : ∀ p ∈ Skein.bandRect, (P u p).1 ∉ otherShadows c a i := fun p hp => by
      rcases hAD u p.1 hp.1 (w * p.2) with e | e
      · show (A u (p.1, w * p.2)).1 ∉ _
        rw [e]
        exact hxO p.1 hp.1
      · exact hDW e
    refine isTangleParam_update h.1 (hsingle u hu)
      (fun p hp => (ne_of_fst_notMem_otherShadows h (havoid p hp)).1)
      (fun j hj p hp => (ne_of_fst_notMem_otherShadows h (havoid p hp)).2 j hj) fun t ht s hs => ?_
    obtain ⟨s', hs', e⟩ := hends t ht s hs
    refine ⟨s', hs', ?_⟩
    rw [← e]
    show A u (t, w * s) = A 0 (t, w * s)
    rw [hAend u t _ ht, hAend 0 t _ ht]
  refine ⟨P 1, _, hPu 1 (by simp), hsingle 1 (by simp), hiso,
    ⟨n, m, fun _ => c, fun u => update a i (P u), τ, ⟨fun k => ?_, fun j => ?_⟩, hPu, rfl, rfl⟩,
    fun t ht => ?_, fun p hp => ?_⟩
  · exact (h.1.1.1.1 k).comp (contMDiff_iff_contDiff.2 contDiff_snd)
  · rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]
      exact (hfam.contMDiffOn 0).comp (contMDiff_iff_contDiff.2 (by fun_prop :
        ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, w * q.2.2))).contMDiffOn
        fun q hq => ⟨trivial, hq.2.1, trivial⟩
    · simp only [update_of_ne hj]
      exact (h.1.1.2.1 j).comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn
        fun q hq => hq.2
  · show (A 1 (t, w * 0)).1 = _
    rw [hAend 1 t _ ht]
  · have hmem : P 1 p ∈ Skein.bandSystemSet (Skein.thinBand w fun k : Fin 0 => k.elim0)
        (Skein.thinBand w fun _ : Fin 1 => A 1) :=
      .inr (mem_iUnion.2 ⟨0, p, hp, congrFun (congrFun (hthin 1) 0) p⟩)
    have := Set.disjoint_left.1 (hdisj 1 (by simp) w hw hwε₂) hmem
    rw [hK, notMem_compl_iff] at this
    exact this.1

variable [SecondCountableTopology F]

/-- **A returning component with states plus kills the class**, on edges that are lines. -/
theorem mk_eq_zero_of_returningArc {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
    (r : Rˣ) {T : Skein.StatedSurfaceTangle (𝓡∂ 2) F}
    (hline : ∀ p ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary F → ∃ β : ℝ → F, IsEmbedding β ∧
      (∀ s, β s ∈ (𝓡∂ 2).boundary F) ∧
      range β = connectedComponentIn ((𝓡∂ 2).boundary F) p.1)
    (hplus : T.1.2 (-1) = ∅) (hT : T.IsInDiagramPosition)
    {γ : unitInterval → F} (hγ : IsEmbedding γ) (h0 : γ 0 ∈ (𝓡∂ 2).boundary F)
    (h1 : γ 1 ∈ (𝓡∂ 2).boundary F)
    (hcomp : range γ = connectedComponentIn (Prod.fst '' T.1.1) (γ 0))
    (htriv : Skein.IsTrivialArcOf (𝓡∂ 2) (Prod.fst '' T.1.1) γ) :
    Skein.StatedSkein.mk o R r T = 0 := by
  classical
  obtain ⟨n, m, c, a, τ, h, hT1⟩ := hT
  obtain ⟨i, ψ, hinj, hψ, hψi, hψW, hψb, hψx⟩ :=
    exists_halfDisc_of_isTrivialArcOf hline h hT1 hγ h0 h1 hcomp htriv
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.pos; omega⟩
  have hτ : τ = fun _ _ => 1 := by
    funext j b
    refine (Int.units_eq_one_or (τ j b)).resolve_right fun e => ?_
    have he : T.1.2 (-1) = Skein.bandEnds a τ (-1) := congrFun (congrArg Prod.snd hT1) _
    rw [hplus] at he
    cases b
    · have hm : a j (0, 0) ∈ Skein.bandEnds a τ (-1) := ⟨j, 0, by simp, .inl ⟨e, rfl⟩⟩
      rw [← he] at hm
      exact hm
    · have hm : a j (1, 0) ∈ Skein.bandEnds a τ (-1) := ⟨j, 0, by simp, .inr ⟨e, rfl⟩⟩
      rw [← he] at hm
      exact hm
  subst hτ
  set x : ℝ → F := fun t => (a i (t, 0)).1 with hx
  have hxb : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ((a j (t, 0)).1 ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) :=
    fun j t ht => (Skein.TangleStack.mem_boundary_prod_real_iff (p := a j (t, 0))).symm.trans
      (h.1.1.2.2.2.2.1 j (t, 0) ⟨ht, by simp⟩)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  set O := otherShadows c a i
  have hxO : ∀ t ∈ Icc (0 : ℝ) 1, x t ∉ O := fun t ht hz => by
    obtain ⟨κ, hκ, t', ht', e⟩ := mem_iUnion₂.1 hz
    exact hκ (hinj κ t' ht' t ht e).1
  -- an open set with compact closure around the half-disc, away from the other shadows
  have : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace 2
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) F
  obtain ⟨W, hW, hWsub, hWcl, -⟩ := exists_open_between_and_isCompact_closure
    (Skein.TwoPunctures.isCompact_standardHalfDisc.image hψ) (isClosed_otherShadows h i).isOpen_compl
    hψW.image_subset
  set C₀ := closure W
  have hC₀ : ∀ z ∈ C₀, z ∉ O := fun z hz => hWcl hz
  obtain ⟨D, f, ⟨Φ⟩, hDW, hxD, hf, hfW, hx0, hx1, hfD⟩ := exists_plane_halfPlane o hW (x := x)
    (continuous_fst.comp_continuousOn
      ((h.1.1.2.1 i).continuousOn.comp (by fun_prop) fun t ht => ⟨ht, by simp⟩))
    (hxb i) hψ hψi (fun p hp => hWsub (mem_image_of_mem ψ hp)) hψb hψx
  have hfC : range f ⊆ C₀ := hfW.trans subset_closure
  -- the two ends of the arc on one edge
  set K₀ := connectedComponentIn ((𝓡∂ 2).boundary F) (f (halfPlanePt 0 0))
  have hfline : ∀ z ∈ range f, z ∈ (𝓡∂ 2).boundary F →
      connectedComponentIn ((𝓡∂ 2).boundary F) z = K₀ := by
    intro z hz hzb
    obtain ⟨s, rfl⟩ := exists_bpt_eq hf hzb hz
    rw [Skein.eq_halfPlanePt_zero (Skein.HalfPlaneBoundary.bpt_val_zero s)
      (Skein.HalfPlaneBoundary.bpt_val_one s)]
    exact connectedComponentIn_halfPlanePt hf s 0
  have hK0 := hfline _ hx0 ((hxb i 0 h01.1).2 (.inl rfl))
  have hK1 := hfline _ hx1 ((hxb i 1 h01.2).2 (.inr rfl))
  have hh : (a i (0, 0)).2 ≠ (a i (1, 0)).2 := fun e => by
    have := eq_of_end_mem h.1 (j := i) (j' := i) (t := 0) (t' := 1) (.inl rfl) (.inr rfl)
      (s := 0) (s' := 0) (by simp) (by simp) (hK0.trans hK1.symm) e
    exact zero_ne_one (hinj (.inr i) 0 h01.1 1 h01.2 (congrArg Prod.fst this)).2
  obtain ⟨P, T₀, hP, -, hiso, hiso', hPt, hPf⟩ := exists_isotopicB_intoHalfPlane (o := o) h hinj Φ
    (hDW.trans (subset_closure.trans hWcl)) hxD hf hfD hx0 hx1 hxO hh T _ hT1
  rw [Skein.StatedSkein.mk_eq_of_isotopic hiso, Skein.StatedSkein.mk_eq_of_isotopic hiso']
  set a' := update a i P with ha'
  -- the end points are distinct
  have hend : ∀ q : Fin (k + 1) × Bool,
      (a' q.1 (Skein.endParam q.2, 0)).1 = (a q.1 (Skein.endParam q.2, 0)).1 := by
    rintro ⟨j, b⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [ha', update_self]
      exact hPt _ (by cases b <;> simp [Skein.endParam])
    · rw [ha', update_of_ne hj]
  have hdist : ∀ q q' : Fin (k + 1) × Bool, (a' q.1 (Skein.endParam q.2, 0)).1 =
      (a' q'.1 (Skein.endParam q'.2, 0)).1 → q = q' := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ e
    rw [hend, hend] at e
    by_contra hne
    have hb : ∀ b, Skein.endParam b ∈ Skein.coreDomain n (k + 1) (.inr j) := fun b => by
      cases b <;> simp [Skein.endParam, Skein.coreDomain]
    refine (h.2.2.2.2.2 (.inr j) (.inr j') _ (hb b) _ (hb b') (fun e' => hne ?_) e).1
      ((hxb j _ (hb b)).2 (by cases b <;> simp [Skein.endParam]))
    obtain ⟨ej, et⟩ := Prod.mk.inj e'
    obtain rfl := Sum.inr.inj ej
    have eb : b = b' := by cases b <;> cases b' <;> first | rfl | (simp [Skein.endParam] at et)
    rw [eb]
  have hrest : ∀ p ∈ Skein.bandSystemSet c a',
      p ∈ a' i '' Skein.bandRect ∨ p.1 ∉ C₀ := by
    intro p hp
    rw [(bandSystemSet_succAbove c a' i fun _ _ => ()).1] at hp
    refine hp.imp_right fun hp => fun hpC => hC₀ _ hpC (fst_mem_otherShadows h ?_)
    simpa [ha', update_of_ne (Fin.succAbove_ne i _)] using hp
  -- a chart through all the ends on the edge
  have hx0b : x 0 ∈ (𝓡∂ 2).boundary F := (hxb i 0 h01.1).2 (.inl rfl)
  obtain ⟨ξ, hξ, -, hξr⟩ := exists_openEdgeChart o isOpen_univ hx0b (mem_univ _)
    (A := {z | z ∈ K₀ ∧ ∃ q : Fin (k + 1) × Bool, (a' q.1 (Skein.endParam q.2, 0)).1 = z})
    ((finite_range fun q : Fin (k + 1) × Bool => (a' q.1 (Skein.endParam q.2, 0)).1).subset
      fun z hz => hz.2) (K := K₀) isPreconnected_connectedComponentIn
    (fun z hz => ⟨mem_univ _, connectedComponentIn_subset _ _ hz⟩)
    (show x 0 ∈ K₀ by rw [← hK0]; exact mem_connectedComponentIn hx0b) (fun z hz => hz.1)
  have hξ0 : connectedComponentIn ((𝓡∂ 2).boundary F) (ξ (halfPlanePt 0 0)) = K₀ := by
    obtain ⟨s, hs⟩ := exists_bpt_eq hξ hx0b (hξr (mem_insert _ _))
    rw [← hK0, show x 0 = _ from hs.symm, Skein.eq_halfPlanePt_zero
      (Skein.HalfPlaneBoundary.bpt_val_zero s) (Skein.HalfPlaneBoundary.bpt_val_one s)]
    exact connectedComponentIn_halfPlanePt hξ 0 s
  obtain ⟨c₂, a₂, h₂, ρ, E, Y, H, hρ, hprep, hiso₂⟩ := exists_isPrepared hξ hP i
    hf.1.isOpen_range isClosed_closure
    (fun p hp => by rw [ha', update_self]; exact hPf p hp) hrest hdist
    (fun b => by
      rw [hend (i, b), hξ0]
      cases b
      exacts [hK0, hK1])
    (fun q hq => by
      refine hξr (mem_insert_of_mem _ ⟨?_, q, rfl⟩)
      rw [← hξ0, ← hq]
      exact mem_connectedComponentIn (Skein.TangleStack.mem_boundary_prod_real_iff.1
        ((hP.1.2.2.2.2.1 q.1 _ (by cases q.2 <;> simp [Skein.endParam, Skein.bandRect])).2
          (by cases q.2 <;> simp [Skein.endParam]))))
  rw [Skein.StatedSkein.mk_eq_of_isotopic (hiso₂ _)]
  exact mk_eq_zero_of_isPrepared r hf hξ hfC hξ0.symm hρ h₂ hprep

end Export

end
