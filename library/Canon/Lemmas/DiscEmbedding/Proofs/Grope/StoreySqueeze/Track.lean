/-
Points of a manifold are pushed along paths, in a prescribed class of tracks.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Subpath

/-!
# Pushing points along paths

An isotopy with support in an open set `W` is a homotopy of `W`, so each point has a track there.
A point of `W` is pushed along any path of `W`, fixed finitely many others, until it is as near
as wished to the end of the path, and so that the track followed by a short path is homotopic to
the given path. Applied to finitely many points in turn this moves the vertices of a graph in
prescribed classes of tracks.

## Main results

* `DiscEmbedding.exists_homotopy_of_isotopy`: the homotopy of an isotopy.
* `DiscEmbedding.exists_isotopy_track`: one point is pushed along a path.
* `DiscEmbedding.exists_isotopy_tracks`: finitely many points are pushed along paths.
-/

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {W U : Set M}

/-- An isotopy inside `U ⊆ W` is a homotopy of `W` which keeps `U` inside `U` and fixes all other
points. -/
theorem exists_homotopy_of_isotopy {h : M → M} (hh : Canon.IsIsotopicToIdIn 𝓘(ℝ, E) U h)
    (hUW : U ⊆ W) : ∃ (g : C(↥W, ↥W)) (Hm : (ContinuousMap.id ↥W).Homotopy g),
      (∀ z, (g z : M) = h z) ∧ (∀ t, ∀ z : ↥W, (z : M) ∈ U → (Hm (t, z) : M) ∈ U) ∧
        ∀ t, ∀ z : ↥W, (z : M) ∉ U → Hm (t, z) = z := by
  obtain ⟨Φ, hΦ, -, h0, rfl, K, -, hKU, hfix⟩ := hh
  have hmem : ∀ {S : Set M}, U ⊆ S → ∀ t, ∀ z ∈ S, Φ t z ∈ S := fun {S} hS t z hz => by
    by_contra hn
    have e : Φ t z = z := (Φ t).injective (hfix t _ fun h => hn (hS (hKU h)))
    exact hn (by rwa [e])
  let g : C(↥W, ↥W) := ⟨fun z => ⟨Φ 1 z, hmem hUW 1 z z.2⟩,
    ((Φ 1).continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨g,
    { toFun := fun p => ⟨Φ (p.1 : ℝ) p.2, hmem hUW _ _ p.2.2⟩
      continuous_toFun := (hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext (h0 z)
      map_one_left := fun z => rfl }, fun z => rfl, fun t z hz => hmem subset_rfl _ _ hz,
    fun t z hz => Subtype.ext (hfix _ _ fun h => hz (hKU h))⟩

/-- The track under two homotopies one after another. -/
theorem evalAt_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g k : C(X, Y)}
    (F : f.Homotopy g) (G : g.Homotopy k) (x : X) :
    (F.trans G).evalAt x = (F.evalAt x).trans (G.evalAt x) := by
  ext t
  simp [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]

section Classes

variable {X : Type*} [TopologicalSpace X] {a b c d e : X}

/-- A track and a short path, continued by a second track. -/
private theorem homotopic_of_step {T : Path a b} {T₂ : Path b d} {T' : Path a d} {β : Path b c}
    {β' : Path d e} {S : Path a c} {Q : Path c e} {R : Path a e} (hT' : T' = T.trans T₂)
    (h₁ : (T.trans β).Homotopic S) (h₂ : (T₂.trans β').Homotopic (β.trans Q))
    (h₃ : (S.trans Q).Homotopic R) : (T'.trans β').Homotopic R := by
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ h₃ ⊢
  simp only [hT', Path.Homotopic.Quotient.mk_trans] at h₁ h₂ h₃ ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, h₂, ← Path.Homotopic.Quotient.trans_assoc, h₁, h₃]

/-- A second track along the rest of a path completes the first to the path. -/
private theorem homotopic_of_step_back {T : Path a b} {T₂ : Path b d} {T' : Path a d}
    {β : Path d e} {P : Path a e} (hT' : T' = T.trans T₂)
    (h : (T₂.trans β).Homotopic (T.symm.trans P)) : (T'.trans β).Homotopic P := by
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [hT', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, h, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- A second track which stands still changes nothing. -/
private theorem homotopic_of_step_rest {T : Path a b} {T₂ : Path b d} {T' : Path a d}
    {β : Path b e} {P : Path a e} (hd : d = b) (hT' : T' = T.trans T₂) (hT₂ : ∀ t, T₂ t = b)
    (h : (T.trans β).Homotopic P) : (T'.trans (β.cast hd rfl)).Homotopic P := by
  subst hd
  rw [show T₂ = Path.refl _ from Path.ext (funext hT₂)] at hT'
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [hT', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, Path.cast_rfl_rfl]
    at h ⊢
  exact h

end Classes

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
/-- A point of an open set has an infinite path-connected neighbourhood in it, in which any two
paths with the same ends are homotopic. -/
theorem exists_nhds_homotopic [Nontrivial E] (hU : IsOpen U) (hUW : U ⊆ W) {x : M} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPathConnected V ∧ V.Infinite ∧
      ∀ (a b : ↥W) (p q : Path a b), (∀ t, (p t : M) ∈ V) → (∀ t, (q t : M) ∈ V) →
        p.Homotopic q := by
  set φ := extChartAt 𝓘(ℝ, E) x
  have hs : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    (hs.isOpen_inter_preimage (isOpen_extChartAt_target x) hU) (φ x)
    ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩
  set B := ball (φ x) r
  have hBt : B ⊆ φ.target := fun y hy => (hsub hy).1
  have hBne : B.Nonempty := ⟨φ x, mem_ball_self hr⟩
  refine ⟨φ.source ∩ φ ⁻¹' B, isOpen_extChartAt_preimage' x isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self hr⟩, fun y hy => ?_, ?_, ?_, fun a b p q hp hq => ?_⟩
  · simpa [φ.left_inv hy.1] using (hsub hy.2).2
  · rw [← φ.symm_image_eq_source_inter_preimage hBt]
    exact ((convex_ball _ _).isPathConnected hBne).image' (hs.mono hBt)
  · rw [← φ.symm_image_eq_source_inter_preimage hBt]
    exact (infinite_of_mem_nhds (φ x) (ball_mem_nhds _ hr)).image (φ.symm.injOn.mono hBt)
  · let L : I × I → E := fun z =>
      (1 - (z.1 : ℝ)) • φ (p z.2 : M) + (z.1 : ℝ) • φ (q z.2 : M)
    have hL : ∀ z, L z ∈ B := fun z => convex_ball _ _ (hp z.2).2 (hq z.2).2
      (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)
    have hpc : ∀ r : Path a b, (∀ t, (r t : M) ∈ φ.source ∩ φ ⁻¹' B) →
        Continuous fun t => φ (r t : M) := fun r hr =>
      (continuousOn_extChartAt x).comp_continuous (continuous_subtype_val.comp r.continuous)
        fun t => (hr t).1
    have ht : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hLc : Continuous L := ((continuous_const.sub ht).smul ((hpc p hp).comp continuous_snd)).add
      (ht.smul ((hpc q hq).comp continuous_snd))
    refine ⟨{ toFun := fun z => ⟨φ.symm (L z), hUW (hsub (hL z)).2⟩
              continuous_toFun := (hs.comp_continuous hLc fun z => hBt (hL z)).subtype_mk _
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_
              prop' := fun t s hs' => ?_ }⟩
    · exact Subtype.ext (by simp [L, φ.left_inv (hp t).1])
    · exact Subtype.ext (by simp [L, φ.left_inv (hq t).1])
    · refine Subtype.ext ?_
      have he : q s = p s := by rcases hs' with rfl | rfl <;> simp
      simp [L, he, ← add_smul, φ.left_inv (hp s).1]

variable [T2Space M] [SigmaCompactSpace M]

/-- In a connected open set a point is moved to every other one by an isotopy inside it. -/
theorem exists_isotopy_apply_eq (hU : IsOpen U) (hUc : IsPreconnected U) {a b : M} (ha : a ∈ U)
    (hb : b ∈ U) : ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) U h ∧ h a = b := by
  refine hUc.induction₂' (fun x y => ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) U h ∧ h x = y)
    (fun x hx => ?_) (fun x y z _ _ _ ⟨g, hg, hxy⟩ ⟨g', hg', hyz⟩ =>
      ⟨g' ∘ g, hg'.comp hg, by simp [hxy, hyz]⟩) ha hb
  set φ := extChartAt 𝓘(ℝ, E) x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU) (φ x)
    ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩
  have hN : IsOpen (φ.source ∩ φ ⁻¹' ball (φ x) r) := isOpen_extChartAt_preimage' x isOpen_ball
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hN.mem_nhds ⟨mem_extChartAt_source x, mem_ball_self hr⟩)] with y hy
  let F : ℝ × EuclideanSpace ℝ (Fin 0) → M := fun p => φ.symm (φ x + p.1 • (φ y - φ x))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, φ x + t • (φ y - φ x) ∈ ball (φ x) r := fun t ht =>
    (convex_ball _ _).add_smul_sub_mem (mem_ball_self hr) hy.2 ht
  have hF : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) 𝓘(ℝ, E) ∞ F
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm x).comp
      (((by fun_prop : ContDiff ℝ ∞ fun t : ℝ => φ x + t • (φ y - φ x)).contMDiff).comp
        contMDiff_fst).contMDiffOn fun p hp => (hsub (hseg _ hp.1)).1
  obtain ⟨h, hh, hmove⟩ := HandleCalculus.Isotopy.exists_isIsotopicToIdIn_of_family
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) isOpen_univ hF isCompact_univ subset_rfl
    (fun t _ => (injective_of_subsingleton _).injOn) (fun t _ z _ => by
      have : Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) z) :=
        inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
      exact injective_of_subsingleton _) hU fun t ht z _ => (hsub (hseg t ht)).2
  have hxy : h x = y := by
    simpa [F, φ.left_inv (mem_extChartAt_source x), φ.left_inv hy.1] using hmove 0 trivial
  obtain ⟨h', hh', hl, -⟩ := hh.exists_inverse
  exact ⟨⟨h, hh, hxy⟩, h', hh', hxy ▸ hl x⟩

/-- **One point along a path.**  A point of `W` is pushed near the end of a path of `W` by an
isotopy inside `W` fixing a finite set, the track and a short path being homotopic to the path. -/
theorem exists_isotopy_track (hdim : 1 < finrank ℝ E) (hW : IsOpen W) {F : Set M} (hF : F.Finite)
    {x y : ↥W} (P : Path x y) (hxF : (x : M) ∉ F) {O : Set ↥W} (hO : O ∈ 𝓝 y) :
    ∃ (h : M → M) (g : C(↥W, ↥W)) (Hm : (ContinuousMap.id ↥W).Homotopy g) (β : Path (g x) y),
      Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ (∀ z, (g z : M) = h z) ∧
      (∀ z : ↥W, (z : M) ∈ F → ∀ t, Hm (t, z) = z) ∧ range β ⊆ O ∧
      ((Hm.evalAt x).trans β).Homotopic P := by
  have : Nontrivial E := finrank_pos_iff.1 (zero_lt_one.trans hdim)
  let Q : I → Prop := fun t => ∀ O ∈ 𝓝 (P t),
    ∃ (h : M → M) (g : C(↥W, ↥W)) (Hm : (ContinuousMap.id ↥W).Homotopy g)
      (β : Path (g x) (P t)),
      Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ (∀ z, (g z : M) = h z) ∧
      (∀ z : ↥W, (z : M) ∈ F → ∀ t, Hm (t, z) = z) ∧ range β ⊆ O ∧
      ((Hm.evalAt x).trans β).Homotopic ((P.subpath 0 t).cast P.source.symm rfl)
  have h0 : Q 0 := fun O hO => by
    refine ⟨id, ContinuousMap.id _, .refl _, (Path.refl x).cast rfl P.source, .id, fun _ => rfl,
      fun _ _ _ => rfl, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      show x ∈ O
      simpa [P.source] using mem_of_mem_nhds hO
    · show ((Path.refl x).trans ((Path.refl x).cast rfl P.source)).Homotopic _
      have e : (P.subpath 0 0).cast P.source.symm rfl = (Path.refl x).cast rfl P.source := by
        ext t; simp
      exact ⟨(Path.Homotopy.reflTrans _).cast rfl e.symm⟩
  have hstep : ∀ c : I, ∃ J ∈ 𝓝 c, ∀ s ∈ J, ∀ t ∈ J, Q s → Q t := by
    intro c
    obtain ⟨V, hV, hcV, hVW, hVc, -, hVh⟩ :=
      exists_nhds_homotopic (E := E) hW subset_rfl (P c).2
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1
      (hV.preimage (continuous_subtype_val.comp P.continuous)) c hcV
    refine ⟨ball c ε, ball_mem_nhds c hε, fun s hs t ht hQ O hO => ?_⟩
    have hseg : ∀ u ∈ uIcc s t, (P u : M) ∈ V := fun u hu => hεV (by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs ht ⊢
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        constructor <;> linarith [Subtype.coe_le_coe.2 h1, Subtype.coe_le_coe.2 h2])
    obtain ⟨O₀, hO₀O, hO₀, htO₀⟩ := mem_nhds_iff.1 hO
    obtain ⟨V', -, htV', hV'sub, hV'c, hV'inf, -⟩ := exists_nhds_homotopic (E := E)
      ((hW.isOpenMap_subtype_val O₀ hO₀).inter hV) (inter_subset_right.trans hVW)
      (show (P t : M) ∈ Subtype.val '' O₀ ∩ V from
        ⟨mem_image_of_mem _ htO₀, hseg t right_mem_uIcc⟩)
    obtain ⟨h, g, Hm, β, hh, hgh, hfix, hβ, hT⟩ := hQ (Subtype.val ⁻¹' V)
      ((hV.preimage continuous_subtype_val).mem_nhds (hseg s left_mem_uIcc))
    have hgV : (g x : M) ∈ V := hβ ⟨0, β.source⟩
    have hgF : (g x : M) ∉ F := fun hmem => by
      have e : g (g x) = g x := (Hm.apply_one _).symm.trans (hfix _ hmem 1)
      have e' : h (g x) = h x := by rw [← hgh, ← hgh, e]
      exact hxF (hh.bijective.1 e' ▸ hmem)
    obtain ⟨b, hbV', hbF⟩ := hV'inf.sdiff hF |>.nonempty
    obtain ⟨h₂, hh₂, h₂b⟩ := exists_isotopy_apply_eq (E := E) (hV.sdiff hF.isClosed)
      (Manifold.isPreconnected_diff_finite (one_lt_rank_of_one_lt_finrank hdim) hV
        hVc.isConnected.isPreconnected (fun z _ =>
          (BoundarylessManifold.isInteriorPoint : 𝓘(ℝ, E).IsInteriorPoint z)) hF)
      ⟨hgV, hgF⟩ ⟨(hV'sub hbV').2, hbF⟩
    obtain ⟨g₂, Hm₂, hgh₂, hin, hout⟩ :=
      exists_homotopy_of_isotopy hh₂ (sdiff_subset.trans hVW)
    have hg₂ : (g₂ (g x) : M) = b := (hgh₂ _).trans h₂b
    obtain ⟨γ, hγ⟩ := hV'c.joinedIn _ (hg₂.symm ▸ hbV') _ htV'
    let β' : Path (g₂ (g x)) (P t) :=
      { toFun := fun u => ⟨γ u, hVW (hV'sub (hγ u)).2⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    let G := Hm₂.compContinuousMap g
    refine ⟨h₂ ∘ h, g₂.comp g, Hm.trans G, β', (hh₂.mono (sdiff_subset.trans hVW)).comp hh,
      fun z => ?_, fun z hz u => ?_, ?_, ?_⟩
    · simp only [ContinuousMap.comp_apply, Function.comp_apply, hgh₂, hgh]
    · have hz₂ : ∀ v, Hm₂ (v, z) = z := fun v => hout v z fun h => h.2 hz
      have hgz : g z = z := (Hm.apply_one z).symm.trans (hfix z hz 1)
      refine (ContinuousMap.Homotopy.trans_apply Hm G (u, z)).trans ?_
      split_ifs with hu
      · exact hfix z hz _
      · show Hm₂ (_, g z) = z
        rw [hgz, hz₂]
    · rintro _ ⟨u, rfl⟩
      obtain ⟨w, hw, hwe⟩ := (hV'sub (hγ u)).1
      have e : β' u = w := Subtype.ext hwe.symm
      exact hO₀O (e ▸ hw)
    · have hVp : ((G.evalAt x).trans β').Homotopic (β.trans (P.subpath s t)) := by
        refine hVh _ _ _ _ (fun u => ?_) fun u => ?_
        · have hu : ((G.evalAt x).trans β') u ∈ range ((G.evalAt x).trans β') := mem_range_self u
          rw [Path.trans_range] at hu
          rcases hu with ⟨v, hv⟩ | ⟨v, hv⟩
          · exact hv ▸ (hin v (g x) ⟨hgV, hgF⟩).1
          · exact hv ▸ (hV'sub (hγ v)).2
        · have hu : (β.trans (P.subpath s t)) u ∈ range (β.trans (P.subpath s t)) := mem_range_self u
          rw [Path.trans_range] at hu
          rcases hu with hu | hu
          · exact hβ hu
          · rw [Path.range_subpath] at hu
            obtain ⟨v, hv, hvu⟩ := hu
            exact hvu ▸ hseg v hv
      refine homotopic_of_step (evalAt_trans Hm G x) hT hVp ?_
      have e : ((P.subpath 0 s).cast P.source.symm rfl).trans (P.subpath s t) =
          ((P.subpath 0 s).trans (P.subpath s t)).cast P.source.symm rfl := by
        ext u; simp [Path.trans_apply]
      exact ⟨((Path.Homotopy.subpathTransSubpath P 0 s t).pathCast P.source.symm rfl).cast e.symm
        rfl⟩
  have h1 : Q 1 := by
    have key := isPreconnected_univ.induction₂ (fun s t : I => Q s ↔ Q t) (fun c _ => ?_)
      (fun a b c _ _ _ h h' => h.trans h') (fun a b _ _ h => h.symm) (mem_univ (0 : I))
      (mem_univ (1 : I))
    · exact key.1 h0
    · obtain ⟨J, hJ, hJQ⟩ := hstep c
      filter_upwards [mem_nhdsWithin_of_mem_nhds hJ] with d hd
      exact ⟨hJQ c (mem_of_mem_nhds hJ) d hd, hJQ d hd c (mem_of_mem_nhds hJ)⟩
  obtain ⟨h, g, Hm, β, hh, hgh, hfix, hβ, hT⟩ := h1 O (by rwa [P.target])
  refine ⟨h, g, Hm, β.cast rfl P.target.symm, hh, hgh, hfix, by simpa using hβ, ?_⟩
  obtain ⟨G⟩ := hT
  refine ⟨(G.pathCast rfl P.target.symm).cast ?_ ?_⟩
  · exact Path.ext (funext fun _ => rfl)
  · refine Path.ext (funext fun u => ?_)
    show P.subpath 0 1 u = P u
    simp

/-- **Finitely many points along paths.**  Finitely many points of `W` are pushed by one isotopy
inside `W` near the ends of given paths, each track and a short path being homotopic to the
path. -/
theorem exists_isotopy_tracks (hdim : 1 < finrank ℝ E) (hW : IsOpen W) {ι : Type*} [Finite ι]
    {x y : ι → ↥W} (hx : Injective x) (P : ∀ i, Path (x i) (y i)) {O : ι → Set ↥W}
    (hO : ∀ i, O i ∈ 𝓝 (y i)) :
    ∃ (h : M → M) (g : C(↥W, ↥W)) (Hm : (ContinuousMap.id ↥W).Homotopy g),
      Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ (∀ z, (g z : M) = h z) ∧
      ∀ i, ∃ β : Path (g (x i)) (y i), range β ⊆ O i ∧
        ((Hm.evalAt (x i)).trans β).Homotopic (P i) := by
  classical
  cases nonempty_fintype ι
  suffices H : ∀ s : Finset ι, ∃ (h : M → M) (g : C(↥W, ↥W))
      (Hm : (ContinuousMap.id ↥W).Homotopy g),
      Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ (∀ z, (g z : M) = h z) ∧
      ∀ i ∈ s, ∃ β : Path (g (x i)) (y i), range β ⊆ O i ∧
        ((Hm.evalAt (x i)).trans β).Homotopic (P i) by
    obtain ⟨h, g, Hm, hh, hgh, hs⟩ := H Finset.univ
    exact ⟨h, g, Hm, hh, hgh, fun i => hs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id, ContinuousMap.id _, .refl _, .id, fun _ => rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, g, Hm, hh, hgh, hs⟩ := ih
    set F : Set M := (fun i => (g (x i) : M)) '' (s : Set ι)
    have hgF : (g (x a) : M) ∉ F := by
      rintro ⟨v, hv, he⟩
      have : v = a := hx (Subtype.ext (hh.bijective.1 (by simpa [hgh] using he)))
      exact ha (this ▸ hv)
    obtain ⟨h₂, g₂, Hm₂, β, hh₂, hgh₂, hfix, hβ, hT⟩ := exists_isotopy_track hdim hW
      (s.finite_toSet.image _) ((Hm.evalAt (x a)).symm.trans (P a)) hgF (hO a)
    let G := Hm₂.compContinuousMap g
    refine ⟨h₂ ∘ h, g₂.comp g, Hm.trans G, hh₂.comp hh, fun z => ?_, fun v hv => ?_⟩
    · simp only [ContinuousMap.comp_apply, Function.comp_apply, hgh₂, hgh]
    rcases Finset.mem_insert.1 hv with rfl | hv
    · refine ⟨β, hβ, ?_⟩
      exact homotopic_of_step_back (evalAt_trans Hm G (x v)) hT
    · obtain ⟨β', hβ', hT'⟩ := hs v hv
      have hfixv : ∀ t, Hm₂ (t, g (x v)) = g (x v) := hfix _ ⟨v, hv, rfl⟩
      have hgv : (g₂.comp g) (x v) = g (x v) := (Hm₂.apply_one _).symm.trans (hfixv 1)
      exact ⟨β'.cast hgv rfl, by simpa using hβ',
        homotopic_of_step_rest hgv (evalAt_trans Hm G (x v)) (fun t => hfixv t) hT'⟩

end DiscEmbedding
