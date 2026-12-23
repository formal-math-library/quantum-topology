/-
Isotopies of homeomorphisms of decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.DiscSubdivision
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CutIsotopy
import Canon.Lemmas.DefectTQFT.Bord.Proofs.LineIsotopy
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SurfaceApproximation
import Canon.Lemmas.DefectTQFT.Bord.SphereWalls
import Canon.Lemmas.DefectTQFT.Bord.StrataLabels
import Canon.Lemmas.DefectTQFT.Bord.SurfaceComplex

/-!
# Homeomorphisms of decorated spheres become piecewise linear

The walls of a decorated sphere are finitely many points and a graph.  A homeomorphism of decorated
spheres is made piecewise linear by isotopies that keep the labels: first along the walls, then in
the regions they bound.  Round the isolated points of the walls, where the homeomorphism is
piecewise linear from the start, the isotopies rest.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLAt_of_labelAt`: labelled closed surfaces.
* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLAt_sphere`: decorated spheres.
-/

open Set Topology Filter DecompositionSpace
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q X Y : StratifiedComplex L c}

/-- The frontier condition is invariant under homeomorphisms that keep the labels. -/
theorem Frontier.of_homeomorph (hQ : Q.Frontier) (e : P.Space ≃ₜ Q.Space)
    (he : ∀ x, Q.labelAt (e x) = P.labelAt x) : P.Frontier := by
  intro s t x y hs hts ht
  obtain ⟨a, rfl⟩ := exists_support_eq (P := P) (s := t) (by rw [mem_faces, ht]; rfl)
  obtain ⟨u, hu, hux⟩ := mem_closure_labelAt_iff.1 (map_mem_closure e.continuous
    (mem_closure_labelAt_iff.2 ⟨s, hts, hs⟩) fun z hz => (he z).trans hz)
  exact hQ hux hu ((he a).trans ht)

/-- The walls are closed. -/
theorem Frontier.mem_wallFaces (hP : P.Frontier) {s t : Finset ℕ} (hs : s ∈ P.wallFaces)
    (hts : t ⊆ s) (ht : t.Nonempty) : t ∈ P.wallFaces := by
  refine ⟨P.isSome_of_subset hs.1 hts ht, fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs.1
  rcases hP hz hts hy with h | h
  · exact hs.2 y (hz.trans (congrArg some h.symm))
  · exact absurd z.1.is_le (by simpa [Fin.lt_def] using h)

/-- Near a point of a simplex there are other points in its interior. -/
theorem frequently_ne_support_eq {x : P.Space} {t : Finset ℕ} (ht : t ∈ P.faces)
    (hxt : P.support x.1 ⊆ t) (h2 : 2 ≤ t.card) : ∃ᶠ z in 𝓝[≠] x, P.support z.1 = t := by
  obtain ⟨b, hb, hbx⟩ : ∃ b : P.Space, P.support x.1 ∪ P.support b.1 = t ∧ b ≠ x := by
    by_cases hx : P.support x.1 = t
    · obtain ⟨v, hv⟩ := nonempty_of_mem_faces ht
      obtain ⟨b, hb⟩ := exists_support_eq (P.isSome_of_subset ht (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v))
      refine ⟨b, by rw [hx, hb, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hv)], ?_⟩
      rintro rfl
      rw [← hx, hb] at h2
      simp at h2
    · obtain ⟨b, hb⟩ := exists_support_eq ht
      exact ⟨b, by rw [hb, Finset.union_eq_right.2 hxt], fun e => hx (e ▸ hb)⟩
  obtain ⟨γ, hγ⟩ := exists_segment ht hxt (Finset.subset_union_right.trans_eq hb)
  have hγ0 : γ 0 = x := Subtype.ext (by simp [hγ])
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have hev : ∀ᶠ τ : I in 𝓝[>] 0, 0 < (τ : ℝ) ∧ (τ : ℝ) < 1 :=
    mem_of_superset (Ioo_mem_nhdsGT (zero_lt_one : (0 : I) < 1)) fun _ hτ => hτ
  have hne {τ : I} (h0 : 0 < (τ : ℝ)) : γ τ ≠ x := fun e => hbx (Subtype.ext (by
    have := congrArg Subtype.val e
    rw [hγ, sub_smul, one_smul, sub_add, sub_eq_self, ← smul_sub, smul_eq_zero, sub_eq_zero] at this
    exact (this.resolve_left h0.ne').symm))
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun τ hτ => hne hτ.1⟩ :
    Tendsto γ (𝓝[>] 0) (𝓝[≠] x)).frequently (hev.mono fun τ hτ => ?_).frequently
  · exact hγ0 ▸ (γ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  · rw [support_segment hτ.1 hτ.2 (hγ τ), hb]

/-- A homeomorphism of labelled closed surfaces that is piecewise linear at the isolated points of
the walls becomes piecewise linear by an isotopy that keeps the labels and rests near these points.
-/
theorem exists_isotopy_isPLAt_of_labelAt (hn : n ≤ c + 2) (hX : X.Frontier) (hY : Y.Frontier)
    (hM : ∀ x : X.Space, ∃ e : OpenPartialHomeomorph X.Space (EuclideanSpace ℝ (Fin 2)),
      x ∈ e.source)
    (φ : X.Space ≃ₜ Y.Space) (hφ : ∀ x, Y.labelAt (φ x) = X.labelAt x) {V : Set Y.Space}
    (hV : ∀ y ∈ V, Y.support y.1 ∈ Y.wallFaces ∧
      ∀ t ∈ Y.wallFaces, Y.support y.1 ⊆ t → t.card ≤ 1)
    (hV' : ∀ y ∉ V, Y.support y.1 ∈ Y.wallFaces →
      ∃ t ∈ Y.wallFaces, Y.support y.1 ⊆ t ∧ 2 ≤ t.card)
    (hPL : ∀ x, φ x ∈ V → IsPLAt φ x) :
    ∃ H : SupportedIsotopy Y.Space univ, (∀ t y, Y.labelAt (H.slice t y) = Y.labelAt y) ∧
      (∀ y ∈ V, ∀ᶠ z in 𝓝 y, ∀ t, H.slice t z = z) ∧
      ∀ x, IsPLAt (fun x => H.slice 1 (φ x)) x := by
  classical
  have hwX (x : X.Space) : X.support x.1 ∈ X.wallFaces ↔ ∀ y, X.labelAt x ≠ some ⟨Fin.last n, y⟩ :=
    and_iff_right x.2.2.2.1
  have hwY (x : Y.Space) : Y.support x.1 ∈ Y.wallFaces ↔ ∀ y, Y.labelAt x ≠ some ⟨Fin.last n, y⟩ :=
    and_iff_right x.2.2.2.1
  -- first along the walls
  obtain ⟨H₁, hH₁, hPL₁⟩ := exists_isotopy_isPLOn_lines φ (B := Y.wallFaces)
    (fun s hs => ⟨hs.1, card_le_two_of_mem_wallFaces hn hs⟩)
    (fun s hs t hts ht => hY.mem_wallFaces hs hts ht) fun x hx => card_le_two_of_mem_wallFaces hn
      ((hwX x).2 fun y => hφ x ▸ (hwY _).1 hx y)
  have hrest (y) (hy : y ∈ V) : ∃ v, y.1 = Pi.single v 1 ∧ ∀ᶠ z in 𝓝 y, ∀ t, H₁.slice t z = z := by
    obtain ⟨hyW, hy1⟩ := hV y hy
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (le_antisymm (hy1 _ hyW subset_rfl)
      (nonempty_of_mem_faces hyW.1).card_pos)
    have hyv := eq_single_of_support_eq y.2 hv
    have hc : ContinuousAt (fun z : Y.Space => z.1 v) y :=
      ((continuous_apply v).comp continuous_subtype_val).continuousAt
    have hc1 : 1 / 2 < y.1 v := by
      rw [hyv, Pi.single_eq_same]
      norm_num
    refine ⟨v, hyv, (hc.eventually_const_lt hc1).mono
      fun z hz t => H₁.slice_of_notMem t ?_⟩
    rintro ⟨a, b, hab, hB, h, ha, hb⟩
    have hva : v ∉ ({a, b} : Finset ℕ) := fun h => by
      have := hy1 _ hB (hv ▸ Finset.singleton_subset_iff.2 h)
      rw [Finset.card_pair hab] at this
      omega
    have hsub {w : ℕ} (hw : z.1 w ≠ 0) : w ∈ Y.vertexFinset := not_not.1 fun h => hw (z.2.2.1 w h)
    have := (Finset.sum_le_sum_of_subset_of_nonneg (f := z.1) (s := insert v {a, b})
      (t := Y.vertexFinset) ?_ fun w _ _ => z.2.1 w).trans_eq z.2.2.2.2
    · rw [Finset.sum_insert hva, Finset.sum_pair hab] at this
      linarith
    · rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hsub (by linarith : 0 < z.1 v).ne', hsub ha, hsub hb⟩
  let φ₁ := φ.trans (H₁.slice 1)
  have hφ₁ (x : X.Space) : Y.labelAt (φ₁ x) = X.labelAt x :=
    (congrArg Y.label (hH₁ 1 (φ x))).trans (hφ x)
  have hφV {x : X.Space} (hx : φ x ∈ V) : φ₁ =ᶠ[𝓝 x] φ :=
    (φ.continuous.continuousAt.eventually (hrest _ hx).choose_spec.2).mono fun z hz => hz 1
  -- then in small discs round the isolated points
  have hM₀ := TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart hM
  obtain ⟨X', Y', C, C', A, A', hC, hC', hCP, hCP', hA, hA', hAs, hAs', hAA', hAP, hAV, hAe⟩ :=
    exists_disc_subdivision (X := X) (Y := Y) (fun s hs => by
      obtain ⟨t, ht, hst⟩ := (isSurface_triangles (hM₀.of_homeomorph φ)).2 s hs
      obtain ⟨ht, h3⟩ := mem_triangles.1 ht
      exact ⟨t, ht, hst, by omega⟩) φ₁ (V := φ ⁻¹' V)
      (fun x hx => (hrest _ hx).imp fun v hv =>
        (congrArg Subtype.val (hφV hx).self_of_nhds).trans hv.1)
      fun x hx => (hPL x hx).congr_of_eventuallyEq ((hφV hx).fun_comp Subtype.val)
  have hX' := hX.of_homeomorph C hC
  have hY' := hY.of_homeomorph C' hC'
  let g := (C.trans φ₁).trans C'.symm
  have hg (x : X'.Space) : Y'.labelAt (g x) = X'.labelAt x := by
    rw [← hC', ← hC, ← hφ₁]
    exact congrArg Y.labelAt (C'.apply_symm_apply _)
  have hgw (x : X'.Space) : Y'.support (g x).1 ∈ Y'.wallFaces ↔ X'.support x.1 ∈ X'.wallFaces := by
    refine (and_iff_right (g x).2.2.2.1).trans (.trans ?_ (and_iff_right x.2.2.2.1).symm)
    exact forall_congr' fun y => not_congr (iff_of_eq (congrArg (· = _) (hg x)))
  have hup {P : StratifiedComplex L c} (hP : P.Frontier) {B : Set (Finset ℕ)}
      (hB : ∀ s ∈ B, ∀ t ⊆ s, t.Nonempty → t ∈ B) : ∀ s ∈ P.faces \ (P.wallFaces ∪ B),
      ∀ t ∈ P.faces, s ⊆ t → t ∈ P.faces \ (P.wallFaces ∪ B) := fun s hs t ht hst =>
    have hne := nonempty_of_mem_faces hs.1
    ⟨ht, fun h => hs.2 (h.imp (hP.mem_wallFaces · hst hne) (hB t · s hst hne))⟩
  have hRe : ∀ s ∈ Y'.faces, s ∉ Y'.faces \ (Y'.wallFaces ∪ A') →
      ∃ t ∈ Y'.faces, t ∉ Y'.faces \ (Y'.wallFaces ∪ A') ∧ s ⊆ t ∧ 2 ≤ t.card := by
    intro s hs hsR
    by_cases hsA : s ∈ A'
    · obtain ⟨t, ht, hst, h2⟩ := hAe s hsA
      exact ⟨t, hA' ht, fun h => h.2 (.inr ht), hst, h2⟩
    obtain ⟨p, rfl⟩ := exists_support_eq hs
    have hpw : Y'.support p.1 ∈ Y'.wallFaces := by
      by_contra h
      exact hsR ⟨hs, fun h' => h'.elim h hsA⟩
    have hpY : Y.support (C' p).1 ∈ Y.wallFaces :=
      (hwY _).2 fun y hy => hpw.2 y ((hC' p).symm.trans hy)
    have hpV : C' p ∉ V := fun h => by
      have h' : φ (φ.symm (C' p)) ∈ V := by rwa [φ.apply_symm_apply]
      have := (hAV _ h').self_of_nhds
      rw [(hφV h').self_of_nhds, φ.apply_symm_apply, C'.symm_apply_apply] at this
      exact hsA this
    obtain ⟨t, ht, hpt, h2⟩ := hV' _ hpV hpY
    have htend : Tendsto C'.symm (𝓝[≠] (C' p)) (𝓝[≠] p) := tendsto_nhdsWithin_iff.2
      ⟨(C'.symm.continuous.tendsto' _ _ (C'.symm_apply_apply p)).mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin fun z hz e => hz (C'.symm_apply_eq.1 e)⟩
    obtain ⟨w, hwt, hwp, hwne⟩ := ((frequently_ne_support_eq ht.1 hpt h2).and_eventually
      (htend.eventually (((eventually_support_subset p).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin))).exists
    refine ⟨_, (C'.symm w).2.2.2.1, fun h => h.2 (.inl ⟨(C'.symm w).2.2.2.1, fun y hy => ?_⟩), hwp,
      ?_⟩
    · refine ht.2 y ?_
      rw [← hwt]
      exact (congrArg Y.labelAt (C'.apply_symm_apply w)).symm.trans ((hC' _).trans hy)
    · by_contra! h
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h)
        (nonempty_of_mem_faces (C'.symm w).2.2.2.1).card_pos)
      refine hwne (Subtype.ext ((eq_single_of_support_eq (C'.symm w).2 hv).trans
        (eq_single_of_support_eq p.2 ?_).symm))
      exact (nonempty_of_mem_faces p.2.2.2.1).subset_singleton_iff.1 (hwp.trans hv.subset)
  have hPLg : IsPLOn g {x | X'.support x.1 ∉ X'.faces \ (X'.wallFaces ∪ A)} := by
    rintro ⟨x, hx⟩
    by_cases hxA : X'.support x.1 ∈ A
    · obtain ⟨u, hu, D, hD⟩ : IsPLAt g x := PL.IsAffineSelectionAt.comp (f' := C.trans φ₁)
        (isPLAt_symm hCP' _) (PL.IsAffineSelectionAt.comp (f' := C) (g := Subtype.val ∘ φ₁)
          (hAP x hxA) (hCP x) C.continuous.continuousAt) (C.trans φ₁).continuous.continuousAt
      exact ⟨_, preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hu), D,
        fun y hy => hD y.1 hy⟩
    obtain ⟨B, hB⟩ := exists_global_selection (fun x => (C x).1) hCP
    obtain ⟨B', hB'⟩ := exists_global_selection (fun y => (C'.symm y).1) (isPLAt_symm hCP')
    have hCw {z : X'.Space} (hz : X'.support z.1 ∉ X'.faces \ (X'.wallFaces ∪ A))
        (hzA : X'.support z.1 ∉ A) : Y.support (φ (C z)).1 ∈ Y.wallFaces := by
      have hzw : X'.support z.1 ∈ X'.wallFaces := by
        by_contra h
        exact hz ⟨z.2.2.2.1, fun h' => h'.elim h hzA⟩
      exact (hwY _).2 fun y hy => hzw.2 y ((hC z).symm.trans ((hφ _).symm.trans hy))
    obtain ⟨u, hu, D, hD⟩ := hPL₁ ⟨C x, hCw hx hxA⟩
    obtain ⟨v, hv, hvu⟩ := mem_nhds_subtype _ _ _ |>.1 hu
    refine ⟨_, preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds (inter_mem
      (C.continuous.continuousAt hv) ((isClosed_support_mem hAs).isOpen_compl.mem_nhds hxA))),
      (B' ×ˢ (D ×ˢ B)).image fun p => p.1.comp (p.2.1.comp p.2.2), fun z hz => ?_⟩
    obtain ⟨β, hβ, e⟩ := hB z.1
    obtain ⟨δ, hδ, e'⟩ := hD ⟨C z.1, hCw z.2 hz.2⟩ (hvu hz.1)
    obtain ⟨β', hβ', e''⟩ := hB' (φ₁ (C z.1))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hβ' (Finset.mk_mem_product hδ hβ)),
      e''.trans (congrArg β' (e'.trans (congrArg δ e)))⟩
  -- and in the regions outside the discs
  obtain ⟨H₂, hH₂⟩ := exists_isotopy_isPLAt_of_isPLOn (P := X') (Q := Y')
    (fun x => (hM (C x)).imp' C.transOpenPartialHomeomorph fun e he => he) sdiff_subset
    (hup hX' hAs) sdiff_subset (hup hY' hAs') hRe g (fun x =>
      and_congr (iff_of_true (g x).2.2.2.1 x.2.2.2.1) (not_congr (or_congr (hgw x) (hAA' x)))) hPLg
  have hO : IsOpen {y : Y'.Space | Y'.support y.1 ∈ Y'.faces \ (Y'.wallFaces ∪ A')} :=
    isOpen_iff_eventually.2 fun x hx => (eventually_support_subset x).mono fun z hz =>
      hup hY' hAs' _ hx _ z.2.2.2.1 hz
  have hlab (t : I) (w : Y'.Space) : Y'.labelAt (H₂.slice t w) = Y'.labelAt w := by
    by_cases hw : Y'.support w.1 ∈ Y'.faces \ (Y'.wallFaces ∪ A')
    · refine hY'.labelAt_eq_of_isPreconnected (i := n) (isPreconnected_range (f := fun t =>
        H₂.slice t w) (H₂.track.continuous.comp (Continuous.prodMk_left w)).snd) ?_
        (mem_range_self t) ⟨0, H₂.slice_zero w⟩
      rintro _ ⟨t, rfl⟩
      by_contra hn
      have hwt : H₂.slice t w ∉ {y : Y'.Space | Y'.support y.1 ∈ Y'.faces \ (Y'.wallFaces ∪ A')} :=
        fun h => h.2 (.inl ⟨h.1, fun y hy => hn ⟨_, hy, rfl⟩⟩)
      have e := (H₂.slice t).injective (H₂.slice_of_notMem t hwt)
      exact hwt (by rwa [e])
    · rw [H₂.slice_of_notMem t hw]
  obtain ⟨H₃, hH₃, -⟩ := SupportedIsotopy.exists_glue (ι := Unit) (e := fun _ => C') (P := univ)
    (fun _ => C'.continuous) (fun _ => C'.injective) (fun _ _ h => absurd rfl h)
    (fun _ => C'.isOpenMap _ hO) (fun _ => H₂) fun _ => subset_univ _
  have hH₃ (t : I) (y : Y.Space) : H₃.slice t y = C' (H₂.slice t (C'.symm y)) := by
    rw [← hH₃ (), C'.apply_symm_apply]
  let H : SupportedIsotopy Y.Space univ :=
    ⟨H₁.track, H₁.fst_track, H₁.track_zero, fun _ _ h => absurd trivial h⟩
  have hH (t : I) (y : Y.Space) : (H.trans H₃).slice t y =
      C' (H₂.slice t (C'.symm (H₁.slice t y))) := (H.trans_slice H₃ t y).trans (hH₃ t _)
  refine ⟨H.trans H₃, fun t y => ?_, fun y hy => ?_, fun x => ?_⟩
  · rw [hH, hC', hlab, ← hC', C'.apply_symm_apply]
    exact congrArg Y.label (hH₁ t y)
  · have hy' : φ (φ.symm y) ∈ V := by rwa [φ.apply_symm_apply]
    have := hAV _ hy'
    rw [(hφV hy').self_of_nhds, φ.apply_symm_apply] at this
    filter_upwards [this, (hrest y hy).choose_spec.2] with z hz hz₁ t
    rw [hH, hz₁, H₂.slice_of_notMem t fun h => h.2 (.inr hz), C'.apply_symm_apply]
  · have e : (fun x => (H.trans H₃).slice 1 (φ x)) = fun x => C' (H₂.slice 1 (g (C.symm x))) :=
      funext fun x => (hH 1 (φ x)).trans (by simp [g, φ₁])
    rw [e]
    exact PL.IsAffineSelectionAt.comp (f' := fun x => H₂.slice 1 (g (C.symm x))) (hCP' _)
      (PL.IsAffineSelectionAt.comp (f' := C.symm) (g := fun z => (H₂.slice 1 (g z)).1) (hH₂ _)
        (isPLAt_symm hCP x) C.symm.continuous.continuousAt)
      (((H₂.slice 1).continuous.comp (g.continuous.comp C.symm.continuous)).continuousAt)

/-- Homeomorphisms that keep the labels keep the points of lines without walls. -/
theorem IsBareAt.of_homeomorph {L : Fin 4 → Type u} {c : ℕ} {P Q : StratifiedComplex L c}
    (e : P.Space ≃ₜ Q.Space) (he : ∀ x, Q.labelAt (e x) = P.labelAt x) {x : P.Space}
    (h : Q.IsBareAt (e x)) : P.IsBareAt x := by
  obtain ⟨y, hy, hy1, h⟩ := h
  refine ⟨y, (he x).symm.trans hy, hy1, fun t z hxt hz => ?_⟩
  obtain ⟨u, hu, huz⟩ := mem_closure_labelAt_iff.1 (map_mem_closure e.continuous
    (mem_closure_labelAt_iff.2 ⟨t, hxt, hz⟩) fun w hw => (he w).trans hw)
  exact h u z hu huz

/-- **Homeomorphisms of decorated spheres become piecewise linear by isotopies.**  A homeomorphism
that keeps the labels and is piecewise linear at the isolated points of the walls becomes piecewise
linear by an isotopy that keeps the labels and rests near these points. -/
theorem exists_isotopy_isPLAt_sphere {D : DefectData.{u} 3} {X Y : StratifiedComplex D.Label 1}
    (hX : IsDefectSphere D.adjacency (i := 0) X) (hY : IsDefectSphere D.adjacency (i := 0) Y)
    (φ : X.Space ≃ₜ Y.Space) (hφ : ∀ x, Y.labelAt (φ x) = X.labelAt x)
    (hPL : ∀ x, X.IsBareAt x → IsPLAt φ x) :
    ∃ H : SupportedIsotopy Y.Space univ, (∀ t y, Y.labelAt (H.slice t y) = Y.labelAt y) ∧
      (∀ x, X.IsBareAt x → ∀ᶠ y in 𝓝 (φ x), ∀ t, H.slice t y = y) ∧
      ∀ x, IsPLAt (fun x => H.slice 1 (φ x)) x := by
  have hφ' (y : Y.Space) : X.labelAt (φ.symm y) = Y.labelAt y := by
    rw [← hφ, φ.apply_symm_apply]
  have hV (y : Y.Space) (hy : Y.IsBareAt y) : Y.support y.1 ∈ Y.wallFaces ∧
      ∀ t ∈ Y.wallFaces, Y.support y.1 ⊆ t → t.card ≤ 1 := by
    obtain ⟨z, hz, hz1, h⟩ := hy
    refine ⟨⟨y.2.2.2.1, fun w hw => ?_⟩, fun t ht hyt => ?_⟩
    · rw [labelAt, hw, Option.some_inj] at hz
      rw [← hz] at hz1
      exact absurd hz1 (by simp)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ht.1
      have h1 := Y.card_le hw
      have h2 := h t w hyt hw
      have h3 : (w.1 : ℕ) ≠ 3 := fun h3 => by
        obtain ⟨i, l⟩ := w
        obtain rfl : i = Fin.last 3 := Fin.ext h3
        exact ht.2 l hw
      have := w.1.isLt
      omega
  have hV' (y : Y.Space) (hy : ¬ Y.IsBareAt y) (hyw : Y.support y.1 ∈ Y.wallFaces) :
      ∃ t ∈ Y.wallFaces, Y.support y.1 ⊆ t ∧ 2 ≤ t.card := by
    obtain ⟨t, ht, hyt, h2, hl⟩ := hY.exists_wall_edge hyw.1 hyw.2 fun x hx hb => hy (by
      rwa [IsBareAt, labelAt, hx] at hb)
    exact ⟨t, ⟨ht, hl⟩, hyt, h2⟩
  obtain ⟨H, hH, hrest, hHPL⟩ := exists_isotopy_isPLAt_of_labelAt (V := {y | Y.IsBareAt y}) le_rfl
    (frontier_of_isModelledAt D.exists_isDefectSphere X hX.1)
    (frontier_of_isModelledAt D.exists_isDefectSphere Y hY.1) hX.exists_plane_chart φ hφ hV hV'
    fun x hx => hPL x (.of_homeomorph φ hφ hx)
  exact ⟨H, hH, fun x hx => hrest _ (.of_homeomorph φ.symm hφ' (by rwa [φ.symm_apply_apply])), hHPL⟩

end DefectTQFT.StratifiedComplex
