/-
An embedded arc component of a diagram crosses nothing.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Straighten

/-!
# Embedded arc components of diagrams

Two branches of a diagram that cross transversally inside an embedded arc would both cover a
neighbourhood of their crossing point in the arc, and so meet at infinitely many points.

## Main statement

* `Export.eq_of_coreShadow_eq_of_range_eq`: the component under an embedded arc component of the
  shadows has no crossing, with itself or with another component.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The shadow of a closed component has period one. -/
theorem coreShadow_inl_fract (h : Skein.IsDiagramPosition I X c a) (k : Fin n) (s : ℝ) :
    Skein.coreShadow c a (.inl k) (Int.fract s) = Skein.coreShadow c a (.inl k) s := by
  have hp : Periodic (fun s => (c k (s, 0)).1) 1 := fun s =>
    congrArg Prod.fst (h.1.1.1.2.1 k s 0)
  show (c k (Int.fract s, 0)).1 = (c k (s, 0)).1
  rw [Int.fract]
  simpa using hp.sub_int_mul_eq (x := s) ⌊s⌋

/-- A component of a diagram whose shadow lies in an embedded arc component crosses nothing. -/
theorem eq_of_coreShadow_eq_of_range_eq (h : Skein.IsDiagramPosition I X c a) {D : Set S}
    (hD : ∀ κ, ∀ t ∈ Skein.coreDomain n m κ, Skein.coreShadow c a κ t ∈ D) {γ : unitInterval → S}
    (hγ : IsEmbedding γ) (hcomp : range γ = connectedComponentIn D (γ 0)) {i : Fin m} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hi : Skein.coreShadow c a (.inr i) t₀ = γ 0)
    {κ : Fin n ⊕ Fin m} {t t' : ℝ} (ht : t ∈ Skein.coreDomain n m κ) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : Skein.coreShadow c a κ t = Skein.coreShadow c a (.inr i) t') :
    κ = .inr i ∧ t = t' := by
  by_contra hne
  have hne' : (κ, t) ≠ ((.inr i, t') : (Fin n ⊕ Fin m) × ℝ) := fun e => hne (Prod.mk.inj e)
  set sh := Skein.coreShadow c a with hsh
  -- the parameters over double points are finite
  set Z := {z : S | ∃ κ κ', ∃ t ∈ Skein.coreDomain n m κ, ∃ t' ∈ Skein.coreDomain n m κ',
    (κ, t) ≠ (κ', t') ∧ sh κ t = z ∧ sh κ' t' = z}
  set P := {q : (Fin n ⊕ Fin m) × ℝ | q.2 ∈ Skein.coreDomain n m q.1 ∧ sh q.1 q.2 ∈ Z}
  have hP : P.Finite := by
    refine (h.2.2.2.2.1.biUnion fun z hz => ?_ : (⋃ z ∈ Z, {q : (Fin n ⊕ Fin m) × ℝ |
      q.2 ∈ Skein.coreDomain n m q.1 ∧ sh q.1 q.2 = z}).Finite).subset fun q hq =>
      mem_iUnion₂.2 ⟨_, hq.2, hq.1, rfl⟩
    obtain ⟨a₁, a₂, s₁, hs₁, s₂, hs₂, hne₁, e₁, e₂⟩ := hz
    refine ((finite_singleton (a₂, s₂)).insert (a₁, s₁)).subset fun q hq => ?_
    exact (h.2.2.2.2.2 a₁ a₂ s₁ hs₁ s₂ hs₂ hne₁ (e₁.trans e₂.symm)).2.2 q.1 q.2 hq.1
      (hq.2.trans e₁.symm)
  have hz : sh κ t ∈ Z := ⟨κ, .inr i, t, ht, t', ht', hne', rfl, he.symm⟩
  have hzb := (h.2.2.2.2.2 κ (.inr i) t ht t' ht' hne' he).1
  -- both branches lie in the arc, each near its parameter an injective path through the point
  have harcc : ∀ j, ContinuousOn (sh (.inr j)) (Icc (0 : ℝ) 1) := fun j =>
    continuous_fst.comp_continuousOn ((h.1.1.2.1 j).continuousOn.comp (by fun_prop)
      fun t ht => ⟨ht, by simp⟩)
  have hann : ∀ k, Continuous (sh (.inl k)) := fun k =>
    continuous_fst.comp ((h.1.1.1.1 k).continuous.comp (by fun_prop))
  have hx : (sh (.inr i)) '' Icc 0 1 ⊆ range γ := hcomp ▸
    (isPreconnected_Icc.image _ (harcc i)).subset_connectedComponentIn ⟨t₀, ht₀, hi⟩
      (image_subset_iff.2 fun s hs => hD _ s hs)
  have hcompz : connectedComponentIn D (sh κ t) = range γ := by
    rw [hcomp] at hx ⊢
    exact (connectedComponentIn_eq (hx ⟨t', ht', he.symm⟩)).symm
  set Φ := hγ.toHomeomorph
  have key : ∀ (κ' : Fin n ⊕ Fin m) (s₀ : ℝ), s₀ ∈ Skein.coreDomain n m κ' →
      sh κ' s₀ = sh κ t → ∀ ε₀ > (0 : ℝ), ∃ (ε : ℝ) (f : ℝ → ℝ), 0 < ε ∧ ε ≤ ε₀ ∧
        ContinuousOn f (Icc (s₀ - ε) (s₀ + ε)) ∧ InjOn f (Icc (s₀ - ε) (s₀ + ε)) ∧
        (∀ s ∈ Icc (s₀ - ε) (s₀ + ε), s ≠ s₀ → ∃ w : unitInterval, (w : ℝ) = f s ∧
          γ w ∉ Z ∧ ∃ q ∈ Skein.coreDomain n m κ', sh κ' q = γ w ∧
            ∀ j, κ' = .inr j → q = s) ∧
        ∃ w : unitInterval, (w : ℝ) = f s₀ ∧ γ w = sh κ t := by
    intro κ' s₀ hs₀ e₀ ε₀ hε₀
    obtain ⟨ρ, hρ, J, hJd, hJ⟩ : ∃ ρ > 0, ∃ J : ℝ → (Fin n ⊕ Fin m) × ℝ,
        ContinuousOn (fun s => sh (J s).1 (J s).2) (Icc (s₀ - ρ) (s₀ + ρ)) ∧
        (∀ s ∈ Icc (s₀ - ρ) (s₀ + ρ), (J s).2 ∈ Skein.coreDomain n m (J s).1) ∧
        J s₀ = (κ', s₀) ∧ InjOn J (Icc (s₀ - ρ) (s₀ + ρ)) ∧ (∀ s, (J s).1 = κ') ∧
        ∀ s j, κ' = .inr j → (J s).2 = s := by
      rcases κ' with k | j
      · refine ⟨1 / 4, by norm_num, fun s => (.inl k, Int.fract s), ?_,
          fun s _ => ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
          Prod.ext rfl (Int.fract_eq_self.2 hs₀), fun s hs s' hs' e => ?_, fun _ => rfl,
          fun _ _ e => absurd e (by simp)⟩
        · exact (hann k).continuousOn.congr fun s _ => coreShadow_inl_fract h k s
        · obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (congrArg Prod.snd e)
          have : |(z : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
          have : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
          subst this
          simp at hz
          linarith
      · have hin : s₀ ∈ Ioo (0 : ℝ) 1 := by
          have hb : sh (.inr j) s₀ ∉ I.boundary S := e₀ ▸ hzb
          have := (Skein.TangleStack.mem_boundary_prod_real_iff (p := a j (s₀, 0))).symm.trans
            (h.1.1.2.2.2.2.1 j (s₀, 0) ⟨hs₀, by simp⟩)
          refine ⟨hs₀.1.lt_of_ne fun e => hb (this.2 (.inl e.symm)),
            hs₀.2.lt_of_ne fun e => hb (this.2 (.inr e))⟩
        have hsub : Icc (s₀ - min s₀ (1 - s₀)) (s₀ + min s₀ (1 - s₀)) ⊆ Icc 0 1 :=
          Icc_subset_Icc (by linarith [min_le_left s₀ (1 - s₀)])
            (by linarith [min_le_right s₀ (1 - s₀)])
        exact ⟨min s₀ (1 - s₀), lt_min hin.1 (by linarith [hin.2]), fun s => (.inr j, s),
          (harcc j).mono hsub, fun s hs => hsub hs, rfl, fun s _ s' _ e => congrArg Prod.snd e, fun _ => rfl, fun _ _ _ => rfl⟩
    obtain ⟨hJd', hJ0, hJi, hJ1, hJ2⟩ := hJ
    -- leave out the other double parameters
    have hfin : {s | s ∈ Icc (s₀ - ρ) (s₀ + ρ) ∧ J s ∈ P}.Finite :=
      Set.Finite.of_finite_image (hP.subset (image_subset_iff.2 fun s hs => hs.2))
        (hJi.mono fun s hs => hs.1)
    obtain ⟨δ, hδ, hδP⟩ : ∃ δ > 0, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), s ≠ s₀ →
        ¬ (s ∈ Icc (s₀ - ρ) (s₀ + ρ) ∧ J s ∈ P) := by
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hfin.sdiff (t := {s₀})).isClosed.isOpen_compl s₀
        (by simp)
      refine ⟨δ / 2, by positivity, fun s hs hne hsP => hb ?_ ⟨hsP, hne⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    set ε := min ε₀ (min ρ δ)
    have hε : 0 < ε := lt_min hε₀ (lt_min hρ hδ)
    have hsub : Icc (s₀ - ε) (s₀ + ε) ⊆ Icc (s₀ - ρ) (s₀ + ρ) :=
      Icc_subset_Icc (by linarith [min_le_left ρ δ, min_le_right ε₀ (min ρ δ)])
        (by linarith [min_le_left ρ δ, min_le_right ε₀ (min ρ δ)])
    set y := fun s => sh (J s).1 (J s).2
    have hy0 : y s₀ = sh κ t := by simp only [y, hJ0, e₀]
    have hmem : ∀ s ∈ Icc (s₀ - ε) (s₀ + ε), y s ∈ range γ := fun s hs => hcompz ▸
      (isPreconnected_Icc.image y (hJd.mono hsub)).subset_connectedComponentIn
        ⟨s₀, ⟨by linarith, by linarith⟩, hy0⟩
        (image_subset_iff.2 fun u hu => hD _ _ (hJd' u (hsub hu))) ⟨s, hs, rfl⟩
    obtain ⟨f, hf₀⟩ : ∃ f : ℝ → ℝ, ∀ s (hs : y s ∈ range γ), f s = Φ.symm ⟨y s, hs⟩ := by
      classical
      exact ⟨fun s => if hs : y s ∈ range γ then (Φ.symm ⟨y s, hs⟩ : ℝ) else 0,
        fun s hs => dif_pos hs⟩
    have hf : ∀ s (hs : y s ∈ range γ), ∃ w : unitInterval, (w : ℝ) = f s ∧ γ w = y s :=
      fun s hs => ⟨Φ.symm ⟨y s, hs⟩, (hf₀ s hs).symm,
        congrArg Subtype.val (Φ.apply_symm_apply ⟨y s, hs⟩)⟩
    have hout : ∀ s ∈ Icc (s₀ - ε) (s₀ + ε), s ≠ s₀ → y s ∉ Z := fun s hs hne hzs =>
      hδP s (Icc_subset_Icc (by linarith [min_le_right ρ δ, min_le_right ε₀ (min ρ δ)])
        (by linarith [min_le_right ρ δ, min_le_right ε₀ (min ρ δ)]) hs)
        hne ⟨hsub hs, hJd' s (hsub hs), hzs⟩
    refine ⟨ε, f, hε, min_le_left _ _, ?_, ?_, fun s hs hne => ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hr : (Icc (s₀ - ε) (s₀ + ε)).domRestrict f =
          fun s => (Φ.symm ⟨y s.1, hmem s.1 s.2⟩ : ℝ) := funext fun s => hf₀ _ _
      rw [hr]
      exact continuous_subtype_val.comp (Φ.symm.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.1 (hJd.mono hsub)).subtype_mk _))
    · intro s hs s' hs' e
      obtain ⟨w, hw, hwy⟩ := hf s (hmem s hs)
      obtain ⟨w', hw', hwy'⟩ := hf s' (hmem s' hs')
      have hyy : y s = y s' := by rw [← hwy, ← hwy', Subtype.ext (hw.trans (e.trans hw'.symm))]
      by_contra hne
      have hZ : y s ∈ Z := ⟨(J s).1, (J s').1, (J s).2, hJd' s (hsub hs), (J s').2,
        hJd' s' (hsub hs'), fun e => hne (hJi (hsub hs) (hsub hs') e), rfl, hyy.symm⟩
      rcases eq_or_ne s s₀ with rfl | hs0
      · exact hout s' hs' (Ne.symm hne) (hyy ▸ hZ)
      · exact hout s hs hs0 hZ
    · obtain ⟨w, hw, hwy⟩ := hf s (hmem s hs)
      refine ⟨w, hw, hwy ▸ hout s hs hne, (J s).2, hJ1 s ▸ hJd' s (hsub hs), ?_, hJ2 s⟩
      rw [hwy, ← hJ1 s]
    · obtain ⟨w, hw, hwy⟩ := hf s₀ (hmem s₀ ⟨by linarith, by linarith⟩)
      exact ⟨w, hw, hwy.trans hy0⟩
  obtain ⟨ε₀, hε₀, hsep⟩ : ∃ ε₀ > (0 : ℝ), κ = .inr i → 2 * ε₀ < |t - t'| := by
    by_cases hk : κ = .inr i
    · have := abs_pos.2 (sub_ne_zero.2 fun e => hne ⟨hk, e⟩)
      exact ⟨|t - t'| / 4, by linarith, fun _ => by linarith⟩
    · exact ⟨1, one_pos, fun e => absurd e hk⟩
  obtain ⟨ε₁, f, hε₁, hε₁', hfc, hfi, hfo, u, hfu, hu⟩ := key κ t ht rfl ε₀ hε₀
  obtain ⟨ε₂, g, hε₂, hε₂', hgc, hgi, hgo, v, hgv, hv⟩ := key (.inr i) t' ht' he.symm ε₀ hε₀
  obtain rfl : u = v := hγ.injective (hu.trans hv.symm)
  -- the images of both sides of a branch cover a neighbourhood of the point in the line
  have cover : ∀ (f : ℝ → ℝ) (s₀ ε : ℝ), 0 < ε → ContinuousOn f (Icc (s₀ - ε) (s₀ + ε)) →
      InjOn f (Icc (s₀ - ε) (s₀ + ε)) →
      ∃ η > 0, Icc (f s₀ - η) (f s₀ + η) ⊆ f '' Icc (s₀ - ε) (s₀ + ε) := by
    intro f s₀ ε hε hc hi
    have hl : s₀ - ε ∈ Icc (s₀ - ε) (s₀ + ε) := ⟨le_rfl, by linarith⟩
    have hr : s₀ + ε ∈ Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith, le_rfl⟩
    have hm : s₀ ∈ Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
    rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hi with hs | hs
    · have h1 := hs hl hm (by linarith)
      have h2 := hs hm hr (by linarith)
      exact ⟨min (f s₀ - f (s₀ - ε)) (f (s₀ + ε) - f s₀), lt_min (by linarith) (by linarith),
        (Icc_subset_Icc (by linarith [min_le_left (f s₀ - f (s₀ - ε)) (f (s₀ + ε) - f s₀)])
          (by linarith [min_le_right (f s₀ - f (s₀ - ε)) (f (s₀ + ε) - f s₀)])).trans
          (intermediate_value_Icc (by linarith) hc)⟩
    · have h1 := hs hl hm (by linarith)
      have h2 := hs hm hr (by linarith)
      exact ⟨min (f (s₀ - ε) - f s₀) (f s₀ - f (s₀ + ε)), lt_min (by linarith) (by linarith),
        (Icc_subset_Icc (by linarith [min_le_right (f (s₀ - ε) - f s₀) (f s₀ - f (s₀ + ε))])
          (by linarith [min_le_left (f (s₀ - ε) - f s₀) (f s₀ - f (s₀ + ε))])).trans
          (intermediate_value_Icc' (by linarith) hc)⟩
  obtain ⟨η, hη, hηf⟩ := cover f t ε₁ hε₁ hfc hfi
  obtain ⟨η', hη', hηg⟩ := cover g t' ε₂ hε₂ hgc hgi
  have hpos : 0 < min η η' := lt_min hη hη'
  obtain ⟨s, hs, hfs⟩ := hηf (show f t + min η η' ∈ _ from
    ⟨by linarith, by linarith [min_le_left η η']⟩)
  obtain ⟨s', hs', hgs⟩ := hηg (show f t + min η η' ∈ _ from
    ⟨by linarith [hfu, hgv], by linarith [hfu, hgv, min_le_right η η']⟩)
  have hst : s ≠ t := fun e => by rw [e] at hfs; linarith
  obtain ⟨w, hw, hwZ, hwq⟩ := hfo s hs hst
  have hst' : s' ≠ t' := fun e => by rw [e] at hgs; linarith [hfu, hgv]
  obtain ⟨w', hw', -, q', hq', hqy', hq's⟩ := hgo s' hs' hst'
  obtain rfl : w = w' := Subtype.ext (hw.trans (hfs.trans (hgs.symm.trans hw'.symm)))
  obtain ⟨q, hq, hqy, hqs⟩ := hwq
  refine hwZ ⟨κ, .inr i, q, hq, q', hq', fun e => ?_, hqy, hqy'⟩
  obtain ⟨hk, rfl⟩ := Prod.mk.inj e
  obtain rfl := hq's i rfl
  obtain rfl := hqs i hk
  have := hsep hk
  rcases abs_cases (t - t') with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at this <;>
    linarith [hs.1, hs.2, hs'.1, hs'.2]

end Export

end
