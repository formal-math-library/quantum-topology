/-
The seams and the regions of a smooth disoriented surface glued from two.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# The seams and the regions of a surface glued from two
-/

open Set Function Topology Manifold Sum Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism.Gluing

variable {S T U : DisorientedSmoothing} {M : SmoothCobordism S T} {M' : SmoothCobordism T U}
  {N : SmoothCobordism S U} (G : M.Gluing M' N)

theorem isClosedEmbedding_lower : IsClosedEmbedding G.lower :=
  G.continuous_lower.isClosedEmbedding G.injective_lower

theorem isClosedEmbedding_upper : IsClosedEmbedding G.upper :=
  G.continuous_upper.isClosedEmbedding G.injective_upper

/-- A closed embedding restricts to a closed embedding of a preimage. -/
theorem isClosedEmbedding_restrict {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {f : A → X} (hf : IsClosedEmbedding f) {s : Set A} {t : Set X} (h : ∀ x, f x ∈ t ↔ x ∈ s) :
    IsClosedEmbedding fun x : s => (⟨f x, (h x).2 x.2⟩ : t) := by
  obtain rfl : s = f ⁻¹' t := Set.ext fun x => (h x).symm
  exact hf.restrictPreimage t

/-- The copies have the marks of the middle end in common. -/
theorem lower_mark_eq (m : T.Mark) : G.lower (M.mark (inr m)) = G.upper (M'.mark (inl m)) := by
  refine (G.lower_eq_upper_iff _ _).2 (.inr ?_)
  rcases m with m | m
  · exact ⟨(m, true), 0, by simp, (M.interval_zero (inr (m, true))).symm,
      (M'.interval_zero (inl (m, true))).symm⟩
  · refine ⟨T.interval.symm (m, true), 1, by simp, ?_, ?_⟩
    · rw [M.interval_one]
      simp [EndInterval.finish]
    · rw [M'.interval_one]
      simp [EndInterval.finish]

/-- The copies have the marks of the middle end, and no other seam points, in common. -/
theorem exists_mark_eq {x : M.carrier} {x' : M'.carrier} (h : G.lower x = G.upper x')
    (hx : x ∈ M.seam) : ∃ m : T.Mark, x = M.mark (inr m) ∧ x' = M'.mark (inl m) := by
  rcases (G.lower_eq_upper_iff x x').1 h with ⟨c, z, rfl, -⟩ | ⟨i, t, ht, rfl, rfl⟩
  · exact (M.circle_notMem_seam _ _ hx).elim
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · exact ⟨inl i.1, M.interval_zero (inr i), M'.interval_zero (inl i)⟩
    · exact ⟨inr (T.interval i).1, M.interval_one (inr i), M'.interval_one (inl i)⟩
    · exact (M.interval_notMem_seam _ ht hx).elim

/-- The region of the surface glued in which the copy of a region of the lower part lies. -/
def lowerRegion : M.Region → N.Region :=
  ((G.continuous_lower.comp continuous_subtype_val).subtype_mk fun x : ↥M.seamᶜ =>
    (G.lower_mem_seam_iff x).not.2 x.2).connectedComponentsMap

/-- The region of the surface glued in which the copy of a region of the upper part lies. -/
def upperRegion : M'.Region → N.Region :=
  ((G.continuous_upper.comp continuous_subtype_val).subtype_mk fun x : ↥M'.seamᶜ =>
    (G.upper_mem_seam_iff x).not.2 x.2).connectedComponentsMap

variable {Y : DisorientedSurface S T} {Y' : DisorientedSurface T U}

/-- **The seams of the surface glued** are the seams of both parts, joined at the marks. -/
theorem exists_seamEquiv (s : ConnectedComponents M.seam ≃ Y.Seam)
    (s' : ConnectedComponents M'.seam ≃ Y'.Seam) (hm : ∀ m h, s (.mk ⟨M.mark m, h⟩) = Y.seamOf m)
    (hm' : ∀ m h, s' (.mk ⟨M'.mark m, h⟩) = Y'.seamOf m) :
    ∃ e : ConnectedComponents N.seam ≃ Quot (Y.SeamJoined Y'),
      (∀ x (h : x ∈ M.seam), e (.mk ⟨G.lower x, (G.lower_mem_seam_iff x).2 h⟩) =
        Quot.mk _ (inl (s (.mk ⟨x, h⟩)))) ∧
      ∀ x (h : x ∈ M'.seam), e (.mk ⟨G.upper x, (G.upper_mem_seam_iff x).2 h⟩) =
        Quot.mk _ (inr (s' (.mk ⟨x, h⟩))) := by
  obtain ⟨e, h1, h2⟩ := ConnectedComponents.exists_equiv_quot_of_cover (r := Y.SeamJoined Y')
    (isClosedEmbedding_restrict G.isClosedEmbedding_lower G.lower_mem_seam_iff)
    (isClosedEmbedding_restrict G.isClosedEmbedding_upper G.upper_mem_seam_iff)
    (fun ⟨x, hx⟩ => by
      rcases G.cover x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact .inl ⟨⟨x, (G.lower_mem_seam_iff x).1 hx⟩, rfl⟩
      · exact .inr ⟨⟨x, (G.upper_mem_seam_iff x).1 hx⟩, rfl⟩) s s'
    (fun a b h => by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      obtain ⟨m, rfl, rfl⟩ := G.exists_mark_eq (congrArg Subtype.val h) ha
      exact ⟨m, congrArg inl (hm _ _), congrArg inr (hm' _ _)⟩)
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact ⟨⟨_, M.mark_mem_seam (inr m)⟩, ⟨_, M'.mark_mem_seam (inl m)⟩,
        Subtype.ext (G.lower_mark_eq m), congrArg inl (hm _ _).symm, congrArg inr (hm' _ _).symm⟩)
  exact ⟨e, fun x h => h1 ⟨x, h⟩, fun x h => h2 ⟨x, h⟩⟩

/-- **The regions of the surface glued** are the regions of both parts, joined along the circles and
the intervals of the middle end. -/
theorem exists_regionEquiv {s : ConnectedComponents M.seam → Y.Seam}
    {s' : ConnectedComponents M'.seam → Y'.Seam} (r : M.Region ≃ Y.Region)
    (r' : M'.Region ≃ Y'.Region) (hm : ∀ m h, s (.mk ⟨M.mark m, h⟩) = Y.seamOf m)
    (hm' : ∀ m h, s' (.mk ⟨M'.mark m, h⟩) = Y'.seamOf m)
    (hc : ∀ c z h, r (M.region (M.circle c z) h) =
      Y.regionOf (Sum.elim inl (fun c => inr (inl c)) c))
    (hc' : ∀ c z h, r' (M'.region (M'.circle c z) h) =
      Y'.regionOf (Sum.elim inl (fun c => inr (inl c)) c))
    (hs : ∀ x : M.seam, ∃ φ, IsDefiningFunction M.disorientation φ x ∧ ∀ᶠ y in 𝓝 (x : M.carrier),
      ∀ h, r (M.region y h) = Y.regionOf (inr (inr (s (.mk x), decide (0 < φ y)))))
    (hs' : ∀ x : M'.seam, ∃ φ, IsDefiningFunction M'.disorientation φ x ∧
      ∀ᶠ y in 𝓝 (x : M'.carrier),
        ∀ h, r' (M'.region y h) = Y'.regionOf (inr (inr (s' (.mk x), decide (0 < φ y))))) :
    ∃ e : N.Region ≃ Quot (Y.RegionJoined Y'),
      (∀ x h h', e (N.region (G.lower x) h) = Quot.mk _ (inl (r (M.region x h')))) ∧
      ∀ x h h', e (N.region (G.upper x) h) = Quot.mk _ (inr (r' (M'.region x h'))) := by
  obtain ⟨e, h1, h2⟩ := ConnectedComponents.exists_equiv_quot_of_cover (r := Y.RegionJoined Y')
    (isClosedEmbedding_restrict (s := M.seamᶜ) (t := N.seamᶜ) G.isClosedEmbedding_lower
      fun x => (G.lower_mem_seam_iff x).not)
    (isClosedEmbedding_restrict (s := M'.seamᶜ) (t := N.seamᶜ) G.isClosedEmbedding_upper
      fun x => (G.upper_mem_seam_iff x).not)
    (fun ⟨x, hx⟩ => by
      rcases G.cover x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact .inl ⟨⟨x, (G.lower_mem_seam_iff x).not.1 hx⟩, rfl⟩
      · exact .inr ⟨⟨x, (G.upper_mem_seam_iff x).not.1 hx⟩, rfl⟩) r r'
    (fun a b h => by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      rcases (G.lower_eq_upper_iff a b).1 (congrArg Subtype.val h) with
        ⟨c, z, rfl, rfl⟩ | ⟨i, t, ht, rfl, rfl⟩
      · exact .inl ⟨c, congrArg inl (hc _ _ _), congrArg inr (hc' _ _ _)⟩
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
        · exact (ha (by rw [M.interval_zero]; exact M.mark_mem_seam _)).elim
        · exact (ha (by rw [M.interval_one]; exact M.mark_mem_seam _)).elim
        · exact .inr ⟨inl i.1, i.2, congrArg inl (region_interval hm hs (inr i) ht),
            congrArg inr (region_interval hm' hs' (inl i) ht)⟩)
    (by
      have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · exact ⟨⟨_, M.circle_notMem_seam (inr c) 1⟩, ⟨_, M'.circle_notMem_seam (inl c) 1⟩,
          Subtype.ext ((G.lower_eq_upper_iff _ _).2 (.inl ⟨c, 1, rfl, rfl⟩)),
          congrArg inl (hc (inr c) 1 _).symm, congrArg inr (hc' (inl c) 1 _).symm⟩
      · obtain ⟨k, hk, hk'⟩ : ∃ k : T.Source × Bool,
            Y.regionOf (sidePiece Y.seamOf (inr m) i) =
              Y.regionOf (sidePiece Y.seamOf (inr (inl k.1)) k.2) ∧
            Y'.regionOf (sidePiece Y'.seamOf (inl m) i) =
              Y'.regionOf (sidePiece Y'.seamOf (inl (inl k.1)) k.2) := by
          rcases m with m | m
          · exact ⟨(m, i), rfl, rfl⟩
          · exact ⟨T.interval.symm (m, i),
              (Y.regionOf_step _ _ (.inr ⟨T.interval.symm (m, i), rfl, by simp⟩)).symm,
              (Y'.regionOf_step _ _ (.inl ⟨T.interval.symm (m, i), rfl, by simp⟩)).symm⟩
        exact ⟨⟨_, M.interval_notMem_seam (inr k) ht⟩, ⟨_, M'.interval_notMem_seam (inl k) ht⟩,
          Subtype.ext ((G.lower_eq_upper_iff _ _).2
            (.inr ⟨k, 1 / 2, Ioo_subset_Icc_self ht, rfl, rfl⟩)),
          congrArg inl (hk.trans (region_interval hm hs (inr k) ht).symm),
          congrArg inr (hk'.trans (region_interval hm' hs' (inl k) ht).symm)⟩)
  exact ⟨e, fun x h h' => h1 ⟨x, h'⟩, fun x h h' => h2 ⟨x, h'⟩⟩

end ClarkMorrisonWalker.SmoothCobordism.Gluing
