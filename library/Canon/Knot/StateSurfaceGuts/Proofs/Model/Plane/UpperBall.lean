/-
The upper ball of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Sides
import Canon.Lemmas.Knot.CarrierComponents

/-!
# The upper ball

From a point of each face off the boxes a vertical segment rises off the link, the surface and the
slabs to one height above everything, and from there a segment leads to one point. Where the
exterior contains these segments all sides `false` of the discs of a plane system are in one ball.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.HasColumns`: the exterior contains the segments.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_hasColumns`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.sideBall_false_eq`
-/

open Set Topology Metric Filter Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The curves of the diagram lie in the state curves and the wide diamonds. -/
theorem range_subset_stateCurves_union_wideDiamonds (i : Fin n) :
    range (D i) ⊆ X.stateCurves ∪ X.wideDiamonds := by
  rintro _ ⟨t, rfl⟩
  by_cases hin : D i t ∈ ⋃ x, X.box x '' square
  swap
  · exact Or.inl (Or.inl ⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, hin⟩)
  obtain ⟨x, ⟨a, b⟩, hab, he⟩ := mem_iUnion.1 hin
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := id hab
  refine Or.inr (mem_iUnion.2 ⟨x, (a - b, a + b), ?_, ?_⟩)
  · rcases X.axes_of_mem x (square_subset_wide hab) he.symm with ⟨h0, -⟩ | ⟨h0, -⟩ <;>
      simp only at h0 a1 a2 b1 b2 <;> subst h0 <;>
      constructor <;> constructor <;> simp only <;> linarith
  · rw [← he, boxPlane]
    congr 1
    ext <;> simp only <;> ring

/-- The segments over the faces lie in the exterior: at a height over the bands a segment from the
origin, and one down from its end, which is off the boxes. -/
def HasColumns (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R : ℝ) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ K, X.IsFace K → ∃ q ∈ K, q ∉ X.wideDiamonds ∧ ‖q‖ < R - 1 / 2 ∧
    (∀ z ∈ Icc (-(3 / 2)) H, Knot.stereoInv (lift q z) ∈ E) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Knot.stereoInv (lift (t • q) H) ∈ E

variable {X} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Every small exterior of a link over the diagram contains the segments.** -/
theorem exists_hasColumns (S : X.StateDiscs) (hL : D.IsProjectionOf L) :
    ∃ (R₀ : ℝ) (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), IsOpen U ∧
      L.toSphere.carrier ⊆ U ∧
      ∀ E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Eᶜ ⊆ U → ∀ R ≥ R₀,
        X.HasColumns E R := by
  obtain ⟨R₀, hR₀⟩ := S.exists_isRoom
  have hpick : ∀ K, X.IsFace K → ∃ q ∈ K, q ∉ X.wideDiamonds ∧ ‖q‖ < R₀ - 1 / 2 := fun K hK =>
    hK.exists_mem_notMem_wideDiamonds S (hR₀ R₀ le_rfl)
  choose! q hqK hqd hqR using hpick
  have hhigh : ∀ i, IsCompact ((fun P : EuclideanSpace ℝ (Fin 3) => P 2) '' range (L i)) :=
    fun i => (L.isCompact_range i).image (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_iUnion hhigh).bddAbove
  set H := max 1 (B + 1)
  have hlt : ∀ i t, L i t 2 < H := fun i t =>
    ((hB (mem_iUnion.2 ⟨i, _, mem_range_self t, rfl⟩)).trans_lt (lt_add_one B)).trans_le
      (le_max_right _ _)
  set C : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ K ∈ {K | X.IsFace K},
    (fun z => lift (q K) z) '' Icc (-(3 / 2)) H ∪ (fun t : ℝ => lift (t • q K) H) '' Icc 0 1
    with hC
  have hCc : IsCompact C := by
    refine X.finite_faces.isCompact_biUnion fun K _ => IsCompact.union ?_ ?_
    · exact isCompact_Icc.image (liftHomeo.continuous.comp (continuous_const.prodMk continuous_id))
    · exact isCompact_Icc.image (liftHomeo.continuous.comp
        ((continuous_id.smul continuous_const).prodMk continuous_const))
  refine ⟨R₀, (Knot.stereoInv '' C)ᶜ, (hCc.image Knot.continuous_stereoInv).isClosed.isOpen_compl,
    ?_, fun E hE R hR => ⟨H, le_max_left _ _, fun K hK =>
      ⟨q K, hqK K hK, hqd K hK, (hqR K hK).trans_le (by linarith), fun z hz => ?_, fun t ht => ?_⟩⟩⟩
  · rw [Knot.Link.carrier_toSphere]
    rintro _ ⟨P, hP, rfl⟩ hPC
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hP
    obtain ⟨K, hK, hKP⟩ := mem_iUnion₂.1 (Knot.stereoInv_injective.mem_set_image.1 hPC)
    rcases hKP with ⟨z, -, e⟩ | ⟨u, -, e⟩
    · have hD : D i t = q K := by rw [hL.1 i t, ← e, vertProj_lift]
      rcases X.range_subset_stateCurves_union_wideDiamonds i (mem_range_self t) with h | h
      · exact hK.subset_compl (hqK K hK) (Or.inl (hD ▸ h))
      · exact hqd K hK (hD ▸ h)
    · refine (hlt i t).ne ?_
      rw [← e]
      simp [lift]
  · by_contra hz'
    exact hE hz' (mem_image_of_mem _ (mem_iUnion₂.2 ⟨K, hK, Or.inl ⟨z, hz, rfl⟩⟩))
  · by_contra ht'
    exact hE ht' (mem_image_of_mem _ (mem_iUnion₂.2 ⟨K, hK, Or.inr ⟨t, ht, rfl⟩⟩))

end SkeinStructure.StateSurface.BoxSystem

namespace SkeinStructure.StateSurface

/-- Over a connected set on which a map of a compact space is one to one the preimage is
connected. -/
theorem isPreconnected_preimage_of_injOn {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : Y → Z} (hf : Continuous f) {G : Set Z}
    (hG : IsPreconnected G) (hsub : G ⊆ range f) (hinj : InjOn f (f ⁻¹' G)) :
    IsPreconnected (f ⁻¹' G) := by
  rw [isPreconnected_closed_iff]
  rintro s t hs ht hcov ⟨a, haG, has⟩ ⟨b, hbG, hbt⟩
  obtain ⟨g, hgG, ⟨v, hv, rfl⟩, w, hw, e⟩ := isPreconnected_closed_iff.1 hG (f '' s) (f '' t)
    (hs.isCompact.image hf).isClosed (ht.isCompact.image hf).isClosed
    (fun g hg => by
      obtain ⟨v, rfl⟩ := hsub hg
      exact (hcov hg).imp (mem_image_of_mem f) (mem_image_of_mem f))
    ⟨_, haG, mem_image_of_mem f has⟩ ⟨_, hbG, mem_image_of_mem f hbt⟩
  exact ⟨v, hgG, hv, hinj (show f w ∈ G from e ▸ hgG) hgG e ▸ hw⟩

end SkeinStructure.StateSurface

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {S : X.StateDiscs} {r R : ℝ}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {P : Set Y} {m : ℕ} {Ds : SkeinStructure.Guts.DiscSystem P m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}

/-- **All sides `false` are in one ball.** -/
theorem IsPlaneSystem.sideBall_false_eq
    (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hcol : X.HasColumns E R) (i i' : Fin m) :
    Ds.sideBall i false = Ds.sideBall i' false := by
  obtain ⟨H, hH, hcols⟩ := hcol
  have := hπ.1
  have := hπ.2.1.t2Space
  have hπc := hπ.2.2.1
  have hsurj := hπ.2.2.2.1
  have hinj := hπ.2.2.2.2.1
  set g : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  have hgc : Continuous g := by fun_prop
  set F := S.canSurface (1 / 4) one_pos
  set f₁ := SkeinStructure.Guts.BoxLeaf.floor (2 + 1 / 2) with hf₁
  have hf₁' : -(3 / 2) < f₁ ∧ f₁ < 1 := by
    constructor <;> simp only [hf₁, SkeinStructure.Guts.BoxLeaf.floor, speed] <;> norm_num
  have hz : ∀ {a : EuclideanSpace ℝ (Fin 2)} {z : ℝ}, lift a z 2 = z := fun {a z} => by
    simp [lift]
  suffices key : ∀ i, ∃ v, g v = Knot.stereoInv (lift 0 H) ∧ v ∈ Ds.sideBall i false by
    obtain ⟨v, hv, hvi⟩ := key i
    obtain ⟨v', hv', hvi'⟩ := key i'
    have hoff : lift 0 H ∉ F := by
      intro h
      rcases (S.mem_canSurface_iff one_pos).1 h with ⟨-, -, h⟩ | ⟨j, -, h⟩ | ⟨x, h⟩
      · linarith
      · linarith [S.depth_nonneg j (0 : EuclideanSpace ℝ (Fin 2))]
      · obtain ⟨p, hp, u, hu, e⟩ := X.exists_boxSpace_of_mem_band x h
        have h2 := congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2) e
        rw [boxSpace, hz, hz] at h2
        nlinarith [isHeight_bandProfile.nonneg p, isHeight_bandProfile.le_quarter p, hu.1, hu.2]
    have hnot : ∀ w, g w = Knot.stereoInv (lift 0 H) →
        w ∈ (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))ᶜ := by
      rintro w hw ⟨Q, hQ, e⟩
      exact hoff (Knot.stereoInv_injective (e.trans hw) ▸ hQ)
    have : v = v' := hinj (hnot v hv) (hnot v' hv') (Subtype.ext (hv.trans hv'.symm))
    exact (connectedComponentIn_eq hvi).trans (this ▸ (connectedComponentIn_eq hvi').symm)
  intro i
  obtain ⟨q, hqK, hqd, hqR, hqz, hqt⟩ := hcols (face i) (hPS.isFace i)
  set G₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun z => lift q z) '' Icc f₁ H ∪ (fun t : ℝ => lift (t • q) H) '' Icc 0 1 with hG₀
  have hG₀c : IsPreconnected G₀ := by
    refine IsPreconnected.union (lift q H) ?_ ?_
      (isPreconnected_Icc.image _ (liftHomeo.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn)
      (isPreconnected_Icc.image _ (liftHomeo.continuous.comp
        ((continuous_id.smul continuous_const).prodMk continuous_const)).continuousOn)
    · exact ⟨H, ⟨by linarith [hf₁'.2], le_rfl⟩, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hE : ∀ Q ∈ G₀, Knot.stereoInv Q ∈ E := by
    rintro _ (⟨z, hz', rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hqz z ⟨by linarith [hz'.1, hf₁'.1], hz'.2⟩
    · exact hqt t ht
  -- the segments are high over the points of the face, or very high
  have hcases : ∀ Q ∈ G₀, 1 ≤ Q 2 ∨ vertProj Q = q ∧ f₁ ≤ Q 2 := by
    rintro _ (⟨z, hz', rfl⟩ | ⟨t, -, rfl⟩)
    · exact Or.inr ⟨vertProj_lift _ _, hz.symm ▸ hz'.1⟩
    · exact Or.inl (by rw [hz]; exact hH)
  have hF : ∀ Q ∈ G₀, Q ∉ F := by
    intro Q hQ hQF
    rw [show Q = lift (vertProj Q) (Q 2) from (liftHomeo.apply_symm_apply Q).symm] at hQF
    rcases (S.mem_canSurface_iff one_pos).1 hQF with ⟨hc, hlo, hhi⟩ | ⟨j, -, h⟩ | ⟨x, h⟩
    · rcases hcases Q hQ with h | ⟨h, -⟩
      · linarith
      · exact (hPS.isFace i).subset_compl hqK (Or.inl (h ▸ hc))
    · have := S.depth_nonneg j (vertProj Q)
      rcases hcases Q hQ with h' | ⟨-, h'⟩ <;> linarith [hf₁'.1]
    · obtain ⟨p, hp, u, hu, e⟩ := X.exists_boxSpace_of_mem_band x h
      obtain ⟨e1, e2⟩ := lift_inj.1 e
      simp only at e2
      have hup : |u * p| ≤ 3 / 2 := by
        rw [abs_mul]
        exact (mul_le_one₀ (abs_le.2 hu) (abs_nonneg p) (abs_le.2 hp)).trans (by norm_num)
      rcases hcases Q hQ with h' | ⟨h', -⟩
      · nlinarith [isHeight_bandProfile.nonneg p, isHeight_bandProfile.le_quarter p, hu.1, hu.2]
      · exact hqd (mem_iUnion.2 ⟨x, _, ⟨hp, abs_le.1 hup⟩, e1.symm.trans h'⟩)
  have hinjG : InjOn g (g ⁻¹' (Knot.stereoInv '' G₀)) := by
    intro v hv w hw e
    refine hinj ?_ ?_ (Subtype.ext e) <;>
      [obtain ⟨Q, hQ, hQv⟩ := hv; obtain ⟨Q, hQ, hQv⟩ := hw] <;>
      rintro ⟨Q', hQ', e'⟩ <;> exact hF Q hQ (Knot.stereoInv_injective (hQv.trans e'.symm) ▸ hQ')
  have hrange : Knot.stereoInv '' G₀ ⊆ range g := by
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨v, hv⟩ := hsurj ⟨_, hE Q hQ⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  have hA := isPreconnected_preimage_of_injOn hgc
    (hG₀c.image _ Knot.continuous_stereoInv.continuousOn) hrange hinjG
  have hcut : g ⁻¹' (Knot.stereoInv '' G₀) ⊆ Ds.cut := by
    rintro v ⟨Q, hQ, hQv⟩ j ⟨⟨w, t⟩, ht, rfl⟩
    have hmem : g (Ds.slab j (w, t)) ∈ g '' (Ds.slab j '' {p | p.2 = t}) :=
      mem_image_of_mem _ (mem_image_of_mem _ rfl)
    rw [hPS.image_level j t] at hmem
    obtain ⟨Q', hQ', e⟩ := hmem
    obtain rfl := Knot.stereoInv_injective (e.trans hQv.symm)
    obtain ⟨s1, s2⟩ := slabLevel_mem t
    have hs : slabLevel t < 1 / 2 := by
      have ht' : |t| < 1 := abs_lt.2 ht
      rw [slabLevel, div_lt_iff₀ (by positivity)]
      linarith [neg_abs_le t]
    have hfl : SkeinStructure.Guts.BoxLeaf.floor (2 + slabLevel t) < f₁ := by
      simp only [hf₁, SkeinStructure.Guts.BoxLeaf.floor, speed,
        abs_of_pos (show 0 < 2 + slabLevel t by linarith)]
      norm_num
      linarith
    rcases levelSet_cases hr (slabLevel_mem t) hR.1 hQ' with h | ⟨h, hd⟩ <;>
      rcases hcases Q' hQ with h' | ⟨h', h''⟩
    · linarith [hf₁'.2]
    · linarith
    · linarith
    · exact hqd (h' ▸ hd)
  obtain ⟨w, hw⟩ := hPS.exists_side_point hqK hqd hqR false
  obtain ⟨v, hv⟩ := hrange ⟨lift 0 H, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, rfl⟩
  refine ⟨v, hv, ?_⟩
  have hwG : Ds.side i false w ∈ g ⁻¹' (Knot.stereoInv '' G₀) :=
    ⟨_, Or.inl ⟨f₁, ⟨le_rfl, by linarith [hf₁'.2]⟩, rfl⟩, (by simpa [hf₁] using hw.symm)⟩
  have hvG : v ∈ g ⁻¹' (Knot.stereoInv '' G₀) :=
    ⟨_, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hv.symm⟩
  show v ∈ connectedComponentIn Ds.cut (Ds.side i false 0)
  rw [connectedComponentIn_eq (range_side_subset_sideBall hπ i false (mem_range_self w))]
  exact hA.subset_connectedComponentIn hwG hcut hvG

end SkeinStructure.StateSurface.BoxSystem

end
