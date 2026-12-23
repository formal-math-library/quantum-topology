/-
Attaching circles from continuous discs in a handlebody.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.BoundaryPush
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold
import Canon.Other.Proofs.Manifold.DehnLemma.Proofs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Isometry

/-!
# Discs bounded by circles of a Heegaard surface

A simple closed curve of the Heegaard surface that bounds a continuous disc in one of the
handlebodies bounds an embedded one that meets the surface exactly along the curve: Dehn's lemma
gives an embedded disc, and a collar pushes its inner part off the boundary.

## Main results

* `Manifold3.exists_rimDisc`: the same for circles in the boundary of any compact 3-manifold.
* `Bridge.exists_attachingDisc`.
-/

open Set Metric Topology

noncomputable section

namespace Bridge

/-- The plane of the other part of the library. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The complex numbers as the plane. -/
private def iso : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- An embedded disc with rim in the boundary is pushed to one which meets the boundary exactly
along the rim, keeping the rim. -/
theorem exists_disc_interior_off_boundary {V : Type*} [TopologicalSpace V] [T2Space V]
    (C : Canon.CollarPush 3 V) {g : closedBall (0 : E2) 1 → V} (hg : IsEmbedding g)
    (hrim : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → g x ∈ Canon.manifoldBoundary 3 V) :
    ∃ G : closedBall (0 : ℂ) 1 → V, IsEmbedding G ∧
      (∀ z, G z ∈ Canon.manifoldBoundary 3 V ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        ∃ x : closedBall (0 : E2) 1, (x : E2) = iso z ∧ G z = g x := by
  let q : closedBall (0 : ℂ) 1 → closedBall (0 : E2) 1 := fun z =>
    ⟨iso ((max ‖(z : ℂ)‖ (1 / 2))⁻¹ • (z : ℂ)), by
      rw [mem_closedBall_zero_iff, iso.norm_map, norm_smul, norm_inv,
        Real.norm_of_nonneg (le_max_of_le_right (by norm_num)), inv_mul_le_iff₀
          (lt_max_of_lt_right (by norm_num)), mul_one]
      exact le_max_left _ _⟩
  have hqc : Continuous q := by
    refine Continuous.subtype_mk (iso.continuous.comp ?_) _
    exact ((continuous_norm.comp continuous_subtype_val).max continuous_const |>.inv₀ fun z =>
      (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul continuous_subtype_val
  have hqout : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(z : ℂ)‖ →
      ‖(q z : E2)‖ = 1 ∧ (‖(z : ℂ)‖ : ℝ) • (q z : E2) = iso z := fun z hz => by
    have hz0 : ‖(z : ℂ)‖ ≠ 0 := by linarith
    constructor
    · show ‖iso _‖ = 1
      rw [iso.norm_map, max_eq_left hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0]
    · show ‖(z : ℂ)‖ • iso _ = _
      rw [max_eq_left hz, map_smul, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have hqin : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (q z : E2) = iso ((2 : ℝ) • (z : ℂ)) := fun z hz => by
    show iso _ = _
    rw [max_eq_right hz]
    norm_num
  have hle1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z =>
    mem_closedBall_zero_iff.1 z.2
  let t : closedBall (0 : ℂ) 1 → ℝ := fun z => min (1 / 4) ((1 - ‖(z : ℂ)‖) / 2)
  have ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1 / 4 := fun z =>
    ⟨le_min (by norm_num) (by linarith [hle1 z]), min_le_left _ _⟩
  have htin : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → t z = 1 / 4 := fun z hz =>
    min_eq_left (by linarith)
  have htout : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(z : ℂ)‖ →
      t z = (1 - ‖(z : ℂ)‖) / 2 := fun z hz => min_eq_right (by linarith)
  let G : closedBall (0 : ℂ) 1 → V := fun z => C.push (t z) (g (q z))
  have hGc : Continuous G := C.continuous_push.comp
    ((continuous_const.min ((continuous_const.sub (continuous_norm.comp continuous_subtype_val))
      |>.div_const 2)).prodMk (hg.continuous.comp hqc))
  -- over the outer annulus the disc is the collar over the rim
  have hout : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(z : ℂ)‖ →
      ∃ b : Canon.manifoldBoundary 3 V, (b : V) = g (q z) ∧ G z = C.collar (b,
        ⟨t z, (ht z).1, (ht z).2.trans_lt (by norm_num)⟩) := fun z hz =>
    ⟨⟨g (q z), hrim _ (hqout z hz).1⟩, rfl,
      C.push_boundary (ht z).1 ((ht z).2.trans (by norm_num)) ⟨g (q z), hrim _ (hqout z hz).1⟩⟩
  have hinj : Function.Injective G := by
    have hmix : ∀ z w : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → 1 / 2 < ‖(w : ℂ)‖ →
        G z ≠ G w := fun z w hz hw he => by
      obtain ⟨b, -, hb⟩ := hout w hw.le
      have := (C.le_height_of_push_eq (ht z).1 ((ht z).2.trans (by norm_num))
        (he.trans hb)).1
      rw [htin z hz] at this
      simp only [htout w hw.le] at this
      linarith
    intro z w he
    rcases le_or_gt ‖(z : ℂ)‖ (1 / 2) with hz | hz <;>
      rcases le_or_gt ‖(w : ℂ)‖ (1 / 2) with hw | hw
    · have h : C.push (1 / 4) (g (q z)) = C.push (1 / 4) (g (q w)) := by
        simpa only [G, htin z hz, htin w hw] using he
      have h2 := congrArg Subtype.val (hg.injective (C.injective_push _ h))
      rw [hqin z hz, hqin w hw] at h2
      exact Subtype.ext (smul_right_injective ℂ (two_ne_zero' ℝ) (iso.injective h2))
    · exact absurd he (hmix z w hz hw)
    · exact absurd he.symm (hmix w z hw hz)
    · obtain ⟨b, hb, hb'⟩ := hout z hz.le
      obtain ⟨c, hc, hc'⟩ := hout w hw.le
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective (hb'.symm.trans
        (he.trans hc')))
      have hn : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
        have h3 : t z = t w := congrArg Subtype.val h2
        rw [htout z hz.le, htout w hw.le] at h3
        linarith
      have h4 : q z = q w := hg.injective (hb.symm.trans ((congrArg Subtype.val h1).trans hc))
      refine Subtype.ext (iso.injective ?_)
      rw [← (hqout z hz.le).2, ← (hqout w hw.le).2, h4, hn]
  refine ⟨G, (hGc.isClosedEmbedding hinj).isEmbedding, fun z => ⟨fun hb => ?_, fun h1 => ?_⟩,
    fun z h1 => ⟨q z, ?_, ?_⟩⟩
  · by_contra hne
    refine C.push_notMem_boundary ?_ ((ht z).2.trans (by norm_num)) (g (q z)) hb
    exact lt_min (by norm_num) (by linarith [lt_of_le_of_ne (hle1 z) hne])
  · have h0 : t z = 0 := by rw [htout z (by linarith)]; linarith
    show C.push (t z) (g (q z)) ∈ _
    rw [h0, C.push_zero]
    exact hrim _ (hqout z (by linarith)).1
  · simpa [h1] using (hqout z (by linarith)).2
  · show C.push (t z) (g (q z)) = _
    rw [show t z = 0 by rw [htout z (by linarith)]; linarith, C.push_zero]

/-- **Dehn's lemma with a clean disc.**  A simple closed curve in the boundary of a compact
3-manifold that is null-homotopic in the manifold bounds an embedded disc that meets the boundary
exactly along the curve. -/
theorem _root_.Manifold3.exists_rimDisc {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (hV : TopManifold.IsTopologicalManifold 3 V) {γ : C(Circle, V)} (hγ : IsEmbedding γ)
    (hb : ∀ u, γ u ∈ TopManifold.boundary 3 V) (hnull : γ.Nullhomotopic) :
    ∃ e : closedBall (0 : ℂ) 1 → V, IsEmbedding e ∧
      (∀ z, e z ∈ TopManifold.boundary 3 V ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → e z = γ u := by
  have := hV.t2Space
  rw [hV.boundary_eq_other] at hb ⊢
  -- the curve as a map of the unit sphere of the plane
  have hcirc : ∀ x : sphere (0 : E2) 1, iso.symm x ∈ Submonoid.unitSphere ℂ := fun x => by
    show iso.symm (x : E2) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, iso.symm.norm_map]
    exact mem_sphere_zero_iff_norm.1 x.2
  let c : C(sphere (0 : E2) 1, Circle) := ⟨fun x => ⟨iso.symm x, hcirc x⟩,
    (iso.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hc : IsEmbedding (γ.comp c) := ((γ.comp c).continuous.isClosedEmbedding fun x y hxy =>
    Subtype.ext (iso.symm.injective (congrArg Subtype.val (hγ.injective hxy)))).isEmbedding
  obtain ⟨d, hd, hdr⟩ := (Canon.dehn_lemma_disc_nonsingular_near_boundary_proved hV.toOther).2
    (γ.comp c) hc (by rintro _ ⟨x, rfl⟩; exact hb _) (hnull.comp_left c)
  have hdrim : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → ∃ u, d x = γ u := fun x hx => by
    obtain ⟨y, hy⟩ : d x ∈ range (γ.comp c) := hdr ▸ mem_image_of_mem d hx
    exact ⟨c y, hy.symm⟩
  obtain ⟨C⟩ := hV.toOther.nonempty_collarPush
  obtain ⟨G, hG, hGb, hGr⟩ := exists_disc_interior_off_boundary C hd fun x hx => by
    obtain ⟨u, hu⟩ := hdrim x hx
    exact hu ▸ hb u
  have hcm : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  let e : Circle → V := fun u => G ⟨u, hcm u⟩
  have hval : IsEmbedding fun u : Circle => (u : ℂ) := IsEmbedding.subtypeVal
  have he : IsEmbedding e := hG.comp (hval.codRestrict _ hcm)
  have her : range γ = range e := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hu : (iso (u : ℂ)) ∈ sphere (0 : E2) 1 := by
        rw [mem_sphere_zero_iff_norm, iso.norm_map, Circle.norm_coe]
      obtain ⟨x, hx, hxu⟩ : γ.comp c ⟨_, hu⟩ ∈ d '' {x | ‖(x : E2)‖ = 1} :=
        hdr.symm ▸ mem_range_self _
      have hw : iso.symm x ∈ Submonoid.unitSphere ℂ := hcirc ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
      obtain ⟨x', hx', hG'⟩ := hGr ⟨iso.symm x, hcm ⟨_, hw⟩⟩ (by rw [iso.symm.norm_map]; exact hx)
      refine ⟨⟨iso.symm x, hw⟩, ?_⟩
      have hxx : x' = x := Subtype.ext (hx'.trans (iso.apply_symm_apply _))
      show G _ = _
      rw [hG', hxx, hxu]
      exact congrArg γ (Subtype.ext (iso.symm_apply_apply _))
    · rintro _ ⟨u, rfl⟩
      obtain ⟨x, hx, hGu⟩ := hGr ⟨u, hcm u⟩ (Circle.norm_coe u)
      obtain ⟨u', hu'⟩ := hdrim x (by rw [hx, iso.norm_map]; exact Circle.norm_coe u)
      exact ⟨u', by show γ u' = G _; rw [hGu, hu']⟩
  obtain ⟨F, hF, -, hFz, hFe⟩ :=
    Manifold3.exists_disc_of_range_eq he hγ her hG (fun z u hz => congrArg G (Subtype.ext hz))
  refine ⟨F, hF, fun z => ?_, hFe⟩
  obtain ⟨z', hz', hn⟩ := hFz z
  rw [hz', ← hn]
  exact hGb z'

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A simple closed curve of the Heegaard surface that bounds a continuous disc in the first
handlebody bounds an embedded disc there that meets the surface exactly along the curve. -/
theorem exists_attachingDisc {g : ℕ} {H₁ H₂ : Set M}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) {γ : Circle → M} (hγ : IsEmbedding γ)
    (hs : range γ ⊆ H₁ ∩ H₂) {f : closedBall (0 : ℂ) 1 → M} (hf : Continuous f)
    (hfs : range f ⊆ H₁)
    (hfγ : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → f z = γ u) :
    ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
  have hO := isHeegaardSplitting_toOther h
  have hV := TopManifold.IsTopologicalManifold.ofOther
    hO.isHandlebody_left.isTopologicalManifoldWithBoundary
  have : CompactSpace H₁ := isCompact_iff_compactSpace.1
    (by
      have := h.compactSpace
      exact hO.isClosed_left.isCompact)
  have hbd : ∀ v : H₁, v ∈ TopManifold.boundary 3 H₁ ↔ (v : M) ∈ H₂ := fun v => by
    rw [hV.boundary_eq_other, ← Subtype.val_injective.mem_set_image, hO.inter_eq_boundary_left]
    exact ⟨fun h' => h'.2, fun h' => ⟨v.2, h'⟩⟩
  let γ₀ : C(Circle, H₁) := ⟨fun u => ⟨γ u, (hs (mem_range_self u)).1⟩, hγ.continuous.subtype_mk _⟩
  have hnull : γ₀.Nullhomotopic := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let F : C(closedBall (0 : ℂ) 1, H₁) :=
      ⟨fun z => ⟨f z, hfs (mem_range_self z)⟩, hf.subtype_mk _⟩
    let j : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
        continuous_subtype_val.subtype_mk _⟩
    have he : γ₀ = F.comp j := ContinuousMap.ext fun u => Subtype.ext (hfγ (j u) u rfl).symm
    rw [he]
    exact ((id_nullhomotopic _).comp_right F).comp_left j
  obtain ⟨e, he, heb, her⟩ := Manifold3.exists_rimDisc hV (γ := γ₀)
    (hγ.codRestrict H₁ fun u => (hs (mem_range_self u)).1)
    (fun u => (hbd _).2 (hs (mem_range_self u)).2) hnull
  exact ⟨fun z => e z, IsEmbedding.subtypeVal.comp he, range_subset_iff.2 fun z => (e z).2,
    fun z => (hbd _).symm.trans (heb z), fun z u hz => congrArg Subtype.val (her z u hz)⟩

end Bridge

end
