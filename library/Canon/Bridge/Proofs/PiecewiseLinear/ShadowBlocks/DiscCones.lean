/-
Bijections made linear on the radii of the cells of marked vertices, by isotopies.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LevelMatching
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Labels
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Uniqueness
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LinkInvariance
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Isotopy

/-!
# Cones on cells

A bijection that keeps the cell of a vertex, its base and the vertex is joined, by a family that
keeps them, to one that is linear on the radii of the cell: the cone from the vertex at height
zero over the rest of the boundary of the cylinder on the cell preserves heights.  If the bases lie
on a level of a function affine on the faces, the linear one keeps all levels in the cells.

## Main results

* `HandleCalculus.exists_levelCone`: one cell.
* `HandleCalculus.vertexMap_radius`: levels on radii.
* `HandleCalculus.exists_conedFamily`: all cells at once.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.MarkedSphere
open Canon.GluingSpines (isCompactPolyhedron_iUnion isCompactPolyhedron_image
  isCompact_of_isCompactPolyhedron)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {B : Set E}

/-- The cone with apex `p` on `B` lifted to the top of the cylinder, with the wall over `B`. -/
def cylinderLid (p : E) (B : Set E) : Set (E × ℝ) :=
  coneOver p B ×ˢ {(1 : ℝ)} ∪ B ×ˢ Icc (0 : ℝ) 1

/-- The lid is radial from the apex at the bottom. -/
theorem isRadialBase_cylinderLid (hB : IsRadialBase p B) :
    IsRadialBase (p, (0 : ℝ)) (cylinderLid p B) := by
  obtain ⟨hp, hray⟩ := hB
  have hside : ∀ {x : E} {t : ℝ}, (x, t) ∈ cylinderLid p B → (x ∈ coneOver p B ∧ t = 1) ∨
      (x ∈ B ∧ t ∈ Icc (0 : ℝ) 1) := fun h ↦
    h.imp (fun h ↦ ⟨h.1, h.2⟩) fun h ↦ ⟨h.1, h.2⟩
  refine ⟨fun h ↦ (hside h).elim (fun h ↦ zero_ne_one h.2) fun h ↦ hp h.1, ?_⟩
  -- a top point and a wall point on one ray
  have key : ∀ x x' : E, ∀ t' s : ℝ, x ∈ coneOver p B → x' ∈ B → t' ≤ 1 → 0 < s →
      x' - p = s • (x - p) → t' = s → x' = x ∧ t' = 1 := by
    rintro _ x' t' s ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩ hx' ht hs hxx hts
    have hxy : x' - p = (s * u) • (y - p) := by simpa [smul_smul] using hxx
    have hsu : 0 < s * u := by
      refine mul_pos hs (hu.1.lt_of_ne fun h ↦ hp ?_)
      have h0 : u = 0 := h.symm
      rw [h0, mul_zero, zero_smul, sub_eq_zero] at hxy
      exact hxy ▸ hx'
    obtain rfl := hray y hy x' hx' _ hsu hxy
    have h1 : s * u = 1 := by
      by_contra h
      exact smul_ne_zero (sub_ne_zero.2 h) (sub_ne_zero.2 fun h : x' = p ↦ hp (h ▸ hy))
        (show (s * u - 1) • (x' - p) = 0 by rw [sub_smul, one_smul, ← hxy, sub_self])
    obtain rfl : u = 1 := le_antisymm hu.2 (by nlinarith [mul_le_mul_of_nonneg_right (hts ▸ ht) hu.1])
    exact ⟨by simp, by linarith⟩
  rintro ⟨x, t⟩ hb ⟨x', t'⟩ hb' s hs he
  obtain ⟨he₁, he₂⟩ : x' - p = s • (x - p) ∧ t' = s * t := by
    simpa [Prod.ext_iff] using he
  rcases hside hb with ⟨hx, rfl⟩ | ⟨hx, ht⟩ <;> rcases hside hb' with ⟨hx', rfl⟩ | ⟨hx', ht'⟩
  · obtain rfl : s = 1 := by linarith
    rw [one_smul] at he₁
    simpa using he₁
  · obtain ⟨rfl, rfl⟩ := key x x' t' s hx hx' ht'.2 hs he₁ (by rw [he₂, mul_one])
    rfl
  · have hs' : s⁻¹ = t := by
      field_simp
      linarith
    obtain ⟨rfl, rfl⟩ := key x' x t s⁻¹ hx' hx ht.2 (inv_pos.2 hs)
      (by rw [he₁, inv_smul_smul₀ hs.ne']) hs'.symm
    rfl
  · obtain rfl := hray x hx x' hx' s hs he₁
    obtain rfl : s = 1 := by
      by_contra h
      exact smul_ne_zero (sub_ne_zero.2 h) (sub_ne_zero.2 fun h : x' = p ↦ hp (h ▸ hx'))
        (show (s - 1) • (x' - p) = 0 by rw [sub_smul, one_smul, ← he₁, sub_self])
    simp [he₂]

/-- The cone over the lid is the cylinder. -/
theorem coneOver_cylinderLid :
    coneOver (p, (0 : ℝ)) (cylinderLid p B) = coneOver p B ×ˢ Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨x, t⟩, u⟩, ⟨hb, hu⟩, rfl⟩
    have hcone : ∀ {w : E}, w ∈ coneOver p B → p + u • (w - p) ∈ coneOver p B := by
      rintro _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
      exact ⟨(y, u * v), ⟨hy, mul_nonneg hu.1 hv.1, mul_le_one₀ hu.2 hv.1 hv.2⟩,
        by simp [smul_smul]⟩
    have hmem : x ∈ coneOver p B ∧ t ∈ Icc (0 : ℝ) 1 := hb.elim
      (fun h ↦ ⟨h.1, by simp [show t = 1 from h.2]⟩)
      fun h ↦ ⟨⟨(x, 1), ⟨h.1, by simp⟩, by simp⟩, h.2⟩
    refine mk_mem_prod (by simpa using hcone hmem.1) ?_
    simpa using ⟨mul_nonneg hu.1 hmem.2.1, mul_le_one₀ hu.2 hmem.2.1 hmem.2.2⟩
  · rintro ⟨_, t⟩ ⟨⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩, ht⟩
    rcases le_or_gt u t with hut | hut
    · rcases ht.1.eq_or_lt with rfl | ht0
      · obtain rfl : u = 0 := le_antisymm hut hu.1
        exact ⟨((y, 0), 0), ⟨.inr ⟨hy, by simp⟩, by simp⟩, by simp⟩
      · refine ⟨((p + (u / t) • (y - p), 1), t), ⟨.inl ⟨⟨(y, u / t),
          ⟨hy, div_nonneg hu.1 ht.1, (div_le_one ht0).2 hut⟩, rfl⟩, rfl⟩, ht⟩, ?_⟩
        simp [smul_smul, mul_div_cancel₀ _ ht0.ne']
    · have hu0 : 0 < u := ht.1.trans_lt hut
      refine ⟨((y, t / u), u), ⟨.inr ⟨hy, div_nonneg ht.1 hu0.le, (div_le_one hu0).2 hut.le⟩,
        hu⟩, ?_⟩
      simp [mul_div_cancel₀ _ hu0.ne']

/-- **One cell.**  A bijection of a cone that keeps its base and apex is the top of a family of
such bijections whose bottom is linear on the radii. -/
theorem exists_levelCone [FiniteDimensional ℝ E] (hB : IsRadialBase p B)
    (hBp : IsCompactPolyhedron B) (hDp : IsCompactPolyhedron (coneOver p B)) (hne : B.Nonempty)
    {ψ : E → E} (hψ : IsPiecewiseAffineBijOn ψ (coneOver p B) (coneOver p B))
    (hψB : BijOn ψ B B) (hψp : ψ p = p) :
    ∃ H : E × ℝ → E, IsFamily (coneOver p B) H ∧ (∀ x ∈ coneOver p B, H (x, 1) = ψ x) ∧
      (∀ x ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, H (x, t) = ψ x) ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (p, t) = p) ∧
      ∀ y ∈ B, ∀ u ∈ Icc (0 : ℝ) 1, H (p + u • (y - p), 0) = p + u • (ψ y - p) := by
  classical
  have hBD : B ⊆ coneOver p B := fun x hx ↦ ⟨(x, 1), ⟨hx, by simp⟩, by simp⟩
  have hpD : p ∈ coneOver p B := ⟨(hne.some, 0), ⟨hne.some_mem, by simp⟩, by simp⟩
  obtain ⟨T, hT, hTs⟩ : IsCompactPolyhedron (cylinderLid p B) := by
    obtain ⟨TB, hTB, hTBs⟩ := hBp
    obtain ⟨M, hM, hMs, -⟩ := exists_prism hTB
    have h1 : IsCompactPolyhedron ((fun x ↦ (x, (1 : ℝ))) '' coneOver p B) :=
      isCompactPolyhedron_image hDp ((isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E (1 : ℝ))) _).congr
          fun x _ ↦ rfl)
    rw [show cylinderLid p B = ⋃ b : Bool, cond b ((fun x ↦ (x, (1 : ℝ))) '' coneOver p B)
        (B ×ˢ Icc (0 : ℝ) 1) by
      rw [← union_eq_iUnion, cylinderLid]
      congr 1
      ext ⟨x, t⟩
      simp only [mem_prod, mem_singleton_iff, mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨x, h.1, rfl, h.2.symm⟩, fun ⟨_, h, h1, h2⟩ ↦ ⟨h1 ▸ h, h2.symm⟩⟩]
    refine isCompactPolyhedron_iUnion fun b ↦ ?_
    cases b
    · exact ⟨M, hM, by rw [hMs, hTBs]; rfl⟩
    · exact h1
  let φ : E × ℝ → E × ℝ := fun z ↦ (ψ z.1, z.2)
  have hsub : cylinderLid p B ⊆ coneOver p B ×ˢ (univ : Set ℝ) :=
    union_subset (fun z h ↦ ⟨h.1, trivial⟩) fun z h ↦ ⟨hBD h.1, trivial⟩
  have hφ : IsPiecewiseAffineBijOn φ T.space (cylinderLid p B) := by
    rw [hTs]
    refine ⟨((hψ.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun z hz ↦ (hsub hz).1).prodMk
        (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _)).congr fun z _ ↦ rfl,
      fun z hz ↦ hz.imp (fun h ↦ ⟨hψ.bijOn.mapsTo h.1, h.2⟩) fun h ↦ ⟨hψB.mapsTo h.1, h.2⟩,
      fun z hz w hw h ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [φ, Prod.ext_iff] at h
      exact Prod.ext (hψ.bijOn.injOn (hsub hz).1 (hsub hw).1 h.1) h.2
    · rcases hz with ⟨h, h1⟩ | ⟨h, h1⟩
      · obtain ⟨x, hx, he⟩ := hψ.bijOn.surjOn h
        exact ⟨(x, z.2), .inl ⟨hx, h1⟩, Prod.ext he rfl⟩
      · obtain ⟨x, hx, he⟩ := hψB.surjOn h
        exact ⟨(x, z.2), .inr ⟨hx, h1⟩, Prod.ext he rfl⟩
  have hTb : IsRadialBase (p, (0 : ℝ)) T.space := hTs.symm ▸ isRadialBase_cylinderLid hB
  obtain ⟨Φ, hΦ, hval⟩ := exists_bijOn_coneOver hT hTb (isRadialBase_cylinderLid hB) hφ
  rw [hTs, coneOver_cylinderLid] at hΦ
  rw [hTs] at hval
  have hsnd : ∀ z ∈ coneOver p B ×ˢ Icc (0 : ℝ) 1, (Φ z).2 = z.2 := fun z hz ↦ by
    rw [← coneOver_cylinderLid] at hz
    obtain ⟨⟨b, u⟩, ⟨hb, hu⟩, rfl⟩ := hz
    rw [hval b hb u hu]
    simp [φ]
  have hlid : ∀ z ∈ cylinderLid p B, Φ z = φ z := fun z hz ↦ by
    simpa using hval z hz 1 (by simp)
  refine ⟨fun z ↦ (Φ z).1, hΦ.congr fun z hz ↦ Prod.ext rfl (hsnd z hz).symm, fun x hx ↦ ?_,
    fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun y hy u hu ↦ ?_⟩
  · show (Φ (x, 1)).1 = ψ x
    rw [hlid (x, 1) (.inl ⟨hx, rfl⟩)]
  · show (Φ (x, t)).1 = ψ x
    rw [hlid (x, t) (.inr ⟨hx, ht⟩)]
  · have h := hval (p, 1) (.inl ⟨hpD, rfl⟩) t ht
    rw [show ((p, 0) : E × ℝ) + t • ((p, 1) - (p, 0)) = (p, t) by simp] at h
    simp [h, φ, hψp]
  · have h := hval (y, 0) (.inr ⟨hy, by simp⟩) u hu
    rw [show ((p, 0) : E × ℝ) + u • ((y, 0) - (p, 0)) = (p + u • (y - p), 0) by simp] at h
    simp [h, φ]

variable [FiniteDimensional ℝ E] [DecidableEq E] {L : SimplicialComplex ℝ E} {c : Finset E → E}
  {P : Set E}

/-- With the centres of the mixed faces at one half, the function of the set falls linearly to one
half on the radii of the cell of a vertex in the set. -/
theorem vertexMap_radius (hc : IsCentreMap L c) (hsep : ∀ u ∈ P, ∀ v ∈ P,
      ({u, v} : Finset E) ∈ L.faces → u = v)
    (hlev : ∀ r ∈ L.faces, (∃ a ∈ r, a ∈ P) → (∃ b ∈ r, b ∉ P) →
      vertexMap L (setValue P) (c r) = 1 / 2)
    (hp : p ∈ P) {y : E}
    (hy : y ∈ (upperLink L c hc {p}).space) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    vertexMap L (setValue P) (p + u • (y - p)) = 1 - u / 2 := by
  rw [space_upperLink hc] at hy
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc hy
  obtain ⟨t, ht, hle⟩ := hC.exists_top (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
  have hpt : p ∈ t := Finset.singleton_subset_iff.1 (hCS ht).1
  have hval : ∀ r ∈ C, vertexMap L (setValue P) (c r) = 1 / 2 := fun r hr ↦ by
    obtain ⟨b, hb, hbp⟩ := Finset.exists_of_ssubset (hCS hr)
    refine hlev r (hC.1 r hr) ⟨p, Finset.singleton_subset_iff.1 (hCS hr).1, hp⟩ ⟨b, hb, fun hbP ↦
      hbp (Finset.mem_singleton.2 (hsep b hbP p hp (L.down_closed (hC.1 r hr) ?_
        (Finset.insert_nonempty _ _))))⟩
    exact Finset.insert_subset hb (hCS hr).1
  obtain ⟨g, hg⟩ := exists_affine_interpolation (L.indep (hC.1 t ht)) (setValue P)
  have hmemr : ∀ r ∈ C, c r ∈ convexHull ℝ (t : Set E) := fun r hr ↦
    convexHull_mono (Finset.coe_subset.2 (hle r hr))
      (openFace_subset_convexHull r (hc r (hC.1 r hr)))
  have hmem : ∑ r ∈ C, l r • c r ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun r _ ↦ hl r) hl1 hmemr
  have hgy : g (∑ r ∈ C, l r • c r) = 1 / 2 := by
    rw [affine_map_finsetSum g C hl1, Finset.sum_congr rfl fun r hr ↦ by
      rw [← vertexMap_eq_affine (hC.1 t ht) (hmemr r hr) hg, hval r hr], ← Finset.sum_smul, hl1,
      one_smul]
  have hpmem := subset_convexHull ℝ (t : Set E) hpt
  rw [vertexMap_eq_affine (hC.1 t ht) ((convex_convexHull ℝ _).add_smul_sub_mem hpmem hmem hu) hg]
  have hcombo := Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] ℝ)) (x := p)
    (y := ∑ r ∈ C, l r • c r) (show (1 - u) + u = 1 by ring)
  simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at hcombo
  rw [show p + u • ((∑ r ∈ C, l r • c r) - p) = (1 - u) • p + u • ∑ r ∈ C, l r • c r by module,
    hcombo, hgy, hg p hpt]
  simp [setValue, hp]
  ring

/-- **All cells.**  A bijection that keeps marked vertices, their cells and bases is the top of a
family of such bijections whose bottom keeps the levels in the cells. -/
theorem exists_conedFamily (hL : L.faces.Finite) (hc : IsCentreMap L c)
    (hP : ∀ p ∈ P, ({p} : Finset E) ∈ L.faces)
    (hsep : ∀ u ∈ P, ∀ v ∈ P, ({u, v} : Finset E) ∈ L.faces → u = v)
    (hne : ∀ p ∈ P, (upperLink L c hc {p}).space.Nonempty)
    (hlev : ∀ r ∈ L.faces, (∃ a ∈ r, a ∈ P) → (∃ b ∈ r, b ∉ P) →
      vertexMap L (setValue P) (c r) = 1 / 2)
    {ψ : E → E} (hψ : IsPiecewiseAffineBijOn ψ L.space L.space) (hψP : ∀ p ∈ P, ψ p = p)
    (hψD : ∀ p ∈ P, ψ '' dualCell L c {p} = dualCell L c {p})
    (hψB : ∀ p ∈ P, ψ '' (upperLink L c hc {p}).space = (upperLink L c hc {p}).space) :
    ∃ H : E × ℝ → E, IsFamily L.space H ∧ (∀ x ∈ L.space, H (x, 1) = ψ x) ∧
      (∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, H (p, t) = p ∧
        (fun x ↦ H (x, t)) '' dualCell L c {p} = dualCell L c {p}) ∧
      ∀ x ∈ derivedNhd L c P,
        vertexMap L (setValue P) (H (x, 0)) = vertexMap L (setValue P) x := by
  classical
  have hPfin : P.Finite := (hL.biUnion fun s _ ↦ s.finite_toSet).subset fun p hp ↦
    mem_biUnion (hP p hp) (Finset.mem_coe.2 (Finset.mem_singleton_self p))
  have hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (dualCell L c {p}) (dualCell L c {q}) :=
    fun p hp q hq h ↦ disjoint_dualCell hc fun he ↦ h (hsep p hp q hq he)
  have hD : ∀ p ∈ P, dualCell L c {p} = coneOver p (upperLink L c hc {p}).space := fun p hp ↦ by
    rw [dualCell_eq_coneOver (hc := hc) (hP p hp) (hne p hp), hc.apply_singleton (hP p hp)]
  have hsubS : ∀ p, dualCell L c {p} ⊆ L.space := fun _ ↦ dualCell_subset_space hc
  have hcone : ∀ p ∈ P, ∃ H : E × ℝ → E, IsFamily (dualCell L c {p}) H ∧
      (∀ x ∈ dualCell L c {p}, H (x, 1) = ψ x) ∧
      (∀ x ∈ (upperLink L c hc {p}).space, ∀ t ∈ Icc (0 : ℝ) 1, H (x, t) = ψ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (p, t) = p) ∧
      ∀ y ∈ (upperLink L c hc {p}).space, ∀ u ∈ Icc (0 : ℝ) 1,
        H (p + u • (y - p), 0) = p + u • (ψ y - p) := fun p hp ↦ by
    have hrad := isRadialBase_upperLink (hc := hc) (hP p hp)
    rw [hc.apply_singleton (hP p hp)] at hrad
    have hsub : (upperLink L c hc {p}).space ⊆ dualCell L c {p} := space_upperLink_subset
    have hψp : IsPiecewiseAffineBijOn ψ (dualCell L c {p}) (dualCell L c {p}) :=
      ⟨hψ.isPiecewiseAffineOn.mono (hsubS p), by
        have h := (hψ.bijOn.injOn.mono (hsubS p)).bijOn_image
        rwa [hψD p hp] at h⟩
    have hψb : BijOn ψ (upperLink L c hc {p}).space (upperLink L c hc {p}).space := by
      have h := (hψp.bijOn.injOn.mono hsub).bijOn_image
      rwa [hψB p hp] at h
    rw [hD p hp] at hψp ⊢
    exact exists_levelCone hrad ⟨_, finite_upperLink hL, rfl⟩
      (hD p hp ▸ isCompactPolyhedron_dualCell hL) (hne p hp) hψp hψb (hψP p hp)
  choose! G hG hGtop hGrim hGp hGrad using hcone
  let H : E × ℝ → E := fun z ↦
    if h : ∃ p ∈ P, z.1 ∈ dualCell L c {p} then G h.choose z else ψ z.1
  have hHin : ∀ p ∈ P, ∀ x ∈ dualCell L c {p}, ∀ t, H (x, t) = G p (x, t) := fun p hp x hx t ↦ by
    have h : ∃ q ∈ P, x ∈ dualCell L c {q} := ⟨p, hp, hx⟩
    simp only [H, dif_pos h]
    congr 1
    by_contra hq
    exact disjoint_left.1 (hdisj _ h.choose_spec.1 p hp hq) h.choose_spec.2 hx
  -- outside the open cells
  set R := derivedNhd L c Pᶜ with hR
  have hmeet : ∀ p ∈ P, dualCell L c {p} ∩ R ⊆ (upperLink L c hc {p}).space := by
    rintro p hp y ⟨hy, hyR⟩
    obtain ⟨C, hC, -, ⟨q, hq, hCq⟩, hyC⟩ := mem_derivedNhd.1 hyR
    have hy' : y ∈ Canon.GluingSpines.chainSet L c {r | {p} ⊆ r} ∩
        Canon.GluingSpines.chainSet L c {r | q ∈ r} :=
      ⟨dualCell_eq_chainSet.subset hy, mem_iUnion₂.2 ⟨C, ⟨hC, hCq⟩, hyC⟩⟩
    rw [chainSet_inter hc] at hy'
    rw [space_upperLink hc]
    refine chainSet_mono (fun r hr ↦ ?_) hy'
    refine (show ({p} : Finset E) ⊆ r from hr.1).ssubset_of_ne fun h ↦ hq ?_
    have hqr : q ∈ r := hr.2
    rw [← h, Finset.mem_singleton] at hqr
    exact hqr ▸ hp
  have hHR : ∀ x ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, H (x, t) = ψ x := fun x hx t ht ↦ by
    simp only [H]
    split_ifs with h
    · exact hGrim _ h.choose_spec.1 x (hmeet _ h.choose_spec.1 ⟨h.choose_spec.2, hx⟩) t ht
    · rfl
  have hcov : ∀ x ∈ L.space, x ∈ R ∨ ∃ p ∈ P, x ∈ dualCell L c {p} := fun x hx ↦ by
    rw [← derivedNhd_union_compl (V := P) hc] at hx
    refine hx.symm.imp id fun h ↦ ?_
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
    exact ⟨p, hp, h⟩
  have hlevel : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1,
      BijOn (fun x ↦ H (x, t)) (dualCell L c {p}) (dualCell L c {p}) := fun p hp t ht ↦
    ((hG p hp).bijOn_level ht).congr fun x hx ↦ (hHin p hp x hx t).symm
  have hψoff : ∀ p ∈ P, ∀ x ∈ L.space, ψ x ∈ dualCell L c {p} → x ∈ dualCell L c {p} :=
    fun p hp x hx h ↦ by
      rw [← hψD p hp] at h
      obtain ⟨y, hy, he⟩ := h
      exact hψ.bijOn.injOn (hsubS p hy) hx he ▸ hy
  have hfam : IsFamily L.space H := by
    refine .of_levels ?_ fun t ht ↦ ⟨fun x hx ↦ ?_, fun x hx y hy he ↦ ?_, fun y hy ↦ ?_⟩
    · let s : Option hPfin.toFinset → Set (E × ℝ) := fun o ↦ (o.elim R fun p ↦
        dualCell L c {(p : E)}) ×ˢ Icc (0 : ℝ) 1
      refine isPiecewiseAffineOn_of_finite_cover (s := s) (fun o ↦ ?_) (fun z hz ↦ ?_) fun o ↦ ?_
      · cases o
        · exact ((isCompact_of_isCompactPolyhedron (isCompactPolyhedron_derivedNhd hL)).prod
          isCompact_Icc).isClosed
        · exact ((isCompact_of_isCompactPolyhedron (isCompactPolyhedron_dualCell hL)).prod
          isCompact_Icc).isClosed
      · rcases hcov z.1 hz.1 with h | ⟨p, hp, h⟩
        · exact mem_iUnion.2 ⟨none, h, hz.2⟩
        · exact mem_iUnion.2 ⟨some ⟨p, hPfin.mem_toFinset.2 hp⟩, h, hz.2⟩
      · cases o with
        | none =>
          exact ((hψ.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun z hz ↦ hz.1.1).congr
              fun z hz ↦ hHR z.1 hz.2.1 z.2 hz.2.2)
        | some p =>
          have hp := hPfin.mem_toFinset.1 p.2
          exact ((hG p hp).isPiecewiseAffineOn.mono inter_subset_right).congr
            fun z hz ↦ hHin p hp z.1 hz.2.1 z.2
    · rcases hcov x hx with h | ⟨p, hp, h⟩
      · show H (x, t) ∈ L.space
        rw [hHR x h t ht]; exact hψ.bijOn.mapsTo hx
      · exact hsubS p ((hlevel p hp t ht).mapsTo h)
    · dsimp only at he
      have main : ∀ a ∈ L.space, ∀ b ∈ L.space, H (a, t) = H (b, t) →
          ∀ p ∈ P, a ∈ dualCell L c {p} → a = b := fun a ha b hb he p hp hap ↦ by
        refine (hlevel p hp t ht).injOn hap ?_ he
        rcases hcov b hb with hbR | ⟨q, hq, hbq⟩
        · refine hψoff p hp b hb ?_
          rw [← hHR b hbR t ht, ← he]
          exact (hlevel p hp t ht).mapsTo hap
        · obtain rfl : q = p := by
            by_contra h
            exact disjoint_left.1 (hdisj q hq p hp h) ((hlevel q hq t ht).mapsTo hbq)
              (by simpa only [← he] using (hlevel p hp t ht).mapsTo hap)
          exact hbq
      rcases hcov x hx with hxR | ⟨p, hp, hxp⟩
      · rcases hcov y hy with hyR | ⟨p, hp, hyp⟩
        · exact hψ.bijOn.injOn hx hy (by rw [← hHR x hxR t ht, he, hHR y hyR t ht])
        · exact (main y hy x hx he.symm p hp hyp).symm
      · exact main x hx y hy he p hp hxp
    · obtain ⟨x, hx, rfl⟩ := hψ.bijOn.surjOn hy
      rcases hcov x hx with h | ⟨p, hp, h⟩
      · exact ⟨x, hx, hHR x h t ht⟩
      · obtain ⟨z, hz, he⟩ := (hlevel p hp t ht).surjOn (hψD p hp ▸ mem_image_of_mem ψ h)
        exact ⟨z, hsubS p hz, he⟩
  refine ⟨H, hfam, fun x hx ↦ ?_, fun p hp t ht ↦ ⟨?_, (hlevel p hp t ht).image_eq⟩,
    fun x hx ↦ ?_⟩
  · rcases hcov x hx with h | ⟨p, hp, h⟩
    · exact hHR x h 1 (by simp)
    · rw [hHin p hp x h 1]; exact hGtop p hp x h
  · have hmem : p ∈ dualCell L c {p} := by
      simpa [hc.apply_singleton (hP p hp)] using centre_mem_dualCell (c := c) (hP p hp)
    rw [hHin p hp p hmem t]
    exact hGp p hp t ht
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    rw [hD p hp] at hxp
    obtain ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩ := hxp
    have hψy : ψ y ∈ (upperLink L c hc {p}).space := hψB p hp ▸ mem_image_of_mem ψ hy
    rw [hHin p hp _ (hD p hp ▸ ⟨(y, u), ⟨hy, hu⟩, rfl⟩) 0, hGrad p hp y hy u hu,
      vertexMap_radius hc hsep hlev hp hy hu,
      vertexMap_radius hc hsep hlev hp hψy hu]

end HandleCalculus
