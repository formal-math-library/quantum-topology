/-
The triangles at a corner of a region seen in its chart.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SectorChart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SheetCoords
import Canon.Lemmas.HandleCalculus.LineField.Proofs.TriangleSums

/-!
# The triangles at a corner

In the chart of a corner of a region cut open the coordinate is affine on the copies of the
triangles there, the small triangles of the cell of the corner turn positively, and an edge at
the corner in two triangles leads out of one and into the other.

## Main definitions

* `Canon.ShadowRow.cornerTriangles`: the triangles with a given corner.
* `Canon.ShadowRow.cornerMap`: the plane point of the frame, times the scale.

## Main results

* `Canon.ShadowRow.IsSetting.exists_affine_cornerMap`: affine on each triangle.
* `Canon.ShadowRow.IsSetting.cellTriangle_det_pos`: the small triangles turn positively.
* `Canon.ShadowRow.exists_other_listing`: the triangle across an edge.
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {t₀ t₁ t : Finset E}
  {hS : IsSpineComplex (restrict K X)} {ε : (restrict K X).RegionOrientation}

open Classical in
/-- The triangles with the corner of `t₁` at `v`. -/
def cornerTriangles (hS : IsSpineComplex (restrict K X)) (t₀ t₁ : Finset E) (v : E) :
    Finset (Finset E) :=
  (sheet hS t₀).filter fun t => v ∈ t ∧ cornerLift hS t₀ t v = cornerLift hS t₀ t₁ v

/-- Membership. -/
theorem mem_cornerTriangles : t ∈ cornerTriangles hS t₀ t₁ v ↔
    t ∈ sheet hS t₀ ∧ v ∈ t ∧ cornerLift hS t₀ t v = cornerLift hS t₀ t₁ v := by
  simp [cornerTriangles]

/-- The plane point in a frame of the image of a point of the cut-open sheet, times the scale. -/
def cornerMap (hS : IsSpineComplex (restrict K X)) (t₀ : Finset E) (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
    (G : (Fin 4 → ℝ) → E) (y : SheetSpace hS t₀) : ℂ :=
  modelScale • LineField.planeCoord (cornerCoord A G (sheetProj hS t₀ y))

/-- The determinant of a corner and two combinations of a triangle. -/
theorem triangleDet_comb (a b c : ℂ) {p q r p' q' r' : ℝ} (h : p + q + r = 1)
    (h' : p' + q' + r' = 1) :
    Complex.triangleDet a (p • a + q • b + r • c) (p' • a + q' • b + r' • c) =
      (q * r' - r * q') * Complex.triangleDet a b c := by
  obtain rfl : p = 1 - q - r := by linarith
  obtain rfl : p' = 1 - q' - r' := by linarith
  simp only [Complex.triangleDet_eq, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- An affine map keeps a combination of three points. -/
theorem map_comb {V : Type*} [AddCommGroup V] [Module ℝ V] (ψ : V →ᵃ[ℝ] ℂ) (x y z : V)
    {a b c : ℝ} (h : a + b + c = 1) :
    ψ (a • x + b • y + c • z) = a • ψ x + b • ψ y + c • ψ z := by
  obtain rfl : a = 1 - b - c := by linarith
  rw [ψ.decomp]
  simp only [Pi.add_apply, map_add, map_smul, smul_add]
  module

variable (h : IsSetting oW X T K g) (ht₁ : t₁ ∈ sheet hS t₀) (hv : v ∈ t₁)

include h ht₁ hv

omit h in
/-- The triangles at a corner lie on one arc. -/
theorem arcLinked_of_mem_cornerTriangles (ht : t ∈ cornerTriangles hS t₀ t₁ v) :
    ArcLinked (linkEdges hS.finite v) (t₁.erase v) (t.erase v) := by
  obtain ⟨hts, hvt, he⟩ := mem_cornerTriangles.1 ht
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 hts
  exact (corner_eq_iff htf ht3 hvt).1 ((cornerLift_eq_iff ht₁ hv hts hvt).1 he.symm)

omit h ht₁ hv in
/-- A triangle on an edge of two triangles at the corner has the corner too. -/
theorem mem_cornerTriangles_of_edge {t' : Finset E} {z : E} (hz : z ≠ v)
    (ht : t ∈ cornerTriangles hS t₀ t₁ v) (ht' : t' ∈ trianglesAt hS.finite ({v, z} : Finset E))
    (htz : t ∈ trianglesAt hS.finite ({v, z} : Finset E))
    (h2 : (trianglesAt hS.finite ({v, z} : Finset E)).card = 2) :
    t' ∈ cornerTriangles hS t₀ t₁ v ∧
      ∀ x ∈ ({v, z} : Finset E), cornerLift hS t₀ t x = cornerLift hS t₀ t' x := by
  obtain ⟨hts, hvt, he⟩ := mem_cornerTriangles.1 ht
  obtain ⟨⟨htf, ht3⟩, hsub⟩ := (mem_trianglesAt _).1 htz
  obtain ⟨⟨htf', ht3'⟩, hsub'⟩ := (mem_trianglesAt _).1 ht'
  have harc := arcLinked_of_card_two hS htz ht' hz h2
  have hvt' : v ∈ t' := hsub' (Finset.mem_insert_self v _)
  have hts' : t' ∈ sheet hS t₀ := mem_sheet_of_linked hts (linked_of_arcLinked hS hvt hvt' harc)
    htf' ht3'
  have hall : ∀ x ∈ ({v, z} : Finset E), cornerLift hS t₀ t x = cornerLift hS t₀ t' x :=
    fun x hx => lift_eq_of_arcLinked htf ht3 htf' ht3' hvt hvt' harc (hsub hx) (hsub' hx)
  exact ⟨mem_cornerTriangles.2 ⟨hts', hvt', (hall v (Finset.mem_insert_self v _)).symm.trans he⟩,
    hall⟩

omit h ht₁ hv in
/-- **The triangle across an edge at the corner** has the edge the other way round. -/
theorem exists_other_listing
    {q : Fin 3 → E} {z : E} (ht : t ∈ cornerTriangles hS t₀ t₁ v)
    (hq : (restrict K X).IsOrderedFace q) (hqt : Finset.univ.image q = t) (hqε : ε.toFun q = 1)
    (hq0 : q 0 = v) (hz : z = q 1 ∨ z = q 2)
    (h2 : (trianglesAt hS.finite ({v, z} : Finset E)).card = 2) :
    ∃ t' ∈ cornerTriangles hS t₀ t₁ v, t' ≠ t ∧ ∀ q', (restrict K X).IsOrderedFace q' →
      Finset.univ.image q' = t' → ε.toFun q' = 1 → q' 0 = v →
        (z = q 1 → q' 2 = z) ∧ (z = q 2 → q' 1 = z) := by
  obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 hts
  have hmem : ∀ i, q i ∈ t := fun i => hqt ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hzv : z ≠ v := fun e => by
    rcases hz with hz | hz <;>
      exact absurd (hq.1 ((e.symm.trans hz).symm.trans hq0.symm)) (by decide)
  have hzt : z ∈ t := by rcases hz with rfl | rfl <;> exact hmem _
  have htat : t ∈ trianglesAt hS.finite ({v, z} : Finset E) :=
    (mem_trianglesAt _).2 ⟨⟨htf, ht3⟩, Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hzt)⟩
  obtain ⟨t', ht', hne⟩ := Finset.exists_mem_ne
    (show 1 < (trianglesAt hS.finite ({v, z} : Finset E)).card by omega) t
  obtain ⟨⟨htf', ht3'⟩, hsub'⟩ := (mem_trianglesAt _).1 ht'
  refine ⟨t', (mem_cornerTriangles_of_edge hzv ht ht' htat h2).1, hne,
    fun q' hq' hq't hq'ε hq'0 => ?_⟩
  -- the orientation is opposite across the edge
  have key : ∀ {a b : E} {r r' : Fin 3 → E}, (restrict K X).IsOrderedFace r →
      (restrict K X).IsOrderedFace r' → ε.toFun r = 1 → ε.toFun r' = 1 → r 1 = r' 1 → r 2 = r' 2 →
      r 0 = a → r' 0 = b → a ≠ b → ({r 1, r 2} : Finset E) = {v, z} → False := by
    intro a b r r' hr hr' hε hε' e1 e2 ea eb hab hedge
    have e : ∀ s : Fin 3 → E, ![s 0, s 1, s 2] = s := fun s => by ext i; fin_cases i <;> rfl
    have hns : ¬(restrict K X).IsSingularEdge (r 1) (r 2) :=
      not_isSingularEdge_of_card hS.finite (by rw [hedge]; exact h2)
    have := ε.opposite (r 0) (r' 0) (r 1) (r 2) (by rw [ea, eb]; exact hab) hns
      (by rw [e]; exact hr) (by rw [e1, e2, e]; exact hr')
    rw [e r, hε, e1, e2, e r', hε'] at this
    norm_num at this
  have hrot : ∀ {s : Fin 3 → E}, (restrict K X).IsOrderedFace s → ∀ π : Equiv.Perm (Fin 3),
      Equiv.Perm.sign π = 1 → (restrict K X).IsOrderedFace (s ∘ π) ∧
        ε.toFun (s ∘ π) = ε.toFun s := fun {s} hs π hπ =>
    ⟨⟨hs.1.comp π.injective, by rw [← Finset.image_image, Finset.image_univ_equiv]; exact hs.2⟩,
      by rw [ε.toFun_comp_perm, hπ]; simp⟩
  have hzq' : q' 1 = z ∨ q' 2 = z := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hq't ▸ hsub' (by simp : z ∈ ({v, z} : Finset E)))
    fin_cases i
    · exact absurd (hi.symm.trans hq'0) hzv
    · exact .inl hi
    · exact .inr hi
  have htri : ∀ {s : Fin 3 → E} {u : Finset E}, Finset.univ.image s = u → u = {s 0, s 1, s 2} :=
    fun {s u} e => by rw [← e]; ext; simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨fun hz1 => hzq'.resolve_left fun e => ?_, fun hz2 => hzq'.resolve_right fun e => ?_⟩
  · -- both listings would leave `v` towards `z`
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 2 1
    obtain ⟨h1, h1'⟩ := hrot hq π (by decide)
    obtain ⟨h2', h2''⟩ := hrot hq' π (by decide)
    refine key h1 h2' (h1'.trans hqε) (h2''.trans hq'ε) ?_ ?_ (a := q 2) (b := q' 2) ?_ ?_
      (fun e' => hne ?_) ?_
    all_goals try simp [π, Equiv.swap_apply_of_ne_of_ne, hq0, hq'0, e, ← hz1]
    rw [htri hq't, htri hqt, hq'0, hq0, e, ← hz1, e']
  · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    obtain ⟨h1, h1'⟩ := hrot hq π (by decide)
    obtain ⟨h2', h2''⟩ := hrot hq' π (by decide)
    refine key h1 h2' (h1'.trans hqε) (h2''.trans hq'ε) ?_ ?_ (a := q 1) (b := q' 1) ?_ ?_
      (fun e' => hne ?_) ?_
    all_goals try simp [π, Equiv.swap_apply_of_ne_of_ne, hq0, hq'0, e, ← hz2, Finset.pair_comm]
    rw [htri hq't, htri hqt, hq'0, hq0, e, ← hz2, e']

variable [FiniteDimensional ℝ E]

omit ht₁ hv in
/-- **The plane point is affine on the copies of the triangles.** -/
theorem IsSetting.exists_affine_cornerMap (ht : t ∈ cornerTriangles hS t₀ t₁ v) :
    ∃ ψ : SheetSpace hS t₀ →ᵃ[ℝ] ℂ, EqOn (cornerMap hS t₀ A (g v)) ψ
      (convexHull ℝ ((t.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _)) := by
  obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
  have htf := (mem_sheet.1 hts).1.1
  have hvX : v ∈ X := htf.2 hvt
  obtain ⟨a, ha⟩ := h.exists_affine_cornerCoord hvX A htf.1
    (h.convexHull_subset_image hvX htf.1 (subset_convexHull ℝ _ (Finset.mem_coe.2 hvt)))
  refine ⟨(modelScale • planeLinear).toAffineMap.comp (a.comp (sheetProj hS t₀).toAffineMap),
    fun y hy => ?_⟩
  show modelScale • LineField.planeCoord (cornerCoord A (g v) (sheetProj hS t₀ y)) =
    modelScale • planeLinear (a (sheetProj hS t₀ y))
  rw [ha (eq_vertexMap_of_mem hts subset_rfl hy).1, planeLinear_apply]

variable (hF : IsSectorFrame hS ε (g v) κ A v t₁)

include hF

omit h [FiniteDimensional ℝ E] in
/-- The corner's listing turns positively. -/
theorem cornerMap_det_pos {q : Fin 3 → E} (ht : t ∈ cornerTriangles hS t₀ t₁ v)
    (hq : (restrict K X).IsOrderedFace q) (hqt : Finset.univ.image q = t) (hqε : ε.toFun q = 1) :
    0 < Complex.triangleDet (cornerMap hS t₀ A (g v) (cornerLift hS t₀ t (q 0)))
      (cornerMap hS t₀ A (g v) (cornerLift hS t₀ t (q 1)))
      (cornerMap hS t₀ A (g v) (cornerLift hS t₀ t (q 2))) := by
  obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 hts
  have hpos := (hF t htf ht3 hvt (arcLinked_of_mem_cornerTriangles ht₁ hv ht) q hq hqt hqε).turn_pos
  have hmem : ∀ i, q i ∈ t := fun i => hqt ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hsq : ∀ a b c : ℂ, Complex.triangleDet (modelScale • a) (modelScale • b) (modelScale • c) =
      modelScale ^ 2 * sheetTurn a b c := fun a b c => by
    simp [Complex.triangleDet_eq, sheetTurn]
    ring
  simp only [cornerMap, sheetProj_cornerLift hts (hmem _), hsq]
  exact mul_pos (pow_pos modelScale_pos 2) hpos

/-- **The small triangles turn positively.** -/
theorem IsSetting.cellTriangle_det_pos {μ : Fin (sheetCorners hS t₀).card → ℝ}
    (hμ : ∀ i, 0 < μ i) {q : Fin 3 → E} (ht : t ∈ cornerTriangles hS t₀ t₁ v)
    (hq : (restrict K X).IsOrderedFace q) (hqt : Finset.univ.image q = t) (hqε : ε.toFun q = 1)
    (hq0 : q 0 = v) :
    0 < Complex.triangleDet (cornerMap hS t₀ A (g v) (cornerLift hS t₀ t v))
        (cornerMap hS t₀ A (g v) (sheetMark hS t₀ μ t {v, q 1}))
        (cornerMap hS t₀ A (g v) (sheetMark hS t₀ μ t t)) ∧
      0 < Complex.triangleDet (cornerMap hS t₀ A (g v) (cornerLift hS t₀ t v))
        (cornerMap hS t₀ A (g v) (sheetMark hS t₀ μ t t))
        (cornerMap hS t₀ A (g v) (sheetMark hS t₀ μ t {q 2, v})) := by
  classical
  obtain ⟨hts, -, -⟩ := mem_cornerTriangles.1 ht
  obtain ⟨ψ, hψ⟩ := h.exists_affine_cornerMap (A := A) ht
  have hD := cornerMap_det_pos ht₁ hv hF ht hq hqt hqε
  have hmem : ∀ i, q i ∈ t := fun i => hqt ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  obtain ⟨ι, hι, hinj⟩ := exists_cornerIndices hts (hmem 0)
  set k := fun i => ι (q i)
  have hk : ∀ i, cornerLift hS t₀ t (q i) = Pi.single (k i) 1 := fun i => hι _ (hmem i)
  have hqi : ∀ i, ι (q i) = k i := fun _ => rfl
  have hk3 : k 0 ≠ k 1 ∧ k 0 ≠ k 2 ∧ k 1 ≠ k 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> exact fun e => hq.1.ne (by decide) (hinj (hmem _) (hmem _) e)
  have hI : t.image ι = {k 0, k 1, k 2} := by
    rw [← hqt, Finset.image_image]
    ext j
    simp [Fin.exists_fin_succ, hqi, eq_comm]
  have hcomb : ∀ a b c : ℝ, a + b + c = 1 →
      ψ (a • Pi.single (k 0) 1 + b • Pi.single (k 1) 1 + c • Pi.single (k 2) 1) =
        a • ψ (Pi.single (k 0) 1) + b • ψ (Pi.single (k 1) 1) + c • ψ (Pi.single (k 2) 1) :=
    fun a b c => map_comb ψ _ _ _
  have hsing : ∀ i, ψ (Pi.single (k i) 1) = cornerMap hS t₀ A (g v) (cornerLift hS t₀ t (q i)) :=
    fun i => by
      rw [hk i]
      exact (hψ (subset_convexHull ℝ _ (Finset.mem_coe.2
        (hk i ▸ Finset.mem_image_of_mem _ (hmem i))))).symm
  have hmarkv : ∀ {u : Finset E}, u ⊆ t → u.Nonempty →
      cornerMap hS t₀ A (g v) (sheetMark hS t₀ μ t u) = ψ (cellMark μ (u.image ι)) := by
    intro u hu hne
    rw [← copyIndices_eq hu hι]
    exact hψ (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hu))
      (openFace_subset_convexHull _ (sheetMark_mem_openFace hμ hu hne hι)))
  have h0 := hμ (k 0); have h1 := hμ (k 1); have h2 := hμ (k 2)
  have hS3 : ∑ j ∈ ({k 0, k 1, k 2} : Finset _), μ j = μ (k 0) + μ (k 1) + μ (k 2) := by
    rw [Finset.sum_insert (by simp [hk3.1, hk3.2.1]), Finset.sum_pair hk3.2.2, ← add_assoc]
  have hm1 : cellMark μ {k 0, k 1} = (μ (k 0) / (μ (k 0) + μ (k 1))) • Pi.single (k 0) (1 : ℝ) +
      (μ (k 1) / (μ (k 0) + μ (k 1))) • Pi.single (k 1) 1 + (0 : ℝ) • Pi.single (k 2) 1 := by
    funext j
    rcases eq_or_ne j (k 0) with rfl | e0
    · simp [cellMark, Finset.sum_pair hk3.1, hk3.1]
    rcases eq_or_ne j (k 1) with rfl | e1
    · simp [cellMark, Finset.sum_pair hk3.1, hk3.1.symm]
    · simp [cellMark, e0, e1]
  have hm2 : cellMark μ {k 2, k 0} = (μ (k 0) / (μ (k 0) + μ (k 2))) • Pi.single (k 0) (1 : ℝ) +
      (0 : ℝ) • Pi.single (k 1) 1 + (μ (k 2) / (μ (k 0) + μ (k 2))) • Pi.single (k 2) 1 := by
    funext j
    rcases eq_or_ne j (k 0) with rfl | e0
    · simp [cellMark, Finset.sum_pair hk3.2.1.symm, hk3.2.1, add_comm]
    rcases eq_or_ne j (k 2) with rfl | e1
    · simp [cellMark, Finset.sum_pair hk3.2.1.symm, hk3.2.1.symm, add_comm]
    · simp [cellMark, e0, e1]
  have hmc : cellMark μ {k 0, k 1, k 2} =
      (μ (k 0) / (μ (k 0) + μ (k 1) + μ (k 2))) • Pi.single (k 0) (1 : ℝ) +
      (μ (k 1) / (μ (k 0) + μ (k 1) + μ (k 2))) • Pi.single (k 1) 1 +
      (μ (k 2) / (μ (k 0) + μ (k 1) + μ (k 2))) • Pi.single (k 2) 1 := by
    funext j
    rcases eq_or_ne j (k 0) with rfl | e0
    · simp [cellMark, hS3, hk3.1, hk3.2.1]
    rcases eq_or_ne j (k 1) with rfl | e1
    · simp [cellMark, hS3, hk3.1.symm, hk3.2.2]
    rcases eq_or_ne j (k 2) with rfl | e2
    · simp [cellMark, hS3, hk3.2.1.symm, hk3.2.2.symm]
    · simp [cellMark, e0, e1, e2]
  have e1 : μ (k 0) / (μ (k 0) + μ (k 1)) + μ (k 1) / (μ (k 0) + μ (k 1)) + 0 = 1 := by
    rw [add_zero, ← add_div, div_self (by positivity)]
  have e2 : μ (k 0) / (μ (k 0) + μ (k 2)) + 0 + μ (k 2) / (μ (k 0) + μ (k 2)) = 1 := by
    rw [add_zero, ← add_div, div_self (by positivity)]
  have e3 : μ (k 0) / (μ (k 0) + μ (k 1) + μ (k 2)) + μ (k 1) / (μ (k 0) + μ (k 1) + μ (k 2)) +
      μ (k 2) / (μ (k 0) + μ (k 1) + μ (k 2)) = 1 := by
    rw [← add_div, ← add_div, div_self (by positivity)]
  rw [hmarkv subset_rfl ⟨v, hq0 ▸ hmem 0⟩,
    hmarkv (Finset.insert_subset (hq0 ▸ hmem 0) (Finset.singleton_subset_iff.2 (hmem 1)))
      (Finset.insert_nonempty _ _),
    hmarkv (Finset.insert_subset (hmem 2) (Finset.singleton_subset_iff.2 (hq0 ▸ hmem 0)))
      (Finset.insert_nonempty _ _), hI, Finset.image_insert, Finset.image_singleton,
    Finset.image_insert, Finset.image_singleton, show ι v = k 0 by rw [← hq0, hqi], hqi, hqi,
hm1, hm2, hmc, hcomb _ _ _ e1, hcomb _ _ _ e3, hcomb _ _ _ e2, hsing, hsing, hsing, hq0]
  rw [hq0] at hD
  constructor
  · rw [triangleDet_comb _ _ _ e1 e3, zero_mul, sub_zero]
    positivity
  · rw [triangleDet_comb _ _ _ e3 e2, mul_zero, sub_zero]
    positivity

end Canon.ShadowRow

end
