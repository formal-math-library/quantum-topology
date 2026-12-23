/-
The pushed book with a collar system in every lens.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.DoublePattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SeamFaces

/-!
# The lenses filled with collar systems

The tetrahedra of the book pushed off the lenses and, in every lens, a system on the band under
the double of its region are attached along the free faces over the regions: just after the seam
the lower sheet, just before it the upper one.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.exists_eq_of_band`: a point of a band in the pushed book.
* `FieldTheoryResults.Orbifold.IsLensFamily.eq_of_mem_two_bands`: two bands meet where nothing came apart.
* `FieldTheoryResults.Orbifold.IsLensFamily.exists_isAttached`: the collar systems are attached.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open SkeinStructure.GraphBasis (Model.openSolid)
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips rowTable slots after)
open Canon.StandardSurface (lift sign)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The coordinates of a point of a sheet in space. -/
theorem coords3_incl_sheet {g : ℕ} {u : ℝ × ℝ} (hu : 0 ≤ planeProfile g u) (c : Bool) :
    Knot.coords3 (Canon.RegularFunction.incl (lift g c u)) =
      (u.1, u.2, sign c * √(planeProfile g u)) := by
  simp [incl_sheet hu, Knot.coords3_apply]

/-- An open book map sends the end of the interval to its start at the monodromy. -/
theorem IsBookMap.apply_one {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] [T2Space M]
    {U : Set Y} {μ : Y → Y} {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)
    (hμ : Continuous μ) (p : Y) : f (p, 1) = f (μ p, 0) :=
  congrFun (Continuous.ext_on hf.dense (f.continuous.comp (continuous_id.prodMk continuous_const))
    (f.continuous.comp (hμ.prodMk continuous_const)) fun p hp =>
      (hf.eq_iff p hp _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) p

section Binding

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] [T2Space M] {U : Set Y}
  {μ : Y → Y} {f : C(Y × Icc (0 : ℝ) 1, M)} {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ}
  {H : IsLensProfile ρ χ h} {hμ : Continuous μ} (hf : IsBookMap U μ f)
  (hU : ∀ p, μ p ∈ U → p ∈ U)
include hf hU

/-- Where the height is zero the ends of the pushed interval meet. -/
theorem lensMap_one_eq_zero {p : Y} (hp : ρ (μ p) = 0) :
    lensMap H f hμ (p, 1) = lensMap H f hμ (μ p, 0) := by
  by_cases hin : p ∈ U
  · exact (lensMap_eq_iff H hμ hf hin _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl, hp⟩))
  · rw [lensMap_of_notMem H hμ hf hin, lensMap_of_notMem H hμ hf (fun h => hin (hU p h)),
      IsBookMap.apply_one hf hμ]

omit [T2Space M] hU in
/-- **Where the height is zero at the seam nothing comes apart.** -/
theorem eq_of_collapse_eq {c : C(range (lensMap H f hμ), M)}
    (hc : ∀ x, c ⟨_, mem_range_self x⟩ = f x)
    (huniq : ∀ (p : Y) (t : Icc (0 : ℝ) 1), (p ∈ U → (t : ℝ) ∈ Ioo (0 : ℝ) 1) →
      ∀ y, c y = f (p, t) → y = ⟨_, mem_range_self (p, t)⟩)
    {p : Y} (hp : ρ p = 0) {x : range (lensMap H f hμ)} (hx : x.1 = lensMap H f hμ (p, 0))
    {x' : range (lensMap H f hμ)} (e : c x' = c x) : x' = x := by
  obtain rfl : x = ⟨_, mem_range_self (p, 0)⟩ := Subtype.ext hx
  obtain ⟨⟨p', t⟩, hx'⟩ := x'.2
  obtain rfl : x' = ⟨_, mem_range_self (p', t)⟩ := Subtype.ext hx'.symm
  rw [hc, hc] at e
  by_cases hin : p ∈ U
  · rcases (hf.eq_iff p hin p' 0 t).1 e.symm with ⟨rfl, rfl⟩ | ⟨h0, -, -⟩ | ⟨-, ht, hpp⟩
    · rfl
    · exact absurd h0 zero_ne_one
    · exact Subtype.ext ((lensMap_eq_iff H hμ hf hin _ _ _).2
        (Or.inr (Or.inr ⟨rfl, ht, hpp, hp⟩))).symm
  · exact huniq p 0 (fun h => absurd h hin) _ (by rw [hc]; exact e)

end Binding

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'}
  [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K K₀ : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {m κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K m κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h)
  (hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p)))

section Surface

variable {i : ι}
  {b : C((BordismB.cylinder (atomSurface (g i)).surface).carrier, closedRounded (g i))}
include hΦ

/-- **The upper end of a band over a triangle of the region** is the triangle at an end of the
pushed interval: below just after the seam, above just before it. -/
theorem IsLensFamily.apply_top (hb : IsBand (g i) b) (x : RegionIndex (g i)) (s : Bool)
    (q : stdSimplex ℝ (Fin 3)) :
    Φ i (b (cylinderLevel (atomSurface (g i)).surface
        (⟨1, right_mem_Icc.2 zero_le_one⟩, lift (g i) s (δ i x q)))) =
      lensMap H P.bookMap hμ (if s then ((bookSchedule w).tri (bookFlips w).length
          ((bookLayering w).closing.symm (regionTri (hL.le i) x)) q, 1)
        else ((bookSchedule w).tri 0 (regionTri (hL.le i) x) q, 0)) := by
  have hnn := (hΦ.isPattern i).profile_nonneg x q
  have htop := hb.top (lift (g i) s (δ i x q))
  rw [coords3_incl_sheet hnn] at htop
  cases s
  · rw [if_neg Bool.false_ne_true, ← (hΦ.surface_mem_range H hμ i x q).1
      (by rw [neg_sq, Real.sq_sqrt hnn])]
    exact congrArg (Φ i) (Subtype.ext (htop.trans (by simp [sign])))
  · rw [if_pos rfl, ← (hΦ.surface_mem_range H hμ i x q).2 (by rw [Real.sq_sqrt hnn])]
    exact congrArg (Φ i) (Subtype.ext (htop.trans (by simp [sign])))

/-- **A point of a band in the pushed book** is the pushed point at an end of the interval over
the region, on the one or the other side. -/
theorem IsLensFamily.exists_eq_of_band
    {z : (BordismB.cylinder (atomSurface (g i)).surface).carrier}
    (hz : Φ i (b z) ∈ range (lensMap H P.bookMap hμ)) :
    ∃ x q, Φ i (b z) =
        lensMap H P.bookMap hμ ((bookSchedule w).tri 0 (regionTri (hL.le i) x) q, 0) ∨
      Φ i (b z) = lensMap H P.bookMap hμ ((bookSchedule w).tri (bookFlips w).length
        ((bookLayering w).closing.symm (regionTri (hL.le i) x)) q, 1) := by
  have hy := (hΦ.mem_range_lensMap_iff H hμ (b z)).1 hz
  obtain ⟨⟨⟨u₁, u₂, s⟩, hyc⟩, hs⟩ : ∃ y, y = b z := ⟨_, rfl⟩
  obtain ⟨x, q, e⟩ := (hΦ.isPattern i).exists_eq
    (show (u₁, u₂) ∈ closedDisc (g i) from (sq_nonneg s).trans hyc)
  obtain ⟨rfl, rfl⟩ : (δ i x q).1 = u₁ ∧ (δ i x q).2 = u₂ := by simp [e]
  rw [← hs] at hy ⊢
  have hs2 : s ^ 2 = planeProfile (g i) (δ i x q) := le_antisymm hyc (not_lt.1 hy)
  refine ⟨x, q, ?_⟩
  rcases le_total s 0 with h0 | h0
  · obtain rfl : s = -√(planeProfile (g i) (δ i x q)) := by
      rw [← hs2, Real.sqrt_sq_eq_abs, abs_of_nonpos h0, neg_neg]
    exact Or.inl ((hΦ.surface_mem_range H hμ i x q).1 hyc)
  · obtain rfl : s = √(planeProfile (g i) (δ i x q)) := by
      rw [← hs2, Real.sqrt_sq h0]
    exact Or.inr ((hΦ.surface_mem_range H hμ i x q).2 hyc)

end Surface

include hΦ in
/-- Triangles of different regions have no common point under the lenses. -/
theorem IsLensFamily.tri_ne {i k : ι} (hik : i ≠ k) (x : RegionIndex (g i))
    (x' : RegionIndex (g k)) (q q' : stdSimplex ℝ (Fin 3))
    (hp : 0 < ρ ((bookSchedule w).tri 0 (regionTri (hL.le i) x) q)) :
    (bookSchedule w).tri 0 (regionTri (hL.le i) x) q ≠
      (bookSchedule w).tri 0 (regionTri (hL.le k) x') q' := by
  intro e
  rw [hΦ.height_region] at hp
  have hin := ((hΦ.isChart i).profile_pos_iff x q).1
    (Real.sqrt_pos.1 (pos_of_mul_pos_right hp hΦ.depth_pos.le))
  refine rowPoint_notMem_regionInside w (h := hL.le i) (i := regionTri (hL.le k) x') ?_ q' ?_
  · rintro ⟨v, hv⟩
    exact hL.regionTri_ne hik v x' hv
  · exact (rowPoint_eq_of_tri_eq w e) ▸ hin

variable {b : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, closedRounded (g i))}
  (hb : ∀ i, IsBand (g i) (b i))
include hΦ

/-- **Two bands meet where nothing came apart.** -/
theorem IsLensFamily.eq_of_mem_two_bands {c : C(range (lensMap H P.bookMap hμ), V.carrier)}
    (hc : ∀ x, c ⟨_, mem_range_self x⟩ = P.bookMap x)
    (huniq : ∀ (p : page n) (t : Icc (0 : ℝ) 1), (p ∈ innerPage n → (t : ℝ) ∈ Ioo (0 : ℝ) 1) →
      ∀ y, c y = P.bookMap (p, t) → y = ⟨_, mem_range_self (p, t)⟩)
    {i k : ι} (hik : i ≠ k) {z : (BordismB.cylinder (atomSurface (g i)).surface).carrier}
    {z' : (BordismB.cylinder (atomSurface (g k)).surface).carrier}
    {x : range (lensMap H P.bookMap hμ)} (hz : Φ i (b i z) = x.1) (hz' : Φ k (b k z') = x.1)
    {x' : range (lensMap H P.bookMap hμ)} (e : c x' = c x) : x' = x := by
  have hf := P.isBookMap_bookMap
  have hU : ∀ p, pageMonodromy w ((bookSchedule w).isotopy (1, p)) ∈ innerPage n →
      p ∈ innerPage n := fun p => (bookMonodromy_mem_innerPage_iff w p).1
  obtain ⟨u, q, hu⟩ := hΦ.exists_eq_of_band H hμ (by rw [hz]; exact x.2)
  obtain ⟨u', q', hu'⟩ := hΦ.exists_eq_of_band H hμ (by rw [hz']; exact x.2)
  rw [hz] at hu
  rw [hz'] at hu'
  have hμp := bookMonodromy_tri_end w (regionTri (hL.le i) u) q
  have hμq := bookMonodromy_tri_end w (regionTri (hL.le k) u') q'
  set p₀ := (bookSchedule w).tri 0 (regionTri (hL.le i) u) q with hp₀
  set p₁ := (bookSchedule w).tri (bookFlips w).length
    ((bookLayering w).closing.symm (regionTri (hL.le i) u)) q
  set q₀ := (bookSchedule w).tri 0 (regionTri (hL.le k) u') q' with hq₀
  set q₁ := (bookSchedule w).tri (bookFlips w).length
    ((bookLayering w).closing.symm (regionTri (hL.le k) u')) q'
  have low : ∀ p p', pageMonodromy w ((bookSchedule w).isotopy (1, p')) = p → ρ p = 0 →
      (x.1 = lensMap H P.bookMap hμ (p, 0) ∨ x.1 = lensMap H P.bookMap hμ (p', 1)) →
      x' = x := by
    intro p p' hp hp0 hx
    subst hp
    refine eq_of_collapse_eq hf hc huniq hp0 (hx.elim id fun hx => ?_) e
    exact hx.trans (lensMap_one_eq_zero hf hU hp0)
  rcases (H.height_mem p₀).1.eq_or_lt with h0 | h0
  · exact low p₀ p₁ hμp h0.symm hu
  rcases (H.height_mem q₀).1.eq_or_lt with h0' | h0'
  · exact low q₀ q₁ hμq h0'.symm hu'
  exfalso
  have hin₀ : p₀ ∈ innerPage n := tri_zero_mem_innerPage w
    (((hΦ.isChart i).profile_pos_iff u q).1 (Real.sqrt_pos.1
      (pos_of_mul_pos_right ((hΦ.height_region i u q) ▸ h0) hΦ.depth_pos.le))).2
  have hin₁ : p₁ ∈ innerPage n := hU _ (by rwa [hμp])
  refine hΦ.tri_ne hik u u' q q' h0 ?_
  rcases hu with hu | hu <;> rcases hu' with hu' | hu'
  · rcases (lensMap_eq_iff H hμ hf hin₀ _ _ _).1 (hu.symm.trans hu') with
      ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, e⟩
    · exact e
    · exact absurd e zero_ne_one
    · exact absurd e h0.ne'
  · rcases (lensMap_eq_iff H hμ hf hin₀ _ _ _).1 (hu.symm.trans hu') with
      ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, -, -, e⟩
    · exact absurd (congrArg Subtype.val e) zero_ne_one
    · exact absurd e zero_ne_one
    · exact absurd e h0.ne'
  · rcases (lensMap_eq_iff H hμ hf hin₁ _ _ _).1 (hu.symm.trans hu') with
      ⟨-, e⟩ | ⟨-, -, -, e⟩ | ⟨e, -⟩
    · exact absurd (congrArg Subtype.val e) one_ne_zero
    · exact absurd e h0'.ne'
    · exact absurd e one_ne_zero
  · rcases (lensMap_eq_iff H hμ hf hin₁ _ _ _).1 (hu.symm.trans hu') with
      ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
    · exact hμp.symm.trans ((congrArg
        (fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))) e).trans hμq)
    · exact absurd e one_ne_zero
    · exact absurd e one_ne_zero

variable (href : ∀ i, 1 + g i ≤ g i + 2) (hK₀ : ∀ i, IsRegionChart (href i) (δ i) (K₀ i))

/-- The triangles of the doubles are the first triangles under the lenses, on two sides. -/
theorem IsLensFamily.exists_doubleEquiv :
    ∃ e : (Σ i, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card) ≃
        {s // 0 < ρ ((bookSchedule w).tri 0 s stdSimplex.barycenter)} × Bool,
      ∀ z, (e z).1.1 = regionTri (hL.le z.1) ((doubleIndex (g z.1)).symm z.2).1 ∧
        (e z).2 = ((doubleIndex (g z.1)).symm z.2).2 := by
  have hpos : ∀ i x,
      0 < ρ ((bookSchedule w).tri 0 (regionTri (hL.le i) x) stdSimplex.barycenter) := fun i x => by
    rw [hΦ.height_region]
    exact mul_pos hΦ.depth_pos
      (Real.sqrt_pos.2 ((hΦ.isPattern i).pos x _ Layering.barycenter_pos))
  refine ⟨Equiv.ofBijective (fun z => (⟨regionTri (hL.le z.1) ((doubleIndex (g z.1)).symm z.2).1,
      hpos _ _⟩, ((doubleIndex (g z.1)).symm z.2).2))
    ⟨fun ⟨i, x⟩ ⟨k, y⟩ e => ?_, fun ⟨⟨s, hs⟩, c⟩ => ?_⟩, fun z => ⟨rfl, rfl⟩⟩
  · have e₁ : regionTri (hL.le i) ((doubleIndex (g i)).symm x).1 =
        regionTri (hL.le k) ((doubleIndex (g k)).symm y).1 :=
      congrArg (fun z => z.1.1) e
    obtain rfl : i = k := by_contra fun hik => hL.regionTri_ne hik _ _ e₁
    exact Sigma.ext rfl (heq_of_eq ((doubleIndex (g i)).symm.injective
      (Prod.ext (regionTri_injective _ e₁) (congrArg (fun z => z.2) e))))
  · obtain ⟨i, x, hx⟩ : ∃ i x, regionTri (hL.le i) x = s := by
      by_contra hn
      exact hs.ne' (hΦ.height_other s _ fun i ⟨x, hx⟩ => hn ⟨i, x, hx⟩)
    exact ⟨⟨i, doubleIndex (g i) (x, c)⟩, by simp [hx]⟩

variable {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {η : V.carrier ≃ₜ V.carrier}
  {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap S η τ r)
  {ℓ : Fin ((bookLayering w).withHeights hh).flips →
    C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := (bookLayering w).withHeights hh) P.isBookMap_bookMap η ℓ)
include hT hℓ

/-- Two seam faces that came apart are at one triangle. -/
theorem IsLensFamily.seamFace_same {a a' : Fin (bookLayering w).flips × Fin 4}
    {i k : ι} {x : RegionIndex (g i)} {x' : RegionIndex (g k)} {s s' : Bool}
    (ha : IsSeamFace ((bookLayering w).withHeights hh) a (regionTri (hL.le i) x) s)
    (ha' : IsSeamFace ((bookLayering w).withHeights hh) a' (regionTri (hL.le k) x') s')
    {c : C(range (lensMap H P.bookMap hμ), V.carrier)}
    (hc : ∀ x, c ⟨_, mem_range_self x⟩ = P.bookMap x)
    (hm : ((((bookLayering w).withHeights hh).system P.isBookMap_bookMap).map η
      (image_empty η)).mate a = some a') : i = k := by
  have hf := P.isBookMap_bookMap
  have hρ : ∀ i, (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
        0 < ρ (((bookLayering w).withHeights hh).tri 0 i q)) ∨
      ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
        ρ (((bookLayering w).withHeights hh).tri 0 i q) = 0 := hΦ.height_pos_or
  have hbary := Layering.barycenter_pos
  -- downstairs a seam face is its first triangle at the time zero
  have down : ∀ b r s, IsSeamFace ((bookLayering w).withHeights hh) b r s →
      c (ℓ b.1 (stdSimplex.map b.2.succAbove stdSimplex.barycenter)) =
        P.bookMap (((bookLayering w).withHeights hh).tri 0 r stdSimplex.barycenter, 0) := by
    intro b r s hb
    rw [hℓ.seamFace_eq hf hT hρ hb, hc]
    cases s
    · rfl
    · refine (IsBookMap.apply_one hf hμ _).trans (congrArg (fun p => P.bookMap (p, 0)) ?_)
      exact (((bookLayering w).withHeights hh).tri_closing _ _).trans
        (by rw [Equiv.apply_symm_apply])
  have hcell := ((((bookLayering w).withHeights hh).system hf).map η (image_empty η)).cell_face
    _ _ hm stdSimplex.barycenter
  replace hcell := (down _ _ _ ha).symm.trans
    (((hℓ.collapse_eq hf hc _ _).trans hcell).trans
      ((hℓ.collapse_eq hf hc _ _).symm.trans (down _ _ _ ha')))
  rcases (hf.eq_iff _ (((bookLayering w).withHeights hh).tri_mem 0 (Nat.zero_le _) _ _ hbary)
    _ _ _).1 hcell with
    ⟨e, -⟩ | ⟨e, -, -⟩ | ⟨-, e, -⟩
  · by_contra hne
    exact hL.regionTri_ne hne _ _
      (((bookLayering w).withHeights hh).tri_eq 0 (Nat.zero_le _) _ _ _ _ hbary e).1
  · exact absurd e zero_ne_one
  · exact absurd e zero_ne_one

omit hΦ hT hℓ in
/-- **The strand at a seam face** follows the sign of the double. -/
theorem IsSeamFace.outgoing_region {a : Fin (bookLayering w).flips × Fin 4} {i : ι}
    {x : RegionIndex (g i)} {s : Bool}
    (ha : IsSeamFace ((bookLayering w).withHeights hh) a (regionTri (hL.le i) x) s) :
    ((((bookLayering w).withHeights hh).system P.isBookMap_bookMap).map η
      (image_empty η)).outgoing a = !(regionClockwise x ^^ s) := by
  refine ha.outgoing_eq.trans ?_
  rw [show ((bookLayering w).withHeights hh).rising 0 (regionTri (hL.le i) x) = regionClockwise x
    from rowTable_regionTri_snd _ _]
  cases regionClockwise x <;> cases s <;> rfl

/-- **The free faces are the triangles of the doubles.** -/
theorem IsLensFamily.exists_seamEquiv :
    ∃ att : {a // cutMate ((((bookLayering w).withHeights hh).system P.isBookMap_bookMap).map η
          (image_empty η)) ℓ a = none} ≃
        Σ i, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card,
      ∀ a, IsSeamFace ((bookLayering w).withHeights hh) a.1
        (regionTri (hL.le (att a).1) ((doubleIndex (g (att a).1)).symm (att a).2).1)
        ((doubleIndex (g (att a).1)).symm (att a).2).2 := by
  have hρ : ∀ i, (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
        0 < ρ (((bookLayering w).withHeights hh).tri 0 i q)) ∨
      ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
        ρ (((bookLayering w).withHeights hh).tri 0 i q) = 0 := hΦ.height_pos_or
  obtain ⟨att₀, hatt₀⟩ := hℓ.exists_seamFaceEquiv P.isBookMap_bookMap hT hρ
  obtain ⟨idx, hidx⟩ := hΦ.exists_doubleEquiv href hK₀
  let att : {a // cutMate ((((bookLayering w).withHeights hh).system P.isBookMap_bookMap).map η
        (image_empty η)) ℓ a = none} ≃
      Σ i, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card := att₀.trans idx.symm
  refine ⟨att, fun a => ?_⟩
  have e : idx (att a) = att₀ a := idx.apply_symm_apply (att₀ a)
  exact (congrArg₂ (IsSeamFace ((bookLayering w).withHeights hh) a.1)
    ((congrArg (fun z => z.1.1) e.symm).trans (hidx (att a)).1)
    ((congrArg (fun z => z.2) e.symm).trans (hidx (att a)).2)).mp (hatt₀ a)

/-- **A seam face upstairs is the top of a band** at its triangle of the double. -/
theorem IsLensFamily.seamFace_top {i : ι} (hbi : IsBand (g i) (b i))
    {a : Fin (bookLayering w).flips × Fin 4}
    {k : Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card}
    (ha : IsSeamFace ((bookLayering w).withHeights hh) a
      (regionTri (hL.le i) ((doubleIndex (g i)).symm k).1) ((doubleIndex (g i)).symm k).2)
    (q : stdSimplex ℝ (Fin 3)) :
    (ℓ a.1 (stdSimplex.map a.2.succAbove q)).1 =
      Φ i (b i (cylinderLevel (atomSurface (g i)).surface
      (⟨1, right_mem_Icc.2 zero_le_one⟩,
        (doublePattern (hΦ.isPattern i) (hK₀ i)).tri k q))) := by
  have hρ : ∀ i, (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
        0 < ρ (((bookLayering w).withHeights hh).tri 0 i q)) ∨
      ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
        ρ (((bookLayering w).withHeights hh).tri 0 i q) = 0 := hΦ.height_pos_or
  obtain ⟨⟨x, s⟩, rfl⟩ := (doubleIndex (g i)).surjective k
  rw [Equiv.symm_apply_apply] at ha
  rw [doublePattern_tri, hΦ.apply_top H hμ hbi, hℓ.seamFace_eq P.isBookMap_bookMap hT hρ ha]
  rfl

variable {W : BordismB A₀ A₁} {e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier}
  {j : C(W.carrier, V.carrier)} (hW : IsLensComplement Φ W e j)
  {C : ∀ i, TetraSystem (BordismB.cylinder (atomSurface (g i)).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface (g i)).surface).carrier)}
  {face : ∀ i, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card → Fin (C i).card × Fin 4}
  (hC : ∀ i, (doublePattern (hΦ.isPattern i) (hK₀ i)).IsTop (C i) (face i))

include hW hb hC

omit hT hℓ hC in
/-- Maps of the pushed book and of the bands into the complement cover it. -/
theorem IsLensFamily.cover_complement {f : C(range (lensMap H P.bookMap hμ), W.carrier)}
    {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
    (hjf : ∀ x, j (f x) = x.1) (hjβ : ∀ i z, j (β i z) = Φ i (b i z)) (v : W.carrier) :
    v ∈ range f ∨ ∃ i, v ∈ range (β i) := by
  rcases (hΦ.range_union H hμ).ge (mem_univ (j v)) with hv | hv
  · exact Or.inl ⟨⟨_, hv⟩, hW.injective (hjf _)⟩
  · obtain ⟨i, y, hy⟩ := mem_iUnion.1 hv
    have hyo : y.1 ∉ Model.openSolid (g i) := fun ho =>
      (hW.range_eq.subset (mem_range_self v) : _) (mem_iUnion.2 ⟨i, y, ho, hy⟩)
    obtain ⟨z, hz⟩ := (hb i).range_eq.ge hyo
    exact Or.inr ⟨i, z, hW.injective ((hjβ i z).trans ((congrArg (Φ i) hz).trans hy))⟩

omit hT hℓ hC hb in
/-- Two bands of the complement meet in the pushed book only. -/
theorem IsLensFamily.mem_range_of_bands {f : C(range (lensMap H P.bookMap hμ), W.carrier)}
    {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
    (hjf : ∀ x, j (f x) = x.1) (hjβ : ∀ i z, j (β i z) = Φ i (b i z)) {i k : ι} (hik : i ≠ k)
    {z : (BordismB.cylinder (atomSurface (g i)).surface).carrier}
    {z' : (BordismB.cylinder (atomSurface (g k)).surface).carrier} (e : β i z = β k z') :
    β i z ∈ range f := by
  have e' : Φ i (b i z) = Φ k (b k z') :=
    (hjβ i z).symm.trans ((congrArg j e).trans (hjβ k z'))
  have hy : (b i z).1 ∉ openRounded (g i) := fun hy => hik (hΦ.eq_of_apply_eq hy e')
  obtain ⟨p, hp⟩ := (hΦ.mem_range_lensMap_iff H hμ (b i z)).2 hy
  exact ⟨⟨_, mem_range_self p⟩, hW.injective ((hjf _).trans (hp.trans (hjβ i z).symm))⟩

/-- **The collar systems are attached** along the free faces at the seam. -/
theorem IsLensFamily.exists_isAttached :
    ∃ (c : C(range (lensMap H P.bookMap hμ), V.carrier))
      (f : C(range (lensMap H P.bookMap hμ), W.carrier))
      (β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier))
      (att : {a // cutMate ((((bookLayering w).withHeights hh).system P.isBookMap_bookMap).map η
          (image_empty η)) ℓ a = none} ≃
        Σ i, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card),
      IsAttached c ((((bookLayering w).withHeights hh).system P.isBookMap_bookMap).map η
        (image_empty η)) ℓ (fun i => doublePattern (hΦ.isPattern i) (hK₀ i)) C face f β att ∧
      (∀ x, c ⟨_, mem_range_self x⟩ = P.bookMap x) ∧
      (∀ x, j (f x) = x) ∧ (∀ i z, j (β i z) = Φ i (b i z)) ∧
      ∀ a, IsSeamFace ((bookLayering w).withHeights hh) a.1
        (regionTri (hL.le (att a).1) ((doubleIndex (g (att a).1)).symm (att a).2).1)
        ((doubleIndex (g (att a).1)).symm (att a).2).2 := by
  have hf := P.isBookMap_bookMap
  obtain ⟨c, hc, -, -, huniq⟩ := exists_lensCollapse H hμ hf
  obtain ⟨f, hjf'⟩ := hW.exists_lift ⟨Subtype.val, continuous_subtype_val⟩
    (fun x : range (lensMap H P.bookMap hμ) => by
      obtain ⟨z, hz⟩ := x.2
      show x.1 ∉ _
      rw [← hz]
      exact hΦ.lensMap_notMem_openSolid H hμ z)
  choose β hjβ' using fun i => hW.exists_lift ((Φ i).comp (b i))
    (hΦ.band_notMem_openSolid (hb i))
  have hjf : ∀ x, j (f x) = x.1 := hjf'
  have hjβ : ∀ i z, j (β i z) = Φ i (b i z) := hjβ'
  obtain ⟨att, hseam⟩ := hΦ.exists_seamEquiv H hμ href hK₀ hT hℓ
  refine ⟨c, f, β, att, ?_, hc, hjf, hjβ, hseam⟩
  exact
  { collapse := hℓ.collapse_eq hf hc
    cover := hℓ.exists_eq hf
    isGlued := fun x x' hx => P.isGlued_system hh rfl x x' (η.injective hx)
    mate_ne_none := fun a => Option.some_ne_none _
    injective := fun x y e => Subtype.ext ((hjf x).symm.trans ((congrArg j e).trans (hjf y)))
    isTop := hC
    band_injective := fun i x y e => (hb i).injective (hΦ.injective i
      ((hjβ i x).symm.trans ((congrArg j e).trans (hjβ i y))))
    attach_eq := fun a q => hW.injective ((hjf _).trans
      ((hΦ.seamFace_top H hμ href hK₀ hT hℓ (hb _) (hseam a) q).trans (hjβ _ _).symm))
    outgoing_eq := fun a => IsSeamFace.outgoing_region (hL := hL) (hseam a)
    same_band := fun a a' hm => hΦ.seamFace_same H hμ hT hℓ (hseam a) (hseam a') hc hm
    height_eq_one := fun i z x hx => ((hb i).notMem_openRounded_iff z).1
      ((hΦ.mem_range_lensMap_iff H hμ (b i z)).1
        (((hjβ i z).symm.trans ((congrArg j hx).trans (hjf x))).symm ▸ x.2))
    mem_range_of_eq := fun i k z z' hik e => hΦ.mem_range_of_bands H hμ hW hjf hjβ hik e
    single := fun i k z z' x hik hz hz' x' hx' =>
      hΦ.eq_of_mem_two_bands H hμ hc huniq hik
        ((hjβ i z).symm.trans ((congrArg j hz).trans (hjf x)))
        ((hjβ k z').symm.trans ((congrArg j hz').trans (hjf x))) hx'
    cover_join := hΦ.cover_complement H hμ hb hW hjf hjβ }

end FieldTheoryResults.Orbifold

end
