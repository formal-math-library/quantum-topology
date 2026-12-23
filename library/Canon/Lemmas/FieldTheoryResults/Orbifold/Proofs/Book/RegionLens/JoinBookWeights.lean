/-
The weights of a book with the collars of regions in its cuts.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookVertices
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.DoublePattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensPush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SeamShares
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.Weighting

/-!
# The weights of a book with collars in the cuts

A middle of an edge upstairs that did not come apart has the whole weight two from the book.  One
that came apart lies on a single band, off the rim of its surface, and has one unit from the book:
the diagonal removed just after the seam or the one created just before it.  So a band supplies
one unit off the rim and none on it, numbers that depend on its genus only.  No vertex of the
book comes apart.

## Main definitions

* `FieldTheoryResults.Orbifold.collarShare`: what a band supplies.

## Main results

* `FieldTheoryResults.Orbifold.isCentreWeighting_heightLayering`: the book as the input.
* `FieldTheoryResults.Orbifold.IsLensFamily.mappedShare_add_bands_eq_two`: the sums upstairs.
* `FieldTheoryResults.Orbifold.IsLensFamily.lift_vertex_eq`: the vertices stay single.
-/

open Set Function Filter Topology
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookLayering bookFlips rowTable after
  turnover)
open scoped Manifold ContDiff
open Relation (EqvGen)
open Canon.StandardSurface (lift incl_lift)
open Canon.RegularFunction (incl)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The third coordinate in space of a point of the surface of genus `g`. -/
def surfaceHeight {g : ℕ} (p : (atomSurface g).surface.carrier) : ℝ :=
  incl (p : Canon.HandlebodyProfile.Surface g) 2

open Classical in
/-- **What a band supplies**: one unit at the upper end off the rim, none on the rim, and below
the upper end the weight of the point. -/
def collarShare (g : ℕ) (z : (BordismB.cylinder (atomSurface g).surface).carrier) : ℕ :=
  if cylinderHeight (atomSurface g).surface z = 1 then
    if surfaceHeight (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 = 0 then 0 else 1
  else pointWeight ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) z

/-- Below the upper end a band supplies the weight of the point. -/
theorem collarShare_of_height_ne_one {g : ℕ}
    {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hz : cylinderHeight (atomSurface g).surface z ≠ 1) :
    collarShare g z =
      pointWeight ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) z :=
  if_neg hz

/-! ### Edges under gluing -/

/-- Steps carry middles of edges to middles of edges. -/
theorem exists_edgeMiddle_of_glue {Y : Type} [TopologicalSpace Y] {B : Set Y}
    {S : TetraSystem Y B} {z z' : Fin S.card × stdSimplex ℝ (Fin 4)}
    (h : EqvGen S.Glue z z') :
    (∃ a b, a < b ∧ z.2 = edgeMiddle a b) ↔ ∃ a b, a < b ∧ z'.2 = edgeMiddle a b := by
  induction h with
  | rel z z' h =>
    obtain ⟨j, j', q, -, hz, hz'⟩ := h
    have key : ∀ i i' : Fin 4,
        (∃ a b, a < b ∧ stdSimplex.map i.succAbove q = edgeMiddle a b) →
        ∃ a b, a < b ∧ stdSimplex.map i'.succAbove q = edgeMiddle a b :=
      fun i i' ⟨a, b, hab, e⟩ => by
      obtain ⟨la, lb, hl, -, -, rfl⟩ := exists_edgeMiddle_of_face hab e.symm
      exact ⟨_, _, Fin.strictMono_succAbove i' hl, map_edgeMiddle _ _ _⟩
    rw [hz, hz']
    exact ⟨key j j', key j' j⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Attached

variable {X M W : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace W] {B : Set M}
  {ι : Type} [Fintype ι] {S : ι → BordismB.ClosedOrientedManifold 2} {c : C(X, M)}
  {T : TetraSystem M B} {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
  {P : ∀ i, SurfacePattern (S i)}
  {C : ∀ i, TetraSystem (BordismB.cylinder (S i)).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier)}
  {face : ∀ i, Fin (P i).card → Fin (C i).card × Fin 4}
  {f : C(X, W)} {β : ∀ i, C((BordismB.cylinder (S i)).carrier, W)}
  {att : {a // cutMate T ℓ a = none} ≃ Σ i, Fin (P i).card}
  (hJ : IsAttached c T ℓ P C face f β att)
include hJ

/-- A middle of an edge of the joined system in the space upstairs is one upstairs. -/
theorem exists_upstairs_edgeMiddle {x : X} (hx : f x ∈ (joinSystem hJ).edgeCentres) :
    ∃ t a b, a < b ∧ ℓ t (edgeMiddle a b) = x := by
  obtain ⟨t, a, b, hab, e⟩ := (joinSystem hJ).mem_edgeCentres.1 hx
  obtain ⟨t | ⟨i, t⟩, rfl⟩ := (joinIndex T C).surjective t
  · refine ⟨t, a, b, hab, hJ.injective ?_⟩
    rw [← e]
    simp [TetraSystem.edgeCentre, joinSystem, systemOfGluing, joinCell]
  have e' : β i ((C i).edgeCentre t a b) = f x := by
    rw [← e]
    simp [TetraSystem.edgeCentre, joinSystem, systemOfGluing, joinCell]
  obtain ⟨k, q, -, hf, y, hy⟩ := exists_of_height_eq_one hJ (hJ.height_eq_one i _ x e')
  obtain ⟨a', b', hab', hq⟩ := (exists_edgeMiddle_of_glue ((hJ.isTop i).isGlued
    ((face i y).1, stdSimplex.map (face i y).2.succAbove q) (t, edgeMiddle a b) hy)).2
      ⟨a, b, hab, rfl⟩
  obtain ⟨la, lb, hl, -, -, rfl⟩ := exists_edgeMiddle_of_face hab' hq.symm
  refine ⟨k.1.1, _, _, Fin.strictMono_succAbove k.1.2 hl, hJ.injective ?_⟩
  rw [← map_edgeMiddle]
  exact hf.symm.trans e'

omit [Fintype ι] in
/-- A point of a band at a middle of an edge upstairs is a middle of an edge of the band. -/
theorem mem_edgeCentres_band {i : ι} {z : (BordismB.cylinder (S i)).carrier} {t : Fin T.card}
    {a b : Fin 4} (hab : a < b) (e : β i z = f (ℓ t (edgeMiddle a b))) :
    z ∈ (C i).edgeCentres := by
  obtain ⟨k, q, -, hf, y, hy⟩ := exists_of_height_eq_one hJ (hJ.height_eq_one i _ _ e)
  have hT : T.cell k.1.1 (stdSimplex.map k.1.2.succAbove q) = T.cell t (edgeMiddle a b) := by
    rw [← hJ.collapse, ← hJ.collapse, hJ.injective (hf.symm.trans e)]
  obtain ⟨a', b', hab', hq⟩ := (exists_edgeMiddle_of_glue (hJ.isGlued
    (k.1.1, stdSimplex.map k.1.2.succAbove q) (t, edgeMiddle a b) hT)).2 ⟨a, b, hab, rfl⟩
  obtain ⟨la, lb, hl, -, -, rfl⟩ := exists_edgeMiddle_of_face hab' hq.symm
  refine (C i).mem_edgeCentres.2
    ⟨(face i y).1, _, _, Fin.strictMono_succAbove (face i y).2 hl, Eq.trans ?_ hy⟩
  show (C i).cell _ (edgeMiddle _ _) = _
  rw [← map_edgeMiddle]

omit hJ [Fintype ι] in
open Classical in
/-- A band has its own shares at its points. -/
theorem mappedShare_band {i : ι} (hβ : Injective (β i))
    (v : Fin (C i).card → Fin 4 → Fin 4 → ℕ) (z : (BordismB.cylinder (S i)).carrier) :
    mappedShare (β i) (fun t => (C i).cell t) v (β i z) = centreShare (C i) v z :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    if_congr (and_congr_right fun _ => hβ.eq_iff) rfl rfl

open Classical in
/-- **The sums upstairs from those of the parts.**  A point upstairs that did not come apart has
the share two of a weighting downstairs; the bands there supply nothing.  One that came apart has
one unit and lies on a band that supplies one. -/
theorem mappedShare_add_eq_two (u : Fin T.card → Fin 4 → Fin 4 → ℕ)
    (v : ∀ i, Fin (C i).card → Fin 4 → Fin 4 → ℕ)
    (F : ∀ i, (BordismB.cylinder (S i)).carrier → ℕ)
    (hu : IsCentreWeighting T u) (hB : ∀ y ∈ T.edgeCentres, y ∉ B)
    (hv : ∀ i, ∀ z ∈ (C i).edgeCentres, centreShare (C i) (v i) z = F i z)
    (hhalf : ∀ t a b, a < b → ∀ x', x' ≠ ℓ t (edgeMiddle a b) →
      c x' = c (ℓ t (edgeMiddle a b)) →
        mappedShare id (fun t => ℓ t) u (ℓ t (edgeMiddle a b)) = 1)
    (hband : ∀ i z x, β i z = f x → ((∀ x', c x' = c x → x' = x) ∧ F i z = 0) ∨
      ((∃ x', x' ≠ x ∧ c x' = c x) ∧ F i z = 1))
    (hcut : ∀ x x', x' ≠ x → c x' = c x → ∃ i z, β i z = f x)
    (x : X) (hx : f x ∈ (joinSystem hJ).edgeCentres) :
    mappedShare f (fun t => ℓ t) u (f x) +
      ∑ i, mappedShare (β i) (fun t => (C i).cell t) (v i) (f x) = 2 := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_upstairs_edgeMiddle hJ hx
  set x := ℓ t (edgeMiddle a b)
  have hfx : mappedShare f (fun t => ℓ t) u (f x) = mappedShare id (fun t => ℓ t) u x :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      if_congr (and_congr_right fun _ => hJ.injective.eq_iff) rfl rfl
  have hzero : ∀ i, (∀ z, β i z ≠ f x) →
      mappedShare (β i) (fun t => (C i).cell t) (v i) (f x) = 0 := fun i hn =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg fun h => hn _ h.2
  have hshare : ∀ i z, β i z = f x →
      mappedShare (β i) (fun t => (C i).cell t) (v i) (f x) = F i z := fun i z e => by
    rw [← e, mappedShare_band (hJ.band_injective i),
      hv i z (mem_edgeCentres_band hJ hab e)]
  rw [hfx]
  by_cases hone : ∀ x', c x' = c x → x' = x
  · have hy : c x ∈ T.edgeCentres := T.mem_edgeCentres.2 ⟨t, a, b, hab, (hJ.collapse _ _).symm⟩
    have hsum : mappedShare id (fun t => ℓ t) u x = 2 := by
      refine Eq.trans (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_)
        ((hu _ hy).trans (if_neg (hB _ hy)))
      exact if_congr (and_congr_right fun _ => ⟨fun h => (hJ.collapse _ _).symm.trans
        (congrArg c h), fun h => hone _ ((hJ.collapse _ _).trans h)⟩) rfl rfl
    rw [hsum]
    refine (congrArg (2 + ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero 2)
    by_cases hi : ∃ z, β i z = f x
    · obtain ⟨z, e⟩ := hi
      rw [hshare i z e]
      exact ((hband i z x e).resolve_right fun h => h.1.elim fun x' hx' =>
        hx'.1 (hone x' hx'.2)).2
    · exact hzero i fun z e => hi ⟨z, e⟩
  push Not at hone
  obtain ⟨x', hcx, hne⟩ := hone
  obtain ⟨i, z, e⟩ := hcut x x' hne hcx
  rw [hhalf t a b hab x' hne hcx, Fintype.sum_eq_single i fun k hk => hzero k fun z' e' =>
      hne (hJ.single i k z z' x hk.symm e e' x' hcx),
    hshare i z e, ((hband i z x e).resolve_left fun h => hne (h.1 x' hcx)).2]

end Attached

/-! ### The weighting of the book -/

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w t d V.orientation γ)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts)

/-- **The exponents of a book are a weighting with one unit at each diagonal or more.** -/
theorem isCentreWeighting_heightLayering
    {r : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Fin 6 ⊕ (Fin n × Bool)}
    (hr : ∀ z, boundClass w (r z) = z) (e : V.carrier ≃ₜ V.carrier) :
    IsCentreWeighting (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e))
        (bookExponent w (bindingExponent w r)) ∧
      ∀ j, 1 ≤ bookExponent w (bindingExponent w r) j
          (min ((bookFlips w)[j].order 1) ((bookFlips w)[j].order 3))
          (max ((bookFlips w)[j].order 1) ((bookFlips w)[j].order 3)) ∧
        1 ≤ bookExponent w (bindingExponent w r) j
          (min ((bookFlips w)[j].order 0) ((bookFlips w)[j].order 2))
          (max ((bookFlips w)[j].order 0) ((bookFlips w)[j].order 2)) :=
  ⟨isCentreWeighting_bookExponent P hh rfl hr rfl e (image_empty e), fun j =>
    ⟨le_trans (by simp [pageExponent, edgeExponent])
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
      le_trans (by simp [pageExponent, edgeExponent])
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩⟩

/-- A corner of a triangle of the row at rest is on the binding. -/
theorem tri_zero_vertex_notMem (w : List (Fin (n - 1) × Bool)) (i : Fin (4 * (n + 1)))
    (l : Fin 3) : (bookSchedule w).tri 0 i (stdSimplex.vertex l) ∉ innerPage n := by
  let hr := bookSchedule w
  rw [show hr.tri 0 i (stdSimplex.vertex l) = Model.stage (hr.isStage_start (Nat.zero_le _)) i
      (stdSimplex.vertex (turnover (after (rowTable n) ((bookFlips w).take 0) i).2 l)) by
    rw [← stdSimplex.map_vertex]
    exact (hr.motion_zero (1, _)).symm.trans (hr.motion_tri (Nat.zero_le _) _ _)]
  exact stage_vertex_notMem _ _ _

/-- The corners of the double of a region are on its rim. -/
theorem surfaceHeight_doublePattern_vertex {g : ℕ}
    {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
    {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)
    (x : Fin (doublePattern hδ hK).card) (l : Fin 3) :
    surfaceHeight ((doublePattern hδ hK).tri x (stdSimplex.vertex l)) = 0 := by
  obtain ⟨⟨y, b⟩, rfl⟩ := (doubleIndex g).surjective x
  have hnn := hδ.profile_nonneg y (stdSimplex.vertex l)
  have hz : planeProfile g (δ y (stdSimplex.vertex l)) = 0 := hnn.antisymm' <| not_lt.1 fun hp =>
    tri_zero_vertex_notMem (n := g + 2) [] _ l
      (tri_zero_mem_innerPage [] ((hK.profile_pos_iff y _).1 hp).2)
  rw [doublePattern_tri]
  show incl (lift g b (δ y (stdSimplex.vertex l))) 2 = 0
  rw [incl_lift b (inRegion_of_nonneg hnn)]
  have hz' : Canon.HandlebodyProfile.profile g
      !₂[(δ y (stdSimplex.vertex l)).1, (δ y (stdSimplex.vertex l)).2, 0] = 0 :=
    (Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3])
      (by simp [Skein.ofCoords3])).trans hz
  simp [hz']

/-! ### The lenses -/

namespace IsLensFamily

variable {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {hL : IsRegionLayout w g a} {m κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} {P} (hΦ : IsLensFamily P hL δ K m κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} {H : IsLensProfile ρ χ h}
  {hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))}
  {c : C(range (lensMap H P.bookMap hμ), V.carrier)}
  (hc : ∀ x, c ⟨_, mem_range_self x⟩ = P.bookMap x)
include hΦ hc

/-- **A point of the surface of a lens came apart exactly off the rim.** -/
theorem surface_cases {i : ι} {y : closedRounded (g i)} {x : range (lensMap H P.bookMap hμ)}
    (e : Φ i y = x.1) :
    (y.1.2.2 = 0 ∧ ∀ x', c x' = c x → x' = x) ∨ (y.1.2.2 ≠ 0 ∧ ∃ x', x' ≠ x ∧ c x' = c x) := by
  have hf := P.isBookMap_bookMap
  have hy := (hΦ.mem_range_lensMap_iff H hμ y).1 (e ▸ x.2)
  obtain ⟨⟨u₁, u₂, z⟩, hyc⟩ := y
  obtain ⟨xx, q, hq⟩ := (hΦ.isPattern i).exists_eq
    (show (u₁, u₂) ∈ closedDisc (g i) from (sq_nonneg z).trans hyc)
  obtain ⟨rfl, rfl⟩ : (δ i xx q).1 = u₁ ∧ (δ i xx q).2 = u₂ := by simp [hq]
  have hz : z ^ 2 = planeProfile (g i) (δ i xx q) := le_antisymm hyc (not_lt.1 hy)
  have hρp := hΦ.height_region i xx q
  have hμp := bookMonodromy_tri_end w (regionTri (hL.le i) xx) q
  set p := (bookSchedule w).tri 0 (regionTri (hL.le i) xx) q
  set p₁ := (bookSchedule w).tri (bookFlips w).length
    ((bookLayering w).closing.symm (regionTri (hL.le i) xx)) q
  by_cases h0 : z = 0
  · have hp0 : planeProfile (g i) (δ i xx q) = 0 := by rw [← hz, h0]; simp
    have hx : x.1 = lensMap H P.bookMap hμ (p, 0) := e.symm.trans <| by
      obtain rfl : z = -Real.sqrt (planeProfile (g i) (δ i xx q)) := by simp [h0, hp0]
      exact (hΦ.surface_mem_range H hμ i xx q).1 hyc
    rw [hp0, Real.sqrt_zero, mul_zero] at hρp
    refine Or.inl ⟨h0, fun x' hcx => by_contra fun hne => ?_⟩
    obtain ⟨r, r', hr', hμr, hρr, ⟨-, e₂⟩ | ⟨-, e₂⟩⟩ := exists_seam_of_collapse_eq hf hc hne hcx
    · have e' : lensMap H P.bookMap hμ (p, 0) = lensMap H P.bookMap hμ (r', 1) :=
        hx.symm.trans (congrArg Subtype.val e₂)
      rcases (lensMap_eq_iff H hμ hf ((mem_iff_of_lensMap_eq H hμ hf e').2 hr') _ _ _).1 e' with
        ⟨-, e₃⟩ | ⟨e₃, -⟩ | ⟨-, -, e₃, -⟩
      · exact zero_ne_one (congrArg Subtype.val e₃)
      · exact zero_ne_one e₃
      · exact hρr (by rw [← hμr, e₃]; exact hρp)
    · have e' : lensMap H P.bookMap hμ (p, 0) = lensMap H P.bookMap hμ (r, 0) :=
        hx.symm.trans (congrArg Subtype.val e₂)
      have hrU : r ∈ innerPage n := hμr ▸ hf.mapsTo hr'
      rcases (lensMap_eq_iff H hμ hf ((mem_iff_of_lensMap_eq H hμ hf e').2 hrU) _ _ _).1 e' with
        ⟨rfl, -⟩ | ⟨e₃, -⟩ | ⟨-, e₃, -⟩
      · exact hρr hρp
      · exact zero_ne_one e₃
      · exact zero_ne_one e₃
  have hpos : 0 < planeProfile (g i) (δ i xx q) := hz ▸ by positivity
  have hρne : ρ p ≠ 0 := hρp ▸ (mul_pos hΦ.depth_pos (Real.sqrt_pos.2 hpos)).ne'
  have hp : p ∈ innerPage n := tri_zero_mem_innerPage w
    (((hΦ.isChart i).profile_pos_iff xx q).1 hpos).2
  have hp₁ : p₁ ∈ innerPage n := (bookMonodromy_mem_innerPage_iff w _).1 (by rw [hμp]; exact hp)
  let x₀ : range (lensMap H P.bookMap hμ) := ⟨_, mem_range_self (p, 0)⟩
  let x₁ : range (lensMap H P.bookMap hμ) := ⟨_, mem_range_self (p₁, 1)⟩
  have hne : x₀ ≠ x₁ := fun he => by
    rcases (lensMap_eq_iff H hμ hf hp _ _ _).1 (congrArg Subtype.val he) with
      ⟨-, e₃⟩ | ⟨e₃, -⟩ | ⟨-, -, -, e₃⟩
    · exact zero_ne_one (congrArg Subtype.val e₃)
    · exact zero_ne_one e₃
    · exact hρne e₃
  have hcc : c x₀ = c x₁ := by
    rw [hc, hc]
    exact (hf.eq_iff p hp p₁ 0 1).2 (Or.inr (Or.inr ⟨rfl, rfl, hμp⟩))
  refine Or.inr ⟨h0, ?_⟩
  rcases le_total z 0 with hz' | hz'
  · obtain rfl : z = -Real.sqrt (planeProfile (g i) (δ i xx q)) := by
      rw [← hz, Real.sqrt_sq_eq_abs, abs_of_nonpos hz', neg_neg]
    obtain rfl : x = x₀ :=
      Subtype.ext (e.symm.trans ((hΦ.surface_mem_range H hμ i xx q).1 hyc))
    exact ⟨x₁, hne.symm, hcc.symm⟩
  · obtain rfl : z = Real.sqrt (planeProfile (g i) (δ i xx q)) := by
      rw [← hz, Real.sqrt_sq hz']
    obtain rfl : x = x₁ :=
      Subtype.ext (e.symm.trans ((hΦ.surface_mem_range H hμ i xx q).2 hyc))
    exact ⟨x₀, hne, hcc⟩

/-- **A point that came apart is on the surface of a lens.** -/
theorem exists_surface_eq {x x' : range (lensMap H P.bookMap hμ)} (hne : x' ≠ x)
    (hcx : c x' = c x) : ∃ i y, Φ i y = x.1 := by
  obtain ⟨p, p', hp', hμp, hρp, hcase⟩ :=
    exists_seam_of_collapse_eq P.isBookMap_bookMap hc hne hcx
  obtain ⟨r, q, rfl⟩ := (bookSchedule w).exists_tri_eq (Nat.zero_le _) p
  obtain ⟨i, xx, rfl⟩ : ∃ i xx, regionTri (hL.le i) xx = r := by
    by_contra hn
    exact hρp (hΦ.height_other r q fun i ⟨xx, hxx⟩ => hn ⟨i, xx, hxx⟩)
  have hnn := (hΦ.isPattern i).mem_closedDisc xx q
  rcases hcase with ⟨-, e₂⟩ | ⟨-, e₂⟩
  · obtain rfl : p' = (bookSchedule w).tri (bookFlips w).length
        ((bookLayering w).closing.symm (regionTri (hL.le i) xx)) q :=
      injective_bookMonodromy w (hμp.trans (bookMonodromy_tri_end w _ _).symm)
    exact ⟨i, _, ((hΦ.surface_mem_range H hμ i xx q).2 (Real.sq_sqrt hnn).le).trans
      (congrArg Subtype.val e₂).symm⟩
  · exact ⟨i, _, ((hΦ.surface_mem_range H hμ i xx q).1
      (by rw [neg_sq, Real.sq_sqrt hnn])).trans (congrArg Subtype.val e₂).symm⟩

variable [Fintype ι] {e : V.carrier ≃ₜ V.carrier}
  {ℓ : Fin (bookFlips w).length → C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  {W : Type} [TopologicalSpace W] {j : W → V.carrier} (hj : Injective j)
  {b : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, closedRounded (g i))}
  (hb : ∀ i, IsBand (g i) (b i)) {f : C(range (lensMap H P.bookMap hμ), W)}
  (hjf : ∀ x, j (f x) = x.1)
  {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W)}
  (hjβ : ∀ i z, j (β i z) = Φ i (b i z))

include hb hjf hjβ in
omit [Fintype ι] in
/-- At the height one a band meets the space upstairs as the surface. -/
theorem band_cases {i : ι} {z : (BordismB.cylinder (atomSurface (g i)).surface).carrier}
    {x : range (lensMap H P.bookMap hμ)} (e₀ : β i z = f x)
    (h1 : cylinderHeight (atomSurface (g i)).surface z = 1) :
    ((∀ x', c x' = c x → x' = x) ∧ collarShare (g i) z = 0) ∨
      ((∃ x', x' ≠ x ∧ c x' = c x) ∧ collarShare (g i) z = 1) := by
  obtain ⟨⟨s, p⟩, rfl⟩ := bijective_cylinderLevel.surjective z
  obtain rfl : s = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext <| by
    simpa [cylinderHeight, SurfacePattern.cylinderDiffeomorph_level] using h1
  have hy : (b i (cylinderLevel _ (⟨1, right_mem_Icc.2 zero_le_one⟩, p))).1.2.2 =
      surfaceHeight p := by
    rw [(hb i).top p, Knot.coords3_apply]
    rfl
  have hP : (BordismB.cylinderDiffeomorph (atomSurface (g i)).surface
      (cylinderLevel _ (⟨1, right_mem_Icc.2 zero_le_one⟩, p))).2 = p := by
    rw [SurfacePattern.cylinderDiffeomorph_level]
  rw [collarShare, if_pos h1, hP, ← hy]
  refine (hΦ.surface_cases hc (x := x) ?_).imp (fun h => ⟨h.2, if_pos h.1⟩)
    fun h => ⟨h.2, if_neg h.1⟩
  rw [← hjβ, e₀, hjf]

variable {Pt : ∀ i, SurfacePattern (atomSurface (g i)).surface}
  {C : ∀ i, TetraSystem (BordismB.cylinder (atomSurface (g i)).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface (g i)).surface).carrier)}
  {face : ∀ i, Fin (Pt i).card → Fin (C i).card × Fin 4}
  {att : {a // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e))
    ℓ a = none} ≃ Σ i, Fin (Pt i).card}
  (hJ : IsAttached c (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e))
    ℓ Pt C face f β att)
  {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S e τ r)
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap e ℓ)

include hj hb hjf hjβ hJ hT hℓ in
open Classical in
/-- **The sums upstairs**: a weighting of the book with a unit at each diagonal and bands with the
shares `collarShare` add up to two. -/
theorem mappedShare_add_bands_eq_two
    (hgl : ((heightLayering hh).system P.isBookMap_bookMap).IsGlued)
    (u : Fin (bookFlips w).length → Fin 4 → Fin 4 → ℕ)
    (hu : IsCentreWeighting
      (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)) u)
    (hdiag : ∀ k, 1 ≤ u k (min ((bookFlips w)[k].order 1) ((bookFlips w)[k].order 3))
        (max ((bookFlips w)[k].order 1) ((bookFlips w)[k].order 3)) ∧
      1 ≤ u k (min ((bookFlips w)[k].order 0) ((bookFlips w)[k].order 2))
        (max ((bookFlips w)[k].order 0) ((bookFlips w)[k].order 2)))
    (v : ∀ i, Fin (C i).card → Fin 4 → Fin 4 → ℕ)
    (hv : ∀ i, ∀ z ∈ (C i).edgeCentres, centreShare (C i) (v i) z = collarShare (g i) z)
    (x : range (lensMap H P.bookMap hμ)) (hx : f x ∈ (joinSystem hJ).edgeCentres) :
    mappedShare f (fun t => ℓ t) u (f x) +
      ∑ i, mappedShare (β i) (fun t => (C i).cell t) (v i) (f x) = 2 := by
  set T := ((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)
  refine mappedShare_add_eq_two hJ u v (fun i => collarShare (g i)) hu (fun _ _ => by simp) hv
    (fun k a' b' hab x' hne hcx => ?_) (fun i z x e₀ => ?_) (fun x x' hne hcx => ?_) x hx
  · set x := ℓ k (edgeMiddle a' b')
    obtain ⟨p, p', hp', hμp, -, hcase⟩ :=
      exists_seam_of_collapse_eq P.isBookMap_bookMap hc hne hcx
    have hcp : c x = P.bookMap (p, 0) := by
      rcases hcase with ⟨e₁, -⟩ | ⟨-, e₂⟩
      · rw [← hcx, e₁, hc]
      · rw [e₂, hc]
    obtain ⟨⟨k₀, hk₀⟩, k₁, hk₁⟩ := hℓ.exists_diagonals_seam P.isBookMap_bookMap hT
      (fun i => hΦ.height_pos_or i) hgl hp' hμp hab ((hJ.collapse k _).symm.trans hcp)
    have hone : ∀ (s : Fin (bookFlips w).length) (o o' : Fin 4), o ≠ o' →
        1 ≤ u s (min o o') (max o o') →
        1 ≤ mappedShare id (fun t => ℓ t) u (ℓ s (edgeMiddle o o')) := fun s o o' ho hs => by
      refine le_trans (hs.trans ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (min o o', max o o')))
      refine le_of_eq (if_pos ⟨min_lt_max.2 ho, congrArg (ℓ s) ?_⟩).symm
      rcases le_total o o' with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, edgeMiddle_comm]
    have h₀ : 1 ≤ mappedShare id (fun t => ℓ t) u ⟨_, mem_range_self (p, 0)⟩ :=
      hk₀ ▸ hone k₀ _ _ (((heightLayering hh).order k₀).injective.ne (by decide)) (hdiag k₀).1
    have h₁ : 1 ≤ mappedShare id (fun t => ℓ t) u ⟨_, mem_range_self (p', 1)⟩ :=
      hk₁ ▸ hone k₁ _ _ (((heightLayering hh).order k₁).injective.ne (by decide)) (hdiag k₁).2
    have hboth : 1 ≤ mappedShare id (fun t => ℓ t) u x ∧
        1 ≤ mappedShare id (fun t => ℓ t) u x' := by
      rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
      exacts [⟨h₁, h₀⟩, ⟨h₀, h₁⟩]
    have hsum : mappedShare id (fun t => ℓ t) u x + mappedShare id (fun t => ℓ t) u x' ≤
        centreShare T u (c x) := by
      simp only [mappedShare, centreShare, centreShareAt, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun o _ => ?_
      by_cases h₂ : o.1 < o.2 ∧ id (ℓ s (edgeMiddle o.1 o.2)) = x
      · rw [if_pos h₂, if_neg fun h => hne (h.2.symm.trans h₂.2), add_zero,
          if_pos ⟨h₂.1, (hJ.collapse s _).symm.trans (congrArg c h₂.2)⟩]
      · rw [if_neg h₂, zero_add]
        split_ifs with h₃ h₄ <;>
          first
            | exact le_rfl
            | exact Nat.zero_le _
            | exact absurd ⟨h₃.1, (hJ.collapse s _).symm.trans
                ((congrArg c h₃.2).trans hcx)⟩ h₄
    rw [hu _ (T.mem_edgeCentres.2 ⟨k, a', b', hab, (hJ.collapse k _).symm⟩),
      pointWeight, if_neg (by simp)] at hsum
    show mappedShare id (fun t => ℓ t) u x = 1
    omega
  · exact hΦ.band_cases hc hb hjf hjβ e₀ (hJ.height_eq_one i z x e₀)
  · obtain ⟨i, y, hy⟩ := hΦ.exists_surface_eq hc hne hcx
    have hy' := (hΦ.mem_range_lensMap_iff H hμ y).1 (hy ▸ x.2)
    obtain ⟨z, hz⟩ : y ∈ range (b i) := (hb i).range_eq.symm.subset fun hs =>
      hy' (openSolid_subset_openRounded _ hs)
    exact ⟨i, z, hj (by rw [hjβ, hz, hy, hjf])⟩

include hj hb hjf hjβ hJ in
omit [Fintype ι] in
/-- **No vertex of the book comes apart**, when the corners of the upper ends are on the rims. -/
theorem lift_vertex_eq
    (hrim : ∀ i x l, surfaceHeight ((Pt i).tri x (stdSimplex.vertex l)) = 0)
    {s s' : Fin (bookFlips w).length} {l l' : Fin 4}
    (he : e ((heightLayering hh).cellMap P.isBookMap_bookMap s (stdSimplex.vertex l)) =
      e ((heightLayering hh).cellMap P.isBookMap_bookMap s' (stdSimplex.vertex l'))) :
    ℓ s (stdSimplex.vertex l) = ℓ s' (stdSimplex.vertex l') := by
  set x := ℓ s (stdSimplex.vertex l)
  set x' := ℓ s' (stdSimplex.vertex l')
  have hcx : c x' = c x := (hJ.collapse _ _).trans (he.symm.trans (hJ.collapse _ _).symm)
  by_contra hne
  obtain ⟨i, y, hy⟩ := hΦ.exists_surface_eq hc (Ne.symm hne) hcx
  have hy' := (hΦ.mem_range_lensMap_iff H hμ y).1 (hy ▸ x.2)
  obtain ⟨z, hz⟩ : y ∈ range (b i) := (hb i).range_eq.symm.subset fun hs =>
    hy' (openSolid_subset_openRounded _ hs)
  have e₀ : β i z = f x := hj (by rw [hjβ, hz, hy, hjf])
  have h1 := hJ.height_eq_one i z x e₀
  obtain ⟨k, q, -, hf, xx, hxx⟩ := exists_of_height_eq_one hJ h1
  have hT' : (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)).cell k.1.1
      (stdSimplex.map k.1.2.succAbove q) =
      (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)).cell s
        (stdSimplex.vertex l) := by
    exact ((hJ.collapse _ _).symm.trans (congrArg c (hJ.injective (hf.symm.trans e₀)))).trans
      (hJ.collapse _ _)
  obtain ⟨m', hm'⟩ := (exists_vertex_of_glue (hJ.isGlued
    (k.1.1, stdSimplex.map k.1.2.succAbove q) (s, stdSimplex.vertex l) hT')).2 ⟨l, rfl⟩
  obtain ⟨l₀, rfl⟩ := exists_vertex_of_face hm'
  refine hne (((hΦ.band_cases hc hb hjf hjβ e₀ h1).resolve_right fun h => ?_).1 x' hcx).symm
  have hz₂ : surfaceHeight
      (BordismB.cylinderDiffeomorph (atomSurface (g i)).surface z).2 = 0 := by
    rw [← hxx, (hJ.isTop i).cell_apply, SurfacePattern.cylinderDiffeomorph_level]
    exact hrim i xx l₀
  rw [collarShare, if_pos h1, if_pos hz₂] at h
  exact zero_ne_one h.2

end IsLensFamily

end FieldTheoryResults.Orbifold

end
