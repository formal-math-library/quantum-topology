/-
Maps of a decorated sphere with a ribbon braid are symmetries.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.PathValue
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Paths
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Pieces
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Sides

/-!
# Maps of a decorated sphere and symmetries

A map of a drawn sphere to itself that keeps the labels, moves the punctures by a braid and turns
the walls there carries each piece of wall to another one, along the same way on the sphere without
the punctures.

## Main results

* `DefectTQFT.RTDefect.HasRibbonBraid.isSymmetry`: its ribbon braid is a symmetry.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)
open scoped OnePoint

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}

/-- Every point off the real line can be reached by a path that turns until it meets a wall. -/
theorem exists_isTurned (q : Puncture d.marks) (m : ℤ) {a : Unmarked (size d.marks)} {z : ℂ}
    (ha : (a : OnePoint ℂ) = z) (hz : z.im ≠ 0) : ∃ γ, IsTurned q m (a := a) γ :=
  let ⟨δ, hδ⟩ := exists_isThrough (if q.1 then place q else place q + 1) ha hz
  ⟨_, δ, hδ, rfl⟩

theorem map_trans {N : ℕ} {a b c : Unmarked N} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) (g : C(Unmarked N, Unmarked N)) :
    (γ.trans δ).map g = (γ.map g).trans (δ.map g) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  rfl

/-- What a map does to the word of a path between walls. -/
theorem wordPath_eq {N : ℕ} {g : C(Unmarked N, Unmarked N)} {a b : Unmarked N}
    {ε : Path.Homotopic.Quotient (above N) (g (above N))}
    {γ : Path.Homotopic.Quotient (above N) a} {δ : Path.Homotopic.Quotient (above N) b}
    {σ : Path.Homotopic.Quotient a b} {γ' : Path.Homotopic.Quotient (above N) (g a)}
    {δ' : Path.Homotopic.Quotient (above N) (g b)} {v w w' s t : FreeGroup (Fin N)}
    (h₁ : γ.trans σ = (wordPath N w).trans δ) (h₂ : γ'.trans (σ.map g) = (wordPath N w').trans δ')
    (h₃ : ε.trans (γ.map g) = (wordPath N s).trans γ')
    (h₄ : ε.trans (δ.map g) = (wordPath N t).trans δ')
    (hε : ε.trans ((wordPath N w).map g) = (wordPath N v).trans ε) :
    wordPath N v = wordPath N (s * w' * t⁻¹) := by
  have h : ((wordPath N (v * t)).trans δ').trans δ'.symm =
      ((wordPath N (s * w')).trans δ').trans δ'.symm := by
    refine congrArg (Path.Homotopic.Quotient.trans · δ'.symm) ?_
    rw [wordPath_mul, wordPath_mul, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc, ← h₄, ← h₂, ← Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc, ← hε, ← h₃, Path.Homotopic.Quotient.trans_assoc,
      ← map_trans, ← h₁, map_trans, Path.Homotopic.Quotient.trans_assoc]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h
  rw [← mul_inv_cancel_right v t, wordPath_mul, h, ← wordPath_mul]

/-- The side of a wall at a puncture. -/
theorem IsEquatorChart.exists_side {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    {q : Puncture d.marks} {m : ℤ} {u : ℕ}
    (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u)
    {x : d.sphere.Space} (hx : d.sphere.support x.1 = {(d.marks q.1)[q.2], u}) :
    ∃ z : ℂ, c x = z ∧
      if m % (d.around q.1 q.2).length < back q.1 q.2 then 0 < z.im else z.im < 0 := by
  obtain ⟨z, hz, hz'⟩ := hc.mem_halfPlane_of_wall hu hx
  have hT : ((d.around q.1 q.2).length : ℤ) ≠ 0 := by
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hu
    omega
  simp only [decide_eq_true_eq, Int.toNat_lt (Int.emod_nonneg m hT)] at hz'
  exact ⟨z, hz, hz'⟩

/-- The points of the walls between the punctures lie off the real line. -/
theorem IsEquatorChart.exists_im_ne_of_mem {c : d.sphere.Space ≃ₜ OnePoint ℂ}
    (hc : IsEquatorChart h c) {x : d.sphere.Space} (hx : x ∈ openWalls d) :
    ∃ z : ℂ, c x = z ∧ z.im ≠ 0 :=
  let ⟨⟨_, hw⟩, hq⟩ := hx
  hc.exists_im_ne_of_wall hw fun q h => hq ⟨q, h⟩

variable {f : d.sphere.Space ≃ₜ d.sphere.Space} {β : BraidGroup (size d.marks)}
  {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}

/-- **Maps with a ribbon braid are symmetries.** -/
theorem HasRibbonBraid.isSymmetry (H : HasRibbonBraid h f β π r)
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) :
    IsSymmetry d.around back d.sphere d.strand β π r := by
  refine ⟨H.1, fun q q' m m' hj => ⟨H.isJoined hf hj, ?_⟩⟩
  have hj' := H.isJoined hf hj
  have hW := H.mapsTo_openWalls hf
  obtain ⟨hπ, -, c, g, ε, hc, hg, hε, hH⟩ := H
  obtain ⟨l, u, u', hu, hu', hl, hp, hp'⟩ := hj
  have hlen (q) : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture (π q).1 (π q).2).label_ends.length_eq, (hπ q).2.1,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  obtain ⟨x, hx, hHx⟩ := exists_near (isInward_of_getElem? q hu).1 (hH q)
  obtain ⟨y, hy, hHy⟩ := exists_near (isInward_of_getElem? q' hu').1 (hH q')
  obtain ⟨⟨v, hv, hfx⟩, hγx⟩ := hHx m u hu hx
  obtain ⟨⟨v', hv', hfy⟩, hγy⟩ := hHy m' u' hu' hy
  rw [← hlen] at hv hv'
  obtain ⟨σ, hσ⟩ := joinedIn_openWalls hl hp hp' hx hy
  -- the path along the piece and its image, in the chart
  have hne {x : d.sphere.Space} (hx : x ∈ openWalls d) (i : Fin (size d.marks)) :
      c x ≠ ((i : ℂ) : OnePoint ℂ) :=
    let ⟨z, hz, hz'⟩ := hc.exists_im_ne_of_mem hx
    ne_of_mem_slit _ (i := 0) ⟨z, hz, fun h => (hz' h).elim⟩ i
  let s (t : unitInterval) : Unmarked (size d.marks) := ⟨c (σ t), hne (hσ t)⟩
  have hs : Continuous s := (c.continuous.comp σ.continuous).subtype_mk _
  let p : Path (s 0) (s 1) := ⟨⟨s, hs⟩, rfl, rfl⟩
  have hgs (t) : (g (s t) : OnePoint ℂ) = c (f (σ t)) := by
    rw [hg, c.symm_apply_apply]
  have hoff : IsOff (.mk p) := ⟨p, rfl, fun t => hc.exists_im_ne_of_mem (hσ t)⟩
  have hoff' : IsOff ((Path.Homotopic.Quotient.mk p).map g) :=
    ⟨_, Path.Homotopic.Quotient.mk_map p g, fun t =>
      (hgs t).symm ▸ hc.exists_im_ne_of_mem (hW (hσ t))⟩
  have h₀ : (s 0 : OnePoint ℂ) = c x := congrArg c σ.source
  have h₁ : (s 1 : OnePoint ℂ) = c y := congrArg c σ.target
  have h₀' : (g (s 0) : OnePoint ℂ) = c (f x) := by rw [hgs, σ.source]
  have h₁' : (g (s 1) : OnePoint ℂ) = c (f y) := by rw [hgs, σ.target]
  -- the paths to the ends of both pieces
  have him {p : Prop} [Decidable p] {z : ℂ} (h : if p then 0 < z.im else z.im < 0) : z.im ≠ 0 := by
    split_ifs at h
    exacts [h.ne', h.ne]
  obtain ⟨z, hz, hzs⟩ := hc.exists_side hu hx
  obtain ⟨w, hw, hws⟩ := hc.exists_side hu' hy
  obtain ⟨z', hz', hzs'⟩ := hc.exists_side hv hfx
  obtain ⟨w', hw', hws'⟩ := hc.exists_side hv' hfy
  obtain ⟨γ, hγ⟩ := exists_isTurned q m (h₀.trans hz) (him hzs)
  obtain ⟨δ, hδ⟩ := exists_isTurned q' m' (h₁.trans hw) (him hws)
  obtain ⟨γ', hγ'⟩ := exists_isTurned (π q) (m + r q) (h₀'.trans hz') (him hzs')
  obtain ⟨δ', hδ'⟩ := exists_isTurned (π q') (m' + r q') (h₁'.trans hw') (him hws')
  have e₁ := hγ.trans_eq hδ hoff (h₀.trans hz) (h₁.trans hw) hzs hws
  have e₂ := hγ'.trans_eq hδ' hoff' (h₀'.trans hz') (h₁'.trans hw') hzs' hws'
  have e₃ := hγx _ γ γ' h₀ hγ hγ'
  have e₄ := hγy _ δ δ' h₁ hδ hδ'
  refine (wordPath_eq_iff (place q).pos).1 ?_
  simpa only [mul_assoc] using wordPath_eq e₁ e₂ e₃ e₄ (hε _)

end DefectTQFT.RTDefect
