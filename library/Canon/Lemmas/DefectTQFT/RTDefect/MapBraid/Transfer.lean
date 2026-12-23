/-
The ribbon braid of a map does not change under homotopies off the punctures.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallComponents
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Paths
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Sides
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Ribbon braids and homotopies

A map of a decorated sphere that can be deformed to the identity off the punctures, while walls stay
in walls, does not change the ribbon braids of other maps.

## Main results

* `DefectTQFT.RTDefect.HasRibbonBraid.trans_of_homotopy`: such a map, followed by another one.
-/

open CategoryTheory Filter Topology
open Braid (BraidGroup)
open scoped OnePoint unitInterval

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back}

/-- The points of the sphere that are no punctures. -/
abbrev Unpunctured (d : SphereDrawing P E) : Type :=
  {x : d.sphere.Space // ∀ q : Puncture d.marks, d.sphere.support x.1 ≠ {(d.marks q.1)[q.2]}}

/-- Every place is the place of a puncture. -/
theorem place_surjective (marks : Bool → List ℕ) :
    Function.Surjective (place : Puncture marks → Fin (size marks)) :=
  Fin.addCases (fun i => ⟨⟨false, i.rev⟩, by simp [place]⟩) fun i => ⟨⟨true, i⟩, rfl⟩

/-- In a chart the points that are no punctures are the unmarked points. -/
theorem IsEquatorChart.unpunctured_iff {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (x : d.sphere.Space) : (∀ q : Puncture d.marks, d.sphere.support x.1 ≠ {(d.marks q.1)[q.2]}) ↔
      ∀ i : Fin (size d.marks), c x ≠ ((i : ℂ) : OnePoint ℂ) := by
  constructor
  · intro hx i hi
    obtain ⟨q, rfl⟩ := place_surjective _ i
    obtain ⟨y, hy⟩ := ComplementaryLemmas.RTDefect.exists_support_eq_mark d q
    exact hx q (c.injective (hi.trans (hc.2.2.1 y q hy).symm) ▸ hy)
  · exact fun hx q hq => hx _ (hc.2.2.1 x q hq)

/-- A path to a wall at a puncture, continued off the real line. -/
theorem IsTurned.trans_isOff {q : Puncture d.marks} {m : ℤ} {a b : Unmarked (size d.marks)}
    {γ : Path.Homotopic.Quotient (above _) a} {η : Path.Homotopic.Quotient a b}
    (h : IsTurned q m γ) (hη : IsOff η) : IsTurned q m (γ.trans η) := by
  obtain ⟨δ, hδ, rfl⟩ := h
  exact ⟨_, hδ.trans (hη.isThrough _), Path.Homotopic.Quotient.trans_assoc _ _ _⟩

/-- **Ribbon braids and homotopies.**  Let the map `u` of the sphere keep the punctures and the
walls near them, and let it be homotopic to the identity off the punctures, through maps that carry
walls to walls.  Then `u`, followed by another map, has the ribbon braid of this map. -/
theorem HasRibbonBraid.trans_of_homotopy {f u : d.sphere.Space ≃ₜ d.sphere.Space}
    {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}
    (H : HasRibbonBraid h f β π r)
    (hu : ∀ (q : Puncture d.marks) x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} → u x = x)
    (hu' : ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} →
      ∀ᶠ x in 𝓝 x₀, ∀ v ∈ d.around q.1 q.2, d.sphere.support x.1 = {(d.marks q.1)[q.2], v} →
        d.sphere.support (u x).1 = {(d.marks q.1)[q.2], v})
    (G : C(I × Unpunctured d, Unpunctured d)) (h0 : ∀ x, G (0, x) = x)
    (h1 : ∀ x, (G (1, x)).1 = u x.1)
    (hG : ∀ s x w, d.sphere.labelAt x.1 = some ⟨2, w⟩ →
      ∃ w', d.sphere.labelAt (G (s, x)).1 = some ⟨2, w'⟩) :
    HasRibbonBraid h (u.trans f) β π r := by
  obtain ⟨hπ, hpt, c, g, ε, hc, hg, hloop, hwall⟩ := H
  let e : Unpunctured d ≃ₜ Unmarked (size d.marks) := c.subtype hc.unpunctured_iff
  let û : C(Unmarked (size d.marks), Unmarked (size d.marks)) :=
    ⟨fun a => e (G (1, e.symm a)), by fun_prop⟩
  have hû (a : Unmarked (size d.marks)) : (û a : OnePoint ℂ) = c (u (c.symm a)) :=
    congrArg c (h1 (e.symm a))
  let K : (ContinuousMap.id (Unmarked (size d.marks))).Homotopy û :=
    { toFun := fun p => e (G (p.1, e.symm p.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun a => by simp [h0]
      map_one_left := fun a => rfl }
  let τ (a : Unmarked (size d.marks)) : Path.Homotopic.Quotient a (û a) := .mk (K.evalAt a)
  have hmap {a b e : Unmarked (size d.marks)} (γ : Path.Homotopic.Quotient a b)
      (δ : Path.Homotopic.Quotient b e) : (γ.trans δ).map g = (γ.map g).trans (δ.map g) := by
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  -- the homotopy carries every path to its image
  have hτ {a b : Unmarked (size d.marks)} (γ : Path.Homotopic.Quotient a b) :
      ((τ a).map g).trans (γ.map (g.comp û)) = (γ.trans (τ b)).map g := by
    have key : γ.trans (τ b) = (τ a).trans (γ.map û) := by
      induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
      exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K p)
    rw [key, hmap]
    exact congrArg _ Path.Homotopic.Quotient.map_comp
  refine ⟨hπ, fun q x hx => hpt q _ ((hu q x hx).symm ▸ hx), c, g.comp û,
    ε.trans ((τ (above _)).map g), hc, fun a => ?_, fun w => ?_, fun q x₀ hx₀ => ?_⟩
  · rw [ContinuousMap.comp_apply, hg, hû, Homeomorph.symm_apply_apply]
    rfl
  · rw [Path.Homotopic.Quotient.trans_assoc, hτ, hmap, ← Path.Homotopic.Quotient.trans_assoc, hloop,
      Path.Homotopic.Quotient.trans_assoc]
  have hux : Tendsto u (𝓝 x₀) (𝓝 x₀) := by
    simpa [hu q x₀ hx₀] using u.continuous.tendsto x₀
  filter_upwards [hu' q x₀ hx₀, hux.eventually (hwall q x₀ hx₀)] with x hx₁ hx₂ m v hv hx
  have hvm := List.mem_of_getElem? hv
  obtain ⟨h₁, h₂⟩ := hx₂ m v hv (hx₁ v hvm hx)
  refine ⟨h₁, fun a γ γ' ha hγ hγ' => ?_⟩
  -- the homotopy carries the end of the path along the wall
  have hoff : IsOff (τ a) := by
    refine ⟨_, rfl, fun s => ?_⟩
    obtain ⟨w, hw⟩ : ∃ w, d.sphere.label {(d.marks q.1)[q.2], v} = some ⟨2, w⟩ := by
      have hl := (d.isPuncture q.1 q.2).label_ends
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hvm
      exact ⟨_, (hl.get hn (hl.length_eq ▸ hn)).1⟩
    have hlab : d.sphere.labelAt (e.symm a).1 = some ⟨2, w⟩ := by
      have : (e.symm a).1 = x := c.injective ((c.apply_symm_apply _).trans ha)
      rw [this, StratifiedComplex.labelAt, hx, hw]
    obtain ⟨w', hw'⟩ := hG s _ w hlab
    exact hc.exists_im_ne_of_wall hw' (G (s, e.symm a)).2
  rw [Path.Homotopic.Quotient.trans_assoc, hτ]
  exact h₂ _ _ _ ((hû a).trans (by rw [ha, c.symm_apply_apply])) (hγ.trans_isOff hoff) hγ'

end DefectTQFT.RTDefect

end
