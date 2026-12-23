/-
The ribbon braids of the maps of a decorated sphere.
-/
import Canon.DefectTQFT.RTDefect.Data.Turns
import Canon.Lemmas.ComplementaryLemmas.RTDefect.IsoDecorated
import Canon.Lemmas.ComplementaryLemmas.RTDefect.LikePunctures
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallDirections
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.FirstWall
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoIsotopic
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Pieces

/-!
# The ribbon braids of maps of decorated spheres

A map of a decorated sphere to itself can be moved along the walls until it keeps the punctures.
Then it braids the lines and turns them, and the walls at each line stay in their order.  So the
cyclic structure of the label of the line says what the turn does to its object.

## Main results

* `DefectTQFT.RTDefect.HasRibbonBraid.walls_eq`: the turns keep the lists of walls.
* `DefectTQFT.RTDefect.exists_isotopic_hasRibbonBraid`: the ribbon braid and the turns of a map.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {f : d.sphere.Space ≃ₜ d.sphere.Space}
  {β : Braid.BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
  {r : Puncture d.marks → ℤ}

/-- A turn of the walls at a strand that keeps their list comes from the cyclic structure. -/
theorem StrandLabel.exists_isTurn {I : Finset ι} (X : StrandLabel P E I) {r : ℤ}
    (h₀ : X.walls.length = 0 → r = 0)
    (h : ∀ m : ℤ, X.walls[((m + r) % X.walls.length).toNat]? =
      X.walls[(m % X.walls.length).toNat]?) : ∃ ρ, X.IsTurn r ρ := by
  match X, h₀, h with
  | .inl x, h₀, h =>
    have hlen : (StrandLabel.walls (.inl x : StrandLabel P E I)).length = x.1.size :=
      List.length_ofFn
    rw [hlen] at h₀ h
    have hr : 0 ≤ r % x.1.size := by
      rcases Nat.eq_zero_or_pos x.1.size with h₁ | h₁
      · simp [h₀ h₁]
      · exact Int.emod_nonneg _ (by omega)
    have hp : (r % x.1.size).toNat ≤ x.1.size := by
      rcases Nat.eq_zero_or_pos x.1.size with h₁ | h₁
      · simp [h₀ h₁]
      · have := Int.emod_lt_of_pos r (by omega : (0 : ℤ) < x.1.size)
        omega
    refine ⟨_, (r % x.1.size).toNat, r / x.1.size, ?_, hp, fun i => ?_, rfl⟩
    · rw [Int.toNat_of_nonneg hr, mul_comm, Int.emod_add_mul_ediv]
    · have hn := i.pos
      have hr' := Int.emod_lt_of_pos r (by omega : (0 : ℤ) < x.1.size)
      let j : Fin x.1.size := ⟨(r % x.1.size).toNat, by omega⟩
      have e : (finRotate x.1.size ^ (r % x.1.size).toNat) i = i + j := by
        rw [← Equiv.Perm.iterate_eq_pow]
        exact (congrFun (finCycle_eq_finRotate_iterate (k := j)) i).symm
      rw [e]
      have h₁ := h i
      have a : ((i : ℤ) + r) % x.1.size = (i + j : Fin x.1.size) := by
        rw [Fin.val_add, Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hr, Int.add_emod_emod]
      have b : (i : ℤ) % x.1.size = i := by
        rw [← Int.natCast_emod, Nat.mod_eq_of_lt i.2]
      rw [a, b, Int.toNat_natCast, Int.toNat_natCast] at h₁
      simp only [StrandLabel.walls, List.getElem?_ofFn, Fin.is_lt, dif_pos, Option.some.injEq,
        Prod.mk.injEq] at h₁
      exact Prod.ext (Subtype.ext h₁.1) h₁.2
  | .inr (w, s), _, h =>
    have h := h 0
    simp only [StrandLabel.walls, List.length_cons, List.length_nil] at h
    have h₁ : r % 2 = 0 := by
      refine (Int.emod_two_eq_zero_or_one r).resolve_right fun h₁ => ?_
      simp [h₁] at h
    exact ⟨_, r / 2, by omega, rfl⟩

/-- A map of a decorated sphere turns the walls at a puncture so that their list stays. -/
theorem HasRibbonBraid.walls_eq (H : HasRibbonBraid h f β π r) (hf : f ∈ decoratedGroup d.sphere)
    (q : Puncture d.marks) (m : ℤ) :
    (d.strand q.1 q.2).walls[((m + r q) % (d.strand q.1 q.2).walls.length).toNat]? =
      (d.strand q.1 q.2).walls[(m % (d.strand q.1 q.2).walls.length).toNat]? := by
  have hlen := (d.isPuncture q.1 q.2).label_ends.length_eq
  rcases Nat.eq_zero_or_pos (d.strand q.1 q.2).walls.length with h₀ | h₀
  · simp [List.length_eq_zero_iff.1 h₀]
  have hm := Int.emod_nonneg m (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
  have hm' := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < (d.around q.1 q.2).length)
  have hu := List.getElem?_eq_getElem (l := d.around q.1 q.2)
    (i := (m % (d.around q.1 q.2).length).toNat) (by omega)
  obtain ⟨hpu, w, hw, hi⟩ := isInward_of_getElem? q hu
  obtain ⟨hπ, hfπ, c, g, ε, -, -, -, hc⟩ := H
  obtain ⟨x₀, hx₀⟩ := exists_support_eq_mark d q
  obtain ⟨x, hx, hux, hd, -⟩ := exists_near hpu (p := fun x => _) fun y hy => by
    obtain rfl := eq_of_support_eq_singleton hy hx₀
    exact ((hc q y hy).mono fun x h => h m _ hu).and (hf.2.1 y)
  obtain ⟨⟨u', hu', hfx⟩, -⟩ := hux hx
  obtain ⟨hpu', w', hw', hi'⟩ := isInward_of_getElem? (π q) hu'
  rw [(hπ q).2.1] at hw'
  rw [← hlen, hw, hw']
  have key {p u : ℕ} (hpu : IsWallEdge d.sphere p u) {x y : d.sphere.Space}
      (hx : d.sphere.support x.1 = {p}) (hy : d.sphere.support y.1 = {p, u}) :
      IsAhead d.sphere x y ↔ ¬ IsInward d.sphere p u := by
    have h₁ : x.1 u = 0 := by
      by_contra h
      have := (ne_zero_iff_mem_support x u).1 h
      rw [hx, Finset.mem_singleton] at this
      exact hpu.1 this.symm
    have h₂ : 0 < y.1 u := (y.2.1 u).lt_of_ne' ((ne_zero_iff_mem_support y u).2 (by simp [hy]))
    rw [isAhead_iff_or hpu (by rw [hx, hy]; simp), h₁]
    simp [h₂, h₂.le]
  have hlab {q : Puncture d.marks} {n u : ℕ} {w} (hu : (d.around q.1 q.2)[n]? = some u)
      (hw : (d.strand q.1 q.2).walls[n]? = some w) :
      d.sphere.label {(d.marks q.1)[q.2], u} = some ⟨2, w.1⟩ := by
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.1 hw
    exact ((d.isPuncture q.1 q.2).label_ends.get hn hn').1
  have hs : w'.2 = w.2 := by
    rw [key hpu' (hfπ q x₀ hx₀) hfx, key hpu hx₀ hx, not_iff_not, hi, hi', (hπ q).1] at hd
    exact (by decide : ∀ a b e : ℤˣ, (a = e ↔ b = e) → a = b) _ _ _ hd
  have hl : w'.1 = w.1 := by
    have h := hf.1 x
    rw [labelAt, labelAt, hfx, hx, hlab hu hw, hlab hu' (by rw [(hπ q).2.1, hw'])] at h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2
  rw [Prod.ext hl hs]

/-- The turns of a map with a ribbon braid. -/
theorem HasRibbonBraid.exists_isTurn (H : HasRibbonBraid h f β π r)
    (hf : f ∈ decoratedGroup d.sphere) : ∃ r', HasRibbonBraid h f β π r' ∧
      ∃ ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj,
        ∀ b i, (d.strand b i).IsTurn (r' ⟨b, i⟩) (ρ b i) := by
  let r' (q : Puncture d.marks) : ℤ := if (d.around q.1 q.2).length = 0 then 0 else r q
  have H' : HasRibbonBraid h f β π r' := by
    obtain ⟨hπ, hfπ, c, g, ε, hc, hg, hε, hr⟩ := H
    refine ⟨hπ, hfπ, c, g, ε, hc, hg, hε, fun q x₀ hx₀ => (hr q x₀ hx₀).mono fun x hx m u hu => ?_⟩
    have h₀ : (d.around q.1 q.2).length ≠ 0 := fun h => by
      simp [List.length_eq_zero_iff.1 h] at hu
    simp only [r', h₀, if_false]
    exact hx m u hu
  have hρ (b) (i) := (d.strand b i).exists_isTurn (r := r' ⟨b, i⟩)
    (fun h₀ => if_pos ((d.isPuncture b i).label_ends.length_eq.trans h₀))
    (H'.walls_eq hf ⟨b, i⟩)
  choose ρ hρ using hρ
  exact ⟨r', H', ρ, hρ⟩

/-- **Every map of a decorated sphere has a ribbon braid** and turns the lines, after a motion along
the walls. -/
theorem exists_isotopic_hasRibbonBraid (h : IsEquator d left right back) (hN : 0 < size d.marks)
    (like : HasLikeWalls d.around d.sphere d.strand) (f : d.sphere.Iso d.sphere) :
    ∃ f' β π r, Homeomorph.IsotopicThrough (decoratedGroup d.sphere) f.toHomeomorph f' ∧
      HasRibbonBraid h f' β π r ∧ ∃ ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj,
        ∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i) := by
  obtain ⟨f', hf, hf'⟩ := exists_isotopic_like like (toHomeomorph_mem_decoratedGroup f)
  choose π hπ using hf'
  obtain ⟨c, t, ε, hc⟩ := exists_isRadialChart h hN
  have hinj : Function.Injective π := fun p q hpq => by
    obtain ⟨x, hx⟩ := exists_support_eq_mark d p
    obtain ⟨y, hy⟩ := exists_support_eq_mark d q
    obtain rfl := f'.injective
      (eq_of_support_eq_singleton ((hπ p).2.2 x hx) (hpq ▸ (hπ q).2.2 y hy))
    have h := (hc.isEquatorChart.2.2.1 x p hx).symm.trans (hc.isEquatorChart.2.2.1 x q hy)
    exact bijective_place.1 (Fin.ext (by exact_mod_cast OnePoint.coe_injective h))
  obtain ⟨u, r, -, H⟩ := hc.exists_hasRibbonBraid
    ((isotopicThrough_top_of_iso (isDefectSphere_sphere h.toEquatorialSphere) f).trans
      (isotopicThrough_mono le_top hf)) hf.mem_right.1
    (π := .ofBijective π (Finite.injective_iff_bijective.1 hinj))
    (fun q => ⟨(hπ q).1, (hπ q).2.1⟩) fun q => (hπ q).2.2
  obtain ⟨r', H', hρ⟩ := H.exists_isTurn hf.mem_right
  exact ⟨f', _, _, r', hf, H', hρ⟩

end DefectTQFT.RTDefect
