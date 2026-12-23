/-
Homeomorphisms made products with a collar along a track on the end.
-/
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# A homeomorphism and a track on an end

A homeomorphism that is, on the end of a collar, the last map of a family of homeomorphisms of
the end starting at the identity is changed, in a thin part of the collar, to one that carries
the collar to the collar near the end.  Where it was already a product with the collar, the new
map runs through the family.

## Main results

* `DefectTQFT.exists_collar_track`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace DefectTQFT

/-- **Products along a track.**  Let `e` send the point `y` of the end to `q 1 y`, where `q` is a
family of bijections which is the identity up to time `1 / 3` and constant from time `2 / 3`.
Then there is a homeomorphism that carries the collar to the collar near the end, agrees with
`e` near the points away from the parts of depth at most `R`, and runs through the family over
the points where `e` is a product with the collar to a depth of at least `R`. -/
theorem exists_collar_track {W W' F : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [TopologicalSpace W'] [T2Space W'] [TopologicalSpace F] [CompactSpace F]
    {c : EuclideanHalfSpace 1 × F → W} {c' : EuclideanHalfSpace 1 × F → W'}
    (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') (e : W ≃ₜ W') {q : ℝ → F → F}
    (hq : Continuous fun z : ℝ × F => q z.1 z.2) (hbij : ∀ t, Bijective (q t))
    (h0 : ∀ t, t ≤ 1 / 3 → ∀ y, q t y = y) (h1 : ∀ t, 2 / 3 ≤ t → q t = q 1)
    (he : ∀ y, e (c (halfLineMk 0, y)) = c' (halfLineMk 0, q 1 y)) {R : ℝ} (hR : 0 < R) :
    ∃ (f : W ≃ₜ W') (δ : ℝ), 0 < δ ∧ (∀ p, halfLineCoord p.1 < δ / 3 → f (c p) = c' p) ∧
      (∀ w, w ∉ c '' {p | halfLineCoord p.1 ≤ R} → e w ∉ c' '' {p | halfLineCoord p.1 ≤ R} →
        f =ᶠ[𝓝 w] e) ∧
      ∀ (y : F) (r : ℝ), R ≤ r →
        (∀ s, 0 ≤ s → s < r → e (c (halfLineMk s, y)) = c' (halfLineMk s, q 1 y)) →
          ∀ s, 0 ≤ s → s < r → f (c (halfLineMk s, y)) = c' (halfLineMk s, q (s / δ) y) := by
  classical
  obtain ⟨Φ, hmono, -, hlo, hhi, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := R / 3) (b := R) (α₀ := 1) (β₀ := R / 3) (α₁ := 1) (β₁ := 0) (by linarith) one_pos one_pos
    (by linarith)
  set δ := R / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have hΦ0 : Φ 0 = δ := by rw [hlo 0 hδ.le]; ring
  have hΦR : ∀ t, R ≤ t → Φ t = t := fun t ht => by rw [hhi t ht]; ring
  have hΦnn : ∀ t, 0 ≤ t → δ ≤ Φ t := fun t ht => hΦ0 ▸ hmono.monotone ht
  set h := collarTwist c Φ with hh
  set h' := collarTwist c' Φ with hh'
  have hmk : ∀ p : EuclideanHalfSpace 1 × F,
      (halfLineMk (halfLineCoord p.1), p.2) = p := fun p => by rw [halfLineMk_coord]
  have hcoord : ∀ {s : ℝ}, 0 ≤ s → halfLineCoord (halfLineMk s) = s := fun hs =>
    halfLineCoord_mk_of_nonneg hs
  have happ : ∀ {s : ℝ} (y : F), 0 ≤ s → h (c (halfLineMk s, y)) = c (halfLineMk (Φ s), y) :=
    fun y hs => by rw [hh, collarTwist_apply hc.injective, halfLineMap_mk _ hs]
  have happ' : ∀ {s : ℝ} (y : F), 0 ≤ s → h' (c' (halfLineMk s, y)) = c' (halfLineMk (Φ s), y) :=
    fun y hs => by rw [hh', collarTwist_apply hc'.injective, halfLineMap_mk _ hs]
  -- the seam
  have hseam : ∀ {X : Type} (d : EuclideanHalfSpace 1 × F → X), Injective d → ∀ v p,
      collarTwist d Φ v = d p → halfLineCoord p.1 ≤ δ →
        v = d (halfLineMk 0, p.2) ∧ halfLineCoord p.1 = δ := by
    intro X d hd v p hv hp
    by_cases hr : v ∈ range d
    · obtain ⟨⟨a, y⟩, rfl⟩ := hr
      rw [collarTwist_apply hd] at hv
      obtain ⟨hv1, rfl⟩ := Prod.ext_iff.1 (hd hv)
      have hΦa : halfLineCoord p.1 = Φ (halfLineCoord a) := by
        rw [← hv1]
        exact hcoord (hδ.le.trans (hΦnn _ (halfLineCoord_nonneg a)))
      have ha : halfLineCoord a = 0 := le_antisymm
        (hmono.le_iff_le.1 (by rw [hΦ0, ← hΦa]; exact hp)) (halfLineCoord_nonneg a)
      exact ⟨by rw [← ha, halfLineMk_coord], by rw [hΦa, ha, hΦ0]⟩
    · rw [collarTwist_of_notMem_range hr] at hv
      exact absurd ⟨p, hv.symm⟩ hr
  -- the two pieces
  let L : Type := {p : EuclideanHalfSpace 1 × F // halfLineCoord p.1 ≤ δ}
  let π : L ⊕ W → W := Sum.elim (fun p => c p.1) h
  let g : L ⊕ W → W' :=
    Sum.elim (fun p => c' (p.1.1, q (halfLineCoord p.1.1 / δ) p.1.2)) fun v => h' (e v)
  have : CompactSpace L := by
    refine isCompact_iff_compactSpace.1 ?_
    have hL : {p : EuclideanHalfSpace 1 × F | halfLineCoord p.1 ≤ δ} =
        (halfLineMk '' Icc 0 δ) ×ˢ (univ : Set F) := by
      ext p
      constructor
      · exact fun hp => ⟨⟨_, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩, trivial⟩
      · rintro ⟨⟨s, hs, e'⟩, -⟩
        show halfLineCoord p.1 ≤ δ
        rw [← e', hcoord hs.1]
        exact hs.2
    show IsCompact {p : EuclideanHalfSpace 1 × F | halfLineCoord p.1 ≤ δ}
    rw [hL]
    exact (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
  have hhc : Continuous h := by
    exact (continuous_collarTwist_family hc (T := Unit) (φ := fun _ => Φ)
      (Φ.continuous.comp continuous_snd) (R := R) fun _ => hΦR).comp
        ((continuous_const : Continuous fun _ : W => ()).prodMk continuous_id)
  have hhc' : Continuous h' := by
    exact (continuous_collarTwist_family hc' (T := Unit) (φ := fun _ => Φ)
      (Φ.continuous.comp continuous_snd) (R := R) fun _ => hΦR).comp
        ((continuous_const : Continuous fun _ : W' => ()).prodMk continuous_id)
  have hπ : Continuous π := (hc.continuous.comp continuous_subtype_val).sumElim hhc
  have hg : Continuous g := by
    refine (hc'.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (hq.comp ((Continuous.div_const ?_ δ).prodMk
        (continuous_snd.comp continuous_subtype_val))))).sumElim (hhc'.comp e.continuous)
    exact continuous_halfLineCoord.comp (continuous_fst.comp continuous_subtype_val)
  have hcover : ∀ w, ∃ z, π z = w := fun w => by
    by_cases hw : w ∈ c '' {p | halfLineCoord p.1 < δ}
    · obtain ⟨p, hp, rfl⟩ := hw
      exact ⟨.inl ⟨p, le_of_lt hp⟩, rfl⟩
    · obtain ⟨v, hv⟩ := (range_collarTwist_of_strictMono hc.injective Φ hmono
          (by rw [hΦ0]; exact hδ.le)
        ▸ hΦ0 ▸ hw : w ∈ range (collarTwist c Φ))
      exact ⟨.inr v, hv⟩
  -- equal fibres
  have hinjh : ∀ {X : Type} (d : EuclideanHalfSpace 1 × F → X), Injective d →
      Injective (collarTwist d Φ) := fun d hd => injective_collarTwist hd
        (fun t ht => hδ.le.trans (hΦnn t ht)) hmono.injective.injOn
  have hfib : ∀ z z', π z = π z' ↔ g z = g z' := by
    have key : ∀ (p : L) (v : W), c p.1 = h v ↔
        c' (p.1.1, q (halfLineCoord p.1.1 / δ) p.1.2) = h' (e v) := fun p v => by
      have hmkδ : halfLineCoord p.1.1 = δ → halfLineMk δ = p.1.1 := fun hp => by
        simpa [hp] using halfLineMk_coord p.1.1
      constructor
      · intro hpv
        obtain ⟨rfl, hp⟩ := hseam c hc.injective v p.1 hpv.symm p.2
        rw [he, happ' _ le_rfl, hΦ0, hmkδ hp,
          show halfLineCoord p.1.1 / δ = 1 by rw [div_eq_one_iff_eq hδ.ne']; exact hp]
      · intro hpv
        obtain ⟨hev, hp⟩ := hseam c' hc'.injective (e v) (_, _) hpv.symm p.2
        rw [show halfLineCoord p.1.1 / δ = 1 by rw [div_eq_one_iff_eq hδ.ne']; exact hp,
          ← he] at hev
        rw [e.injective hev, happ _ le_rfl, hΦ0, hmkδ hp]
    rintro (p | v) (p' | v')
    · refine ⟨fun hpp => by rw [Subtype.ext (hc.injective hpp)], fun hpp => ?_⟩
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc'.injective hpp)
      dsimp only at e₁ e₂
      rw [e₁] at e₂
      exact congrArg c (Prod.ext e₁ ((hbij _).1 e₂))
    · exact key p v'
    · exact ⟨fun hpp => ((key p' v).1 hpp.symm).symm, fun hpp => ((key p' v).2 hpp.symm).symm⟩
    · exact ⟨fun hpp => congrArg (fun x => h' (e x)) (hinjh c hc.injective hpp),
        fun hpp => congrArg h (e.injective (hinjh c' hc'.injective hpp))⟩
  choose σ hσ using hcover
  set φ : W → W' := fun w => g (σ w)
  have hφπ : ∀ z, φ (π z) = g z := fun z => (hfib _ _).1 (hσ _)
  have hφc : Continuous φ := by
    rw [((hπ.isClosedMap).isQuotientMap hπ fun w => ⟨σ w, hσ w⟩).continuous_iff]
    exact (funext hφπ : φ ∘ π = g) ▸ hg
  have hφbij : Bijective φ := by
    refine ⟨fun w w' hww => ?_, fun w' => ?_⟩
    · rw [← hσ w, ← hσ w']
      exact (hfib _ _).2 hww
    by_cases hw : w' ∈ c' '' {p | halfLineCoord p.1 < δ}
    · obtain ⟨p, hp, rfl⟩ := hw
      obtain ⟨y, hy⟩ := (hbij (halfLineCoord p.1 / δ)).2 p.2
      exact ⟨π (.inl ⟨(p.1, y), le_of_lt hp⟩), (hφπ _).trans (congrArg c' (Prod.ext rfl hy))⟩
    · obtain ⟨u, hu⟩ := (range_collarTwist_of_strictMono hc'.injective Φ hmono
          (by rw [hΦ0]; exact hδ.le)
        ▸ hΦ0 ▸ hw : w' ∈ range (collarTwist c' Φ))
      obtain ⟨v, rfl⟩ := e.surjective u
      exact ⟨π (.inr v), (hφπ _).trans hu⟩
  refine ⟨hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφbij), δ, hδ, fun p hp => ?_,
    fun w hw hew => ?_, fun y r hr hprod s hs hsr => ?_⟩
  · refine (hφπ (.inl ⟨p, by linarith⟩)).trans (congrArg c' (Prod.ext rfl ?_))
    exact h0 _ (by rw [div_le_iff₀ hδ]; linarith) _
  · filter_upwards [(isClosed_image_halfLineCoord_le hc.continuous R).isOpen_compl.mem_nhds hw,
      e.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_image_halfLineCoord_le hc'.continuous R).isOpen_compl.mem_nhds hew)]
      with z hz hez
    refine Eq.trans ?_ (collarTwist_of_notMem_image hc'.injective hΦR hez)
    exact (congrArg φ (collarTwist_of_notMem_image hc.injective hΦR hz).symm).trans (hφπ (.inr z))
  · rcases le_or_gt s δ with hsδ | hsδ
    · refine (hφπ (.inl ⟨(halfLineMk s, y), by rwa [hcoord hs]⟩)).trans ?_
      exact congrArg (fun a => c' (halfLineMk s, q (a / δ) y)) (hcoord hs)
    · set t := Φ.symm s
      have hst : Φ t = s := Φ.apply_symm_apply s
      have ht : 0 ≤ t := by
        by_contra hneg
        have := hmono (not_le.1 hneg)
        rw [hst, hΦ0] at this
        linarith
      have htr : t < r := by
        by_contra hle
        have : Φ t = t := hΦR t (hr.trans (not_lt.1 hle))
        linarith
      rw [h1 (s / δ) (by rw [le_div_iff₀ hδ]; linarith), ← hst, ← happ y ht]
      refine (hφπ (.inr _)).trans ?_
      show h' (e (c (halfLineMk t, y))) = _
      rw [hprod t ht htr, happ' _ ht]

end DefectTQFT
