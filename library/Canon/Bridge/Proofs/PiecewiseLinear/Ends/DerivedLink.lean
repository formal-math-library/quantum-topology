/-
Sign changes at the centres of a derived subdivision.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Derived
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SaddleLevel

/-!
# Sign changes at the centres of a derived subdivision

The link of the centre of a face in a derived subdivision consists of the chains of faces
comparable to it.  So the part of the link on the other side is given by a set of faces, which is
connected when comparability connects it and whose Euler characteristic is one less the count of
its chains, the empty one included.

## Main definitions and results

* `Canon.Ends.chainEuler`: the alternating count of the chains in a set of faces.
* `Canon.Ends.chainEuler_eq_zero_of_forall`, `Canon.Ends.chainEuler_union`: cones and two levels.
* `Canon.Ends.SameRegions.trans`: equal regions compose.
* `Canon.Ends.sameRegions_of_flip`: the sign change at a centre with a disc on the other side.
* `Canon.Ends.isSaddle_of_circle`: the saddle at a centre with an annulus on the other side.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

section Chains

variable {α : Type*} [DecidableEq α] {X Y : Finset (Finset α)} {x : Finset α}

/-- Two sets of which one contains the other. -/
abbrev Comparable (s t : Finset α) : Prop := s ⊆ t ∨ t ⊆ s

omit [DecidableEq α] in
/-- Comparability is symmetric. -/
theorem Comparable.symm {s t : Finset α} (h : Comparable s t) : Comparable t s := Or.symm h

/-- The alternating count of the chains in a set, the empty one included. -/
def chainEuler (X : Finset (Finset α)) : ℤ :=
  ∑ C ∈ X.powerset.filter (fun C ↦ ∀ a ∈ C, ∀ b ∈ C, Comparable a b), (-1) ^ C.card

/-- The chains when one more set is added. -/
theorem chainEuler_insert (hx : x ∉ X) :
    chainEuler (insert x X) = chainEuler X - chainEuler (X.filter (Comparable x ·)) := by
  simp only [chainEuler, Finset.sum_filter]
  rw [Finset.sum_powerset_insert hx, sub_eq_add_neg, add_right_inj, ← Finset.sum_neg_distrib]
  refine (Finset.sum_subset (Finset.powerset_mono.2 (Finset.filter_subset _ _))
    fun C hC hC' ↦ if_neg fun h ↦ hC' (Finset.mem_powerset.2 fun a ha ↦ Finset.mem_filter.2
      ⟨Finset.mem_powerset.1 hC ha,
        h x (Finset.mem_insert_self x C) a (Finset.mem_insert_of_mem ha)⟩)).symm.trans
    (Finset.sum_congr rfl fun C hC ↦ ?_)
  have hsub := Finset.mem_powerset.1 hC
  have hxC : x ∉ C := fun h ↦ hx (Finset.mem_filter.1 (hsub h)).1
  have hiff : (∀ a ∈ insert x C, ∀ b ∈ insert x C, Comparable a b) ↔
      ∀ a ∈ C, ∀ b ∈ C, Comparable a b := by
    refine ⟨fun h a ha b hb ↦ h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb),
      fun h a ha b hb ↦ ?_⟩
    rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
    · exact .inl (ha'.trans hb'.symm).le
    · exact ha' ▸ (Finset.mem_filter.1 (hsub hb')).2
    · exact hb' ▸ (Finset.mem_filter.1 (hsub ha')).2.symm
    · exact h a ha' b hb'
  simp only [hiff, Finset.card_insert_of_notMem hxC, pow_succ]
  split_ifs <;> ring

/-- With a set comparable to all, the chains cancel. -/
theorem chainEuler_eq_zero_of_forall (hx : x ∈ X) (h : ∀ y ∈ X, Comparable x y) :
    chainEuler X = 0 := by
  rw [← Finset.insert_erase hx, chainEuler_insert (Finset.notMem_erase x X),
    Finset.filter_true_of_mem fun y hy ↦ h y (Finset.mem_of_mem_erase hy), sub_self]

/-- With no two comparable, only single sets count. -/
theorem chainEuler_antichain (h : ∀ a ∈ X, ∀ b ∈ X, Comparable a b → a = b) :
    chainEuler X = 1 - X.card := by
  induction X using Finset.induction_on with
  | empty => simp [chainEuler, Finset.filter_singleton]
  | @insert a X ha ih =>
    rw [chainEuler_insert ha, ih fun b hb c hc ↦
        h b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc),
      Finset.filter_eq_empty_iff.2 fun b hb hab ↦
        ha (h a (Finset.mem_insert_self a X) b (Finset.mem_insert_of_mem hb) hab ▸ hb),
      Finset.card_insert_of_notMem ha]
    simp [chainEuler, Finset.filter_singleton]

/-- Two levels: the single sets, less the comparable pairs. -/
theorem chainEuler_union (hXY : Disjoint X Y) (hX : ∀ a ∈ X, ∀ b ∈ X, Comparable a b → a = b)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, Comparable a b → a = b) :
    chainEuler (X ∪ Y) =
      1 - X.card - Y.card + ∑ y ∈ Y, ((X.filter (Comparable y ·)).card : ℤ) := by
  induction Y using Finset.induction_on with
  | empty => simp [chainEuler_antichain hX]
  | @insert a Y ha ih =>
    have haX : a ∉ X := fun h ↦
      Finset.disjoint_left.1 hXY h (Finset.mem_insert_self a Y)
    have hf : (X ∪ Y).filter (Comparable a ·) = X.filter (Comparable a ·) := by
      rw [Finset.filter_union, Finset.filter_eq_empty_iff.2 fun b hb hab ↦
        ha (hY a (Finset.mem_insert_self a Y) b (Finset.mem_insert_of_mem hb) hab ▸ hb),
        Finset.union_empty]
    rw [Finset.union_insert, chainEuler_insert (by simp [haX, ha]),
      ih (Finset.disjoint_of_subset_right (Finset.subset_insert a Y) hXY) fun b hb c hc ↦
        hY b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc), hf,
      chainEuler_antichain fun b hb c hc ↦ hX b (Finset.mem_filter.1 hb).1 c
        (Finset.mem_filter.1 hc).1, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    push_cast
    ring

end Chains

section Regions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K₀ K K' K'' : SimplicialComplex ℝ E} {v : E} {P P' P'' : E → ℝ}

/-- Regions which agree with a second pair which agree with a third agree with it. -/
theorem SameRegions.trans (h₁ : SameRegions K₀ K v P K' P') (h₂ : SameRegions K₀ K' v P' K'' P'') :
    SameRegions K₀ K v P K'' P'' := by
  obtain ⟨⟨g, hg, hgl, hgv⟩, k, hk, hkl, hkb⟩ := h₁
  obtain ⟨⟨g', hg', hgl', hgv'⟩, k', hk', hkl', hkb'⟩ := h₂
  exact ⟨⟨g ∘ g', ⟨hg.isPiecewiseAffineOn.comp hg'.isPiecewiseAffineOn hg'.bijOn.mapsTo,
      hg.bijOn.comp hg'.bijOn⟩, by rw [image_comp, hgl', hgl], by simp [hgv', hgv]⟩,
    k ∘ k', ⟨hk.isPiecewiseAffineOn.comp hk'.isPiecewiseAffineOn hk'.bijOn.mapsTo,
      hk.bijOn.comp hk'.bijOn⟩, by rw [image_comp, hkl', hkl],
      fun y hy ↦ by simp [hkb' y hy, hkb y hy]⟩

end Regions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K K' : SimplicialComplex ℝ E} {v u : E} {c : Finset E → E} {Q : E → ℝ}
  {pos : Prop}

/-- A sign change at a vertex with a disc on the other side, for either sign. -/
theorem sameRegions_changedSign (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K' v Q pos) (hu : ({u} : Finset E) ∈ K'.faces) (huv : u ≠ v)
    (hub : u ∉ baseSet K₀ v)
    (hne : ∃ a, IsOpposite (starTets h.finite u) (posVertices K' Q h.finite) u a)
    (hne' : ∃ b, IsOpposite (starTets h.finite u) (posVertices K' (changedSign Q u) h.finite) u b)
    (hconn : ∀ a b, IsOpposite (starTets h.finite u) (posVertices K' Q h.finite) u a →
      IsOpposite (starTets h.finite u) (posVertices K' Q h.finite) u b →
        Relation.ReflTransGen
          (OppositeAdj (starTets h.finite u) (posVertices K' Q h.finite) u) a b)
    (hχ : oppositeEuler (starTets h.finite u) (posVertices K' Q h.finite) u = 1) :
    SameRegions K₀ K' v Q K' (changedSign Q u) ∧
      eulerChar (levelSurface K' (changedSign Q u) h.finite) =
        eulerChar (levelSurface K' Q h.finite) ∧
      (TriangleSurface.IsConnected (levelSurface K' Q h.finite) →
        TriangleSurface.IsConnected (levelSurface K' (changedSign Q u) h.finite)) := by
  obtain ⟨hR, -⟩ := h.isInteriorStar hK₀ hu huv hub
  have h0 := h.ne_zero {u} hu u (Finset.mem_singleton_self u)
  have hflip := isFlip_posVertices (hK := h.finite) hu h0
  have hdisc := hR.isDisc_frontier hflip hne hne' hconn hχ
  have hconn' := fun a b ha hb ↦ hR.oppositeAdj_flip_of_isDisc (a := a) (b := b) hflip hdisc ha hb
  have hsum := hR.oppositeEuler_add hflip
  have h4 : ∀ q ∈ topFaces h.finite 3, q.card = 4 := fun q hq ↦ ((mem_topFaces h.finite).1 hq).2
  have hd := hR.eulerChar_frontier_flip (Q := topFaces h.finite 3) hflip h4 rfl
  refine ⟨?_, ?_, fun hS ↦ hR.isConnected_frontier_flip hflip h4 rfl hS hne hne' hconn'⟩
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · exact (IsDiscFlip.sameRegions ⟨hu, huv, hub, hneg, hne, hne', hconn, hχ⟩ hK₀ h).1
    · have hd' : IsDiscFlip K₀ K' v (changedSign Q u) h.finite u :=
        ⟨hu, huv, hub, by simpa [changedSign] using hpos, hne',
          by rw [changedSign_changedSign]; exact hne, hconn', by linarith⟩
      have := (hd'.sameRegions hK₀ (h.changedSign huv hub)).2
      rwa [changedSign_changedSign] at this
  · rw [hχ] at hd hsum
    linarith

variable {hc : IsCentreMap K c} {hK : K.faces.Finite} {s : Finset E}

/-- The faces at a centre on the other side. -/
def otherSide (hK : K.faces.Finite) (c : Finset E → E) (Q : E → ℝ) (s : Finset E) :
    Finset (Finset E) :=
  hK.toFinset.filter fun t ↦ t ≠ s ∧ Comparable s t ∧ ¬ (0 < Q (c t) ↔ 0 < Q (c s))

omit [FiniteDimensional ℝ E] in
/-- Membership on the other side. -/
theorem mem_otherSide {t : Finset E} :
    t ∈ otherSide hK c Q s ↔
      t ∈ K.faces ∧ t ≠ s ∧ Comparable s t ∧ ¬ (0 < Q (c t) ↔ 0 < Q (c s)) := by
  simp [otherSide]

omit [FiniteDimensional ℝ E] in
/-- The link of a centre consists of the chains comparable to its face. -/
theorem mem_linkSimplices_derived (hc : IsCentreMap K c)
    (hpure : ∀ x ∈ (derived K c hc).faces, c s ∈ x →
      ∃ q ∈ starTets (finite_derived (hc := hc) hK) (c s), x ⊆ q)
    (hs : s ∈ K.faces) {x : Finset E} :
    x ∈ linkSimplices (starTets (finite_derived (hc := hc) hK) (c s)) (c s) ↔
      ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ s ∉ C ∧ (∀ t ∈ C, Comparable s t) ∧
        C.image c = x := by
  rw [mem_linkSimplices]
  constructor
  · rintro ⟨hne, ⟨q, hq, hxq⟩, hux⟩
    obtain ⟨⟨hqf, -⟩, huq⟩ := mem_starTets.1 hq
    obtain ⟨D, hD, -, rfl⟩ := mem_derived.1 hqf
    obtain ⟨s', hs', he⟩ := Finset.mem_image.1 huq
    obtain rfl := hc.injOn (hD.1 s' hs') hs he
    have himg : (D.filter (c · ∈ x)).image c = x := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hz⟩, e⟩ ↦ e ▸ hz, fun hz ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (hxq hz)
        exact ⟨t, ⟨ht, hz⟩, rfl⟩⟩
    refine ⟨D.filter (c · ∈ x), hD.mono (Finset.filter_subset _ _), ?_,
      fun h ↦ hux (Finset.mem_filter.1 h).2,
      fun t ht ↦ hD.2 s' hs' t (Finset.mem_filter.1 ht).1, himg⟩
    rw [← Finset.image_nonempty (f := c), himg]
    exact hne
  · rintro ⟨C, hC, hne, hsC, hcomp, rfl⟩
    have hins : IsFaceChain K (insert s C) := by
      refine ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hs, hC.1⟩, fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact .inl (ha'.trans hb'.symm).le
      · exact ha' ▸ hcomp b hb'
      · exact hb' ▸ (hcomp a ha').symm
      · exact hC.2 a ha' b hb'
    obtain ⟨q, hq, hxq⟩ := hpure ((insert s C).image c)
      (mem_derived.2 ⟨_, hins, Finset.insert_nonempty _ _, rfl⟩)
      (Finset.mem_image_of_mem c (Finset.mem_insert_self s C))
    refine ⟨hne.image c,
      ⟨q, hq, (Finset.image_subset_image (Finset.subset_insert s C)).trans hxq⟩, fun h ↦ ?_⟩
    obtain ⟨t, ht, he⟩ := Finset.mem_image.1 h
    exact hsC (hc.injOn (hC.1 t ht) hs he ▸ ht)

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ (derived K c hc) v Q pos)
  (hs : s ∈ K.faces) (hsv : c s ≠ v) (hsb : c s ∉ baseSet K₀ v)
include hK₀ h hs hsv hsb

/-- The opposite vertices at a centre, their edges, and their characteristic. -/
theorem opposite_derived :
    (∀ a, IsOpposite (starTets h.finite (c s)) (posVertices (derived K c hc) Q h.finite) (c s) a ↔
      ∃ t ∈ otherSide hK c Q s, c t = a) ∧
    (∀ t ∈ otherSide hK c Q s, ∀ r ∈ otherSide hK c Q s, Comparable t r →
      OppositeAdj (starTets h.finite (c s)) (posVertices (derived K c hc) Q h.finite) (c s)
        (c t) (c r)) ∧
    oppositeEuler (starTets h.finite (c s)) (posVertices (derived K c hc) Q h.finite) (c s) =
      1 - chainEuler (otherSide hK c Q s) := by
  classical
  set X := otherSide hK c Q s
  set R := starTets h.finite (c s)
  set A := posVertices (derived K c hc) Q h.finite
  obtain ⟨-, hpure⟩ := h.isInteriorStar hK₀ (singleton_mem_derived.2 ⟨s, hs, rfl⟩) hsv hsb
  have hlink : ∀ {x}, x ∈ linkSimplices R (c s) ↔ ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ s ∉ C ∧
      (∀ t ∈ C, Comparable s t) ∧ C.image c = x := mem_linkSimplices_derived (hK := hK) hc hpure hs
  have hA : ∀ {t}, t ∈ K.faces → (c t ∈ A ↔ 0 < Q (c t)) := fun {t} ht ↦
    mem_posVertices.trans (and_iff_right ⟨{c t}, singleton_mem_derived.2 ⟨t, ht, rfl⟩,
      Finset.mem_singleton_self _⟩)
  have hside : ∀ {t}, t ∈ K.faces →
      ((c t ∈ A ↔ c s ∉ A) ↔ ¬ (0 < Q (c t) ↔ 0 < Q (c s))) := fun {t} ht ↦ by
    rw [hA ht, hA hs]
    tauto
  have hopp : ∀ a, IsOpposite R A (c s) a ↔ ∃ t ∈ X, c t = a := by
    refine fun a ↦ ⟨fun ⟨hl, hiff⟩ ↦ ?_, ?_⟩
    · obtain ⟨C, hC, ⟨t, ht⟩, hsC, hcomp, he⟩ := hlink.1 hl
      obtain rfl : c t = a := Finset.mem_singleton.1 (he ▸ Finset.mem_image_of_mem c ht)
      exact ⟨t, mem_otherSide.2 ⟨hC.1 t ht, fun e ↦ hsC (e ▸ ht), hcomp t ht,
        (hside (hC.1 t ht)).1 hiff⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨htK, hts, htc, htQ⟩ := mem_otherSide.1 ht
      exact ⟨hlink.2 ⟨{t}, ⟨by simpa using htK, by simp⟩, Finset.singleton_nonempty t,
        by simpa using hts.symm, by simpa using htc, Finset.image_singleton c t⟩,
        (hside htK).2 htQ⟩
  refine ⟨hopp, fun t ht r hr htr ↦ ⟨(hopp _).2 ⟨t, ht, rfl⟩, (hopp _).2 ⟨r, hr, rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨htK, hts, htc, -⟩ := mem_otherSide.1 ht
    obtain ⟨hrK, hrs, hrc, -⟩ := mem_otherSide.1 hr
    obtain ⟨-, ⟨q, hq, hsub⟩, -⟩ := mem_linkSimplices.1 (hlink.2 ⟨{t, r},
      ⟨by simp [htK, hrK], by simp [htr, htr.symm]⟩, Finset.insert_nonempty _ _,
      by simp [hts.symm, hrs.symm], by simp [htc, hrc], rfl⟩)
    exact ⟨q, hq, hsub (Finset.mem_image_of_mem c (by simp)),
      hsub (Finset.mem_image_of_mem c (by simp))⟩
  · set Ch := X.powerset.filter fun C ↦ ∀ a ∈ C, ∀ b ∈ C, Comparable a b
    have hXK : ∀ C ∈ Ch, ∀ t ∈ C, t ∈ K.faces := fun C hC t ht ↦
      (mem_otherSide.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1 ht)).1
    have hset : (linkSimplices R (c s)).filter (fun x ↦ ∀ a ∈ x, (a ∈ A ↔ c s ∉ A)) =
        (Ch.erase ∅).image (Finset.image c) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hall⟩
        obtain ⟨C, hC, hne, hsC, hcomp, rfl⟩ := hlink.1 hx
        refine ⟨C, ⟨hne.ne_empty, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun t ht ↦
          mem_otherSide.2 ⟨hC.1 t ht, fun e ↦ hsC (e ▸ ht), hcomp t ht,
            (hside (hC.1 t ht)).1 (hall _ (Finset.mem_image_of_mem c ht))⟩, hC.2⟩⟩, rfl⟩
      · rintro ⟨C, ⟨hne, hC⟩, rfl⟩
        have hCX := Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1
        refine ⟨hlink.2 ⟨C, ⟨hXK C hC, (Finset.mem_filter.1 hC).2⟩,
          Finset.nonempty_of_ne_empty hne, fun hsC ↦ (mem_otherSide.1 (hCX hsC)).2.1 rfl,
          fun t ht ↦ (mem_otherSide.1 (hCX ht)).2.2.1, rfl⟩, fun a ha ↦ ?_⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
        exact (hside (hXK C hC t ht)).2 (mem_otherSide.1 (hCX ht)).2.2.2
    have hempty : (∅ : Finset (Finset E)) ∈ Ch := Finset.mem_filter.2 ⟨by simp, by simp⟩
    have hinjC : ∀ C ∈ Ch, Set.InjOn c C := fun C hC ↦ hc.injOn.mono fun t ht ↦ hXK C hC t ht
    rw [oppositeEuler, alternatingCount, hset, Finset.sum_image, Finset.sum_congr rfl fun C hC ↦
      by rw [Finset.card_image_of_injOn (hinjC C (Finset.mem_of_mem_erase hC))],
      Finset.sum_erase_eq_sub hempty, chainEuler]
    · simp [Ch]
    · intro C hC D hD he
      have hC' := Finset.mem_of_mem_erase hC
      have hD' := Finset.mem_of_mem_erase hD
      ext t
      constructor <;> intro ht
      · obtain ⟨t', ht', e⟩ := Finset.mem_image.1
          ((show C.image c = D.image c from he) ▸ Finset.mem_image_of_mem c ht)
        exact hc.injOn (hXK D hD' t' ht') (hXK C hC' t ht) e ▸ ht'
      · obtain ⟨t', ht', e⟩ := Finset.mem_image.1
          ((show D.image c = C.image c from he.symm) ▸ Finset.mem_image_of_mem c ht)
        exact hc.injOn (hXK C hC' t' ht') (hXK D hD' t ht) e ▸ ht'

omit [FiniteDimensional ℝ E] hK₀ hsv hsb in
/-- The faces on the other side after the change are those on the side of the centre. -/
theorem exists_opposite_changedSign {t : Finset E} (ht : t ∈ K.faces) (hts : t ≠ s)
    (hcomp : Comparable s t) (hiff : 0 < Q (c t) ↔ 0 < Q (c s)) :
    t ∈ otherSide hK c (changedSign Q (c s)) s := by
  have hne : c t ≠ c s := fun e ↦ hts (hc.injOn ht hs e)
  have h0 := h.ne_zero {c s} (singleton_mem_derived.2 ⟨s, hs, rfl⟩) (c s)
    (Finset.mem_singleton_self _)
  refine mem_otherSide.2 ⟨ht, hts, hcomp, ?_⟩
  simp only [changedSign, ne_eq, hne, not_false_eq_true, Function.update_of_ne,
    Function.update_self, neg_pos]
  rintro h'
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · exact lt_asymm h1 (hiff.1 (h'.2 h1))
  · exact lt_asymm h1 (h'.1 (hiff.2 h1))

/-- The sign change at a centre with a disc on the other side. -/
theorem sameRegions_of_flip (hne : (otherSide hK c Q s).Nonempty)
    (hconn : ∀ t ∈ otherSide hK c Q s, ∀ r ∈ otherSide hK c Q s, Relation.ReflTransGen
      (fun a b ↦ a ∈ otherSide hK c Q s ∧ b ∈ otherSide hK c Q s ∧ Comparable a b) t r)
    (hχ : chainEuler (otherSide hK c Q s) = 0)
    (hown : ∃ t ∈ K.faces, t ≠ s ∧ Comparable s t ∧ (0 < Q (c t) ↔ 0 < Q (c s))) :
    SameRegions K₀ (derived K c hc) v Q (derived K c hc) (changedSign Q (c s)) ∧
      eulerChar (levelSurface (derived K c hc) (changedSign Q (c s)) h.finite) =
        eulerChar (levelSurface (derived K c hc) Q h.finite) ∧
      (TriangleSurface.IsConnected (levelSurface (derived K c hc) Q h.finite) →
        TriangleSurface.IsConnected
          (levelSurface (derived K c hc) (changedSign Q (c s)) h.finite)) := by
  obtain ⟨hopp, hadj, heuler⟩ := opposite_derived (hK := hK) hK₀ h hs hsv hsb
  obtain ⟨hopp', -, -⟩ := opposite_derived (hK := hK) hK₀ (h.changedSign hsv hsb) hs hsv hsb
  obtain ⟨t, ht, hts, hcomp, hiff⟩ := hown
  obtain ⟨t₀, ht₀⟩ := hne
  refine sameRegions_changedSign hK₀ h (singleton_mem_derived.2 ⟨s, hs, rfl⟩) hsv hsb
    ⟨c t₀, (hopp _).2 ⟨t₀, ht₀, rfl⟩⟩ ⟨c t, (hopp' _).2 ⟨t, exists_opposite_changedSign
      (hK := hK) h hs ht hts hcomp hiff, rfl⟩⟩ ?_ (by rw [heuler, hχ, sub_zero])
  intro a b ha hb
  obtain ⟨r₁, hr₁, rfl⟩ := (hopp a).1 ha
  obtain ⟨r₂, hr₂, rfl⟩ := (hopp b).1 hb
  exact (hconn r₁ hr₁ r₂ hr₂).lift c fun p q hpq ↦ hadj p hpq.1 q hpq.2.1 hpq.2.2

/-- The saddle at a centre with an annulus on the other side. -/
theorem isSaddle_of_circle (hne : (otherSide hK c Q s).Nonempty)
    (hconn : ∀ t ∈ otherSide hK c Q s, ∀ r ∈ otherSide hK c Q s, Relation.ReflTransGen
      (fun a b ↦ a ∈ otherSide hK c Q s ∧ b ∈ otherSide hK c Q s ∧ Comparable a b) t r)
    (hχ : chainEuler (otherSide hK c Q s) = 1)
    (hown : (otherSide hK c (changedSign Q (c s)) s).Nonempty)
    (hclass : ∃ B ⊆ otherSide hK c (changedSign Q (c s)) s, B.card ≤ 2 ∧
      ∀ t ∈ otherSide hK c (changedSign Q (c s)) s, ∃ r ∈ B, Relation.ReflTransGen
        (fun a b ↦ a ∈ otherSide hK c (changedSign Q (c s)) s ∧
          b ∈ otherSide hK c (changedSign Q (c s)) s ∧ Comparable a b) t r) :
    IsSaddle K₀ (derived K c hc) v Q h.finite (c s) := by
  obtain ⟨hopp, hadj, heuler⟩ := opposite_derived (hK := hK) hK₀ h hs hsv hsb
  obtain ⟨hopp', hadj', -⟩ := opposite_derived (hK := hK) hK₀ (h.changedSign hsv hsb) hs hsv hsb
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨t₁, ht₁⟩ := hown
  refine ⟨singleton_mem_derived.2 ⟨s, hs, rfl⟩, hsv, hsb, ⟨c t₀, (hopp _).2 ⟨t₀, ht₀, rfl⟩⟩,
    ⟨c t₁, (hopp' _).2 ⟨t₁, ht₁, rfl⟩⟩, fun a b ha hb ↦ ?_, by rw [heuler, hχ, sub_self], ?_⟩
  · obtain ⟨r₁, hr₁, rfl⟩ := (hopp a).1 ha
    obtain ⟨r₂, hr₂, rfl⟩ := (hopp b).1 hb
    exact (hconn r₁ hr₁ r₂ hr₂).lift c fun p q hpq ↦ hadj p hpq.1 q hpq.2.1 hpq.2.2
  · obtain ⟨B, hBsub, hB, hall⟩ := hclass
    refine ⟨B.image c, Finset.card_image_le.trans hB, fun b hb ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := (hopp' b).1 hb
    obtain ⟨r, hr, htr⟩ := hall t ht
    exact ⟨c r, Finset.mem_image_of_mem c hr, (hopp' _).2 ⟨r, hBsub hr, rfl⟩,
      htr.lift c fun p q hpq ↦ hadj' p hpq.1 q hpq.2.1 hpq.2.2⟩

end Canon.Ends
