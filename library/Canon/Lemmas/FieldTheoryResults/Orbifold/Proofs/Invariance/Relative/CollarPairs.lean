/-
Maps moving only a collar, up to homotopy of pairs.
-/
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Maps supported in a collar

A map of a space with a collar which fixes the points outside the inner half of the collar and
keeps that half and the edge is homotopic to the identity through maps keeping the edge: both are
joined to their composites with the map pressing the half onto the edge, and these two composites
differ only along the edge.

## Main results

* `FieldTheoryResults.Orbifold.homotopicWith_id_of_collar`: such maps are homotopic to the identity.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- At time `u` the points up to height `u / 2` go to height zero, those at height one stay. -/
def squashHeight (u t : I) : I :=
  Set.projIcc 0 1 zero_le_one (min (t : ℝ) (2 * t - u))

/-- It is continuous in both variables. -/
theorem continuous_squashHeight : Continuous fun p : I × I => squashHeight p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop)

/-- At time zero nothing moves. -/
theorem squashHeight_zero (t : I) : squashHeight 0 t = t := by
  have ht : min (t : ℝ) (2 * t - ((0 : I) : ℝ)) = t :=
    min_eq_left (by have := t.2.1; simp only [Icc.coe_zero]; linarith)
  rw [squashHeight, ht, projIcc_val]

/-- The top stays. -/
theorem squashHeight_top (u : I) : squashHeight u 1 = 1 :=
  projIcc_of_right_le _ (le_min le_rfl (by have := u.2.2; simp only [Icc.coe_one]; linarith))

/-- The bottom stays. -/
theorem squashHeight_bot (u : I) : squashHeight u 0 = 0 :=
  projIcc_of_le_left _ (min_le_of_left_le le_rfl)

/-- At time one the lower half goes to the bottom. -/
theorem squashHeight_one_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 2) : squashHeight 1 t = 0 :=
  projIcc_of_le_left _ (min_le_of_right_le (by simp only [Icc.coe_one]; linarith))

variable {X Z : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z] [CompactSpace Z]
  {c : C(Z × I, X)}

/-- A collar presses onto the edge through maps keeping the edge. -/
theorem exists_squash (hc : Injective c) (hopen : IsOpen (c '' {p | p.2 < 1})) :
    ∃ Φ : C(I × X, X), (∀ u z t, Φ (u, c (z, t)) = c (z, squashHeight u t)) ∧
      ∀ u, ∀ x ∉ range c, Φ (u, x) = x := by
  classical
  have hemb : IsClosedEmbedding c := c.continuous.isClosedEmbedding hc
  let φ : I × X → X := fun q => if h : q.2 ∈ range c then
    c (h.choose.1, squashHeight q.1 h.choose.2) else q.2
  have hφ : ∀ u z t, φ (u, c (z, t)) = c (z, squashHeight u t) := fun u z t => by
    have h : c (z, t) ∈ range c := mem_range_self _
    simp only [φ, dif_pos h]
    rw [hc h.choose_spec]
  have hout : ∀ u, ∀ x ∉ c '' {p | p.2 < 1}, φ (u, x) = x := fun u x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨⟨z, t⟩, rfl⟩ := h
      obtain rfl : t = 1 := le_antisymm le_top (not_lt.1 fun ht => hx ⟨(z, t), ht, rfl⟩)
      rw [hφ, squashHeight_top]
    · exact dif_neg h
  refine ⟨⟨φ, ?_⟩, hφ, fun u x hx => dif_neg hx⟩
  have huniv : (univ : Set (I × X)) = univ ×ˢ range c ∪ univ ×ˢ (c '' {p | p.2 < 1})ᶜ :=
    (eq_univ_of_forall fun q => (em (q.2 ∈ range c)).imp (fun h => ⟨trivial, h⟩)
      fun h => ⟨trivial, fun hq => h (image_subset_range _ _ hq)⟩).symm
  rw [← continuousOn_univ, huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hemb.isClosed_range)
    (isClosed_univ.prod hopen.isClosed_compl)
  · rw [continuousOn_iff_continuous_domRestrict]
    let e := hemb.isEmbedding.toHomeomorph
    have hcont : Continuous fun q : (univ ×ˢ range c : Set (I × X)) =>
        c ((e.symm ⟨q.1.2, q.2.2⟩).1, squashHeight q.1.1 (e.symm ⟨q.1.2, q.2.2⟩).2) := by
      have he : Continuous fun q : (univ ×ˢ range c : Set (I × X)) =>
          e.symm ⟨q.1.2, q.2.2⟩ := e.symm.continuous.comp (by fun_prop)
      exact c.continuous.comp ((continuous_fst.comp he).prodMk
        (continuous_squashHeight.comp (.prodMk (by fun_prop) (continuous_snd.comp he))))
    refine hcont.congr fun q => ?_
    obtain ⟨⟨z, t⟩, hzt⟩ := q.2.2
    have hz : e.symm ⟨q.1.2, q.2.2⟩ = (z, t) := e.symm_apply_eq.2 (Subtype.ext hzt.symm)
    rw [hz]
    show c (z, _) = φ q.1
    rw [show q.1 = (q.1.1, c (z, t)) by rw [hzt], hφ]
  · exact continuousOn_snd.congr fun q hq => hout q.1 q.2 hq.2

/-- The inner half of a collar is open. -/
theorem isOpen_lowerHalf (hc : Injective c) (hopen : IsOpen (c '' {p | p.2 < 1})) :
    IsOpen (c '' {p : Z × I | (p.2 : ℝ) < 1 / 2}) := by
  set O := c '' {p : Z × I | (p.2 : ℝ) < 1 / 2}
  have e : O = c '' {p | p.2 < 1} ∩ (c '' {p : Z × I | 1 / 2 ≤ (p.2 : ℝ)})ᶜ := by
    ext x
    constructor
    · rintro ⟨p, hp : (p.2 : ℝ) < 1 / 2, rfl⟩
      refine ⟨⟨p, show (p.2 : ℝ) < 1 by linarith, rfl⟩, ?_⟩
      rintro ⟨p', hp', e⟩
      rw [hc e] at hp'
      exact hp.not_ge hp'
    · rintro ⟨⟨p, -, rfl⟩, hn⟩
      exact ⟨p, show (p.2 : ℝ) < 1 / 2 from not_le.1 fun hp => hn ⟨p, hp, rfl⟩, rfl⟩
  rw [e]
  exact hopen.inter (((isClosed_le continuous_const (by fun_prop)).isCompact.image
    c.continuous).isClosed.isOpen_compl)

/-- **A map supported in the inner half of a collar** is homotopic to the identity through maps
keeping the edge. -/
theorem homotopicWith_id_of_collar (hc : Injective c) (hopen : IsOpen (c '' {p | p.2 < 1}))
    (k : C(X, X)) (hk₀ : MapsTo k (c '' {p | p.2 = 0}) (c '' {p | p.2 = 0}))
    (hkout : ∀ x ∉ c '' {p | (p.2 : ℝ) < 1 / 2}, k x = x)
    (hkin : MapsTo k (c '' {p | (p.2 : ℝ) < 1 / 2}) (c '' {p | (p.2 : ℝ) < 1 / 2})) :
    k.HomotopicWith (ContinuousMap.id X)
      fun f => MapsTo f (c '' {p | p.2 = 0}) (c '' {p | p.2 = 0}) := by
  classical
  obtain ⟨Φ, hΦ, hΦout⟩ := exists_squash hc hopen
  set B := c '' {p : Z × I | p.2 = 0}
  let P : C(X, X) → Prop := fun f => MapsTo f B B
  have hΦB : ∀ u, ∀ x ∈ B, Φ (u, x) ∈ B := by
    rintro u _ ⟨⟨z, t⟩, rfl : t = 0, rfl⟩
    exact ⟨(z, 0), rfl, by rw [hΦ, squashHeight_bot]⟩
  have hΦ0 : ∀ x, Φ (0, x) = x := fun x => by
    by_cases h : x ∈ range c
    · obtain ⟨⟨z, t⟩, rfl⟩ := h
      rw [hΦ, squashHeight_zero]
    · exact hΦout 0 x h
  let s : C(X, X) := ⟨fun x => Φ (1, x), by fun_prop⟩
  -- any map keeping the edge is joined to its composite with the pressing
  have hpress : ∀ f : C(X, X), P f → f.HomotopicWith (s.comp f) P := fun f hf =>
    ⟨{ toFun := fun q => Φ (q.1, f q.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun x => hΦ0 _
       map_one_left := fun x => rfl
       prop' := fun t x hx => hΦB t _ (hf hx) }⟩
  suffices hmid : (s.comp k).HomotopicWith s P from
    ((hpress k hk₀).trans hmid).trans
      ((hpress (ContinuousMap.id X) (mapsTo_id _)).trans (by
        rw [ContinuousMap.comp_id]; exact .refl s (fun x hx => hΦB 1 x hx))).symm
  -- the closed inner half
  set N := c '' {p : Z × I | (p.2 : ℝ) ≤ 1 / 2}
  set O := c '' {p : Z × I | (p.2 : ℝ) < 1 / 2}
  have hON : O ⊆ N := image_mono fun p (hp : (p.2 : ℝ) < 1 / 2) => hp.le
  have hkN : MapsTo k N N := by
    intro x hx
    by_cases h : x ∈ O
    · exact hON (hkin h)
    · exact (hkout x h).symm ▸ hx
  have hN : IsClosed N :=
    ((isClosed_le (by fun_prop) continuous_const).isCompact.image c.continuous).isClosed
  have hO : IsOpen O := isOpen_lowerHalf hc hopen
  -- on the inner half slide the point to which the edge is sent towards the middle
  let e := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let slide : I → I → I := fun u t =>
    Set.projIcc 0 1 zero_le_one ((1 - (u : ℝ)) * t + u * (1 / 2))
  have hslide : ∀ u (t : I), (t : ℝ) ≤ 1 / 2 → (slide u t : ℝ) ≤ 1 / 2 := fun u t ht => by
    have h1 : (0 : ℝ) ≤ (1 - (u : ℝ)) * t + u * (1 / 2) :=
      add_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) t.2.1) (mul_nonneg u.2.1 (by norm_num))
    have h2 : (1 - (u : ℝ)) * t + u * (1 / 2) ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.2 u.2.2)]
    rw [show slide u t = ⟨_, h1, h2.trans (by norm_num)⟩ from projIcc_of_mem _ _]
    exact h2
  have hslide0 : ∀ t : I, slide 0 t = t := fun t => by
    simp only [slide, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, projIcc_val]
  have hslide1 : ∀ t : I, slide 1 t = half := fun t => by
    simp only [slide, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact projIcc_of_mem _ half.2
  have hmoved : ∀ u, ∀ x (h : x ∈ N), k (c ((e.symm ⟨x, image_subset_range _ _ h⟩).1,
      slide u (e.symm ⟨x, image_subset_range _ _ h⟩).2)) ∈ N := fun u x h => by
    obtain ⟨p, hp, rfl⟩ := id h
    rw [show e.symm ⟨c p, image_subset_range _ _ h⟩ = p from e.symm_apply_eq.2 rfl]
    exact hkN ⟨(p.1, slide u p.2), hslide u p.2 hp, rfl⟩
  let Ψ : I × X → X := fun q => if h : q.2 ∈ N then
    c ((e.symm ⟨_, image_subset_range _ _ (hmoved q.1 q.2 h)⟩).1, 0) else s q.2
  have hΨ : ∀ u (p p' : Z × I), (p.2 : ℝ) ≤ 1 / 2 → k (c (p.1, slide u p.2)) = c p' →
      Ψ (u, c p) = c (p'.1, 0) := fun u p p' hp hp' => by
    have h : c p ∈ N := ⟨p, hp, rfl⟩
    simp only [Ψ, dif_pos h]
    congr 2
    refine congrArg Prod.fst (e.symm_apply_eq.2 (Subtype.ext ?_) : _ = p')
    show k (c (_, _)) = c p'
    rw [show e.symm ⟨c p, image_subset_range _ _ h⟩ = p from e.symm_apply_eq.2 rfl, hp']
  have hs : ∀ p : Z × I, (p.2 : ℝ) ≤ 1 / 2 → s (c p) = c (p.1, 0) := fun p hp => by
    show Φ (1, c (p.1, p.2)) = _
    rw [hΦ, squashHeight_one_of_le hp]
  have hΨout : ∀ u, ∀ x ∉ O, Ψ (u, x) = s x := fun u x hx => by
    by_cases h : x ∈ N
    · obtain ⟨⟨z, t⟩, ht, rfl⟩ := h
      have hte : t = half := Subtype.ext <| le_antisymm ht <|
        not_lt.1 fun hlt => hx ⟨(z, t), hlt, rfl⟩
      subst hte
      have hsl : slide u half = half := by
        simp only [slide, half]
        rw [show (1 - (u : ℝ)) * (1 / 2) + u * (1 / 2) = 1 / 2 by ring]
        exact projIcc_of_mem _ _
      rw [hΨ u _ (z, half) ht (by rw [hsl]; exact hkout _ hx), hs _ ht]
    · exact dif_neg h
  have hΨcont : Continuous Ψ := by
    have huniv : (univ : Set (I × X)) = univ ×ˢ N ∪ univ ×ˢ Oᶜ :=
      (eq_univ_of_forall fun q => (em (q.2 ∈ N)).imp (fun h => ⟨trivial, h⟩)
        fun h => ⟨trivial, fun hq => h (hON hq)⟩).symm
    rw [← continuousOn_univ, huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hN)
      (isClosed_univ.prod hO.isClosed_compl)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hp : Continuous fun q : (univ ×ˢ N : Set (I × X)) =>
          e.symm ⟨q.1.2, image_subset_range _ _ q.2.2⟩ := e.symm.continuous.comp (by fun_prop)
      have hm : Continuous fun q : (univ ×ˢ N : Set (I × X)) =>
          e.symm ⟨_, image_subset_range _ _ (hmoved q.1.1 q.1.2 q.2.2)⟩ := by
        refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
        exact k.continuous.comp (c.continuous.comp ((continuous_fst.comp hp).prodMk
          (continuous_projIcc.comp (by
            have := continuous_subtype_val.comp (continuous_snd.comp hp)
            fun_prop))))
      refine (c.continuous.comp ((continuous_fst.comp hm).prodMk
        (continuous_const (y := (0 : I))))).congr fun q => ?_
      show c (_, 0) = Ψ q.1
      simp only [Ψ, dif_pos q.2.2]
      rfl
    · exact (s.continuous.comp continuous_snd).continuousOn.congr
        fun q hq => hΨout q.1 q.2 hq.2
  refine ⟨{
    toFun := Ψ
    continuous_toFun := hΨcont
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_
    prop' := fun u x hx => ?_ }⟩
  · show Ψ (0, x) = s (k x)
    by_cases h : x ∈ N
    · obtain ⟨p, hp, rfl⟩ := id h
      obtain ⟨p', hp', he⟩ := hkN h
      rw [hΨ 0 p p' hp (by rw [hslide0]; exact he.symm), ← he, hs p' hp']
    · rw [hΨout 0 x fun hq => h (hON hq), hkout x fun hq => h (hON hq)]
  · show Ψ (1, x) = s x
    by_cases h : x ∈ N
    · obtain ⟨p, hp, rfl⟩ := id h
      have hmidO : c (p.1, half) ∉ O := by
        rintro ⟨p', hp', e⟩
        rw [hc e] at hp'
        exact lt_irrefl (1 / 2 : ℝ) hp'
      rw [hΨ 1 p (p.1, half) hp (by rw [hslide1]; exact hkout _ hmidO), hs p hp]
    · exact hΨout 1 x fun hq => h (hON hq)
  · show Ψ (u, x) ∈ B
    obtain ⟨p, hp : p.2 = 0, rfl⟩ := hx
    have hpN : c p ∈ N := ⟨p, by simp [hp], rfl⟩
    obtain ⟨p', -, he⟩ := hmoved u _ hpN
    rw [show e.symm ⟨c p, image_subset_range _ _ hpN⟩ = p from e.symm_apply_eq.2 rfl] at he
    exact ⟨(p'.1, 0), rfl, (hΨ u p p' (by simp [hp]) he.symm).symm⟩

end FieldTheoryResults.Orbifold
