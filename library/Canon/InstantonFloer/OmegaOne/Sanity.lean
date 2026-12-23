/-
Tests for the 2-complex made of the preimage of a surface and of one sheet of a doubled surface.
-/
import Canon.InstantonFloer.OmegaOne
import Canon.InstantonFloer.RegluedDoubleCover.Sanity
import Canon.Lemmas.InstantonFloer.BoundaryCirclesTwoSides
import Canon.Lemmas.InstantonFloer.CrossingComplex
import Canon.Lemmas.InstantonFloer.CylinderComplex
import Canon.Lemmas.InstantonFloer.DoubledPoints
import Canon.Lemmas.InstantonFloer.HemisphereComplex
import Canon.Lemmas.InstantonFloer.HemisphereRegluedCover
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for `SingularInstanton.omegaOne`

The points of the doubled space are of four kinds, and the tests decide for each kind whether it
lies on `ω₁`: the points over `ω` do; the points of the sheet labelled `-1` do; both points over
every point of `∂ω` do; the points of the sheet labelled `1` that are not over `ω` do not; and
the points off the surface that are not over `ω` do not.  The cover is a reglued double cover for
every allowed position in a Hausdorff 4-manifold, and any other one gives the same complex.  Its
class `w₁(Δ)` is dual to `∂ω`: a closed path lifts to a closed path exactly when it passes through
`∂ω` an even number of times.  `Σ₋` is a surface whose boundary is the two copies of `∂ω`.

In the example `Σ` is the plane of the points `(a, b, 0, 0)` of `ℝ⁴` and `ω` the hemisphere over
its unit circle: `Σ₋` is the disc of the copy `-1`, the outside of the disc of the copy `1`, and
both copies of the circle.  A surface lying in `Σ`, and a surface crossing `Σ` inside a common
hyperplane, a cylinder tangent to `ω` along its boundary, and a plane that misses `∂ω` are not
allowed positions; a surface crossing `ω` transversely in two interior points is allowed.
-/

namespace SingularInstanton

namespace OmegaOneSanity

open Set Topology
open scoped Manifold ContDiff

section Cover

open Filter

variable {S : Type} [TopologicalSpace S] {C : Set S} {D : Type*} [TopologicalSpace D] {p : C(D, S)}
  {sheet : p ⁻¹' Cᶜ → ℤˣ}

/-- Over a piece of the surface that the cut divides into two connected sides, the points of one
local sheet of the cover have one label over the first side and the other over the second. -/
theorem exists_label_sides (h : IsRegluedDoubleCover C p sheet) {e : OpenPartialHomeomorph D S}
    (he : ⇑p = e) {U A B : Set S} (hU : U ⊆ e.target) (hUo : IsOpen U) (hA : IsPreconnected A)
    (hB : IsPreconnected B) (hAB : U \ C = A ∪ B) {y : D} (hy : y ∈ e.source) (hyU : p y ∈ U)
    (hyC : p y ∈ C) : ∃ i : ℤˣ, ∀ z : p ⁻¹' Cᶜ, z.1 ∈ e.source →
      (p z ∈ A → sheet z = i) ∧ (p z ∈ B → sheet z = -i) := by
  have he' (z : D) : p z = e z := congrFun he z
  have hconst {V : Set S} (hV : IsPreconnected V) (hVAB : V ⊆ A ∪ B) {u v : p ⁻¹' Cᶜ}
      (hu : u.1 ∈ e.source) (hv : v.1 ∈ e.source) (hpu : p u ∈ V) (hpv : p v ∈ V) :
      sheet u = sheet v := by
    have hsub : V ⊆ U \ C := hVAB.trans hAB.ge
    refine RegluedDoubleCoverSanity.sheet_eq_of_isPreconnected h (hV.image e.symm
      (e.continuousOn_symm.mono fun x hx => hU (hsub hx).1)) ?_
      ⟨p u, hpu, by rw [he', e.left_inv hu]⟩ ⟨p v, hpv, by rw [he', e.left_inv hv]⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, he', e.right_inv (hU (hsub hx).1)]
    exact (hsub hx).2
  have hboth (i : ℤˣ) : ∃ u : p ⁻¹' Cᶜ, u.1 ∈ e.source ∧ p u ∈ A ∪ B ∧ sheet u = i := by
    obtain ⟨_, ⟨hz1, hz2⟩, u, hu, rfl⟩ := mem_closure_iff_nhds.1 (h.2.2.2.2 _ hyC i) _ (inter_mem
      (e.open_source.mem_nhds hy) (p.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds hyU)))
    exact ⟨u, hz1, hAB ▸ ⟨hz2, u.2⟩, hu⟩
  obtain ⟨u, hu, hpu, h1⟩ := hboth 1
  obtain ⟨v, hv, hpv, h2⟩ := hboth (-1)
  have hne : sheet u ≠ sheet v := by rw [h1, h2]; decide
  rcases hpu with hpu | hpu
  · have hpv := hpv.resolve_left fun h => hne (hconst hA subset_union_left hu hv hpu h)
    exact ⟨1, fun z hz => ⟨fun hzA => (hconst hA subset_union_left hz hu hzA hpu).trans h1,
      fun hzB => (hconst hB subset_union_right hz hv hzB hpv).trans h2⟩⟩
  · have hpv := hpv.resolve_right fun h => hne (hconst hB subset_union_right hu hv hpu h)
    exact ⟨-1, fun z hz => ⟨fun hzA => (hconst hA subset_union_left hz hv hzA hpv).trans h2,
      fun hzB => (hconst hB subset_union_right hz hu hzB hpu).trans (h1.trans (neg_neg 1).symm)⟩⟩

/-- If a local sheet has the label `-1` over the side `A` and `1` over the side `B`, the closure of
the sheet labelled `-1` consists there of all points that are not over `B`. -/
theorem mem_closure_sheet_iff (h : IsRegluedDoubleCover C p sheet) {e : OpenPartialHomeomorph D S}
    {U A B : Set S} (hB : IsOpen B) (hAB : U \ C = A ∪ B)
    (hlabel : ∀ z : p ⁻¹' Cᶜ, z.1 ∈ e.source →
      (p z ∈ A → sheet z = -1) ∧ (p z ∈ B → sheet z = - -1)) {z : D} (hz : z ∈ e.source)
    (hzU : p z ∈ U) : z ∈ closure (Subtype.val '' (sheet ⁻¹' {-1})) ↔ p z ∉ B := by
  refine ⟨fun hcl hzB => ?_, fun hzB => ?_⟩
  · obtain ⟨_, ⟨hw1, hw2⟩, w, hw, rfl⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem
      (e.open_source.mem_nhds hz) (p.continuous.continuousAt.preimage_mem_nhds (hB.mem_nhds hzB)))
    exact absurd (((hlabel w hw1).2 hw2).symm.trans hw) (by decide)
  · by_cases hzC : p z ∈ C
    · exact h.2.2.2.2 z hzC (-1)
    · exact subset_closure ⟨⟨z, hzC⟩, (hlabel ⟨z, hzC⟩ hz).1
        ((hAB ▸ ⟨hzU, hzC⟩ : p z ∈ A ∪ B).resolve_right hzB), rfl⟩

/-- **The closed sheet `-1` is a surface bounded by the preimage of the cut.** Let `y` and `y'` be
the two points of the cover over a point of the cut. Then the cut divides a neighbourhood `U` of the
point into two sides `A` and `B`, and of the two local sheets over `U` the closure of the sheet
labelled `-1` consists of the closed side `A` in the one through `y` and of the closed side `B` in
the one through `y'`. -/
theorem exists_sides (h : IsRegluedDoubleCover C p sheet) (hC : HasTwoSides C) {y y' : D}
    (hy : p y ∈ C) (hyy' : p y' = p y) (hne : y ≠ y') :
    ∃ (U A B : Set S) (V V' : Set D), IsOpen U ∧ p y ∈ U ∧ IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      U \ C = A ∪ B ∧ U ∩ C ⊆ closure A ∩ closure B ∧ IsOpen V ∧ IsOpen V' ∧ y ∈ V ∧ y' ∈ V' ∧
      BijOn p V U ∧ BijOn p V' U ∧
      (∀ z ∈ V, z ∈ closure (Subtype.val '' (sheet ⁻¹' {-1})) ↔ p z ∉ B) ∧
      ∀ z ∈ V', z ∈ closure (Subtype.val '' (sheet ⁻¹' {-1})) ↔ p z ∉ A := by
  obtain ⟨O, O', hO, hO', hyO, hyO', hdisj⟩ := h.1.isSeparatedMap y y' hyy'.symm hne
  obtain ⟨e₀, hye₀, hpe₀⟩ := h.1.isLocalHomeomorph y
  obtain ⟨e₀', hye₀', hpe₀'⟩ := h.1.isLocalHomeomorph y'
  obtain ⟨e, he, hye, heO⟩ :
      ∃ e : OpenPartialHomeomorph D S, ⇑p = e ∧ y ∈ e.source ∧ e.source ⊆ O :=
    ⟨e₀.restrOpen O hO, hpe₀, ⟨hye₀, hyO⟩, fun _ hx => hx.2⟩
  obtain ⟨e', he', hye', heO'⟩ :
      ∃ e' : OpenPartialHomeomorph D S, ⇑p = e' ∧ y' ∈ e'.source ∧ e'.source ⊆ O' :=
    ⟨e₀'.restrOpen O' hO', hpe₀', ⟨hye₀', hyO'⟩, fun _ hx => hx.2⟩
  obtain ⟨U, hU, hUo, hyU, A, B, hAo, hBo, hA, hB, hdAB, hAB, hcl⟩ := hC (p y) hy
    (e.target ∩ e'.target) (inter_mem
      (e.open_target.mem_nhds (congrFun he y ▸ e.map_source hye))
      (e'.open_target.mem_nhds (hyy' ▸ congrFun he' y' ▸ e'.map_source hye')))
  obtain ⟨i, hi⟩ := exists_label_sides h he (hU.trans inter_subset_left) hUo hA hB hAB hye hyU hy
  obtain ⟨i', hi'⟩ := exists_label_sides h he' (hU.trans inter_subset_right) hUo hA hB hAB hye'
    (hyy' ▸ hyU) (hyy' ▸ hy)
  have hbij {e : OpenPartialHomeomorph D S} (he : ⇑p = e) (hU : U ⊆ e.target) :
      IsOpen (e.source ∩ p ⁻¹' U) ∧ BijOn p (e.source ∩ p ⁻¹' U) U := by
    refine ⟨e.open_source.inter (hUo.preimage p.continuous), fun z hz => hz.2,
      fun z hz w hw h => ?_, fun u hu => ⟨e.symm u, ⟨e.map_target (hU hu), ?_⟩, ?_⟩⟩
    · exact e.injOn hz.1 hw.1 (by rwa [← he])
    · rw [mem_preimage, he, e.right_inv (hU hu)]
      exact hu
    · rw [he, e.right_inv (hU hu)]
  have hii' : i' = -i := by
    obtain ⟨u, hu⟩ : A.Nonempty := closure_nonempty_iff.1 ⟨p y, (hcl ⟨hyU, hy⟩).1⟩
    have huU : u ∈ U \ C := hAB ▸ Or.inl hu
    obtain ⟨z, hz, hzu⟩ := (hbij he (hU.trans inter_subset_left)).2.surjOn huU.1
    obtain ⟨z', hz', hzu'⟩ := (hbij he' (hU.trans inter_subset_right)).2.surjOn huU.1
    have hzC : z ∈ p ⁻¹' Cᶜ := by rw [mem_preimage, hzu]; exact huU.2
    have hzC' : z' ∈ p ⁻¹' Cᶜ := by rw [mem_preimage, hzu']; exact huU.2
    refine (units_int_eq_or i i').resolve_left fun h0 => disjoint_left.1 hdisj (heO hz.1) ?_
    have := h.2.2.2.1 ⟨z, hzC⟩ ⟨z', hzC'⟩ (hzu.trans hzu'.symm) (by
      rw [(hi ⟨z, hzC⟩ hz.1).1 (hzu ▸ hu), (hi' ⟨z', hzC'⟩ hz'.1).1 (hzu' ▸ hu), h0])
    obtain rfl : z = z' := congrArg Subtype.val this
    exact heO' hz'.1
  have hV := hbij he (hU.trans inter_subset_left)
  have hV' := hbij he' (hU.trans inter_subset_right)
  have hyU' : p y' ∈ U := hyy' ▸ hyU
  subst hii'
  rcases Int.units_eq_one_or i with rfl | rfl
  · exact ⟨U, B, A, _, _, hUo, hyU, hBo, hAo, hdAB.symm, hAB.trans (union_comm A B),
      fun u hu => (hcl hu).symm, hV.1, hV'.1, ⟨hye, hyU⟩, ⟨hye', hyU'⟩, hV.2, hV'.2,
      fun z hz => mem_closure_sheet_iff h hAo (hAB.trans (union_comm A B))
        (fun w hw => ⟨(hi w hw).2, fun hwA => ((hi w hw).1 hwA).trans (neg_neg 1).symm⟩) hz.1 hz.2,
      fun z hz => mem_closure_sheet_iff h hBo hAB (hi' · ·) hz.1 hz.2⟩
  · exact ⟨U, A, B, _, _, hUo, hyU, hAo, hBo, hdAB, hAB, hcl, hV.1, hV'.1, ⟨hye, hyU⟩,
      ⟨hye', hyU'⟩, hV.2, hV'.2,
      fun z hz => mem_closure_sheet_iff h hBo hAB (hi · ·) hz.1 hz.2,
      fun z hz => mem_closure_sheet_iff h hAo (hAB.trans (union_comm A B))
        (fun w hw => ⟨fun hwB => ((hi' w hw).2 hwB).trans (neg_neg _), (hi' w hw).1⟩) hz.1 hz.2⟩

/-- A function with values `1` and `-1` on `[0, b]` that is locally constant off a finite set `T`
and changes its sign at each point of `T` has changed it `#T` times at the end. -/
theorem apply_eq_neg_one_pow_card_mul {f : ℝ → ℤˣ} (T : Finset ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hT : ∀ t ∈ T, 0 < t ∧ t < b)
    (hf : ∀ t ∈ Icc 0 b, t ∉ T → ∀ᶠ s in 𝓝[Icc 0 b] t, f s = f t)
    (hflip : ∀ t ∈ T, ∀ᶠ s in 𝓝[<] t, ∀ᶠ r in 𝓝[>] t, f r = -f s) :
    f b = (-1) ^ T.card * f 0 := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    have := isPreconnected_Icc.constant (s := Icc 0 b) (f := f) (fun t ht =>
      tendsto_const_nhds.congr' ((hf t ht (Finset.notMem_empty t)).mono fun s hs => hs.symm))
      ⟨hb, le_rfl⟩ ⟨le_rfl, hb⟩
    simpa using this
  | insert a T ha ih =>
    have ha0 := hT a (Finset.mem_insert_self a T)
    have hleft : ∀ᶠ s in 𝓝[<] a, 0 < s ∧ s < a ∧ ∀ t ∈ T, t < s :=
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha0.1)).and
        (eventually_mem_nhdsWithin.and ((eventually_all_finset T).2 fun t ht =>
          eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (ha t ht))))
    obtain ⟨s, hs, hs0, hsa, hsT⟩ := ((hflip a (Finset.mem_insert_self a T)).and hleft).exists
    obtain ⟨r, hr, hrb, har⟩ := (hs.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds ha0.2)).and eventually_mem_nhdsWithin)).exists
    have hr0 : 0 ≤ r := ha0.1.le.trans (le_of_lt har)
    have h1 : f b = f r := isPreconnected_Icc.constant (s := Icc r b) (f := f) (fun t ht => by
      have htT : t ∉ insert a T := fun h => (Finset.mem_insert.1 h).elim
        (fun h => (h ▸ har : r > t).not_ge ht.1) fun h => ((ha t h).trans har).not_ge ht.1
      exact tendsto_const_nhds.congr' (((hf t ⟨hr0.trans ht.1, ht.2⟩ htT).filter_mono
        (nhdsWithin_mono t (Icc_subset_Icc_left hr0))).mono fun s hs => hs.symm))
      ⟨hrb.le, le_rfl⟩ ⟨le_rfl, hrb.le⟩
    have h2 : f s = (-1) ^ T.card * f 0 := by
      refine ih hs0.le (fun t ht => ⟨(hT t (Finset.mem_insert_of_mem ht)).1, hsT t ht⟩)
        (fun t ht htT => ?_) fun t ht => hflip t (Finset.mem_insert_of_mem ht)
      have hta : t ∉ insert a T := fun h => (Finset.mem_insert.1 h).elim
        (fun h => (ht.2.trans_lt hsa).ne h) htT
      exact (hf t ⟨ht.1, ht.2.trans (hsa.trans ha0.2).le⟩ hta).filter_mono
        (nhdsWithin_mono t (Icc_subset_Icc_right (hsa.trans ha0.2).le))
    rw [h1, hr, h2, Finset.card_insert_of_notMem fun h => (ha a h).false, pow_succ]
    simp

/-- At the time `t` the path `γ` passes from one side of `C` to the other: `C` cuts arbitrarily
small neighbourhoods of the point into two connected pieces, and the path comes from one of them and
goes into the other. -/
def PassesThrough (C : Set S) (γ : ℝ → S) (t : ℝ) : Prop :=
  ∀ N ∈ 𝓝 (γ t), ∃ U ⊆ N, IsOpen U ∧ γ t ∈ U ∧ ∃ A B : Set S, IsPreconnected A ∧ IsPreconnected B ∧
    U \ C = A ∪ B ∧ (∀ᶠ s in 𝓝[<] t, γ s ∈ A) ∧ ∀ᶠ s in 𝓝[>] t, γ s ∈ B

/-- The label of a path in the cover changes when the path passes over a point of the cut. -/
theorem eventually_sheet_eq_neg (h : IsRegluedDoubleCover C p sheet) {γ : ℝ → D} {t : ℝ}
    (hγ : ContinuousAt γ t) (htC : p (γ t) ∈ C) (hcross : PassesThrough C (p ∘ γ) t) :
    ∀ᶠ s in 𝓝[<] t, ∀ᶠ r in 𝓝[>] t, ∀ (hs : γ s ∈ p ⁻¹' Cᶜ) (hr : γ r ∈ p ⁻¹' Cᶜ),
      sheet ⟨γ r, hr⟩ = -sheet ⟨γ s, hs⟩ := by
  obtain ⟨e, hye, hpe⟩ := h.1.isLocalHomeomorph (γ t)
  obtain ⟨U, hU, hUo, htU, A, B, hA, hB, hAB, hsA, hsB⟩ := hcross e.target
    (e.open_target.mem_nhds ((congrFun hpe (γ t)).symm ▸ e.map_source hye : p (γ t) ∈ e.target))
  obtain ⟨i, hi⟩ := exists_label_sides h hpe hU hUo hA hB hAB hye htU htC
  have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ e.source := hγ.eventually (e.open_source.mem_nhds hye)
  filter_upwards [hsA, hsrc.filter_mono nhdsWithin_le_nhds] with s hs1 hs2
  filter_upwards [hsB, hsrc.filter_mono nhdsWithin_le_nhds] with r hr1 hr2 hs hr
  rw [(hi ⟨γ s, hs⟩ hs2).1 hs1, (hi ⟨γ r, hr⟩ hr2).2 hr1]

/-- **The class of the double cover is dual to the cut.** A closed path that passes through `C` at
finitely many times, each time from one side to the other, lifts to a closed path of the cover
exactly when the number of these times is even. -/
theorem lift_closed_iff_even (h : IsRegluedDoubleCover C p sheet) {γ : ℝ → D} (hγ : Continuous γ)
    (hclosed : p (γ 1) = p (γ 0)) {T : Finset ℝ} (hT : ∀ t ∈ Icc (0 : ℝ) 1, p (γ t) ∈ C ↔ t ∈ T)
    (hT01 : ∀ t ∈ T, 0 < t ∧ t < 1) (hcross : ∀ t ∈ T, PassesThrough C (p ∘ γ) t) :
    γ 1 = γ 0 ↔ Even T.card := by
  classical
  let f (t : ℝ) : ℤˣ := if ht : γ t ∈ p ⁻¹' Cᶜ then sheet ⟨γ t, ht⟩ else 1
  have hf {t : ℝ} (ht : γ t ∈ p ⁻¹' Cᶜ) : f t = sheet ⟨γ t, ht⟩ := dif_pos ht
  have hoff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htT : t ∉ T) : γ t ∈ p ⁻¹' Cᶜ :=
    fun h => htT ((hT t ht).1 h)
  have h0 : γ 0 ∈ p ⁻¹' Cᶜ := hoff ⟨le_rfl, zero_le_one⟩ fun h => (hT01 0 h).1.false
  have h1 : γ 1 ∈ p ⁻¹' Cᶜ := hoff ⟨zero_le_one, le_rfl⟩ fun h => (hT01 1 h).2.false
  have key : f 1 = (-1) ^ T.card * f 0 := by
    refine apply_eq_neg_one_pow_card_mul T zero_le_one hT01 (fun t ht htT => ?_) fun t ht => ?_
    · obtain ⟨O, hO, hOi⟩ := isOpen_induced_iff.1 (h.2.2.1.isOpen_fiber (f t))
      have htO : γ t ∈ O := by
        have : (⟨γ t, hoff ht htT⟩ : p ⁻¹' Cᶜ) ∈ Subtype.val ⁻¹' O := hOi ▸ (hf (hoff ht htT)).symm
        exact this
      have hfin : ∀ᶠ s in 𝓝 t, s ∉ T := T.finite_toSet.isClosed.isOpen_compl.mem_nhds htT
      filter_upwards [(hγ.continuousAt.eventually (hO.mem_nhds htO)).filter_mono nhdsWithin_le_nhds,
        hfin.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs1 hs2 hs3
      rw [hf (hoff hs3 hs2)]
      exact hOi.le (show (⟨γ s, hoff hs3 hs2⟩ : p ⁻¹' Cᶜ) ∈ Subtype.val ⁻¹' O from hs1)
    · obtain ⟨U, -, -, -, A, B, -, -, hAB, hA, hB⟩ := hcross t ht univ univ_mem
      filter_upwards [eventually_sheet_eq_neg h hγ.continuousAt
        ((hT t (Ioo_subset_Icc_self (hT01 t ht))).2 ht) (hcross t ht), hA] with s hs hsA
      filter_upwards [hs, hB] with r hr hrB
      have hs' : γ s ∈ p ⁻¹' Cᶜ := (hAB.symm ▸ Or.inl hsA : p (γ s) ∈ U \ C).2
      have hr' : γ r ∈ p ⁻¹' Cᶜ := (hAB.symm ▸ Or.inr hrB : p (γ r) ∈ U \ C).2
      rw [hf hs', hf hr', hr hs' hr']
  rw [← neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide), ← mul_eq_right (b := f 0), ← key, hf h0,
    hf h1]
  exact ⟨fun h => by simp only [h], fun hs =>
    congrArg Subtype.val (h.2.2.2.1 ⟨γ 1, h1⟩ ⟨γ 0, h0⟩ hclosed hs)⟩

end Cover

section Properties

variable {X F W : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W] {j : F → X} {f : W → X}
  (hω : MeetsAlongBoundary j f)

variable (j f) in
/-- The projection of the double cover of `Σ` cut along `∂ω` and reglued. -/
abbrev coverProj : C(RegluedCover (boundaryCircles j f), range j) :=
  RegluedCover.proj (boundaryCircles j f)

variable (j f) in
/-- The labels of the sheets of that cover. -/
abbrev coverSheet : coverProj j f ⁻¹' (boundaryCircles j f)ᶜ → ℤˣ :=
  RegluedCover.sheet (boundaryCircles j f)

include hω in
/-- Property. The circles `∂ω` are closed in `Σ` when `X` is Hausdorff: `ω` is compact. -/
theorem isClosed_boundaryCircles [T2Space X] : IsClosed (boundaryCircles j f) :=
  ((((𝓡∂ 2).isClosed_boundary (M := W) (n := ∞) (by simp)).isCompact.image
    hω.embedding.isEmbedding.continuous).isClosed).preimage continuous_subtype_val

include hω in
/-- Property. In a Hausdorff 4-manifold the cover of `ω₁` is a double cover of `Σ` cut along `∂ω`
and reglued with the sheets exchanged, for every allowed position: the circles are closed and
have two sides. -/
theorem isRegluedDoubleCover_coverProj [T2Space X] :
    IsRegluedDoubleCover (boundaryCircles j f) (coverProj j f) (coverSheet j f) :=
  RegluedCover.isRegluedDoubleCover (isClosed_boundaryCircles hω) hω.hasTwoSides

/-- Value. The preimage of `ω` lies on `ω₁`. -/
theorem preimage_proj_subset_omegaOne :
    NonHausdorffDouble.proj ⁻¹' range f ⊆ omegaOne hω :=
  subset_union_left

/-- Value. The points of the sheet labelled `-1` lie on `ω₁`, whatever `ω`. -/
theorem ofCover_mem_omegaOne_of_sheet
    (e : (coverProj j f) ⁻¹' (boundaryCircles j f)ᶜ) (he : coverSheet j f e = -1) :
    ofCover (coverProj j f) e.1 ∈ omegaOne hω :=
  Or.inr (subset_closure ⟨e, he, rfl⟩)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W]
  [TopologicalSpace F] hω in
/-- Value. Both copies of every point of `∂ω` lie on `Σ₋` itself: the boundary of `Σ₋` is made of
two copies of `∂ω`. -/
theorem ofCover_mem_negSheetClosure_of_mem {E : Type} [TopologicalSpace E] {p : C(E, range j)}
    {sheet : p ⁻¹' (boundaryCircles j f)ᶜ → ℤˣ}
    (h : IsRegluedDoubleCover (boundaryCircles j f) p sheet) {e : E}
    (he : p e ∈ boundaryCircles j f) : ofCover p e ∈ negSheetClosure p sheet := by
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_ofCover p)
    ⟨e, h.2.2.2.2 e he (-1), rfl⟩)
  rintro _ ⟨_, ⟨e', he', rfl⟩, rfl⟩
  exact ⟨e', he', rfl⟩

/-- Value. Both points of the cover over every point of `∂ω` lie on `ω₁`. -/
theorem ofCover_mem_omegaOne_of_mem [T2Space X]
    {e : RegluedCover (boundaryCircles j f)} (he : coverProj j f e ∈ boundaryCircles j f) :
    ofCover (coverProj j f) e ∈ omegaOne hω :=
  Or.inr (ofCover_mem_negSheetClosure_of_mem (isRegluedDoubleCover_coverProj hω) he)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W]
  [TopologicalSpace F] hω in
/-- Value. A point of the sheet labelled `1` of a reglued double cover is not on `Σ₋`, when the
surface is closed in the space and the cut is closed in the surface. -/
theorem ofCover_notMem_negSheetClosure {E : Type} [TopologicalSpace E] {p : C(E, range j)}
    {sheet : p ⁻¹' (boundaryCircles j f)ᶜ → ℤˣ}
    (h : IsRegluedDoubleCover (boundaryCircles j f) p sheet) (hS : IsClosed (range j))
    (hC : IsClosed (boundaryCircles j f)) (e : p ⁻¹' (boundaryCircles j f)ᶜ) (he : sheet e = 1) :
    ofCover p e.1 ∉ negSheetClosure p sheet := by
  intro hmem
  have hU : IsOpen (Subtype.val '' boundaryCircles j f : Set X)ᶜ :=
    (hS.isClosedEmbedding_subtypeVal.isClosedMap _ hC).isOpen_compl
  have hE : IsOpen (p ⁻¹' (boundaryCircles j f)ᶜ) := hC.isOpen_compl.preimage p.continuous
  have hV : IsOpen (Subtype.val '' (sheet ⁻¹' {1}) : Set E) :=
    hE.isOpenEmbedding_subtypeVal.isOpenMap _ (h.2.2.1.isOpen_fiber 1)
  have hUV : p '' (Subtype.val '' (sheet ⁻¹' {1}) : Set E) =
      Subtype.val ⁻¹' (Subtype.val '' boundaryCircles j f : Set X)ᶜ := by
    ext s
    simp only [mem_image, mem_preimage, mem_singleton_iff, mem_compl_iff,
      Subtype.val_injective.mem_set_image]
    constructor
    · rintro ⟨_, ⟨e', -, rfl⟩, rfl⟩
      exact e'.2
    · intro hs
      obtain ⟨y, ⟨hy, hi⟩, -⟩ :=
        RegluedDoubleCoverSanity.existsUnique_sheet_eq_of_isRegluedDoubleCover h hs 1
      exact ⟨y.1, ⟨y, hi, rfl⟩, hy⟩
  obtain ⟨q, hq, e', he', hqe⟩ := mem_closure_iff.1 hmem _
    (isOpen_setOf_elim p hU hV hUV) (show e.1 ∈ Subtype.val '' (sheet ⁻¹' {1}) from
      ⟨e, he, rfl⟩)
  have hq' : Sum.elim (· ∈ (Subtype.val '' boundaryCircles j f : Set X)ᶜ)
      (· ∈ (Subtype.val '' (sheet ⁻¹' {1}) : Set E)) q.toSum := hq
  rw [hqe] at hq'
  obtain ⟨e'', he'', hee⟩ := hq'
  have : sheet e' = 1 := by
    rw [← Subtype.ext hee]
    exact he''
  exact absurd (this.symm.trans he') (by decide)

include hω in
/-- Property (**`Σ₋` is a surface bounded by two copies of `∂ω`**). Let `y` and `y'` be the two
points of the cover over a point of `∂ω`. Then `∂ω` divides a neighbourhood `U` of the point into
two sides `A` and `B`, and `Σ₋` is the closed side `A` in the copy of `U` around `y` and the closed
side `B` in the copy around `y'`. -/
theorem exists_sides_negSheetClosure [T2Space X] (hS : IsClosed (range j))
    {y y' : RegluedCover (boundaryCircles j f)} (hy : coverProj j f y ∈ boundaryCircles j f)
    (hyy' : coverProj j f y' = coverProj j f y) (hne : y ≠ y') :
    ∃ (U A B : Set (range j)) (V V' : Set (RegluedCover (boundaryCircles j f))),
      IsOpen U ∧ coverProj j f y ∈ U ∧ IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      U \ boundaryCircles j f = A ∪ B ∧ U ∩ boundaryCircles j f ⊆ closure A ∩ closure B ∧
      IsOpen V ∧ IsOpen V' ∧ y ∈ V ∧ y' ∈ V' ∧ BijOn (coverProj j f) V U ∧
      BijOn (coverProj j f) V' U ∧
      (∀ z ∈ V, ofCover (coverProj j f) z ∈ negSheetClosure (coverProj j f) (coverSheet j f) ↔
        coverProj j f z ∉ B) ∧
      ∀ z ∈ V', ofCover (coverProj j f) z ∈ negSheetClosure (coverProj j f) (coverSheet j f) ↔
        coverProj j f z ∉ A := by
  have h := isRegluedDoubleCover_coverProj hω
  have key (z : RegluedCover (boundaryCircles j f)) :
      ofCover (coverProj j f) z ∈ negSheetClosure (coverProj j f) (coverSheet j f) ↔
        z ∈ closure (Subtype.val '' (coverSheet j f ⁻¹' {-1})) := by
    by_cases hz : coverProj j f z ∈ boundaryCircles j f
    · exact iff_of_true (ofCover_mem_negSheetClosure_of_mem h hz) (h.2.2.2.2 z hz (-1))
    · refine ⟨fun hmem => ?_, fun hmem => closure_mono ?_ (image_closure_subset_closure_image
        (continuous_ofCover (coverProj j f)) ⟨z, hmem, rfl⟩)⟩
      · exact subset_closure ⟨⟨z, hz⟩, (Int.units_eq_one_or _).resolve_left fun h1 =>
          ofCover_notMem_negSheetClosure h hS (isClosed_boundaryCircles hω) ⟨z, hz⟩ h1 hmem, rfl⟩
      · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
  simp only [key]
  exact exists_sides h hω.hasTwoSides hy hyy' hne

include hω in
/-- Property (**`w₁(Δ)` is dual to `∂ω`**). A closed path in `Σ` that passes through `∂ω` at
finitely many times, each time from one side to the other, lifts to a closed path of the double
cover exactly when the number of these times is even. -/
theorem lift_closed_iff_even_crossings [T2Space X] {γ : ℝ → RegluedCover (boundaryCircles j f)}
    (hγ : Continuous γ) (hclosed : coverProj j f (γ 1) = coverProj j f (γ 0)) {T : Finset ℝ}
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, coverProj j f (γ t) ∈ boundaryCircles j f ↔ t ∈ T)
    (hT01 : ∀ t ∈ T, 0 < t ∧ t < 1)
    (hcross : ∀ t ∈ T, PassesThrough (boundaryCircles j f) (coverProj j f ∘ γ) t) :
    γ 1 = γ 0 ↔ Even T.card :=
  lift_closed_iff_even (isRegluedDoubleCover_coverProj hω) hγ hclosed hT hT01 hcross

/-- Property. Every point over `∂ω` is a limit of points of `ω₁` that lie over `Σ` off `ω`: the
sheets are exchanged, so `Σ₋` comes up to both copies of `∂ω`. -/
theorem preimage_circles_subset_closure [T2Space X] :
    NonHausdorffDouble.proj ⁻¹' (f '' (𝓡∂ 2).boundary W) ⊆
      closure (omegaOne hω ∩ NonHausdorffDouble.proj ⁻¹' (range j \ range f)) := by
  rintro q ⟨w, hw, hwq⟩
  obtain ⟨y, rfl, hy⟩ :
      ∃ y, ofCover (coverProj j f) y = q ∧ coverProj j f y ∈ boundaryCircles j f := by
    obtain ⟨t, hnot⟩ := q
    cases t with
    | inl x =>
      have hx : f w = x := hwq
      exact absurd (hω.boundary_subset ⟨w, hw, hx⟩) (hnot x rfl)
    | inr y => exact ⟨y, rfl, w, hw, hwq⟩
  -- the points where `ω` crosses `Σ` keep away from the circles
  let K : Set (range j) := Subtype.val ⁻¹' (f '' (f ⁻¹' range j \ (𝓡∂ 2).boundary W))
  have hK : IsClosed K := (hω.finite_crossings.image f).isClosed.preimage continuous_subtype_val
  have hyK : coverProj j f y ∉ K := by
    rintro ⟨w', hw', hww'⟩
    exact hw'.2 (hω.embedding.isEmbedding.injective (hww'.trans hwq.symm) ▸ hw)
  have hmem := (hK.isOpen_compl.preimage (coverProj j f).continuous).inter_closure
    ⟨hyK, (isRegluedDoubleCover_coverProj hω).2.2.2.2 y hy (-1)⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_ofCover (coverProj j f))
    ⟨y, hmem, rfl⟩)
  rintro _ ⟨_, ⟨hzK, z, hz, rfl⟩, rfl⟩
  refine ⟨ofCover_mem_omegaOne_of_sheet hω z hz, (coverProj j f z.1).2, ?_⟩
  rintro ⟨w', hw'⟩
  have hw'' : f w' = coverProj j f z.1 := hw'
  by_cases hb : w' ∈ (𝓡∂ 2).boundary W
  · exact z.2 ⟨w', hb, hw''⟩
  · have hwj : f w' ∈ range j := hw''.symm ▸ (coverProj j f z.1).2
    exact hzK ⟨w', ⟨hwj, hb⟩, hw''⟩

/-- Value. A point of the sheet labelled `1` that is not over `ω` does not lie on `ω₁`, when the
surface is closed in the space. -/
theorem ofCover_notMem_omegaOne [T2Space X] (hS : IsClosed (range j))
    (e : (coverProj j f) ⁻¹' (boundaryCircles j f)ᶜ) (he : (coverSheet j f) e = 1)
    (hef : ((coverProj j f) e.1 : X) ∉ range f) : ofCover (coverProj j f) e.1 ∉ omegaOne hω := by
  rintro (hmem | hmem)
  · exact hef hmem
  · exact ofCover_notMem_negSheetClosure (isRegluedDoubleCover_coverProj hω) hS
      (isClosed_boundaryCircles hω) e he hmem

/-- Value. A point off the surface that is not over `ω` does not lie on `ω₁`, when the surface
is closed in the space. -/
theorem ofCompl_notMem_omegaOne (hS : IsClosed (range j))
    {x : X} (hx : x ∉ range j) (hxf : x ∉ range f) :
    ofCompl (coverProj j f) x hx ∉ omegaOne hω := by
  rintro (hmem | hmem)
  · exact hxf hmem
  · obtain ⟨q, hq, e', -, hqe⟩ := mem_closure_iff.1 hmem _
      (isOpen_setOf_elim (coverProj j f) hS.isOpen_compl isOpen_empty
        (by rw [image_empty]; ext s; simp)) (show x ∈ (range j)ᶜ from hx)
    have hq' : Sum.elim (· ∈ (range j)ᶜ) (· ∈ (∅ : Set (RegluedCover (boundaryCircles j f))))
        q.toSum := hq
    rw [hqe] at hq'
    exact hq'

/-- Value. `ω₁` has exactly two points over every point of the circles `∂ω`: the two copies of
`∂ω` in the boundary of `Σ₋`, which are also its points over `ω`. -/
theorem ncard_omegaOne_of_mem [T2Space X] {c : range j} (hc : c ∈ boundaryCircles j f) :
    {q ∈ omegaOne hω | NonHausdorffDouble.proj q = c}.ncard = 2 := by
  have himg : {q ∈ omegaOne hω | NonHausdorffDouble.proj q = c} =
      ofCover (coverProj j f) '' ((coverProj j f) ⁻¹' {c}) := by
    ext q
    constructor
    · rintro ⟨-, hq⟩
      obtain ⟨t, hnot⟩ := q
      cases t with
      | inl x =>
        exact absurd (show x ∈ range j from (show x = (c : X) from hq) ▸ c.2) (hnot x rfl)
      | inr e => exact ⟨e, Subtype.ext (show ((coverProj j f) e : X) = c from hq), rfl⟩
    · rintro ⟨e, he, rfl⟩
      have he' : (coverProj j f) e = c := he
      exact ⟨ofCover_mem_omegaOne_of_mem hω (he' ▸ hc), congrArg Subtype.val he'⟩
  have hinj : Function.Injective (ofCover (coverProj j f)) := fun a b hab =>
    Sum.inr_injective (congrArg NonHausdorffDouble.toSum hab)
  rw [himg, Set.ncard_image_of_injective _ hinj, (isRegluedDoubleCover_coverProj hω).2.1 c]

/-- Value. Off the circles and off `ω`, a point of the surface has exactly one point of `ω₁` over
it: there `Σ₋` is one sheet of the cover. -/
theorem ncard_omegaOne_of_notMem [T2Space X] (hS : IsClosed (range j))
    {s : range j}
    (hs : s ∉ boundaryCircles j f) (hsf : (s : X) ∉ range f) :
    {q ∈ omegaOne hω | NonHausdorffDouble.proj q = s}.ncard = 1 := by
  obtain ⟨y, ⟨hy, hi⟩, huniq⟩ :=
    RegluedDoubleCoverSanity.existsUnique_sheet_eq_of_isRegluedDoubleCover
      (isRegluedDoubleCover_coverProj hω) hs (-1)
  rw [Set.ncard_eq_one]
  refine ⟨ofCover (coverProj j f) y.1, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, hqs⟩
    obtain ⟨t, hnot⟩ := q
    cases t with
    | inl x =>
      exact absurd (show x ∈ range j from (show x = (s : X) from hqs) ▸ s.2) (hnot x rfl)
    | inr e =>
      have hpe : (coverProj j f) e = s := Subtype.ext (show ((coverProj j f) e : X) = s from hqs)
      have hm : e ∈ coverProj j f ⁻¹' (boundaryCircles j f)ᶜ := by
        rw [mem_preimage, hpe]; exact hs
      rcases Int.units_eq_one_or ((coverSheet j f) ⟨e, hm⟩) with h1 | h1
      · exact absurd hq (ofCover_notMem_omegaOne hω hS ⟨e, hm⟩ h1
          (by rw [hpe]; exact hsf))
      · have e1 : (⟨e, hm⟩ : (coverProj j f) ⁻¹' (boundaryCircles j f)ᶜ) = y :=
          huniq ⟨e, hm⟩ ⟨hpe, h1⟩
        rw [mem_singleton_iff, ← e1]
        rfl
  · intro hq
    rw [mem_singleton_iff] at hq
    rw [hq]
    exact ⟨ofCover_mem_omegaOne_of_sheet hω y hi, congrArg Subtype.val hy⟩

/-- The map of doubled spaces induced by a map `φ` of the covers over the surface. -/
def doubleMap {E E' : Type} [TopologicalSpace E] [TopologicalSpace E'] {p : C(E, range j)}
    (p' : C(E', range j)) (φ : E → E') :
    NonHausdorffDouble (range j) p → NonHausdorffDouble (range j) p' :=
  fun q => ⟨Sum.map id φ q.toSum, fun x hx => by
    obtain ⟨t, ht⟩ := q
    cases t with
    | inl y => exact ht x (by simpa using hx)
    | inr y => exact absurd hx (by simp)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] hω in
/-- The map induced by a continuous bijection of covers over the surface is continuous. -/
theorem continuous_doubleMap {E E' : Type} [TopologicalSpace E] [TopologicalSpace E']
    {p : C(E, range j)} (p' : C(E', range j))
    (φ : E ≃ₜ E') (hφ : ∀ y, p' (φ y) = p y) : Continuous (doubleMap (p := p) p' φ) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hUV, rfl⟩
  have hset : doubleMap (p := p) p' φ ⁻¹' {q | Sum.elim (· ∈ U) (· ∈ V) q.toSum} =
      {q | Sum.elim (· ∈ U) (· ∈ φ ⁻¹' V) q.toSum} := by
    ext ⟨t, ht⟩
    cases t <;> rfl
  rw [hset]
  refine isOpen_setOf_elim p hU (hV.preimage φ.continuous) ?_
  rw [← hUV, show (p : E → range j) = p' ∘ φ from funext fun y => (hφ y).symm, image_comp,
    φ.image_preimage]

/-- Property (the cover is harmless). Every double cover cut along the
circles and reglued with the sheets exchanged gives the same complex: a homeomorphism over `X`
of the doubled spaces carries the one complex to the other. -/
theorem exists_homeomorph_image_omegaOne [T2Space X] {E' : Type} [TopologicalSpace E']
    {p' : C(E', range j)} {sheet' : p' ⁻¹' (boundaryCircles j f)ᶜ → ℤˣ}
    (h' : IsRegluedDoubleCover (boundaryCircles j f) p' sheet') :
    ∃ Ψ : NonHausdorffDouble (range j) (coverProj j f) ≃ₜ NonHausdorffDouble (range j) p',
      (∀ q, NonHausdorffDouble.proj (Ψ q) = NonHausdorffDouble.proj q) ∧
        Ψ '' omegaOne hω =
          NonHausdorffDouble.proj ⁻¹' range f ∪ negSheetClosure p' sheet' := by
  have hC := isClosed_boundaryCircles hω
  have hC2 := hω.hasTwoSides
  have hC2' : RegluedDoubleCoverSanity.IsTwoSided (boundaryCircles j f) := fun c hc N hN =>
    let ⟨U, hUN, hU, hcU, A, B, _, _, hA, hB, _, hAB, _⟩ := hC2 c hc N hN
    ⟨U, hUN, hU, hcU, A, B, hA, hB, hAB⟩
  obtain ⟨φ, ⟨hφ, hlab⟩, -⟩ := RegluedDoubleCoverSanity.existsUnique_homeomorph_of_isTwoSided
    hC hC2' (isRegluedDoubleCover_coverProj hω) h'
  have hφ1 : ∀ y, p' (φ y) = (coverProj j f) y := fun y => hφ y (mem_univ _)
  have hφ2 : ∀ y, (coverProj j f) (φ.symm y) = p' y := fun y => by rw [← hφ1, φ.apply_symm_apply]
  let Ψ : NonHausdorffDouble (range j) (coverProj j f) ≃ₜ NonHausdorffDouble (range j) p' :=
    { toFun := doubleMap p' φ
      invFun := doubleMap (coverProj j f) φ.symm
      left_inv := fun ⟨t, ht⟩ => by cases t <;> simp [doubleMap]
      right_inv := fun ⟨t, ht⟩ => by cases t <;> simp [doubleMap]
      continuous_toFun := continuous_doubleMap p' φ hφ1
      continuous_invFun := continuous_doubleMap (coverProj j f) φ.symm hφ2 }
  have hproj : ∀ q, NonHausdorffDouble.proj (Ψ q) = NonHausdorffDouble.proj q := by
    rintro ⟨t, ht⟩
    cases t with
    | inl x => rfl
    | inr y => exact congrArg Subtype.val (hφ1 y)
  refine ⟨Ψ, hproj, ?_⟩
  rw [omegaOne, negSheetClosure, negSheetClosure, image_union, Ψ.image_closure]
  congr 1
  · ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact (congrArg (· ∈ range f) (hproj q')).mpr hq'
    · intro hq
      refine ⟨Ψ.symm q, ?_, Ψ.apply_symm_apply q⟩
      rw [mem_preimage, ← hproj, Ψ.apply_symm_apply]
      exact hq
  · congr 1
    ext q
    constructor
    · rintro ⟨⟨t, ht⟩, ⟨y, hy, hyt⟩, rfl⟩
      have hm : φ y.1 ∈ p' ⁻¹' (boundaryCircles j f)ᶜ := by
        rw [mem_preimage, hφ1]; exact y.2
      refine ⟨⟨φ y.1, hm⟩, (hlab y ⟨_, hm⟩ (mem_univ _) rfl).trans hy, ?_⟩
      show Sum.map id φ t = _
      rw [show t = Sum.inr y.1 from hyt]
      rfl
    · rintro ⟨y, hy, hyt⟩
      have hm : φ.symm y.1 ∈ (coverProj j f) ⁻¹' (boundaryCircles j f)ᶜ := by
        rw [mem_preimage, hφ2]; exact y.2
      refine ⟨Ψ.symm q, ⟨⟨_, hm⟩, (hlab ⟨_, hm⟩ y (mem_univ _)
        (φ.apply_symm_apply _).symm).symm.trans
        hy, ?_⟩, Ψ.apply_symm_apply q⟩
      show Sum.map id φ.symm q.toSum = _
      rw [hyt]
      rfl

end Properties

section Position

/-- Non-example. A surface `ω` with infinitely many interior points that lies inside `Σ` is not
in the position required: it does not meet `Σ` in circles and points. -/
theorem not_meetsAlongBoundary_of_subset {X F W : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W]
    {j : F → X} {f : W → X} (hsub : range f ⊆ range j)
    (hinf : (((𝓡∂ 2).boundary W)ᶜ).Infinite) : ¬ MeetsAlongBoundary j f := fun h =>
  hinf (h.finite_crossings.subset fun x hx => ⟨hsub ⟨x, rfl⟩, hx⟩)

end Position

section Hemisphere

open SeifertSurface.Hemisphere HemisphereComplex

attribute [local instance] hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

local instance : CompactSpace Hemi := hemiCompactSpace

/-- Example. The hemisphere and the plane are in the position required. -/
theorem meets : MeetsAlongBoundary HemisphereComplex.plane hemisphere :=
  ⟨isSmoothEmbedding_plane, isSmoothEmbedding_hemisphere, boundary_subset, finite_crossings,
    normal, transverse⟩

/-- The plane is closed in `ℝ⁴`. -/
theorem isClosed_range_plane : IsClosed (range HemisphereComplex.plane) :=
  (LinearMap.isClosedEmbedding_of_injective (f := HemisphereComplex.plane.toLinearMap)
    (LinearMap.ker_eq_bot.2 plane_injective)).isClosed_range

/-- The north pole of the hemisphere. -/
noncomputable def northPole : Hemi :=
  ofCoords !₂[0, 0, 1, 0] (by simp) (by simp) (by simp)

/-- The north pole is an interior point of the hemisphere. -/
theorem northPole_notMem_boundary : northPole ∉ (𝓡∂ 2).boundary Hemi := by
  rw [boundary_hemi]
  simp [northPole, ofCoords]

/-- The plane through the north pole parallel to `Σ`. -/
noncomputable def topPlane (w : E2) : E4 := HemisphereComplex.plane w + e 2

/-- Value. The circles are the images of boundary points only: the plane through the north pole
meets the hemisphere there, but has no circle of `∂ω` on it. -/
theorem boundaryCircles_topPlane :
    boundaryCircles topPlane hemisphere = ∅ ∧ hemisphere northPole ∈ range topPlane := by
  constructor
  · refine eq_empty_of_forall_notMem fun ⟨_, w, rfl⟩ ⟨x, hx, hxw⟩ => ?_
    rw [boundary_hemi] at hx
    have h2 : x.1.1 2 = topPlane w 2 := congrArg (fun p : E4 => p 2) hxw
    rw [show x.1.1 2 = 0 from hx] at h2
    simp [topPlane, (plane_apply w).2.2.1, e] at h2
  · exact ⟨0, by simp [topPlane, hemisphere, northPole, ofCoords, e]; ext i; fin_cases i <;> simp⟩

/-- The plane `Σ` together with the parallel plane through the north pole, as one surface. -/
noncomputable def twoPlanes : E2 ⊕ E2 → E4 := Sum.elim HemisphereComplex.plane topPlane

/-- Non-example. The two parallel planes and the hemisphere are not in the position required:
at the north pole all the tangent vectors of both surfaces lie in the hyperplane `x₃ = 0`, so
the intersection there is not transverse. -/
theorem not_meetsAlongBoundary_twoPlanes : ¬ MeetsAlongBoundary twoPlanes hemisphere := by
  intro h
  obtain ⟨v, u, hvu⟩ := h.transverse northPole (Sum.inr 0)
    (by simp [twoPlanes, topPlane, hemisphere, northPole, ofCoords, e]
        ext i; fin_cases i <;> simp)
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.2 northPole_notMem_boundary) (e 3)
  have hu : (show E4 from mfderiv (𝓡 2) (𝓡 4) twoPlanes (Sum.inr 0) u) 3 = 0 := by
    have hd := (h.surface.contMDiff (Sum.inr 0)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (Sum.inr 0 : E2 ⊕ E2)
      ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contMDiff.mdifferentiableAt (n := ∞)
        (by simp)) hd
    have h2 : (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ) ∘ twoPlanes = fun _ => (0 : ℝ) := by
      funext z
      rcases z with z | z <;> simp [twoPlanes, topPlane, (plane_apply z).2.2.2, e]
    rw [h2, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
    exact (congrArg (fun D : E2 →L[ℝ] ℝ => D u) h1).symm
  have h3 : ((show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere northPole v) +
      (show E4 from mfderiv (𝓡 2) (𝓡 4) twoPlanes (Sum.inr 0) u)) 3 = e 3 3 :=
    congrArg (fun p : E4 => p 3) hvu
  have h4 := mfderiv_hemisphere_three northPole v
  rw [PiLp.add_apply] at h3
  rw [h4, hu] at h3
  simp [e] at h3

/-- The cylinder over the boundary circle is embedded, contains `∂ω` and meets the rest of `ω`
nowhere. -/
theorem cylinder_position :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ CylinderComplex.cylinder ∧
    hemisphere '' (𝓡∂ 2).boundary Hemi ⊆ range CylinderComplex.cylinder ∧
    hemisphere ⁻¹' range CylinderComplex.cylinder ⊆ (𝓡∂ 2).boundary Hemi :=
  ⟨CylinderComplex.isSmoothEmbedding_cylinder, CylinderComplex.image_boundary_subset,
    CylinderComplex.preimage_range_cylinder_subset⟩

/-- Non-example. The cylinder over the boundary circle is tangent to `ω` along the circle, so `ω`
does not meet it normally. -/
theorem not_meetsAlongBoundary_cylinder :
    ¬ MeetsAlongBoundary CylinderComplex.cylinder hemisphere := by
  intro h
  obtain ⟨x, hx⟩ : ((𝓡∂ 2).boundary Hemi).Nonempty := by
    rw [boundary_hemi]
    exact ⟨ptOne, by simp [ptOne, ofCoords]⟩
  obtain ⟨v, hv⟩ := h.boundary_subset ⟨x, hx, rfl⟩
  exact h.normal x v hv.symm hx (CylinderComplex.range_mfderiv_hemisphere_subset hv.symm hx)

/-- Non-example. A plane wound around the circle `∂ω` is not an embedded surface `Σ`, though the
hemisphere meets it only along `∂ω` and normally. -/
theorem not_meetsAlongBoundary_windingPlane :
    ¬ MeetsAlongBoundary windingPlane hemisphere := fun h =>
  not_injective_windingPlane h.surface.isEmbedding.injective

/-- Non-example. The hemisphere folded onto a half disc is not an embedded surface `ω`, though it
meets the plane only along its edge and normally. -/
theorem not_meetsAlongBoundary_foldedHemisphere :
    ¬ MeetsAlongBoundary HemisphereComplex.plane foldedHemisphere := fun h =>
  not_injective_foldedHemisphere h.embedding.isEmbedding.injective

/-- Example with crossings. The surface `{(u, v, 2s, vs)}`, where `s = 1 - u² - v²`, is in the
position required, and there are two distinct interior points of the hemisphere on it. -/
theorem meets_crossingGraph :
    MeetsAlongBoundary CrossingComplex.graph hemisphere ∧
    ∃ x y : Hemi, x ≠ y ∧ x ∉ (𝓡∂ 2).boundary Hemi ∧ y ∉ (𝓡∂ 2).boundary Hemi ∧
      hemisphere x ∈ range CrossingComplex.graph ∧ hemisphere y ∈ range CrossingComplex.graph := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨x, hx, hxb⟩ := CrossingComplex.crossing (a := √3 / 2) (by rw [div_pow, h3]; norm_num)
  obtain ⟨y, hy, hyb⟩ := CrossingComplex.crossing (a := -√3 / 2)
    (by rw [div_pow, neg_sq, h3]; norm_num)
  refine ⟨⟨CrossingComplex.isSmoothEmbedding_graph, isSmoothEmbedding_hemisphere,
    CrossingComplex.boundary_subset, CrossingComplex.finite_crossings, CrossingComplex.normal,
    CrossingComplex.transverse⟩, x, y, ?_, hxb, hyb, ⟨_, hx.symm⟩, ⟨_, hy.symm⟩⟩
  rintro rfl
  have h := congrArg (fun p : E4 => p 0) (hx.symm.trans hy)
  simp [(CrossingComplex.graph_apply _).1] at h
  linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]

/-- Non-example. The plane `{(a, b, -1, 0)}` misses the hemisphere, so `∂ω` does not lie on it. -/
theorem not_meetsAlongBoundary_lowPlane :
    ¬ MeetsAlongBoundary CrossingComplex.lowPlane hemisphere := by
  intro h
  obtain ⟨x, hx⟩ : ((𝓡∂ 2).boundary Hemi).Nonempty := by
    rw [boundary_hemi]
    exact ⟨ptOne, by simp [ptOne, ofCoords]⟩
  exact notMem_empty x (CrossingComplex.preimage_range_lowPlane ▸ h.boundary_subset ⟨x, hx, rfl⟩)

/-- Example. Both points of the cover over every point of the circle lie on `ω₁`. -/
theorem ofCover_circle_mem_omegaOne (e : RegluedCover circles)
    (he : RegluedCover.proj circles e ∈ circles) :
    ofCover (RegluedCover.proj circles) e ∈ omegaOne meets :=
  ofCover_mem_omegaOne_of_mem meets he

/-- Example. The complex is, up to a homeomorphism of the doubled spaces over `ℝ⁴`, that of two
copies of the plane with the labels exchanged outside the circle. -/
theorem exists_homeomorph_twoPlaneCopies :
    ∃ Ψ : NonHausdorffDouble (range HemisphereComplex.plane) (RegluedCover.proj circles) ≃ₜ
        NonHausdorffDouble (range HemisphereComplex.plane) cover,
      (∀ q, NonHausdorffDouble.proj (Ψ q) = NonHausdorffDouble.proj q) ∧
        Ψ '' omegaOne meets =
          NonHausdorffDouble.proj ⁻¹' range hemisphere ∪ negSheetClosure cover sheet :=
  exists_homeomorph_image_omegaOne meets isRegluedDoubleCover

/-- Example. The two copies of the unit circle lie on `Σ₋` itself. -/
theorem ofCover_circle_mem_negSheetClosure :
    ∀ {e : range HemisphereComplex.plane × ℤˣ}, cover e ∈ circles →
      ofCover cover e ∈ negSheetClosure cover sheet :=
  fun {_} he => ofCover_mem_negSheetClosure_of_mem isRegluedDoubleCover he

/-- The point of the copy `i` of the plane over the point with coordinates `w` off the circle. -/
noncomputable def copyPoint (w : EuclideanSpace ℝ (Fin 2)) (hw : ‖w‖ ≠ 1) (i : ℤˣ) :
    cover ⁻¹' circlesᶜ :=
  ⟨(planeHomeo w, i), fun h => hw ((mem_boundaryCircles_iff w).1 h)⟩

/-- The centre of the disc is not on the hemisphere. -/
theorem planeHomeo_zero_notMem :
    ((planeHomeo 0 : range HemisphereComplex.plane) : E4) ∉ range hemisphere := by
  rintro ⟨x, hx⟩
  have hx' : x.1.1 = HemisphereComplex.plane 0 := hx
  rw [map_zero] at hx'
  have := norm_eq_of_mem_sphere x.1
  rw [hx', norm_zero] at this
  exact zero_ne_one this

/-- Non-example. A point labelled `1` over the centre of the disc is not on `ω₁`. -/
theorem ofCover_centre_notMem_omegaOne :
    ∀ y : RegluedCover.proj circles ⁻¹' circlesᶜ, RegluedCover.proj circles y.1 = planeHomeo 0 →
      RegluedCover.sheet circles y = 1 →
        ofCover (RegluedCover.proj circles) y.1 ∉ omegaOne meets :=
  fun y hy h1 => ofCover_notMem_omegaOne meets isClosed_range_plane y h1
    fun hm => planeHomeo_zero_notMem (hy ▸ hm)

/-- Value. Exactly one point of `ω₁` lies over the centre of the disc. -/
theorem ncard_omegaOne_centre :
    {q ∈ omegaOne meets |
      NonHausdorffDouble.proj q = (planeHomeo 0 : range HemisphereComplex.plane)}.ncard = 1 :=
  ncard_omegaOne_of_notMem meets isClosed_range_plane
    (fun h => by simpa using (mem_boundaryCircles_iff 0).1 h) planeHomeo_zero_notMem

/-- Example and non-example. In the two copies of the plane the points of the copy `-1` inside the
circle and those of the copy `1` outside it correspond to points of `ω₁`, as they are the ones
labelled `-1`; the centre of the disc in the copy `1` does not. -/
theorem ofCover_plane_mem_image_omegaOne :
    ∃ Ψ : NonHausdorffDouble (range HemisphereComplex.plane) (RegluedCover.proj circles) ≃ₜ
        NonHausdorffDouble (range HemisphereComplex.plane) cover,
      (∀ q, NonHausdorffDouble.proj (Ψ q) = NonHausdorffDouble.proj q) ∧
        ofCover cover (copyPoint 0 (by simp) (-1)).1 ∈ Ψ '' omegaOne meets ∧
        ofCover cover (copyPoint (EuclideanSpace.single 0 2) (by simp) 1).1 ∈
          Ψ '' omegaOne meets ∧
        ofCover cover (copyPoint 0 (by simp) 1).1 ∉ Ψ '' omegaOne meets := by
  obtain ⟨Ψ, hΨ, himg⟩ := exists_homeomorph_twoPlaneCopies
  refine ⟨Ψ, hΨ, himg ▸ Or.inr (subset_closure ⟨copyPoint 0 (by simp) (-1),
      by simp [sheet, copyPoint], rfl⟩), himg ▸ Or.inr (subset_closure
      ⟨copyPoint (EuclideanSpace.single 0 2) (by simp) 1, by simp [sheet, copyPoint], rfl⟩), ?_⟩
  rw [himg]
  rintro (hmem | hmem)
  · exact planeHomeo_zero_notMem hmem
  · exact ofCover_notMem_negSheetClosure isRegluedDoubleCover isClosed_range_plane
      isClosed_circles (copyPoint 0 (by simp) 1) (by simp [sheet, copyPoint]) hmem

/-- The north pole is off the plane. -/
theorem northPole_notMem_plane : hemisphere northPole ∉ range HemisphereComplex.plane := by
  rw [mem_range_plane_iff]
  simp [hemisphere, northPole, ofCoords]

/-- Example. The points of the hemisphere off the plane give points of `ω₁`. -/
theorem ofCompl_hemisphere_mem_omegaOne :
    ∀ x : Hemi, ∀ hx : hemisphere x ∉ range HemisphereComplex.plane,
      ofCompl (RegluedCover.proj circles) (hemisphere x) hx ∈ omegaOne meets :=
  fun x _ => preimage_proj_subset_omegaOne meets ⟨x, rfl⟩

/-- Example. The north pole of the hemisphere gives a point of `ω₁`, and the point `(0, 0, 0, 1)`
does not. -/
theorem ofCompl_mem_omegaOne_iff :
    ofCompl (RegluedCover.proj circles) (hemisphere northPole) northPole_notMem_plane ∈
      omegaOne meets ∧
    ∀ h3 : e 3 ∉ range HemisphereComplex.plane,
      ofCompl (RegluedCover.proj circles) (e 3) h3 ∉ omegaOne meets := by
  refine ⟨preimage_proj_subset_omegaOne meets ⟨northPole, rfl⟩, fun h3 => ?_⟩
  refine ofCompl_notMem_omegaOne meets isClosed_range_plane h3 ?_
  rintro ⟨x, hx⟩
  have := congrArg (fun p : E4 => p 3) (show x.1.1 = e 3 from hx)
  simp [x.2.1, e] at this

end Hemisphere

end OmegaOneSanity

end SingularInstanton
