/-
The index of a path of curves, counted in an oriented manifold.
-/
import Canon.Lemmas.BareCurves.PathSums
import Canon.Lemmas.BareCurves.Value.SplitValue
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Index

/-!
# The index from a manifold of curves

Let the curves of a path be the zeros of a path of many-valued maps on an oriented manifold.  Then
the zeros, counted with signs, give an index for the curves.

## Main definitions

* `BareCurves.zerosOver`: the zeros that belong to a curve.

## Main result

* `BareCurves.exists_isIndexOn`: the index on a compact set of curves.
-/

open Filter Function Set SignedZeros SkeinCount
open scoped Topology

noncomputable section

namespace BareCurves

variable {X : Type} [TopologicalSpace X] {L : Set X} {S : ℝ → Set (BareMap L)}
  {K : Set (ℝ × BareMap L)} {W : ℝ → BareMap L → ℚ → Prop}
  {Y P : Type*} [TopologicalSpace Y] [NormedAddCommGroup P] {N : ℕ} {F : ℝ → Y → Fin N → P}
  {Ω : Set (ℝ × Y)} {v : Y → BareMap L}

variable (F Ω v) in
/-- The zeros of `F` **over** the curve `q.2` at the time `q.1`. -/
def zerosOver (q : ℝ × BareMap L) : Set Y :=
  {x | (q.1, x) ∈ manyZeros F Ω ∧ (v x).IsIsomorphic q.2}

/-- A bare map is isomorphic to itself. -/
theorem isIsomorphic_refl (u : BareMap L) : u.IsIsomorphic u :=
  ⟨Diffeomorph.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩

variable [NormedSpace ℝ P] [FiniteDimensional ℝ P] [T2Space Y]
  {κ : Y → OpenPartialHomeomorph Y P}

/-- **The index from a manifold of curves.**  The points `x` of the manifold are the curves `v x`;
at the zeros of `F` they are curves of the path `S`.  Finitely many zeros lie over each curve in
`K`, and those over nearby curves are near them.  If the number of the zeros over a curve with the
weight `w` is `N * w`, there is an index on `K`. -/
theorem exists_isIndexOn (hκ : IsOrientedAtlas κ) (hΩ : IsOpen Ω)
    (hF : ∀ q ∈ Ω, IsManyContinuousAt (fun q : ℝ × Y => F q.1 q.2) q) (hK : IsCompactIn S K)
    (hv : ∀ q ∈ manyZeros F Ω, v q.2 ∈ S q.1 ∧
      Tendsto (fun q' => (q'.1, v q'.2)) (𝓝[manyZeros F Ω] q) (near S q.1 (v q.2)))
    (hA : ∀ q ∈ K, (zerosOver F Ω v q).Finite ∧ ∀ U ∈ 𝓝ˢ (zerosOver F Ω v q),
      ∀ᶠ q' in near S q.1 q.2, zerosOver F Ω v q' ⊆ U)
    (hW : ∀ q ∈ K, ∀ w, W q.1 q.2 w → ∀ U ∈ 𝓝ˢ (zerosOver F Ω v q), ∃ V ⊆ U, IsOpen V ∧
      zerosOver F Ω v q ⊆ V ∧ ∃ n : ℤ, HasManyNumber κ V (F q.1) n ∧ w = n / N) :
    ∃ I, IsIndexOn S K W I := by
  let C : Set (ℝ × Y) := {q | q ∈ manyZeros F Ω ∧ ∃ u, (q.1, u) ∈ K ∧ (v q.2).IsIsomorphic u}
  have hC : IsCompact C := by
    refine isCompact_iff_ultrafilter_le_nhds.2 fun l hl => ?_
    have hl := le_principal_iff.1 hl
    have : Nonempty (BareMap L) := let ⟨q, _⟩ := Filter.nonempty_of_mem hl; ⟨v q.2⟩
    have h0 : ∀ q ∈ C, ∃ u, (q.1, u) ∈ K ∧ (v q.2).IsIsomorphic u := fun q hq => hq.2
    choose! u hu using h0
    let g (q : ℝ × Y) : ℝ × BareMap L := (q.1, u q)
    obtain ⟨q₀, hq₀, hlq⟩ := hK (l.map g) (Ultrafilter.mem_map.2
      (mem_of_superset hl fun q hq => (hu q hq).1))
    have h1 : Tendsto Prod.fst (l : Filter (ℝ × Y)) (𝓝[Icc 0 1] q₀.1) :=
      (tendsto_fst_near q₀.1 q₀.2).comp (g := Prod.fst) hlq
    have h2 : ∃ x ∈ zerosOver F Ω v q₀, Tendsto Prod.snd (l : Filter (ℝ × Y)) (𝓝 x) := by
      by_contra! h
      have h3 : ∀ x ∈ zerosOver F Ω v q₀, ∃ U ∈ 𝓝 x, Prod.snd ⁻¹' U ∉ l := fun x hx => by
        simpa [Tendsto, Filter.le_def] using h x hx
      choose! U hU hUl using h3
      have h4 := (hA q₀ hq₀).2 (⋃ x ∈ zerosOver F Ω v q₀, U x) (mem_nhdsSet_iff_forall.2 fun x hx =>
        mem_of_superset (hU x hx) (subset_biUnion_of_mem hx))
      have h5 : ∀ᶠ q : ℝ × Y in l, q.2 ∈ ⋃ x ∈ zerosOver F Ω v q₀, U x := by
        have h5 : ∀ᶠ q in l, zerosOver F Ω v (g q) ⊆ ⋃ x ∈ zerosOver F Ω v q₀, U x := hlq h4
        filter_upwards [h5, hl] with q h6 h7 using h6 ⟨h7.1, (hu q h7).2⟩
      have h6 : (⋃ x ∈ zerosOver F Ω v q₀, Prod.snd ⁻¹' U x : Set (ℝ × Y)) ∈ l :=
        mem_of_superset h5 fun q hq => by simpa using hq
      obtain ⟨x, hx, hx'⟩ := (Ultrafilter.finite_biUnion_mem_iff (hA q₀ hq₀).1).1 h6
      exact hUl x hx hx'
    obtain ⟨x, hx, h3⟩ := h2
    exact ⟨(q₀.1, x), ⟨hx.1, q₀.2, hq₀, hx.2⟩,
      (h1.mono_right nhdsWithin_le_nhds).prodMk_nhds h3⟩
  obtain ⟨I, h1, h2, h3⟩ := hκ.exists_manyIndex hΩ hF hC fun q hq => hq.1.1
  have hst {t : ℝ} {f : ℝ × BareMap L → ℚ} (hf : IsSteadyOn S K t f) :
      IsSteadyAt F Ω C t fun q => f (q.1, v q.2) := fun x hx => by
    obtain ⟨h4, h5⟩ := hv _ hx
    exact ⟨h5.eventually (hf _ h4).1, fun h6 => ⟨hx, v x, (hf _ h4).2 h6, isIsomorphic_refl _⟩⟩
  classical
  refine ⟨fun f t => I (fun q => f (q.1, v q.2)) t / N, fun t ht f g hf hg => ?_,
    fun t ht f hf R hR hfR m u w hu hw => ?_, fun t ht f hf => ?_⟩
  · exact (congrArg (· / (N : ℚ)) (h1 t ht _ _ (hst hf) (hst hg))).trans (add_div _ _ _)
  · let ι := {k // f (t, u k) ≠ 0}
    have hK' (k : ι) : (t, u k) ∈ K := (hf _ (hR (hu.1 k))).2 k.2
    let A (k : ι) : Set Y := zerosOver F Ω v (t, u k)
    have hdisj : Pairwise (Disjoint on fun k : ι => 𝓝ˢ (A k)) := fun k k' hk =>
      (SeparatedNhds.of_isCompact_isCompact (hA _ (hK' k)).1.isCompact (hA _ (hK' k')).1.isCompact
        (disjoint_left.2 fun x hx hx' => hk (Subtype.ext ((hu.2 _ (hu.1 k)).unique
          (isIsomorphic_refl _) (hx.2.symm.trans hx'.2))))).disjoint_nhdsSet
    obtain ⟨s, hs, hs'⟩ := hdisj.exists_mem_filter_of_disjoint
    have hfA (k : ι) {x : Y} (hx : x ∈ A k) : f (t, v x) = f (t, u k) :=
      (pure_le_near ht (hv _ hx.1).1).trans (near_le_of_isIsomorphic hx.2)
        (hf _ (hR (hu.1 k))).1
    have hU (k : ι) : {x | (t, x) ∈ Ω ∧ ((t, x) ∈ manyZeros F Ω → f (t, v x) = f (t, u k))} ∈
        𝓝ˢ (A k) := by
      refine mem_nhdsSet_iff_forall.2 fun x hx => ?_
      obtain ⟨h4, h5⟩ := hv _ hx.1
      have h6 := eventually_nhdsWithin_iff.1 (h5.eventually (hf _ h4).1)
      have h7 : ∀ᶠ q in 𝓝 (t, x), q ∈ Ω := hΩ.mem_nhds hx.1.1
      filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually (h7.and h6)] with y h8
      exact ⟨h8.1, fun h9 => (h8.2 h9).trans (hfA k hx)⟩
    choose V hV hVo hAV n hn hwn using fun k : ι =>
      hW _ (hK' k) _ (hw k) _ (inter_mem (hs k) (hU k))
    have h4 := h3 t ht _ (hst hf) V (fun k => f (t, u k)) n hVo (fun k x hx => (hV k hx).2.1)
      (fun k k' hk => (hs' hk).mono ((hV k).trans inter_subset_left)
        ((hV k').trans inter_subset_left)) hn (fun k x hx => (hV k hx).2.2) fun x hx h5 => by
        have h6 := (hv _ hx).1
        obtain ⟨k, hk, -⟩ := hu.2 (v x) (by_contra fun h7 => h5 (hfR _ h6 h7))
        have h7 : f (t, v x) = f (t, u k) :=
          (pure_le_near ht h6).trans (near_le_of_isIsomorphic hk) (hf _ (hR (hu.1 k))).1
        exact ⟨⟨k, h7 ▸ h5⟩, hAV _ ⟨hx, hk⟩⟩
    refine (congrArg (· / (N : ℚ)) h4).trans ?_
    have h5 : ∀ k, k ∉ ({k | f (t, u k) ≠ 0} : Finset (Fin m)) → w k * f (t, u k) = 0 :=
      fun k hk => by simp_all
    rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ _) fun k _ => h5 k,
      Finset.sum_subtype (p := fun k => f (t, u k) ≠ 0) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [hwn k, mul_div_right_comm]
  · exact (h2 t ht _ (hf.mono fun s hs => hst hs)).mono fun s hs => congrArg (· / (N : ℚ)) hs

end BareCurves
