/-
Pendant edges at marked vertices of complexes.
-/
import Canon.Bridge.Proofs.Pachner.CommonSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.PL

/-!
# Pendant edges

Marked vertices of a complex get pendant edges with new free ends.  A piecewise linear
homeomorphism that carries marked vertices onto marked vertices extends linearly along the
pendant edges, so the complexes with pendant edges are stellar equivalent, up to the names of
their vertices.  In such a sequence of stellar moves the marked vertices cannot be removed.

## Main definitions

* `Canon.pendantComplex`: the complex with pendant edges.

## Main results

* `Canon.exists_stellarEquivalent_pendant`: the stellar equivalence.
-/

open Set Canon.Stellar

noncomputable section

namespace Canon

variable {W W' : Type*}

/-- The complex with a pendant edge at each marked vertex, whose free end is named by it. -/
def pendantComplex (L : AbstractSimplicialComplex W) (R : Set W) :
    AbstractSimplicialComplex (W ⊕ R) where
  faces := {s | s.Nonempty ∧ ((∃ t ∈ L.faces, ∀ x ∈ s, ∃ w ∈ t, x = .inl w) ∨
    ∃ r : R, ∀ x ∈ s, x = .inl r.1 ∨ x = .inr r)}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.1, fun _ hts ht => ⟨ht,
    hs.2.imp (fun ⟨t, htL, h⟩ => ⟨t, htL, fun x hx => h x (hts hx)⟩)
      fun ⟨r, h⟩ => ⟨r, fun x hx => h x (hts hx)⟩⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    rcases v with w | r
    · exact .inl ⟨{w}, L.singleton_mem w, fun x hx =>
        ⟨w, Finset.mem_singleton_self w, Finset.mem_singleton.1 hx⟩⟩
    · exact .inr ⟨r, fun x hx => .inr (Finset.mem_singleton.1 hx)⟩⟩

section Realisation

variable [Fintype W] {L : AbstractSimplicialComplex W} {R : Set W} [Fintype R]

open Classical in
/-- The point with weight `t` at the free end of a pendant edge. -/
def pendantPoint (r : R) (t : ℝ) : W ⊕ R → ℝ :=
  Sum.elim (Pi.single r.1 (1 - t)) (Pi.single r t)

open Classical in
/-- The retraction onto the complex, free ends going to their vertices. -/
def pendantRetract : (W ⊕ R → ℝ) →ₗ[ℝ] W → ℝ :=
  LinearMap.pi fun w => LinearMap.proj (Sum.inl w) +
    ∑ r : R, if r.1 = w then LinearMap.proj (Sum.inr r) else 0

open Classical in
omit [Fintype W] in
/-- The retraction in coordinates. -/
theorem pendantRetract_apply (x : W ⊕ R → ℝ) (w : W) :
    pendantRetract x w = x (.inl w) + ∑ r : R, if r.1 = w then x (.inr r) else 0 := by
  simp only [pendantRetract, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.proj_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> rfl

open Classical in
omit [Fintype W] in
/-- A pendant point retracts to its vertex. -/
theorem pendantRetract_pendantPoint (r : R) (t : ℝ) :
    pendantRetract (pendantPoint r t) = Pi.single r.1 1 := by
  funext w
  rw [pendantRetract_apply, Finset.sum_eq_single r (fun q _ hq => by
    simp [pendantPoint, hq]) (by simp)]
  rcases eq_or_ne r.1 w with rfl | hw
  · simp [pendantPoint]
  · simp [pendantPoint, hw, hw.symm]

/-- A point of the complex, seen in the complex with pendant edges. -/
theorem elim_mem_pendant {y : W → ℝ} (hy : y ∈ geometricRealization L) :
    (Sum.elim y fun _ : R => (0 : ℝ)) ∈ geometricRealization (pendantComplex L R) := by
  obtain ⟨t, ht, ⟨⟨h0, h1⟩, hv⟩⟩ := mem_iUnion₂.1 hy
  refine mem_iUnion₂.2 ⟨t.map ⟨Sum.inl, Sum.inl_injective⟩,
    ⟨(L.isRelLowerSet_faces ht).1.map, .inl ⟨t, ht, fun x hx => ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨w, hw, rfl⟩
  · rintro (w | r)
    exacts [h0 w, le_rfl]
  · simpa [Fintype.sum_sum_type] using h1
  · rintro (w | r) hx
    · exact hv w fun hw => hx (Finset.mem_map.2 ⟨w, hw, rfl⟩)
    · rfl

open Classical in
/-- A point of a pendant edge lies in the complex with pendant edges. -/
theorem pendantPoint_mem (r : R) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    pendantPoint r t ∈ geometricRealization (pendantComplex L R) := by
  refine mem_iUnion₂.2 ⟨{.inl r.1, .inr r}, ⟨Finset.insert_nonempty _ _,
    .inr ⟨r, fun x hx => by simpa using hx⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro (w | q) <;> simp only [pendantPoint, Sum.elim_inl, Sum.elim_inr, Pi.single_apply] <;>
      split_ifs <;> linarith
  · simp [pendantPoint, Fintype.sum_sum_type]
  · rintro (w | q) hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hx <;> simp [pendantPoint, hx]

open Classical in
/-- A point of the complex with pendant edges lies in the complex or on a pendant edge. -/
theorem exists_of_mem_pendant {x : W ⊕ R → ℝ}
    (hx : x ∈ geometricRealization (pendantComplex L R)) :
    (∃ y ∈ geometricRealization L, x = Sum.elim y fun _ => 0) ∨
      ∃ r t, 0 ≤ t ∧ t ≤ 1 ∧ x = pendantPoint r t := by
  obtain ⟨s, ⟨-, hs⟩, ⟨⟨h0, h1⟩, hv⟩⟩ := mem_iUnion₂.1 hx
  rw [Fintype.sum_sum_type] at h1
  rcases hs with ⟨t, ht, hst⟩ | ⟨r, hr⟩
  · have hz : ∀ q : R, x (.inr q) = 0 := fun q => hv _ fun hq => by
      obtain ⟨w, -, h⟩ := hst _ hq
      simp at h
    refine .inl ⟨fun w => x (.inl w), mem_iUnion₂.2 ⟨t, ht,
      ⟨⟨fun w => h0 _, by simpa [hz] using h1⟩,
      fun w hw => hv _ fun h => ?_⟩⟩, funext ?_⟩
    · obtain ⟨u, hu, he⟩ := hst _ h
      exact hw (Sum.inl_injective he ▸ hu)
    · rintro (w | q)
      exacts [rfl, hz q]
  · have hz : ∀ q : R, q ≠ r → x (.inr q) = 0 := fun q hq => hv _ fun h => by
      simpa [hq] using hr _ h
    have hz' : ∀ w, w ≠ r.1 → x (.inl w) = 0 := fun w hw => hv _ fun h => by
      simpa [hw] using hr _ h
    rw [Finset.sum_eq_single r.1 (fun w _ hw => hz' w hw) (by simp),
      Finset.sum_eq_single r (fun q _ hq => hz q hq) (by simp)] at h1
    refine .inr ⟨r, x (.inr r), h0 _, by linarith [h0 (.inl r.1)], funext ?_⟩
    rintro (w | q)
    · rcases eq_or_ne w r.1 with rfl | hw
      · simp only [pendantPoint, Sum.elim_inl, Pi.single_eq_same]
        linarith
      · simp [pendantPoint, hw, hz' w hw]
    · rcases eq_or_ne q r with rfl | hq
      · simp [pendantPoint]
      · simp [pendantPoint, hq, hz q hq]

open Classical in
/-- The retraction maps into the complex. -/
theorem mapsTo_pendantRetract :
    MapsTo pendantRetract (geometricRealization (pendantComplex L R))
      (geometricRealization L) := by
  intro x hx
  rcases exists_of_mem_pendant hx with ⟨y, hy, rfl⟩ | ⟨r, t, -, -, rfl⟩
  · convert hy using 1
    funext w
    simp [pendantRetract_apply]
  · rw [pendantRetract_pendantPoint]
    exact mem_iUnion₂.2 ⟨{r.1}, L.singleton_mem r.1, single_mem_stdSimplex ℝ r.1,
      fun v hv => Pi.single_eq_of_ne (by simpa using hv) 1⟩

variable [Fintype W'] {L' : AbstractSimplicialComplex W'} {R' : Set W'}

open Classical in
/-- The correction of the weights along the pendant edges. -/
def pendantShift (φ : R ≃ R') : (W ⊕ R → ℝ) →ₗ[ℝ] W' ⊕ R' → ℝ :=
  LinearMap.pi (Sum.elim (fun w => -∑ r : R, if (φ r).1 = w then LinearMap.proj (Sum.inr r) else 0)
    fun q => LinearMap.proj (Sum.inr (φ.symm q)))

/-- The extension of a map along the pendant edges. -/
def pendantMap (g : (W → ℝ) → W' → ℝ) (φ : R ≃ R') (x : W ⊕ R → ℝ) : W' ⊕ R' → ℝ :=
  (Sum.elim (g (pendantRetract x)) fun _ => 0) + pendantShift φ x

open Classical in
omit [Fintype W] [Fintype W'] in
/-- The extension agrees with the map on the complex. -/
theorem pendantMap_elim (g : (W → ℝ) → W' → ℝ) (φ : R ≃ R') (y : W → ℝ) :
    pendantMap g φ (Sum.elim y fun _ => 0) = Sum.elim (g y) fun _ => 0 := by
  have hy : pendantRetract (Sum.elim y fun _ : R => (0 : ℝ)) = y := by
    funext w
    simp [pendantRetract_apply]
  funext z
  rcases z with w | q
  · simp only [pendantMap, pendantShift, hy, Pi.add_apply, Sum.elim_inl, LinearMap.pi_apply,
      LinearMap.neg_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_zero fun r _ => by split_ifs <;> simp]
    simp
  · simp [pendantMap, pendantShift, hy]

open Classical in
omit [Fintype W] [Fintype W'] in
/-- The extension is linear along the pendant edges. -/
theorem pendantMap_pendantPoint {g : (W → ℝ) → W' → ℝ} {φ : R ≃ R'}
    (hg : ∀ r : R, g (Pi.single r.1 1) = Pi.single (φ r).1 1) (r : R) (t : ℝ) :
    pendantMap g φ (pendantPoint r t) = pendantPoint (φ r) t := by
  funext z
  rcases z with w | q
  · simp only [pendantMap, Pi.add_apply, Sum.elim_inl, pendantRetract_pendantPoint, hg,
      pendantShift, LinearMap.pi_apply, LinearMap.neg_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single r (fun q _ hq => by
      split_ifs <;> simp [pendantPoint, hq]) (by simp)]
    rcases eq_or_ne (φ r).1 w with rfl | hw
    · simp [pendantPoint]
      ring
    · simp [pendantPoint, hw, hw.symm]
  · rcases eq_or_ne q (φ r) with rfl | hq
    · simp [pendantMap, pendantShift, pendantPoint]
    · have : φ.symm q ≠ r := fun h => hq (by rw [← h, φ.apply_symm_apply])
      simp [pendantMap, pendantShift, pendantPoint, hq, this]

/-- The extension of a piecewise linear map is piecewise linear. -/
theorem isPiecewiseAffineOn_pendantMap {g : (W → ℝ) → W' → ℝ} [Fintype R'] (φ : R ≃ R')
    (hg : IsPiecewiseAffineOn g (geometricRealization L)) :
    IsPiecewiseAffineOn (pendantMap g φ) (geometricRealization (pendantComplex L R)) := by
  let p : (W ⊕ R → ℝ) →ᴬ[ℝ] W → ℝ :=
    (LinearMap.toContinuousLinearMap pendantRetract).toContinuousAffineMap
  let a : (W' → ℝ) × (W ⊕ R → ℝ) →ₗ[ℝ] W' ⊕ R' → ℝ :=
    LinearMap.coprod
      (LinearMap.pi (Sum.elim (fun w => LinearMap.proj w) fun _ => 0)) (pendantShift φ)
  have h := (isPiecewiseAffineOn_continuousAffineMap
    (LinearMap.toContinuousLinearMap a).toContinuousAffineMap univ).comp
    ((hg.comp (isPiecewiseAffineOn_continuousAffineMap p _) mapsTo_pendantRetract).prodMk
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (W ⊕ R → ℝ)) _))
    (mapsTo_univ _ _)
  refine h.congr fun x _ => funext fun z => ?_
  rcases z with w | q <;> simp [pendantMap, p, a]

open Classical in
/-- The extensions of inverse maps are inverse. -/
theorem pendantMap_mapsTo_and_leftInv [Fintype R'] {g : (W → ℝ) → W' → ℝ} {g' : (W' → ℝ) → W → ℝ}
    (φ : R ≃ R') (hmaps : MapsTo g (geometricRealization L) (geometricRealization L'))
    (hinv : LeftInvOn g' g (geometricRealization L))
    (hg : ∀ r : R, g (Pi.single r.1 1) = Pi.single (φ r).1 1)
    (hg' : ∀ q : R', g' (Pi.single q.1 1) = Pi.single (φ.symm q).1 1) :
    MapsTo (pendantMap g φ) (geometricRealization (pendantComplex L R))
        (geometricRealization (pendantComplex L' R')) ∧
      LeftInvOn (pendantMap g' φ.symm) (pendantMap g φ)
        (geometricRealization (pendantComplex L R)) := by
  constructor <;> intro x hx <;> rcases exists_of_mem_pendant hx with
    ⟨y, hy, rfl⟩ | ⟨r, t, h0, h1, rfl⟩
  · rw [pendantMap_elim]
    exact elim_mem_pendant (hmaps hy)
  · rw [pendantMap_pendantPoint hg]
    exact pendantPoint_mem _ h0 h1
  · rw [pendantMap_elim, pendantMap_elim, hinv hy]
  · rw [pendantMap_pendantPoint hg, pendantMap_pendantPoint hg', φ.symm_apply_apply]

end Realisation

open Classical in
/-- A piecewise linear homeomorphism that carries the marked vertices onto the marked vertices
extends to the complexes with pendant edges. -/
theorem exists_plHomeomorph_pendant [Fintype W] [Fintype W'] {L : AbstractSimplicialComplex W}
    {L' : AbstractSimplicialComplex W'} {R : Set W} {R' : Set W'} [Fintype R] [Fintype R']
    (g : PLHomeomorph L L')
    (hg : g.toFun '' ((fun v => Pi.single v 1) '' R) = (fun v => Pi.single v 1) '' R') :
    Nonempty (PLHomeomorph (pendantComplex L R) (pendantComplex L' R')) := by
  have hmem : ∀ r : W, (Pi.single r 1 : W → ℝ) ∈ geometricRealization L := fun r =>
    mem_iUnion₂.2 ⟨{r}, L.singleton_mem r, single_mem_stdSimplex ℝ r,
      fun v hv => Pi.single_eq_of_ne (by simpa using hv) 1⟩
  have h1 : ∀ r : R, ∃ q : R', g.toFun (Pi.single r.1 1) = Pi.single q.1 1 := fun r => by
    have : g.toFun (Pi.single r.1 1) ∈ (fun v => (Pi.single v 1 : W' → ℝ)) '' R' :=
      hg ▸ mem_image_of_mem _ (mem_image_of_mem _ r.2)
    obtain ⟨q, hq, he⟩ := this
    exact ⟨⟨q, hq⟩, he.symm⟩
  choose φ hφ using h1
  have hbij : Function.Bijective φ := by
    refine ⟨fun r r' h => Subtype.ext ?_, fun q => ?_⟩
    · have he := congrArg g.invFun ((hφ r).trans (h ▸ (hφ r').symm))
      rw [g.leftInvOn (hmem _), g.leftInvOn (hmem _)] at he
      by_contra hne
      simpa [hne] using congrFun he r.1
    · have : (Pi.single q.1 1 : W' → ℝ) ∈ g.toFun '' ((fun v => Pi.single v 1) '' R) :=
        hg.symm ▸ mem_image_of_mem _ q.2
      obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := this
      refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
      have he' := (hφ ⟨r, hr⟩).symm.trans he
      by_contra hne
      simpa [hne] using congrFun he' (φ ⟨r, hr⟩).1
  let e := Equiv.ofBijective φ hbij
  have hinv : ∀ q : R', g.invFun (Pi.single q.1 1) = Pi.single (e.symm q).1 1 := fun q => by
    conv_lhs => rw [← e.apply_symm_apply q]
    rw [show e (e.symm q) = φ (e.symm q) from rfl, ← hφ, g.leftInvOn (hmem _)]
  obtain ⟨m, l⟩ := pendantMap_mapsTo_and_leftInv e g.mapsTo g.leftInvOn hφ hinv
  obtain ⟨m', l'⟩ := pendantMap_mapsTo_and_leftInv e.symm g.mapsTo_inv g.rightInvOn hinv
    (fun r => by simpa [e] using hφ r)
  exact ⟨⟨pendantMap g.toFun e, pendantMap g.invFun e.symm, m, m', l, by simpa using l',
    isPiecewiseAffineOn_pendantMap e g.isPiecewiseAffineOn,
    isPiecewiseAffineOn_pendantMap e.symm g.isPiecewiseAffineOn_inv⟩⟩

open PreAbstractSimplicialComplex in
/-- Piecewise linearly homeomorphic complexes on finite vertex types are stellar equivalent, once
named in an infinite type. -/
theorem exists_stellarEquivalent_of_plHomeomorph {ι : Type*} [DecidableEq ι] [Infinite ι]
    [Fintype W] [Fintype W'] [DecidableEq W] [DecidableEq W']
    {L : AbstractSimplicialComplex W} {L' : AbstractSimplicialComplex W'}
    (g : PLHomeomorph L L') {f : W → ι} (hf : Function.Injective f) :
    ∃ f' : W' → ι, Function.Injective f' ∧
      (L.toPreAbstractSimplicialComplex.map f).StellarEquivalent
        (L'.toPreAbstractSimplicialComplex.map f') := by
  classical
  obtain ⟨A, r, -, hLA, hr, hLB, -, -⟩ := exists_common_subdivision g
  have hA : IsComplex A :=
    (isComplex_iff_of_linked hLA).1 (isComplex_image (isComplex_baseFaces _) _)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Label W → ι, ∀ v, f₀ (baseLabel v) = f v :=
    ⟨Function.extend baseLabel f fun _ => Classical.arbitrary ι,
      fun v => baseLabel_injective.extend_apply _ _ v⟩
  obtain ⟨f₁, hf₁, h₁⟩ := (transports_of_linked (ι := ι) hLA).1 f₀ (by
    rw [labelledFaces, verts_image]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    rw [hf₀, hf₀] at h
    rw [hf h])
  obtain ⟨f', hf', heq⟩ := exists_injOn_comp_eqOn hr hf₁
  obtain ⟨f₂, hf₂, h₂⟩ := (transports_of_linked (ι := ι) hLB).2 f' (by rwa [verts_image])
  rw [generated_image hA, map_map_comp, map_congr_of_eqOn (f := f' ∘ r) (g := f₁)
    fun s hs x hx => heq (subset_verts hs hx)] at h₂
  rw [generated_labelledFaces, map_map_comp] at h₂
  rw [generated_labelledFaces, map_map_comp,
    show f₀ ∘ baseLabel = f from funext hf₀] at h₁
  refine ⟨f₂ ∘ baseLabel, fun v w h => baseLabel_injective (hf₂ ?_ ?_ h),
    (Set.toFinite _).image _, h₁.trans h₂⟩
  all_goals
    rw [labelledFaces, verts_image]
    exact mem_image_of_mem _ ⟨_, .inr (L'.singleton_mem _), Finset.mem_singleton_self _⟩

open Classical in
/-- **Complexes with pendant edges at the marked vertices are stellar equivalent** when a
piecewise linear homeomorphism carries the marked vertices onto the marked vertices. -/
theorem exists_stellarEquivalent_pendant {ι : Type*} [DecidableEq ι] [Infinite ι]
    [Fintype W] [Fintype W'] {L : AbstractSimplicialComplex W}
    {L' : AbstractSimplicialComplex W'} {R : Set W} {R' : Set W'} (g : PLHomeomorph L L')
    (hg : g.toFun '' ((fun v => Pi.single v 1) '' R) = (fun v => Pi.single v 1) '' R')
    {f : W ⊕ R → ι} (hf : Function.Injective f) :
    ∃ f' : W' ⊕ R' → ι, Function.Injective f' ∧
      ((pendantComplex L R).toPreAbstractSimplicialComplex.map f).StellarEquivalent
        ((pendantComplex L' R').toPreAbstractSimplicialComplex.map f') := by
  obtain ⟨g'⟩ := exists_plHomeomorph_pendant g hg
  exact exists_stellarEquivalent_of_plHomeomorph g' hf

end Canon
