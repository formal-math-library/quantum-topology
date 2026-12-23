/-
Families of ends.
-/
import Canon.Lemmas.CassonGordon.Model.EquivariantGluing
import Canon.Lemmas.CassonGordon.Model.StretchEnd
import Canon.Lemmas.CassonGordon.Signature.CutFixedPart
import Canon.Lemmas.CassonGordon.Signature.InducedPiece
import Mathlib.Algebra.Group.Action.Sigma

/-!
# Families of ends

A family of disjointly embedded cylinders is one cylinder over the disjoint union of the bases, an
end if the tails are closed and compact cores remain; the ends of a family of spaces are an end
of their disjoint union.  A map which is the identity off a tail keeps every orientation, and
weighted signatures add over disjoint invariant open sets.

## Main definitions and results

* `CassonGordon.familyEnd`, `CassonGordon.isCylinderEnd_familyEnd`,
  `CassonGordon.isCylinderEnd_sigma`.
* `CassonGordon.mapsOrientation_of_cover`, `CassonGordon.mapsOrientation_of_eqOn_tail`.
* `CassonGordon.signatureOn_weighted_classesIn_iUnion`.
-/

open Set Function Filter Topology AlgebraicTopology Pointwise

noncomputable section

namespace CassonGordon

section Family

variable {κ : Type} {L : κ → Type} {A : Type}

/-- The cylinder over the disjoint union of the bases. -/
def familyEnd (a : ∀ j, L j × ℝ → A) (p : (Σ j, L j) × ℝ) : A := a p.1.1 (p.1.2, p.2)

/-- Its parts at times in a set. -/
theorem image_familyEnd (a : ∀ j, L j × ℝ → A) (s : Set ℝ) :
    familyEnd a '' (univ ×ˢ s) = ⋃ j, a j '' (univ ×ˢ s) := by
  ext x
  constructor
  · rintro ⟨⟨⟨j, l⟩, t⟩, ⟨-, ht⟩, rfl⟩
    exact mem_iUnion.2 ⟨j, (l, t), ⟨trivial, ht⟩, rfl⟩
  · intro h
    obtain ⟨j, ⟨l, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
    exact ⟨(⟨j, l⟩, t), ⟨trivial, ht⟩, rfl⟩

variable [∀ j, TopologicalSpace (L j)] [TopologicalSpace A]

/-- Disjoint open cylinders form one. -/
theorem isOpenEmbedding_familyEnd {a : ∀ j, L j × ℝ → A} (ha : ∀ j, IsOpenEmbedding (a j))
    (hd : ∀ i j, i ≠ j → Disjoint (range (a i)) (range (a j))) :
    IsOpenEmbedding (familyEnd a) := by
  let f : (Σ j, L j × ℝ) → A := fun q => a q.1 q.2
  have hf : IsOpenEmbedding f := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_sigma fun j => (ha j).continuous) ?_
      (isOpenMap_sigma.2 fun j => (ha j).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ (e : a i p = a j q)
    obtain rfl : i = j := by_contra fun h => disjoint_left.1 (hd i j h) ⟨p, rfl⟩ ⟨q, e.symm⟩
    rw [(ha i).injective e]
  exact hf.comp (Homeomorph.sigmaProdDistrib (X := L) (Y := ℝ)).isOpenEmbedding

/-- **The ends of one space** form one end. -/
theorem isCylinderEnd_familyEnd [Finite κ] {a : ∀ j, L j × ℝ → A}
    (ha : ∀ j, IsOpenEmbedding (a j))
    (hd : ∀ i j, i ≠ j → Disjoint (range (a i)) (range (a j)))
    (htail : ∀ j t, IsClosed (a j '' (univ ×ˢ Ici t)))
    (hcore : ∀ t, IsCompact (⋃ j, a j '' (univ ×ˢ Ioi t))ᶜ) : IsCylinderEnd (familyEnd a) where
  isOpenEmbedding := isOpenEmbedding_familyEnd ha hd
  isClosed_tail t := by
    rw [image_familyEnd]
    exact isClosed_iUnion_of_finite fun j => htail j t
  isCompact_core t := by
    rw [image_familyEnd]
    exact hcore t

omit [TopologicalSpace A] in
/-- **The ends of several spaces** form an end of their disjoint union. -/
theorem isCylinderEnd_sigma [Finite κ] {P : κ → Type} [∀ j, TopologicalSpace (P j)]
    {b : ∀ j, L j × ℝ → P j} (hb : ∀ j, IsCylinderEnd (b j)) :
    IsCylinderEnd (familyEnd fun j p => (⟨j, b j p⟩ : Σ j, P j)) := by
  have himg : ∀ j s, (fun p => (⟨j, b j p⟩ : Σ j, P j)) '' (univ ×ˢ s) =
      Sigma.mk j '' (b j '' (univ ×ˢ s)) := fun j s => (image_image _ _ _).symm
  refine isCylinderEnd_familyEnd
    (fun j => IsOpenEmbedding.sigmaMk.comp (hb j).isOpenEmbedding) (fun i j h => ?_)
    (fun j t => ?_) fun t => ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    exact h (congrArg Sigma.fst e).symm
  · rw [himg]
    exact IsClosedEmbedding.sigmaMk.isClosedMap _ ((hb j).isClosed_tail t)
  · have e : (⋃ j, (fun p => (⟨j, b j p⟩ : Σ j, P j)) '' (univ ×ˢ Ioi t))ᶜ =
        ⋃ j, Sigma.mk j '' (b j '' (univ ×ˢ Ioi t))ᶜ := by
      ext ⟨j, x⟩
      simp only [himg, mem_compl_iff, mem_iUnion, mem_image]
      refine ⟨fun h => ⟨j, x, fun hx => h ⟨j, x, hx, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨i, y, hy, e⟩ ⟨i', y', hy', e'⟩
      obtain rfl : i' = i := congrArg Sigma.fst (e'.trans e.symm)
      exact hy (sigma_mk_injective (e'.trans e.symm) ▸ hy')
    rw [e]
    exact isCompact_iUnion fun j => ((hb j).isCompact_core t).image continuous_sigmaMk

end Family

section Orientation

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n : ℕ}
  {O : singularChain M n → M → Prop} {O' : singularChain M' n → M' → Prop}

/-- Whether an injective map carries an orientation to another is decided on a cover. -/
theorem mapsOrientation_of_cover {ι : Type*} {N : ι → Type} [∀ i, TopologicalSpace (N i)]
    {f : ∀ i, C(N i, M)} {P : ∀ i, singularChain (N i) n → N i → Prop}
    (hcov : ∀ x, ∃ i y, f i y = x) (hP : ∀ i, IsOrientation (P i)) (hO : IsOrientation O)
    (hO' : IsOrientation O') (hfO : ∀ i, MapsOrientation (f i) (P i) O) {g : C(M, M')}
    (hg : Injective g) (h : ∀ i, MapsOrientation (g.comp (f i)) (P i) O') :
    MapsOrientation g O O' := by
  intro z x hz
  obtain ⟨i, y, rfl⟩ := hcov x
  obtain ⟨_, hN, w, -, hw⟩ := (hP i).exists_nhds y
  have hwy := hw y (mem_of_mem_nhds hN)
  have h1 := (hO.homologousRel (hfO i w y hwy) hz).singularChainPush_compl hg
  rw [image_singleton, ← singularChainPush_comp] at h1
  exact hO'.of_homologousRel (h i w y hwy) h1

variable {L B : Type} [TopologicalSpace L] [TopologicalSpace B] [T2Space B] {b : L × ℝ → B}
  {P : singularChain B n → B → Prop}

/-- **A map which is the identity off a tail keeps every orientation.** -/
theorem mapsOrientation_of_eqOn_tail (hb : IsCylinderEnd b) {f : C(B, B)}
    (hf : IsOpenEmbedding f) (hid : ∀ x ∉ b '' (univ ×ˢ Ici (-1)), f x = x) (hn : n ≠ 0)
    (hP : IsOrientation P) : MapsOrientation f P P := by
  set T := b '' (univ ×ˢ Ici (-1))
  have hQ : IsOrientation (pullbackOrientation f P) := hP.pullback hf.isLocalHomeomorph
  choose s hs using fun x => IsOrientation.exists_units_eventually hQ hP hn x
  have hloc : IsLocallyConstant s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [hs x] with y hy
    obtain ⟨_, hN, z, -, hz⟩ := hQ.exists_nhds y
    have hzy := hz y (mem_of_mem_nhds hN)
    exact hP.units_eq hn (((hs y).self_of_nhds z).1 hzy) ((hy z).1 hzy)
  -- off the tail the sign is one
  have hV : IsOpen Tᶜ := (hb.isClosed_tail (-1)).isOpen_compl
  have hone : ∀ x ∉ T, s x = 1 := fun x hx => by
    let i : C((Tᶜ : Set B), B) := subsetInclusion Tᶜ
    have hi : IsOpenEmbedding i := hV.isOpenEmbedding_subtypeVal
    obtain ⟨_, hN, w, -, hw⟩ := (hP.pullback hi.isLocalHomeomorph).exists_nhds ⟨x, hx⟩
    have hwx := hw _ (mem_of_mem_nhds hN)
    have h1 := mapsOrientation_pullbackOrientation_of_comp_eq (g := i) hi.injective hi.isOpenMap
      (p := i) (p' := f) (fun y => hid y.1 y.2) _ _ hwx
    have h2 := mapsOrientation_pullbackOrientation_self hP hi.injective _ _ hwx
    exact hP.units_eq hn (((hs x).self_of_nhds _).1 h1) (by rw [one_smul]; exact h2)
  have hall : ∀ x, s x = 1 := fun x => by
    by_cases hx : x ∈ T
    · obtain ⟨⟨l, t⟩, -, rfl⟩ := hx
      have hc : IsPreconnected (range fun u : ℝ => b (l, u)) :=
        isPreconnected_range (hb.isOpenEmbedding.continuous.comp
          (continuous_const.prodMk continuous_id))
      rw [hloc.apply_eq_of_isPreconnected hc ⟨t, rfl⟩ ⟨-2, rfl⟩]
      refine hone _ ?_
      rw [mem_tail_iff hb.isOpenEmbedding, mem_Ici]
      norm_num
    · exact hone x hx
  intro z x hz
  refine mapsOrientation_pullbackOrientation_self hP hf.injective z x ?_
  refine ((hs x).self_of_nhds z).2 ?_
  rwa [hall, one_smul]

end Orientation

section Signature

variable {G : Type} [CommGroup G] [Fintype G] {M : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M] {n k : ℕ}
  {O : singularChain M n → M → Prop}

omit [Fintype G] in
/-- **Weighted signatures add** over disjoint invariant open sets. -/
theorem signatureOn_weighted_classesIn_iUnion (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O) (hn : n ≠ 0)
    (hk : k + k = n) (he : Even k) {ι : Type} [Fintype ι] {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (onFun Disjoint U))
    (hinv : ∀ i (g : G), g • U i = U i) {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn
        (classesIn (⋃ i, U i) k) =
      ∑ i, ((Oriented.selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn
        (classesIn (U i) k) := by
  have := Oriented.finiteDimensional_middle hO hn hk
  rw [classesIn_iUnion_of_pairwise_disjoint hU hdisj]
  refine LinearMap.BilinForm.signatureOn_iSup_of_orthogonal
    (LinearMap.BilinForm.weighted_isSymm (Oriented.selfPairing_isSymm hO hk he)
      (Oriented.selfPairing_cohomologyRep hO hg hk) hw) fun i j hij x hx y hy => ?_
  rw [LinearMap.BilinForm.weighted_apply]
  exact Oriented.selfPairing_eq_zero_of_disjoint hO hk (hU j) (hdisj hij) hx
    (Representation.asAlgebraHom_mem_of_invariant _
      (fun g _ hx => Oriented.cohomologyRep_mem_classesIn_self (hinv j) g hx) w hy)

end Signature

end CassonGordon
