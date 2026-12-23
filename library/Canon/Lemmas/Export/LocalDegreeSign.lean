/-
How an injective map between oriented manifolds acts on the generators of local homology.
-/
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.TopManifold.ROrientation

/-!
# The sign of an injective map in local homology

Let `M` and `N` be Hausdorff spaces with charts in `ℝⁿ` and `μ`, `μ'` orientations by generators
of the local homology.  A continuous injective map on an open subset `U` of `M` is an open
embedding by invariance of domain, so both families pull back to locally consistent families on
`U`; the two pulled-back families agree on an open and closed set.

## Main results

* `Export.isOpenEmbedding_restrict_of_injOn`: invariance of domain on a manifold.
* `Export.eventually_matches_iff`: matching the two orientations is locally constant.
* `Export.matches_of_preconnectedSpace`: on a connected space it holds everywhere or nowhere.
* `Export.matches_or_neg`: at each point one of `μ'` and `-μ'` is matched, and not both.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

universe u v

namespace Export

variable {n : ℕ}

section Charts

variable {M : Type u} [TopologicalSpace M]

/-- A chart in `ℝⁿ` gives one in the lift of `ℝⁿ` to any universe. -/
theorem exists_uliftChart {x : M}
    (h : ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    ∃ e : OpenPartialHomeomorph M (ULift.{u} (EuclideanSpace ℝ (Fin n))), x ∈ e.source := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.trans Homeomorph.ulift.symm.toOpenPartialHomeomorph, ⟨he, mem_univ _⟩⟩

/-- A Hausdorff space covered by charts in `ℝⁿ` is regular. -/
theorem regularSpace_of_charts [T2Space M]
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    RegularSpace M := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := range fun x => (hM x).choose
      chartAt := fun x => (hM x).choose
      mem_chart_source := fun x => (hM x).choose_spec
      chart_mem_atlas := fun x => mem_range_self x }
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  infer_instance

/-- The generators of the local homology at a chart point are free. -/
theorem bijective_smul_localOrientation' {R : Type v} [CommRing R] [T1Space M] {x : M}
    (h : ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (μ : LocalOrientation R n M x) : Function.Bijective fun r : R => r • μ.val := by
  obtain ⟨e, he⟩ := exists_uliftChart h
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R e he
    (n := n) (by simp)
  exact (span_singleton_eq_top_iff_bijective_smul hμ₀ μ.val).1 μ.span_eq_top

/-- Two generators of the local homology at a chart point are equal or opposite. -/
theorem localOrientation_eq_or_eq_neg [T1Space M] {x : M}
    (h : ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (μ : LocalOrientation ℤ n M x) {α : homologyAlong ℤ ({x} : Set M) n}
    (hα : Submodule.span ℤ {α} = ⊤) : α = μ.val ∨ α = -μ.val := by
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul
    (bijective_smul_localOrientation' h μ) α).1 hα
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (hu.trans ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)))
  · exact Or.inr (hu.trans ((int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul _)))

/-- A generator of the local homology at a chart point is not its own negative. -/
theorem localOrientation_ne_neg [T1Space M] {x : M}
    (h : ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (μ : LocalOrientation ℤ n M x) : μ.val ≠ -μ.val := by
  intro hμ
  exact neg_ne_self_of_bijective_smul (bijective_smul_localOrientation' h μ)
    (show (-1 : ℤ) ≠ 1 by decide) hμ.symm

end Charts

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- **Invariance of domain on manifolds.** A map which is continuous and injective on an open set
restricts to an open embedding of that set. -/
theorem isOpenEmbedding_restrict_of_injOn
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (hN : ∀ y : N, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), y ∈ e.source)
    {U : Set M} (hU : IsOpen U) {f : M → N} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpenEmbedding (U.domRestrict f) := by
  have hc : Continuous (U.domRestrict f) := hf.domRestrict
  have hinj : Function.Injective (U.domRestrict f) := hi.injective
  refine .of_continuous_injective_isOpenMap hc hinj ?_
  refine _root_.Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin n)) rfl continuous_id Function.injective_id (fun p => ?_) hN
    hc hinj
  obtain ⟨e, he⟩ := hM p
  have : Nonempty U := ⟨p⟩
  exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
    ⟨mem_univ _, he⟩⟩

variable {W : Type u} [TopologicalSpace W]

/-- A class at `w` which the inclusion `j` sends to the orientation of the source and `g` to that
of the target: the map `g ∘ j⁻¹` matches the orientations at `j w`. -/
def Matches (j : W → M) (hj : IsOpenEmbedding j) (g : W → N) (hg : IsOpenEmbedding g)
    (μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) n)
    (μ' : ∀ y : N, homologyAlong ℤ ({y} : Set N) n) (w : W) : Prop :=
  ∃ α : homologyAlong ℤ ({w} : Set W) n,
    (homologyAlong.map ℤ j hj.continuous hj.injective w n).hom α = μ (j w) ∧
      (homologyAlong.map ℤ g hg.continuous hg.injective w n).hom α = μ' (g w)

variable [T2Space M] [T2Space N] {j : W → M} {hj : IsOpenEmbedding j} {g : W → N}
  {hg : IsOpenEmbedding g} {μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) n}
  {μ' : ∀ y : N, homologyAlong ℤ ({y} : Set N) n}

omit [T2Space M] [T2Space N] in
/-- Pulled-back families decide matching. -/
theorem matches_iff [T1Space M] [T1Space N] {a b : ∀ w : W, homologyAlong ℤ ({w} : Set W) n}
    (ha : ∀ w, (homologyAlong.map ℤ j hj.continuous hj.injective w n).hom (a w) = μ (j w))
    (hb : ∀ w, (homologyAlong.map ℤ g hg.continuous hg.injective w n).hom (b w) = μ' (g w))
    (w : W) : Matches j hj g hg μ μ' w ↔ a w = b w := by
  refine ⟨fun ⟨α, h₁, h₂⟩ => ?_, fun h => ⟨a w, ha w, h ▸ hb w⟩⟩
  have e₁ := (homologyAlong.bijective_map ℤ j hj w n).1 (h₁.trans (ha w).symm)
  have e₂ := (homologyAlong.bijective_map ℤ g hg w n).1 (h₂.trans (hb w).symm)
  exact e₁.symm.trans e₂

/-- **Matching is locally constant.** -/
theorem eventually_matches_iff
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (hN : ∀ y : N, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), y ∈ e.source)
    (hμ : IsLocallyConsistent ℤ n μ) (hμ' : IsLocallyConsistent ℤ n μ') (w : W) :
    ∀ᶠ v in 𝓝 w, (Matches j hj g hg μ μ' v ↔ Matches j hj g hg μ μ' w) := by
  have := regularSpace_of_charts hM
  have := regularSpace_of_charts hN
  obtain ⟨a, ha⟩ := homologyAlong.exists_map_eq j hj μ
  obtain ⟨b, hb⟩ := homologyAlong.exists_map_eq g hg μ'
  obtain ⟨U₁, hU₁, hw₁, z₁, hz₁⟩ := hμ.of_map_eq j hj ha w
  obtain ⟨U₂, hU₂, hw₂, z₂, hz₂⟩ := hμ'.of_map_eq g hg hb w
  have : T2Space W := hj.isEmbedding.t2Space
  have : Nonempty W := ⟨w⟩
  obtain ⟨e, he⟩ := exists_uliftChart (hM (j w))
  filter_upwards [homologyAlong.eventually_restrict_eq_iff ℤ
    ((hj.toOpenPartialHomeomorph j).trans e) ⟨mem_univ w, he⟩ (hU₁.mem_nhds hw₁)
    (hU₂.mem_nhds hw₂) z₁ z₂, hU₁.mem_nhds hw₁, hU₂.mem_nhds hw₂] with v hv h1 h2
  rw [matches_iff ha hb, matches_iff ha hb, ← hz₁ v h1, ← hz₂ v h2, ← hz₁ w hw₁, ← hz₂ w hw₂]
  exact hv h1 h2

/-- **Matching propagates on a connected space.** -/
theorem matches_of_preconnectedSpace [PreconnectedSpace W]
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (hN : ∀ y : N, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), y ∈ e.source)
    (hμ : IsLocallyConsistent ℤ n μ) (hμ' : IsLocallyConsistent ℤ n μ') {w : W}
    (h : Matches j hj g hg μ μ' w) (v : W) : Matches j hj g hg μ μ' v :=
  have hev := eventually_matches_iff (hg := hg) (hj := hj) hM hN hμ hμ'
  have hc : IsClopen {v | Matches j hj g hg μ μ' v} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · filter_upwards [hev x] with y hy
      exact fun h' => hx (hy.1 h')
    · filter_upwards [hev x] with y hy
      exact hy.2 hx
  show v ∈ {v | Matches j hj g hg μ μ' v} from
    (hc.eq_univ ⟨w, h⟩).symm ▸ mem_univ v

/-- **At each point exactly one of an orientation and its opposite is matched.** -/
theorem matches_or_neg
    (hN : ∀ y : N, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), y ∈ e.source)
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (w : W) (ν : LocalOrientation ℤ n N (g w))
    (hν : μ' (g w) = ν.val) :
    (Matches j hj g hg μ μ' w ∨ Matches j hj g hg μ (fun y => -μ' y) w) ∧
      ¬ (Matches j hj g hg μ μ' w ∧ Matches j hj g hg μ (fun y => -μ' y) w) := by
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ j hj w n).2 (μ (j w))
  have hbg := homologyAlong.bijective_map ℤ g hg w n
  have hspan : Submodule.span ℤ {(homologyAlong.map ℤ g hg.continuous hg.injective w n).hom α}
      = ⊤ := by
    have hb : Function.Bijective
        (homologyAlong.map ℤ j hj.continuous hj.injective w n).hom :=
      homologyAlong.bijective_map ℤ j hj w n
    have h1 : Submodule.span ℤ {α} = ⊤ := by
      apply Submodule.map_injective_of_injective hb.1
      rw [Submodule.map_span, image_singleton, hα, hgen, Submodule.map_top,
        LinearMap.range_eq_top.2 hb.2]
    refine Eq.trans ?_ ((congrArg (Submodule.map
      (homologyAlong.map ℤ g hg.continuous hg.injective w n).hom) h1).trans
      ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 hbg.2)))
    exact ((Submodule.map_span _ _).trans (congrArg _ image_singleton)).symm
  refine ⟨?_, ?_⟩
  · rcases localOrientation_eq_or_eq_neg (hN (g w)) ν hspan with h | h
    · exact Or.inl ⟨α, hα, h.trans hν.symm⟩
    · exact Or.inr ⟨α, hα, h.trans (congrArg Neg.neg hν.symm)⟩
  · rintro ⟨⟨β, hβ, hβ'⟩, γ, hγ, hγ'⟩
    have e : β = γ := (homologyAlong.bijective_map ℤ j hj w n).1 (hβ.trans hγ.symm)
    subst e
    exact localOrientation_ne_neg (hN (g w)) ν
      ((hν.symm.trans (hβ'.symm.trans hγ')).trans (congrArg Neg.neg hν))

end Export
