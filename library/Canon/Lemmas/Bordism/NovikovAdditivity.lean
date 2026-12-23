/-
Novikov additivity of the signature for gluings of four-dimensional bordisms.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.SeamSignature
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Square

/-!
# Novikov additivity

The signature of a gluing of four-dimensional bordisms is the sum of the signatures of the pieces.
The classes relative to the boundary and to one piece carry the signature of the other piece.  The
two sorts of classes are orthogonal to each other, and a class orthogonal to both is exact on both
pieces and so has square zero.

## Main results

* `Manifold.surjective_map_of_image_interior`: classes of an embedded compact manifold.
* `BordismB.IsGluing.isSignature_add`: the signatures of the pieces add up.
-/

open scoped Manifold ContDiff Topology
open Set Function Module AlgebraicTopology
open BordismPresentation.SignatureLayer

noncomputable section

namespace Manifold

variable {m : ℕ} {U : Type} [TopologicalSpace U] [T2Space U] [CompactSpace U]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) U] [IsManifold (𝓡∂ (m + 1)) ∞ U]
  {X : Type} [TopologicalSpace X] [T2Space X]

/-- A compact manifold embedded in a space, openly off its boundary, has modulo the boundary only
classes that come from the space modulo what lies outside. -/
theorem surjective_map_of_image_interior (R : Type) [CommRing R] (A : Type) [AddCommGroup A]
    [Module R A] (n : ℕ) (f : C(U, X)) (hf : Injective f)
    (hfo : ∀ u, (𝓡∂ (m + 1)).IsInteriorPoint u → range f ∈ 𝓝 (f u)) {S : Set X}
    (hS : f ⁻¹' S ⊆ (𝓡∂ (m + 1)).boundary U)
    (hm : MapsTo f ((𝓡∂ (m + 1)).boundary U) S) :
    Surjective (relativeCohomology.map R A n f hm) := by
  intro c
  obtain ⟨N, hN, hbN, hrep⟩ := exists_isOpen_forall_exists_isVanishingOn (m := m) (M := U) R A n
  obtain ⟨φ, rfl, hφ⟩ := hrep c
  have hK : IsCompact (f '' Nᶜ) := hN.isClosed_compl.isCompact.image f.continuous
  have hpre : f ⁻¹' (f '' Nᶜ)ᶜ = N := by
    rw [preimage_compl, preimage_image_eq _ hf, compl_compl]
  have hUV : interior (range f) ∪ interior (f '' Nᶜ)ᶜ = univ := by
    rw [hK.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ f '' Nᶜ
    · obtain ⟨u, hu, rfl⟩ := hy
      exact Or.inl (mem_interior_iff_mem_nhds.2 (hfo u
        (((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint u).resolve_right fun h => hu (hbN h))))
    · exact Or.inr hy
  have hφN : φ.1 ∈ relativeCocycles R U A (f ⁻¹' (f '' Nᶜ)ᶜ) n :=
    ⟨mem_relativeCochains_iff_forall.2 (by rw [hpre]; exact hφ), φ.2.2⟩
  obtain ⟨d, hd⟩ := (relativeCohomology.bijective_map_excision R A f
    (f.continuous.isClosedEmbedding hf).isEmbedding _ hUV n (mapsTo_preimage f _)).2
    (Submodule.Quotient.mk ⟨φ.1, hφN⟩)
  have hid : MapsTo (ContinuousMap.id X) S (f '' Nᶜ)ᶜ := by
    rintro y hy ⟨u, hu, rfl⟩
    exact hu (hbN (hS hy))
  refine ⟨relativeCohomology.map R A n (ContinuousMap.id X) hid d, ?_⟩
  have hidU : MapsTo (ContinuousMap.id U) ((𝓡∂ (m + 1)).boundary U) (f ⁻¹' (f '' Nᶜ)ᶜ) :=
    fun u hu => hpre.ge (hbN hu)
  have key := congrArg (relativeCohomology.map R A n (ContinuousMap.id U) hidU) hd
  obtain ⟨δ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  exact key

end Manifold

namespace BordismB

/-- The real cohomology of a bordism relative to its boundary has finite dimension in positive
degrees. -/
theorem finiteDimensional_relativeCohomology_boundary {n : ℕ} {A C : ClosedOrientedManifold n}
    (W : BordismB A C) (m : ℕ) : FiniteDimensional ℝ
      (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ (n + 1)).boundary W.carrier) (m + 1)) := by
  obtain ⟨NW, hW⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ (n + 1)) W.carrier
  obtain ⟨NP, hP⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 n) (A.carrier ⊕ C.carrier)
  obtain ⟨G, hfg, hG, hgen⟩ := exists_fg_relativeCycles (m := m) hW
    (hP.of_homeomorph W.boundaryHomeomorph)
  exact finiteDimensional_relativeCohomology_real hfg hG hgen

end BordismB

namespace Manifold

variable {X U : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace U] [T2Space U] [CompactSpace U]
  [ChartedSpace (EuclideanHalfSpace 4) U] [IsManifold (𝓡∂ 4) ∞ U] {oX : Orientation (𝓡∂ 4) X}
  {oU : Orientation (𝓡∂ 4) U} {S : Set X}

/-- The classes relative to the boundary that come from classes relative to a larger set. -/
abbrev outerClasses (hS : (𝓡∂ 4).boundary X ⊆ S) :
    Submodule ℝ (relativeCohomology ℝ X ℝ ((𝓡∂ 4).boundary X) (1 + 1)) :=
  LinearMap.range (relativeCohomology.map ℝ ℝ (1 + 1) (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) ((𝓡∂ 4).boundary X) S from fun _ hx => hS hx))

/-- **The classes relative to the rest of a manifold carry the signature of a piece.** -/
theorem sigPos_sub_sigNeg_outerClasses (hS : (𝓡∂ 4).boundary X ⊆ S) (f : C(U, X))
    (hf : Injective f) (hfo : ∀ u, (𝓡∂ 4).IsInteriorPoint u → range f ∈ 𝓝 (f u))
    (hfS : f ⁻¹' S ⊆ (𝓡∂ 4).boundary U) (hm : MapsTo f ((𝓡∂ 4).boundary U) S)
    [FiniteDimensional ℝ (relativeCohomology ℝ X ℝ ((𝓡∂ 4).boundary X) (1 + 1))]
    [FiniteDimensional ℝ (relativeCohomology ℝ U ℝ ((𝓡∂ 4).boundary U) (1 + 1))]
    {z : singularChain X (1 + 1 + (1 + 1))} {w : singularChain U (1 + 1 + (1 + 1))}
    (hz : IsFundamentalCycle oX z) (hw : IsFundamentalCycle oU w)
    (hzw : z - singularChainPush (1 + 1 + (1 + 1)) f w ∈
      singularChainsIn X S (1 + 1 + (1 + 1))) {s : ℤ} (hs : IsSignature 1 oU s) :
    (sigPos ((cupForm hz.2.1).toQuadraticMap.restrict (outerClasses hS)) : ℤ) -
      sigNeg ((cupForm hz.2.1).toQuadraticMap.restrict (outerClasses hS)) = s := by
  obtain ⟨w', Q, hw', hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  have hid : MapsTo (ContinuousMap.id X) ((𝓡∂ 4).boundary X) S := fun _ hx => hS hx
  let p₁ : relativeCohomology ℝ X ℝ S (1 + 1) →ₗ[ℝ] outerClasses hS :=
    (relativeCohomology.map ℝ ℝ (1 + 1) (ContinuousMap.id X) hid).rangeRestrict
  let p₂ : relativeCohomology ℝ X ℝ S (1 + 1) →ₗ[ℝ]
      relativeCohomology ℝ U ℝ ((𝓡∂ 4).boundary U) (1 + 1) :=
    relativeCohomology.map ℝ ℝ (1 + 1) f hm
  have hp₁ : Surjective p₁ := LinearMap.surjective_rangeRestrict _
  have hp₂ : Surjective p₂ := surjective_map_of_image_interior (m := 3) ℝ ℝ (1 + 1) f hf hfo hfS hm
  let Q' : QuadraticForm ℝ (relativeCohomology ℝ U ℝ ((𝓡∂ 4).boundary U) (1 + 1)) := Q
  have key : ((cupForm hz.2.1).toQuadraticMap.restrict (outerClasses hS)).comp p₁ =
      Q'.comp p₂ := by
    ext x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine Eq.trans ?_ (hQ (relativeCocycleMap ℝ ℝ (1 + 1) f hm φ)).symm
    rw [← hw.linearCombination_eq_of_boundary (m := 3) (R := ℝ) (A := ℝ) hw'
      ⟨_, cochainCup_mem_relativeCocycles (LinearMap.mul ℝ ℝ)
        (relativeCocycleMap ℝ ℝ (1 + 1) f hm φ).2 (relativeCocycleMap ℝ ℝ (1 + 1) f hm φ).2⟩]
    show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (1 + 1) (1 + 1)
        (singularCochainMap ℝ ℝ (1 + 1) (ContinuousMap.id X) φ.1)
        (singularCochainMap ℝ ℝ (1 + 1) (ContinuousMap.id X) φ.1)) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (1 + 1) (1 + 1)
        (singularCochainMap ℝ ℝ (1 + 1) f φ.1) (singularCochainMap ℝ ℝ (1 + 1) f φ.1)) w
    rw [singularCochainMap_id, LinearMap.id_apply, ← singularCochainMap_cochainCup,
      linearCombination_singularCochainMap_eq]
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
    exact linearCombination_eq_zero_of_mem_relativeCochains
      (cochainCup_mem_relativeCocycles (LinearMap.mul ℝ ℝ) φ.2 φ.2).1 hzw
  have e₁ := QuadraticForm.sigPos_eq_of_comp_eq hp₁ hp₂ key
  have e₂ := QuadraticForm.sigNeg_eq_of_comp_eq hp₁ hp₂ key
  rw [e₁, e₂]

/-- **A class orthogonal to those relative to the rest is exact on the piece.** -/
theorem mem_exactClasses_of_orthogonal [CompactSpace X] (hS : (𝓡∂ 4).boundary X ⊆ S) (f : C(U, X))
    (hf : Injective f)
    (hfi : IsOpen (f '' (𝓡∂ 4).interior U)) (hfS : Disjoint (f '' (𝓡∂ 4).interior U) S)
    {z : singularChain X (1 + 1 + (1 + 1))} (hz : IsFundamentalCycle oX z)
    {x : relativeCohomology ℝ X ℝ ((𝓡∂ 4).boundary X) (1 + 1)}
    (hx : ∀ y ∈ outerClasses hS, cupForm hz.2.1 x y = 0) :
    x ∈ exactClasses ((𝓡∂ 4).boundary X) (range f) 1 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g, hg, hg0, -, -, -, hg1⟩ := exists_interiorPush_fixing (I := 𝓡∂ 4) (S := U)
    isClosed_empty (empty_subset _) isCompact_univ
  let e : U ≃ₜ range f := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let G : C(unitInterval × range f, range f) :=
    ⟨fun p => e (g (p.1, e.symm p.2)), e.continuous.comp (hg.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd)))⟩
  refine mem_exactClasses_iff.2 (exists_isVanishingOn_sub_of_forall_cup_eq_zero (q := 1) hz
    (by decide) rfl ⟨f '' (𝓡∂ 4).interior U, hfi⟩ (fun y hy => ?_)
    (mem_singularCocycles_iff.1 φ.2.2) (fun χ hχ => ?_) G (fun y => ?_) fun y => ?_)
  · exact ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint y).resolve_right
      fun h => disjoint_left.1 hfS hy (hS h)
  · obtain ⟨⟨K, hK, hKU, hχK⟩, hχd⟩ := hχ
    have hv : IsVanishingOn (realCochain χ) Kᶜ := fun σ hσ => by simp [realCochain, hχK σ hσ]
    have hS' : realCochain χ ∈ relativeCocycles ℝ X ℝ S (1 + 1) :=
      ⟨mem_relativeCochains_iff_forall.2 (hv.mono fun y hy hyK =>
        disjoint_left.1 hfS (hKU hyK) hy),
        mem_singularCocycles_iff.2 (singularCoboundary_realCochain_eq_zero hχd)⟩
    have h := hx _ ⟨Submodule.Quotient.mk ⟨_, hS'⟩, rfl⟩
    exact h
  · show e (g (0, e.symm y)) = y
    rw [hg0, e.apply_symm_apply]
  · exact ⟨_, hg1 _ (mem_univ _), rfl⟩

end Manifold

namespace BordismB.IsGluing

open Manifold

variable {A B C : ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- The first piece meets the boundary and the second piece in its own boundary. -/
theorem left_mem_outer_iff (h : IsGluing W₁ W₂ W j₁ j₂) (w : W₁.carrier) :
    j₁ w ∈ (𝓡∂ 4).boundary W.carrier ∪ range j₂ ↔ w ∈ (𝓡∂ 4).boundary W₁.carrier := by
  have hb : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0} → w ∈ (𝓡∂ 4).boundary W₁.carrier :=
    fun hw => W₁.boundary_eq.ge (Or.inr hw)
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · refine iff_of_true (Or.inr ?_) (hb hw)
    obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
    exact ⟨_, ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  · refine ⟨?_, fun hw' => Or.inl ((h.left_mem_boundary_iff w).2 ⟨hw', hw⟩)⟩
    rintro (h' | ⟨v, hv⟩)
    · exact ((h.left_mem_boundary_iff w).1 h').1
    · obtain ⟨y, rfl, -⟩ := (h.eq_iff w v).1 hv.symm
      exact (hw ((mem_outSeam_iff W₁ _).2 ⟨y, rfl⟩)).elim

/-- The second piece meets the boundary and the first piece in its own boundary. -/
theorem right_mem_outer_iff (h : IsGluing W₁ W₂ W j₁ j₂) (w : W₂.carrier) :
    j₂ w ∈ (𝓡∂ 4).boundary W.carrier ∪ range j₁ ↔ w ∈ (𝓡∂ 4).boundary W₂.carrier := by
  have hb : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0} → w ∈ (𝓡∂ 4).boundary W₂.carrier :=
    fun hw => W₂.boundary_eq.ge (Or.inl hw)
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · refine iff_of_true (Or.inr ?_) (hb hw)
    obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    exact ⟨_, (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩⟩
  · refine ⟨?_, fun hw' => Or.inl ((h.right_mem_boundary_iff w).2 ⟨hw', hw⟩)⟩
    rintro (h' | ⟨v, hv⟩)
    · exact ((h.right_mem_boundary_iff w).1 h').1
    · obtain ⟨y, -, rfl⟩ := (h.eq_iff v w).1 hv
      exact (hw ((mem_inSeam_iff W₂ _).2 ⟨y, rfl⟩)).elim

/-- **Novikov additivity**: the signature of a gluing is the sum of the signatures of the pieces. -/
theorem isSignature_add (h : IsGluing W₁ W₂ W j₁ j₂) {s t : ℤ}
    (hs : IsSignature 1 W₁.orientation s) (ht : IsSignature 1 W₂.orientation t) :
    IsSignature 1 W.orientation (s + t) := by
  have := W.finiteDimensional_relativeCohomology_boundary 1
  have := W₁.finiteDimensional_relativeCohomology_boundary 1
  have := W₂.finiteDimensional_relativeCohomology_boundary 1
  let f₁ : C(W₁.carrier, W.carrier) := ⟨j₁, h.continuous_left⟩
  let f₂ : C(W₂.carrier, W.carrier) := ⟨j₂, h.continuous_right⟩
  let S₁ : Set W.carrier := (𝓡∂ 4).boundary W.carrier ∪ range f₂
  let S₂ : Set W.carrier := (𝓡∂ 4).boundary W.carrier ∪ range f₁
  have hS₁ : (𝓡∂ 4).boundary W.carrier ⊆ S₁ := subset_union_left
  have hS₂ : (𝓡∂ 4).boundary W.carrier ⊆ S₂ := subset_union_left
  obtain ⟨w₁, w₂, hw₁, hw₂, hz⟩ := FloerAnalysis.exists_isFundamentalCycle_pieces h
  set z := singularChainPush (1 + 1 + (1 + 1)) f₁ w₁ + singularChainPush (1 + 1 + (1 + 1)) f₂ w₂
    with hzdef
  change IsFundamentalCycle W.orientation z at hz
  have ha : singularChainPush (1 + 1 + (1 + 1)) f₁ w₁ ∈ singularChainsIn W.carrier (range f₁) _ :=
    singularChainPush_mem_singularChainsIn_of_forall _ f₁ mem_range_self w₁
  have hb : singularChainPush (1 + 1 + (1 + 1)) f₂ w₂ ∈ singularChainsIn W.carrier (range f₂) _ :=
    singularChainPush_mem_singularChainsIn_of_forall _ f₂ mem_range_self w₂
  have hsymm := cupForm_isSymm hz.2.1 (by decide)
  -- the interiors of the pieces
  have hi₁ : ∀ w, (𝓡∂ 4).IsInteriorPoint w → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f₁ w :=
    fun w hw => h.isLocalDiffeomorphAt_left w fun hw' =>
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw (W₁.boundary_eq.ge (Or.inr hw'))
  have hi₂ : ∀ w, (𝓡∂ 4).IsInteriorPoint w → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f₂ w :=
    fun w hw => h.isLocalDiffeomorphAt_right w fun hw' =>
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw (W₂.boundary_eq.ge (Or.inl hw'))
  have e₁ := sigPos_sub_sigNeg_outerClasses hS₁ f₁ h.injective_left (fun u hu => by
      rw [← (hi₁ u hu).map_nhds_eq']
      exact Filter.range_mem_map) (fun w hw => (h.left_mem_outer_iff w).1 hw)
    (fun w hw => (h.left_mem_outer_iff w).2 hw) hz hw₁ (by
      rw [hzdef, add_sub_cancel_left]
      exact singularChainsIn_mono subset_union_right _ hb) hs
  have e₂ := sigPos_sub_sigNeg_outerClasses hS₂ f₂ h.injective_right (fun u hu => by
      rw [← (hi₂ u hu).map_nhds_eq']
      exact Filter.range_mem_map) (fun w hw => (h.right_mem_outer_iff w).1 hw)
    (fun w hw => (h.right_mem_outer_iff w).2 hw) hz hw₂ (by
      rw [hzdef, add_sub_cancel_right]
      exact singularChainsIn_mono subset_union_right _ ha) ht
  -- the two sorts of classes are orthogonal
  have hK : ∀ x ∈ outerClasses hS₁, ∀ y ∈ outerClasses hS₂, cupForm hz.2.1 x y = 0 := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hφ : IsVanishingOn φ.1 (range f₂) :=
      IsVanishingOn.mono (mem_relativeCochains_iff_forall.1 φ.2.1) subset_union_right
    have hψ : IsVanishingOn ψ.1 (range f₁) :=
      IsVanishingOn.mono (mem_relativeCochains_iff_forall.1 ψ.2.1) subset_union_right
    show Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (1 + 1) (1 + 1)
      (1 + 1 + (1 + 1)) (singularCochainMap ℝ ℝ (1 + 1) (ContinuousMap.id W.carrier) φ.1)
      (singularCochainMap ℝ ℝ (1 + 1) (ContinuousMap.id W.carrier) ψ.1)) z = 0
    rw [singularCochainMap_id, LinearMap.id_apply, LinearMap.id_apply, hzdef, map_add,
      (hψ.cochainCupAux_right (LinearMap.mul ℝ ℝ) (1 + 1) _ φ.1).linearCombination_eq_zero ha,
      (hφ.cochainCupAux_left (LinearMap.mul ℝ ℝ) (1 + 1) _ ψ.1).linearCombination_eq_zero hb,
      add_zero]
  -- a class orthogonal to both has square zero
  have hseam : (𝓡∂ 4).boundary W.carrier ∩ range f₁ ∩ range f₂ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨hy, ⟨w, rfl⟩⟩, ⟨v, hv⟩⟩
    obtain ⟨y, rfl, -⟩ := (h.eq_iff w v).1 hv.symm
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.isInteriorPoint_seam y) hy
  have hperp : (cupForm hz.2.1).toQuadraticMap.restrict
      ((cupForm hz.2.1).orthogonal (outerClasses hS₁ ⊔ outerClasses hS₂)) = 0 := by
    refine QuadraticMap.ext fun x => ?_
    have hx := x.2
    refine cupForm_self_eq_zero_of_extend hz.2.1 hzdef ha hb (fun γ _ => ⟨0, ?_, fun c hc _ => ?_⟩)
      (mem_exactClasses_of_orthogonal hS₁ f₁ h.injective_left ?_ ?_ hz fun y hy =>
        (hsymm.eq _ _).trans (hx y (Submodule.mem_sup_left hy)))
      (mem_exactClasses_of_orthogonal hS₂ f₂ h.injective_right ?_ ?_ hz fun y hy =>
        (hsymm.eq _ _).trans (hx y (Submodule.mem_sup_right hy)))
    · rw [map_zero]
      exact isVanishingOn_zero _ _
    · rw [hseam] at hc
      have hc0 : c = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2
        fun σ hσ => (mem_singularChainsIn_iff c).1 hc σ hσ (stdSimplex.vertex 0))
      rw [hc0, map_zero, map_zero]
    · exact IsLocalDiffeomorphAt.isOpen_image_of_forall
        (ModelWithCorners.isOpen_interior (n := ∞) (by simp)) hi₁
    · rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hw'
      exact disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary hw ((h.left_mem_outer_iff w).1 hw')
    · exact IsLocalDiffeomorphAt.isOpen_image_of_forall
        (ModelWithCorners.isOpen_interior (n := ∞) (by simp)) hi₂
    · rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hw'
      exact disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary hw ((h.right_mem_outer_iff w).1 hw')
  obtain ⟨hpos, hneg⟩ := LinearMap.BilinForm.sigPos_restrict_sup (cupForm hz.2.1) hsymm _ _ hK
  refine isSignature_of_cupForm (m := 1 + 1) rfl hz ?_
  rw [← sigPos_sub_sigNeg_add_orthogonal (cupForm hz.2.1) hsymm
    (outerClasses hS₁ ⊔ outerClasses hS₂), hpos, hneg, hperp, QuadraticForm.sigPos_zero,
    QuadraticForm.sigNeg_zero, ← e₁, ← e₂]
  push_cast
  ring

end BordismB.IsGluing

end
