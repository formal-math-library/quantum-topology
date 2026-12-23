/-
The real first cohomology of a closed oriented surface and its rational classes.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.RealCochain
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite

/-!
# Real and rational classes of a surface

The real cochain of a rational cocycle gives a semilinear map from rational to real cohomology.
On a compact manifold its image spans in positive degrees, and on a closed oriented surface it
carries the rational intersection form to the real one.  So Poincaré duality over `ℚ` makes the
real intersection form of a surface nondegenerate, and the real and the rational first cohomology
have the same dimension.

## Main results

* `AlgebraicTopology.span_range_realClassMap`.
* `BordismB.ClosedOrientedManifold.IsCupPairing.apply_realClassMap`.
* `BordismB.ClosedOrientedManifold.IsCupPairing.nondegenerate`.
* `BordismB.ClosedOrientedManifold.finrank_real_eq_finrank_rat`.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace AlgebraicTopology

section RealClass

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}

/-- The real cochain of a rational cocycle is a cocycle. -/
theorem realCochain_mem_singularCocycles {φ : singularCochain X ℚ q}
    (hφ : φ ∈ singularCocyclesB ℚ X ℚ q) : realCochain φ ∈ singularCocyclesB ℝ X ℝ q := by
  rw [singularCocyclesB, LinearMap.mem_ker] at hφ ⊢
  rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, hφ]
  funext τ
  simp

/-- The real cocycle of a rational cocycle, as a semilinear map. -/
def realCocycleMap (X : Type) [TopologicalSpace X] (q : ℕ) :
    singularCocyclesB ℚ X ℚ q →ₛₗ[Rat.castHom ℝ] singularCocyclesB ℝ X ℝ q where
  toFun φ := ⟨realCochain φ.1, realCochain_mem_singularCocycles φ.2⟩
  map_add' φ ψ := Subtype.ext (realCochain_add φ.1 ψ.1)
  map_smul' r φ := Subtype.ext (realCochain_smul r φ.1)

/-- The real cocycle of a rational coboundary is a coboundary. -/
theorem submoduleOf_le_comap_realCocycleMap (X : Type) [TopologicalSpace X] (q : ℕ) :
    (singularCoboundariesB ℚ X ℚ q).submoduleOf (singularCocyclesB ℚ X ℚ q) ≤
      ((singularCoboundariesB ℝ X ℝ q).submoduleOf (singularCocyclesB ℝ X ℝ q)).comap
        (realCocycleMap X q) := by
  rintro ⟨φ, hφ⟩ hb
  show realCochain φ ∈ singularCoboundariesB ℝ X ℝ q
  cases q with
  | zero =>
    have h0 : φ = 0 := (Submodule.mem_bot ℚ).1 hb
    exact (Submodule.mem_bot ℝ).2 (funext fun σ => by simp [realCochain, h0])
  | succ i =>
    obtain ⟨η, rfl⟩ : φ ∈ LinearMap.range (singularCoboundary ℚ X ℚ i) := hb
    exact ⟨realCochain η, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ _ η⟩

/-- The real class of a rational class, as a semilinear map. -/
def realClassMap (X : Type) [TopologicalSpace X] (q : ℕ) :
    singularCohomologyB ℚ X ℚ q →ₛₗ[Rat.castHom ℝ] singularCohomologyB ℝ X ℝ q :=
  Submodule.mapQ _ _ (realCocycleMap X q) (submoduleOf_le_comap_realCocycleMap X q)

/-- The real class of the class of a cocycle. -/
theorem realClassMap_cocycleClass {φ : singularCochain X ℚ q}
    (hφ : φ ∈ singularCocyclesB ℚ X ℚ q) :
    realClassMap X q (cocycleClass hφ) =
      Submodule.Quotient.mk ⟨realCochain φ, realCochain_mem_singularCocycles hφ⟩ :=
  rfl

/-- Taking real classes commutes with pulling back. -/
theorem map_realClassMap (f : C(X, Y)) (x : singularCohomologyB ℚ Y ℚ q) :
    singularCohomologyB.map ℝ ℝ q f (realClassMap Y q x) =
      realClassMap X q (singularCohomologyB.map ℚ ℚ q f x) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  rfl

/-- On a compact manifold the real classes of the rational classes of a positive degree span. -/
theorem span_range_realClassMap {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [T2Space X]
    [CompactSpace X] (m : ℕ) :
    Submodule.span ℝ (range (realClassMap X (m + 1))) = ⊤ := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I X
  obtain ⟨G, hfg, hGc, hgen⟩ := hN.exists_fg_cycles (m + 1)
  have hgen' : relativeCycles X (∅ : Set X) (m + 1) ≤
      G ⊔ singularChainsIn X (∅ : Set X) (m + 1) ⊔
        LinearMap.range (singularChainBoundary X (m + 1 + 1)) := by
    intro z hz
    have hz0 : singularChainBoundary X (m + 1) z = 0 :=
      eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz hz
    exact (sup_le_sup_right le_sup_left _ :
      G ⊔ LinearMap.range (singularChainBoundary X (m + 1 + 1)) ≤ _) (hgen (LinearMap.mem_ker.2 hz0))
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hφ' : φ ∈ relativeCocycles ℝ X ℝ (∅ : Set X) (m + 1) :=
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, hφ⟩
  obtain ⟨k, r, ψ, hψ, hb⟩ := exists_sum_rat_sub_mem_relativeCoboundaries hfg hgen' hφ'
  have hψ' : ∀ i, ψ i ∈ singularCocyclesB ℚ X ℚ (m + 1) := fun i => LinearMap.mem_ker.2 (hψ i).2
  have he : (Submodule.Quotient.mk ⟨φ, hφ⟩ : singularCohomologyB ℝ X ℝ (m + 1)) =
      ∑ i, r i • realClassMap X (m + 1) (cocycleClass (hψ' i)) := by
    refine Eq.trans ?_ (show Submodule.Quotient.mk
      (∑ i, r i • realCocycleMap X (m + 1) ⟨ψ i, hψ' i⟩) = _ from
        map_sum (Submodule.mkQ _) _ _)
    refine (Submodule.Quotient.eq _).2 ?_
    obtain ⟨χ, -, hχ⟩ := hb
    refine ⟨χ, hχ.trans ?_⟩
    simp only [Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end RealClass

end AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

open AlgebraicTopology

/-- A closed oriented surface is oriented on chains by the chains which represent its
orientation. -/
theorem isOrientation_surface (S : ClosedOrientedManifold 2) :
    IsOrientation fun (z : singularChain S.carrier 2) x =>
      Manifold.IsLocalCycleAt S.orientation z x :=
  have : IsManifold (𝓡 2) 1 S.carrier := IsManifold.of_le (n := ∞) (by simp)
  Manifold.isOrientation_isLocalCycleAt S.orientation finrank_euclideanSpace_fin two_ne_zero
    fun _ => BoundarylessManifold.isInteriorPoint

variable {S : ClosedOrientedManifold 2}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}

/-- The real intersection form of a surface extends the rational one. -/
theorem IsCupPairing.apply_realClassMap (h : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (x y : singularCohomologyB ℚ S.carrier ℚ 1) :
    β (realClassMap S.carrier 1 x) (realClassMap S.carrier 1 y) =
      (Oriented.selfPairing S.isOrientation_surface (k := 1) rfl x y : ℝ) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  obtain ⟨z, hz, hβ⟩ := h
  have hzd : singularChainBoundary S.carrier (1 + 1) z = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint (by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact disjoint_bot_left) hz.2.1 hz.2.1
  have hzO : IsOrientedFundamentalChain
      (fun (z : singularChain S.carrier 2) x => Manifold.IsLocalCycleAt S.orientation z x)
      (univ : Set S.carrier) z :=
    ⟨by rw [hzd]; exact Submodule.zero_mem _, fun x _ =>
      hz.2.2 x BoundarylessManifold.isInteriorPoint⟩
  have hv : IsVanishingOn ψ (univ : Set S.carrier)ᶜ := by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  rw [Oriented.selfPairing_mk_eq _ _ hφ hψ isCompact_univ hv hzO, realClassMap_cocycleClass,
    realClassMap_cocycleClass, hβ, cochainCup_realCochain, realCochain,
    linearCombination_comp_addMonoidHom, cochainCup_eq_cochainCupAux]
  rfl

variable (S)

/-- The rational first cohomology of a surface has finite dimension. -/
theorem finiteDimensional_rat : FiniteDimensional ℚ (singularCohomologyB ℚ S.carrier ℚ 1) :=
  Oriented.finiteDimensional_middle S.isOrientation_surface two_ne_zero rfl

variable {S}

/-- The real classes of rational classes which are independent over `ℚ` are independent over
`ℝ`. -/
theorem IsCupPairing.linearIndependent_realClassMap (h : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {ι : Type*} {v : ι → singularCohomologyB ℚ S.carrier ℚ 1} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ fun i => realClassMap S.carrier 1 (v i) := by
  have := S.finiteDimensional_rat
  set B := Oriented.selfPairing S.isOrientation_surface (k := 1) rfl
  refine linearIndependent_iff'.2 fun s g hg i hi => ?_
  -- a dual vector for the `i`-th member of the family
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := Submodule.span ℚ (range v))
    ((Finsupp.lapply i).comp hv.repr)
  obtain ⟨w, hw⟩ := (Oriented.bijective_selfPairing S.isOrientation_surface two_ne_zero rfl).2 L
  have hLv : ∀ j, L (v j) = Finsupp.single j (1 : ℚ) i := fun j => by
    refine (LinearMap.congr_fun hL ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩).trans ?_
    rw [LinearMap.comp_apply, hv.repr_eq_single j _ rfl]
    rfl
  classical
  have h0 := congrArg (β (realClassMap S.carrier 1 w)) hg
  simp only [map_sum, map_smul, map_zero, h.apply_realClassMap, smul_eq_mul] at h0
  rw [Finset.sum_eq_single i] at h0
  · rw [show Oriented.selfPairing S.isOrientation_surface (k := 1) rfl w (v i) = 1 by
      rw [hw, hLv, Finsupp.single_eq_same]] at h0
    simpa using h0
  · intro j _ hj
    rw [show Oriented.selfPairing S.isOrientation_surface (k := 1) rfl w (v j) = 0 by
      rw [hw, hLv, Finsupp.single_eq_of_ne' hj]]
    simp
  · exact fun h' => absurd hi h'

/-- **Poincaré duality over `ℝ` for surfaces.**  The intersection form is nondegenerate. -/
theorem IsCupPairing.nondegenerate (h : S.IsCupPairing (p := 1) (q := 1) ℝ β) :
    β.Nondegenerate := by
  have := S.finiteDimensional_rat
  let b := Module.finBasis ℚ (singularCohomologyB ℚ S.carrier ℚ 1)
  have hspan : Submodule.span ℝ (range fun i => realClassMap S.carrier 1 (b i)) = ⊤ := by
    rw [← top_le_iff, ← span_range_realClassMap (𝓡 2) 0, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B : Basis (Fin (finrank ℚ (singularCohomologyB ℚ S.carrier ℚ 1))) ℝ
      (singularCohomologyB ℝ S.carrier ℝ 1) :=
    Basis.mk (h.linearIndependent_realClassMap b.linearIndependent) hspan.ge
  refine LinearMap.BilinForm.nondegenerate_of_det_ne_zero β B ?_
  have hM : LinearMap.BilinForm.toMatrix B β =
      (LinearMap.BilinForm.toMatrix b
        (Oriented.selfPairing S.isOrientation_surface (k := 1) rfl)).map (Rat.castHom ℝ) := by
    ext i j
    simp [B, LinearMap.BilinForm.toMatrix_apply, h.apply_realClassMap]
  rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine (map_ne_zero _).2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 ?_)
  have hsep : LinearMap.SeparatingLeft (Oriented.selfPairing S.isOrientation_surface (k := 1) rfl) :=
    fun x hx => Oriented.eq_zero_of_selfPairing S.isOrientation_surface two_ne_zero rfl hx
  exact (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).2
    (LinearMap.separatingLeft_iff_ker_eq_bot.1 hsep)

/-- The real and the rational first cohomology of a surface have the same dimension. -/
theorem IsCupPairing.finrank_real_eq_finrank_rat (h : S.IsCupPairing (p := 1) (q := 1) ℝ β) :
    finrank ℝ (singularCohomologyB ℝ S.carrier ℝ 1) =
      finrank ℚ (singularCohomologyB ℚ S.carrier ℚ 1) := by
  have := S.finiteDimensional_rat
  let b := Module.finBasis ℚ (singularCohomologyB ℚ S.carrier ℚ 1)
  have hspan : ⊤ ≤ Submodule.span ℝ (range fun i => realClassMap S.carrier 1 (b i)) := by
    rw [← span_range_realClassMap (X := S.carrier) (𝓡 2) 0, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [finrank_eq_card_basis
    (Basis.mk (h.linearIndependent_realClassMap b.linearIndependent) hspan), Fintype.card_fin]

/-- The real classes of a surface which extend along a map have at least the dimension of the
rational classes which do. -/
theorem IsCupPairing.finrank_range_map_rat_le (h : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {X : Type} [TopologicalSpace X] (f : C(S.carrier, X)) :
    finrank ℚ (LinearMap.range (singularCohomologyB.map ℚ ℚ 1 f)) ≤
      finrank ℝ (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 f)) := by
  have := S.finiteDimensional_rat
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  set R := LinearMap.range (singularCohomologyB.map ℚ ℚ 1 f) with hR
  let b := Module.finBasis ℚ R
  have hb : LinearIndependent ℚ fun i => (b i : singularCohomologyB ℚ S.carrier ℚ 1) :=
    b.linearIndependent.map' R.subtype (Submodule.ker_subtype R)
  have hmem : ∀ i, realClassMap S.carrier 1 (b i : singularCohomologyB ℚ S.carrier ℚ 1) ∈
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1 f) := fun i => by
    obtain ⟨c, hc⟩ := (b i).2
    exact ⟨realClassMap X 1 c, (map_realClassMap f c).trans (congrArg _ hc)⟩
  have h' : LinearIndependent ℝ fun i =>
      (⟨_, hmem i⟩ : LinearMap.range (singularCohomologyB.map ℝ ℝ 1 f)) :=
    LinearIndependent.of_comp (Submodule.subtype _) (h.linearIndependent_realClassMap hb)
  simpa [Fintype.card_fin] using h'.fintype_card_le_finrank

end BordismB.ClosedOrientedManifold
