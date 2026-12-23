/-
The symbols of the prism over the triangulated three-sphere for a scalar twist.
-/
import Canon.CraneYetter.InvariantValue
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.IdBasis
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.Triangulation.PrismSimplex
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# The prism over the boundary of the 4-simplex

For vector spaces with the scalar twist `u` the symbol of a positive 4-simplex is `u⁻¹` and that
of a negative one `u⁻²`.  The prism over the boundary of the 4-simplex has ten of each.

* `CraneYetter.symbol_smulAut_unit`: the two values.
* `CraneYetter.finprod_symbol_spherePrism`: their product over the prism, `u ^ (-30)`.
* `CraneYetter.natCard_spherePrism`: its edges and triangles are counted.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe u

namespace CraneYetter

variable (K : Type u) [Field K] (v : Kˣ)

/-- The trace of a scalar twist is the scalar times the trace without twist. -/
theorem ribbonTrace_smulAut {Z : FGModuleCat.{u} K} (f : Z ⟶ Z) :
    ribbonTrace (smulAut K (FGModuleCat.{u} K) v) f =
      (v : K) • ribbonTrace (Iso.refl (𝟭 (FGModuleCat.{u} K))) f := by
  rw [← Iso.refl_trans (smulAut K (FGModuleCat.{u} K) v), ribbonTrace_trans, smulAut_hom_app,
    Linear.comp_smul, Category.comp_id, ribbonTrace_smul]

/-- All powers of the unit have the dimension `v`. -/
theorem ribbonScalarDim_smulAut_powers :
    ribbonScalarDim K (smulAut K (FGModuleCat.{u} K) v)
        (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)) = v ∧
      ribbonScalarDim K (smulAut K (FGModuleCat.{u} K) v)
        (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)) = v := by
  have h := (ribbonScalarDim_eq_of_iso (k := K) (smulAut K (FGModuleCat.{u} K) v)
    (λ_ (𝟙_ (FGModuleCat.{u} K)))).trans (ribbonScalarDim_smulAut_unit K v)
  exact ⟨h, (ribbonScalarDim_eq_of_iso (k := K) (smulAut K (FGModuleCat.{u} K) v)
    (λ_ (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))).trans h⟩

variable {V : Type*} [LinearOrder V] {L : PreAbstractSimplicialComplex V}

/-- With the identity as basis vector and the twist `v` a positive 4-simplex has the symbol
`v⁻¹` and a negative one `v⁻²`. -/
theorem symbol_smulAut_unit (l : L.OrdTriangle → Unit) (b : L.OrdTetrahedron → Unit)
    (ξ : L.OrdFourSimplex) (positive : Prop) [Decidable positive] :
    IsInvariantValue.symbol K (smulAut K (FGModuleCat.{u} K) v)
        (fun _ : Unit => 𝟙_ (FGModuleCat.{u} K)) (ι := fun _ _ => Unit)
        (fun _ _ => idBasis (bijective_algebraMap_end_unit_tensor_unit K)) l b ξ positive =
      if positive then (v : K)⁻¹ else ((v : K) ^ 2)⁻¹ := by
  classical
  set U := 𝟙_ (FGModuleCat.{u} K)
  set θ := smulAut K (FGModuleCat.{u} K) v
  obtain ⟨h₂, h₃⟩ := ribbonScalarDim_smulAut_powers K v
  have hU := bijective_algebraMap_end_unit_tensor_unit K
  have hne : 𝟙 (U ⊗ U) ≠ 0 := fun h => one_ne_zero (α := K) (hU.1 (by
    rw [map_one, map_zero]; exact h))
  have hdual : ∀ i : Unit, (ᘁ((IsInvariantValue.dualVector K θ (idBasis hU) i)ᘁ) : U ⊗ U ⟶ U ⊗ U)
      = (v : K)⁻¹ • 𝟙 (U ⊗ U) := fun i => by
    rw [leftAdjointMate_rightAdjointMate]
    refine (dite_existsUnique_choose_eq fun g =>
      forall_trace_comp_eq_iff_of_unique fgModuleCat_unit_end θ hU (idBasis hU)
        (by rw [h₂]; exact v.ne_zero) i (dec := fun _ => Classical.propDecidable _) g).trans ?_
    rw [idBasis_apply, TensorCat.endScalar_id K hne, h₂, one_mul]
  have hid : ∀ i : Unit, (idBasis hU i : U ⊗ U ⟶ U ⊗ U) = (1 : K) • 𝟙 (U ⊗ U) := fun i => by
    rw [idBasis_apply, one_smul]
  have hv := v.ne_zero
  unfold IsInvariantValue.symbol
  split_ifs with h
  · simp only [hid]
    refine (congrArg (endScalar K) (network_smul_id_of_obj θ U (h₃ := hdual _) (h₁ := hdual _)
      (a₄ := (1 : K)) (a₂ := (1 : K)) (a₀ := (1 : K)))).trans ?_
    rw [endScalar_smul fgModuleCat_unit_end]
    change _ * ribbonScalarDim K θ (U ⊗ U ⊗ U) = _
    rw [h₃]
    field_simp
  · simp only [hid]
    have hθ : IsRibbon (Iso.refl (𝟭 (FGModuleCat.{u} K))) := isRibbon_refl_of_symmetric
    have key := networkMirror_smul_id_of_obj hθ U (h₀ := hdual (b ξ.face0))
      (h₂ := hdual (b ξ.face2)) (h₄ := hdual (b ξ.face4)) (a₁ := (1 : K)) (a₃ := (1 : K))
    have hlin : fifteenJ.networkMirror θ ((1 : K) • 𝟙 (U ⊗ U)) ((1 : K) • 𝟙 (U ⊗ U))
        ((IsInvariantValue.dualVector K θ (idBasis hU) (b ξ.face0))ᘁ)
        ((IsInvariantValue.dualVector K θ (idBasis hU) (b ξ.face2))ᘁ)
        ((IsInvariantValue.dualVector K θ (idBasis hU) (b ξ.face4))ᘁ) =
      (v : K) • fifteenJ.networkMirror (Iso.refl (𝟭 (FGModuleCat.{u} K)))
        ((1 : K) • 𝟙 (U ⊗ U)) ((1 : K) • 𝟙 (U ⊗ U))
        ((IsInvariantValue.dualVector K θ (idBasis hU) (b ξ.face0))ᘁ)
        ((IsInvariantValue.dualVector K θ (idBasis hU) (b ξ.face2))ᘁ)
        ((IsInvariantValue.dualVector K θ (idBasis hU) (b ξ.face4))ᘁ) :=
      ribbonTrace_smulAut K v _
    refine (congrArg (endScalar K) (hlin.trans (congrArg ((v : K) • ·) key))).trans ?_
    rw [endScalar_smul fgModuleCat_unit_end, endScalar_smul fgModuleCat_unit_end]
    have h1 : ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) (U ⊗ U ⊗ U) = 1 := by
      rw [ribbonScalarDim_eq_of_iso (k := K) _ (λ_ (U ⊗ U)),
        ribbonScalarDim_eq_of_iso (k := K) _ (λ_ U)]
      exact isTwist_refl_of_symmetric.ribbonScalarDim_unit K (fgModuleCat_id_tensorUnit_ne_zero K)
    change _ * (_ * ribbonScalarDim K (Iso.refl (𝟭 (FGModuleCat.{u} K))) (U ⊗ U ⊗ U)) = _
    rw [h1]
    field_simp

end CraneYetter

namespace CraneYetter

open TriangulationB

variable (K : Type u) [Field K] (v : Kˣ)

/-- The product of the symbols over the prism over the boundary of the 4-simplex. -/
theorem finprod_symbol_spherePrism
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3))
    (l : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
      → Unit)
    (b : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
      → Unit) :
    ∏ᶠ ξ : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      IsInvariantValue.symbol K (smulAut K (FGModuleCat.{u} K) v)
        (fun _ : Unit => 𝟙_ (FGModuleCat.{u} K)) (ι := fun _ _ => Unit)
        (fun _ _ => idBasis (bijective_algebraMap_end_unit_tensor_unit K)) l b ξ
        (∃ t : (simplexBoundaryB 3).prism.toTriangulationB.Simplex 4,
          (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1) = ((v : K) ^ 30)⁻¹ := by
  classical
  let T := simplexBoundaryB 3
  let e : T.Simplex 3 × Fin 4 ≃ T.prism.toTriangulationB.Simplex 4 :=
    Equiv.ofBijective (fun p => T.prismSimplex p.1 p.2) ⟨prismSimplex_injective, fun Δ => by
      obtain ⟨s, j, h⟩ := exists_eq_prismSimplex (simplexBoundaryB.card_le 3) Δ
      exact ⟨(s, j), h.symm⟩⟩
  let f : Fin 5 × Fin 4 ≃
      T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    (((simplexBoundaryB.facetEquiv 3).prodCongr (Equiv.refl _)).trans e).trans ordFourSimplexEquiv
  rw [← finprod_comp_equiv f, finprod_eq_prod_of_fintype]
  have hpos : ∀ p : Fin 5 × Fin 4, (∃ t : T.prism.toTriangulationB.Simplex 4,
      (∀ i, t.vertex i = (f p).toFun i) ∧ ε.sign t = 1) ↔
        ((-1 : ℤˣ) ^ ((p.2 : ℕ) + p.1) = 1) := by
    rintro ⟨a, j⟩
    rw [← simplexBoundaryB.sign_prismSimplex_facet ε a j]
    have hf : ∀ i, (T.prismSimplex (simplexBoundaryB.facet a) j).vertex i = (f (a, j)).toFun i :=
      fun i => (toFun_ordFourSimplexEquiv _ i).symm
    refine ⟨?_, fun h => ⟨_, hf, h⟩⟩
    rintro ⟨t, ht, h⟩
    have hext : t = T.prismSimplex (simplexBoundaryB.facet a) j := by
      refine Subtype.ext ?_
      rw [← image_vertex t, ← image_vertex (T.prismSimplex (simplexBoundaryB.facet a) j)]
      exact Finset.image_congr fun i _ => (ht i).trans (hf i).symm
    exact hext ▸ h
  rw [Finset.prod_congr rfl fun p _ => (symbol_smulAut_unit K v l b (f p) _).trans
    (show _ = (v : K)⁻¹ ^ (if (-1 : ℤˣ) ^ ((p.2 : ℕ) + p.1) = 1 then 1 else 2) by
      split_ifs with h h' h'
      · simp
      · exact absurd ((hpos p).1 h) h'
      · exact absurd ((hpos p).2 h') h
      · simp), Finset.prod_pow_eq_pow_sum, ← inv_pow]
  congr 1

/-- The edges and triangles of the boundary of the 4-simplex and of the prism over it. -/
theorem natCard_spherePrism :
    Nat.card (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdEdge = 10 ∧
      Nat.card (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle = 10 ∧
      Nat.card
        (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge
          = 35 ∧
      Nat.card
        (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
          = 60 := by
  have hsmall : ∀ s : Finset (Fin 5), s.card ≤ 3 → s.Nonempty →
      s ∈ (simplexBoundaryB 3).faces := fun s hs hne =>
    ⟨hne, fun h => absurd hs (by rw [h]; decide)⟩
  have hprism : ∀ s : Finset (Fin (5 + 5)), s.card ≤ 3 → s.Nonempty →
      (s ∈ (simplexBoundaryB 3).prism.toTriangulationB.faces ↔
        ∀ a b : Fin 5, Fin.natAdd 5 a ∈ s → Fin.castAdd 5 b ∈ s → b ≤ a) := fun s hs hne =>
    ((simplexBoundaryB 3).mem_prism_faces_iff).trans (and_iff_right (hsmall _ (Finset.card_image_le.trans hs)
      (hne.image _)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · let e : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin 5 × Fin 5 // p.1 < p.2} :=
      { toFun := fun e => ⟨e.1, e.2.1⟩
        invFun := fun p => ⟨p.1, p.2, hsmall _ (Finset.card_le_two.trans (by norm_num))
          (Finset.insert_nonempty _ _)⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide +kernel
  · let e : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle ≃
        {p : Fin 5 × Fin 5 × Fin 5 // p.1 < p.2.1 ∧ p.2.1 < p.2.2} :=
      { toFun := fun e => ⟨e.1, e.2.1, e.2.2.1⟩
        invFun := fun p => ⟨p.1, p.2.1, p.2.2, hsmall _ Finset.card_le_three
          (Finset.insert_nonempty _ _)⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide +kernel
  · let e : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin (5 + 5) × Fin (5 + 5) // p.1 < p.2 ∧ ∀ a b : Fin 5,
          Fin.natAdd 5 a ∈ ({p.1, p.2} : Finset _) → Fin.castAdd 5 b ∈ ({p.1, p.2} : Finset _) →
            b ≤ a} :=
      { toFun := fun e => ⟨e.1, e.2.1, (hprism _ (Finset.card_le_two.trans (by norm_num))
          (Finset.insert_nonempty _ _)).1 e.2.2⟩
        invFun := fun p => ⟨p.1, p.2.1, (hprism _ (Finset.card_le_two.trans (by norm_num))
          (Finset.insert_nonempty _ _)).2 p.2.2⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide +kernel
  · let e : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle ≃
        {p : Fin (5 + 5) × Fin (5 + 5) × Fin (5 + 5) // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
          ∀ a b : Fin 5, Fin.natAdd 5 a ∈ ({p.1, p.2.1, p.2.2} : Finset _) →
            Fin.castAdd 5 b ∈ ({p.1, p.2.1, p.2.2} : Finset _) → b ≤ a} :=
      { toFun := fun e => ⟨e.1, e.2.1, e.2.2.1, (hprism _ Finset.card_le_three
          (Finset.insert_nonempty _ _)).1 e.2.2.2⟩
        invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, (hprism _ Finset.card_le_three
          (Finset.insert_nonempty _ _)).2 p.2.2.2⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide +kernel

end CraneYetter
