/-
Scaled bases in the state sum of a triangulated cylinder.
-/
import Canon.CraneYetter.InvariantValue
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.IdBasis
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# Scaled bases on a triangulated cylinder

When the basis vector at a tetrahedron `τ` is `r τ` times the identity, the symbol of a positive
4-simplex is `r(∂₄) r(∂₂) r(∂₀) / (r(∂₃) r(∂₁))` and that of a negative one its inverse. Over an
oriented cylinder these factors cancel at the inner tetrahedra, and the two ends remain.

* `CraneYetter.scaledIdBasis`, `CraneYetter.markedWeight`: the bases.
* `CraneYetter.faceRatio`: the factor of a 4-simplex.
* `CraneYetter.symbol_scaledIdBasis`: the symbols.
* `CraneYetter.finprod_faceRatio_cylinder`: the product over a cylinder.
* `CraneYetter.finprod_zpow_sign_sphere`: the signs of the oriented boundary of the 4-simplex
  add up to `1`.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u

namespace CraneYetter

/-- The basis `c • 𝟙` of scalar endomorphisms, for a unit `c`. -/
noncomputable def scaledIdBasis {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {Y : C} (hY : Function.Bijective (algebraMap k (End Y)))
    (c : kˣ) : Module.Basis Unit k (Y ⟶ Y) :=
  (idBasis hY).unitsSMul fun _ => c

/-- The vector of the scaled basis. -/
theorem scaledIdBasis_apply {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {Y : C} (hY : Function.Bijective (algebraMap k (End Y)))
    (c : kˣ) (i : Unit) : scaledIdBasis hY c i = (c : k) • 𝟙 Y := by
  rw [scaledIdBasis, Module.Basis.unitsSMul_apply, idBasis_apply]
  rfl

/-- The weight `a` when the four labels are all `1`, and `1` otherwise. -/
def markedWeight {G : Type*} [One G] (a : G) (p q r s : Fin 2) : G :=
  if p = 1 ∧ q = 1 ∧ r = 1 ∧ s = 1 then a else 1

/-- The factor of a 4-simplex in the values of a function on the tetrahedra: the even faces
over the odd ones. -/
def faceRatio {V : Type*} [LinearOrder V] {L : PreAbstractSimplicialComplex V} {A : Type*}
    [CommGroup A] (r : L.OrdTetrahedron → A) (ξ : L.OrdFourSimplex) : A :=
  r ξ.face4 * r ξ.face2 * r ξ.face0 * (r ξ.face3)⁻¹ * (r ξ.face1)⁻¹

section Symbol

variable (K : Type u) [Field K] {V : Type*} [LinearOrder V] {L : PreAbstractSimplicialComplex V}
  {I : Type*}

/-- For vector spaces with the trivial twist and the basis vectors `r τ • 𝟙` the symbol is the
factor of the 4-simplex or its inverse. -/
theorem symbol_scaledIdBasis (l : L.OrdTriangle → I) (b : L.OrdTetrahedron → Unit)
    (r : (L.OrdTriangle → I) → L.OrdTetrahedron → Kˣ)
    (ξ : L.OrdFourSimplex) (positive : Prop) [Decidable positive] :
    IsInvariantValue.symbol K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
        (fun _ : I => 𝟙_ (FGModuleCat.{u} K)) (ι := fun _ _ => Unit)
        (fun l τ => scaledIdBasis (bijective_algebraMap_end_unit_tensor_unit K) (r l τ))
        l b ξ positive =
      ((if positive then faceRatio (r l) ξ else (faceRatio (r l) ξ)⁻¹ : Kˣ) : K) := by
  classical
  set U := 𝟙_ (FGModuleCat.{u} K)
  set θ := Iso.refl (𝟭 (FGModuleCat.{u} K))
  have hθ : IsRibbon θ := isRibbon_refl_of_symmetric
  have h₂ : ribbonScalarDim K θ (U ⊗ U) = 1 := by
    rw [ribbonScalarDim_eq_of_iso (k := K) _ (λ_ U)]
    exact isTwist_refl_of_symmetric.ribbonScalarDim_unit K (fgModuleCat_id_tensorUnit_ne_zero K)
  have h₃ : ribbonScalarDim K θ (U ⊗ U ⊗ U) = 1 := by
    rw [ribbonScalarDim_eq_of_iso (k := K) _ (λ_ (U ⊗ U)), h₂]
  have hU := bijective_algebraMap_end_unit_tensor_unit K
  have hne : 𝟙 (U ⊗ U) ≠ 0 := fun h => one_ne_zero (α := K) (hU.1 (by
    rw [map_one, map_zero]; exact h))
  have hid : ∀ τ (i : Unit), (scaledIdBasis hU (r l τ) i : U ⊗ U ⟶ U ⊗ U) =
      (r l τ : K) • 𝟙 (U ⊗ U) := fun τ i => scaledIdBasis_apply hU _ i
  have hdual : ∀ τ (i : Unit),
      (ᘁ((IsInvariantValue.dualVector K θ (scaledIdBasis hU (r l τ)) i)ᘁ) : U ⊗ U ⟶ U ⊗ U) =
        (r l τ : K)⁻¹ • 𝟙 (U ⊗ U) := fun τ i => by
    rw [leftAdjointMate_rightAdjointMate]
    refine (dite_existsUnique_choose_eq fun g =>
      forall_trace_comp_eq_iff_of_unique fgModuleCat_unit_end θ hU (scaledIdBasis hU (r l τ))
        (by rw [h₂]; exact one_ne_zero) i (dec := fun _ => Classical.propDecidable _) g).trans ?_
    rw [scaledIdBasis_apply, endScalar_smul_id K hne, h₂, mul_one]
  unfold IsInvariantValue.symbol
  split_ifs with h
  · simp only [hid]
    refine (congrArg (endScalar K) (network_smul_id_of_obj θ U _ _ _ _ _ _ _
      (hdual ξ.face3 (b ξ.face3)) (hdual ξ.face1 (b ξ.face1)))).trans ?_
    rw [endScalar_smul fgModuleCat_unit_end]
    change _ * ribbonScalarDim K θ (U ⊗ U ⊗ U) = _
    rw [h₃, mul_one, faceRatio]
    push_cast
    rfl
  · simp only [hid]
    refine (congrArg (endScalar K) (networkMirror_smul_id_of_obj hθ U _ _ _ _ _ _ _ _
      (hdual ξ.face0 (b ξ.face0)) (hdual ξ.face2 (b ξ.face2))
      (hdual ξ.face4 (b ξ.face4)))).trans ?_
    rw [endScalar_smul fgModuleCat_unit_end]
    change _ * ribbonScalarDim K θ (U ⊗ U ⊗ U) = _
    rw [h₃, mul_one, faceRatio]
    push_cast
    field_simp

end Symbol

section Cylinder

open TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (Z : T.Cylinder)
  {o : T.Orientation 3} (ε : Z.Orientation o) {A : Type*} [CommGroup A]
  (r : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → A)

open Classical in
/-- The product of the factors over a cylinder, those of negative 4-simplices inverted: the
values at the top end to the signs of `o`, over those at the bottom end. -/
theorem finprod_faceRatio_cylinder :
    ∏ᶠ ξ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      (if ∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1
        then faceRatio r ξ else (faceRatio r ξ)⁻¹) =
    ∏ᶠ s : T.Simplex 3, (r (ordTetrahedronEquiv (s.map Z.top Z.top_mem)) *
      (r (ordTetrahedronEquiv (s.map Z.bottom Z.bottom_mem)))⁻¹) ^ ((o.sign s : ℤˣ) : ℤ) := by
  rw [← finprod_comp_equiv ordFourSimplexEquiv, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype]
  have hpos : ∀ s : Z.toTriangulationB.Simplex 4,
      (∃ t : Z.toTriangulationB.Simplex 4,
        (∀ i, t.vertex i = (ordFourSimplexEquiv s).toFun i) ∧ ε.sign t = 1) ↔ ε.sign s = 1 := by
    refine fun s => ⟨?_, fun h => ⟨s, fun i => (toFun_ordFourSimplexEquiv s i).symm, h⟩⟩
    rintro ⟨t, ht, h⟩
    have : t = s := simplex_eq_of_vertex_eq fun i => by rw [ht, toFun_ordFourSimplexEquiv]
    exact this ▸ h
  have hterm : ∀ s : Z.toTriangulationB.Simplex 4,
      (if ∃ t : Z.toTriangulationB.Simplex 4,
          (∀ i, t.vertex i = (ordFourSimplexEquiv s).toFun i) ∧ ε.sign t = 1
        then faceRatio r (ordFourSimplexEquiv s)
        else (faceRatio r (ordFourSimplexEquiv s))⁻¹) =
        ∏ i : Fin 5, ∏ t : Z.toTriangulationB.Simplex 3,
          r (ordTetrahedronEquiv t) ^
            (if s.1.erase (s.vertex i) = t.1 then
              (-1 : ℤ) ^ (i : ℕ) * ((ε.sign s : ℤˣ) : ℤ) else 0) := by
    intro s
    obtain ⟨h0, h1, h2, h3, h4⟩ := face_ordFourSimplexEquiv s
    have hface : ∀ i : Fin 5, ∏ t : Z.toTriangulationB.Simplex 3,
        r (ordTetrahedronEquiv t) ^
          (if s.1.erase (s.vertex i) = t.1 then
            (-1 : ℤ) ^ (i : ℕ) * ((ε.sign s : ℤˣ) : ℤ) else 0) =
        r (ordTetrahedronEquiv (s.face i)) ^ ((-1 : ℤ) ^ (i : ℕ) * ((ε.sign s : ℤˣ) : ℤ)) := by
      intro i
      rw [Finset.prod_eq_single (s.face i) (fun t _ ht => by
        rw [if_neg fun h => ht (Subtype.ext h.symm), zpow_zero]) (by simp)]
      exact congrArg (r (ordTetrahedronEquiv (s.face i)) ^ ·) (if_pos rfl)
    simp only [hface]
    rw [faceRatio, h0, h1, h2, h3, h4, Fin.prod_univ_five]
    rcases Int.units_eq_one_or (ε.sign s) with h | h
    · rw [if_pos ((hpos s).2 h), h]
      norm_num
      ac_rfl
    · rw [if_neg (fun h' => by rw [(hpos s).1 h'] at h; exact absurd h (by decide)), h]
      norm_num
      ac_rfl
  simp_rw [hterm]
  rw [Finset.prod_congr rfl fun s _ => Finset.prod_comm, Finset.prod_comm]
  have hb : ∀ t : Z.toTriangulationB.Simplex 3,
      ∏ s : Z.toTriangulationB.Simplex 4, ∏ i : Fin 5,
        r (ordTetrahedronEquiv t) ^
          (if s.1.erase (s.vertex i) = t.1 then
            (-1 : ℤ) ^ (i : ℕ) * ((ε.sign s : ℤˣ) : ℤ) else 0) =
      ∏ s : T.Simplex 3, r (ordTetrahedronEquiv t) ^
        ((if s.1.map Z.top.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0) -
          (if s.1.map Z.bottom.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0)) := by
    intro t
    have h := ε.boundary_eq t.1 t.2.1
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
    simp only [prod_zpow_eq_zpow_sum]
    rw [h]
  rw [Finset.prod_congr rfl fun t _ => hb t, Finset.prod_comm]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_zpow, inv_zpow]
  congr 1
  · rw [Finset.prod_eq_single (s.map Z.top Z.top_mem) (fun t _ ht => by
      rw [if_neg fun h => ht (Subtype.ext h.symm), zpow_zero]) (by simp)]
    exact congrArg (r (ordTetrahedronEquiv (s.map Z.top Z.top_mem)) ^ ·) (if_pos rfl)
  · rw [Finset.prod_eq_single (s.map Z.bottom Z.bottom_mem) (fun t _ ht => by
      rw [if_neg fun h => ht (Subtype.ext h.symm), zpow_zero]) (by simp)]
    exact congrArg (fun x => (r (ordTetrahedronEquiv (s.map Z.bottom Z.bottom_mem)) ^ x)⁻¹)
      (if_pos rfl)

end Cylinder

/-- The signs of the tetrahedra of the oriented boundary of the 4-simplex add up to `1`. -/
theorem finprod_zpow_sign_sphere {A : Type*} [CommGroup A] (a : A) :
    ∏ᶠ s : (TriangulationB.simplexBoundaryB 3).Simplex 3,
      a ^ (((TriangulationB.simplexBoundaryB.orientation 3).sign s : ℤˣ) : ℤ) = a := by
  rw [← finprod_comp_equiv (TriangulationB.simplexBoundaryB.facetEquiv 3),
    finprod_eq_prod_of_fintype, prod_zpow_eq_zpow_sum]
  simp [TriangulationB.simplexBoundaryB.facetEquiv_apply,
    TriangulationB.simplexBoundaryB.orientation_sign_facet, Fin.sum_univ_five]

end CraneYetter
