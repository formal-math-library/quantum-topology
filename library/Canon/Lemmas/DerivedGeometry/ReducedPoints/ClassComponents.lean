import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointSpace
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerMappingSpace
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Classes of maps are constant on components

A cycle of degree zero of `S ⊗ Ω(Δᵐ)` that bounds at a vertex bounds, so the classes of a simplex
of maps at its vertices agree. Hence the maps with given classes form a union of components, and
restriction along a map that is surjective on classes takes them exactly to those with the
restricted classes.

## Main results

* `ReducedPoints.mapsClass_eq`
* `ReducedPoints.isComponentwise_pointComponents`
* `ReducedPoints.preimage_pointComponents`
* `ReducedPoints.isNilpotentAt_of_mem`
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry CommDGAlgCat

namespace ReducedPoints

variable {k : Type u} [CommRing k] {S : CommDGAlgCat.{u} k} {A : Type u} [CommRing A]
  [Algebra k A] (ρ : ((tensorForms S).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A)
  {Q Q' : CommDGAlgCat.{u} k}

/-- The classes at a vertex of a simplex of maps. -/
noncomputable def mapsClass {d : SimplexCategoryᵒᵖ} (φ : (mapsUnderForms Q S : SSet.{u}).obj d)
    (θ : d ⟶ op ⦋0⦌) : zeroCycles Q →ₐ[k] ((tensorForms S).obj (op ⦋0⦌)).zeroHomology :=
  (toZeroHomology _).comp (zeroCyclesMap (mapsUnderFormsEquiv Q S d φ ≫ (tensorForms S).map θ))

/-- The classes at a vertex of a face are those at the vertex. -/
theorem mapsClass_map {d d' : SimplexCategoryᵒᵖ} (φ : (mapsUnderForms Q S : SSet.{u}).obj d)
    (g : d ⟶ d') (θ : d' ⟶ op ⦋0⦌) :
    mapsClass ((mapsUnderForms Q S : SSet.{u}).map g φ) θ = mapsClass φ (g ≫ θ) := by
  unfold mapsClass
  rw [mapsUnderFormsEquiv_map, Category.assoc, ← (tensorForms S).map_comp]

variable [Algebra ℚ k]

/-- The classes at two vertices of a simplex of maps agree. -/
theorem mapsClass_eq {d : SimplexCategoryᵒᵖ} (φ : (mapsUnderForms Q S : SSet.{u}).obj d)
    (θ θ' : d ⟶ op ⦋0⦌) : mapsClass φ θ = mapsClass φ θ' := by
  refine AlgHom.ext fun z => ?_
  let c : op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op
  have hc : ∀ ψ : d ⟶ op ⦋0⦌, c ≫ ψ = 𝟙 _ := fun ψ =>
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  let y : (cycleAlgebra S).obj d := zeroCyclesMap (mapsUnderFormsEquiv Q S d φ) z
  let x : (cycleAlgebra S).obj d :=
    y - (cycleAlgebra S).map c ((cycleAlgebra S).map θ y)
  have hval : ∀ ψ : d ⟶ op ⦋0⦌,
      (cycleAlgebra S).map ψ x = (cycleAlgebra S).map ψ y - (cycleAlgebra S).map θ y := fun ψ => by
    rw [map_sub, ← Functor.map_comp_apply, hc ψ]
    exact congrArg (_ - ·) (ConcreteCategory.congr_hom ((cycleAlgebra S).map_id _) _)
  have hx : (cycleAlgebra S).map θ x ∈ (cycleBounding S).bounded (op ⦋0⦌) := by
    rw [hval, sub_self]
    exact ⟨0, map_zero _⟩
  obtain ⟨w, hw⟩ := (cycleBounding S).mem_range θ x hx
  have hb : (cycleAlgebra S).map θ' x ∈ zeroBoundaries ((tensorForms S).obj (op ⦋0⦌)) :=
    ⟨_, ((tensorForms S).map θ').hom.map_mem w.2,
      (((tensorForms S).map θ').hom.map_d w.1).symm.trans
        (congrArg ((tensorForms S).map θ').hom.toAlgHom (congrArg Subtype.val hw))⟩
  rw [hval] at hb
  exact ((Ideal.Quotient.eq (I := zeroBoundaries ((tensorForms S).obj (op ⦋0⦌)))).2 hb).symm

/-- The maps with given classes form a union of components. -/
theorem isComponentwise_pointComponents (χ : zeroCycles Q →ₐ[k] A) :
    (pointComponents ρ Q χ).IsComponentwise := fun d σ θ h θ' => by
  have h' := h (𝟙 _)
  show ρ.comp (mapsClass σ θ') = χ
  rw [mapsClass_eq σ θ' θ]
  refine Eq.trans ?_ h'
  show _ = ρ.comp (mapsClass ((mapsUnderForms Q S : SSet.{u}).map θ σ) (𝟙 _))
  rw [mapsClass_map, Category.comp_id]

omit [Algebra ℚ k] in
/-- Restriction along a map that is surjective on classes reflects given classes. -/
theorem preimage_pointComponents (f : Q ⟶ Q')
    (hf : ∀ z : zeroCycles Q', ∃ w, zeroCyclesMap f w - z ∈ zeroBoundaries Q')
    (χ : zeroCycles Q' →ₐ[k] A) (hχ : ∀ z ∈ zeroBoundaries Q', χ z = 0) :
    (pointComponents ρ Q (χ.comp (zeroCyclesMap f))).preimage (mapsPrecomp S f) =
      pointComponents ρ Q' χ := by
  refine Subfunctor.ext (funext fun d => Set.ext fun φ => forall_congr' fun θ => ?_)
  rw [mapsUnderFormsEquiv_mapsPrecomp, Category.assoc]
  refine ⟨fun h => AlgHom.ext fun z => ?_, fun h => by rw [← h]; rfl⟩
  obtain ⟨w, hw⟩ := hf z
  let g : zeroCycles Q' →ₐ[k] A := ρ.comp (mapsClass φ θ)
  have hg : g (zeroCyclesMap f w - z) = 0 := by
    obtain ⟨y, hy, e⟩ := hw
    show ρ (mapsClass φ θ _) = 0
    rw [show mapsClass φ θ (zeroCyclesMap f w - z) = 0 from ?_, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem
      (I := zeroBoundaries ((tensorForms S).obj (op ⦋0⦌)))).2
      ⟨_, (mapsUnderFormsEquiv Q' S d φ ≫ (tensorForms S).map θ).hom.map_mem hy,
        ((mapsUnderFormsEquiv Q' S d φ ≫ (tensorForms S).map θ).hom.map_d y).symm.trans
          (congrArg _ e)⟩
  have h₁ : g (zeroCyclesMap f w) = χ (zeroCyclesMap f w) := AlgHom.congr_fun h w
  have h₂ : χ (zeroCyclesMap f w - z) = 0 := hχ _ hw
  rw [map_sub] at hg h₂
  exact (sub_eq_zero.1 hg).symm.trans (h₁.trans (sub_eq_zero.1 h₂))

omit [Algebra ℚ k] in
/-- Where the class is zero and the map to `A` has nilpotent kernel, the cycle is nilpotent in
homology. -/
theorem isNilpotentAt_of_mem (hρ : ∀ x, ρ x = 0 → IsNilpotent x) {χ : zeroCycles Q →ₐ[k] A}
    {d : SimplexCategoryᵒᵖ} (t : Q ⟶ (tensorForms S).obj d)
    (ht : (mapsUnderFormsEquiv Q S d).symm t ∈ (pointComponents ρ Q χ).obj d)
    (θ : d ⟶ op ⦋0⦌) {z : zeroCycles Q} (hz : χ z = 0) : IsNilpotentAt t θ z := by
  have h := AlgHom.congr_fun (ht θ) z
  rw [Equiv.apply_symm_apply, hz] at h
  exact hρ _ h

end ReducedPoints
