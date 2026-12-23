import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.StateSum.VecGLines
import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.Triangulation.NegSigns

/-!
# Relative state sums of lines with holonomies

For the twisted graded vector spaces of a finite group, with one line of each degree and on the
edge `e` only that of degree `(α e)⁻¹`, the closed relative state sum is the inverse dimension of `J₁` for every vertex
times the product of the cocycle over the tetrahedra.

## Main statements

* `DefectTQFT.relativeStateSum_lines`: this value.
* `DefectTQFT.relativeStateSum_lines_lens`, `DefectTQFT.relativeStateSum_lines_lens_opposite`: on
  the lens space `L(3, 1)` it is the weight of the twelve vertices times `exp (-2 π i / 3)` for the signs opposite to
  those of the orientation, and times `exp (2 π i / 3)` for those of the orientation.
-/

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory TensorCat groupCohomology PreAbstractSimplicialComplex

universe u v w

variable {k : Type w} [Field k] {G : Type v} [Group G] [Finite G]

variable (k) in
/-- The lines of all degrees, one of each. -/
abbrev gradedLines (θ : mulCocycles₃ G kˣ) (j : Σ _ : G, Fin 1) :
    {Y : VecG k θ // IsSimpleObject k Y} :=
  ⟨VecG.single k θ j.1, VecG.isSimpleObject_single j.1⟩

variable {θ : mulCocycles₃ G kˣ} {M : Type u} [TopologicalSpace M] {T : TriangulationB M}
  (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (oT : T.Orientation 3)

include hK

open Classical in
/-- **The value on lines.**  With the line of degree `(α e)⁻¹` alone allowed on the edge `e` the
sum without ends is the inverse dimension of `J₁` for every vertex times the product of the cocycle over the
tetrahedra. -/
theorem relativeStateSum_lines (J₁ : Finset (Σ _ : G, Fin 1))
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (K₀ K₁ : PreAbstractSimplicialComplex (Fin 0))
    (A₀ : K₀.OrdEdge → Finset (Σ _ : G, Fin 1)) (A₁ : K₁.OrdEdge → Finset (Σ _ : G, Fin 1))
    (ι₀ ι₁ : Fin 0 → Fin T.numVertices) (c₀ : Colouring k (gradedLines k θ) K₀ A₀)
    (c₁ : Colouring k (gradedLines k θ) K₁ A₁) :
    relativeStateSum k (gradedLines k θ) J₁ T.complex.toPreAbstractSimplicialComplex
        (fun e => (Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk (α e)⁻¹, sigma_mk_injective⟩)
        oT.positiveOrderings K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (colourDim k (gradedLines k θ) J₁)⁻¹ ^ T.numVertices * ∏ᶠ t : T.Simplex 3,
        if t.IsFlat (α ∘ T.ordEdgeEquiv.symm) then
          ((θ.1 (α (T.ordEdgeEquiv.symm (t.edge 2 3 (by decide))))⁻¹
              (α (T.ordEdgeEquiv.symm (t.edge 1 2 (by decide))))⁻¹
              (α (T.ordEdgeEquiv.symm (t.edge 0 1 (by decide))))⁻¹ ^
            (-((oT.sign t : ℤˣ) : ℤ)) : kˣ) : k)
        else 0 := by
  rw [relativeStateSum_closed_allowed _ hK (oT.isOrientation_positiveOrderings hK)]
  have hu : ∀ e, ∀ j : {j : Σ _ : G, Fin 1 //
      j ∈ (Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk (α e)⁻¹, sigma_mk_injective⟩},
        j.1 = ⟨(α e)⁻¹, 0⟩ := fun e ⟨j, hj⟩ => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    exact congrArg (Sigma.mk _) (Subsingleton.elim i 0)
  rw [finsum_eq_single _ (fun e => ⟨⟨(α e)⁻¹, 0⟩, Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩⟩)
    fun ℓ hℓ => absurd (funext fun e => Subtype.ext (hu e (ℓ e))) hℓ]
  refine congrArg _ ?_
  rw [finprod_eq_one_of_forall_eq_one fun e => (StateSum.sphericalTrace_id k _).trans
    ((VecG.scalarDim_eq (k := k) (VecG.single k θ (α e)⁻¹)).trans (by simp)), mul_one]
  refine (VecG.simplicialInvariant_lines hK oT (VecG.single k θ)
    (fun g => VecG.isSimpleObject_single g) (fun g => Iso.refl _) fun d => (α d)⁻¹).trans ?_
  refine finprod_congr fun t => ?_
  simp only [inv_inv]
  rfl

omit hK

open LensThreeOne

/-- On `L(3, 1)` with holonomy minus the table of colours and the signs opposite to those of the
orientation the sum is `exp (-2 π i / 3)` times the weight of the twelve vertices. -/
theorem relativeStateSum_lines_lens
    (J₁ : Finset (Σ _ : Multiplicative (ZMod 3), Fin 1)) (K₀ K₁ : PreAbstractSimplicialComplex (Fin 0))
    (A₀ : K₀.OrdEdge → Finset (Σ _ : Multiplicative (ZMod 3), Fin 1))
    (A₁ : K₁.OrdEdge → Finset (Σ _ : Multiplicative (ZMod 3), Fin 1))
    (ι₀ ι₁ : Fin 0 → Fin triangulation.numVertices)
    (c₀ : Colouring ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
      K₀ A₀)
    (c₁ : Colouring ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
      K₁ A₁) :
    relativeStateSum ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)) J₁
        triangulation.complex.toPreAbstractSimplicialComplex
        (fun e => (Finset.univ : Finset (Fin 1)).map
          ⟨Sigma.mk ((gauged 1 0 (triangulation.ordEdgeEquiv e))⁻¹)⁻¹, sigma_mk_injective⟩)
        orientation.negSigns.positiveOrderings K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (colourDim ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
        J₁)⁻¹ ^ 12 * (((ZMod.toCircle (1 : ZMod 3))⁻¹ : Circle) : ℂ) := by
  rw [relativeStateSum_lines isSingularManifold orientation.negSigns J₁
    (fun e => (gauged 1 0 (triangulation.ordEdgeEquiv e))⁻¹)]
  refine congrArg₂ (· * ·) rfl ?_
  have hflat : ∀ t : triangulation.Simplex 3, t.IsFlat fun e => gauged (1 : ZMod 3) 0 e :=
    (TriangulationB.forall_isFlat_iff isSingularManifold _).2 (gauged 1 0).2
  have hw := prod_cocycle_gauged_zero 1
  rw [if_neg (show (1 : ZMod 3) ≠ 0 by decide)] at hw
  rw [finprod_eq_prod_of_fintype, ← hw, ← Finset.prod_inv_distrib,
    show ∀ f : triangulation.Simplex 3 → Circle, ((∏ t, f t : Circle) : ℂ) = ∏ t, (f t : ℂ) from
      fun f => map_prod Circle.coeHom f _]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [if_pos]
  · simp only [Equiv.apply_symm_apply, inv_inv, Units.val_zpow_eq_zpow_val,
      TriangulationB.Orientation.negSigns, Units.val_neg, neg_neg,
      mulCocycles₃.coe_reverseInv_apply, Circle.coe_inv, Circle.coe_zpow, inv_zpow]
  · obtain ⟨h1, h2, h3, h4⟩ := hflat t
    simp only [TriangulationB.Simplex.IsFlat, Function.comp_apply, Equiv.apply_symm_apply,
      ← mul_inv, h1, h2, h3, h4, and_self]

/-- With the signs of the orientation it is `exp (2 π i / 3)` times the same weight. -/
theorem relativeStateSum_lines_lens_opposite
    (J₁ : Finset (Σ _ : Multiplicative (ZMod 3), Fin 1))
    (K₀ K₁ : PreAbstractSimplicialComplex (Fin 0))
    (A₀ : K₀.OrdEdge → Finset (Σ _ : Multiplicative (ZMod 3), Fin 1))
    (A₁ : K₁.OrdEdge → Finset (Σ _ : Multiplicative (ZMod 3), Fin 1))
    (ι₀ ι₁ : Fin 0 → Fin triangulation.numVertices)
    (c₀ : Colouring ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
      K₀ A₀)
    (c₁ : Colouring ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
      K₁ A₁) :
    relativeStateSum ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)) J₁
        triangulation.complex.toPreAbstractSimplicialComplex
        (fun e => (Finset.univ : Finset (Fin 1)).map
          ⟨Sigma.mk ((gauged 1 0 (triangulation.ordEdgeEquiv e))⁻¹)⁻¹, sigma_mk_injective⟩)
        orientation.positiveOrderings K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (colourDim ℂ (gradedLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
        J₁)⁻¹ ^ 12 * (ZMod.toCircle (1 : ZMod 3) : ℂ) := by
  rw [relativeStateSum_lines isSingularManifold orientation J₁
    (fun e => (gauged 1 0 (triangulation.ordEdgeEquiv e))⁻¹)]
  refine congrArg₂ (· * ·) rfl ?_
  have hflat : ∀ t : triangulation.Simplex 3, t.IsFlat fun e => gauged (1 : ZMod 3) 0 e :=
    (TriangulationB.forall_isFlat_iff isSingularManifold _).2 (gauged 1 0).2
  have hw := prod_cocycle_gauged_zero 1
  rw [if_neg (show (1 : ZMod 3) ≠ 0 by decide)] at hw
  rw [finprod_eq_prod_of_fintype, ← hw,
    show ∀ f : triangulation.Simplex 3 → Circle, ((∏ t, f t : Circle) : ℂ) = ∏ t, (f t : ℂ) from
      fun f => map_prod Circle.coeHom f _]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [if_pos]
  · simp only [Equiv.apply_symm_apply, inv_inv, Units.val_zpow_eq_zpow_val,
      Units.val_inv_eq_inv_val, mulCocycles₃.coe_reverseInv_apply, zpow_neg, Circle.coe_inv,
      Circle.coe_zpow, inv_zpow, inv_inv]
  · obtain ⟨h1, h2, h3, h4⟩ := hflat t
    simp only [TriangulationB.Simplex.IsFlat, Function.comp_apply, Equiv.apply_symm_apply,
      ← mul_inv, h1, h2, h3, h4, and_self]

end DefectTQFT

end
