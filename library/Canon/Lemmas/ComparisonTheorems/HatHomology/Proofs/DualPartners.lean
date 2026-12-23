/-
Lemmas only: interchanging the families of circles keeps the partners of marked diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.FilteredMaps
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.TurnedComplex

/-!
# Interchanged families and partners

With the families of circles interchanged a graded part has the negative gradings.  For the reversed
path a system of the interchanged diagram turns into one of the diagram whose signed counts are the
transposed ones up to signs of the sources.  Transposing does not keep the homology in each degree,
but two complexes with isomorphic homology in all degrees have transposed complexes with isomorphic
homology in all degrees.  So marked diagrams have partners for each other if the interchanged ones
do.

## Main definitions

* `ComparisonTheorems.HatHomology.GradedPart.swap`: a graded part of the interchanged diagram.
* `ComparisonTheorems.HatHomology.swapGenerator`: its generators.

## Main results

* `ComparisonTheorems.HatHomology.exists_isTurned_hatSigned`: a system turned.
* `ComparisonTheorems.HatHomology.hasPartners_of_dual`: two diagrams.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Based
open FarFloer.Signs (revPath revPath_revPath swapPoint turnedOrientation
  isNearlySymmetricPathFor_revPath)
open FarFloer.Sutured (restrictMap restrictMap_single restrictMap_comp)
open FurtherNotions.SignedKnotFloer (IsTurned IsComplex apply_mem_supported_of_homogeneous
  nonempty_supportedHomology_linearEquiv_of_isTurned)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : BasedDiagram} {z : Finset D.Surface}

namespace GradedPart

/-- No class of disks leaves or enters a graded part. -/
theorem mem_iff_of_class (N : GradedPart D z) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    x ∈ N.gens ↔ y ∈ N.gens := by
  obtain ⟨ψ, -, -⟩ := FarFloer.Signs.exists_inverse x.2 y.2 φ
  exact ⟨N.mem_of_class φ, N.mem_of_class ψ⟩

/-- **The graded part of the interchanged diagram**: the same generators with the negative
gradings. -/
def swap (N : GradedPart D z) : GradedPart D.dual z where
  gens := {x | swapPoint _ _ x ∈ N.gens}
  maslov x := -N.maslov (swapPoint _ _ x)
  alexander x := -N.alexander (swapPoint _ _ x)
  mem_of_class φ hx := (N.mem_iff_of_class (x := swapPoint _ _ _) (y := swapPoint _ _ _)
    (Duality.classEquiv φ)).2 hx
  sub_eq {x y φ μ f} hx hμ hf := by
    have hy : swapPoint _ _ y ∈ N.gens := (N.mem_iff_of_class (x := swapPoint _ _ _)
      (y := swapPoint _ _ _) (Duality.classEquiv φ)).2 hx
    have key := N.sub_eq (x := swapPoint _ _ y) (y := swapPoint _ _ x)
      (φ := Duality.classEquiv φ) (μ := μ) (f := f) hy
      ((Duality.hasClassMaslovIndex_classEquiv_iff
        (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.dual.isCurveFamily_lower
        D.dual.isCurveFamily_upper D.dual.transverse φ μ).2 hμ) fun p hp n =>
          (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hf p (fun h => hp h.symm) n)
    exact ⟨by rw [← key.1]; ring, by rw [← key.2]; ring⟩

end GradedPart

/-- A turned endomorphism is turned on corresponding sets of basis vectors. -/
theorem isTurned_restrictMap {α β : Type*} {e : α ≃ β} {s : α → ℤˣ} {d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)}
    {δ : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} (h : IsTurned e s d δ) {S : Set α} {T : Set β}
    (hST : ∀ x, x ∈ S ↔ e x ∈ T) :
    IsTurned (e.subtypeEquiv hST) (fun x => s x) (restrictMap S S d) (restrictMap T T δ) where
  apply x y := by
    rw [restrictMap_single, restrictMap_single]
    exact h.apply x.1 y.1
  alternating x y hne := h.alternating x.1 y.1 (by rwa [restrictMap_single] at hne)

/-- **The generators with levels in an order-connected set form a complex**, if the signed count
squares to zero. -/
theorem GradedPart.isComplex_levels (N : GradedPart D z)
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) {A : AnalyticData D}
    {o : Systems A}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hsq : hatSigned o J ∘ₗ hatSigned o J = 0) {U : Set ℤ} (hU : U.OrdConnected) :
    IsComplex (restrictMap (N.levels U) (N.levels U) (hatSigned o J))
      (fun m => supported ℤ ℤ {x | N.maslov x.1.1 = m}) 1 where
  map_mem := by
    rintro _ m rfl v hv
    have h := apply_mem_supported_of_homogeneous (N' := fun x : ↥(N.levels U) => N.maslov x.1.1)
      (f := restrictMap (N.levels U) (N.levels U) (hatSigned o J)) (c := -1)
      (fun x => (mem_supported' ℤ _).2 fun y hy => by
        rw [restrictMap_single]
        by_contra hne
        exact hy (((N.isFilteredMap_hatSigned hz o hJ x.1 y.1 hne).2 x.2.1).1.trans
          (sub_eq_add_neg _ _))) hv
    rwa [add_neg_cancel_right] at h
  sq _ v _ := by
    have h : restrictMap (N.levels U) (N.levels U) (hatSigned o J) ∘ₗ
        restrictMap (N.levels U) (N.levels U) (hatSigned o J) = 0 := by
      rw [← restrictMap_comp, hsq]
      · simp [restrictMap]
      · intro x hx y w hw h h'
        have h1 := N.isFilteredMap_hatSigned hz o hJ x y h
        have hy := h1.1.1 hx.1
        exact ⟨hy, hU.out hw.2 hx.2 ⟨((N.isFilteredMap_hatSigned hz o hJ y w h').2 hy).2,
          (h1.2 hx.1).2⟩⟩
    exact LinearMap.congr_fun h v

/-- The generators of the interchanged diagram are those of the diagram. -/
def swapGenerator (D : BasedDiagram) : ↥(univ : Set D.dual.Generator) ≃ ↥(univ : Set D.Generator) :=
  (Equiv.Set.univ _).trans ((swapPoint _ _).trans (Equiv.Set.univ _).symm)

/-- **A system turned.**  A system of the interchanged diagram gives one of the diagram into whose
signed counts its own for the reversed path are turned. -/
theorem exists_isTurned_hatSigned (A : AnalyticData D) (o : Systems (dualData A)) :
    ∃ (o' : Systems A) (s : ↥(univ : Set D.dual.Generator) → ℤˣ), ∀ J, A.IsPath J →
      IsTurned (swapGenerator D) s (hatSigned o (revPath J)) (hatSigned o' J) := by
  let E := D.dual
  obtain ⟨F, hF⟩ := exists_framedTori E.isCurveFamily_lower E.isCurveFamily_upper E.transverse
    (fun k => contMDiff_circle_angle (E.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (E.upper_isSmoothEmbedding k))
  have h' : MapsTo revPath {K | A.IsPath K} {K | (dualData A).IsPath K} := fun K hK =>
    isNearlySymmetricPathFor_revPath hK
  have h𝒥 : ∀ K ∈ {K | (dualData A).IsPath K}, IsTamedPath (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) K := fun K hK => isTamedPath_of_isPath hK
  obtain ⟨s, hs⟩ := FarFloer.Signs.exists_signs_signedCount_turnedOrientation o hF h𝒥 h'
  let o' : Systems A := turnedOrientation o hF h𝒥 h'
  have key : ∀ J, A.IsPath J → ∀ x y : ↥(univ : Set E.Generator),
      hatSigned o' J (single (swapGenerator D y) 1) (swapGenerator D x) =
        (s x.1 : ℤ) * hatSigned o (revPath J) (single x 1) y ∧
      (hatSigned o (revPath J) (single x 1) y ≠ 0 → s y.1 = -s x.1) := fun J hJ x y => by
    have hrev : revPath (revPath J) = J := revPath_revPath J
    have h := hs (revPath J) (h' hJ) (hrev.symm ▸ hJ) x.1 y.1 (IsHatClass E x y)
      (IsHatClass D (swapPoint _ _ y.1) (swapPoint _ _ x.1))
      fun φ => isHatClass_classEquiv_iff (D := E) φ
    rw [hrev] at h
    have hy := hatSigned_single_apply (E := E) o (revPath J) x y
    exact ⟨(hatSigned_single_apply (E := D) o' J _ _).trans
      (h.1.trans (congrArg (_ * ·) hy.symm)), fun hne => h.2 fun h0 => hne (hy.trans h0)⟩
  refine ⟨o', fun x => s x.1, fun J hJ => ⟨fun x y => ?_, fun x y => (key J hJ x y).2⟩⟩
  rw [(key J hJ x y).1, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- **Interchanged families.**  An admissible marked diagram has partners for another one if the
interchanged diagram has partners for the other interchanged one. -/
theorem hasPartners_of_dual {P Q : MarkedDiagram} (hP : P.1.IsAdmissible) (hQ : Q.1.IsAdmissible)
    (hz : ∀ p ∈ P.2, p ∉ (⋃ i, range (P.1.lower i)) ∪ ⋃ j, range (P.1.upper j))
    (hz' : ∀ p ∈ Q.2, p ∉ (⋃ i, range (Q.1.lower i)) ∪ ⋃ j, range (Q.1.upper j))
    (h : HasPartners ⟨P.1.dual, P.2⟩ ⟨Q.1.dual, Q.2⟩) : HasPartners P Q := by
  intro A A' o'
  obtain ⟨od', s', hod'⟩ := exists_isTurned_hatSigned (D := Q.1.dual) (dualData A') o'
  obtain ⟨od, hd⟩ := h (dualData A) (dualData A') od'
  obtain ⟨o, s, ho⟩ := exists_isTurned_hatSigned A od
  refine ⟨o, fun N' => ?_⟩
  obtain ⟨Nd, hN⟩ := hd N'.swap
  refine ⟨Nd.swap, NearlySymmetricData.HoldsForGenericPath.mono
    (show A'.HoldsForGenericPath _ from Duality.holdsForGenericPath_reverse
      (NearlySymmetricData.HoldsForGenericPath.and hN (hasHatSquareZero
        (BasedDiagram.isAdmissible_dual hQ) (dualData A')))).and_isPath
    fun J' ⟨⟨hJ', hsq'⟩, hJ'p⟩ => NearlySymmetricData.HoldsForGenericPath.mono
      (show A.HoldsForGenericPath _ from Duality.holdsForGenericPath_reverse
        (NearlySymmetricData.HoldsForGenericPath.and hJ' (hasHatSquareZero
          (BasedDiagram.isAdmissible_dual hP) (dualData A)))).and_isPath
      fun J ⟨⟨e, hsq⟩, hJp⟩ U hU m => ?_⟩
  have hK := isNearlySymmetricPathFor_revPath hJp
  have hK' := isNearlySymmetricPathFor_revPath hJ'p
  have h' := hod' (revPath J') hK'
  rw [show revPath (revPath J') = J' from revPath_revPath J'] at h'
  have := P.1.dual.finite_generator
  have := Q.1.dual.finite_generator
  -- the levels in `U` are on the interchanged diagrams those in `V`
  let V : Set ℤ := Neg.neg ⁻¹' U
  have hV : V.OrdConnected := hU.preimage_anti fun _ _ => neg_le_neg
  exact nonempty_supportedHomology_linearEquiv_of_isTurned
    (isTurned_restrictMap h' (S := N'.levels U) (T := N'.swap.levels V) fun x =>
      and_congr Iff.rfl (iff_of_eq (congrArg (· ∈ U) (neg_neg (N'.alexander x.1)).symm)))
    (isTurned_restrictMap (ho J hJp).symm (S := Nd.swap.levels U) (T := Nd.levels V) fun _ =>
      Iff.rfl) (M := fun x => N'.swap.maslov x.1.1) (M' := fun x => Nd.maslov x.1.1)
    (fun _ => (neg_neg _).symm) (fun _ => rfl)
    (N'.swap.isComplex_levels (fun p hp h => hz' p hp h.symm) hK' (hsq' od') hV)
    (Nd.isComplex_levels (fun p hp h => hz p hp h.symm) hK (hsq od) hV) (e V hV) m

end ComparisonTheorems.HatHomology

end
