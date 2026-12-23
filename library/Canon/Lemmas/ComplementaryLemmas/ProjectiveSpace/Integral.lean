/-
The Euler classes of lines under homomorphisms of the coefficients.
-/
import Canon.Lemmas.OpenCochains.ZeroSection
import Canon.Lemmas.SingularCohomology.CoefficientMap

/-!
# Euler classes under homomorphisms of the coefficients

A homomorphism of the rings of coefficients sends Thom classes of complex line bundles to Thom
classes and Euler classes to Euler classes.  The Euler class over every ring is therefore the image
of the integral Euler class.

## Main results

* `ComplementaryLemmas.ProjectiveSpace.coefficientClassMap_euler`.
-/

open Topology OpenCochains AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.ProjectiveSpace

variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)

section Cocycles

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V] {D : Set W} {E : Set V} {n : ℕ}

/-- The image of a cochain that vanishes on a subset vanishes on the subset. -/
theorem comp_mem_relativeCochains {φ : singularCochain W R n}
    (h : φ ∈ relativeCochains R W R D n) :
    (fun s => σ (φ s)) ∈ relativeCochains S W S D n :=
  mem_relativeCochains_iff_forall.2 fun s hs =>
    (congrArg σ (mem_relativeCochains_iff_forall.1 h s hs)).trans (map_zero σ)

/-- The image of a relative cocycle. -/
def changeCocycle (η : relativeCocycles R W R D n) : relativeCocycles S W S D n :=
  ⟨fun s => σ (η.1 s), comp_mem_relativeCochains σ η.2.1,
    (coefficientCocycleMap σ n ⟨η.1, η.2.2⟩).2⟩

/-- Relative cocycles with the same class have images with the same class. -/
theorem mk_changeCocycle {η η' : relativeCocycles R W R D n}
    (h : (Submodule.Quotient.mk η : relativeCohomology R W R D n) = Submodule.Quotient.mk η') :
    (Submodule.Quotient.mk (changeCocycle σ η) : relativeCohomology S W S D n) =
      Submodule.Quotient.mk (changeCocycle σ η') := by
  rw [relativeCohomology.mk_eq_mk_iff] at h ⊢
  have e : (changeCocycle σ η).1 - (changeCocycle σ η').1 = fun s => σ ((η.1 - η'.1) s) :=
    funext fun s => (map_sub σ _ _).symm
  rw [e]
  match n with
  | 0 =>
    rw [mem_relativeCoboundaries_zero_iff] at h ⊢
    rw [h]
    exact funext fun _ => map_zero σ
  | n + 1 =>
    obtain ⟨y, hy, h⟩ := mem_relativeCoboundaries_succ_iff.1 h
    refine mem_relativeCoboundaries_succ_iff.2 ⟨_, comp_mem_relativeCochains σ hy, ?_⟩
    rw [singularCoboundary_comp_ringHom, h]

/-- The image of a class that pulls back to a given class pulls back to the image. -/
theorem map_mk_changeCocycle {f : C(V, W)} (hf : Set.MapsTo f E D) {η : relativeCocycles R W R D n}
    {w : relativeCocycles R V R E n}
    (h : relativeCohomology.map R R n f hf (Submodule.Quotient.mk η) = Submodule.Quotient.mk w) :
    relativeCohomology.map S S n f hf (Submodule.Quotient.mk (changeCocycle σ η)) =
      Submodule.Quotient.mk (changeCocycle σ w) := by
  rw [relativeCohomology.map_mk] at h ⊢
  exact mk_changeCocycle σ h

end Cocycles

variable (X : Type) [TopologicalSpace X]

/-- The image of the step cocycle. -/
theorem comp_lineCocycle : (fun s => σ ((lineCocycle R X).1 s)) = (lineCocycle S X).1 := by
  refine (singularCoboundary_comp_ringHom σ 0 (lineStep R X)).symm.trans
    (congrArg _ (funext fun s => ?_))
  change σ (if _ then 1 else 0) = if _ then 1 else 0
  split_ifs
  · exact map_one σ
  · exact map_zero σ

/-- The image of the product of the two step cocycles. -/
theorem comp_planeProduct : (fun s => σ (planeProduct R X s)) = planeProduct S X := by
  funext s
  refine (map_mul σ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrFun (comp_lineCocycle σ X) _
  · exact congrFun (comp_lineCocycle σ (X × ℝ)) _

variable {X}

/-- A relative cocycle that differs from the product of the two step cocycles by the coboundary of
a cochain vanishing on both parts represents the plane class. -/
theorem mk_eq_planeClass (η : relativeCocycles R ((X × ℝ) × ℝ) R (offPlane X) 2)
    {ζ : singularCochain ((X × ℝ) × ℝ) R 1}
    (hζ : ζ ∈ relativeCochains R _ R (offFirst X) 1 ⊓ relativeCochains R _ R (offZero (X × ℝ)) 1)
    (h : η.1 - planeProduct R X = singularCoboundary R ((X × ℝ) × ℝ) R 1 ζ) :
    (Submodule.Quotient.mk η : relativeCohomology R ((X × ℝ) × ℝ) R (offPlane X) 2) =
      planeClass R X := by
  have hc₁ : Continuous ((Prod.snd : X × ℝ → ℝ) ∘ (Prod.fst : (X × ℝ) × ℝ → X × ℝ)) :=
    continuous_snd.comp continuous_fst
  have hS : ∀ p ∈ (Prod.fst ⁻¹' offZero X : Set ((X × ℝ) × ℝ)), (Prod.snd ∘ Prod.fst) p ≠ 0 :=
    fun _ hp => hp
  have hc₂ : Continuous (id ∘ (Prod.snd : (X × ℝ) × ℝ → ℝ)) := continuous_id.comp continuous_snd
  have hT : ∀ p ∈ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set ((X × ℝ) × ℝ)), (id ∘ Prod.snd) p ≠ 0 :=
    fun _ hp => hp
  let φ : relativeCocycles R ((X × ℝ) × ℝ) R (Prod.fst ⁻¹' offZero X) 1 :=
    ⟨_, singularCoboundary_stepCochain_mem R hc₁ hS⟩
  let ψ : relativeCocycles R ((X × ℝ) × ℝ) R (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) 1 :=
    ⟨_, singularCoboundary_stepCochain_mem R hc₂ hT⟩
  have hprod : planeProduct R X = cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1 := by
    change cochainCupAux _ 1 1 2 (singularCochainMap R R 1 (lineProj (X × ℝ))
      (singularCoboundary R _ R 0 (lineStep R X))) _ = _
    rw [singularCochainMap_singularCoboundary, lineStep, singularCochainMap_stepCochain]
    rfl
  rw [planeClass, relativeCohomology.crossProduct_stepClass R _ _ _ _ _ _ hc₁ hS hc₂ hT]
  exact (triadCupProduct_mk (LinearMap.mul R R) _ _ φ ψ η.2 hζ (by rw [← hprod, h]; rfl)).symm

/-- The image of a representative of the plane class represents the plane class. -/
theorem mk_changeCocycle_planeClass (η : relativeCocycles R ((X × ℝ) × ℝ) R (offPlane X) 2)
    (h : (Submodule.Quotient.mk η : relativeCohomology R ((X × ℝ) × ℝ) R (offPlane X) 2) =
      planeClass R X) :
    (Submodule.Quotient.mk (changeCocycle σ η) :
      relativeCohomology S ((X × ℝ) × ℝ) S (offPlane X) 2) = planeClass S X := by
  obtain ⟨ζ, hζ, e⟩ := exists_sub_planeProduct η h
  refine mk_eq_planeClass _ ⟨comp_mem_relativeCochains σ hζ.1, comp_mem_relativeCochains σ hζ.2⟩ ?_
  rw [singularCoboundary_comp_ringHom, ← e, ← comp_planeProduct σ]
  exact funext fun s => (map_sub σ _ _).symm

/-- The image of a representative of the class of the origin represents the class of the
origin. -/
theorem mk_changeCocycle_complexClass (w : relativeCocycles R ℂ R ({0}ᶜ : Set ℂ) 2)
    (h : (Submodule.Quotient.mk w : relativeCohomology R ℂ R ({0}ᶜ : Set ℂ) 2) = complexClass R) :
    (Submodule.Quotient.mk (changeCocycle σ w) : relativeCohomology S ℂ S ({0}ᶜ : Set ℂ) 2) =
      complexClass S := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (planeClass R Unit)
  obtain ⟨ξ, hξ⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R Unit)
  rw [complexClass, sectionClass, ← mk_changeCocycle_planeClass σ η hη,
    map_mk_changeCocycle σ mapsTo_planeHomeo (w := ξ) (by rw [hη, hξ]; rfl)]
  exact (map_mk_changeCocycle σ (mapsTo_fibreInclusion ()) (by rw [hξ, h]; rfl)).symm

variable {B W : Type} [TopologicalSpace B] [TopologicalSpace W] {q : C(W, B)} {D : Set W}
  (A : LineAtlas q D)

/-- The image of a representative of the Thom class represents the Thom class. -/
theorem mk_changeCocycle_thomClass (η : relativeCocycles R W R D 2)
    (h : (Submodule.Quotient.mk η : relativeCohomology R W R D 2) = A.thomClass R) :
    (Submodule.Quotient.mk (changeCocycle σ η) : relativeCohomology S W S D 2) =
      A.thomClass S :=
  A.eq_thomClass fun i b => by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (complexClass R)
    exact (map_mk_changeCocycle σ _ (by rw [h, A.map_fibre_thomClass, hw])).trans
      (mk_changeCocycle_complexClass σ w hw)

/-- **The image of the Euler class** under a homomorphism of the coefficients is the Euler
class. -/
theorem coefficientClassMap_euler : coefficientClassMap σ 2 (A.euler R) = A.euler S := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (A.thomClass R)
  rw [← A.eulerClass_zeroSection η hη,
    ← A.eulerClass_zeroSection (changeCocycle σ η) (mk_changeCocycle_thomClass σ A η hη)]
  rfl

end ComplementaryLemmas.ProjectiveSpace
