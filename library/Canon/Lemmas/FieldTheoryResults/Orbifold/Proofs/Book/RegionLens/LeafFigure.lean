/-
The figure at the leaves, read in the book.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.BandPlaced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LeafSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensFigure

/-!
# The weighted figure on the complement, read in the book

The dual graph of the weighted system on the complement of the handlebodies, placed in the book,
is the weighted dual graph of the book off the lenses and the weighted dual graphs of the collars
in the bands.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.innerFigure_map_datumData`: the figure.
-/

open Set Function Filter Topology RibbonGraphB DGGPR CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookLayering bookFlips bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (IsStraightening slope bookChart toSpace)
open Canon.HandlebodyProfile (edge)

universe w' v' w v u

noncomputable section

namespace FieldTheoryResults.Orbifold.IsLensFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {n : ℕ} {ι : Type} [Fintype ι] {X : Type v'} [TopologicalSpace X] {x₀ : X}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w₁ : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w₁ → G} {g a : ι → ℕ}
  {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w₁ t d₀ V.orientation γ}
  {hL : IsRegionLayout w₁ g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h)
  {hμ : Continuous fun p => pageMonodromy w₁ ((bookSchedule w₁).isotopy (1, p))}
  {c : ℝ} (hc : 0 < c) (hcF : ((bookFlips w₁).length : ℝ) * c + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, c ≤ s → χ s = 0)
  {Cs : Fin (bookLayering w₁).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w₁).quad k '' innerSquare) Cs hts}
  {η : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w₁).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w₁).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w₁).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S η τ r)
  {ℓ : Fin (heightLayering hh).flips →
    C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap η ℓ)
  (hχ : ContDiff ℝ ∞ χ) (hκh : κ * Real.sqrt edge < h)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ε : Fin (bookFlips w₁).length → ℝ}
  (hS : ∀ k, IsStraightening (slope ((bookSchedule w₁).ratios k)) (ε k) (S k))
  {he : η '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
  {W : BordismB A₀ A₁} {e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier}
  {j : C(W.carrier, V.carrier)} (hW : IsLensComplement Φ W e j)
  {m : ℝ} {lev : ι → ℝ → ℝ} (hlev : ∀ i, IsBandLevel (g i) m (lev i))
  {Q : ∀ i, SurfacePattern (atomSurface (g i)).surface}
  {Cb : ∀ i, TetraSystem (BordismB.cylinder (atomSurface (g i)).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface (g i)).surface).carrier)}
  {face : ∀ i, Fin (Q i).card → Fin (Cb i).card × Fin 4}
  {col : C(range (lensMap H P.bookMap hμ), V.carrier)}
  {f : C(range (lensMap H P.bookMap hμ), W.carrier)}
  {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
  {att : {x // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)) ℓ x
    = none} ≃ Σ i, Fin (Q i).card}
  (hJ : IsAttached col (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)) ℓ
    Q Cb face f β att)

include hΦ H hc hcF hzero hT hℓ hχ hκh hB hS hW in
/-- **The weighted dual graph of the complement, read in the book**: that of the book off the
insides of the lenses and those of the bands. -/
theorem innerFigure_map_datumData (D : SpecialOrbifoldDatum k θ) (hr : ∀ x, r x < ε x.1)
    (hbd : (⋃ i, β i '' {z | cylinderHeight (atomSurface (g i)).surface z = 0}) =
      (𝓡∂ (2 + 1)).boundary W.carrier)
    (hR : (boundarySystem hJ hbd).IsRegular) (hCb : ∀ i, (Cb i).IsRegular)
    (hjf : ∀ x, j (f x) = x.1) (hjβ : ∀ i z, j (β i z) = Φ i (bandMap (hlev i) z))
    (u : Fin (bookFlips w₁).length → Fin 4 → Fin 4 → ℕ)
    (v : ∀ i, Fin (Cb i).card → Fin 4 → Fin 4 → ℕ) :
    (datumData D (boundarySystem hJ hbd)
        (joinExponents (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η))
          Cb u v)).innerFigure.map j =
      figureWithin (datumData D ((P.system hh hB).map η he) u).innerFigure
          (⋃ i, Φ i '' {y | y.1 ∈ openRounded (g i)})ᶜ ⊔
        ⨆ i, (datumData D (Cb i) (v i)).innerFigure.map fun z => Φ i (bandMap (hlev i) z) := by
  have hdiff : ∀ i, ∀ z ∉ (𝓡∂ (2 + 1)).boundary
      (BordismB.cylinder (atomSurface (g i)).surface).carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j ∘ β i) z := fun i z hz => by
    have hopen : (bandMap (hlev i) z).1 ∈ openRounded (g i) := not_not.1 fun hn => hz (by
      rw [← (BordismB.cylinderDiffeomorph _).symm_apply_apply z]
      exact (cylinderLevel_mem_boundary_iff _ _).2
        (Or.inr ((bandMap_notMem_openRounded_iff (hlev i) z).1 hn)))
    refine ((IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier (regular_bandMap (hlev i) hz).1
      (hΦ.regularAt_inside hB i hopen).1).mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_subtype_val.comp
      (bandMap (hlev i)).continuous).continuousAt.preimage_mem_nhds
        ((isOpen_openRounded _).mem_nhds hopen)] with y hy
    rw [Function.comp_apply, hjβ, hΦ.apply_inside i _ hy]
    rfl
  let T₀ := ((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)
  have hidx := (joinIndex T₀ Cb).symm_apply_apply
  have h := hΦ.innerFigure_map_joinSystem H hμ hc hcF hzero hT hℓ hχ hκh hB hS hJ hr hjf
    (fun x hx => (hW.regular x hx).1.mdifferentiableAt (by simp)) hdiff hR hCb
    (dR := datumData D (boundarySystem hJ hbd) (joinExponents _ Cb u v))
    (dC := fun i => datumData D (Cb i) (v i)) (datumData D ((P.system hh hB).map η he) u)
    (fun _ _ => rfl) (fun s => congrArg Arrow.mk ?_) (fun _ _ _ => rfl)
    (fun i s => congrArg Arrow.mk ?_)
  · refine h.trans (congrArg₂ _ rfl (iSup_congr fun i => ?_))
    exact congrArg (fun F => BordismFigure.map F (datumData D (Cb i) (v i)).innerFigure)
      (funext (hjβ i))
  · refine congrArg₂ (datumCoupon D) ?_ ?_
    · exact (congrArg (Sum.elim _ _) (hidx (.inl s))).symm
    · exact (congrArg (Sum.elim u fun y : Σ i, Fin (Cb i).card => v y.1 y.2)
        (hidx (.inl s))).symm
  · refine congrArg₂ (datumCoupon D) ?_ ?_
    · exact congrArg (Sum.elim _ _) (hidx (.inr ⟨i, s⟩))
    · exact congrArg (Sum.elim u fun y : Σ i, Fin (Cb i).card => v y.1 y.2)
        (hidx (.inr ⟨i, s⟩))

end FieldTheoryResults.Orbifold.IsLensFamily

end
