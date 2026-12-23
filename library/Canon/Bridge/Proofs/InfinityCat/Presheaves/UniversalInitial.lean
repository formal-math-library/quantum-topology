import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Universal arrows are initial elements

Let `X` be the base change along `G : D ⟶ S` of the slice of `S` under an object `s` and `x` a
vertex of `X` over `d`, so an arrow `η : s ⟶ G d`.  If `η` is universal then `x` is initial: over
`y` the arrows out of `x` map to those of `X` by the comparison map `Map(d, y) ⟶ Map(s, G y)` up
to homotopy, so the slice under `x` is fibrewise equivalent to `X`, and its identity is initial.

See more: Lurie, *Higher topos theory*, Proposition 4.4.4.5.

## Main results

* `InfinityCat.isStronglyInitial_of_isUniversalArrow`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd)

universe u

noncomputable section

namespace InfinityCat

open MapSpace

variable {X D S : SSet.{u}} [SSet.Quasicategory D] [SSet.Quasicategory S]

/-- A universal arrow to `G` is an initial vertex of the base change along `G` of the slice. -/
theorem isStronglyInitial_of_isUniversalArrow {q : X ⟶ D} {G : D ⟶ S} {s : S _⦋0⦌}
    {t : X ⟶ altSlice (SSet.const s : Δ[0] ⟶ S)} (sq : IsPullback t q (altSlice.forget _) G)
    {x : X _⦋0⦌} {η : SSet.Edge s (G.app _ (q.app _ x))}
    (hη : η.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ altSlice.family t))
    (hu : IsUniversalArrow G η) : IsStronglyInitial x := by
  have hq : SSet.leftFibrations q :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq
      (altSlice.leftFibrations_forget _)
  have := hq.innerFibration
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration q
  let w : altSlice (SSet.const x : Δ[0] ⟶ X) ⟶ X := altSlice.forget _
  have hA : SSet.leftFibrations (w ≫ q) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u}.rlp _ _
      (altSlice.leftFibrations_forget _) hq
  let e := altSlice.coconeVertexOf (p := (SSet.const x : Δ[0] ⟶ X)) (SSet.const x) x
    (SSet.comp_const _ _) (SSet.comp_const _ _)
  have he : w.app _ e = x := SSet.yonedaEquiv_const x
  rw [← he]
  refine (SSet.leftFibrations.isStronglyInitial_app_iff hA hq w rfl (fun a ↦ ?_) e).2
    (HomInitial.isStronglyInitial_identity x)
  obtain ⟨y, rfl⟩ : ∃ y : D _⦋0⦌, a = SSet.const y :=
    ⟨SSet.yonedaEquiv a, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨ψ, hψ, χ, hχ, hkey⟩ := exists_projections sq hη y
  obtain ⟨φ, hφ, hφ'⟩ := hu y
  have hψφ : HigherCat.IsWeakEquivalence (ψ ≫ φ) :=
    (HigherCat.isWeakEquivalence_of_rlp_monomorphisms hψ).comp <| by
      obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hφ'
      exact HigherCat.isWeakEquivalence_of_homotopyInverse φ g
        (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (HigherCat.HomotopyClass.mk_eq_of_homotopy H')
  obtain ⟨K⟩ := (nonempty_homotopy_iff (ψ ≫ φ) χ).2 (hkey φ hφ)
  have hχ' : HigherCat.IsWeakEquivalence χ :=
    hψφ.of_homotopyClass_eq (HigherCat.HomotopyClass.mk_eq_of_homotopy K)
  -- the fibre of `X` over `y` is the mapping space
  let F := pullback q (SSet.const y : Δ[0] ⟶ D)
  have hF : pullback.fst q (SSet.const y : Δ[0] ⟶ D) ≫ q = SSet.const y :=
    pullback.condition.trans (SSet.comp_const _ _)
  obtain ⟨ν, hν⟩ := exists_family_eq (a := s) (b := G.app _ y)
    (altSlice.family (pullback.fst q (SSet.const y : Δ[0] ⟶ D) ≫ t)) (altSlice.ι₀_family _)
    (by rw [altSlice.ι₁_family, Category.assoc, sq.w, reassoc_of% hF, SSet.const_comp])
  obtain ⟨r, hr⟩ := altSlice.exists_family_eq (mapSpaceEval S s (G.app _ y)) MapSpace.ι₀_eval
  have hrG : r ≫ altSlice.forget _ = SSet.const y ≫ G := by
    rw [← altSlice.ι₁_family, hr, MapSpace.ι₁_eval, SSet.const_comp]
  let ρ : SSet.mapSpace S s (G.app _ y) ⟶ F :=
    pullback.lift (sq.lift r (SSet.const y) hrG) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((sq.lift_snd _ _ _).trans (SSet.comp_const _ _).symm)
  have hρ : ρ ≫ pullback.fst q _ ≫ t = r := by
    rw [pullback.lift_fst_assoc, sq.lift_fst]
  have hfam {A : SSet.{u}} (b : A ⟶ SSet.mapSpace S s (G.app _ y)) :
      altSlice.family (b ≫ r) = family b := by
    rw [altSlice.family_comp, hr]; rfl
  have : IsIso ν := ⟨ρ, pullback.hom_ext (sq.hom_ext (altSlice.family_injective (by
      simp only [Category.assoc, Category.id_comp]
      rw [hρ, hfam, hν])) (by
      simp only [Category.assoc, Category.id_comp, pullback.condition, ρ, SSet.comp_const]))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    family_injective (by
      rw [family_comp, hν, ← altSlice.family_comp, hρ, ← Category.id_comp r, hfam])⟩
  have hwν : SSet.leftFibrations.onFibre w rfl (SSet.const y) ≫ ν = χ := family_injective (by
    rw [family_comp, hν, ← altSlice.family_comp, SSet.leftFibrations.onFibre_fst_assoc, hχ])
  exact (HigherCat.isWeakEquivalence_of_isIso ν).of_comp_right (hwν ▸ hχ')

end InfinityCat
