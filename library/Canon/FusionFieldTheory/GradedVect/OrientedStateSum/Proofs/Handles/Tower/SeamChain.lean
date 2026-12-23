/-
The long side of a chain below a regular level as the lower cell of a bordism.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Chain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SeamComparison

/-!
# The long side of a chain as a lower cell

Let a bordism out of the empty surface lie in space onto the points below a regular level zero of
a function. The long side of a chain of the graph of the function which ends at that level, with
one small radius, has the class of the lower cell of the bordism, up to an isomorphism at the
source and the morphism of a path at the target, which is the path of a band.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_chainHom_comp_lowerCell`: **the long side.**
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  BordismB HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {L : ClosedOrientedManifold 2} {W : BordismB (ClosedOrientedManifold.empty 2) L}
  {T : EuclideanSpace ℝ (Fin 3) → ℝ}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {R : ℕ} {e : L.carrier → (Fin R → ℝ) × (Fin 2 → ℝ)}
  {g : L.carrier → X} {A : ∀ y, ((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {z₁ : (closedCells 2 (n := 1) (oriented E)).Obj}

/-- **The long side.** See the module's doc. -/
theorem exists_chainHom_comp_lowerCell
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {a : hoCat.mk (unitObject (oriented E) (seamUnit E 0)) ⟶ hoCat.mk z₁}
    (ha : IsLowerCell φ e g A (Hom.mk W) a)
    (hT : ContDiff ℝ ∞ T) {η : ℝ} (hη : 0 < η) (hK : IsCompact {z | T z ≤ η})
    (hside : ∀ z, T z ≤ η → |z 0| < 2 ∧ |z 1| < 2) (hreg : ∀ z, T z = 0 → fderiv ℝ T z ≠ 0)
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ)
    (hΦi : Function.Injective Φ) (hΦd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ (W.outEnd y)) = 0)
    (ef : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (he : ∀ z, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(ef z).proj, (ef z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨y.proj, y.vec i⟩) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {m : ℕ} {ts : Fin (m + 1) → ℝ} {r : ℝ} {hts : Monotone ts} (hr : 0 < r),
      r ≤ ρ → ts (Fin.last m) = 0 → ts 0 + r < -r → (∀ z, T z ≤ η → ts 0 + r < T z) →
      ∀ {t : (((oriented E).obj (1 : ℕ)).obj
          (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
        (e₁ : C({z // ts 0 - r < T z ∧ T z < ts (Fin.last m) + r}, OrthonormalFrameB 3 E)),
      t.1.1 = chainIntervals ts hts hr → t.1.2 0 = heightGraph T e₁ →
      (∀ z h, e₁ ⟨z, h⟩ = ef z) →
      ∀ (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
          ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
        {x₀ y₀ : (closedCells 2 (n := 1) (oriented E)).Obj} {a₀ : hoCat.mk x₀ ⟶ hoCat.mk y₀},
      (∃ hs ht, a₀ = loopedHom (chainFace (SimplexCategory.mkOfLe 0 (Fin.last m) (Fin.zero_le _)) t)
        (h.map_loopIndexMap _) hs ht) →
      ∃ (α : hoCat.mk x₀ ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 0)))
        (β : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1)))
        (hβ₀ : intervalVertex 0 ≫ β = SSet.const y₀) (hβ₁ : intervalVertex 1 ≫ β = SSet.const z₁)
        (R' : ℕ) (K : (Fin 1 → ℝ) → ℝ × L.carrier → (Fin R' → ℝ) × (Fin 3 → ℝ))
        (γ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (c : ℝ)
        (Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsIso α ∧ a₀ ≫ pathHom β hβ₀ hβ₁ = α ≫ a ∧
        β ≫ closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) =
          SSet.yonedaEquiv.symm γ ∧
        (∀ hu, β = familyLift 2 (n := 1) (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm γ) hu) ∧
        ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
          𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) ∞
          (fun p : (Fin 1 → ℝ) × (ℝ × L.carrier) => K p.1 p.2) ∧
        (∀ τ, Function.Injective (K τ)) ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0) =
          (fun p => (familyPoint K p).toInf) ''
            {p | abs p.2.1 < 2 / 3 ∧ (familyPoint K p).2 ∈ boxFamily γ.1.1} ∧
        (∀ z, Θ 0 z = z) ∧
        (∀ (u : ℝ) y, abs u < 2 / 3 → extendZeroProd R' 3 (K (fun _ => 0) (u, y)) =
          extendZeroProd 1 3 (levelCoords T (Θ (c * u) (Φ (W.outEnd y))))) ∧
        (∀ (u : ℝ) y, abs u ≤ 3 / 4 →
          extendZeroProd R' 3 (K (fun _ => 1) (u, y)) =
            extendZeroProd R 3 (withHeight R (e y, u))) ∧
        (∃ δ : ℝ, c < δ ∧ δ < η ∧
          ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) ∧
          (∀ u v z, Θ (u + v) z = Θ u (Θ v z)) ∧
          (∀ u z, abs (T z) < δ → abs (T z + u) < δ → T (Θ u z) = T z + u) ∧
          ∀ z, abs (T z) < δ → fderiv ℝ T z ≠ 0) ∧ 4 * r ≤ c ∧
        ∃ (J : (Fin 1 → ℝ) → L.carrier × ℝ → (Fin R' → ℝ) × (Fin 3 → ℝ))
          (g' : (Fin 1 → ℝ) × (L.carrier × ℝ) → X)
          (A' : ∀ p, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' p)),
          IsBand φ L.orientation γ.1.1 J g' A' ∧ γ.1.2 0 = bandGraph J g' A' ∧
          ∀ (y : L.carrier) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
            extendZeroProd R' 3 (J (fun _ => 0) (y, v)) = extendZeroProd 1 3
              (levelCoords T (Θ (r * (2 * v - 1)) (Φ (W.outEnd y)))) ∧
            extendZeroProd R' 3 (J (fun _ => 1) (y, v)) =
              extendZeroProd R 3 (withHeight R (e y, v - 1 / 2)) := by
  obtain ⟨ρ, hρ, hcomp⟩ :=
    exists_loopedHom_comp_lowerCell hφ ha hT hη hK hside hreg hΦ hΦi hΦd hΦo hrange hend ef he
  refine ⟨min ρ η, lt_min hρ hη, fun {m ts r hts} hr hrρ hlast hs0 hbelow {t} e₁ htI htG he₁ h
    {x₀ y₀ a₀} ha₀ => ?_⟩
  obtain ⟨hs, ht, rfl⟩ := ha₀
  have hrη : r ≤ η := hrρ.trans (min_le_right _ _)
  have hmono : Monotone ![ts 0, 0] := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    exact hlast ▸ hts (Fin.zero_le (Fin.last m))
  let f := SimplexCategory.mkOfLe (0 : Fin (m + 1)) (Fin.last m) (Fin.zero_le _)
  refine hcomp (q := chainFace f t) hr (hrρ.trans (min_le_left _ _)) hs0 hbelow e₁
    (fun z => by rw [hlast, zero_add]) he₁ (hts := hmono) ?_ ?_ _ hs ht
  · show (fun i => (t.1.1 i).reindex ((loopedMap f) i).toOrderHom) = _
    rw [htI]
    funext i
    fin_cases i <;>
      refine IntSimplex.ext (funext₂ fun b _ => ?_) (funext₂ fun b _ => ?_) <;>
      fin_cases b <;>
      first
        | rfl
        | exact congrArg (· - r) hlast
        | exact congrArg (· + r) hlast
  · show t.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun i =>
        (t.1.1 i).reindex ((loopedMap f) i).toOrderHom} = _
    rw [htI, htG]
    refine inter_eq_left.2 ?_
    rintro w ⟨⟨z, hz⟩, u, rfl⟩ i
    obtain ⟨h0, h1⟩ := hside z (by linarith [hz.2])
    rw [abs_lt] at h0 h1
    fin_cases i
    · exact ⟨show -4 - r < z 1 by linarith [h1.1], show z 1 < 4 + r by linarith [h1.2]⟩
    · exact ⟨show -4 - r < z 0 by linarith [h0.1], show z 0 < 4 + r by linarith [h0.2]⟩
    · exact ⟨show ts 0 - r < T z from hz.1, show T z < ts (Fin.last m) + r from hz.2⟩

end FusionFieldTheory.Handles.Tower
