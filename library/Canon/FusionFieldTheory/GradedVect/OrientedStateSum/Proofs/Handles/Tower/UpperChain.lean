/-
The long side of a reversed chain below a regular level as the upper cell of a bordism.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Chain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.UpperComparison
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# The long side of a reversed chain as an upper cell

Let a bordism into the empty surface lie in space onto the points below a regular level zero of a
function. The long side of a chain of the graph of minus the function which begins at that level,
with one small radius, has the class of the upper cell of the bordism, up to the morphism of a path
at the source and an isomorphism at the target. A bordism out of the empty surface that lies so in
space gives such a bordism by reversing it and reflecting space in the last coordinate, when the
function is even in it.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_reflectedImmersion`: the reversed bordism in space.
* `FusionFieldTheory.Handles.Tower.exists_chainHom_comp_upperCell`: **the long side.**
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  BordismB HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {L : ClosedOrientedManifold 2} {T : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **The reversed bordism in space.** -/
theorem exists_reflectedImmersion {W : BordismB (ClosedOrientedManifold.empty 2) L}
    (heven : ∀ x y z, T !₂[x, y, -z] = T !₂[x, y, z])
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ)
    (hΦi : Function.Injective Φ) (hΦd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ (W.outEnd y)) = 0) :
    ∃ Φ' : W.carrier → EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ' ∧
      Function.Injective Φ' ∧ (∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ' w)) ∧
      (∀ w, W.reverse.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ' w) ∧
      range Φ' = {z | T z ≤ 0} ∧ (∀ y, T (Φ' (W.reverse.inEnd y)) = 0) ∧
      ∀ w : W.carrier, Φ' w = !₂[Φ w 0, Φ w 1, -Φ w 2] := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrArg (fun u => u (2 : Fin 3)) h
  let ρ := (Submodule.span ℝ {v})ᗮ.reflection
  have hρ : ∀ u, ρ u = !₂[u 0, u 1, -u 2] := fun u => by
    ext i
    simp only [ρ, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, v]
    fin_cases i <;> simp [EuclideanSpace.inner_single_left, two_smul]
  have hTρ : ∀ u, T (ρ u) = T u := fun u => by
    rw [hρ, heven]
    exact congrArg T (PiLp.ext fun i => by fin_cases i <;> rfl)
  let A := ρ.toContinuousLinearEquiv
  have hA : ∀ u, (Manifold.Orientation.euclidean 3).PreservesAt
      (-Manifold.Orientation.euclidean 3) A u :=
    Manifold.Orientation.euclidean_reverses_reflection v hv
  refine ⟨fun w => A (Φ w), A.toDiffeomorph.contMDiff.comp hΦ, A.injective.comp hΦi,
    fun w => ?_, fun (w : W.carrier) => ?_, ?_, fun y => (hTρ _).trans (hend y), fun w => hρ _⟩
  · have h := mfderiv_comp w (A.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (hΦ.mdifferentiableAt (by simp) (x := w))
    exact (congrArg (fun F => Bijective (DFunLike.coe F)) h).mpr
      (((A.toDiffeomorph.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv
        (by simp)).bijective.comp (hΦd w))
  · have h := ((hA (Φ w)).comp (hΦo w) (A.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (hΦ.mdifferentiableAt (by simp))).neg
    rw [Manifold.Orientation.neg_neg] at h
    exact h
  · ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (hTρ _).trans_le (hrange.le (mem_range_self w))
    · intro hz
      obtain ⟨w, hw⟩ := hrange.ge (show T (A.symm z) ≤ 0 by
        rw [← hTρ (A.symm z)]
        exact (congrArg T (A.apply_symm_apply z)).trans_le hz)
      exact ⟨w, (congrArg A hw).trans (A.apply_symm_apply z)⟩

variable {V : BordismB L (ClosedOrientedManifold.empty 2)}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {R : ℕ} {e : L.carrier → (Fin R → ℝ) × (Fin 2 → ℝ)}
  {g : L.carrier → X} {A : ∀ y, ((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {z₀ : (closedCells 2 (n := 1) (oriented E)).Obj}

/-- **The long side.** See the module's doc. -/
theorem exists_chainHom_comp_upperCell
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {b : hoCat.mk z₀ ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 2))}
    (hb : IsUpperCell φ e g A (Hom.mk V) b)
    (hT : ContDiff ℝ ∞ T) {η : ℝ} (hη : 0 < η) (hK : IsCompact {z | T z ≤ η})
    (hside : ∀ z, T z ≤ η → |z 0| < 2 ∧ |z 1| < 2) (hreg : ∀ z, T z = 0 → fderiv ℝ T z ≠ 0)
    {Φ : V.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ)
    (hΦi : Function.Injective Φ) (hΦd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, V.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ (V.inEnd y)) = 0)
    (ef : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (he : ∀ z, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(ef z).proj, (ef z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨y.proj, y.vec i⟩) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {m : ℕ} {ts : Fin (m + 1) → ℝ} {r : ℝ} {hts : Monotone ts} (hr : 0 < r),
      r ≤ ρ → ts 0 = 0 → r < ts (Fin.last m) - r →
      (∀ z, T z ≤ η → r - ts (Fin.last m) < T z) →
      ∀ {t : (((oriented E).obj (1 : ℕ)).obj
          (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
        (e₁ : C({z // ts 0 - r < -T z ∧ -T z < ts (Fin.last m) + r}, OrthonormalFrameB 3 E)),
      t.1.1 = chainIntervals ts hts hr → t.1.2 0 = heightGraph (fun z => -T z) e₁ →
      (∀ z h, e₁ ⟨z, h⟩ = ef z) →
      ∀ (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
          ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
        {x₀ y₀ : (closedCells 2 (n := 1) (oriented E)).Obj} {a₀ : hoCat.mk x₀ ⟶ hoCat.mk y₀},
      (∃ hs ht, a₀ = loopedHom (chainFace (SimplexCategory.mkOfLe 0 (Fin.last m) (Fin.zero_le _)) t)
        (h.map_loopIndexMap _) hs ht) →
      ∃ (α : hoCat.mk y₀ ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 2)))
        (β : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1)))
        (hβ₀ : intervalVertex 0 ≫ β = SSet.const x₀) (hβ₁ : intervalVertex 1 ≫ β = SSet.const z₀)
        (R' : ℕ) (K : (Fin 1 → ℝ) → ℝ × L.carrier → (Fin R' → ℝ) × (Fin 3 → ℝ))
        (γ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (c : ℝ)
        (Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsIso α ∧ pathHom β hβ₀ hβ₁ ≫ b = a₀ ≫ α ∧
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
          extendZeroProd 1 3
            (levelCoords (fun z => -T z) (Θ (-(c * u)) (Φ (V.inEnd y))))) ∧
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
              (levelCoords (fun z => -T z) (Θ (-(r * (2 * v - 1))) (Φ (V.inEnd y)))) ∧
            extendZeroProd R' 3 (J (fun _ => 1) (y, v)) =
              extendZeroProd R 3 (withHeight R (e y, v - 1 / 2)) := by
  obtain ⟨ρ, hρ, hcomp⟩ :=
    exists_loopedHom_comp_upperCell hφ hb hT hη hK hside hreg hΦ hΦi hΦd hΦo hrange hend ef he
  refine ⟨min ρ η, lt_min hρ hη, fun {m ts r hts} hr hrρ hfirst hs0 hbelow {t} e₁ htI htG he₁ h
    {x₀ y₀ a₀} ha₀ => ?_⟩
  obtain ⟨hs, ht, rfl⟩ := ha₀
  have hrη : r ≤ η := hrρ.trans (min_le_right _ _)
  have hmono : Monotone ![0, ts (Fin.last m)] := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    exact hfirst ▸ hts (Fin.zero_le (Fin.last m))
  let f := SimplexCategory.mkOfLe (0 : Fin (m + 1)) (Fin.last m) (Fin.zero_le _)
  refine hcomp (q := chainFace f t) hr (hrρ.trans (min_le_left _ _)) hs0 hbelow e₁
    (fun z => by rw [hfirst, zero_sub]) he₁ (hts := hmono) ?_ ?_ _ hs ht
  · show (fun i => (t.1.1 i).reindex ((loopedMap f) i).toOrderHom) = _
    rw [htI]
    funext i
    fin_cases i <;>
      refine IntSimplex.ext (funext₂ fun b _ => ?_) (funext₂ fun b _ => ?_) <;>
      fin_cases b <;>
      first
        | rfl
        | exact congrArg (· - r) hfirst
        | exact congrArg (· + r) hfirst
  · show t.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun i =>
        (t.1.1 i).reindex ((loopedMap f) i).toOrderHom} = _
    rw [htI, htG]
    refine inter_eq_left.2 ?_
    rintro w ⟨⟨z, hz⟩, u, rfl⟩ i
    obtain ⟨h0, h1⟩ := hside z (by linarith [hz.1])
    rw [abs_lt] at h0 h1
    fin_cases i
    · exact ⟨show -4 - r < z 1 by linarith [h1.1], show z 1 < 4 + r by linarith [h1.2]⟩
    · exact ⟨show -4 - r < z 0 by linarith [h0.1], show z 0 < 4 + r by linarith [h0.2]⟩
    · exact ⟨show ts 0 - r < -T z from hz.1, show -T z < ts (Fin.last m) + r from hz.2⟩

end FusionFieldTheory.Handles.Tower
