/-
The graph of minus a function below a regular level as the upper cell of a bordism.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SeamComparison
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.UpperImage
import Canon.Lemmas.Bordism.Reverse

/-!
# The part below a regular level of space as an upper cell

Let a bordism into the empty surface lie in space, preserving orientation, onto the points below a
regular level zero of a function. Then for all small radii the graph of minus the function over
one step, from the level zero to above all those points, has the class of the upper cell of the
bordism, up to the morphism of a path at the source and an isomorphism at the target; the path
carries the end of the bordism as it lies in space to the embedded surface. The bordism reversed
is a bordism out of the empty surface, and the flow and the image of the lower cell apply to it.
The path is that of a band over the surface.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_upperLevelImage`: the flow and the upper part in space.
* `FusionFieldTheory.Handles.Tower.exists_loopedHom_comp_upperCell`: **the comparison.**
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  BordismB HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {L : ClosedOrientedManifold 2} {V : BordismB L (ClosedOrientedManifold.empty 2)}
  {T : EuclideanSpace ℝ (Fin 3) → ℝ}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {r : ℕ} {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {g : L.carrier → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {x : (closedCells 2 (n := 1) (oriented E)).Obj}

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- **The upper part in space.** When a bordism into the empty surface lies in space onto the
points below a regular level, a gluing with its reverse on which a function is the coordinate of
the collar round the seam maps, above `-3 / 4` of that function, into space preserving orientation,
so that on the collar the coordinate goes down along a flow across the level at a constant
speed. -/
theorem exists_upperLevelImage {D : BordismB (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)}
    {a₁ : V.reverse.carrier → D.carrier} {a₂ : V.carrier → D.carrier}
    (hA : IsGluing V.reverse V D a₁ a₂) {f : D.carrier → ℝ} (hr₂ : range a₂ = {y | 0 ≤ f y})
    (hjb : ∀ p : ℝ × L.carrier, abs p.1 ≤ 1 → f (bicollar V.reverse V a₁ a₂ p) = p.1)
    (hjo : ∀ m, abs (f m) < 1 →
      ∃ p : ℝ × L.carrier, abs p.1 < 1 ∧ bicollar V.reverse V a₁ a₂ p = m)
    (hT : ContDiff ℝ ∞ T) {η : ℝ} (hη : 0 < η) (hK : IsCompact {z | T z ≤ η})
    (hreg : ∀ z, T z = 0 → fderiv ℝ T z ≠ 0)
    {Φ : V.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ)
    (hΦi : Function.Injective Φ) (hΦd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, V.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ (V.inEnd y)) = 0) :
    ∃ (δ c : ℝ) (Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Ψ : D.carrier → EuclideanSpace ℝ (Fin 3)), 0 < c ∧ c < δ ∧ δ < η ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) ∧ (∀ z, Θ 0 z = z) ∧
      (∀ u v z, Θ (u + v) z = Θ u (Θ v z)) ∧
      (∀ u z, abs (T z) < δ → abs (T z + u) < δ → T (Θ u z) = T z + u) ∧
      (∀ m, -(3 / 4) < f m → ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ m ∧
        Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ m) ∧
        D.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Ψ m) ∧
      InjOn Ψ {m | -(3 / 4) < f m} ∧
      (∀ z, T z < c * (3 / 4) → ∃ m, -(3 / 4) < f m ∧ Ψ m = z) ∧
      (∀ m, abs (f m) < 3 / 4 → T (Ψ m) = -(c * f m)) ∧
      (∀ m, 3 / 4 ≤ f m → T (Ψ m) ≤ -(c * (3 / 4))) ∧
      ∀ (u : ℝ) y, u ≤ 1 →
        Ψ (bicollar V.reverse V a₁ a₂ (u, y)) = Θ (-(c * u)) (Φ (V.inEnd y)) := by
  obtain ⟨δ, Θ, hδ, hδη, hΘ, hΘ0, hΘadd, hΘT⟩ := exists_levelFlow hT (c := 0) hη
    (hK.of_isClosed_subset (isClosed_Icc.preimage hT.continuous)
      fun z hz => (zero_add η ▸ hz.2 : T z ≤ η))
    hreg
  simp only [sub_zero] at hΘT
  obtain ⟨χ, c, hc, hcδ, hχs, hχi, hχr, hχd, hχo, hχc⟩ := exists_adapted_immersion
    (W := V.reverse) hΦ hΦi hΦd (o := -Manifold.Orientation.euclidean 3)
    (fun w => Manifold.Orientation.preservesAt_neg_neg_iff.2 (hΦo w))
    hT hδ hΘ hΘ0 hΘadd hΘT hend fun z hz => hrange.ge hz.2
  have hχe : ∀ y, χ (V.reverse.outEnd y) = Φ (V.inEnd y) := fun y => by
    refine (hχc (Manifold.halfLineMk 0, y) ?_).trans ?_
    · rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact zero_le_one
    · rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, mul_zero, neg_zero, hΘ0]
      rfl
  have hχend : ∀ y, T (χ (V.reverse.outEnd y)) = 0 := fun y => by rw [hχe]; exact hend y
  have hχrange : range χ = {z | T z ≤ 0} := hχr.trans hrange
  let β₀ := bicollar V.reverse V a₁ a₂
  have hbc : ∀ p : ℝ × L.carrier,
      bicollar V.reverse V.reverse.reverse a₂ a₁ p = β₀ (-p.1, p.2) := fun p =>
    hA.bicollar_swap p
  have hfb : ∀ p : ℝ × L.carrier, abs p.1 ≤ 1 →
      -f (bicollar V.reverse V.reverse.reverse a₂ a₁ p) = p.1 := fun p hp => by
    refine (congrArg (fun m => -f m) (hbc p)).trans ?_
    show -f (β₀ (-p.1, p.2)) = p.1
    rw [hjb (-p.1, p.2) ((abs_neg p.1).trans_le hp), neg_neg]
  have hfo : ∀ m, abs (-f m) < 1 → ∃ p : ℝ × L.carrier, abs p.1 < 1 ∧
      bicollar V.reverse V.reverse.reverse a₂ a₁ p = m := fun m hm => by
    rw [abs_neg] at hm
    obtain ⟨⟨u, y⟩, hp, hpm⟩ := hjo m hm
    refine ⟨(-u, y), (abs_neg u).trans_lt hp, (hbc _).trans ?_⟩
    show β₀ (- -u, y) = m
    rw [neg_neg]
    exact hpm
  have hr : range a₂ = {m | -f m ≤ 0} := by simpa using hr₂
  obtain ⟨Ψ, hΨ, hΨi, -, hΨb, hΨs, hband, hlow⟩ :=
    exists_levelImage (A := D.reverse) hA.reverse (f := fun m => -f m) hr hfb hfo
      hχs hχi hχrange hχd hχo hc hcδ
      (fun p hp => (hχc p hp).trans (congrArg (Θ _) (hχe p.2).symm))
      hT hΘ hΘ0 hΘadd hΘT hχend fun z hz => exists_eq_outEnd hreg hχs hχd hχrange hz
  have hlt : ∀ {m : D.carrier}, -(3 / 4) < f m → -f m < 3 / 4 := fun hm => by linarith
  refine ⟨δ, c, Θ, Ψ, hc, hcδ, hδη, hΘ, hΘ0, hΘadd, hΘT,
    fun m hm => ⟨(hΨ m (hlt hm)).1, (hΨ m (hlt hm)).2.1,
      Manifold.Orientation.preservesAt_neg_neg_iff.1 (hΨ m (hlt hm)).2.2⟩,
    hΨi.mono fun m hm => hlt hm,
    fun z hz => (hΨs z hz).imp fun m hm => ⟨by linarith [hm.1], hm.2⟩,
    fun m hm => (hband m (by rwa [abs_neg])).trans (mul_neg _ _),
    fun m hm => hlow m (neg_le_neg hm), fun u y hu => ?_⟩
  have h2 : bicollar V.reverse V.reverse.reverse a₂ a₁ (-u, y) = β₀ (u, y) :=
    (hbc (-u, y)).trans (congrArg (fun w => β₀ (w, y)) (neg_neg u))
  refine (congrArg Ψ h2.symm).trans ((hΨb (-u, y) (neg_le_neg hu)).trans ?_)
  exact (congrArg (Θ (c * -u)) (hχe y)).trans
    (congrArg (fun w => Θ w (Φ (V.inEnd y))) (mul_neg c u))

/-- **The comparison.** See the module's doc. -/
theorem exists_loopedHom_comp_upperCell
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {b : hoCat.mk x ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 2))}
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
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {s ε : ℝ} (hε : 0 < ε), ε ≤ ρ → ε < s - ε →
      (∀ z, T z ≤ η → ε - s < T z) →
      ∀ {P : EuclideanSpace ℝ (Fin 3) → Prop} (e₁ : C(Subtype P, OrthonormalFrameB 3 E)),
      (∀ z, P z ↔ -ε < -T z ∧ -T z < s + ε) → (∀ z h, e₁ ⟨z, h⟩ = ef z) →
      ∀ {hts : Monotone ![0, s]}
        {q : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌},
      q.1.1 = chainIntervals ![0, s] hts hε → q.1.2 0 = heightGraph (fun z => -T z) e₁ →
      ∀ (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
          ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
        {x₀ y₀ : (closedCells 2 (n := 1) (oriented E)).Obj}
        (hs : edgeSource (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋1⦌ q h) = (closedCells 2 (n := 1) (oriented E)).objZero x₀)
        (ht : edgeTarget (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋1⦌ q h) = (closedCells 2 (n := 1) (oriented E)).objZero y₀),
      ∃ (α : hoCat.mk y₀ ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 2)))
        (β : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1)))
        (hβ₀ : intervalVertex 0 ≫ β = SSet.const x₀) (hβ₁ : intervalVertex 1 ≫ β = SSet.const x)
        (R : ℕ) (K : (Fin 1 → ℝ) → ℝ × L.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
        (γ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (c : ℝ)
        (Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsIso α ∧ pathHom β hβ₀ hβ₁ ≫ b = loopedHom q h hs ht ≫ α ∧
        β ≫ closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) =
          SSet.yonedaEquiv.symm γ ∧
        (∀ hu, β = familyLift 2 (n := 1) (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm γ) hu) ∧
        ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
          𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
          (fun p : (Fin 1 → ℝ) × (ℝ × L.carrier) => K p.1 p.2) ∧
        (∀ τ, Function.Injective (K τ)) ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0) =
          (fun p => (familyPoint K p).toInf) ''
            {p | abs p.2.1 < 2 / 3 ∧ (familyPoint K p).2 ∈ boxFamily γ.1.1} ∧
        (∀ z, Θ 0 z = z) ∧
        (∀ (u : ℝ) y, abs u < 2 / 3 → extendZeroProd R 3 (K (fun _ => 0) (u, y)) =
          extendZeroProd 1 3
            (levelCoords (fun z => -T z) (Θ (-(c * u)) (Φ (V.inEnd y))))) ∧
        (∀ (u : ℝ) y, abs u ≤ 3 / 4 →
          extendZeroProd R 3 (K (fun _ => 1) (u, y)) =
            extendZeroProd r 3 (withHeight r (e y, u))) ∧
        (∃ δ : ℝ, c < δ ∧ δ < η ∧
          ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) ∧
          (∀ u v z, Θ (u + v) z = Θ u (Θ v z)) ∧
          (∀ u z, abs (T z) < δ → abs (T z + u) < δ → T (Θ u z) = T z + u) ∧
          ∀ z, abs (T z) < δ → fderiv ℝ T z ≠ 0) ∧ 4 * ε ≤ c ∧
        ∃ (J : (Fin 1 → ℝ) → L.carrier × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ))
          (g' : (Fin 1 → ℝ) × (L.carrier × ℝ) → X)
          (A' : ∀ p, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' p)),
          IsBand φ L.orientation γ.1.1 J g' A' ∧ γ.1.2 0 = bandGraph J g' A' ∧
          ∀ (y : L.carrier) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
            extendZeroProd R 3 (J (fun _ => 0) (y, v)) = extendZeroProd 1 3
              (levelCoords (fun z => -T z) (Θ (-(ε * (2 * v - 1))) (Φ (V.inEnd y)))) ∧
            extendZeroProd R 3 (J (fun _ => 1) (y, v)) =
              extendZeroProd r 3 (withHeight r (e y, v - 1 / 2)) := by
  classical
  obtain ⟨V', D, a₁, a₂, R', j, σ, t, h', hs', ht', hV', hA, hr₂, hσ, ⟨htI, htG⟩, rfl⟩ := hb
  obtain ⟨⟨hj, hji, hjd⟩, hjc, ⟨-, hσM⟩, hσp, ⟨hjb, hjo, hje, -⟩, -⟩ := hσ
  obtain ⟨ψ, hψo, ⟨δψ, hδψ, hψc⟩, -⟩ := BordismB.Hom.mk_eq_mk_iff.1 hV'
  -- the bordism in space, the flow and the image
  have hψe : ∀ y, ψ (V'.inEnd y) = V.inEnd y := fun y =>
    hψc (Manifold.halfLineMk 0, y) (lt_of_eq_of_lt (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hδψ)
  obtain ⟨δ, c, Θ, Ψ, hc, hcδ, hδη, hΘ, hΘ0, hΘadd, hΘT, hΨ, hΨi, hΨs, hΨT, hhigh, hΨb⟩ :=
    exists_upperLevelImage (V := V') hA (f := fun m => (j m).2 2) hr₂ hjb hjo hT hη hK hreg
      (Φ := Φ ∘ ψ) (hΦ.comp ψ.contMDiff) (hΦi.comp ψ.injective)
      (fun w => by
        rw [show mfderiv (𝓡∂ 3) (𝓡 3) (Φ ∘ ψ) w = _ from mfderiv_comp w
          (hΦ.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp))]
        exact (hΦd _).comp
          ((ψ.isLocalDiffeomorph w).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (fun w => (hΦo _).comp (hψo w)
        (hΦ.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp)))
      ((ψ.surjective.range_comp Φ).trans hrange)
      fun y => by rw [comp_apply, hψe]; exact hend y
  let β₀ := bicollar V'.reverse V' a₁ a₂
  have hΨβ : ∀ (u : ℝ) y, u ≤ 1 → Ψ (β₀ (u, y)) = Θ (-(c * u)) (Φ (V.inEnd y)) := fun u y hu =>
    (hΨb u y hu).trans (congrArg (fun w => Θ _ (Φ w)) (hψe y))
  have hcη : c ≤ η := (hcδ.trans hδη).le
  refine ⟨min (c / 4) (1 / 4), lt_min (by positivity) (by norm_num),
    fun {s ε} hε hερ hs0 hbelow {P} e₁ hP he₁ {hts q} hqI hqG h {x₀ y₀} hs ht => ?_⟩
  obtain ⟨R, J, U, γ, hav, hγ₀, hγ₁, hsupp, ⟨hKU, h1R, hR'R⟩, ⟨hJ, hJi⟩, hmid, hJ0, hJ1, hJband,
      hJd, hJbdd, hJside, hγI, gF, AF, hF⟩ :=
    exists_upperSeamPath hφ D.orientation hj hji hjd hjc
      (fun m hm => by
        obtain ⟨p, hp, rfl⟩ := hjo m (hm.trans (by norm_num))
        exact exists_mfderiv_height_ne_zero hA.isLocalDiffeomorph_bicollar hj hjb hp)
      hσM hσp htI htG hT hc hε (hερ.trans (min_le_right _ _)) (hερ.trans (min_le_left _ _)) hs0
      (fun z hz => hbelow z (hz.trans hcη))
      (hK.of_isClosed_subset (isClosed_le hT.continuous continuous_const)
        fun z hz => (le_trans hz hcη : T z ≤ η))
      (fun z hz => hside z (hz.trans hcη))
      hΨ hΨi hΨs hΨT hhigh ef he e₁ hP he₁ hqI hqG
  -- the square
  have hσ₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm γ = SSet.const q := by
    rw [← hγ₀, intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hσ₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm γ =
      SSet.const (seamFace (SimplexCategory.δ (0 : Fin 3)) t) := by
    rw [← hγ₁, intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hu := AvoidsIntervals.hasUnitFaceFamily (k := 2) (m := 1)
    (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) hav
  obtain ⟨α, β, hα₀, hα₁, hβ₀, hβ₁, hαc, -, hαl, -, hsq⟩ :=
    exists_loopedHom_comp_pathHom (oriented E) (SSet.yonedaEquiv.symm γ) hσ₀ hσ₁ hu h h'
      (objZero_injective _ (hs.symm.trans (loopedCell_end (oriented E) 0 q h)))
      (objZero_injective _ (ht.symm.trans (loopedCell_end (oriented E) 1 q h)))
      (objZero_injective _ (hs'.symm.trans (loopedCell_end (oriented E) 0 _ h')))
      (objZero_injective _ (ht'.symm.trans (loopedCell_end (oriented E) 1 _ h'))) hs ht hs' ht'
  have hiso := isIso_pathHom (X := closedCells 2 (n := 1) (oriented E)) β hβ₀ hβ₁
  let γ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌ :=
    (((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op).app (op ⦋1⦌) γ
  have hγ' : SSet.yonedaEquiv.symm γ ≫ ((oriented E).obj (1 : ℕ)).map
      (loopIndexMap 2 (endIndex 0)).op = SSet.yonedaEquiv.symm γ' :=
    SSet.yonedaEquiv.injective (by
      simp only [SSet.yonedaEquiv_comp, γ']
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hK0 : ∀ (u : ℝ) y, abs u < 2 / 3 → extendZeroProd R 3 (J (fun _ => 0) (β₀ (u, y))) =
      extendZeroProd 1 3
        (levelCoords (fun z => -T z) (Θ (-(c * u)) (Φ (V.inEnd y)))) := fun u y hu => by
    have hf : (j (β₀ (u, y))).2 2 = u := hjb (u, y) (hu.le.trans (by norm_num))
    have hb := hΨβ u y (abs_le.1 (hu.le.trans (by norm_num))).2
    rw [hJ0 _ (hKU (show -(2 / 3) ≤ (j (β₀ (u, y))).2 2 by
      rw [hf]; linarith [(abs_lt.1 hu).1])), extendZeroProd_padProd h1R, hb]
  have hK1 : ∀ (u : ℝ) y, abs u ≤ 3 / 4 → extendZeroProd R 3 (J (fun _ => 1) (β₀ (u, y))) =
      extendZeroProd r 3 (withHeight r (e y, u)) := fun u y hu => by
    rw [congrFun hJ1, extendZeroProd_padProd hR'R]
    exact hje (u, y) hu
  have hεc : 4 * ε ≤ c := by linarith [hερ.trans (min_le_left _ _)]
  -- the band
  obtain ⟨hsupp', J', g', A', hJ', hJ'G, hJ'e⟩ := exists_isBand_endFace (L := L)
    hA.isLocalDiffeomorph_bicollar hA.injective_bicollar (exists_positive_basis_bicollar hA)
    (f := fun m => (j m).2 2) hjb hjo hJ hJi hJd hJbdd hsupp hF hJside (k := (0 : Fin 2)) hmid hε
    hεc hJband
    (fun τ => by
      rw [hγI]
      show (1 - Real.smoothTransition (τ 0)) * (0 - ε) +
        Real.smoothTransition (τ 0) * (-(1 / 2)) = _
      ring)
    (fun τ => by
      rw [hγI]
      show (1 - Real.smoothTransition (τ 0)) * (0 + ε) +
        Real.smoothTransition (τ 0) * (1 / 2) = _
      rw [zero_add])
    (γ' := γ') rfl
  refine ⟨pathHom β hβ₀ hβ₁, α, hα₀, hα₁, R, fun τ p => J τ (β₀ p), γ', c, Θ, hiso, hsq.symm,
    hαc.trans hγ', eq_familyLift_of_eq hγ' hαl,
    hJ.comp (contMDiff_fst.prodMk (hA.isLocalDiffeomorph_bicollar.contMDiff.comp contMDiff_snd)),
    fun τ => (hJi τ).comp hA.injective_bicollar, hsupp', hΘ0, hK0, hK1,
    ⟨δ, hcδ, hδη, hΘ, hΘadd, hΘT, fun z => fderiv_ne_zero_of_flow hT hΘ hΘ0 hΘT⟩, hεc,
    J', g', A', hJ', hJ'G, fun y v hv => ?_⟩
  obtain ⟨⟨u, hu, hcu, h0⟩, h1⟩ := hJ'e y v hv
  refine ⟨?_, ?_⟩
  · rw [h0, ← hcu]
    exact hK0 u y hu
  · rw [h1]
    exact hK1 _ y (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)

end FusionFieldTheory.Handles.Tower
