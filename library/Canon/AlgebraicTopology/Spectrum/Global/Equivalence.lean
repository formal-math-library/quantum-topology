import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Global.Basic
import Canon.AlgebraicTopology.Spectrum.Global.ModelStructure
import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPointHomotopy

open CategoryTheory OnePoint
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace GlobalFamily

/-- `Fin`: the global family of finite groups, i.e. of the finite compact Lie groups, which are
exactly the finite groups with the discrete topology.
See more: Schwede, Global homotopy theory, p. 400, prose (Remark 4.3.21).
Catalogue: ht-not-the-global-family-fin-of-finite-groups. -/
def finite : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop :=
  fun K _ _ => Finite K ∧ DiscreteTopology K

/-- A class `F` of groups is *multiplicative* when `F × F = F`.
See more: Schwede, Global homotopy theory, p. 403, prose (Proposition 4.3.24 (iii)).
Catalogue: ht-def-multiplicative-global-family-2. -/
def IsMultiplicative (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) : Prop :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H], prod F F H ↔ F H

end GlobalFamily

namespace OrthogonalSpectrum

open OrthogonalGSpectrum

variable {K G : Type} [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]
  {UK U : Type} [NormedAddCommGroup UK] [InnerProductSpace ℝ UK] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (ρK : K →* (UK ≃ₗᵢ[ℝ] UK)) (ρU : G →* (U ≃ₗᵢ[ℝ] U))

/-- The inflation map `α^* : π₀^G(X) → π₀^K(X)` along a continuous epimorphism `α : K → G`, on
`X_G`, `X_K`: `[f : S^V → X(V)] ↦ [f]` with `V` regarded as a `K`-representation through `α` and
moved into the `K`-universe by a `K`-equivariant isometric embedding `j : α^* U → U_K`.
See more: Schwede, Global homotopy theory, §4.1, unnumbered, p. 349.
Catalogue: ht-def-inflation-map. -/
def inflation (α : K →ₜ* G) (hα : Function.Surjective α) (j : U →ₗᵢ[ℝ] UK)
    (hj : ∀ k x, j (ρU (α k) x) = ρK k (j x)) (X : OrthogonalSpectrum.{u}) :
    stableHomotopyGroupZero U ρU ((trivialAction G).obj X) →
      stableHomotopyGroupZero UK ρK ((trivialAction K).obj X) :=
  stablePullback α.toMonoidHom α.continuous j hj ((trivialAction G).obj X)

variable (π : ∀ (K : Type u) [Group K] [TopologicalSpace K], ℤ →
    OrthogonalSpectrum.{u} ⥤ AddCommGrpCat.{u})

/-- Global equivalences: morphisms `f` such that `π_k^G(f)` is an isomorphism for every compact
Lie group `G` and every `k ∈ ℤ` (`π` denotes the equivariant homotopy group functors).
See more: Schwede, Global homotopy theory, Definition 4.1.3.
Catalogue: ht-def-global-equivalence. -/
def globalEquivalence : MorphismProperty OrthogonalSpectrum.{u} :=
  globalFEquivalence (fun K _ _ => IsCompactLieGroup K) π

/-- The global stable homotopy category `GH`: orthogonal spectra localized at the global
equivalences.
See more: Schwede, Global homotopy theory, §4.1, unnumbered, p. 351 (after Definition 4.1.3).
Catalogue: ht-con-global-stable-homotopy-category. -/
abbrev GlobalStableHomotopyCategory := (globalEquivalence π).Localization

/-- `Σ^∞_+ Y` for the values `Y n = Y(ℝⁿ)` of an orthogonal space, with their `O(n)`-actions
`actY` and the maps `σY n p l h : Y(ℝⁿ) → Y(ℝˡ)` of the inclusions `ℝⁿ → ℝⁿ × ℝᵖ = ℝˡ`, pinned:
level `n` is `Sⁿ ∧ (Y n)₊` through `pt n w y = w ∧ y` (bijective, quotient topology), with
`A · (w ∧ y) = Aw ∧ Ay` and `σ(w ∧ y, v) = (w, v) ∧ σY(y)`.
See more: Schwede, Global homotopy theory, equation (4.1.10), p. 355, prose.
Catalogue: ht-con-stabilization-map-from-the-equivariant-homotopy-set-of-an-or. -/
structure SuspensionSpectrum (Y : ℕ → Type u) [∀ n, TopologicalSpace (Y n)]
    (actY : ∀ n, O(n) → Y n → Y n) (σY : ∀ n p l, n + p = l → Y n → Y l) where
  spectrum : OrthogonalSpectrum.{u}
  pt : ∀ n, 𝕊 n → Y n → spectrum.X n
  continuous_pt : ∀ n, Continuous fun q : 𝕊 n × Y n => pt n q.1 q.2
  pt_infty : ∀ n y, pt n ∞ y = spectrum.base n
  bijective : ∀ n, Function.Bijective fun q : Option ((Fin n → ℝ) × Y n) =>
    q.elim (spectrum.base n) fun r => pt n r.1 r.2
  isQuotientMap : ∀ n, Topology.IsQuotientMap fun q : 𝕊 n × (Y n ⊕ Unit) =>
    Sum.elim (pt n q.1) (fun _ => spectrum.base n) q.2
  act_pt : ∀ n (A : O(n)) w y, spectrum.act n A (pt n w y) =
    pt n (OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec w) (actY n A y)
  σ_pt : ∀ n p l (h : n + p = l) (w : Fin n → ℝ) (v : Fin p → ℝ) (y : Y n),
    spectrum.σ n p l h (pt n w y) v =
      pt l ((Fin.append w v ∘ Fin.cast h.symm : Fin l → ℝ) : 𝕊 l) (σY n p l h y)

/-- The stabilization map `σ_G : π₀^G(Y) → π₀^G(Σ^∞_+ Y)` on the class `⟨y⟩` of a `G`-fixed
`y ∈ Y(V)`, `V = (ℝⁿ, ρ)` a framed representation: the class of `S^V → S^V ∧ Y(V)₊`, `v ↦ v ∧ y`.
See more: Schwede, Global homotopy theory, equation (4.1.10), p. 355, prose.
Catalogue: ht-con-stabilization-map-from-the-equivariant-homotopy-set-of-an-or. -/
def SuspensionSpectrum.stabilization {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    {actY : ∀ n, O(n) → Y n → Y n} {σY : ∀ n p l, n + p = l → Y n → Y l}
    (S : SuspensionSpectrum Y actY σY) (F : Frame U ρU) (y : Y F.n)
    (hy : ∀ g, actY F.n (F.ρ g) y = y) :
    stableHomotopyGroupZero U ρU ((trivialAction G).obj S.spectrum) :=
  Quot.mk _ ⟨F, ⟨fun w => S.pt F.n w y, (S.continuous_pt F.n).comp
    (continuous_id.prodMk continuous_const), S.pt_infty F.n y, fun g u => by
      change _ = S.spectrum.act F.n (F.ρ g) (S.pt F.n u y)
      rw [S.act_pt, hy]⟩⟩

/-- The stable tautological class `e_{G,V} = σ_G(u_{G,V}) ∈ π₀^G(Σ^∞_+ L_{G,V})`, the class of
`S^V → S^V ∧ (L(V, V)/G)₊`, `v ↦ v ∧ (Id_V · G)`, for a framed representation `V = (ℝⁿ, ρ)`.
See more: Schwede, Global homotopy theory, equation (4.1.12).
Catalogue: ht-con-stable-tautological-class. -/
def stableTautologicalClass (F : Frame U ρU) (S : SemifreeSuspension.{u} F.ρ) :
    stableHomotopyGroupZero U ρU ((trivialAction G).obj S.spectrum) :=
  let c : embOrbits F.ρ F.n :=
    Quot.mk _ ⟨1, by simp only [Matrix.conjTranspose_one, Matrix.mul_one]⟩
  Quot.mk _ ⟨F, ⟨fun w => S.pt F.n w c, (S.continuous_pt F.n).comp
    (continuous_id.prodMk (continuous_const (y := c))), S.pt_infty F.n c, fun g u => by
      change _ = S.spectrum.act F.n (F.ρ g) (S.pt F.n u c)
      rw [S.act_pt F.n (F.ρ g) u ⟨1, by simp only [Matrix.conjTranspose_one, Matrix.mul_one]⟩
        ⟨(F.ρ g : Matrix (Fin F.n) (Fin F.n) ℝ), Matrix.UnitaryGroup.star_mul_self (F.ρ g)⟩
        (mul_one _).symm]
      exact congrArg _ (Quot.sound ⟨g, (one_mul _).symm⟩)⟩⟩

end OrthogonalSpectrum
