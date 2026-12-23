/-
The desingularization map of singular links, after Habiro, Claspers and finite type invariants of
links, §6.1.
-/
import Canon.Clasper.SingularLink
import Canon.Clasper.Vassiliev

/-!
# The desingularization map

A singular link with `k` double points that is homotopic to a base link `γ₀` has `2 ^ k`
resolutions, one for each choice of a crossing sign at every double point.  The desingularization
map is the additive map from the free abelian group on the classes of such singular links to the
free abelian group on classes of links which sends a singular link to the sum of its resolutions,
each counted with the product of its crossing signs.  Its image is the `k`-th term of the
Vassiliev–Goussarov filtration.

## Main definitions

* `Clasper.SingularLink.Equivalent`: ambient isotopy of singular links relative to end points.
* `Clasper.SingularLink.Class γ₀ k`: classes of singular links with `k` double points that are
  homotopic to `γ₀`.
* `Clasper.SingularLink.IsResolutionSum o k γ x`: `x` is the signed sum of the resolutions of
  `γ` with respect to some unfolding.
* `Clasper.Link.IsDesingularization o γ₀ k e`: the additive map `e` is the desingularization map.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {a c : ℕ} {P : Fin a × Bool → M}

namespace SingularLink

/-- An ambient isotopy relative to the end points carries the singular link `γ` onto `γ'`: there
are diffeomorphisms `ψ t` of `M`, smooth in `t` and the point together, starting at the identity
and fixing the points of the pattern, such that `ψ 1` maps every arc and every closed curve of
`γ` onto the one of `γ'` with the same index, up to an orientation-preserving change of
parameter. -/
def Equivalent (γ γ' : SingularLink I M P c) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl I M ∞ ∧
    (∀ t e, ψ t (P e) = P e) ∧
    (∀ i, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧
      ∀ t, γ'.curves (Sum.inl (i, t)) = ψ 1 (γ.curves (Sum.inl (i, φ t)))) ∧
    ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      ∀ s, γ'.curves (Sum.inr (j, s)) = ψ 1 (γ.curves (Sum.inr (j, φ s)))

/-- The classes, up to ambient isotopy relative to the end points, of the singular links with
exactly `k` double points that are homotopic relative to the end points to the link `γ₀`. -/
def Class (γ₀ : Link I M P c) (k : ℕ) : Type _ :=
  Quot fun γ γ' : {γ : SingularLink I M P c //
    γ.doublePoints.card = k ∧ CurveHomotopic γ.curves γ₀.curves} => γ.1.Equivalent γ'.1

/-- The class of a singular link with `k` double points that is homotopic to `γ₀`. -/
def Class.mk {γ₀ : Link I M P c} {k : ℕ} (γ : SingularLink I M P c)
    (hk : γ.doublePoints.card = k) (h : CurveHomotopic γ.curves γ₀.curves) : Class γ₀ k :=
  Quot.mk _ ⟨γ, hk, h⟩

end SingularLink

variable [IsManifold I 1 M]

/-- The element `x` is the signed sum `∑_ε (ε₁ ⋯ ε_k) [γ(ε)]` of the `2 ^ k` resolutions of the
singular link `γ` in an unfolding centred at `γ`, the resolution `γ(ε)` being the member of the
unfolding at the point with coordinates `1` where `ε` is true and `-1` where it is false. -/
def SingularLink.IsResolutionSum (o : Manifold.Orientation I M) (k : ℕ)
    (γ : SingularLink I M P c)
    (x : FreeAbelianGroup (Quot (Link.Equivalent (I := I) (M := M) (P := P) (c := c)))) : Prop :=
  ∃ (F : (Fin k → ℝ) → CurveParam a c → M) (A B : Fin k → CurveParam a c)
    (R : (Fin k → Bool) → Link I M P c),
    Link.vassilievFiltration.IsUnfolding o F A B ∧ F 0 = γ.curves ∧
    (∀ ε, (R ε).curves = F fun l => if ε l then 1 else -1) ∧
    x = ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
      FreeAbelianGroup.of (Quot.mk _ (R ε))

/-- The homomorphism `e` is the **desingularization map** of the base link `γ₀` in degree `k` in
the oriented 3-manifold `(M, o)`: on the free abelian group on the classes of singular links with
`k` double points homotopic to `γ₀` it is the additive map with

`e [γ] = ∑_ε (ε₁ ⋯ ε_k) [γ(ε)]`,

where `ε` runs over the `2 ^ k` choices of a sign at every double point and `γ(ε)` is `γ` with
every double point replaced by a crossing of that sign, signs being read with the orientation of
`M` and of the curves.  The resolutions of `γ` are those of `Clasper.Link.vassilievFiltration`:
the members at the points with coordinates `±1` of an unfolding whose centre is `γ`.  It is part
of the condition that each such singular link has an unfolding and that the formula holds for
every one of them, so `e` is determined by `γ₀` and `k`.

See more: habiro-claspers p.46
See more: habiro-claspers p.46
Convention: values are in the free abelian group on all classes of links of the pattern, inside it in the subgroup on classes homotopic to `γ₀`; a crossing is positive as in `Clasper.Link.vassilievFiltration`; that `M` has dimension three is part of the condition. -/
def Link.IsDesingularization (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ)
    (e : FreeAbelianGroup (SingularLink.Class γ₀ k) →+
      FreeAbelianGroup (Quot (Link.Equivalent (I := I) (M := M) (P := P) (c := c)))) : Prop :=
  Module.finrank ℝ E = 3 ∧ ∀ (γ : SingularLink I M P c) (hk : γ.doublePoints.card = k)
    (h : CurveHomotopic γ.curves γ₀.curves),
    (∃ x, γ.IsResolutionSum o k x) ∧
    ∀ x, γ.IsResolutionSum o k x → e (FreeAbelianGroup.of (SingularLink.Class.mk γ hk h)) = x

end Clasper
