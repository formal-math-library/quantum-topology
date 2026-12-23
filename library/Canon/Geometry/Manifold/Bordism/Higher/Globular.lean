import Canon.Geometry.Manifold.Bordism.Higher

universe u

open CategoryTheory

namespace Bordism

variable {n N : ℕ} {A : Type}

/-- Globular-V at `t_{ij} = s` for a submanifold of `M × ℝ × ℝⁿ = ℝ^{A ⊕ Fin (n+1)}` and a
direction `i` of `ℝⁿ`: `W` is cylindrical near `{s} × ℝ^{{i+1,…,n+1}} ⊆ ℝ^{{i,…,n+1}}`, the extra
`ℝ` factor included; no regular-value condition (Globular-I with that clause dropped).
See more: Schommer-Pries, Invertible topological field theories, §6.2, p. 41, Globular-V.
Catalogue: qt-def-globular-v-cylindricality-condition. -/
def IsGlobularV (i : Fin n) (s : ℝ) (W : Set (A ⊕ Fin (n + 1) → ℝ)) : Prop :=
  IsGlobular i.castSucc s W

/-- Globular-VI at `t_{ij} = s`: `W` is cylindrical near `{s} × ℝ^{{i+1,…,n}} ⊆ ℝ^{{i,…,n}}`
(`IsGlobularShift`), and for some `L ∈ ℝ` it is cylindrical near the half-slab
`{s} × ℝ^{{i+1,…,n}} × (-∞, L] ⊆ ℝ^{{i,…,n+1}}`, the last coordinate being the extra `ℝ` factor.
See more: Schommer-Pries, Invertible topological field theories, §6.2, p. 41, Globular-VI.
Catalogue: qt-def-globular-vi-cylindricality-condition. -/
def IsGlobularVI (i : Fin n) (s : ℝ) (W : Set (A ⊕ Fin (n + 1) → ℝ)) : Prop :=
  IsGlobularShift i s W ∧ ∃ L : ℝ, IsCylindricalNearCoords (Set.Ici i.castSucc)
    {u | u ∈ slab _ i.castSucc s ∧ ∀ h : Fin.last n ∈ Set.Ici i.castSucc, u ⟨Fin.last n, h⟩ ≤ L} W

/-- `V Bord^{(X,ξ)}_{d;n-1}(M × ℝ) : (Δᵒᵖ)^{n-1} → Top` (here `n`-fold): points `(t, (W, θ))` with
`t_i ∈ ℝ^{[m_i]}` and `(W, θ) ∈ ψ_d^{(X,ξ)}(M × ℝ × ℝ^{n-1}) = ψ_d^{(X,ξ)}(M × ℝⁿ)` (the space `Ψ`
of `P`) subject to Globular-V, Δ-generated.
See more: Schommer-Pries, Invertible topological field theories, §6.2, unnumbered, p. 41.
Catalogue: qt-def-the-multisimplicial-space-v-bord-d-n-1-m-x-r. -/
noncomputable def bordismV {d : ℕ} (P : Parameters.{u} (n + 1) d A) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  bordismTopPointwise P.support IsGlobularV ⋙ TopCat.toDeltaGenerated

/-- `VI Bord^{(X,ξ)}_{d;n-1}(M × ℝ) : (Δᵒᵖ)^{n-1} → Top` (here `n`-fold): as `bordismV`, subject
to Globular-VI.
See more: Schommer-Pries, Invertible topological field theories, §6.2, unnumbered, p. 41.
Catalogue: qt-def-the-multisimplicial-space-vi-bord-d-n-1-m-x-r. -/
noncomputable def bordismVI {d : ℕ} (P : Parameters.{u} (n + 1) d A) :
    NFoldSimplicialObject n DeltaGenerated.{u} :=
  bordismTopPointwise P.support IsGlobularVI ⋙ TopCat.toDeltaGenerated

variable {Ψ : Type*}

/-- `ψ_d(ℝ × M; (a, ⋔))`: the `W` for which `a` is a regular value of the projection `W → ℝ`
(equivalently `W ⋔ {a} × M`), among the points of `Ψ` with underlying submanifolds `supp`.
See more: Schommer-Pries, Invertible topological field theories, §6.3, unnumbered, p. 42.
Catalogue: qt-def-subspace-of-manifolds-transverse-to-a-slice-a-x-m. -/
def transverseSubspace (supp : Ψ → Set (A ⊕ Fin 1 → ℝ)) (a : ℝ) : Set Ψ :=
  {w | IsRegularValueCoord (supp w) 0 a}

/-- `ψ_d(ℝ × M; (a, ⊥))`: the `W` cylindrical near `{a} ⊆ ℝ` for the splitting `ℝ × M`.
See more: Schommer-Pries, Invertible topological field theories, §6.3, unnumbered, p. 42.
Catalogue: qt-def-subspace-of-manifolds-cylindrical-near-a-point-a. -/
def cylindricalNearSubspace (supp : Ψ → Set (A ⊕ Fin 1 → ℝ)) (a : ℝ) : Set Ψ :=
  {w | IsCylindricalNear (fun x : A ⊕ Fin 1 → ℝ => x (.inr 0)) (fun x b => x (.inl b)) {a}
    (supp w)}

/-- `ψ_d(ℝ × M; ([a, ∞), ⊥))`: the `W` cylindrical near the ray `[a, ∞) ⊆ ℝ`.
See more: Schommer-Pries, Invertible topological field theories, §6.3, unnumbered, p. 43.
Catalogue: qt-def-subspace-of-manifolds-cylindrical-over-a-ray-a-infinity. -/
def cylindricalOverRaySubspace (supp : Ψ → Set (A ⊕ Fin 1 → ℝ)) (a : ℝ) : Set Ψ :=
  {w | IsCylindricalNear (fun x : A ⊕ Fin 1 → ℝ => x (.inr 0)) (fun x b => x (.inl b))
    (Set.Ici a) (supp w)}

/-- The continuous, non-smooth map `p = (α, id_M) : ℝ × M → ℝ × M`, `α(s) = min s a` (so `α = a`
on `[a, ∞)` and `α = id` on `(-∞, a]`).
See more: Schommer-Pries, Invertible topological field theories, §6.3, unnumbered, p. 43.
Catalogue: qt-con-the-continuous-non-smooth-retraction-map-p-and-induced-p. -/
def rayRetraction (a : ℝ) (x : A ⊕ Fin 1 → ℝ) : A ⊕ Fin 1 → ℝ :=
  Sum.elim (fun b => x (.inl b)) fun _ => min (x (.inr 0)) a

/-- The induced map `p^* : W ↦ p⁻¹(W)`, which carries `ψ_d(ℝ × M; (a, ⊥))` into
`ψ_d(ℝ × M; ([a, ∞), ⊥))`.
See more: Schommer-Pries, Invertible topological field theories, §6.3, unnumbered, p. 43.
Catalogue: qt-con-the-continuous-non-smooth-retraction-map-p-and-induced-p. -/
def rayRetractionPullback (a : ℝ) (W : Set (A ⊕ Fin 1 → ℝ)) : Set (A ⊕ Fin 1 → ℝ) :=
  rayRetraction a ⁻¹' W

end Bordism
