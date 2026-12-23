import Canon.NumberTheory.Automorphic.FunctionField.HeckeFinite
import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Coalescence

noncomputable section

namespace AlgebraicGeometry.Chtouca

variable {E : Type*} [CommRing E] {X I J Λ : Type*} [Preorder Λ] [DecidableEq Λ]
  (HI : (I → X) → Λ → Type*) [∀ x μ, AddCommGroup (HI x μ)] [∀ x μ, Module E (HI x μ)]
  (trI : ∀ x μ ν, μ ≤ ν → HI x μ →ₗ[E] HI x ν)
  (HJ : (J → X) → Λ → Type*) [∀ x μ, AddCommGroup (HJ x μ)] [∀ x μ, Module E (HJ x μ)]
  (trJ : ∀ x μ ν, μ ≤ ν → HJ x μ →ₗ[E] HJ x ν)
  (ζ : I → J) (χ : ∀ x μ, HI (coalescenceDiagonal ζ x) μ ≃ₗ[E] HJ x μ)
  (hχ : ∀ x μ ν (h : μ ≤ ν),
    (χ x ν).toLinearMap ∘ₗ trI (coalescenceDiagonal ζ x) μ ν h = trJ x μ ν h ∘ₗ (χ x μ).toLinearMap)

/-- The coalescence isomorphism on the colimits over the truncations `µ` of the stalks at a
geometric point `x : J → X`, `lim_µ H^{0,≤µ,E}_{N,I,W}|_{Δ_ζ(x)} ≅ lim_µ H^{0,≤µ,E}_{N,J,W^ζ}|_x`:
the colimit of the stalks `χ x µ` of the sheaf isomorphism (9.11).
See more: lafforgue-v-chtoucas, Définition 9.6, p. 131.
Catalogue: nt-def-coalescence-isomorphism-on-the-hecke-finite-cohomology-space. -/
def stalkCoalescence (x : J → X) :
    Module.DirectLimit (HI (coalescenceDiagonal ζ x)) (trI (coalescenceDiagonal ζ x)) ≃ₗ[E]
      Module.DirectLimit (HJ x) (trJ x) :=
  Module.DirectLimit.congr (χ x) (hχ x)

/-- The coalescence isomorphism `χ_ζ : H_{I,W} ≅ H_{J,W^ζ}` (9.13) of `E`-vector spaces: the
colimit isomorphism `stalkCoalescence` at the diagonal point `Δ(η̄)`, restricted to the
Hecke-finite parts, for Hecke operators `TI`, `TJ` with which it is compatible (`hT`).
See more: lafforgue-v-chtoucas, Définition 9.6, p. 131.
Catalogue: nt-def-coalescence-isomorphism-on-the-hecke-finite-cohomology-space. -/
def heckeFiniteCoalescence (O : Type*) [CommRing O] [Algebra O E] (η : X) {ι : Type*}
    [Module O (Module.DirectLimit (HI fun _ => η) (trI fun _ => η))]
    [IsScalarTower O E (Module.DirectLimit (HI fun _ => η) (trI fun _ => η))]
    [Module O (Module.DirectLimit (HJ fun _ => η) (trJ fun _ => η))]
    [IsScalarTower O E (Module.DirectLimit (HJ fun _ => η) (trJ fun _ => η))]
    (TI : ι → Module.End E (Module.DirectLimit (HI fun _ => η) (trI fun _ => η)))
    (TJ : ι → Module.End E (Module.DirectLimit (HJ fun _ => η) (trJ fun _ => η)))
    (hT : ∀ i v, stalkCoalescence HI trI HJ trJ ζ χ hχ (fun _ => η) (TI i v) =
      TJ i (stalkCoalescence HI trI HJ trJ ζ χ hχ (fun _ => η) v)) :
    diagonalHeckeFinitePart O HI trI η TI ≃ₗ[E] diagonalHeckeFinitePart O HJ trJ η TJ :=
  (stalkCoalescence HI trI HJ trJ ζ χ hχ (fun _ => η)).ofSubmodules _ _ (by
    set e : Module.DirectLimit (HI fun _ => η) (trI fun _ => η) ≃ₗ[E]
      Module.DirectLimit (HJ fun _ => η) (trJ fun _ => η) :=
      stalkCoalescence HI trI HJ trJ ζ χ hχ (fun _ => η)
    ext w
    constructor
    · rintro ⟨v, ⟨M, hM, hTM, hv⟩, rfl⟩
      refine ⟨M.map (e.toLinearMap.restrictScalars O), hM.map _, fun i m hm => ?_,
        Submodule.mem_map_of_mem hv⟩
      obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hm
      exact ⟨TI i n, hTM i n hn, hT i n⟩
    · rintro ⟨M, hM, hTM, hw⟩
      refine ⟨e.symm w, ⟨M.map (e.symm.toLinearMap.restrictScalars O), hM.map _,
        fun i m hm => ?_, Submodule.mem_map_of_mem hw⟩, e.apply_symm_apply w⟩
      obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hm
      refine ⟨TJ i n, hTM i n hn, ?_⟩
      change e.symm (TJ i n) = TI i (e.symm n)
      rw [e.symm_apply_eq]
      exact (congrArg (TJ i) (e.apply_symm_apply n)).symm.trans (hT i (e.symm n)).symm)

end AlgebraicGeometry.Chtouca
