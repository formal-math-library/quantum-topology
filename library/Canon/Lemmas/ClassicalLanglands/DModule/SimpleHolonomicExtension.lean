/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.AffineHom
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionImage
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleHolonomicChart

/-!
# Simple holonomic D-modules as images of extension maps

If a simple D-module `S` and a module `B` with sections determined on an affine open `W` are
supported on a coordinate subspace of `W` and have isomorphic kernels of its equations, they are
isomorphic on `W`, so `S` maps non-trivially to `B` and is the image of every extension map into
`B` with simple image.

## Main results

* `DifferentialFrame.Slice.exists_linearEquiv_of_kernel`
* `ClassicalLanglands.IsExtensionMap.nonempty_iso_image_of_kernel`
-/

universe u

noncomputable section

namespace DifferentialFrame.Slice

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} {S : Φ.Slice Φ₀}
  {M M' : Type u} [AddCommGroup M] [Module D M] [AddCommGroup M'] [Module D M']
  [Module ℚ M] [Module ℚ M']

/-- Supported modules with isomorphic kernels are isomorphic. -/
theorem exists_linearEquiv_of_kernel [Algebra ℚ R] (h : S.IsTorsion M) (h' : S.IsTorsion M')
    (e : S.kernel M ≃ₗ[D₀] S.kernel M') : Nonempty (M ≃ₗ[D] M') := by
  let f := (homEquiv h).symm e.toLinearMap
  let g := (homEquiv h').symm e.symm.toLinearMap
  have hf (u : S.kernel M) : f u = (e u : M') :=
    congrArg Subtype.val (LinearMap.congr_fun ((homEquiv h).apply_symm_apply e.toLinearMap) u)
  have hg (u : S.kernel M') : g u = (e.symm u : M) :=
    congrArg Subtype.val
      (LinearMap.congr_fun ((homEquiv h').apply_symm_apply e.symm.toLinearMap) u)
  refine ⟨LinearEquiv.ofLinearMap f g ((homEquiv h').injective ?_) ((homEquiv h).injective ?_)⟩
  · refine LinearMap.ext fun u => Subtype.ext ?_
    change f (g u) = u
    rw [hg, hf, e.apply_symm_apply]
  · refine LinearMap.ext fun u => Subtype.ext ?_
    change g (f u) = u
    rw [hf, hg, e.symm_apply_apply]

end DifferentialFrame.Slice

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] {f : Z ⟶ X}

/-- Modules supported on a coordinate subspace of an affine open with isomorphic kernels are
isomorphic over the open. -/
theorem nonempty_iso_over_of_kernel {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N) {W : X.left.Opens}
    (hW : IsAffineOpen W) {r d : ℕ} (c : CoordinateSystem k Γ(X.left, W) (Fin r ⊕ Fin d))
    (htor : letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) M
      c.slice.IsTorsion (dSections M W))
    (htor' : letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) N
      c.slice.IsTorsion (dSections N W))
    (e : letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) M
      letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) N
      c.slice.kernel (dSections M W) ≃ₗ[differentialOperators k
        (Γ(X.left, W) ⧸ c.subspaceIdeal)] c.slice.kernel (dSections N W)) :
    Nonempty (M.over W ≅ N.over W) := by
  let := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) M
  let := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) N
  let : Algebra ℚ Γ(X.left, W) := ((algebraMap k Γ(X.left, W)).comp (algebraMap ℚ k)).toAlgebra
  let Φ := (c.reindex finSumFinEquiv).differentialFrame
  let : Module ℚ (dSections M W) :=
    Module.compHom _ (Φ.coeff.comp (algebraMap ℚ Γ(X.left, W)))
  let : Module ℚ (dSections N W) :=
    Module.compHom _ (Φ.coeff.comp (algebraMap ℚ Γ(X.left, W)))
  obtain ⟨ε⟩ := DifferentialFrame.Slice.exists_linearEquiv_of_kernel htor htor' e
  let σ := operatorsOnEquiv hW (c.reindex finSumFinEquiv)
  refine nonempty_iso_over_of_linearEquiv hW hM hN
    { ε.toAddEquiv with
      map_smul' := fun P m => ?_ }
  obtain ⟨Q, rfl⟩ := σ.surjective P
  exact ε.map_smul Q m

omit [CharZero k] [Smooth X.hom] in
/-- A non-zero module has a non-zero restriction to an open where it has non-zero sections. -/
theorem over_map_ne_zero {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {W : X.left.Opens} [Nontrivial (dSections M W)] (i : M.over W ≅ N.over W) : i.hom ≠ 0 := by
  intro h
  have hz : IsZero (M.over W) := IsZero.of_mono_eq_zero i.hom h
  exact not_subsingleton (dSections M W) ((SheafOfModules.isZero_over_iff M).1 hz W le_rfl)

/-- A non-zero map over `W` into a sheaf whose sections extend uniquely from `W` comes from a map
that is non-zero over `W`. -/
private theorem exists_overFunctor_map_ne_zero {T : TopCat.{u}} [τ : TopologicalSpace T]
    (hτ : τ = T.str) {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {K B : SheafOfModules.{u} R} {W : Opens T}
    (hB : ∀ V : Opens T, Function.Bijective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    {g : K.over W ⟶ B.over W} (hg : g ≠ 0) :
    ∃ b : K ⟶ B, (SheafOfModules.overFunctor R W).map b ≠ 0 := by
  subst hτ
  exact (SheafOfModules.exists_over_map_eq hB g).imp fun _ hb => hb.trans_ne hg

variable {A B : DModule X} {φ : A ⟶ B}

/-- **A simple D-module is the image of an extension map** into a module that is determined on an
affine open and has there the same kernel of the equations of a coordinate subspace. -/
theorem IsExtensionMap.nonempty_iso_image_of_kernel (h : IsExtensionMap f φ.hom)
    {W : X.left.Opens} (hW : IsAffineOpen W)
    (hdisj : Disjoint (W : Set X.left) (closure (Set.range f.left) \ Set.range f.left))
    (hB : ∀ V : X.left.Opens, Function.Bijective
      (B.obj.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    [Simple (image φ)] {S : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hS : IsSimpleDModule S) [Nontrivial (dSections S W)] {r d : ℕ}
    (c : CoordinateSystem k Γ(X.left, W) (Fin r ⊕ Fin d))
    (htor : letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) S
      c.slice.IsTorsion (dSections S W))
    (htor' : letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) B.obj
      c.slice.IsTorsion (dSections B.obj W))
    (e : letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) S
      letI := sectionsOperatorsModule hW (c.reindex finSumFinEquiv) B.obj
      c.slice.kernel (dSections S W) ≃ₗ[differentialOperators k
        (Γ(X.left, W) ⧸ c.subspaceIdeal)] c.slice.kernel (dSections B.obj W)) :
    Nonempty (S ≅ image φ.hom) := by
  obtain ⟨i⟩ := nonempty_iso_over_of_kernel hS.1 B.property hW c htor htor' e
  obtain ⟨b, hb⟩ := exists_overFunctor_map_ne_zero (by rfl) hB (over_map_ne_zero i)
  exact h.nonempty_iso_image hdisj hS b hb

end ClassicalLanglands
