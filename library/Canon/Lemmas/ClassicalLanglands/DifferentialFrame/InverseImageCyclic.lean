/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CoordinateProjection
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# The inverse image of a cyclic module in extended coordinates

Let `φ : R → B` carry the derivations of a frame of `D` to the first ones of a frame of `E`, the
others killing its image. If `N` is the base change of a cyclic `D`-module with relations some
functions and some derivations, the first derivations acting through those of `D` and the others
by zero on the image, then `N` is cyclic with relations the images of these functions, these
derivations and all the others.

## Main results

* `DifferentialFrame.nonempty_linearEquiv_of_isBaseChangeMap`
-/

noncomputable section

universe u

namespace DifferentialFrame

variable {R B D E : Type u} [CommRing R] [CommRing B] [Ring D] [Ring E] {n d : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame B E (n + d)} {φ : R →+* B}
  {T : Set R} {S : Set (Fin n)} {M N : Type u} [AddCommGroup M] [Module D M] [AddCommGroup N]
  [Module E N]

/-- **The inverse image of a cyclic module is cyclic**, with the same relations and the new
derivations. -/
theorem nonempty_linearEquiv_of_isBaseChangeMap
    (hcast : ∀ i r, Ψ.der (Fin.castAdd d i) (φ r) = φ (Φ.der i r))
    (hnat : ∀ j r, Ψ.der (Fin.natAdd n j) (φ r) = 0)
    (ε : (D ⧸ Submodule.span D (Φ.coeff '' T ∪ Φ.op '' S)) ≃ₗ[D] M) {v : M →+ N}
    (hv : letI := Module.compHom M Φ.coeff; letI := Module.compHom N Ψ.coeff
      φ.IsBaseChangeMap v)
    (hop : ∀ i x, Ψ.op (Fin.castAdd d i) • v x = v (Φ.op i • x))
    (hkill : ∀ j x, Ψ.op (Fin.natAdd n j) • v x = 0) :
    Nonempty ((E ⧸ Submodule.span E (Ψ.coeff '' (φ '' T) ∪
      Ψ.op '' (Fin.castAdd d '' S ∪ Set.range (Fin.natAdd n)))) ≃ₗ[E] N) := by
  let : Module R M := Module.compHom M Φ.coeff
  let : Module B N := Module.compHom N Ψ.coeff
  set I := Submodule.span D (Φ.coeff '' T ∪ Φ.op '' S)
  set J := Submodule.span E (Ψ.coeff '' (φ '' T) ∪
    Ψ.op '' (Fin.castAdd d '' S ∪ Set.range (Fin.natAdd n)))
  let m₀ : M := ε (Submodule.Quotient.mk 1)
  have hm₀ : ∀ P : D, P • m₀ = ε (Submodule.Quotient.mk P) := fun P => by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hsmul : ∀ (r : R) x, v (Φ.coeff r • x) = Ψ.coeff (φ r) • v x := hv.map_smul
  let f : E →ₗ[E] N := LinearMap.toSpanSingleton E N (v m₀)
  -- the generator generates
  have hsurj : Function.Surjective f := by
    let K : AddSubgroup M := (LinearMap.range f).toAddSubgroup.comap v
    have hK : ∀ x, x ∈ K := by
      intro x
      obtain ⟨P, rfl⟩ : ∃ P : D, P • m₀ = x := by
        obtain ⟨y, rfl⟩ := ε.surjective x
        obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective I y
        exact ⟨P, hm₀ P⟩
      refine Φ.smul_mem_of_forall (N := K) (fun r y hy => ?_) (fun i y hy => ?_) P ⟨1, ?_⟩
      · show v _ ∈ LinearMap.range f
        rw [hsmul]
        exact Submodule.smul_mem _ _ hy
      · show v _ ∈ LinearMap.range f
        rw [← hop]
        exact Submodule.smul_mem _ _ hy
      · simp [f]
    let L : Submodule B N :=
      { (LinearMap.range f).toAddSubgroup with
        smul_mem' := fun b _ hy => Submodule.smul_mem _ (Ψ.coeff b) hy }
    intro y
    have hy : y ∈ Submodule.span B (Set.range v) := hv.span_range ▸ Submodule.mem_top
    exact Submodule.span_le (p := L) |>.2 (Set.range_subset_iff.2 hK) hy
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (LinearMap.quotKerEquivOfSurjective f hsurj)⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun Q hQ => ?_
  · rintro _ (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩ | ⟨j, rfl⟩, rfl⟩)
    · show Ψ.coeff (φ t) • v m₀ = 0
      rw [← hsmul, hm₀, (Submodule.Quotient.mk_eq_zero I).2
        (Submodule.subset_span (.inl ⟨t, ht, rfl⟩)), map_zero, map_zero]
    · show Ψ.op (Fin.castAdd d i) • v m₀ = 0
      rw [hop, hm₀, (Submodule.Quotient.mk_eq_zero I).2
        (Submodule.subset_span (.inr ⟨i, hi, rfl⟩)), map_zero, map_zero]
    · exact hkill j m₀
  -- the candidate inverse
  obtain ⟨ψ, hψc, hψo, hψt⟩ := exists_ringHom_of_der (Φ := Φ) (Φ' := Ψ) φ (Fin.castAdd d) hcast
  let gD : D →ₛₗ[ψ] E ⧸ J :=
    { toFun := fun P => Submodule.Quotient.mk (ψ P)
      map_add' := fun P P' => by rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun P P' => by rw [smul_eq_mul, map_mul, ← smul_eq_mul,
        Submodule.Quotient.mk_smul] }
  have hI : I ≤ LinearMap.ker gD := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩) <;> refine (Submodule.Quotient.mk_eq_zero J).2 ?_
    · rw [hψc]
      exact Submodule.subset_span (.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · rw [hψo]
      exact Submodule.subset_span (.inr ⟨_, .inl ⟨i, hi, rfl⟩, rfl⟩)
  let g : M →ₛₗ[ψ] E ⧸ J := (I.liftQ gD hI).comp ε.symm.toLinearMap
  have hg₀ : g m₀ = Submodule.Quotient.mk 1 := by simp [g, m₀, gD]
  let : Module B (E ⧸ J) := Module.compHom _ Ψ.coeff
  obtain ⟨w, hw, -⟩ := hv.existsUnique (E ⧸ J) g.toAddMonoidHom fun r x => by
    show g (Φ.coeff r • x) = Ψ.coeff (φ r) • g x
    rw [map_smulₛₗ, hψc]
  have hgkill : ∀ j x, Ψ.op (Fin.natAdd n j) • g x = 0 := by
    intro j x
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective I (ε.symm x)
    have : g x = Submodule.Quotient.mk (ψ P) := by simp [g, ← hP, gD]
    rw [this, ← Submodule.Quotient.mk_smul, smul_eq_mul, (hψt _ (hnat j) P).eq, ← smul_eq_mul,
      Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero J).2
        (Submodule.subset_span (.inr ⟨_, .inr ⟨j, rfl⟩, rfl⟩)), smul_zero]
  have hcoeff : ∀ b z, w (Ψ.coeff b • z) = Ψ.coeff b • w z := fun b z => w.map_smul b z
  have hwop : ∀ i z, w (Ψ.op i • z) = Ψ.op i • w z := by
    intro i z
    have hz : z ∈ Submodule.span B (Set.range v) := hv.span_range ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      induction i using Fin.addCases with
      | left i =>
        rw [hop, hw, hw]
        exact (g.map_smul' (Φ.op i) x).trans (by rw [hψo]; rfl)
      | right j => rw [hkill, map_zero, hw]; exact (hgkill j x).symm
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
    | smul b z _ hz =>
      show w (Ψ.op i • Ψ.coeff b • z) = Ψ.op i • w (Ψ.coeff b • z)
      rw [← mul_smul, Ψ.op_coeff, add_smul, mul_smul, map_add, hcoeff, hcoeff, hcoeff, hz,
        ← mul_smul (Ψ.op i), Ψ.op_coeff, add_smul, mul_smul]
  have hlin : ∀ (P : E) z, w (P • z) = P • w z := by
    intro P z
    obtain ⟨y, hy⟩ := Ψ.smul_mem_of_forall
      (N := ((AddMonoidHom.id N).prod w.toAddMonoidHom).range)
      (fun b p ⟨y, hy⟩ => ⟨Ψ.coeff b • y, hy ▸ Prod.ext rfl (hcoeff b y)⟩)
      (fun i p ⟨y, hy⟩ => ⟨Ψ.op i • y, hy ▸ Prod.ext rfl (hwop i y)⟩) P
      (m := (z, w z)) ⟨z, rfl⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hy
    exact (congrArg w h₁.symm).trans h₂
  have hQ' : Q • v m₀ = 0 := hQ
  have := hlin Q (v m₀)
  rw [hQ', map_zero, hw, show g.toAddMonoidHom m₀ = g m₀ from rfl, hg₀,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this
  exact (Submodule.Quotient.mk_eq_zero J).1 this.symm

end DifferentialFrame

end
