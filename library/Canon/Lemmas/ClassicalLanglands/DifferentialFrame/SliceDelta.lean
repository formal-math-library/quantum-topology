/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SliceGenerator

/-!
# The delta module of a slice

A cyclic module whose generator is killed by the functions cutting out a slice and by the
derivations along it, and by no function that is non-zero on the slice, is the quotient of the
operators by these functions and derivations. This recognises the direct image of the structure
module of the slice.

## Main results

* `DifferentialFrame.Slice.ker_toSpanSingleton_eq`
-/

noncomputable section

universe u

namespace DifferentialFrame.Slice

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [Algebra ℚ R] [CommRing R₀] [Ring D₀]
  {r s : ℕ} {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r}
  (S : Φ.Slice Φ₀) {M : Type u} [AddCommGroup M] [Module D M]

/-- A generator killed by the coordinates and the tangent derivations, and by no function that
is non-zero on the slice, has as annihilator the left ideal of these coordinates and
derivations. -/
theorem ker_toSpanSingleton_eq {u : M} (hu : ∀ j, Φ.coeff (S.coord j) • u = 0)
    (hop : ∀ i, Φ.op (Fin.castAdd s i) • u = 0)
    (hfree : ∀ f, Φ.coeff f • u = 0 → S.proj f = 0) (hgen : Submodule.span D {u} = ⊤) :
    LinearMap.ker (LinearMap.toSpanSingleton D M u) =
      Submodule.span D (Φ.coeff '' Set.range S.coord ∪ Φ.op '' Set.range (Fin.castAdd s)) := by
  set I := Submodule.span D (Φ.coeff '' Set.range S.coord ∪ Φ.op '' Set.range (Fin.castAdd s))
  have hle : I ≤ LinearMap.ker (LinearMap.toSpanSingleton D M u) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    exacts [hu j, hop i]
  refine le_antisymm (fun P hP => ?_) hle
  let _ := S.ratModule M
  let _ := S.ratModule (D ⧸ I)
  let e : D ⧸ I := Submodule.Quotient.mk 1
  have hsmul : ∀ P : D, P • e = Submodule.Quotient.mk P := fun P => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have heI : ∀ P ∈ I, P • e = 0 := fun P hP =>
    (hsmul P).trans ((Submodule.Quotient.mk_eq_zero I).2 hP)
  have he : ∀ j, Φ.coeff (S.coord j) • e = 0 := fun j =>
    heI _ (Submodule.subset_span (.inl ⟨_, ⟨j, rfl⟩, rfl⟩))
  have heop : ∀ i, Φ.op (Fin.castAdd s i) • e = 0 := fun i =>
    heI _ (Submodule.subset_span (.inr ⟨_, ⟨i, rfl⟩, rfl⟩))
  have hspan : Submodule.span D {e} = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective I x
    exact Submodule.mem_span_singleton.2 ⟨P, hsmul P⟩
  have hQ : S.IsTorsion (D ⧸ I) := S.isTorsion_of_span_eq_top hspan fun t ht j =>
    ⟨1, by rw [pow_one, Set.mem_singleton_iff.1 ht]; exact he j⟩
  have hM : S.IsTorsion M := S.isTorsion_of_span_eq_top hgen fun t ht j =>
    ⟨1, by rw [pow_one, Set.mem_singleton_iff.1 ht]; exact hu j⟩
  let N : AddSubgroup (S.kernel (D ⧸ I)) :=
    { carrier := {w | ∃ f, (w : D ⧸ I) = Φ.coeff f • e}
      zero_mem' := ⟨0, by rw [map_zero, zero_smul]; rfl⟩
      add_mem' := by
        rintro v w ⟨f, hf⟩ ⟨g, hg⟩
        exact ⟨f + g, by rw [map_add, add_smul, ← hf, ← hg]; rfl⟩
      neg_mem' := by
        rintro v ⟨f, hf⟩
        exact ⟨-f, by rw [map_neg, neg_smul, ← hf]; rfl⟩ }
  let P₀ : Submodule D₀ (S.kernel (D ⧸ I)) :=
    { N with
      smul_mem' := fun a w hw => Φ₀.smul_mem_of_forall (N := N)
        (fun f₀ w ⟨f, hf⟩ => by
          obtain ⟨g, rfl⟩ := S.proj_surjective f₀
          exact ⟨g * f, by rw [coe_coeff_smul, hf, ← mul_smul, ← map_mul]⟩)
        (fun i w ⟨f, hf⟩ => by
          refine ⟨Φ.der (Fin.castAdd s i) f, ?_⟩
          rw [coe_op_smul, hf, ← mul_smul, Φ.op_coeff, add_smul, mul_smul, heop, smul_zero,
            zero_add])
        a hw }
  have htop : expand hQ P₀ = ⊤ := by
    classical
    rw [eq_top_iff, ← hspan, Submodule.span_le, Set.singleton_subset_iff]
    intro a
    rw [components_coe hQ ⟨e, he⟩, Finsupp.single_apply]
    split_ifs
    exacts [⟨1, by rw [map_one, one_smul]⟩, zero_mem _]
  let φ : D ⧸ I →ₗ[D] M := I.liftQ (LinearMap.toSpanSingleton D M u) hle
  have hφe : φ e = u := one_smul D u
  have hφ : ∀ v, φ (S.sum (D ⧸ I) v) =
      S.sum M (v.mapRange (S.restrictHom φ) (map_zero _)) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp only [Finsupp.mapRange_zero, map_zero]
    | add v w hv hw =>
      rw [map_add, map_add, hv, hw, ← map_add, Finsupp.mapRange_add (map_add _)]
    | single a v =>
      rw [Finsupp.mapRange_single, sum_single, sum_single, map_smul]
      rfl
  have hker : ∀ f, S.proj f = 0 → Φ.coeff f • e = 0 := fun f hf => by
    rw [← RingHom.mem_ker, S.ker_proj] at hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨j, rfl⟩ := hf; exact he j
    | zero => rw [map_zero, zero_smul]
    | add f g _ _ hf hg => rw [map_add, add_smul, hf, hg, add_zero]
    | smul c f _ hf => rw [smul_eq_mul, map_mul, mul_smul, hf, smul_zero]
  set x : D ⧸ I := Submodule.Quotient.mk P
  have hx : φ x = 0 := hP
  have h0 := congrArg (S.components hM)
    ((hφ (S.components hQ x)).symm.trans ((congrArg φ (sum_components hQ x)).trans hx))
  rw [components_sum, map_zero] at h0
  refine (Submodule.Quotient.mk_eq_zero I).1 ?_
  suffices S.components hQ x = 0 from (S.components hQ).injective (this.trans (map_zero _).symm)
  refine Finsupp.ext fun a => ?_
  have ha := congrArg Subtype.val (DFunLike.congr_fun h0 a)
  rw [Finsupp.mapRange_apply, coe_restrictHom] at ha
  obtain ⟨f, hf⟩ : ∃ f, (S.components hQ x a : D ⧸ I) = Φ.coeff f • e :=
    mem_expand hQ |>.1 (htop ▸ Submodule.mem_top : x ∈ expand hQ P₀) a
  rw [hf, map_smul, hφe] at ha
  exact Subtype.ext (hf.trans (hker f (hfree f ha)))

end DifferentialFrame.Slice

end
