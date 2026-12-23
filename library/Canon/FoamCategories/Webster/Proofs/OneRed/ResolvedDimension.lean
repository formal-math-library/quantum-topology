/-
Projective dimension of left modules from resolved columns of the reversed algebra.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Resolved
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.LinearAlgebra.StdBasis

/-!
# Projective dimension from resolved columns

An algebra isomorphism from `T` to the opposite of `S` reads columns over `T` as elements of
free left modules over `S`. A submodule read from columns resolved in `n` steps has projective
dimension less than `n`, as the cut columns of each step give a projective module.

## Main results

* `FloerLinks.Webster.OneRed.hasProjectiveDimensionLT_of_isResolved`
* `FloerLinks.Webster.OneRed.hasProjectiveDimensionLT_of_parts`
-/

noncomputable section

universe u v w

open CategoryTheory MulOpposite Matrix

namespace FloerLinks.Webster.OneRed

variable {S : Type v} [Ring S]

/-- A finite family of projections that kill one another bounds the dimension of their sum by
that of the parts. -/
theorem hasProjectiveDimensionLT_of_parts {σ : Type*} [Fintype σ] {e : σ → S}
    (he : ∀ s, e s * e s = e s) (horth : ∀ s t, s ≠ t → e s * e t = 0) (hsum : ∑ s, e s = 1)
    (K : Submodule S S) (hK : ∀ r ∈ K, ∀ s, r * e s ∈ K) {n : ℕ}
    (h : ∀ s, HasProjectiveDimensionLT
      (ModuleCat.of S (K ⊓ LinearMap.range (LinearMap.toSpanSingleton S S (e s)) :
        Submodule S S)) n) :
    HasProjectiveDimensionLT (ModuleCat.of S K) n := by
  classical
  have key : ∀ A : Finset σ, ∀ N : Submodule S S, (∀ r, r ∈ N ↔ r ∈ K ∧ ∑ s ∈ A, r * e s = r) →
      HasProjectiveDimensionLT (ModuleCat.of S N) n := by
    intro A
    induction A using Finset.induction with
    | empty =>
      intro N hN
      have : Subsingleton N := ⟨fun a b => Subtype.ext (by
        rw [← ((hN _).1 a.2).2, ← ((hN _).1 b.2).2, Finset.sum_empty, Finset.sum_empty])⟩
      have := (ModuleCat.isZero_of_subsingleton (ModuleCat.of S N)).hasProjectiveDimensionLT_zero
      exact hasProjectiveDimensionLT_of_ge _ 0 n (Nat.zero_le _)
    | insert t A ht ih =>
      intro N hN
      let N' : Submodule S S := N ⊓ LinearMap.ker (LinearMap.toSpanSingleton S S (e t))
      have hN' : ∀ r, r ∈ N' ↔ r ∈ K ∧ ∑ s ∈ A, r * e s = r := fun r => by
        rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul,
          hN, Finset.sum_insert ht]
        refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, by rwa [h3, zero_add] at h2⟩, fun ⟨h1, h2⟩ => ?_⟩
        have h3 : r * e t = 0 := by
          rw [← h2, Finset.sum_mul]
          exact Finset.sum_eq_zero fun s hs => by
            rw [mul_assoc, horth s t (fun h => ht (h ▸ hs)), mul_zero]
        exact ⟨⟨h1, by rw [h3, zero_add, h2]⟩, h3⟩
      let g : N →ₗ[S] (K ⊓ LinearMap.range (LinearMap.toSpanSingleton S S (e t)) :
          Submodule S S) :=
        ((LinearMap.toSpanSingleton S S (e t)).comp N.subtype).codRestrict _ fun r =>
          ⟨hK _ ((hN _).1 r.2).1 t, r.1, rfl⟩
      have hg : Function.Surjective g := fun y => by
        obtain ⟨z, hz⟩ := y.2.2
        have hy : y.1 * e t = y.1 := by
          rw [← hz, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, he]
        refine ⟨⟨y.1, (hN _).2 ⟨y.2.1, ?_⟩⟩, Subtype.ext hy⟩
        rw [Finset.sum_insert ht, hy, Finset.sum_eq_zero fun s hs => ?_, add_zero]
        rw [← hy, mul_assoc, horth t s (fun h => ht (h ▸ hs)), mul_zero]
      have hseq := ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero
          (Submodule.inclusion (inf_le_left : N' ≤ N)) g
          (LinearMap.ext fun x => Subtype.ext x.2.2))
        (fun y => ⟨fun hy => ⟨⟨y.1, y.2, congrArg Subtype.val hy⟩, rfl⟩,
          by rintro ⟨x, rfl⟩; exact Subtype.ext x.2.2⟩)
        (Submodule.inclusion_injective inf_le_left) hg
      exact hseq.hasProjectiveDimensionLT_X₂ n (ih N' hN') (h t)
  refine key Finset.univ K fun r => ⟨fun hr => ⟨hr, ?_⟩, fun h => h.1⟩
  rw [← Finset.mul_sum, hsum, mul_one]

variable {k : Type u} {T : Type v} [CommRing k] [Algebra k S] [Ring T] [Algebra k T] {σ : Type w}
  {e : σ → T} {e' : σ → S} {deg : ℤ → Submodule k T} (ψ : T ≃ₐ[k] Sᵐᵒᵖ)

/-- **Resolved columns bound the dimension.** A left submodule read from columns resolved in
`n` steps has projective dimension less than `n`. -/
theorem hasProjectiveDimensionLT_of_isResolved (he : ∀ s, e' s * e' s = e' s)
    (hψ : ∀ s, ψ (e s) = op (e' s)) {n : ℕ} :
    ∀ {R : ℕ → σ → ℤ → Prop} {ι : Type} {c : ι → ℤ} {K : Set (ι → T)},
      IsResolved e deg n R c K → ∀ N : Submodule S (ι → S),
        (∀ v, v ∈ N ↔ (fun a => ψ.symm (op (v a))) ∈ K) →
          HasProjectiveDimensionLT (ModuleCat.of S N) n := by
  induction n with
  | zero =>
    intro R ι c K h N hN
    have : Subsingleton N := ⟨fun a b => Subtype.ext <| by
      have hz : ∀ x : N, x.1 = 0 := fun x => funext fun i => op_injective (ψ.symm.injective
        ((congrFun (h.le ((hN _).1 x.2)) i).trans (map_zero ψ.symm).symm))
      rw [hz a, hz b]⟩
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of S N)).hasProjectiveDimensionLT_zero
  | succ n ih =>
    intro R ι c K h N hN
    classical
    obtain ⟨κ, _, t, c', d, -, -, -, hK, hker⟩ := h
    -- the cut columns, read over `S`
    let cut : (κ → S) →ₗ[S] (κ → S) :=
      LinearMap.pi fun b => (LinearMap.toSpanSingleton S S (e' (t b))).comp (LinearMap.proj b)
    let P : Submodule S (κ → S) := LinearMap.range cut
    have hP : ∀ w, w ∈ P ↔ (fun b => ψ.symm (op (w b))) ∈ cutColumns e t := fun w => by
      have hiff : ∀ b, e (t b) * ψ.symm (op (w b)) = ψ.symm (op (w b)) ↔
          w b * e' (t b) = w b := fun b => by
        rw [← ψ.injective.eq_iff, map_mul, hψ, ψ.apply_symm_apply, ← op_mul, op_inj]
      refine ⟨?_, fun hw => ⟨w, funext fun b => (hiff b).1 (hw b)⟩⟩
      rintro ⟨w, rfl⟩ b
      exact (hiff b).2 (by
        show w b * e' (t b) * e' (t b) = w b * e' (t b)
        rw [mul_assoc, he])
    have : Module.Projective S (κ → S) := Module.Projective.of_basis (Pi.basisFun S κ)
    have : Module.Projective S P :=
      Module.Projective.of_split P.subtype cut.rangeRestrict (LinearMap.ext fun y => by
        obtain ⟨w, hw⟩ := y.2
        exact Subtype.ext (funext fun b => by
          show y.1 b * e' (t b) = y.1 b
          rw [← hw]
          show w b * e' (t b) * e' (t b) = w b * e' (t b)
          rw [mul_assoc, he]))
    let f : (κ → S) →ₗ[S] (ι → S) := LinearMap.pi fun a =>
      ∑ b, (LinearMap.toSpanSingleton S S (unop (ψ (d a b)))).comp (LinearMap.proj b)
    have hf : ∀ w, (fun a => ψ.symm (op (f w a))) = d *ᵥ fun b => ψ.symm (op (w b)) :=
      fun w => funext fun a => ψ.injective (by
        simp [f, mulVec, dotProduct, LinearMap.pi_apply, LinearMap.sum_apply, map_sum])
    let g : P →ₗ[S] N := (f.comp P.subtype).codRestrict N fun w => (hN _).2 (by
      rw [hK, LinearMap.comp_apply, hf]
      exact ⟨_, (hP _).1 w.2, rfl⟩)
    let N' : Submodule S (κ → S) := P ⊓ LinearMap.ker f
    have hg : Function.Surjective g := fun y => by
      obtain ⟨v, hv, hvy⟩ := hK.le ((hN _).1 y.2)
      refine ⟨⟨fun b => unop (ψ (v b)), (hP _).2 (by simpa using hv)⟩, Subtype.ext (funext fun a =>
        op_injective (ψ.symm.injective ((congrFun (hf _) a).trans ?_)))⟩
      exact (show (d *ᵥ fun b => ψ.symm (op (unop (ψ (v b))))) a = (d *ᵥ v) a by simp).trans
        (congrFun hvy a)
    have hseq := ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero
        (Submodule.inclusion (inf_le_left : N' ≤ P)) g
        (LinearMap.ext fun x => Subtype.ext x.2.2))
      (fun y => ⟨fun hy => ⟨⟨y.1, y.2, congrArg Subtype.val hy⟩, rfl⟩,
        by rintro ⟨x, rfl⟩; exact Subtype.ext x.2.2⟩) (Submodule.inclusion_injective inf_le_left) hg
    have hN' := ih hker N' fun w => by
      rw [Submodule.mem_inf, hP, LinearMap.mem_ker]
      refine and_congr_right fun _ => ?_
      rw [← hf]
      refine ⟨fun h => ?_, fun h => funext fun a => op_injective (ψ.symm.injective ?_)⟩
      · funext a
        rw [h, Pi.zero_apply, op_zero, map_zero, Pi.zero_apply]
      · exact (congrFun h a).trans (map_zero ψ.symm).symm
    have := (IsProjective.iff_projective (R := S) P).1 inferInstance
    have : HasProjectiveDimensionLT (ModuleCat.of S P) (n + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    exact hseq.hasProjectiveDimensionLT_X₃ n hN' this

end FloerLinks.Webster.OneRed

end
