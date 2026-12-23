import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalSequence
import Canon.Lemmas.DerivedGeometry.ProperPushforward.HomologyWedge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.TensorDiscrete
import Canon.Lemmas.DerivedGeometry.ProperPushforward.TorAlgebra
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# The Tor algebra of the diagonal of a smooth algebra

Let `R` be a semifree algebra without higher homology over a field of characteristic zero, with
`H₀(R)` of finite type and with a basis of differentials by exact ones, and `φ : R ⊗ R ⟶ R`
restrict to the identity of `H₀(R)` on both factors.  The cobase change of `φ` along itself has for
homology the exterior algebra over `H₀(R)` on classes of degree one.

## Main results

* `DerivedGeometry.exists_diagonal_homology_push`.
-/

universe u

open CategoryTheory CommDGAlgCat RingTheory.Sequence ProperPushforward
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

/-- **The Tor algebra of the diagonal.** -/
theorem exists_diagonal_homology_push {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}
    (hR : IsSemifree R) (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R q ≤ homogeneousBoundaries R q)
    [Algebra.FiniteType k R.zeroHomology] {d : ℕ} (r : Fin d → R.zeroHomology)
    (b : Module.Basis (Fin d) R.zeroHomology Ω[R.zeroHomology⁄k])
    (hb : ∀ j, b j = KaehlerDifferential.D k R.zeroHomology (r j))
    (φ : tensor R R ⟶ R) (hl : zeroHomologyMap (tensorLeft R R ≫ φ) = AlgHom.id k _)
    (hr : zeroHomologyMap (tensorRight R R ≫ φ) = AlgHom.id k _)
    (E : CellExtension (tensor R R)) (q : E.total ⟶ R) (hq : E.incl ≫ q = φ)
    (hqb : IsHomologyBijective q) :
    Function.Bijective (homologyZeroMap (E.push φ).incl) ∧
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton ((E.push φ).total.homologyModule n)) ∧
    (∀ n : ℤ, Module.Free (E.push φ).total.homologyZero ((E.push φ).total.homologyModule n) ∧
      Module.Finite (E.push φ).total.homologyZero ((E.push φ).total.homologyModule n)) ∧
    ∃ e : Module.Basis (Fin d) (E.push φ).total.homologyZero ((E.push φ).total.homologyModule 1),
    ∃ t : Module.Basis Unit (E.push φ).total.homologyZero ((E.push φ).total.homologyModule d),
      t () = classProduct e := by
  obtain ⟨hd', e, he₁, he₂⟩ := exists_zeroHomology_tensor_equiv hR hR hd hd
  have hcomp : (zeroHomologyMap φ).comp e.symm.toAlgHom = Algebra.TensorProduct.lmul' k := by
    refine Algebra.TensorProduct.ext' fun x y => ?_
    have hx : e.symm (x ⊗ₜ 1) = zeroHomologyMap (tensorLeft R R) x :=
      e.symm_apply_eq.2 (he₁ x).symm
    have hy : e.symm (1 ⊗ₜ y) = zeroHomologyMap (tensorRight R R) y :=
      e.symm_apply_eq.2 (he₂ y).symm
    have hl' := DFunLike.congr_fun hl x
    have hr' := DFunLike.congr_fun hr y
    rw [zeroHomologyMap_comp, AlgHom.comp_apply] at hl' hr'
    rw [AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul,
      show x ⊗ₜ[k] y = (x ⊗ₜ 1) * (1 ⊗ₜ y) by simp]
    exact (congrArg (zeroHomologyMap φ) (map_mul e.symm _ _)).trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) ((congrArg _ hx).trans hl') ((congrArg _ hy).trans hr')))
  subst hq
  have hker : ∀ z, zeroHomologyMap (E.incl ≫ q) (e.symm z) = Algebra.TensorProduct.lmul' k z :=
    fun z => DFunLike.congr_fun hcomp z
  have : Algebra.FiniteType k (R.zeroHomology ⊗[k] R.zeroHomology) :=
    Algebra.FiniteType.trans (S := R.zeroHomology) ‹_› inferInstance
  have : IsNoetherianRing (R.zeroHomology ⊗[k] R.zeroHomology) :=
    Algebra.FiniteType.isNoetherianRing k _
  let u : Fin d → (tensor R R).zeroHomology := fun j => e.symm (diagonalElement (k := k) r j)
  have hu : IsWeaklyRegular (tensor R R).zeroHomology (List.ofFn u) := by
    refine (AddEquiv.isWeaklyRegular_congr (e := e.symm.toAddEquiv) ?_).1
      (isWeaklyRegular_diagonalSequence b hb)
    rw [show List.ofFn u = (List.ofFn fun j => diagonalElement (k := k) r j).map e.symm by
      rw [List.map_ofFn]; rfl]
    exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a _ x => map_mul e.symm a x)
  obtain ⟨h, hh, hle⟩ := exists_mul_mem_span_diagonalSequence b hb
  obtain ⟨h₀, h₁, h₂, v, t, ht⟩ := CellExtension.exists_exterior_homology_push
    (fun m hm a ha => (Submodule.eq_bot_iff _).1 ((isSemifree_tensor hR hR).deg_eq_bot m hm) a ha)
    hd' hd E q hqb u hu
    (fun j => (hker _).trans (by simp [diagonalElement]))
    (fun x => ⟨e.symm (x ⊗ₜ 1), (hker _).trans (by simp)⟩) (e.symm h)
    ((hker h).trans (by
      have := RingHom.mem_ker.1 hh
      rw [map_sub, map_one, sub_eq_zero] at this
      exact this))
    (fun x hx => by
      obtain ⟨z, rfl⟩ := e.symm.surjective x
      rw [← map_mul e.symm, show Ideal.span (Set.range u) =
          (Ideal.span (Set.range (diagonalElement (k := k) r))).map e.symm.toRingHom by
        rw [Ideal.map_span, ← Set.range_comp]; rfl]
      exact Ideal.mem_map_of_mem e.symm.toRingHom
        (hle z (RingHom.mem_ker.2 ((hker z).symm.trans hx))))
  exact ⟨h₀, h₁, h₂, v, t, Subtype.ext (ht.trans (classProduct_eq_prod v).symm)⟩

end DerivedGeometry

end
