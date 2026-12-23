import Canon.AlgebraicGeometry.Variety.WeilRestriction
import Canon.Lemmas.ComplementaryLemmas.Greenberg.Ring

/-!
# The Greenberg transform in equal characteristic

If `R` is an algebra over `k`, the ring that the Greenberg transform attaches to a `k`-algebra `A`
is the tensor product of `R` and `A` over `k`, naturally in `A`.

## Main results

* `nonempty_greenbergRing_iso_pushout`: the isomorphism of functors.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace ComplementaryLemmas.Greenberg

attribute [local instance] wittAlgebra

variable {p : ℕ} [Fact p.Prime] {k R : Type u} [CommRing k] [CharP k p] [CommRing R]
  [Algebra (WittVector p k) R] [Algebra k R]

/-- If `W(k)` acts on `R` through `k`, then `R(A)` is the base change of `A` to `R`. -/
theorem nonempty_greenbergRing_iso_pushout
    (h : ∀ x : WittVector p k, algebraMap (WittVector p k) R x = algebraMap k R (x.coeff 0)) :
    Nonempty (greenbergRing p k R ⋙ (commAlgCatEquivUnder (.of R)).functor ≅
      (commAlgCatEquivUnder (.of k)).functor ⋙
        Under.pushout (CommRingCat.ofHom (algebraMap k R))) := by
  choose e he using fun A : CommAlgCat.{u} k =>
    exists_quotient_ringEquiv_tensorProduct (p := p) (k := k) (A := A) (fun _ => rfl) h
  let a (A : CommAlgCat.{u} k) := CommRingCat.ofHom (algebraMap k A)
  let b := CommRingCat.ofHom (algebraMap k R)
  let α (A : CommAlgCat.{u} k) := (CommRingCat.isPushout_tensorProduct k R A).flip.isoPushout
  have hα (A : CommAlgCat.{u} k) (r : R) (x : A) :
      (α A).hom (r ⊗ₜ x) = pushout.inr (a A) b r * pushout.inl (a A) b x := by
    have hr := congr($((CommRingCat.isPushout_tensorProduct k R A).flip.inr_isoPushout_hom) r)
    have hl := congr($((CommRingCat.isPushout_tensorProduct k R A).flip.inl_isoPushout_hom) x)
    rw [← hr, ← hl]
    refine Eq.trans (congrArg (α A).hom ?_) (map_mul (α A).hom.hom (r ⊗ₜ 1) (1 ⊗ₜ x))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨NatIso.ofComponents (fun A => Under.isoMk ((e A).toCommRingCatIso ≪≫ α A) ?_)
      fun {A B} f => ?_⟩
  · refine Eq.trans ?_ (CommRingCat.isPushout_tensorProduct k R A).flip.inr_isoPushout_hom
    ext r
    exact congrArg (α A).hom ((he A r 1).trans (congrArg _ (WittVector.one_coeff_zero ..)))
  · ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    let P := Under.pushout b
    let g₁ := (((greenbergRing p k R ⋙ (commAlgCatEquivUnder (.of R)).functor).map f).right ≫
      (e B).toCommRingCatIso.hom ≫ (α B).hom).hom.comp (Ideal.Quotient.mk (greenbergIdeal p k R A))
    let g₂ := ((e A).toCommRingCatIso.hom ≫ (α A).hom ≫
      (((commAlgCatEquivUnder (.of k)).functor ⋙ P).map f).right).hom.comp
        (Ideal.Quotient.mk (greenbergIdeal p k R A))
    have hr : pushout.inr (a A) b ≫ (P.map ((commAlgCatEquivUnder (.of k)).functor.map f)).right =
        pushout.inr (a B) b := pushout.inr_desc _ _ _
    have hl : pushout.inl (a A) b ≫ (P.map ((commAlgCatEquivUnder (.of k)).functor.map f)).right =
        CommRingCat.ofHom f.hom.toRingHom ≫ pushout.inl (a B) b := pushout.inl_desc _ _ _
    change g₁ x = g₂ x
    induction x with
    | zero => exact (map_zero g₁).trans (map_zero g₂).symm
    | add x y hx hy =>
      exact (map_add g₁ x y).trans ((congrArg₂ _ hx hy).trans (map_add g₂ x y).symm)
    | tmul r y =>
      refine (congrArg (α B).hom (he B r _)).trans ((hα B r _).trans ?_)
      refine Eq.trans ?_ (congrArg (P.map ((commAlgCatEquivUnder (.of k)).functor.map f)).right
        ((congrArg (α A).hom (he A r y)).trans (hα A r _))).symm
      refine Eq.trans (congrArg₂ (· * ·) ?_ ?_)
        (map_mul (P.map ((commAlgCatEquivUnder (.of k)).functor.map f)).right.hom _ _).symm
      · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr).symm r
      · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl).symm (y.coeff 0)

end ComplementaryLemmas.Greenberg
