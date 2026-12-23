import Canon.Lemmas.ComplementaryLemmas.Greenberg.Points
import Canon.Lemmas.ComplementaryLemmas.Greenberg.Ring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# The Greenberg transform over a ring of truncated Witt vectors

Let `k` be a perfect ring of characteristic `p` and suppose that `R_n`, the ring `R` modulo the
`n`-th power of its maximal ideal, is the ring `W_n(k)` of Witt vectors of length `n`.  Then the
Greenberg transform of level `n` takes a scheme over `R_n` to its points in the rings `W_n(A)`, and
since such a Witt vector is a list of `n` elements of `A`, it takes the affine line to affine
`n`-space.

## Main results

* `nonempty_greenbergRing_iso`: the ring attached to a `k`-algebra `A` is `W_n(A)`.
* `nonempty_greenbergTransform_iso`: the transform of `X` is `A ↦ X(W_n(A))`.
* `isGreenbergTransform_affineLine`: affine `n`-space is the transform of the affine line.
* `ker_algebraMap_quotient`: the assumption holds for the Witt vectors of a perfect field.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace ComplementaryLemmas.Greenberg

/-- Points of a scheme over a quotient ring are points over the ring. -/
noncomputable def pointsFunctorMapIso {B C : CommRingCat.{u}} (a : B ⟶ C)
    (ha : Function.Surjective a) (X : Over (Spec C)) :
    pointsFunctor X ≅ Under.map a ⋙ pointsFunctor ((Over.map (Spec.map a)).obj X) :=
  have : IsClosedImmersion (Spec.map a) := IsClosedImmersion.spec_of_surjective a ha
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun f := Over.homMk (V := (Over.map (Spec.map a)).obj X) f.left
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Spec.map a) (Over.w f))).trans
          (Spec.map_comp _ _).symm)
      invFun f := Over.homMk (V := X) f.left ((cancel_mono (Spec.map a)).1
        (((Category.assoc _ _ _).trans (Over.w f)).trans (Spec.map_comp _ _)))
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ => rfl

attribute [local instance] wittAlgebra

/-- The map `W_n(f)` is `f` on each coordinate. -/
theorem coeff_map {p : ℕ} [Fact p.Prime] {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x : TruncatedWittVector p n A) (i : Fin n) :
    (TruncatedWittVector.map p f x).coeff i = f (x.coeff i) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n A x
  rw [TruncatedWittVector.map_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.map_coeff]

section Ring

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p] {n : ℕ}
  {R : Type u} [CommRing R] [Algebra (WittVector p k) R]

/-- If `R` is a quotient of `W(k)` isomorphic to `W_n(k)`, then `R(A)` is `W_n(A)`. -/
theorem nonempty_greenbergRing_iso
    (hR : Function.Surjective (algebraMap (WittVector p k) R))
    (hn : RingHom.ker (algebraMap (WittVector p k) R) = RingHom.ker (WittVector.truncate n)) :
    Nonempty (greenbergRing p k R ⋙ (commAlgCatEquivUnder (.of R)).functor ⋙
      Under.map (CommRingCat.ofHom (algebraMap (WittVector p k) R)) ≅
        WittVector.truncatedFunctor p k n) := by
  choose e he using fun A : CommAlgCat.{u} k =>
    exists_quotient_ringEquiv_of_ker_eq (p := p) (k := k) (A := A) (fun _ => rfl) hR hn
  refine ⟨NatIso.ofComponents (fun A => Under.isoMk (e A).toCommRingCatIso ?_) fun {A B} f => ?_⟩
  · ext x
    refine Eq.trans (congrArg (e A) ?_) (he A (WittVector.map (algebraMap k A) x))
    exact congrArg (Ideal.Quotient.mk _) (Algebra.TensorProduct.tmul_one_eq_one_tmul x)
  · ext x
    obtain ⟨y, hy⟩ := WittVector.truncate_surjective p n A (e A x)
    obtain rfl := (e A).injective ((he A y).trans hy)
    refine (he B (WittVector.map f.hom.toRingHom y)).trans ?_
    exact ((congrArg (TruncatedWittVector.map p f.hom.toRingHom) (he A y)).trans
      (TruncatedWittVector.map_truncate p f.hom.toRingHom y)).symm

end Ring

/-- The points of an affine scheme are the homomorphisms from its ring. -/
noncomputable def pointsAlgSpecIso (B : CommRingCat.{u}) (P : CommAlgCat.{u} B) :
    coyoneda.obj (op P) ≅
      (commAlgCatEquivUnder B).functor ⋙ pointsFunctor ((algSpec B).obj (op P)) :=
  NatIso.ofComponents (fun A => ((opEquiv (op A) (op P)).symm.trans
    algSpec.fullyFaithful.homEquiv).toIso) (fun f => by
      ext x
      exact (algSpec B).map_comp f.op x.op) ≪≫ (pointsIso _).symm

/-- The points of the affine line are the elements. -/
noncomputable def pointsAffineLineIso (S : Type u) [CommRing S] :
    forget (CommAlgCat.{u} S) ≅ coyoneda.obj (op (CommAlgCat.of S (Polynomial S))) :=
  NatIso.ofComponents (fun A => Equiv.toIso
    { toFun a := CommAlgCat.ofHom (Polynomial.aeval (a : A))
      invFun f := f.hom Polynomial.X
      left_inv a := Polynomial.aeval_X (a : A)
      right_inv _ := CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _)) }) fun f =>
    by
      ext a
      exact CommAlgCat.hom_ext (Polynomial.algHom_ext ((Polynomial.aeval_X _).trans
        (congrArg f.hom (Polynomial.aeval_X _).symm)))

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p] {n : ℕ}
  {R : Type u} [CommRing R] [IsLocalRing R]
  [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)]

/-- If `R_n` is the ring `W_n(k)`, then the Greenberg transform of level `n` of a scheme `X` over
`R_n` is the functor that sends `A` to the points of `X` in `W_n(A)`. -/
theorem nonempty_greenbergTransform_iso
    (hR : Function.Surjective
      (algebraMap (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)))
    (hn : RingHom.ker (algebraMap (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)) =
      RingHom.ker (WittVector.truncate n))
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)))) :
    Nonempty (greenbergTransform p k R n X ≅ greenbergRealization p k n
      ((Over.map (Spec.map (CommRingCat.ofHom
        (algebraMap (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n))))).obj X)) := by
  obtain ⟨θ⟩ := nonempty_greenbergRing_iso hR hn
  exact ⟨Functor.isoWhiskerLeft (greenbergRing p k _ ⋙ (commAlgCatEquivUnder (.of _)).functor)
    (pointsFunctorMapIso (CommRingCat.ofHom _) hR X) ≪≫ Functor.isoWhiskerRight θ (pointsFunctor _)⟩

/-- **Affine space**: if `R_n` is the ring `W_n(k)`, then affine `n`-space over `k` is the Greenberg
transform of level `n` of the affine line over `R_n`. -/
theorem isGreenbergTransform_affineLine
    (hR : Function.Surjective
      (algebraMap (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)))
    (hn : RingHom.ker (algebraMap (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)) =
      RingHom.ker (WittVector.truncate n)) :
    IsGreenbergTransform p k R n
      ((algSpec (.of _)).obj (op (.of _ (Polynomial (R ⧸ IsLocalRing.maximalIdeal R ^ n)))))
      ((algSpec (.of k)).obj (op (.of k (MvPolynomial (Fin n) k)))) := by
  obtain ⟨θ⟩ := nonempty_greenbergRing_iso hR hn
  let e (A : CommAlgCat.{u} k) : (greenbergRing p k (R ⧸ IsLocalRing.maximalIdeal R ^ n)).obj A ≃+*
      TruncatedWittVector p n A :=
    ((Under.forget _).mapIso (θ.app A)).commRingCatIsoToRingEquiv
  have he {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x) :
      e B (((greenbergRing p k (R ⧸ IsLocalRing.maximalIdeal R ^ n)).map f).hom x) =
        TruncatedWittVector.map p f.hom.toRingHom (e A x) :=
    RingHom.congr_fun (congrArg (fun g => g.right.hom) (θ.hom.naturality f)) x
  refine ⟨(pointsAlgSpecIso (.of k) (.of k (MvPolynomial (Fin n) k))).symm ≪≫
    NatIso.ofComponents (fun A => Equiv.toIso ?_) ?_ ≪≫
    Functor.isoWhiskerLeft (greenbergRing p k (R ⧸ IsLocalRing.maximalIdeal R ^ n))
      (pointsAffineLineIso _ ≪≫ pointsAlgSpecIso (.of _) _)⟩
  · exact
      { toFun φ := (e A).symm (TruncatedWittVector.mk p fun i => φ.hom (MvPolynomial.X i))
        invFun x := CommAlgCat.ofHom (MvPolynomial.aeval (e A x).coeff)
        left_inv φ := CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i =>
          (MvPolynomial.aeval_X _ i).trans (by rw [RingEquiv.apply_symm_apply]; rfl))
        right_inv x := (e A).symm_apply_eq.2 (TruncatedWittVector.ext fun i =>
          MvPolynomial.aeval_X _ i) }
  · intro A B f
    ext φ
    exact (e B).symm_apply_eq.2 ((he f _).trans ((congrArg (TruncatedWittVector.map p _)
      ((e A).apply_symm_apply _)).trans (TruncatedWittVector.ext fun i => coeff_map _ _ i))).symm

/-- For `R = W(k)` with a perfect field `k`, the ring `R_n` is `W_n(k)`. -/
theorem ker_algebraMap_quotient (k : Type u) [Field k] [CharP k p] [PerfectRing k p] (n : ℕ) :
    RingHom.ker (algebraMap (WittVector p k)
      (WittVector p k ⧸ IsLocalRing.maximalIdeal (WittVector p k) ^ n)) =
        RingHom.ker (WittVector.truncate n) := by
  ext x
  rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, (WittVector.irreducible p).maximalIdeal_eq,
    Ideal.span_singleton_pow, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    WittVector.mem_ker_truncate]

/-- The affine line over `W_n(k)` has affine `n`-space over `k` as its Greenberg transform. -/
theorem isGreenbergTransform_affineLine_wittVector (k : Type u) [Field k] [CharP k p]
    [PerfectRing k p] (n : ℕ) :
    IsGreenbergTransform p k (WittVector p k) n
      ((algSpec (.of _)).obj (op (.of _ (Polynomial
        (WittVector p k ⧸ IsLocalRing.maximalIdeal (WittVector p k) ^ n)))))
      ((algSpec (.of k)).obj (op (.of k (MvPolynomial (Fin n) k)))) :=
  isGreenbergTransform_affineLine Ideal.Quotient.mk_surjective (ker_algebraMap_quotient k n)

end ComplementaryLemmas.Greenberg
