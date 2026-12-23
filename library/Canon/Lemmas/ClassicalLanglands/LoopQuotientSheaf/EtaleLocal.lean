import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.SmoothFpqc
import Canon.Lemmas.RingTheory.SmoothEtaleSection
import Mathlib.RingTheory.RingHom.Etale

/-!
# Étale local lifts to the loop group of a smooth group

For a smooth affine group `G` the projection `LG → LG/L⁺G` has sections locally for smooth
coverings, and over an infinite field locally for étale ones.

See more: X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Remark 1.3.8.

## Main results

* `AlgebraicGeometry.exists_smooth_map_eq_loopQuotientPoint`: lifts over a smooth covering algebra.
* `AlgebraicGeometry.exists_etale_map_eq_loopQuotientPoint`: lifts over an étale covering algebra.
-/

noncomputable section

universe u

open CategoryTheory Opposite HopfAlgebra TensorProduct Algebra.TensorProduct

namespace AlgebraicGeometry

/-- **A point of the quotient `LG/L⁺G` of a smooth group is the class of a loop** over some smooth
covering algebra. -/
theorem exists_smooth_map_eq_loopQuotientPoint {k H : Type u} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] {R : CommAlgCat.{u} k} (x : (loopQuotient k H).obj R) :
    ∃ (C : CommAlgCat.{u} k) (ψ : R ⟶ C) (l : LoopGroup k H C),
      ψ.hom.toRingHom.Smooth ∧ ψ.hom.toRingHom.FaithfullyFlat ∧
        (loopQuotient k H).map ψ x = loopQuotientPoint k H C l := by
  obtain ⟨S, hS, hS'⟩ := exists_cover_loopQuotientPoint x
  obtain ⟨ι, _, Z, φ, hmem, hflat, hsurj⟩ := exists_finite_flat_family_of_mem hS
  choose g hg using fun i => hS' _ (φ i) (hmem i)
  let (i : ι) : Algebra R (Z i) := (φ i).hom.toRingHom.toAlgebra
  have (i : ι) : IsScalarTower k R (Z i) :=
    IsScalarTower.of_algebraMap_eq fun r => ((φ i).hom.commutes r).symm
  have (i : ι) : Module.Flat R (Z i) := RingHom.flat_algebraMap_iff.1 (hflat i)
  have : Module.FaithfullyFlat R (∀ i, Z i) := faithfullyFlat_pi hsurj
  obtain ⟨l, hl⟩ := LoopGroup.exists_map_eval_eq g
  have hpull (i : ι) {W : CommAlgCat.{u} k} (b : Z i ⟶ W) :
      (loopQuotient k H).map (φ i ≫ b) x = loopQuotientPoint k H W (loopBaseChange b (g i)) := by
    rw [Functor.map_comp_apply, hg, loopQuotientPoint_baseChange]
  obtain ⟨C, ψ, l', hψ, hψ', key⟩ := exists_smooth_loop (A := R) (g := l)
    (loopQuotientPoint_pullback_eq fun i j => by
      rw [hl, hl]
      refine (hpull i (CommAlgCat.ofHom ((includeLeft : Z i →ₐ[R] Z i ⊗[R] Z j).restrictScalars k)
        : Z i ⟶ CommAlgCat.of k (Z i ⊗[R] Z j))).symm.trans (Eq.trans ?_
          (hpull j (CommAlgCat.ofHom ((includeRight : Z j →ₐ[R] Z i ⊗[R] Z j).restrictScalars k)
            : Z j ⟶ CommAlgCat.of k (Z i ⊗[R] Z j))))
      refine congrArg (fun f => (loopQuotient k H).map f x) (CommAlgCat.hom_ext (AlgHom.ext
        fun r => ?_))
      exact ((includeLeft : Z i →ₐ[R] Z i ⊗[R] Z j).commutes r).trans
        ((includeRight : Z j →ₐ[R] Z i ⊗[R] Z j).commutes r).symm)
  obtain ⟨V, χ, χ', hcomm, hχ, hχ'⟩ := exists_flat_family_baseChange φ hflat hsurj ψ
  refine ⟨C, ψ, l', hψ, hψ', loopQuotient_ext_of_flat_family χ hχ hχ' fun i => ?_⟩
  rw [← Functor.map_comp_apply, hcomm, hpull,
    key _ (χ i) (CommAlgCat.ofHom (Pi.evalAlgHom k (fun i => Z i) i) ≫ χ' i) (hcomm i),
    Functor.map_comp_apply, loopQuotientPoint_baseChange, loopQuotientPoint_baseChange]
  exact congrArg (fun g => loopQuotientPoint k H _ (loopBaseChange (χ' i) g)) (hl i).symm

/-- **The projection `LG → LG/L⁺G` of a smooth group over an infinite field has sections étale
locally.** -/
theorem exists_etale_map_eq_loopQuotientPoint {k H : Type u} [Field k] [Infinite k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] {R : CommAlgCat.{u} k} (x : (loopQuotient k H).obj R) :
    ∃ (C : CommAlgCat.{u} k) (ψ : R ⟶ C) (l : LoopGroup k H C),
      ψ.hom.toRingHom.Etale ∧ ψ.hom.toRingHom.FaithfullyFlat ∧
        (loopQuotient k H).map ψ x = loopQuotientPoint k H C l := by
  obtain ⟨C, ψ, l, hψ, hψ', h⟩ := exists_smooth_map_eq_loopQuotientPoint x
  let : Algebra R C := ψ.hom.toRingHom.toAlgebra
  have : Algebra.Smooth R C := hψ
  obtain ⟨S, _, _, hS, hS', ⟨f⟩⟩ := Algebra.Smooth.exists_etale_faithfullyFlat_algHom k
    (R := R) (A := C) (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hψ').2
  let : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun _ => rfl
  let f' : C ⟶ CommAlgCat.of k S := CommAlgCat.ofHom
    { f with commutes' := fun r => (congrArg f (ψ.hom.commutes r).symm).trans (f.commutes _) }
  refine ⟨CommAlgCat.of k S, CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S), loopBaseChange f' l,
    RingHom.etale_algebraMap.2 hS, RingHom.faithfullyFlat_algebraMap_iff.2 hS', ?_⟩
  rw [← loopQuotientPoint_baseChange, ← h, ← Functor.map_comp_apply]
  exact congrArg (fun g => (loopQuotient k H).map g x)
    (CommAlgCat.hom_ext (AlgHom.ext fun r => (f.commutes r).symm))

end AlgebraicGeometry
