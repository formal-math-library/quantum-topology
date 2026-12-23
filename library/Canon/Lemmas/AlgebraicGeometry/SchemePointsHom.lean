import Canon.DerivedGeometry.SchemePoints
import Mathlib.AlgebraicGeometry.Cover.Open

/-!
# Maps of schemes given on points in algebras

A map of schemes over `k` is determined by what it does on points with values in `k`-algebras, and
every natural map on these points comes from a map of schemes.

## Main results

* `AlgebraicGeometry.Scheme.schemePoints_hom_ext`
* `AlgebraicGeometry.Scheme.exists_hom_schemePoints`,
  `AlgebraicGeometry.Scheme.exists_iso_schemePoints`
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable {k : CommRingCat.{u}} {Z Z' : Over (Spec k)}

/-- An affine point of a scheme over `k` is a point in an algebra. -/
theorem exists_point_left_eq {B : CommRingCat.{u}} (a : Spec B ⟶ Z.left) :
    ∃ (alg : Algebra k B) (s : (algSpec k).obj (op (@CommAlgCat.of k _ B _ alg)) ⟶ Z), s.left = a :=
  ⟨(Spec.preimage (a ≫ Z.hom)).hom.toAlgebra, Over.homMk a (Spec.map_preimage _).symm, rfl⟩

/-- Maps of schemes over `k` that agree on points in algebras are equal. -/
theorem schemePoints_hom_ext {f g : Z ⟶ Z'}
    (h : ∀ (R : CommAlgCat.{u} k) (s : (algSpec k).obj (op R) ⟶ Z), s ≫ f = s ≫ g) : f = g := by
  refine Over.OverMorphism.ext (Z.left.affineCover.hom_ext _ _ fun i => ?_)
  obtain ⟨alg, s, hs⟩ := exists_point_left_eq (Z.left.affineCover.f i)
  rw [← hs]
  exact congrArg CommaMorphism.left (h _ s)

/-- A natural map on points gives equal maps at two points over the same affine point. -/
theorem app_left_comp (τ : (schemePoints k).obj Z ⟶ (schemePoints k).obj Z')
    {R S : CommAlgCat.{u} k} (s : (algSpec k).obj (op R) ⟶ Z) (t : (algSpec k).obj (op S) ⟶ Z)
    (ψ : CommRingCat.of R ⟶ CommRingCat.of S) (h : Spec.map ψ ≫ s.left = t.left) :
    Spec.map ψ ≫ (τ.app R s).left = (τ.app S t).left := by
  let φ : R ⟶ S := CommAlgCat.ofHom
    { toRingHom := ψ.hom
      commutes' := fun c => by
        have : CommRingCat.ofHom (algebraMap k R) ≫ ψ = CommRingCat.ofHom (algebraMap k S) := by
          apply Spec.map_injective
          rw [Spec.map_comp]
          exact ((congrArg (Spec.map ψ ≫ ·) (Over.w s).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.hom) h))).trans (Over.w t)
        exact congrArg (fun m : k ⟶ CommRingCat.of S => m.hom c) this }
  have hst : (algSpec k).map φ.op ≫ s = t := Over.OverMorphism.ext h
  have hnat := ConcreteCategory.congr_hom (τ.naturality φ) s
  exact (congrArg CommaMorphism.left hnat).symm.trans (congrArg (fun r => (τ.app S r).left) hst)

/-- **Every natural map on points in algebras comes from a map of schemes.** -/
theorem exists_hom_schemePoints (τ : (schemePoints k).obj Z ⟶ (schemePoints k).obj Z') :
    ∃ f : Z ⟶ Z', (schemePoints k).map f = τ := by
  choose alg s hs using fun i => exists_point_left_eq (Z.left.affineCover.f i)
  let g : ∀ i, Z.left.affineCover.X i ⟶ Z'.left := fun i =>
    (τ.app (@CommAlgCat.of k _ _ _ (alg i)) (s i)).left
  have hg : ∀ i (R : CommAlgCat.{u} k) (t : (algSpec k).obj (op R) ⟶ Z)
      (a : Spec (.of R) ⟶ Z.left.affineCover.X i), a ≫ Z.left.affineCover.f i = t.left →
      a ≫ g i = (τ.app R t).left := fun i R t a ha => by
    have := app_left_comp τ (s i) t (Spec.preimage a)
      ((congrArg₂ (· ≫ ·) (Spec.map_preimage a) (hs i)).trans ha)
    exact (congrArg (· ≫ g i) (Spec.map_preimage a).symm).trans this
  let f₀ := Z.left.affineCover.glueMorphisms g fun i j => by
    refine (Limits.pullback (Z.left.affineCover.f i) (Z.left.affineCover.f j)).affineCover.hom_ext
      _ _ fun l => ?_
    let P := (Limits.pullback (Z.left.affineCover.f i) (Z.left.affineCover.f j)).affineCover
    obtain ⟨al, t, ht⟩ := exists_point_left_eq
      (P.f l ≫ Limits.pullback.fst _ _ ≫ Z.left.affineCover.f i)
    rw [← Category.assoc, ← Category.assoc]
    refine (hg i _ t _ ((Category.assoc _ _ _).trans ht.symm)).trans (hg j _ t _ ?_).symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (P.f l ≫ ·) Limits.pullback.condition.symm).trans ht.symm)
  have hf₀ : ∀ i, Z.left.affineCover.f i ≫ f₀ = g i := fun i => Cover.ι_glueMorphisms _ _ _ i
  let f : Z ⟶ Z' := Over.homMk f₀ (Z.left.affineCover.hom_ext _ _ fun i => by
    rw [← Category.assoc, hf₀]
    exact (Over.w (τ.app _ (s i))).trans ((Over.w (s i)).symm.trans (congrArg (· ≫ _) (hs i))))
  refine ⟨f, NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun t =>
    Over.OverMorphism.ext ?_)⟩
  let Q := Z.left.affineCover.pullback₁ t.left
  refine Cover.hom_ext Q _ _ fun l => (Q.X l).affineCover.hom_ext _ _ fun m => ?_
  obtain ⟨al, u, hu⟩ := exists_point_left_eq ((Q.X l).affineCover.f m ≫ Q.f l ≫ t.left)
  have h1 := app_left_comp τ t u (Spec.preimage ((Q.X l).affineCover.f m ≫ Q.f l))
    ((congrArg (· ≫ t.left) (Spec.map_preimage _)).trans ((Category.assoc _ _ _).trans hu.symm))
  have h2 := hg l _ u ((Q.X l).affineCover.f m ≫ Limits.pullback.snd t.left _)
    ((Category.assoc _ _ _).trans
      ((congrArg ((Q.X l).affineCover.f m ≫ ·) Limits.pullback.condition.symm).trans hu.symm))
  refine ((congrArg ((Q.X l).affineCover.f m ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f₀) Limits.pullback.condition).trans
      ((Category.assoc _ _ _).trans (congrArg (Limits.pullback.snd t.left _ ≫ ·) (hf₀ l)))))).trans
    ((Category.assoc _ _ _).symm.trans h2)).trans ?_
  exact h1.symm.trans ((congrArg (· ≫ _) (Spec.map_preimage _)).trans (Category.assoc _ _ _))

/-- Schemes over `k` with isomorphic points are isomorphic. -/
theorem exists_iso_schemePoints (τ : (schemePoints k).obj Z ≅ (schemePoints k).obj Z') :
    ∃ i : Z ≅ Z', (schemePoints k).map i.hom = τ.hom := by
  obtain ⟨f, hf⟩ := exists_hom_schemePoints τ.hom
  obtain ⟨g, hg⟩ := exists_hom_schemePoints τ.inv
  have h {W W' : Over (Spec k)} {a b : W ⟶ W'}
      (hab : (schemePoints k).map a = (schemePoints k).map b) : a = b :=
    schemePoints_hom_ext fun R s => ConcreteCategory.congr_hom (NatTrans.congr_app hab R) s
  exact ⟨⟨f, g, h (by rw [Functor.map_comp, hf, hg, τ.hom_inv_id, CategoryTheory.Functor.map_id]),
    h (by rw [Functor.map_comp, hg, hf, τ.inv_hom_id, CategoryTheory.Functor.map_id])⟩, hf⟩

end AlgebraicGeometry.Scheme
