import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SubmoduleFunctor
import Canon.Lemmas.ClassicalLanglands.IndScheme.OfExhaustion

/-!
# Functors exhausted by bounded parts with submodule coordinates

Let `F` be a functor on `k`-algebras over the points of `Y`.  Suppose that for each bound `m` some
points have coordinates, submodules of `A^(ι m)` with projective quotient, which together with the
image in `Y` determine the point, that this is a closed condition, and that every point has
coordinates for some bound.  Then `F` is ind-projective over `Y`.

## Main results

* `AlgebraicGeometry.isIndProjective_of_coordinates`
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits
open Grassmannian (extendSubmodule BasePoint)

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- A point of a scheme over `k` with values in an algebra, as a base point. -/
def toBasePoint {Y : Over (Spec (CommRingCat.of k))} {A : CommAlgCat.{u} k}
    (y : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj A) :
    BasePoint Y.hom A :=
  ⟨y.left, Over.w y⟩

/-- A base point as a point with values in an algebra. -/
def ofBasePoint {Y : Over (Spec (CommRingCat.of k))} {A : CommAlgCat.{u} k}
    (y : BasePoint Y.hom A) : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj A :=
  Over.homMk y.1 y.2

/-- **A functor exhausted by bounded parts with coordinates is ind-projective.** -/
theorem isIndProjective_of_coordinates
    {F : CommAlgCat.{u} (CommRingCat.of k) ⥤ Type (max u w)}
    {Y : Over (Spec (CommRingCat.of k))}
    (p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{w})
    (ι : ℕ → Type u) [∀ m, Fintype (ι m)]
    (P : ∀ (m : ℕ) (A : CommAlgCat.{u} k), F.obj A → Submodule A (ι m → A) → Prop)
    (hmap : ∀ m (A B : CommAlgCat.{u} k) (f : A ⟶ B) a N, P m A a N →
      P m B (F.map f a) (letI := f.hom.toRingHom.toAlgebra; extendSubmodule B N))
    (hproj : ∀ m A a N, P m A a N → Module.Projective A ((ι m → A) ⧸ N))
    (hclosed : ∀ m (A : CommAlgCat.{u} k)
      (y : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj A) (N : Submodule A (ι m → A)),
      Module.Projective A ((ι m → A) ⧸ N) → ∃ J : Ideal A,
        ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
          (∃ a : F.obj B, (p.app B a).down =
              ((Scheme.schemePoints (CommRingCat.of k)).obj Y).map f y ∧
            P m B a (letI := f.hom.toRingHom.toAlgebra; extendSubmodule B N)) ↔
            J ≤ RingHom.ker f.hom.toRingHom)
    (hinj : ∀ m A a a' N, P m A a N → P m A a' N → p.app A a = p.app A a' → a = a')
    (huniq : ∀ m A a N N', P m A a N → P m A a N' → N = N')
    (hmono : ∀ m m' A a N, m ≤ m' → P m A a N → ∃ N', P m' A a N')
    (hexh : ∀ A a, ∃ m N, P m A a N) :
    IsIndProjectiveOnAlgebras p := by
  -- the bounded parts
  let C : ∀ (m : ℕ) (A : Type u) [CommRing A] [Algebra k A], BasePoint Y.hom A →
      Submodule A (ι m → A) → Prop := fun m A _ _ x N =>
    Module.Projective A ((ι m → A) ⧸ N) ∧
      ∃ a : F.obj (CommAlgCat.of k A), (p.app (CommAlgCat.of k A) a).down =
        ofBasePoint (A := CommAlgCat.of k A) x ∧ P m (CommAlgCat.of k A) a N
  have hC : ∀ m (A : Type u) [CommRing A] [Algebra k A] (x : BasePoint Y.hom A)
      (N : Submodule A (ι m → A)), Module.Projective A ((ι m → A) ⧸ N) → ∃ J : Ideal A,
      ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
        C m B (x.map (IsScalarTower.toAlgHom k A B)) (extendSubmodule B N) ↔
          J ≤ RingHom.ker (algebraMap A B) := by
    intro m A _ _ x N hN
    obtain ⟨J, hJ⟩ := hclosed m (CommAlgCat.of k A) (ofBasePoint (A := CommAlgCat.of k A) x) N hN
    refine ⟨J, fun B _ _ _ _ => ?_⟩
    let f : CommAlgCat.of k A ⟶ CommAlgCat.of k B :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
    have halg : f.hom.toRingHom.toAlgebra = (inferInstance : Algebra A B) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    have hy : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).map f
        (ofBasePoint (A := CommAlgCat.of k A) x) =
        ofBasePoint (A := CommAlgCat.of k B) (x.map (IsScalarTower.toAlgHom k A B)) :=
      Over.OverMorphism.ext rfl
    have h := hJ (CommAlgCat.of k B) f
    rw [halg, hy] at h
    exact (and_iff_right (Grassmannian.projective_quotient_extendSubmodule N _)).trans h
  choose Z q hq e he hemap using fun m =>
    Grassmannian.exists_projective_submoduleFunctor (p := Y.hom) (C m) (fun _ _ _ _ _ h => h.1) (hC m)
  let Zo : ℕ → Over (Spec (CommRingCat.of k)) := fun m => Over.mk (q m ≫ Y.hom)
  -- the pair and the point of `F` of a point of `Z m`
  let pr : ∀ m (A : CommAlgCat.{u} k),
      ((Scheme.schemePoints (CommRingCat.of k)).obj (Zo m)).obj A →
      {xN : BasePoint Y.hom A × Submodule A (ι m → A) // C m A xN.1 xN.2} :=
    fun m A z => e m A (toBasePoint z)
  let pt : ∀ m (A : CommAlgCat.{u} k),
      ((Scheme.schemePoints (CommRingCat.of k)).obj (Zo m)).obj A → F.obj A :=
    fun m A z => (pr m A z).2.2.choose
  have hpt : ∀ m A z, P m A (pt m A z) (pr m A z).1.2 := fun m A z =>
    (pr m A z).2.2.choose_spec.2
  have hptp : ∀ m A z, (p.app A (pt m A z)).down = z ≫ Over.homMk (U := Zo m) (q m) rfl := by
    intro m A z
    refine Eq.trans (pr m A z).2.2.choose_spec.1 ?_
    exact Over.OverMorphism.ext (he m A (toBasePoint z))
  have hnat : ∀ m {A B : CommAlgCat.{u} k} (f : A ⟶ B) z,
      F.map f (pt m A z) =
        pt m B (((Scheme.schemePoints (CommRingCat.of k)).obj (Zo m)).map f z) := by
    intro m A B f z
    let _ : Algebra A B := f.hom.toRingHom.toAlgebra
    have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.hom.commutes c).symm
    have hz : toBasePoint (((Scheme.schemePoints (CommRingCat.of k)).obj (Zo m)).map f z) =
        (toBasePoint z).map (IsScalarTower.toAlgHom k A B) := Subtype.ext rfl
    have hN : (pr m B (((Scheme.schemePoints (CommRingCat.of k)).obj (Zo m)).map f z)).1.2 =
        extendSubmodule B (pr m A z).1.2 := by
      simp only [pr, hz]
      exact hemap m A B (toBasePoint z)
    refine hinj m B _ _ _ (hmap m A B f _ _ (hpt m A z)) (hN ▸ hpt m B _) (ULift.ext _ _ ?_)
    rw [hptp]
    refine (congrArg ULift.down (NatTrans.naturality_apply p f (pt m A z))).trans ?_
    show _ ≫ (p.app A (pt m A z)).down = _
    rw [hptp]
    exact (Category.assoc _ _ _).symm
  have hinjZ : ∀ m A, Function.Injective (pt m A) := by
    intro m A z z' h
    have hy : z ≫ Over.homMk (U := Zo m) (q m) rfl = z' ≫ Over.homMk (U := Zo m) (q m) rfl := by
      rw [← hptp, ← hptp, h]
    have h1 : pr m A z = pr m A z' := Subtype.ext (Prod.ext
      (Subtype.ext ((he m A (toBasePoint z)).trans
        ((congrArg CommaMorphism.left hy).trans (he m A (toBasePoint z')).symm)))
      (huniq m A (pt m A z) _ _ (hpt m A z) (h ▸ hpt m A z')))
    exact Over.OverMorphism.ext (congrArg Subtype.val ((e m A).injective h1))
  have hrange : ∀ m A a N, P m A a N → ∃ z, pt m A z = a := by
    intro m A a N hP
    let x : BasePoint Y.hom A := toBasePoint (p.app A a).down
    have hx : ofBasePoint x = (p.app A a).down := Over.OverMorphism.ext rfl
    let xN : {xN : BasePoint Y.hom A × Submodule A (ι m → A) // C m A xN.1 xN.2} :=
      ⟨(x, N), hproj m A a N hP, a, hx.symm, hP⟩
    let z : ((Scheme.schemePoints (CommRingCat.of k)).obj (Zo m)).obj A :=
      Over.homMk ((e m A).symm xN).1 ((e m A).symm xN).2
    have hpr : pr m A z = xN := (e m A).apply_symm_apply xN
    refine ⟨z, hinj m A _ _ N ?_ hP (ULift.ext _ _ ?_)⟩
    · have := hpt m A z
      rwa [hpr] at this
    · rw [hptp, ← hx]
      refine Over.OverMorphism.ext ((he m A _).symm.trans ?_)
      show ((e m A) (toBasePoint z)).1.1.1 = x.1
      exact congrArg (fun v => v.1.1.1) hpr
  let κ : ∀ m, (Scheme.schemePoints (CommRingCat.of k)).obj (Zo m) ⋙ uliftFunctor.{w} ⟶ F :=
    fun m => { app := fun A => ↾fun z => pt m A z.down
               naturality := fun A B f => by
                 ext z
                 exact (hnat m f z.down).symm }
  refine isIndProjective_of_exhaustion p Zo κ (fun m => Over.homMk (q m) rfl) (fun m => hq m)
    (fun m => ?_) (fun m A z z' h => ULift.ext _ _ (hinjZ m A h)) (fun m A z => ?_) fun A a => ?_
  · ext A z
    exact ULift.ext _ _ (hptp m A z.down).symm
  · obtain ⟨N', hN'⟩ := hmono m (m + 1) A _ _ m.le_succ (hpt m A z.down)
    obtain ⟨z', hz'⟩ := hrange (m + 1) A _ N' hN'
    exact ⟨⟨z'⟩, hz'⟩
  · obtain ⟨m, N, hN⟩ := hexh A a
    obtain ⟨z, hz⟩ := hrange m A a N hN
    exact ⟨m, ⟨z⟩, hz⟩

end AlgebraicGeometry
