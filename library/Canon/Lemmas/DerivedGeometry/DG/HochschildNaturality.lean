/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DerivedGeometry.DG.HochschildAction
import Canon.Lemmas.DerivedGeometry.DGHom.TensorSecond

/-!
# Hochschild classes act by natural transformations

A map `f : F → G` of semifree modules induces a map of the transforms by any kernel, and it commutes
with the maps of kernels up to the Koszul sign.

## Main results

* `DerivedGeometry.DG.kernelMap N f`: the map of transforms.
* `DerivedGeometry.DG.homComp_kernelClass_kernelMap`: it commutes with the maps of kernels.
* `DerivedGeometry.DG.DiagonalResolution.homComp_transform_kernelMap`: it is compatible with the
  quasi-isomorphism `P ⊗ F → F`.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule DerivedGeometry.Twist

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F G : SemifreeModule R.obj} {n : ℤ}

/-- The map `1 ⊗ f` from `N ⊗ F` to `N ⊗ G`. -/
noncomputable def kernelMap (N : DGModule (CommDGAlgCat.tensor R R).obj)
    (f : homCycles F.toDGModule G.toDGModule n) :
    homCycles (kernelTransform F N) (kernelTransform G N) n :=
  have h := tensorSecond_mem_homCycles (N := N)
    (SemifreeModule.homBaseChange_mem_homCycles (CommDGAlgCat.tensorRight R R).hom f.2)
  ⟨_, ⟨fun hx => h.1.1 hx, fun ha x => h.1.2 ((CommDGAlgCat.tensorLeft R R).hom.map_mem ha) x⟩,
    h.2⟩

/-- The maps of kernels commute with the maps of modules up to the Koszul sign. -/
theorem homComp_kernelClass_kernelMap {N N' : DGModule (CommDGAlgCat.tensor R R).obj} {m l : ℤ}
    (h : n + m = l) (h' : m + n = l) (f : homCycles F.toDGModule G.toDGModule n)
    (b : homHomology N N' m) :
    homComp h (kernelClass G b) (homClass (kernelMap N f)) =
      ((n * m).negOnePow : ℤ) • homComp h' (homClass (kernelMap N' f)) (kernelClass F b) := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  refine congrArg homClass (Subtype.ext ?_)
  exact tensorMap_comp_tensorSecond (F := F.baseChange (CommDGAlgCat.tensorRight R R).hom)
    (G := G.baseChange (CommDGAlgCat.tensorRight R R).hom) b.2.1

/-- The functor with the structure sheaf of the diagonal as kernel is the identity on maps. -/
theorem diagonalTransform_comp_kernelMap (f : homCycles F.toDGModule G.toDGModule n) :
    (diagonalTransform G).1.comp (kernelMap (diagonalModule R) f).1 =
      f.1.comp (diagonalTransform F).1 := by
  let φ := (CommDGAlgCat.tensorRight R R).hom
  let T : (F.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier) :=
    (kernelMap (diagonalModule R) f).1
  let g : (F.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier) := f.1
  suffices H : ∀ x, T x = g x from AddMonoidHom.ext H
  intro x
  induction x using tensor_induction_on (N := DGModule.self R.obj) with
  | zero => exact (map_zero T).trans (map_zero g).symm
  | add x y hx hy =>
    exact (map_add T x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)
  | single i m c hc =>
    let c : R.obj.carrier := c
    have hc : c ∈ R.obj.deg m := hc
    have h1 : T (Finsupp.single i c) = ((n * m).negOnePow : ℤ) • (diagonalModule R).rightMulVec m c
        (SemifreeModule.homBaseChange (F := F) (G := G) φ n g (Finsupp.single i 1)) :=
      tensorSecond_single (N := diagonalModule R) (F := F.baseChange φ) (G := G.baseChange φ) i hc
    have h2 : g (Finsupp.single i c) = twistPow R.obj n c • g (Finsupp.single i 1) :=
      (congrArg g (show Finsupp.single i c = c • Finsupp.single i 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one])).trans
          (map_smul_twist (M := F.toDGModule) (N := G.toDGModule) f.2.1 _ _)
    have h3 : SemifreeModule.homBaseChange (F := F) (G := G) φ n g (Finsupp.single i 1) =
        G.toBaseChange φ (g (Finsupp.single i 1)) := by
      rw [SemifreeModule.homBaseChange_single, twistPow_apply n (SetLike.one_mem_graded _),
        mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, one_smul]
    refine h1.trans (Eq.trans (Finsupp.ext fun j => ?_) h2.symm)
    rw [h3]
    change ((n * m).negOnePow : ℤ) • ((multiplication R).hom.toAlgHom
      (twistPow (CommDGAlgCat.tensor R R).obj m ((CommDGAlgCat.tensorRight R R).hom.toAlgHom
        (g (Finsupp.single i 1) j))) * c) = twistPow R.obj n c * g (Finsupp.single i 1) j
    rw [SemifreeModule.twistPow_map, show (multiplication R).hom.toAlgHom
      ((CommDGAlgCat.tensorRight R R).hom.toAlgHom (g (Finsupp.single i 1) j)) =
        g (Finsupp.single i 1) j from one_mul _, twistPow_apply n hc, smul_mul_assoc,
      mul_eq_twistPow_mul hc]

theorem DiagonalResolution.homComp_transform_kernelMap (P : DiagonalResolution R)
    (f : homCycles F.toDGModule G.toDGModule n) :
    homComp (add_zero n) (homClass (P.transform G)) (homClass (kernelMap P.module.toDGModule f)) =
      homComp (zero_add n) (homClass f) (homClass (P.transform F)) := by
  have h := homComp_kernelClass_kernelMap (N := P.module.toDGModule) (N' := diagonalModule R)
    (add_zero n) (zero_add n) f (homClass P.map)
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
  have h' : homComp (add_zero n) (homClass (diagonalTransform G))
      (homClass (kernelMap (diagonalModule R) f)) =
        homComp (zero_add n) (homClass f) (homClass (diagonalTransform F)) :=
    congrArg homClass (Subtype.ext (diagonalTransform_comp_kernelMap f))
  rw [P.homClass_transform, P.homClass_transform,
    ← homComp_assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n), h,
    homComp_assoc (zero_add n) (add_zero n) (add_zero n) (zero_add n), h',
    homComp_assoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n)]

theorem DiagonalResolution.transformInverse_natural (P : DiagonalResolution R)
    (f : homCycles F.toDGModule G.toDGModule n) :
    homComp (add_zero n) (P.transformInverse G) (homClass f) =
      homComp (zero_add n) (homClass (kernelMap P.module.toDGModule f)) (P.transformInverse F) := by
  refine (SemifreeModule.homComp_bijective (P.isQuasiIsoMap_transform G) n).1 ?_
  rw [homComp_assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n),
    homComp_assoc (zero_add n) (add_zero n) (add_zero n) (zero_add n),
    P.homComp_transform_kernelMap, P.transform_comp_transformInverse,
    ← homComp_assoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),
    P.transform_comp_transformInverse]
  rfl

/-- A map between two retracts commutes with the operators that commute with its lift. -/
theorem homComp_retract {A : DGAlgCat.{u} k} {M N M' N' : DGModule A} {m l : ℤ} (h : n + m = l)
    (h' : m + n = l) {t : homHomology M' M 0} {t' : homHomology N' N 0} {s : homHomology M M' 0}
    {s' : homHomology N N' 0} {f : homHomology M N n} {v : homHomology M' N' n}
    {b : homHomology M' M' m} {b' : homHomology N' N' m} {z : ℤ}
    (ht : homComp (add_zero n) t' v = homComp (zero_add n) f t)
    (hs : homComp (add_zero n) s' f = homComp (zero_add n) v s)
    (hb : homComp h b' v = z • homComp h' v b) :
    homComp h (homComp (zero_add m) (homComp (add_zero m) t' b') s') f =
      z • homComp h' f (homComp (zero_add m) (homComp (add_zero m) t b) s) := by
  rw [← homComp_assoc (add_zero n) (zero_add m) h h, hs,
    homComp_assoc (zero_add n) h h (zero_add l),
    ← homComp_assoc h (add_zero m) (add_zero l) h, hb, map_zsmul,
    homComp_assoc h' (add_zero n) (add_zero l) h', ht,
    ← homComp_assoc (add_zero m) (zero_add n) h' h', map_zsmul, AddMonoidHom.zsmul_apply,
    ← homComp_assoc (zero_add m) h' h' (zero_add l)]

/-- **Hochschild cohomology maps to the graded centre**: the action of a Hochschild class commutes
with every class of maps up to the Koszul sign. -/
theorem DiagonalResolution.actDegree_natural (P : DiagonalResolution R) {m l : ℤ} (h : n + m = l)
    (h' : m + n = l) (b : P.Hochschild m) (f : homHomology F.toDGModule G.toDGModule n) :
    homComp h (P.actDegree G m b) f =
      ((n * m).negOnePow : ℤ) • homComp h' f (P.actDegree F m b) := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
  have key := homComp_retract h h' (P.homComp_transform_kernelMap f) (P.transformInverse_natural f)
    (homComp_kernelClass_kernelMap h h' f b)
  exact key

end DerivedGeometry.DG
