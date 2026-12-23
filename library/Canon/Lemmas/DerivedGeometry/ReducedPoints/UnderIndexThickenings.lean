import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedIndex
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Thickenings
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.RingTheory.FiniteStability

/-!
# Thickenings under an index

Let `A` be reduced, `r` an index with a surjection `π : P → r` from an algebra of finite type and
`x` an algebra of finite type over `A` with a map from `r` to its reduced quotient. The joint point
of `x` and `P` in that reduced quotient has thickenings, again under `r`, and both `x` and the
thickenings of `π` map to them naturally.

## Main definitions

* `ReducedPoints.underObj`, `ReducedPoints.underHom`, `ReducedPoints.underLift`: objects, maps and
  functors under an index.
* `ReducedPoints.thickeningsOver`, `ReducedPoints.generatorsOver`: the thickenings over `A`.
* `ReducedPoints.underThickenings`, `ReducedPoints.generatorTower`, with `toUnderThickening` and
  `fromGeneratorTower`.
-/

universe u v w

open CategoryTheory Opposite TensorProduct
open scoped CategoryTheory.Prod

namespace ReducedPoints

variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k} [IsReduced A] {r : Index A}
  {P : Type u} [CommRing P] [Algebra k P]

/-- The algebra of an object under an index. -/
noncomputable abbrev underAlg (x : UnderIndex r) : CommAlgCat.{u} k :=
  x.right.obj.left

/-- The map from the index to the reduced quotient. -/
noncomputable abbrev indexMap (x : UnderIndex r) :
    r.obj.left →ₐ[k] underAlg x ⧸ nilradical (underAlg x) :=
  underIndexMap x

/-- The map from the index is over `A`. -/
theorem reductionHom_indexMap (x : UnderIndex r) (c : r.obj.left) :
    reductionHom A x.right.obj (indexMap x c) = r.obj.hom.hom c :=
  AlgHom.congr_fun (reductionHom_comp_underIndexMap x) c

/-- The reduced quotient of a map is the induced map. -/
theorem nilradicalReduction_map_mk {B C : CommAlgCat.{u} k} (f : B ⟶ C) (b : B) :
    ((CommAlgCat.nilradicalReduction k).map f).hom (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (f.hom b) :=
  rfl

variable (π : P →ₐ[k] r.obj.left) (hπ : Function.Surjective π)

/-- A map under an index from a map over `A` compatible with the maps from the index. -/
noncomputable def underHom {x y : UnderIndex r} (f : x.right.obj ⟶ y.right.obj)
    (hw : ∀ p, ∃ b, indexMap x (π p) = Ideal.Quotient.mk _ b ∧
      indexMap y (π p) = Ideal.Quotient.mk _ (f.left.hom b)) :
    x ⟶ y :=
  StructuredArrow.homMk (ObjectProperty.homMk f)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun c => by
      obtain ⟨p, rfl⟩ := hπ c
      obtain ⟨b, hb, hb'⟩ := hw p
      exact ((congrArg ((CommAlgCat.nilradicalReduction k).map f.left).hom hb).trans
        (nilradicalReduction_map_mk f.left b)).trans hb'.symm))))

/-- Maps under an index are determined by the maps over `A`. -/
theorem underHom_ext {x y : UnderIndex r} {f g : x ⟶ y} (h : f.right.hom = g.right.hom) :
    f = g :=
  StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ h)

/-- A map under an index respects the maps from it. -/
theorem indexMap_map {x y : UnderIndex r} (h : x ⟶ y) (c : r.obj.left) :
    ((CommAlgCat.nilradicalReduction k).map h.right.hom.left).hom (indexMap x c) = indexMap y c :=
  AlgHom.congr_fun (underIndexMap_comp h) c

/-- An algebra over `A` under `P`, with nilpotent image of the kernel of `π`, is under the
index. -/
noncomputable def underObj (T : Over A) (hT : Algebra.FiniteType k T.left) (q : P →ₐ[k] T.left)
    (hq : ∀ p, T.hom.hom (q p) = r.obj.hom.hom (π p))
    (hn : ∀ p, π p = 0 → IsNilpotent (q p)) : UnderIndex r :=
  let q' : P →ₐ[k] T.left ⧸ nilradical T.left := (Ideal.Quotient.mkₐ k _).comp q
  let g : r.obj.left →ₐ[k] T.left ⧸ nilradical T.left :=
    AlgHom.liftOfSurjective π hπ q' fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 (hn p hp))
  StructuredArrow.mk (Y := (⟨T, hT⟩ : (isFiniteTypeOver A).FullSubcategory))
    (ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom g)
      (CommAlgCat.hom_ext (AlgHom.ext fun c => by
        obtain ⟨p, rfl⟩ := hπ c
        show (reductionHom A T) (g (π p)) = _
        rw [show g (π p) = q' p from AlgHom.liftOfSurjective_apply π hπ q' _ p]
        exact hq p))))

/-- The map from the index to a new object, on generators. -/
theorem indexMap_underObj (T : Over A) (hT : Algebra.FiniteType k T.left) (q : P →ₐ[k] T.left)
    (hq : ∀ p, T.hom.hom (q p) = r.obj.hom.hom (π p))
    (hn : ∀ p, π p = 0 → IsNilpotent (q p)) (p : P) :
    indexMap (underObj π hπ T hT q hq hn) (π p) = Ideal.Quotient.mk (nilradical T.left) (q p) :=
  AlgHom.liftOfSurjective_apply π hπ ((Ideal.Quotient.mkₐ k _).comp q) _ p

section Lift

variable {C : Type w} [Category.{v} C] (F : C ⥤ Over A)
  (hF : ∀ c, Algebra.FiniteType k (F.obj c).left) (q : ∀ c, P →ₐ[k] (F.obj c).left)
  (hq : ∀ c p, (F.obj c).hom.hom (q c p) = r.obj.hom.hom (π p))
  (hn : ∀ c p, π p = 0 → IsNilpotent (q c p))
  (hnat : ∀ ⦃c d⦄ (f : c ⟶ d) p, (F.map f).left.hom (q c p) = q d p)

/-- A diagram over `A` naturally under `P`, as a diagram under the index. -/
noncomputable def underLift : C ⥤ UnderIndex r where
  obj c := underObj π hπ (F.obj c) (hF c) (q c) (hq c) (hn c)
  map {c _} f := underHom π hπ (F.map f) fun p =>
    ⟨q c p, indexMap_underObj π hπ _ _ _ _ _ p,
      (indexMap_underObj π hπ _ _ _ _ _ p).trans (congrArg _ (hnat f p).symm)⟩
  map_id c := underHom_ext (F.map_id c)
  map_comp f g := underHom_ext (F.map_comp f g)

end Lift

/-- The point of an object in its reduced quotient. -/
noncomputable abbrev reducedPoint (x : UnderIndex r) :
    underAlg x →ₐ[k] underAlg x ⧸ nilradical (underAlg x) :=
  Ideal.Quotient.mkₐ k _

/-- The point of `P` in the reduced quotient of an object. -/
noncomputable abbrev generatorMap (x : UnderIndex r) :
    P →ₐ[k] underAlg x ⧸ nilradical (underAlg x) :=
  (indexMap x).comp π

/-- The point of a joint point in `A`. -/
noncomputable abbrev jointPointOver (x : UnderIndex r) : underAlg x ⊗[k] P →ₐ[k] A :=
  (reductionHom A x.right.obj).comp (jointPoint (reducedPoint x) (generatorMap π x))

/-- The point of the generators in a joint point. -/
theorem jointPointOver_one_tmul (x : UnderIndex r) (p : P) :
    jointPointOver π x (1 ⊗ₜ p) = r.obj.hom.hom (π p) := by
  show (reductionHom A x.right.obj)
    (jointPoint (reducedPoint x) (generatorMap π x) (1 ⊗ₜ p)) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
  exact reductionHom_indexMap x (π p)

/-- The point of the algebra in a joint point. -/
theorem jointPointOver_tmul_one (x : UnderIndex r) (b : underAlg x) :
    jointPointOver π x (b ⊗ₜ 1) = x.right.obj.hom.hom b := by
  show (reductionHom A x.right.obj)
    (jointPoint (reducedPoint x) (generatorMap π x) (b ⊗ₜ 1)) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  rfl

/-- The map of joint points along a map under the index. -/
theorem jointPoint_map {x y : UnderIndex r} (h : x ⟶ y) (z : underAlg x ⊗[k] P) :
    jointPoint (reducedPoint y) (generatorMap π y)
        (Algebra.TensorProduct.map h.right.hom.left.hom (AlgHom.id k P) z) =
      ((CommAlgCat.nilradicalReduction k).map h.right.hom.left).hom
        (jointPoint (reducedPoint x) (generatorMap π x) z) := by
  refine AlgHom.congr_fun (φ₁ := (jointPoint (reducedPoint y) (generatorMap π y)).comp
    (Algebra.TensorProduct.map h.right.hom.left.hom (AlgHom.id k P))) (φ₂ :=
      ((CommAlgCat.nilradicalReduction k).map h.right.hom.left).hom.comp
        (jointPoint (reducedPoint x) (generatorMap π x))) ?_ z
  refine Algebra.TensorProduct.ext' fun b p => ?_
  show jointPoint (reducedPoint y) (generatorMap π y)
      (Algebra.TensorProduct.map h.right.hom.left.hom (AlgHom.id k P) (b ⊗ₜ p)) =
    ((CommAlgCat.nilradicalReduction k).map h.right.hom.left).hom
      (jointPoint (reducedPoint x) (generatorMap π x) (b ⊗ₜ p))
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul]
  exact (congrArg₂ (fun s t => s * t) (nilradicalReduction_map_mk h.right.hom.left b).symm
    (indexMap_map h (π p)).symm).trans (map_mul _ _ _).symm

/-- The map of joint points over `A`. -/
theorem jointPointOver_map {x y : UnderIndex r} (h : x ⟶ y) (z : underAlg x ⊗[k] P) :
    jointPointOver π y (Algebra.TensorProduct.map h.right.hom.left.hom (AlgHom.id k P) z) =
      jointPointOver π x z := by
  refine (congrArg (reductionHom A y.right.obj) (jointPoint_map π h z)).trans ?_
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
    (jointPoint (reducedPoint x) (generatorMap π x) z)
  exact (congrArg (fun t => (reductionHom A y.right.obj)
      (((CommAlgCat.nilradicalReduction k).map h.right.hom.left).hom t)) hb.symm).trans
    ((congr(($(Over.w h.right.hom)).hom b) :).trans
      (congrArg (reductionHom A x.right.obj) hb))

/-- The kernel of a joint point to the reduced quotient. -/
noncomputable abbrev jointIdeal (x : UnderIndex r) : Ideal (underAlg x ⊗[k] P) :=
  RingHom.ker (jointPoint (reducedPoint x) (generatorMap π x))

/-- Maps under the index carry the powers of the kernels to each other. -/
theorem jointIdeal_pow_le {x y : UnderIndex r} (h : x ⟶ y) {m n : ℕ} (hmn : n ≤ m) :
    jointIdeal π x ^ m ≤
      (jointIdeal π y ^ n).comap
        (Algebra.TensorProduct.map h.right.hom.left.hom (AlgHom.id k P)) := by
  refine Ideal.map_le_iff_le_comap.mp ?_
  rw [Ideal.map_pow]
  refine (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_) m).trans
    (Ideal.pow_le_pow_right hmn)
  exact (jointPoint_map π h z).trans ((congrArg _ (RingHom.mem_ker.1 hz)).trans (map_zero _))

/-- The thickenings, over `A`. -/
noncomputable def thickeningsOver : ℕᵒᵖ × UnderIndex r ⥤ Over A where
  obj c := Over.mk (CommAlgCat.ofHom (Ideal.Quotient.liftₐ (jointIdeal π c.2 ^ (c.1.unop + 1))
    (jointPointOver π c.2) fun z hz => by
      exact (congrArg (reductionHom A c.2.right.obj)
        (RingHom.mem_ker.1 (Ideal.pow_le_self (Nat.succ_ne_zero _) hz))).trans (map_zero _)))
  map {c d} f := Over.homMk (CommAlgCat.ofHom (Ideal.quotientMapₐ _
      (Algebra.TensorProduct.map f.2.right.hom.left.hom (AlgHom.id k P))
      (jointIdeal_pow_le π f.2 (Nat.succ_le_succ (leOfHom f.1.unop)))))
    (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k
      (AlgHom.ext fun z => jointPointOver_map π f.2 z)))
  map_id c := Over.OverMorphism.ext (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k
    (Algebra.TensorProduct.ext' fun _ _ => rfl)))
  map_comp f g := Over.OverMorphism.ext (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k
    (Algebra.TensorProduct.ext' fun _ _ => rfl)))

omit [IsReduced A] in
/-- The maps between the thickenings of `π` are over the point, followed by any map. -/
theorem comp_generatorPoint_factor {R : Type u} [CommRing R] [Algebra k R]
    (g : r.obj.left →ₐ[k] R) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : RingHom.ker π ^ m ≤ RingHom.ker π ^ n) :
    (g.comp (generatorPoint π hn)).comp (Ideal.Quotient.factorₐ k h) =
      g.comp (generatorPoint π hm) :=
  Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl)

omit [IsReduced A] in
/-- The transition map of a thickening of `π` to itself is the identity. -/
theorem factor_generatorThickening_refl {m : ℕ} (h : RingHom.ker π ^ m ≤ RingHom.ker π ^ m) :
    Ideal.Quotient.factorₐ k h = AlgHom.id k (generatorThickening π m) :=
  Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl)

/-- The thickenings of `π` alone, over `A`. -/
noncomputable def generatorsOver : ℕᵒᵖ ⥤ Over A where
  obj j := Over.mk (CommAlgCat.ofHom (r.obj.hom.hom.comp (generatorPoint π j.unop.succ_ne_zero)))
  map {i j} g := Over.homMk (CommAlgCat.ofHom (Ideal.Quotient.factorₐ k
      (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom g.unop)))))
    (CommAlgCat.hom_ext (comp_generatorPoint_factor π r.obj.hom.hom i.unop.succ_ne_zero
      j.unop.succ_ne_zero _))
  map_id j := Over.OverMorphism.ext (CommAlgCat.hom_ext (factor_generatorThickening_refl π _))
  map_comp _ _ := Over.OverMorphism.ext (CommAlgCat.hom_ext
    (Ideal.Quotient.factorₐ_comp (R₁ := k) _ _).symm)

/-- An algebra over `A` maps to its thickenings. -/
noncomputable def toThickeningsOver (m : ℕ) (x : UnderIndex r) :
    x.right.obj ⟶ (thickeningsOver π).obj (op m, x) :=
  Over.homMk (CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeLeft))
    (CommAlgCat.hom_ext (AlgHom.ext fun b => jointPointOver_tmul_one π x b))

/-- The thickenings of `π` map to the thickenings. -/
noncomputable def fromGeneratorsOver (m : ℕ) (x : UnderIndex r) :
    (generatorsOver π).obj (op m) ⟶ (thickeningsOver π).obj (op m, x) :=
  Over.homMk (CommAlgCat.ofHom (Ideal.quotientMapₐ _ Algebra.TensorProduct.includeRight <|
      Ideal.map_le_iff_le_comap.mp <| by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun p hp => by
          simp [RingHom.mem_ker, RingHom.mem_ker.1 hp]) _))
    (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k
      (AlgHom.ext fun p => jointPointOver_one_tmul π x p)))

/-- The thickenings of the generators are natural. -/
theorem fromGeneratorsOver_map (m : ℕ) {x y : UnderIndex r} (h : x ⟶ y) :
    fromGeneratorsOver π m x ≫ (thickeningsOver π).map (𝟙 (op m) ×ₘ h) =
      fromGeneratorsOver π m y :=
  Over.OverMorphism.ext (CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (AlgHom.ext fun p => by
    show Ideal.Quotient.mk _ (Algebra.TensorProduct.map h.right.hom.left.hom (AlgHom.id k P)
      ((1 : underAlg x) ⊗ₜ p)) = Ideal.Quotient.mk _ ((1 : underAlg y) ⊗ₜ p)
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl)))

/-- The inclusions in the thickenings are natural. -/
theorem toThickeningsOver_map (m : ℕ) {x y : UnderIndex r} (h : x ⟶ y) :
    toThickeningsOver π m x ≫ (thickeningsOver π).map (𝟙 (op m) ×ₘ h) =
      h.right.hom ≫ toThickeningsOver π m y :=
  Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun b => by
    show Ideal.Quotient.mk _ (Algebra.TensorProduct.map h.right.hom.left.hom (AlgHom.id k P)
      (b ⊗ₜ (1 : P))) = Ideal.Quotient.mk _ (h.right.hom.left.hom b ⊗ₜ (1 : P))
    rw [Algebra.TensorProduct.map_tmul]
    rfl))

/-- The kernel of `π` is nilpotent in a thickening. -/
theorem isNilpotent_one_tmul (m : ℕ) (x : UnderIndex r) {p : P} (hp : π p = 0) :
    IsNilpotent (Ideal.Quotient.mk (jointIdeal π x ^ (m + 1)) ((1 : underAlg x) ⊗ₜ[k] p)) :=
  ⟨m + 1, by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.pow_mem_pow (by simp [RingHom.mem_ker, hp]) _)⟩

/-- A generator and an element of the algebra with its point differ nilpotently in a thickening. -/
theorem isNilpotent_one_tmul_sub (m : ℕ) (x : UnderIndex r) {p : P} {b : underAlg x}
    (hb : indexMap x (π p) = Ideal.Quotient.mk _ b) :
    IsNilpotent (Ideal.Quotient.mk (jointIdeal π x ^ (m + 1)) ((1 : underAlg x) ⊗ₜ[k] p) -
      Ideal.Quotient.mk (jointIdeal π x ^ (m + 1)) (b ⊗ₜ[k] (1 : P))) :=
  ⟨m + 1, by
    rw [← map_sub, ← map_pow]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow ?_ _)
    rw [RingHom.mem_ker, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one, sub_eq_zero]
    exact hb⟩

omit [IsReduced A] in
/-- The kernel of `π` is nilpotent in a thickening of `π`. -/
theorem isNilpotent_mk (m : ℕ) {p : P} (hp : π p = 0) :
    IsNilpotent (Ideal.Quotient.mk (RingHom.ker π ^ (m + 1)) p) :=
  ⟨m + 1, by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (RingHom.mem_ker.2 hp) _)⟩

variable [Algebra.FiniteType k P]

/-- The thickenings under the index, as a functor of the stage and the object. -/
noncomputable def underThickeningsPair : ℕᵒᵖ × UnderIndex r ⥤ UnderIndex r :=
  underLift π hπ (thickeningsOver π)
    (fun c => by
      have : Algebra.FiniteType k (underAlg c.2) := c.2.right.property
      exact ((Algebra.FiniteType.trans this
        (inferInstance : Algebra.FiniteType (underAlg c.2) (underAlg c.2 ⊗[k] P))).of_surjective
          (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)))
    (fun _ => (Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeRight)
    (fun c p => jointPointOver_one_tmul π c.2 p)
    (fun c _ hp => isNilpotent_one_tmul π c.1.unop c.2 hp)
    (fun c d f p => by
      show Ideal.Quotient.mk _ (Algebra.TensorProduct.map f.2.right.hom.left.hom (AlgHom.id k P)
        ((1 : underAlg c.2) ⊗ₜ p)) = Ideal.Quotient.mk _ ((1 : underAlg d.2) ⊗ₜ p)
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl)

/-- The thickenings, as a tower of functors under the index. -/
noncomputable def underThickenings : ℕᵒᵖ ⥤ UnderIndex r ⥤ UnderIndex r :=
  Functor.curryObj (underThickeningsPair π hπ)

/-- The thickenings of `π` alone, as a tower under the index. -/
noncomputable def generatorTower : ℕᵒᵖ ⥤ UnderIndex r :=
  underLift π hπ (generatorsOver π)
    (fun _ => (inferInstance : Algebra.FiniteType k P).of_surjective (Ideal.Quotient.mkₐ k _)
      (Ideal.Quotient.mkₐ_surjective k _))
    (fun _ => Ideal.Quotient.mkₐ k _) (fun _ _ => rfl)
    (fun (j : ℕᵒᵖ) _ hp => isNilpotent_mk π j.unop hp)
    (fun _ _ _ _ => rfl)

/-- The map from the index to a thickening, on generators. -/
theorem indexMap_underThickenings (m : ℕ) (x : UnderIndex r) (p : P) :
    indexMap (((underThickenings π hπ).obj (op m)).obj x) (π p) =
      Ideal.Quotient.mk (nilradical ((thickeningsOver π).obj (op m, x)).left)
        (Ideal.Quotient.mk _ ((1 : underAlg x) ⊗ₜ[k] p)) :=
  indexMap_underObj π hπ _ _ _ (fun p => jointPointOver_one_tmul π x p)
    (fun _ hp => isNilpotent_one_tmul π m x hp) p

/-- The map from the index to a thickening of `π`, on generators. -/
theorem indexMap_generatorTower (m : ℕ) (p : P) :
    indexMap ((generatorTower π hπ).obj (op m)) (π p) =
      Ideal.Quotient.mk (nilradical ((generatorsOver π).obj (op m)).left)
        (Ideal.Quotient.mk _ p) :=
  indexMap_underObj π hπ ((generatorsOver π).obj (op m))
    ((inferInstance : Algebra.FiniteType k P).of_surjective (Ideal.Quotient.mkₐ k _)
      (Ideal.Quotient.mkₐ_surjective k _))
    (Ideal.Quotient.mkₐ k (RingHom.ker π ^ (m + 1))) (fun _ => rfl)
    (fun _ hp => isNilpotent_mk π m hp) p

/-- An object maps naturally to its thickenings. -/
noncomputable def toUnderThickening (m : ℕ) :
    𝟭 (UnderIndex r) ⟶ (underThickenings π hπ).obj (op m) where
  app x := underHom π hπ (toThickeningsOver π m x) fun p => by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (indexMap x (π p))
    refine ⟨b, hb.symm, (indexMap_underThickenings π hπ m x p).trans
      ((Ideal.Quotient.eq).2 (mem_nilradical.2 (isNilpotent_one_tmul_sub π m x hb.symm)))⟩
  naturality _ _ h := underHom_ext (toThickeningsOver_map π m h).symm

/-- The thickenings of `π` map naturally to the thickenings. -/
noncomputable def fromGeneratorTower (m : ℕ) :
    (Functor.const (UnderIndex r)).obj ((generatorTower π hπ).obj (op m)) ⟶
      (underThickenings π hπ).obj (op m) where
  app x := underHom π hπ (fromGeneratorsOver π m x) fun p =>
    ⟨Ideal.Quotient.mk _ p, indexMap_generatorTower π hπ m p,
      indexMap_underThickenings π hπ m x p⟩
  naturality _ _ h := underHom_ext ((Category.id_comp _).trans (fromGeneratorsOver_map π m h).symm)

end ReducedPoints
