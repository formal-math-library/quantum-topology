import Canon.CobordismLurie.DualPartRec
import Canon.CobordismLurie.DualPartRec.Witnesses.DiscreteTargets
import Canon.CobordismLurie.DualPartRec.Witnesses.FdVect
import Canon.CobordismLurie.DualPartRec.Witnesses.OrderedGroup
import Canon.CobordismLurie.RecursiveAdjoints.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.HoMonoidal.Sanity
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.MonoidalFunEval

/-!
# Tests for the part with duals in the recursive sense

A category with duals is its own part with duals, factorisations exist and are unique up to
homotopy, and the part with duals is determined up to equivalence. In dimension one the invertible
elements of a monoid, and the finite-dimensional among the vector spaces, are the part with
duals; neither the trivial part of the integers nor the collapse of the integers to the trivial
monoid is one. In dimension two the part with duals of the ordered integers keeps only the
equalities. In dimension three the double bar construction of the naturals is not its own
part with duals.  In every dimension an abelian group, a Picard groupoid with discrete levels, has
duals and is its own part with duals.
-/

namespace CobordismLurie.DualPartRecSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  DualPartRecWitnesses

variable {n : ℕ}

variable {Cfd Cfd' C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

theorem funPostcomp_id (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (K) :
    (funPostcomp D (𝟙 C)).app K = 𝟙 _ := by
  show coherentNat.postcomp _ (Functor.uncurry.map (𝟙 C)) = _
  rw [CategoryTheory.Functor.map_id, coherentNat.postcomp_id]
  rfl

/-- A category with duals is its own part with duals, and only such a category. -/
theorem isDualPartRec_id_iff :
    IsDualPartRec (𝟙 C) ↔ ∃ h : IsSymmetricMonoidalComplete C, HasDualsRec C h := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun D _ _ => ?_⟩⟩
  rw [funPostcomp_id]
  exact isWeakEquivalence_id _

/-- Every functor from a category with duals factors through the part with duals up to homotopy. -/
theorem exists_factor {i : Cfd ⟶ C} (h : IsDualPartRec i)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDualsRec D hD) (F : (symmMonoidalFun D C).Obj) :
    ∃ f : (symmMonoidalFun D Cfd).Obj,
      SSet.π₀.mk (((funPostcomp D i).app (op (zeroIndex n))).app (op ⦋0⦌) f) =
        SSet.π₀.mk F := by
  obtain ⟨x, hx⟩ := (IsWeakEquivalence.bijective_mapπ₀ (h.2 D hD hd)).2 (SSet.π₀.mk F)
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective x
  exact ⟨f, hx⟩

/-- The factorisation through the part with duals is unique up to homotopy. -/
theorem factor_unique {i : Cfd ⟶ C} (h : IsDualPartRec i)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDualsRec D hD) {f g : (symmMonoidalFun D Cfd).Obj}
    (hfg : SSet.π₀.mk (((funPostcomp D i).app (op (zeroIndex n))).app (op ⦋0⦌) f) =
      SSet.π₀.mk (((funPostcomp D i).app (op (zeroIndex n))).app (op ⦋0⦌) g)) :
    SSet.π₀.mk f = SSet.π₀.mk g :=
  (IsWeakEquivalence.bijective_mapπ₀ (h.2 D hD hd)).1 hfg

/-- Two parts with duals of the same category are compared by functors over it in both
directions. -/
theorem exists_comparison {i : Cfd ⟶ C} (h : IsDualPartRec i) {i' : Cfd' ⟶ C}
    (h' : IsDualPartRec i') :
    (∃ f : (symmMonoidalFun Cfd' Cfd).Obj,
      SSet.π₀.mk (((funPostcomp Cfd' i).app (op (zeroIndex n))).app (op ⦋0⦌) f) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans i')) ∧
    ∃ g : (symmMonoidalFun Cfd Cfd').Obj,
      SSet.π₀.mk (((funPostcomp Cfd i').app (op (zeroIndex n))).app (op ⦋0⦌) g) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans i) :=
  by
  obtain ⟨⟨hc, hd⟩, -⟩ := id h
  obtain ⟨⟨hc', hd'⟩, -⟩ := id h'
  exact ⟨exists_factor h hc' hd' _, exists_factor h' hc hd _⟩

/-- Composition with `i` takes the functor of a transformation to the functor of the composite. -/
theorem funPostcomp_ofNatTrans {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : D ⟶ Cfd)
    (i : Cfd ⟶ C) :
    ((funPostcomp D i).app (op (zeroIndex n))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      symmMonoidalFun.ofNatTrans (F ≫ i) := by
  refine (coherentNat.postcomp_ofNatTrans _ (Functor.uncurry.map i)).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- The part with duals is determined up to equivalence: functors over `C` in both directions
between two such parts compose to functors homotopic to the identities. -/
theorem comparison_comp_homotopic_id {i : Cfd ⟶ C} (h : IsDualPartRec i) {i' : Cfd' ⟶ C}
    {g : Cfd ⟶ Cfd'} {f : Cfd' ⟶ Cfd} (hg : g ≫ i' = i) (hf : f ≫ i = i') :
    SSet.π₀.mk (symmMonoidalFun.ofNatTrans (g ≫ f)) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (𝟙 Cfd)) := by
  obtain ⟨⟨hc, hd⟩, -⟩ := id h
  refine factor_unique h hc hd ?_
  rw [funPostcomp_ofNatTrans, funPostcomp_ofNatTrans, Category.assoc, hf, hg, Category.id_comp]

/-- Two parts with duals receive the same functors up to homotopy from every category with
duals, compatibly with the maps to `C`. -/
theorem exists_equiv_π₀_functors {i : Cfd ⟶ C} (h : IsDualPartRec i) {i' : Cfd' ⟶ C}
    (h' : IsDualPartRec i') {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDualsRec D hD) :
    ∃ e : SSet.π₀ (symmMonoidalFun D Cfd).core ≃ SSet.π₀ (symmMonoidalFun D Cfd').core,
      ∀ x, SSet.mapπ₀ ((funPostcomp D i').app (op (zeroIndex n))) (e x) =
        SSet.mapπ₀ ((funPostcomp D i).app (op (zeroIndex n))) x :=
  ⟨(Equiv.ofBijective _ (IsWeakEquivalence.bijective_mapπ₀ (h.2 D hD hd))).trans
      (Equiv.ofBijective _ (IsWeakEquivalence.bijective_mapπ₀ (h'.2 D hD hd))).symm,
    fun _ => Equiv.ofBijective_apply_symm_apply _
      (IsWeakEquivalence.bijective_mapπ₀ (h'.2 D hD hd)) _⟩

/-- A map over `C` between two parts with duals is an equivalence as seen by every category with
duals: composition with it is a weak homotopy equivalence of spaces of functors. -/
theorem isWeakEquivalence_funPostcomp_comparison {i : Cfd ⟶ C} (h : IsDualPartRec i)
    {i' : Cfd' ⟶ C} (h' : IsDualPartRec i') {g : Cfd ⟶ Cfd'} (hg : g ≫ i' = i)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDualsRec D hD) :
    IsWeakEquivalence ((funPostcomp D g).app (op (zeroIndex n))) := by
  refine IsWeakEquivalence.of_comp_right (h'.2 D hD hd) ?_
  show IsWeakEquivalence (coherentNat.postcomp _ (Functor.uncurry.map g) ≫
    coherentNat.postcomp _ (Functor.uncurry.map i'))
  rw [← coherentNat.postcomp_comp, ← Functor.map_comp, hg]
  exact h.2 D hD hd

/-- Under a functor from a category with duals into `C`, every object goes to an object joined by a
path to the image of an object of the part with duals of `C`. -/
theorem exists_path_to_image_of_functor {i : Cfd ⟶ C} (h : IsDualPartRec i)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDualsRec D hD) (F : D ⟶ C) (x : (D.obj (1 : ℕ)).Obj) :
    ∃ y : (Cfd.obj (1 : ℕ)).Obj,
      SSet.π₀.mk (((i.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) y) =
        SSet.π₀.mk (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  obtain ⟨f, hf⟩ := exists_factor h hD hd (symmMonoidalFun.ofNatTrans F)
  refine ⟨(symmMonoidalFun.evalObj Cfd x).app (op ⦋0⦌) f, ?_⟩
  have h1 : (coherentNat.postcomp _ (Functor.uncurry.map i) :
        (symmMonoidalFun D Cfd).core ⟶ (symmMonoidalFun D C).core) ≫
          symmMonoidalFun.evalObj C x =
      symmMonoidalFun.evalObj Cfd x ≫ (i.app (1 : ℕ)).app (op (zeroIndex n)) := by
    rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
    exact coherentNat.postcomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _
  have h2 := congrArg (SSet.mapπ₀ (symmMonoidalFun.evalObj C x)) hf
  refine Eq.trans ?_ (h2.trans ?_)
  · exact (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) f) h1)).symm
  · show SSet.π₀.mk ((symmMonoidalFun.evalObj C x).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans F)) = _
    rw [symmMonoidalFun.evalObj_app_ofNatTrans]
    rfl

/-- If `C` itself has duals, every object of `C` is joined by a path to the image of an object of
its part with duals. -/
theorem exists_path_to_image {i : Cfd ⟶ C} (h : IsDualPartRec i)
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDualsRec C hC) (x : (C.obj (1 : ℕ)).Obj) :
    ∃ y : (Cfd.obj (1 : ℕ)).Obj,
      SSet.π₀.mk (((i.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) y) =
        SSet.π₀.mk x :=
  exists_path_to_image_of_functor h hC hd (𝟙 C) x

/-- In dimension one every object in the essential image of a part with duals is fully
dualizable. -/
theorem isFullyDualizable_of_isEquivalentObj_image
    {Cfd C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} {i : Cfd ⟶ C} (h : IsDualPartRec i)
    {d : (Cfd.obj (1 : ℕ)).Obj} {x : (C.obj (1 : ℕ)).Obj}
    (he : IsEquivalentObj (C.obj (1 : ℕ))
      (((i.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d) x) :
    IsFullyDualizable C x := by
  obtain ⟨⟨hA, hd⟩, -⟩ := h
  exact ⟨Cfd, i, d, hA.1, (hasDualsRec_one_iff_hasDuals hA).1 hd, he⟩

/-- The zero homomorphism from the trivial monoid to the integers, on tuples. -/
def zeroTuples : gammaOfMonoid PUnit.{1} ⟶ gammaOfMonoid ℤ where
  app m := ↾fun (_ : Fin m → PUnit.{1}) (_ : Fin m) => (0 : ℤ)
  naturality {m k} f := by
    ext x
    funext j
    change (0 : ℤ) = ∑ i : Fin m, if f.hom.toFun i.succ = j.succ then (0 : ℤ) else 0
    simp

/-- The map from the trivial monoid to the integers, as discrete symmetric monoidal categories. -/
def zeroToInt (n : ℕ) : monoidGamma n PUnit.{1} ⟶ monoidGamma n ℤ :=
  Functor.whiskerRight zeroTuples (SimplicialObject.const Type ⋙ Functor.const _)

/-- The trivial part of the integers is symmetric monoidal complete and is not the part with
duals: every integer has a dual, and `1` is not in its image. -/
theorem not_isDualPartRec_zeroToInt (n : ℕ) (hd : HasDualsRec (monoidGamma n ℤ)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n ℤ)) :
    ¬ IsDualPartRec (zeroToInt n) := by
  intro h
  obtain ⟨y, hy⟩ := exists_path_to_image h
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n ℤ) hd
    (fun _ : Fin 1 => (1 : ℤ))
  have h1 := congrArg (fun q => π₀DiscreteEquiv (Fin 1 → ℤ) q 0) hy
  change (0 : ℤ) = 1 at h1
  exact absurd h1 (by decide)

/-! ### Functors into a discrete target -/

section Discrete

/-- A dualizable element of a monoid is invertible. -/
theorem isAddUnit_of_isDualizable (M : Type) [AddCommMonoid M]
    (hC : IsSymmetricMonoidal (gammaOne M)) (a : M)
    (h : CobordismLow.IsDualizable (C := gammaOne M) hC (fun _ => a)) : IsAddUnit a := by
  let m := (hoSymmMonoidal hC).1
  obtain ⟨e⟩ := h
  obtain ⟨y, hy⟩ := hoCat.mk_bijective.2 e.rightDual
  have hy' : y = fun _ => y 0 := funext fun j => by rw [Subsingleton.elim j 0]
  obtain ⟨key, -⟩ := hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M) e.exact.coevaluation'
  rw [← hy, hy'] at key
  have h2 := hoSymmMonoidal_gammaOne M
  exact IsAddUnit.of_add_eq_zero (y 0)
    (congrFun (hoCat.mk_bijective.1 (h2.2.symm.trans (key.trans (h2.1 a (y 0))))) 0).symm

variable {n : ℕ} {M : Type} [AddCommMonoid M] {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The levels of the discrete category of a monoid are discrete. -/
theorem hasDiscreteLevels_monoidGamma (n : ℕ) (M : Type) [AddCommMonoid M] :
    HasDiscreteLevels (monoidGamma n M) := fun d => ⟨Fin d.1 → M, rfl⟩

variable (hD : IsSymmetricMonoidal (D ⋙ underlyingOne n))

include hD in
/-- The value at a dualizable object is invertible. -/
theorem val_object (hd : ∀ x, CobordismLow.IsDualizable hD x) {K : SSet.{0}}
    {φ : CFam D (monoidGamma n M) K}
    (hφ : φ.IsCoherent) (v : K _⦋0⦌) (y : (((D ⋙ underlyingOne n).obj (1 : ℕ))).Obj) :
    IsAddUnit (((φ.evalAt (((1 : ℕ), op ((firstIndexFunctor n).obj (zeroIndex 1)))
        : SegalGamma × _)
      (y, pt _)).app (op ⦋0⦌) v : Fin 1 → M) 0) := by
  let T : D ⟶ monoidGamma n M := Functor.fullyFaithfulUncurry.preimage
    (strictPart (hasDiscreteLevels_monoidGamma n M) hφ v)
  let T₁ : D ⋙ underlyingOne n ⟶ gammaOne M := Functor.whiskerRight T (underlyingOne n)
  have hC : IsSymmetricMonoidal (gammaOne M) := isSymmetricMonoidal_gammaOne M
  have h := CobordismLow.DualLink.isDualizable_objMap hD hC T₁ (hd y)
  have hT : NUpleSimplicialSpace.objMap (T₁.app (1 : ℕ)) y = fun _ =>
      ((φ.evalAt (((1 : ℕ), op ((firstIndexFunctor n).obj (zeroIndex 1))) : SegalGamma × _)
        (y, pt _)).app (op ⦋0⦌) v : Fin 1 → M) 0 := by
    refine Eq.trans (strictValue_app φ v
      (((1 : ℕ), op ((firstIndexFunctor n).obj (zeroIndex 1))) : SegalGamma × _) y)
      (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
  rw [hT] at h
  exact isAddUnit_of_isDualizable M hC _ h

include hD in
/-- All values are tuples of invertible elements. -/
theorem val_units (hd : ∀ x, CobordismLow.IsDualizable hD x)
    {K : SSet.{0}} {φ : CFam D (monoidGamma n M) K}
    (hφ : φ.IsCoherent) (v : K _⦋0⦌) (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (y : ((Functor.uncurry.obj D).obj d) _⦋0⦌) (β : Fin d.1) :
    IsAddUnit (((φ.evalAt d (y, pt d)).app (op ⦋0⦌) v : Fin d.1 → M) β) := by
  obtain ⟨m, k⟩ := d
  let γ : @Quiver.Hom (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) _ (m, k) ((1 : ℕ), k) :=
    ((SegalGamma.segalMorphism m β : @Quiver.Hom SegalGamma _ m (1 : ℕ)), 𝟙 k)
  let i : @Quiver.Hom (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) _ ((1 : ℕ), k)
      ((1 : ℕ), op (zeroIndex n)) :=
    (𝟙 _, (show zeroIndex n ⟶ k.unop from fun j =>
      SimplexCategory.const ⦋0⦌ (k.unop j) 0).op)
  let j : @Quiver.Hom (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) _
      ((1 : ℕ), op (zeroIndex n))
      ((1 : ℕ), op ((firstIndexFunctor n).obj (zeroIndex 1))) :=
    (𝟙 _, (toZero ((firstIndexFunctor n).obj (zeroIndex 1))).op)
  let y₁ := ((Functor.uncurry.obj D).map γ).app _ y
  let y₂ := ((Functor.uncurry.obj D).map i).app _ y₁
  let y₃ := ((Functor.uncurry.obj D).map j).app _ y₂
  have e₁ := val_map (hasDiscreteLevels_monoidGamma n M) hφ v γ y
  have e₂ := val_map (hasDiscreteLevels_monoidGamma n M) hφ v i y₁
  have e₃ := val_map (hasDiscreteLevels_monoidGamma n M) hφ v j y₂
  have key : ∀ (w : Fin 1 → M),
      (gammaOfMonoid M).map (@CategoryStruct.id SegalGamma _ (1 : ℕ)) w = w :=
    fun w => ConcreteCategory.congr_hom ((gammaOfMonoid M).map_id (1 : ℕ)) w
  have f₃ := congrFun (e₃.trans (key _)) 0
  have f₂ := congrFun (e₂.trans (key _)) 0
  have f₁ := congrFun e₁ 0
  have g := gammaOfMonoid_map_segalMorphism M m β
    ((φ.evalAt (m, k) (y, pt _)).app (op ⦋0⦌) v) 0
  exact (g.symm.trans (f₁.symm.trans (f₂.symm.trans f₃.symm))) ▸ val_object hD hd hφ v y₃

/-- The zero homomorphism from the trivial monoid to the natural numbers, on tuples. -/
def zeroToNatTuples : gammaOfMonoid PUnit.{1} ⟶ gammaOfMonoid ℕ where
  app m := ↾fun (_ : Fin m → PUnit.{1}) (_ : Fin m) => (0 : ℕ)
  naturality {m k} f := by
    ext x
    funext j
    change (0 : ℕ) = ∑ i : Fin m, if f.hom.toFun i.succ = j.succ then (0 : ℕ) else 0
    simp

/-- The inclusion of the trivial monoid into the natural numbers. -/
def zeroToNat (n : ℕ) : monoidGamma n PUnit.{1} ⟶ monoidGamma n ℕ :=
  Functor.whiskerRight zeroToNatTuples (SimplicialObject.const Type ⋙ Functor.const _)

include hD in
/-- All functors into `ℕ` from a category with dualizable objects factor through `0`, uniquely. -/
theorem isIso_postcomp_zeroToNat (hd : ∀ x, CobordismLow.IsDualizable hD x) :
    IsIso ((funPostcomp D (zeroToNat n)).app (op (zeroIndex n))) :=
  isIso_postcomp_of_values (hasDiscreteLevels_monoidGamma n ℕ) _
    (fun _ => ⟨fun _ _ _ => discrete_hom_ext fun _ => funext fun _ => rfl⟩)
    (fun d => discrete.map (↾fun (_ : Fin d.1 → ℕ) (_ : Fin d.1) => PUnit.unit))
    fun _ _ hφ v d y => funext fun β => by
      obtain ⟨b, hb⟩ := (val_units hD hd hφ v d y β).exists_neg
      change 0 = _
      omega

/-- The inclusion of the invertible elements, on tuples. -/
def unitsTuples (M : Type) [AddCommMonoid M] : gammaOfMonoid (AddUnits M) ⟶ gammaOfMonoid M where
  app m := ↾fun (x : Fin m → AddUnits M) (j : Fin m) => ((x j : AddUnits M) : M)
  naturality {m k} f := by
    ext x
    funext j
    change AddUnits.coeHom M (∑ i : Fin m, if f.hom.toFun i.succ = j.succ then x i else 0) =
      ∑ i : Fin m, if f.hom.toFun i.succ = j.succ then ((x i : AddUnits M) : M) else 0
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl

/-- The inclusion of the group of invertible elements into a monoid, as discrete symmetric
monoidal categories. -/
def unitsIncl (n : ℕ) (M : Type) [AddCommMonoid M] :
    monoidGamma n (AddUnits M) ⟶ monoidGamma n M :=
  Functor.whiskerRight (unitsTuples M) (SimplicialObject.const Type ⋙ Functor.const _)

open Classical in
/-- An element as an invertible one, and zero if it is not invertible. -/
noncomputable def toUnit (M : Type) [AddCommMonoid M] (a : M) : AddUnits M :=
  if h : IsAddUnit a then h.addUnit else 0

theorem coe_toUnit {a : M} (h : IsAddUnit a) : ((toUnit M a : AddUnits M) : M) = a := by
  rw [toUnit, dif_pos h]
  exact h.addUnit_spec

/-- The inclusion is injective in every level. -/
theorem mono_unitsIncl (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    Mono ((Functor.uncurry.map (unitsIncl n M)).app d) :=
  ⟨fun _ _ h => discrete_hom_ext fun x => funext fun β => AddUnits.ext
    (congrFun (congrArg (fun a => a.app (op ⦋0⦌) x) h) β)⟩

include hD in
/-- All functors into a monoid from a category with dualizable objects factor through the
invertible elements, uniquely. -/
theorem isIso_postcomp_unitsIncl (hd : ∀ x, CobordismLow.IsDualizable hD x) :
    IsIso ((funPostcomp D (unitsIncl n M)).app (op (zeroIndex n))) :=
  isIso_postcomp_of_values (hasDiscreteLevels_monoidGamma n M) _
    (fun d => mono_unitsIncl d)
    (fun d => discrete.map (↾fun (w : Fin d.1 → M) (β : Fin d.1) => toUnit M (w β)))
    fun _ _ hφ v d y => funext fun β => coe_toUnit (val_units hD hd hφ v d y β)

end Discrete

/-! ### Examples in dimension one -/

/-- A group, as a discrete category, has duals in dimension one. -/
theorem hasDualsRec_monoidGamma_one (M : Type) [AddCommMonoid M] (hM : ∀ a : M, IsAddUnit a) :
    HasDualsRec (monoidGamma 1 M)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 1 M) :=
  (hasDualsRec_one_iff _).2 ((CobordismLow.DualLink.hasDuals_iff_forall_isDualizable _).1
    ((hasDuals_monoidGamma_iff M 1).2 hM))

/-- The trivial part of the integers is not the part with duals, as the integers have duals. -/
theorem not_isDualPartRec_zeroToInt_one : ¬ IsDualPartRec (zeroToInt 1) :=
  not_isDualPartRec_zeroToInt 1 (hasDualsRec_monoidGamma_one ℤ fun a => AddGroup.isAddUnit a)

/-- In dimension one the trivial monoid is the part with duals of the natural numbers: the only
natural number with a dual is `0`. -/
theorem isDualPartRec_zeroToNat_one : IsDualPartRec (zeroToNat 1) := by
  refine ⟨⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 1 PUnit.{1},
    hasDualsRec_monoidGamma_one PUnit.{1} fun a => isAddUnit_of_subsingleton a⟩,
    fun D hD hd => ?_⟩
  have := isIso_postcomp_zeroToNat (isSymmetricMonoidal_comp_underlyingOne hD) hd.1
  exact isWeakEquivalence_of_isIso _

/-- In dimension one the invertible elements of a monoid are its part with duals: the part is
spanned by the objects that have duals. -/
theorem isDualPartRec_unitsIncl (M : Type) [AddCommMonoid M] :
    IsDualPartRec (unitsIncl 1 M) := by
  refine ⟨⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 1 (AddUnits M),
    hasDualsRec_monoidGamma_one (AddUnits M) fun a => AddGroup.isAddUnit a⟩, fun D hD hd => ?_⟩
  have := isIso_postcomp_unitsIncl (M := M) (isSymmetricMonoidal_comp_underlyingOne hD) hd.1
  exact isWeakEquivalence_of_isIso _

/-- The integers, which have duals, are not the part with duals of the trivial monoid: the zero
endomorphism and the identity lie over one functor and differ at `1`. -/
theorem not_isDualPartRec_intToUnit :
    ∀ c : monoidGamma 1 ℤ ⟶ monoidGamma 1 PUnit.{1}, ¬ IsDualPartRec c := fun c h => by
  have e := factor_unique h (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 1 ℤ)
    (hasDualsRec_monoidGamma_one ℤ fun a => AddGroup.isAddUnit a)
    (f := symmMonoidalFun.ofNatTrans (𝟙 (monoidGamma 1 ℤ)))
    (g := symmMonoidalFun.ofNatTrans (c ≫ zeroToInt 1))
    (by
      rw [funPostcomp_ofNatTrans, funPostcomp_ofNatTrans]
      congr 2
      ext m K : 4
      exact discrete_hom_ext fun x => Subsingleton.elim (α := Fin m → PUnit.{1}) _ _)
  have e2 := congrArg (SSet.mapπ₀
    (symmMonoidalFun.evalObj (monoidGamma 1 ℤ) (fun _ : Fin 1 => (1 : ℤ)))) e
  have e3 : SSet.π₀.mk (X := discrete.obj (Fin 1 → ℤ)) (fun _ => (1 : ℤ)) =
      SSet.π₀.mk (fun _ => (0 : ℤ)) :=
    ((congrArg SSet.π₀.mk (symmMonoidalFun.evalObj_app_ofNatTrans (𝟙 (monoidGamma 1 ℤ))
      (fun _ : Fin 1 => (1 : ℤ)))).symm.trans e2).trans
      (congrArg SSet.π₀.mk (symmMonoidalFun.evalObj_app_ofNatTrans (c ≫ zeroToInt 1)
      (fun _ : Fin 1 => (1 : ℤ))))
  have h4 := congrArg (fun q => π₀DiscreteEquiv (Fin 1 → ℤ) q 0) e3
  exact absurd (show (1 : ℤ) = 0 from h4) (by decide)

/-- A map out of the trivial monoid into the natural numbers is the zero map. -/
theorem eq_zeroToNat (i : monoidGamma 1 PUnit.{1} ⟶ monoidGamma 1 ℕ) : i = zeroToNat 1 := by
  ext m k : 4
  refine discrete_hom_ext (fun x => ?_)
  let u : @Quiver.Hom SegalGamma _ (0 : ℕ) m := SegalGamma.ofFun (fun j => j.elim0)
  have h := ConcreteCategory.congr_hom
    (congrArg (fun η => (η.app k).app (op ⦋0⦌)) (i.naturality u)) (fun j : Fin 0 => j.elim0)
  have hx : x = (fun _ => PUnit.unit : Fin m → PUnit.{1}) := funext fun _ => rfl
  rw [hx]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · funext j
    change (∑ a : Fin 0, if u.hom.toFun a.succ = j.succ then
      ((((i.app (0 : ℕ)).app k).app (op ⦋0⦌) fun j : Fin 0 => j.elim0) : Fin 0 → ℕ) a
      else 0) = 0
    exact Finset.sum_eq_zero fun a _ => Fin.elim0 a

/-- In dimension one every map out of the trivial monoid exhibits it as the part with duals of
the natural numbers. -/
theorem isDualPartRec_trivialToNat :
    ∀ i : monoidGamma 1 PUnit.{1} ⟶ monoidGamma 1 ℕ, IsDualPartRec i := fun i => by
  rw [eq_zeroToNat i]
  exact isDualPartRec_zeroToNat_one

/-- The natural numbers are not their own part with duals. -/
theorem not_isDualPartRec_id_nat : ¬ IsDualPartRec (𝟙 (monoidGamma 1 ℕ)) := fun h => by
  obtain ⟨hC, hd⟩ := isDualPartRec_id_iff.1 h
  exact not_hasDuals_monoidGamma_nat 1
    ((CobordismLow.DualLink.hasDuals_iff_forall_isDualizable _).2 ((hasDualsRec_one_iff hC).1 hd))

/-- In no dimension are the natural numbers their own part with duals: `1` has no dual. -/
theorem not_isDualPartRec_id_nat_any (n : ℕ) : ¬ IsDualPartRec (𝟙 (monoidGamma n ℕ)) :=
    fun h => by
  obtain ⟨hC, hd⟩ := isDualPartRec_id_iff.1 h
  obtain ⟨b, hb⟩ := (isAddUnit_of_isDualizable ℕ (isSymmetricMonoidal_gammaOne ℕ) 1
    (hd.1 (fun _ : Fin 1 => (1 : ℕ)))).exists_neg
  omega

/-- The finite-dimensional vector spaces, whose objects have automorphisms, are their own part
with duals. -/
theorem isDualPartRec_id_fdVectGamma (K : Type u) [Field K] :
    IsDualPartRec (𝟙 (fdVectGamma K)) :=
  isDualPartRec_id_iff.2 ⟨_, hasDualsRec_fdVectGamma K⟩

/-- All vector spaces are not their own part with duals: an infinite-dimensional one has no
dual. -/
theorem not_isDualPartRec_id_vectGamma (K : Type u) [Field K] :
    ¬ IsDualPartRec (𝟙 (vectGamma K)) := fun h => by
  obtain ⟨hC, hd⟩ := isDualPartRec_id_iff.1 h
  exact not_hasDualsRec_vectGamma K hd

/-- Whatever part with duals the vector spaces have, the finite-dimensional ones lie in its image
up to paths. -/
theorem exists_path_to_image_fdVect (K : Type u) [Field K]
    {Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 1} {i : Cfd ⟶ vectGamma K}
    (h : IsDualPartRec i) (x : ((fdVectGamma K).obj (1 : ℕ)).Obj) :
    ∃ y : (Cfd.obj (1 : ℕ)).Obj,
      SSet.π₀.mk (((i.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) y) =
        SSet.π₀.mk ((((fdVectIncl K).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) x) :=
  exists_path_to_image_of_functor h _ (hasDualsRec_fdVectGamma K) (fdVectIncl K) x

/-- No part with duals of the vector spaces reaches the space of polynomials: its image consists
of fully dualizable objects. -/
theorem not_isEquivalentObj_image_polynomial (K : Type u) [Field K]
    {Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 1} {i : Cfd ⟶ vectGamma K}
    (h : IsDualPartRec i) (d : (Cfd.obj (1 : ℕ)).Obj) :
    ¬ IsEquivalentObj ((vectGamma K).obj (1 : ℕ))
      (((i.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d)
      (vectGamma.object K (ModuleCat.of K (Polynomial K))) := fun he =>
  CobordismLow.not_isDualizable_vectGamma_object_polynomial K
    ((CobordismLow.DualLink.isDualizable_iff_isFullyDualizable
      (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K).1 _).2
      (isFullyDualizable_of_isEquivalentObj_image h he))

/-- In dimension one the part with duals of the vector spaces is the inclusion of the
finite-dimensional ones: the full subcategory on the dualizable objects. -/
theorem isDualPartRec_fdVect_inclusion (K : Type u) [Field K] : IsDualPartRec (fdVectIncl K) :=
  isDualPartRec_fdVectIncl K

/-! ### Examples in dimension two -/

/-- A group with equalities as its only morphisms is, as a symmetric monoidal 2-category, its own
part with duals. -/
theorem isDualPartRec_id_orderedGammaExt_of_eq {M : Type u} [CommMonoid M] [PartialOrder M]
    [MulLeftMono M] (hM : ∀ x y : M, x ≤ y → x = y) (hgrp : ∀ x : M, IsUnit x) :
    IsDualPartRec (𝟙 (orderedGammaExt M)) :=
  isDualPartRec_id_iff.2 ⟨_, hasDualsRec_orderedGammaExt_of_eq hM hgrp⟩

/-- The integers in their order are, as a symmetric monoidal 2-category, not their own part with
duals: all objects have duals, but an inequality has no adjoint. -/
theorem not_isDualPartRec_id_orderedGammaExt_int :
    ¬ IsDualPartRec (𝟙 (orderedGammaExt (Multiplicative ℤ))) := fun h => by
  obtain ⟨_, hd⟩ := isDualPartRec_id_iff.1 h
  exact not_hasDualsRec_orderedGammaExt_int.2 hd

/-- In dimension two the part with duals of the ordered integers is the integers with equalities
only: the inequalities, which have no adjoints, are discarded. -/
theorem isDualPartRec_discreteIncl_int : IsDualPartRec (discreteIncl (Multiplicative ℤ)) :=
  isDualPartRec_discreteIncl fun x => Group.isUnit x

/-- The ordered integers, whose objects all have duals and whose inequalities have no adjoints,
have a part with duals. -/
theorem exists_isDualPartRec_orderedGammaExt_int :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
      (i : Cfd ⟶ orderedGammaExt (Multiplicative ℤ)), IsDualPartRec i :=
  ⟨_, _, isDualPartRec_discreteIncl_int⟩

/-! ### An example in dimension three -/

/-- The double bar construction of the naturals, in dimension three, is not its own part with
duals: its 1-morphisms have adjoints and its 2-morphisms have none. -/
theorem not_isDualPartRec_id_natThree :
    ¬ IsDualPartRec
      (𝟙 ((barGamma 2).obj (AddCommMonCat.of ℕ) ⋙ NUpleSimplicialSpace.extensionFunctor 2)) :=
  fun h => by
    obtain ⟨_, hd⟩ := isDualPartRec_id_iff.1 h
    exact not_hasDualsRec_natThree hd

/-! ### Groups in every dimension -/

/-- With at most one simplex at every level there are adjoints in every dimension. -/
theorem admitsAdjointsRec_of_subsingleton (k n : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hX : IsNFoldSegal X) (h : ∀ K j, Subsingleton ((X.obj K).obj j)) :
    AdmitsAdjointsRec k X hX :=
  match k, n, X, hX, h with
  | 0, n, X, hX, _ => admitsAdjointsRec_of_out_of_range 0 X hX (Or.inl rfl)
  | 1, 0, X, hX, _ => trivial
  | 1, 1, X, hX, _ => trivial
  | 1, n + 2, X, hX, h => by
    refine admitsAdjointsRec_one_of_thin hX (fun a b hab => ?_)
      fun a b K j => subsingleton_homSpace_obj_of_subsingleton X h a b K j
    obtain rfl : a = b := (h _ _).elim a b
    exact hab
  | k + 2, 0, X, hX, _ => trivial
  | k + 2, 1, X, hX, h => fun a b => admitsAdjointsRec_of_subsingleton (k + 1) 0 _
      (hX.homSpace a b) fun K j => subsingleton_homSpace_obj_of_subsingleton X h a b K j
  | k + 2, n + 2, X, hX, h => fun a b => admitsAdjointsRec_of_subsingleton (k + 1) (n + 1) _
      (hX.homSpace a b) fun K j => subsingleton_homSpace_obj_of_subsingleton X h a b K j

/-- **An `∞`-groupoid admits adjoints in every dimension** (Remark 2.3.14), for constant discrete
levels: the set `T` regarded as an n-fold Segal space. -/
theorem admitsAdjointsRec_const_discrete (k n : ℕ) (T : Type u)
    (hX : IsNFoldSegal (NUpleSimplicialSpace.const n (discrete.obj T))) :
    AdmitsAdjointsRec k (NUpleSimplicialSpace.const n (discrete.obj T)) hX := by
  have hsub : ∀ (m : ℕ) (a b : (NUpleSimplicialSpace.const (m + 1) (discrete.obj T)).Obj) K j,
      Subsingleton ((((NUpleSimplicialSpace.const (m + 1) (discrete.obj T)).homSpace a b).obj
        K).obj j) := fun m a b K j =>
    subsingleton_homSpace_obj _ a b K (hasConstantPaths_discrete _)
      ((NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2
        fun s t h => congrArg Prod.fst h) j
  match k, n with
  | 0, n => exact admitsAdjointsRec_of_out_of_range 0 _ hX (Or.inl rfl)
  | 1, 0 => trivial
  | 1, 1 => trivial
  | 1, m + 2 =>
    refine admitsAdjointsRec_one_of_thin hX (fun a b hab => ?_) (hsub _)
    have : SSet.KanComplex ((NUpleSimplicialSpace.const (m + 2) (discrete.obj T)).obj
        (op (zeroIndex (m + 2)))) := discrete_kanComplex T
    exact (nonempty_obj_homSpace_const_iff_π₀_mk_eq (m + 1) _ b a).2
      ((nonempty_obj_homSpace_const_iff_π₀_mk_eq (m + 1) _ a b).1 hab).symm
  | k + 2, 0 => trivial
  | k + 2, 1 =>
    exact fun a b => admitsAdjointsRec_of_subsingleton (k + 1) 0 _ (hX.homSpace a b) (hsub 0 a b)
  | k + 2, m + 2 =>
    exact fun a b =>
      admitsAdjointsRec_of_subsingleton (k + 1) (m + 1) _ (hX.homSpace a b) (hsub (m + 1) a b)

/-- **Example 2.3.18.** An abelian group has duals when regarded as a symmetric monoidal
`(∞, n)`-category, for every `n`. -/
theorem hasDualsRec_monoidGamma_of_group (n : ℕ) (M : Type) [AddCommMonoid M]
    (hM : ∀ a : M, IsAddUnit a) :
    HasDualsRec (monoidGamma n M)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n M) :=
  ⟨(hasDualsRec_monoidGamma_one M hM).1,
    fun k _ _ => admitsAdjointsRec_const_discrete k n (Fin 1 → M) _⟩

/-- In every dimension an abelian group is its own part with duals, and the trivial part of the
integers is not the part with duals. -/
theorem isDualPartRec_id_monoidGamma_int (n : ℕ) :
    IsDualPartRec (𝟙 (monoidGamma n ℤ)) ∧ ¬ IsDualPartRec (zeroToInt n) :=
  ⟨isDualPartRec_id_iff.2 ⟨_, hasDualsRec_monoidGamma_of_group n ℤ fun a => AddGroup.isAddUnit a⟩,
    not_isDualPartRec_zeroToInt n
      (hasDualsRec_monoidGamma_of_group n ℤ fun a => AddGroup.isAddUnit a)⟩

end CobordismLurie.DualPartRecSanity
