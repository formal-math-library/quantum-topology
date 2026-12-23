import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.Points
import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier

/-!
# Points of split tori

A point of the split torus `G_m^n` over a scheme is a family of `n` invertible functions.
-/

noncomputable section

universe v u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Obj

namespace ComplementaryLemmas.CameralPresentation

section Grouplike

theorem appTop_comp_specMap {A B : Type u} [CommRing A] [CommRing B] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of B)) (φ : A →+* B) (a : A) :
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (p ≫ Spec.map (CommRingCat.ofHom φ)).appTop).hom a =
      ((Scheme.ΓSpecIso (.of B)).inv ≫ p.appTop).hom (φ a) := by
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

variable {R : CommRingCat.{u}} {A : Type u} [CommRing A] [Bialgebra R A] {T : Over (Spec R)}

/-- The comorphism of a product of two points, at a grouplike element. -/
theorem comorphism_mul {a : A} (ha : Coalgebra.comul (R := R) a = a ⊗ₜ a)
    (y z : T ⟶ (Spec (.of A)).asOver (Spec R)) :
    comorphism (k := R) (R := A) (y * z) a =
      comorphism (k := R) (R := A) y a * comorphism (k := R) (R := A) z a := by
  let p : T.left ⟶ Spec (.of (A ⊗[R] A)) := (lift y z).left ≫ (pullbackSpecIso R A A).hom
  have hy : y.left = p ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A)) :=
    (congrArg CommaMorphism.left (lift_fst y z)).symm.trans
      ((congrArg ((lift y z).left ≫ ·) (pullbackSpecIso_hom_fst R A A).symm).trans
        (Category.assoc _ _ _).symm)
  have hz : z.left = p ≫ Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A))) :=
    (congrArg CommaMorphism.left (lift_snd y z)).symm.trans
      ((congrArg ((lift y z).left ≫ ·) (pullbackSpecIso_hom_snd R A A).symm).trans
        (Category.assoc _ _ _).symm)
  have hyz : (y * z).left = p ≫ Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Bialgebra.comulAlgHom R A))) := (Category.assoc _ _ _).symm
  have e1 := (congrArg (fun f : T.left ⟶ Spec (.of A) =>
    ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom a) hy).trans (appTop_comp_specMap p _ a)
  have e2 := (congrArg (fun f : T.left ⟶ Spec (.of A) =>
    ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom a) hz).trans (appTop_comp_specMap p _ a)
  have e3 := (congrArg (fun f : T.left ⟶ Spec (.of A) =>
    ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom a) hyz).trans (appTop_comp_specMap p _ a)
  refine e3.trans (Eq.trans ?_ (congrArg₂ (· * ·) e1 e2).symm)
  rw [← map_mul]
  refine congrArg _ (ha.trans ?_)
  change a ⊗ₜ[R] a = (a ⊗ₜ 1) * (1 ⊗ₜ a)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Grouplike

theorem homEquiv_mul {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory D] {L : C ⥤ D} {F : D ⥤ C} [F.Monoidal] (adj : L ⊣ F) {T : C} {M : D}
    [MonObj M] (y z : L.obj T ⟶ M) :
    adj.homEquiv T M (y * z) = adj.homEquiv T M y * adj.homEquiv T M z := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_mul, MonObj.comp_mul]

section HopfAlgebra

variable {R : CommRingCat.{u}} {S : Scheme.{u}} (q : S ⟶ Spec R) (A : Type u) [CommRing A]
  [HopfAlgebra R A] [Coalgebra.IsCocomm R A]

/-- The commutative group scheme over `S` of a Hopf algebra over `R`, for `S ⟶ Spec R`. -/
abbrev hopfGroup : CommGrp (Over S) :=
  (Over.pullback q).mapCommGrp.obj ⟨(Spec (.of A)).asOver (Spec R)⟩

variable {q A} {T T' : Over S}

/-- A `T`-point of the group of a Hopf algebra, as a point of its spectrum. -/
def transposed (y : T ⟶ (hopfGroup q A).X) :
    (Over.map q).obj T ⟶ (Spec (.of A)).asOver (Spec R) :=
  ((Over.mapPullbackAdj q).homEquiv T _).symm y

theorem transposed_mul (y z : T ⟶ (hopfGroup q A).X) :
    transposed (y * z) = transposed y * transposed z :=
  (Equiv.symm_apply_eq _).2 ((congrArg₂ (· * ·)
    (((Over.mapPullbackAdj q).homEquiv T _).apply_symm_apply y).symm
    (((Over.mapPullbackAdj q).homEquiv T _).apply_symm_apply z).symm).trans
      (homEquiv_mul (Over.mapPullbackAdj q) _ _).symm)

/-- The elements of the Hopf algebra as functions on `T`, for a `T`-point of its group. -/
def valueAt (y : T ⟶ (hopfGroup q A).X) : A →+* Γ(T.left, ⊤) :=
  comorphism (k := R) (R := A) (transposed y)

theorem valueAt_mul {a : A} (ha : Coalgebra.comul (R := R) a = a ⊗ₜ a)
    (y z : T ⟶ (hopfGroup q A).X) : valueAt (y * z) a = valueAt y a * valueAt z a := by
  rw [valueAt, transposed_mul]
  exact comorphism_mul ha (transposed y) (transposed z)

variable (q T) in
/-- The elements of the base ring as functions on a scheme over `S`. -/
def baseFunctions : R →+* Γ(T.left, ⊤) :=
  scalars (k := R) ((Over.map q).obj T)

theorem valueAt_comp_algebraMap (y : T ⟶ (hopfGroup q A).X) :
    (valueAt y).comp (algebraMap R A) = baseFunctions q T :=
  comorphism_comp_algebraMap (k := R) (R := A) (transposed y)

theorem valueAt_injective : Function.Injective (valueAt (q := q) (A := A) (T := T)) := fun _ _ h =>
  ((Over.mapPullbackAdj q).homEquiv T _).symm.injective
    (comorphism_injective (k := R) (R := A) h)

theorem valueAt_comp (t : T' ⟶ T) (y : T ⟶ (hopfGroup q A).X) :
    valueAt (t ≫ y) = t.left.appTop.hom.comp (valueAt y) := by
  have e : transposed (t ≫ y) = (Over.map q).map t ≫ transposed y :=
    Adjunction.homEquiv_naturality_left_symm _ _ _
  rw [valueAt, e]
  exact comorphism_comp (k := R) (R := A) ((Over.map q).map t) (transposed y)

/-- The `T`-point of the group of a Hopf algebra with given values. -/
def ofValue (φ : A →+* Γ(T.left, ⊤)) (h : φ.comp (algebraMap R A) = baseFunctions q T) :
    T ⟶ (hopfGroup q A).X :=
  (Over.mapPullbackAdj q).homEquiv T _
    (ofComorphism (k := R) (R := A) (T := (Over.map q).obj T) φ h)

theorem valueAt_ofValue (φ : A →+* Γ(T.left, ⊤))
    (h : φ.comp (algebraMap R A) = baseFunctions q T) : valueAt (ofValue (q := q) φ h) = φ :=
  (congrArg (comorphism (k := R) (R := A))
    (((Over.mapPullbackAdj q).homEquiv T _).symm_apply_apply _)).trans
      (comorphism_ofComorphism (k := R) (R := A) (T := (Over.map q).obj T) φ h)

end HopfAlgebra

section SplitTorus

variable (S : Scheme.{u}) (n : ℕ)

/-- The split torus `G_m^n` over `S`. -/
abbrev splitTorus : CommGrp (Over S) :=
  hopfGroup S.toSpecΓ (MonoidAlgebra Γ(S, ⊤) (Multiplicative (Fin n → ℤ)))

theorem isTorus_splitTorus : GroupScheme.IsTorus (splitTorus S n) :=
  ⟨S, 𝟙 S, inferInstance, inferInstance, inferInstance, n,
    ⟨(Functor.mapCommGrpNatIso Over.pullbackId).app _ ≪≫ Functor.mapCommGrpIdIso.app _⟩⟩

variable {S n} {T T' : Over S}

/-- The characters of the split torus as functions on `T`, for a `T`-point of the torus. -/
def characterHom (y : T ⟶ (splitTorus S n).X) :
    Multiplicative (Fin n → ℤ) →* Γ(T.left, ⊤) :=
  (valueAt y).toMonoidHom.comp (MonoidAlgebra.of _ _)

theorem characterHom_mul (y z : T ⟶ (splitTorus S n).X) (m : Multiplicative (Fin n → ℤ)) :
    characterHom (y * z) m = characterHom y m * characterHom z m :=
  valueAt_mul (by simp) y z

theorem characterHom_injective :
    Function.Injective (characterHom (S := S) (n := n) (T := T)) := by
  intro y z h
  refine valueAt_injective (MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => congrArg (· m) h)
  exact congrArg (fun φ => φ a)
    ((valueAt_comp_algebraMap y).trans (valueAt_comp_algebraMap z).symm)

/-- The coordinates of a `T`-point of the split torus, as invertible functions on `T`. -/
def torusCoords (y : T ⟶ (splitTorus S n).X) (i : Fin n) : Γ(T.left, ⊤)ˣ :=
  (characterHom y).toHomUnits (.ofAdd (Pi.single i 1))

theorem torusCoords_mul (y z : T ⟶ (splitTorus S n).X) :
    torusCoords (y * z) = torusCoords y * torusCoords z :=
  funext fun _ => Units.ext (characterHom_mul _ _ _)

theorem ofAdd_eq_prod (m : Fin n → ℤ) : Multiplicative.ofAdd m =
    ∏ i, Multiplicative.ofAdd (Pi.single i 1 : Fin n → ℤ) ^ m i := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem torusCoords_injective : Function.Injective (torusCoords (S := S) (n := n) (T := T)) := by
  intro y z h
  refine characterHom_injective (MonoidHom.ext fun m => ?_)
  have e : (characterHom y).toHomUnits m = (characterHom z).toHomUnits m := by
    rw [← ofAdd_toAdd m, ofAdd_eq_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, map_zpow]
    exact congrArg (· ^ _) (congrFun h i)
  exact congrArg Units.val e

/-- The character of `ℤⁿ` with given values at the standard basis. -/
def characterOfCoords {G : Type*} [CommGroup G] (t : Fin n → G) :
    Multiplicative (Fin n → ℤ) →* G where
  toFun m := ∏ i, t i ^ m.toAdd i
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

theorem characterOfCoords_single {G : Type*} [CommGroup G] (t : Fin n → G) (i : Fin n) :
    characterOfCoords t (.ofAdd (Pi.single i 1)) = t i := by
  change ∏ j, t j ^ (Pi.single i 1 : Fin n → ℤ) j = t i
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The `T`-point of the split torus with given coordinates. -/
def ofTorusCoords (t : Fin n → Γ(T.left, ⊤)ˣ) : T ⟶ (splitTorus S n).X :=
  ofValue (MonoidAlgebra.liftNCRingHom (baseFunctions S.toSpecΓ T)
    ((Units.coeHom _).comp (characterOfCoords t)) fun _ _ => Commute.all _ _)
    (RingHom.ext fun a => (MonoidAlgebra.liftNC_single _ _ _ _).trans (by simp))

@[simp]
theorem torusCoords_ofTorusCoords (t : Fin n → Γ(T.left, ⊤)ˣ) :
    torusCoords (S := S) (ofTorusCoords t) = t := by
  funext i
  refine Units.ext ?_
  change valueAt (ofTorusCoords t) (.single (.ofAdd (Pi.single i 1)) 1) = _
  rw [ofTorusCoords, valueAt_ofValue]
  refine (MonoidAlgebra.liftNC_single _ _ _ _).trans ?_
  simp [characterOfCoords_single]

theorem torusCoords_comp (t : T' ⟶ T) (y : T ⟶ (splitTorus S n).X) (i : Fin n) :
    torusCoords (t ≫ y) i = Units.map t.left.appTop.hom.toMonoidHom (torusCoords y i) :=
  Units.ext (congrArg (fun φ => φ (.single (.ofAdd (Pi.single i 1)) 1)) (valueAt_comp t y))

end SplitTorus

end ComplementaryLemmas.CameralPresentation
