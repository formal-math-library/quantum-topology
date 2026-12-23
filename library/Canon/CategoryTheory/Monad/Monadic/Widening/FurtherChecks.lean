import Canon.CategoryTheory.Monad.Monadic

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace MonadicFurtherChecks

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} {T : Monad C} {E : D ≌ T.Algebra}

/-- The unit of `adj` at `A`, typed `A ⟶ R (L A)`. -/
def uA (adj : L ⊣ R) (A : C) : A ⟶ R.obj (L.obj A) := adj.unit.app A

/-- The counit of `adj` at `B`, typed `L (R B) ⟶ B`. -/
def cB (adj : L ⊣ R) (B : D) : L.obj (R.obj B) ⟶ B := adj.counit.app B

/-- The component `U (E B) ⟶ R B` of `i`. -/
def iH (i : E.functor ⋙ T.forget ≅ R) (X : D) : (E.functor.obj X).A ⟶ R.obj X := i.hom.app X

/-- The component `R B ⟶ U (E B)` of `i`. -/
def iI (i : E.functor ⋙ T.forget ≅ R) (X : D) : R.obj X ⟶ (E.functor.obj X).A := i.inv.app X

/-- The unit of `T` at `A`, typed `A ⟶ T A`. -/
def tη (T : Monad C) (A : C) : A ⟶ T.obj A := T.η.app A

/-- The multiplication of `T` at `A`, typed `T (T A) ⟶ T A`. -/
def tμ (T : Monad C) (A : C) : T.obj (T.obj A) ⟶ T.obj A := T.μ.app A

/-- The carrier map of the counit of `E` at the free algebra on `A`. -/
def cH (E : D ≌ T.Algebra) (A : C) : (E.functor.obj (E.inverse.obj (T.free.obj A))).A ⟶ T.obj A :=
  (E.counitIso.hom.app (T.free.obj A)).f

/-- The carrier map of the inverse counit of `E` at the free algebra on `A`. -/
def cI (E : D ≌ T.Algebra) (A : C) : T.obj A ⟶ (E.functor.obj (E.inverse.obj (T.free.obj A))).A :=
  (E.counitIso.inv.app (T.free.obj A)).f

theorem iH_iI (i : E.functor ⋙ T.forget ≅ R) (X : D) : iH i X ≫ iI i X = 𝟙 _ :=
  i.hom_inv_id_app X

theorem iI_iH (i : E.functor ⋙ T.forget ≅ R) (X : D) : iI i X ≫ iH i X = 𝟙 _ :=
  i.inv_hom_id_app X

theorem iH_nat (i : E.functor ⋙ T.forget ≅ R) {X Y : D} (f : X ⟶ Y) :
    (E.functor.map f).f ≫ iH i Y = iH i X ≫ R.map f :=
  i.hom.naturality f

theorem iI_nat (i : E.functor ⋙ T.forget ≅ R) {X Y : D} (f : X ⟶ Y) :
    R.map f ≫ iI i Y = iI i X ≫ (E.functor.map f).f :=
  i.inv.naturality f

theorem uA_nat (adj : L ⊣ R) {A A' : C} (g : A ⟶ A') :
    uA adj A ≫ R.map (L.map g) = g ≫ uA adj A' :=
  adj.unit_naturality g

theorem uA_cB (adj : L ⊣ R) (B : D) : uA adj (R.obj B) ≫ R.map (cB adj B) = 𝟙 _ :=
  adj.right_triangle_components B

theorem homEquiv_eq (adj : L ⊣ R) {A : C} {B : D} (k : L.obj A ⟶ B) :
    adj.homEquiv A B k = uA adj A ≫ R.map k := by
  rw [Adjunction.homEquiv_unit]
  rfl

theorem tη_nat (T : Monad C) {A A' : C} (f : A ⟶ A') : f ≫ tη T A' = tη T A ≫ T.map f :=
  T.η.naturality f

theorem tμ_nat (T : Monad C) {A A' : C} (f : A ⟶ A') :
    T.map (T.map f) ≫ tμ T A' = tμ T A ≫ T.map f :=
  T.μ.naturality f

theorem alg_unit (X : T.Algebra) : tη T X.A ≫ X.a = 𝟙 _ :=
  X.unit

theorem alg_assoc (X : T.Algebra) : tμ T X.A ≫ X.a = T.map X.a ≫ X.a :=
  X.assoc

theorem tη_tμ (T : Monad C) (A : C) : T.map (tη T A) ≫ tμ T A = 𝟙 _ :=
  T.right_unit A

theorem cI_cH (E : D ≌ T.Algebra) (A : C) : cI E A ≫ cH E A = 𝟙 _ :=
  congrArg Monad.Algebra.Hom.f (E.counitIso.inv_hom_id_app (T.free.obj A))

theorem cH_h (E : D ≌ T.Algebra) (A : C) :
    T.map (cH E A) ≫ tμ T A = (E.functor.obj (E.inverse.obj (T.free.obj A))).a ≫ cH E A :=
  (E.counitIso.hom.app (T.free.obj A)).h

/-- The unit of `adj` followed by the isomorphism `R ≅ U^T E`. -/
def unitToAlg (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    A ⟶ (E.functor.obj (L.obj A)).A :=
  uA adj A ≫ iI i (L.obj A)

/-- The carrier map `T A ⟶ U (E (L A))` extending `unitToAlg` along the free algebra. -/
def psiPre (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    T.obj A ⟶ (E.functor.obj (L.obj A)).A :=
  T.map (unitToAlg adj i A) ≫ (E.functor.obj (L.obj A)).a

theorem psiPre_h (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    T.map (psiPre adj i A) ≫ (E.functor.obj (L.obj A)).a = tμ T A ≫ psiPre adj i A := by
  rw [psiPre, Functor.map_comp, Category.assoc, ← alg_assoc, reassoc_of% (tμ_nat T _)]

/-- The map of `T`-algebras from the free algebra on `A` to `E (L A)` over `psiPre`. -/
def freeToAlg (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    T.free.obj A ⟶ E.functor.obj (L.obj A) where
  f := psiPre adj i A
  h := psiPre_h adj i A

/-- The component `T A ⟶ R (L A)` of the isomorphism of monads. -/
def psiApp (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) : T.obj A ⟶ R.obj (L.obj A) :=
  psiPre adj i A ≫ iH i (L.obj A)

theorem psiApp_counit (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (B : D) :
    psiApp adj i (R.obj B) ≫ R.map (cB adj B) =
      T.map (iI i B) ≫ (E.functor.obj B).a ≫ iH i B := by
  simp only [psiApp, psiPre, Category.assoc]
  rw [← iH_nat, ← Monad.Algebra.Hom.h_assoc, ← T.map_comp_assoc]
  simp only [unitToAlg, Category.assoc]
  rw [← iI_nat, reassoc_of% (uA_cB adj B)]

theorem psiApp_naturality (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) {A A' : C}
    (g : A ⟶ A') : T.map g ≫ psiApp adj i A' = psiApp adj i A ≫ R.map (L.map g) := by
  simp only [psiApp, psiPre, Category.assoc]
  rw [← iH_nat, ← Monad.Algebra.Hom.h_assoc, ← T.map_comp_assoc, ← T.map_comp_assoc]
  simp only [unitToAlg, Category.assoc]
  rw [← iI_nat, reassoc_of% (uA_nat adj g)]

theorem psiApp_η (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    tη T A ≫ psiApp adj i A = uA adj A := by
  rw [psiApp, psiPre, Category.assoc, ← reassoc_of% (tη_nat T _), reassoc_of% (alg_unit _),
    unitToAlg,
    Category.assoc, iI_iH, Category.comp_id]

theorem psiApp_μ (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    tμ T A ≫ psiApp adj i A =
      (T.map (psiApp adj i A) ≫ psiApp adj i (R.obj (L.obj A))) ≫ R.map (cB adj (L.obj A)) := by
  rw [Category.assoc, psiApp_counit, ← T.map_comp_assoc, psiApp, Category.assoc, iH_iI,
    Category.comp_id, reassoc_of% (psiPre_h adj i A)]

/-- The map `A ⟶ R (E⁻¹ (T A))` through the free algebra on `A`. -/
def backUnit (i : E.functor ⋙ T.forget ≅ R) (A : C) : A ⟶ R.obj (E.inverse.obj (T.free.obj A)) :=
  tη T A ≫ cI E A ≫ iH i (E.inverse.obj (T.free.obj A))

/-- The transpose `L A ⟶ E⁻¹ (T A)` of `backUnit` under `adj`. -/
def backMap (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    L.obj A ⟶ E.inverse.obj (T.free.obj A) :=
  (adj.homEquiv _ _).symm (backUnit i A)

/-- The inverse component `R (L A) ⟶ T A`. -/
def phiApp (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) : R.obj (L.obj A) ⟶ T.obj A :=
  R.map (backMap adj i A) ≫ iI i (E.inverse.obj (T.free.obj A)) ≫ cH E A

theorem unit_backMap (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    uA adj A ≫ R.map (backMap adj i A) = backUnit i A := by
  rw [← homEquiv_eq, backMap, Equiv.apply_symm_apply]

theorem unitToAlg_backMap (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    unitToAlg adj i A ≫ (E.functor.map (backMap adj i A)).f = tη T A ≫ cI E A := by
  rw [unitToAlg, Category.assoc, ← iI_nat, reassoc_of% (unit_backMap adj i A), backUnit,
    Category.assoc, Category.assoc, iH_iI, Category.comp_id]

theorem psiApp_phiApp (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    psiApp adj i A ≫ phiApp adj i A = 𝟙 _ := by
  simp only [psiApp, phiApp, psiPre, Category.assoc]
  rw [← reassoc_of% (iH_nat i (backMap adj i A)), reassoc_of% (iH_iI i _),
    ← Monad.Algebra.Hom.h_assoc, ← cH_h, ← T.map_comp_assoc, ← T.map_comp_assoc,
    unitToAlg_backMap, Category.assoc, cI_cH, Category.comp_id, tη_tμ]

theorem phiApp_psiApp (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) (A : C) :
    phiApp adj i A ≫ psiApp adj i A = 𝟙 _ := by
  let n : E.inverse.obj (T.free.obj A) ⟶ L.obj A :=
    E.functor.preimage (E.counitIso.hom.app (T.free.obj A) ≫ freeToAlg adj i A)
  have hn : (E.functor.map n).f = cH E A ≫ psiPre adj i A := by
    simp only [n, Functor.map_preimage]
    rfl
  have hRn : R.map n =
      iI i (E.inverse.obj (T.free.obj A)) ≫ cH E A ≫ psiPre adj i A ≫ iH i (L.obj A) := by
    rw [← Category.assoc (cH E A), ← hn, iH_nat, reassoc_of% (iI_iH i _)]
  have hk : backMap adj i A ≫ n = 𝟙 _ := by
    apply (adj.homEquiv _ _).injective
    rw [homEquiv_eq, homEquiv_eq, Functor.map_comp, reassoc_of% (unit_backMap adj i A), hRn,
      backUnit]
    simp only [Category.assoc]
    rw [reassoc_of% (iH_iI i _), reassoc_of% (cI_cH E A), psiPre, Category.assoc,
      ← reassoc_of% (tη_nat T (unitToAlg adj i A)), reassoc_of% (alg_unit _), unitToAlg,
      Category.assoc, iI_iH, Category.comp_id, R.map_id, Category.comp_id]
  calc phiApp adj i A ≫ psiApp adj i A = R.map (backMap adj i A ≫ n) := by
        rw [Functor.map_comp, hRn]
        simp only [phiApp, psiApp, Category.assoc]
    _ = 𝟙 _ := by rw [hk, R.map_id]

/-- The isomorphism of monads `T ≅ RL` built from `E` and `i`. -/
def psiIso (adj : L ⊣ R) (i : E.functor ⋙ T.forget ≅ R) : T ≅ adj.toMonad :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun A => ⟨psiApp adj i A, phiApp adj i A, psiApp_phiApp adj i A, phiApp_psiApp adj i A⟩)
      (fun g => psiApp_naturality adj i g))
    (fun A => psiApp_η adj i A)
    (fun A => psiApp_μ adj i A)

end MonadicFurtherChecks

/-- An adjunction `L ⊣ R` is monadic as soon as it is equivalent to the free-forgetful
adjunction of some monad `T` on `C`, with `C` held fixed: an equivalence `E : D ≌ Alg_T` and an
isomorphism `U^T E ≅ R` make the comparison functor of `adj` an equivalence. This is the
converse of `Adjunction.IsMonadic.exists_equivalence`.
Source's definition (not this theorem): Schommer-Pries thesis, p. 156.
Catalogue: qt-def-monadic-adjunction-2. -/
theorem Adjunction.isMonadic_of_equivalence_algebra {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (T : Monad C)
    (E : D ≌ T.Algebra) (i : E.functor ⋙ T.forget ≅ R) : adj.IsMonadic := by
  let Φ := (Monad.algebraEquivOfIsoMonads (MonadicFurtherChecks.psiIso adj i)).inverse
  let e : Monad.comparison adj ⋙ Φ ≅ E.functor :=
    NatIso.ofComponents
      (fun B => Monad.Algebra.isoMk (i.app B).symm (by
        show T.map (MonadicFurtherChecks.iI i B) ≫ (E.functor.obj B).a =
          (MonadicFurtherChecks.psiApp adj i (R.obj B) ≫ R.map (MonadicFurtherChecks.cB adj B)) ≫
            MonadicFurtherChecks.iI i B
        rw [MonadicFurtherChecks.psiApp_counit, Category.assoc, Category.assoc,
          MonadicFurtherChecks.iH_iI, Category.comp_id]))
      (fun {B B'} g => by
        apply Monad.Algebra.Hom.ext
        exact MonadicFurtherChecks.iI_nat i g)
  have : (Monad.comparison adj ⋙ Φ).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right _ Φ

end CategoryTheory
