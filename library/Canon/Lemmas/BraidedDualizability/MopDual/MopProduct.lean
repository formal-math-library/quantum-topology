/-
Products with a factor or the target replaced by the multiplication opposite.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.BraidedDualizability.MopDual.Mop
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.PrTensor.MultiplicationOpposite

/-!
# From the monoidal opposite to the multiplication opposite: products

`C.mulOpposite` and `TensDual.mop C` are one category with one tensor product, the second on
Mathlib's copy. A product with `mop C` as a factor, or as its target, is one with
`C.mulOpposite` there, and associativity and unit constraints are kept.

* `leftMopProduct`, `rightMopProduct`, `targetMopProduct`: the products.
* `isAssociatedProduct_mop₂`, `isAssociatedProduct_mop₁₃`: associativity constraints are kept.
* `isRightUnitProduct_mop`, `isLeftUnitProduct_mop`: unit constraints are kept.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] (C : TensCat k)

/-- The identity functor from the multiplication opposite to the monoidal opposite. -/
def toMop : C.mulOpposite.carrier ⥤ (mop C).carrier := mopFunctor C.carrier

/-- The identity functor from the monoidal opposite to the multiplication opposite. -/
def ofMop : (mop C).carrier ⥤ C.mulOpposite.carrier := unmopFunctor C.carrier

/-- The two copies of the opposite are one category. -/
def mopIsomorphism : C.mulOpposite.carrier ≌ (mop C).carrier := mopEquiv C.carrier

/-- The functor to the monoidal opposite is cocontinuous linear. -/
theorem isCocontinuousLinear_toMop : IsCocontinuousLinear k (toMop C) :=
  isCocontinuousLinear_mopFunctor C.carrier

/-- The functor from the monoidal opposite is cocontinuous linear. -/
theorem isCocontinuousLinear_ofMop : IsCocontinuousLinear k (ofMop C) :=
  isCocontinuousLinear_unmopFunctor C.carrier

section Equivalence

variable {M N P P' : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [Category.{u} N] [Preadditive N] [Linear k N] [Category.{u} P] [Preadditive P] [Linear k P]
  [Category.{u} P'] [Preadditive P'] [Linear k P']

/-- A Deligne–Kelly product followed by a linear equivalence of the target is one. -/
theorem isDeligneKellyProduct_target {T : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k T)
    (e : P ≌ P') (he : IsCocontinuousLinear k e.functor)
    (he' : IsCocontinuousLinear k e.inverse) (hP : IsLocallyPresentable.{u} P') :
    IsDeligneKellyProduct k (T ⋙ (Functor.whiskeringRight N P P').obj e.functor) where
  isLocallyPresentable := hP
  isCocontinuousBilinear := ⟨fun m => (h.isCocontinuousBilinear.1 m).comp k he,
    fun n => (h.isCocontinuousBilinear.2 n).comp k he⟩
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    have hi : ∀ G : P' ⥤ L, IsCocontinuousLinear k G → IsCocontinuousLinear k (e.functor ⋙ G) :=
      fun G hG => he.comp k hG
    have hE : cocontinuousLinear k P' L =
        (cocontinuousLinear k P L).inverseImage (e.symm.congrLeft (E := L)).functor := by
      ext G
      exact ⟨hi G, fun hG => (he'.comp k hG).of_iso
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso G ≪≫
          G.leftUnitor)⟩
    have : (cocontinuousLinear k P L).IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e⟩
    let R := (e.symm.congrLeft (E := L)).congrFullSubcategory hE.symm
    have i : R.functor ⋙ postcompBilinear k L T h.isCocontinuousBilinear ≅
        postcompBilinear k L (T ⋙ (Functor.whiskeringRight N P P').obj e.functor)
          ⟨fun m => (h.isCocontinuousBilinear.1 m).comp k he,
            fun n => (h.isCocontinuousBilinear.2 n).comp k he⟩ :=
      NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (Iso.refl _)) (fun {G G'} θ => by
        apply ObjectProperty.hom_ext
        ext m n
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    exact Functor.isEquivalence_of_iso i

end Equivalence

variable {C} {A E : TensCat k}

/-- The functor of `leftMopProduct`. -/
def leftMopFunctor (T : TensCat.Product (mop C) A E) :
    C.mulOpposite.carrier × A.carrier ⥤ E.carrier :=
  (toMop C).prod (𝟭 A.carrier) ⋙ T.functor

/-- The functor of `leftMopProduct` is monoidal, with the structure morphisms of `T`. -/
instance (T : TensCat.Product (mop C) A E) : (leftMopFunctor T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso T.functor
      μIso := fun x y => Functor.Monoidal.μIso T.functor
        (((toMop C).obj x.1, x.2)) (((toMop C).obj y.1, y.2))
      μIso_hom_natural_left := fun f y => μ_natural_left (F := T.functor)
        (Prod.mkHom ((toMop C).map f.1) f.2) ((toMop C).obj y.1, y.2)
      μIso_hom_natural_right := fun x f => μ_natural_right (F := T.functor)
        ((toMop C).obj x.1, x.2) (Prod.mkHom ((toMop C).map f.1) f.2)
      associativity := fun x y z => associativity (F := T.functor)
        ((toMop C).obj x.1, x.2) ((toMop C).obj y.1, y.2) ((toMop C).obj z.1, z.2)
      left_unitality := fun x =>
        Functor.LaxMonoidal.left_unitality (F := T.functor) ((toMop C).obj x.1, x.2)
      right_unitality := fun x =>
        Functor.LaxMonoidal.right_unitality (F := T.functor) ((toMop C).obj x.1, x.2) }

/-- A product of `mop C` and `A` is one of `C.mulOpposite` and `A`. -/
def leftMopProduct (T : TensCat.Product (mop C) A E) : TensCat.Product C.mulOpposite A E where
  functor := leftMopFunctor T
  isDeligneKellyProduct :=
    haveI : (mopIsomorphism C).functor.Additive := (isCocontinuousLinear_toMop C).1
    haveI : (mopIsomorphism C).functor.Linear k := (isCocontinuousLinear_toMop C).2.1
    haveI : (CategoryTheory.Equivalence.refl (C := A.carrier)).functor.Additive :=
      inferInstanceAs (𝟭 A.carrier).Additive
    haveI : (CategoryTheory.Equivalence.refl (C := A.carrier)).functor.Linear k :=
      inferInstanceAs ((𝟭 A.carrier).Linear k)
    T.isDeligneKellyProduct.precomp_equivalence (mopIsomorphism C) CategoryTheory.Equivalence.refl

/-- The functor of `rightMopProduct`. -/
def rightMopFunctor (T : TensCat.Product A (mop C) E) :
    A.carrier × C.mulOpposite.carrier ⥤ E.carrier :=
  (𝟭 A.carrier).prod (toMop C) ⋙ T.functor

/-- The functor of `rightMopProduct` is monoidal, with the structure morphisms of `T`. -/
instance (T : TensCat.Product A (mop C) E) : (rightMopFunctor T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso T.functor
      μIso := fun x y => Functor.Monoidal.μIso T.functor
        (x.1, (toMop C).obj x.2) (y.1, (toMop C).obj y.2)
      μIso_hom_natural_left := fun f y => μ_natural_left (F := T.functor)
        (Prod.mkHom f.1 ((toMop C).map f.2)) (y.1, (toMop C).obj y.2)
      μIso_hom_natural_right := fun x f => μ_natural_right (F := T.functor)
        (x.1, (toMop C).obj x.2) (Prod.mkHom f.1 ((toMop C).map f.2))
      associativity := fun x y z => associativity (F := T.functor)
        (x.1, (toMop C).obj x.2) (y.1, (toMop C).obj y.2) (z.1, (toMop C).obj z.2)
      left_unitality := fun x =>
        Functor.LaxMonoidal.left_unitality (F := T.functor) (x.1, (toMop C).obj x.2)
      right_unitality := fun x =>
        Functor.LaxMonoidal.right_unitality (F := T.functor) (x.1, (toMop C).obj x.2) }

/-- A product of `A` and `mop C` is one of `A` and `C.mulOpposite`. -/
def rightMopProduct (T : TensCat.Product A (mop C) E) : TensCat.Product A C.mulOpposite E where
  functor := rightMopFunctor T
  isDeligneKellyProduct :=
    haveI : (mopIsomorphism C).functor.Additive := (isCocontinuousLinear_toMop C).1
    haveI : (mopIsomorphism C).functor.Linear k := (isCocontinuousLinear_toMop C).2.1
    haveI : (CategoryTheory.Equivalence.refl (C := A.carrier)).functor.Additive :=
      inferInstanceAs (𝟭 A.carrier).Additive
    haveI : (CategoryTheory.Equivalence.refl (C := A.carrier)).functor.Linear k :=
      inferInstanceAs ((𝟭 A.carrier).Linear k)
    T.isDeligneKellyProduct.precomp_equivalence CategoryTheory.Equivalence.refl (mopIsomorphism C)

variable {B : TensCat k}

/-- The functor of `targetMopProduct`. -/
def targetMopFunctor (T : TensCat.Product A B (mop C)) :
    A.carrier × B.carrier ⥤ C.mulOpposite.carrier :=
  T.functor ⋙ ofMop C

/-- The functor of `targetMopProduct` is monoidal, with the structure morphisms of `T`. -/
instance (T : TensCat.Product A B (mop C)) : (targetMopFunctor T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (ofMop C).mapIso (Functor.Monoidal.εIso T.functor)
      μIso := fun x y => (ofMop C).mapIso (Functor.Monoidal.μIso T.functor x y)
      μIso_hom_natural_left := fun f y =>
        congrArg (ofMop C).map (μ_natural_left (F := T.functor) f y)
      μIso_hom_natural_right := fun x f =>
        congrArg (ofMop C).map (μ_natural_right (F := T.functor) x f)
      associativity := fun x y z =>
        congrArg (ofMop C).map (associativity (F := T.functor) x y z)
      left_unitality := fun x =>
        congrArg (ofMop C).map (Functor.LaxMonoidal.left_unitality (F := T.functor) x)
      right_unitality := fun x =>
        congrArg (ofMop C).map (Functor.LaxMonoidal.right_unitality (F := T.functor) x) }

/-- A product with target `mop C` is one with target `C.mulOpposite`. -/
def targetMopProduct (T : TensCat.Product A B (mop C)) : TensCat.Product A B C.mulOpposite where
  functor := targetMopFunctor T
  isDeligneKellyProduct := isDeligneKellyProduct_target T.isDeligneKellyProduct
    (mopIsomorphism C).symm (isCocontinuousLinear_ofMop C) (isCocontinuousLinear_toMop C)
    C.mulOpposite.isPrTensor.locallyPresentable

variable {C₁ C₃ E₁₂ E₂₃ W : TensCat k}

/-- An associativity constraint with middle factor `mop C` is one with `C.mulOpposite`. -/
theorem isAssociatedProduct_mop₂ {P : TensCat.Product C₁ (mop C) E₁₂}
    {P' : TensCat.Product (mop C) C₃ E₂₃} {T : TensCat.Product C₁ E₂₃ W}
    {T' : TensCat.Product E₁₂ C₃ W}
    (h : IsAssociatedProduct P.functor P'.functor T.functor T'.functor) :
    IsAssociatedProduct (rightMopProduct P).functor (leftMopProduct P').functor T.functor
      T'.functor := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := h
  exact ⟨fun c₁ c₂ c₃ => φ c₁ ((toMop C).obj c₂) c₃,
    fun f₁ f₂ f₃ => h₁ f₁ ((toMop C).map f₂) f₃,
    fun c₁ c₁' c₂ c₂' c₃ c₃' => h₂ c₁ c₁' ((toMop C).obj c₂) ((toMop C).obj c₂') c₃ c₃', h₃⟩

variable {E₁ E₃ : TensCat k}

/-- An associativity constraint with outer factors `mop C` is one with `C.mulOpposite`. -/
theorem isAssociatedProduct_mop₁₃ {P : TensCat.Product (mop C) A E₁}
    {P' : TensCat.Product A (mop C) E₃} {T : TensCat.Product (mop C) E₃ W}
    {T' : TensCat.Product E₁ (mop C) W}
    (h : IsAssociatedProduct P.functor P'.functor T.functor T'.functor) :
    IsAssociatedProduct (leftMopProduct P).functor (rightMopProduct P').functor
      (leftMopProduct T).functor (rightMopProduct T').functor := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := h
  exact ⟨fun c₁ c₂ c₃ => φ ((toMop C).obj c₁) c₂ ((toMop C).obj c₃),
    fun f₁ f₂ f₃ => h₁ ((toMop C).map f₁) f₂ ((toMop C).map f₃),
    fun c₁ c₁' c₂ c₂' c₃ c₃' =>
      h₂ ((toMop C).obj c₁) ((toMop C).obj c₁') c₂ c₂' ((toMop C).obj c₃) ((toMop C).obj c₃'), h₃⟩

/-- A right unit constraint of `mop C` is one of `C.mulOpposite`. -/
theorem isRightUnitProduct_mop {U : TensCat.Product (mop C) A (mop C)}
    (h : IsRightUnitProduct U.functor) :
    IsRightUnitProduct (targetMopProduct (C := C) (leftMopProduct U)).functor := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := h
  exact ⟨fun c => (ofMop C).mapIso (ψ ((toMop C).obj c)),
    fun f => congrArg (ofMop C).map (h₁ ((toMop C).map f)),
    fun c c' => congrArg (ofMop C).map (h₂ ((toMop C).obj c) ((toMop C).obj c')),
    congrArg (ofMop C).map h₃⟩

/-- A left unit constraint of `mop C` is one of `C.mulOpposite`. -/
theorem isLeftUnitProduct_mop {U : TensCat.Product A (mop C) (mop C)}
    (h : IsLeftUnitProduct U.functor) :
    IsLeftUnitProduct (targetMopProduct (C := C) (rightMopProduct U)).functor := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := h
  exact ⟨fun c => (ofMop C).mapIso (ψ ((toMop C).obj c)),
    fun f => congrArg (ofMop C).map (h₁ ((toMop C).map f)),
    fun c c' => congrArg (ofMop C).map (h₂ ((toMop C).obj c) ((toMop C).obj c')),
    congrArg (ofMop C).map h₃⟩

end BraidedDualizability.TensDual
