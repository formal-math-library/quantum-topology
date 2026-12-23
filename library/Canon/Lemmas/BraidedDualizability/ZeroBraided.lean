/-
Cells of the Morita theory of braided tensor categories between which every equation holds:
the zero braided tensor category, products and composites with a zero factor.
-/
import Canon.Lemmas.BraidedDualizability.ZeroProducts
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.ZeroCentral
import Canon.Lemmas.TensorCat.Lineators
import Canon.PrTensor.CenteredComposite
import Canon.PrTensor.CentralProduct

/-!
# Products and composites with a zero factor

* `BraidedDualizability.zeroBrTensCat k`: the modules over the zero ring as a braided tensor
  category, with `zeroBrProductLeft`, `zeroBrProductRight`.
* `BraidedDualizability.isRelativeDeligneKellyProduct_of_isZero`: a balanced functor into a
  category with only zero objects is universal when one of its factors has only zero objects.
* `BraidedDualizability.centralProductOfIsZero`, `BraidedDualizability.centralCompositeOfIsZero`,
  `BraidedDualizability.centeredCompositeOfIsZero`: cells with only zero objects as products
  and composites with a zero factor.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

section Relative

variable {R : Type (u + 1)} [Category.{u} R] [MonoidalCategory R]
  {M N Q : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [Category.{u} N]
  [Preadditive N] [Linear k N] [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalRightAction R M] [MonoidalLeftAction R N]

/-- A balanced functor into a category with only zero objects is a relative Deligne–Kelly
product when one of the two factors has only zero objects. -/
theorem isRelativeDeligneKellyProduct_of_isZero [IsLocallyPresentable.{u} Q]
    (b : TensorCat.BalancedFunctor k R M N Q) (hQ : ∀ q : Q, IsZero q)
    (h : (∀ m : M, IsZero m) ∨ ∀ n : N, IsZero n) : IsRelativeDeligneKellyProduct k b where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := PrTensorLemmas.isCocontinuousBilinear_of_subsingleton_hom
    (fun x _ => ⟨fun f g => (hQ x).eq_of_src f g⟩) b.functor
  isEquivalence L _ _ _ _ := by
    have hz : ∀ F : (cocontinuousBalanced k R M N L).FullSubcategory, ∀ m n,
        IsZero ((F.obj.functor.obj m).obj n) := fun F m n => by
      rcases h with h | h
      · have := (F.property.2 n).1
        exact (F.obj.functor.flip.obj n).map_isZero (h m)
      · have := (F.property.1 m).1
        exact (F.obj.functor.obj m).map_isZero (h n)
    exact
      { faithful := ⟨fun {G G'} α β _ => by
          refine InducedCategory.hom_ext ?_
          ext q
          have := G.property.1
          exact (G.obj.map_isZero (hQ q)).eq_of_src _ _⟩
        full := ⟨fun {G G'} θ => ⟨ObjectProperty.homMk 0, InducedCategory.hom_ext
          (TensorCat.BalancedFunctor.Hom.ext (by
            ext m n
            exact (hz _ m n).eq_of_src _ _))⟩⟩
        essSurj := ⟨fun F => by
          obtain ⟨κ, hκ, hL⟩ := ‹IsLocallyPresentable.{u} L›
          have : HasColimitsOfSize.{u, u} L := hL.toHasColimitsOfSize
          have : HasInitial L := inferInstance
          have hi : IsZero (⊥_ L) :=
            (IsZero.iff_id_eq_zero _).2 (initialIsInitial.hom_ext _ _)
          let G : Q ⥤ L := (Functor.const Q).obj (⊥_ L)
          have hG : IsCocontinuousLinear k G :=
            ⟨⟨fun {_ _ _ _} => hi.eq_of_src _ _⟩, ⟨fun {_ _} _ _ => hi.eq_of_src _ _⟩,
              PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj G fun _ => hi⟩
          exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ (TensorCat.BalancedFunctor.isoMk
            (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => hi.iso (hz F m n))
              (fun _ => hi.eq_of_src _ _)) (fun _ => by ext; exact hi.eq_of_src _ _))
            (fun _ _ _ => hi.eq_of_src _ _))⟩⟩⟩ }

end Relative

section Objects

variable (k)

/-- The modules over the zero ring as a braided tensor category. -/
noncomputable abbrev zeroBrTensCat : BrTensCat k :=
  PrTensorLemmas.moduleBrTensCat k PUnit.{u + 1}

variable {k}

/-- Every object of the zero braided tensor category is a zero object. -/
theorem isZero_zeroBrTensCat (x : (zeroBrTensCat k).carrier) : IsZero x :=
  isZero_moduleCat_punit x

/-- The constant functor from pairs of objects to the zero braided tensor category is
monoidal. -/
@[instance_reducible]
noncomputable def monoidalConstZeroBr (A B : BrTensCat k) :
    ((Functor.const (A.carrier × B.carrier)).obj (𝟙_ (zeroBrTensCat k).carrier)).Monoidal :=
  PrTensorLemmas.monoidalOfSubsingletonHom
    (fun x _ => ⟨fun f g => (isZero_zeroBrTensCat x).eq_of_src f g⟩) _ (Iso.refl _)
    fun _ _ => (isZero_zeroBrTensCat _).iso (isZero_zeroBrTensCat _)

/-- The zero braided tensor category as the product of `A` and `B`, one of which is zero. -/
noncomputable def zeroBrProduct (A B : BrTensCat k)
    (h : (∀ a : A.carrier, IsZero a) ∨ ∀ b : B.carrier, IsZero b) :
    BrTensCat.Product A B (zeroBrTensCat k) :=
  let _ := monoidalConstZeroBr A B
  have _ := (zeroBrTensCat k).isPrTensor.locallyPresentable
  { functor := (Functor.const _).obj (𝟙_ (zeroBrTensCat k).carrier)
    isProdBraided := fun _ _ _ _ => (isZero_zeroBrTensCat _).eq_of_src _ _
    isDeligneKellyProduct := isDeligneKellyProduct_of_isZero _ isZero_zeroBrTensCat h }

/-- The zero braided tensor category as its product with any other, on the left. -/
noncomputable abbrev zeroBrProductLeft (B : BrTensCat k) :
    BrTensCat.Product (zeroBrTensCat k) B (zeroBrTensCat k) :=
  zeroBrProduct _ B (Or.inl isZero_zeroBrTensCat)

/-- The zero braided tensor category as its product with any other, on the right. -/
noncomputable abbrev zeroBrProductRight (A : BrTensCat k) :
    BrTensCat.Product A (zeroBrTensCat k) (zeroBrTensCat k) :=
  zeroBrProduct A _ (Or.inr isZero_zeroBrTensCat)

end Objects

section Product

variable {X X' XX Y Y' YY : BrTensCat k}

/-- A central algebra with only zero objects is a product of two central algebras one of
which has only zero objects. -/
noncomputable def centralProductOfIsZero (C : CentralAlg X Y) (C' : CentralAlg X' Y')
    (PX : BrTensCat.Product X X' XX) (PY : BrTensCat.Product Y Y' YY) (E : CentralAlg XX YY)
    (hE : ∀ x : E.carrier, IsZero x)
    (h : (∀ x : C.carrier, IsZero x) ∨ ∀ x : C'.carrier, IsZero x) :
    CentralAlg.Product C C' PX PY E :=
  let F : C.carrier × C'.carrier ⥤ E.carrier := (Functor.const _).obj (𝟙_ E.carrier)
  let _ : F.Monoidal := PrTensorLemmas.monoidalOfSubsingletonHom
    (fun x _ => ⟨fun f g => (hE x).eq_of_src f g⟩) F (Iso.refl _)
    fun _ _ => (hE _).iso (hE _)
  have _ := E.toTensCat.isPrTensor.locallyPresentable
  { toProduct :=
      { functor := F
        isDeligneKellyProduct := isDeligneKellyProduct_of_isZero _ hE h }
    centralIso := fun _ _ => (hE _).iso (hE _)
    centralIso_naturality := fun _ _ => (hE _).eq_of_src _ _
    centralIso_tensor := fun _ _ _ _ => (hE _).eq_of_src _ _
    centralIso_unit := (hE _).eq_of_src _ _
    centralIso_halfBraiding := fun _ _ _ _ => (hE _).eq_of_src _ _ }

end Product

section Composite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {A B X : BrTensCat k}

/-- A central algebra with only zero objects is a composite of two central algebras one of
which has only zero objects. -/
noncomputable def centralCompositeOfIsZero (C : CentralAlg A B) (D : CentralAlg B X)
    (E : CentralAlg A X) (hE : ∀ x : E.carrier, IsZero x)
    (h : (∀ x : C.carrier, IsZero x) ∨ ∀ x : D.carrier, IsZero x) :
    CentralAlg.Composite C D E :=
  have hs : ∀ x y : E.carrier, Subsingleton (x ⟶ y) :=
    fun x _ => ⟨fun f g => (hE x).eq_of_src f g⟩
  have _ := E.toTensCat.isPrTensor.locallyPresentable
  { balanced := PrTensorLemmas.constBalancedFunctor hs (𝟙_ E.carrier)
    isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_of_isZero _ hE h
    monoidal := PrTensorLemmas.monoidalOfSubsingletonHom hs _ (Iso.refl _)
      fun _ _ => (hE _).iso (hE _)
    balancing_tensor_left := fun _ _ _ _ _ => (hE _).eq_of_src _ _
    balancing_tensor_right := fun _ _ _ _ _ => (hE _).eq_of_src _ _
    centralIso := NatIso.ofComponents (fun _ => (hE _).iso (hE _))
      fun _ => (hE _).eq_of_src _ _
    centralIso_isMonoidal := PrTensorLemmas.isMonoidal_of_subsingleton_hom hs _ _ _
    centralIso_halfBraiding := fun _ _ _ => (hE _).eq_of_src _ _ }

end Composite

section Centered

variable {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- A centered bimodule category with only zero objects is a composite of two centered
bimodule categories one of which has only zero objects. -/
noncomputable def centeredCompositeOfIsZero (M : CenteredBimod C D) (N : CenteredBimod D E)
    (Q : CenteredBimod C E) (z : Q.carrier) (hQ : ∀ q : Q.carrier, IsZero q)
    (h : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n) :
    CenteredBimod.Composite M N Q :=
  have hs : ∀ x y : Q.carrier, Subsingleton (x ⟶ y) :=
    fun x _ => ⟨fun f g => (hQ x).eq_of_src f g⟩
  have _ := Q.toBimodCatB.isLocallyPresentable
  let F : TensorCat.BalancedFunctor k D.carrier M.carrier N.carrier Q.carrier :=
    PrTensorLemmas.constBalancedFunctor hs z
  let l : F.Lineators C.carrier E.carrier :=
    { leftLineator := fun _ _ _ => (hQ _).iso (hQ _)
      leftLineator_naturality := fun _ _ _ => (hQ _).eq_of_src _ _
      leftLineator_assoc := fun _ _ _ _ => (hQ _).eq_of_src _ _
      leftLineator_unit := fun _ _ => (hQ _).eq_of_src _ _
      rightLineator := fun _ _ _ => (hQ _).iso (hQ _)
      rightLineator_naturality := fun _ _ _ => (hQ _).eq_of_src _ _
      rightLineator_assoc := fun _ _ _ _ => (hQ _).eq_of_src _ _
      rightLineator_unit := fun _ _ => (hQ _).eq_of_src _ _
      middle := fun _ _ _ _ => (hQ _).eq_of_src _ _
      leftLineator_balancing := fun _ _ _ _ => (hQ _).eq_of_src _ _
      rightLineator_balancing := fun _ _ _ _ => (hQ _).eq_of_src _ _ }
  CenteredBimod.Composite.ofCenteringEq
    { functor := F
      bimoduleStructure := l.bimoduleStructure
      isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_of_isZero F hQ h }
    fun _ _ _ => (hQ _).eq_of_src _ _

end Centered

end BraidedDualizability
