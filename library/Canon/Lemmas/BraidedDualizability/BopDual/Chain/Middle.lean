/-
The middle isomorphism of the chain on a zigzag frame.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Extensions
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Slots
import Canon.Lemmas.BraidedDualizability.BopDual.Generators
import Canon.Lemmas.PrTensor.CentralLeftAction
import Canon.Lemmas.PrTensor.CompositeUnit

/-!
# The middle isomorphism

On the generators `(x, (y, z))` of the middle category of a frame both legs of the composing
functor are tensor products of `x`, `y` and `z`, bracketed to the right and to the left; the
associator between them is monoidal and crossed, and so extends to a crossed isomorphism
(`BraidedDualizability.Chain.Extensions.exists_middleIso`).
-/

namespace BraidedDualizability.Chain

open CategoryTheory MonoidalCategory PrTensor BrDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

attribute [local instance] sectLMonoidal sectRMonoidal sectLCompMonoidal sectRCompMonoidal
  regularPairMonoidal TensorCat.prodFstMonoidal TensorCat.prodSndMonoidal

variable {k : Type u} [Field k] {A X : BrTensCat k}

/-- The tensor constraint of the canonical functor is that of the tensor product of the
reverse. -/
theorem regularUnderlying_μ (p q : A.bop.carrier × A.bop.carrier) :
    μ (regularUnderlying A) p q = tensorμ p.1 p.2 q.1 q.2 := by
  have h := NatTrans.IsMonoidal.tensor (τ := (regularForgetIso A).hom) p q
  simp only [regularForgetIso, Iso.refl_hom, NatTrans.id_app] at h
  erw [Category.comp_id, id_tensorHom_id, Category.id_comp] at h
  exact h

variable (A)

/-- The first member of a right bracketing: `(x, (y, z)) ↦ x`, crossing by the braiding of the
reverse. -/
noncomputable abbrev rightFst :
    A.bop.carrier × (A.bop.carrier × A.bop.carrier) ⥤ Center A.bop.carrier :=
  CategoryTheory.Prod.fst _ _ ⋙ Center.ofBraided A.bop.carrier

/-- The second member of a right bracketing: `(x, (y, z)) ↦ y ⊗ z`. -/
noncomputable abbrev rightSnd :
    A.bop.carrier × (A.bop.carrier × A.bop.carrier) ⥤ Center A.bop.carrier :=
  CategoryTheory.Prod.snd A.carrier (A.carrier × A.carrier) ⋙ regularPair A

/-- The first member of a left bracketing: `(x, (y, z)) ↦ x ⊗ y`. -/
noncomputable abbrev leftFst :
    A.bop.carrier × (A.bop.carrier × A.bop.carrier) ⥤ Center A.bop.carrier :=
  (CategoryTheory.Prod.fst A.carrier (A.carrier × A.carrier)).prod'
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst A.carrier A.carrier) ⋙
    regularPair A

/-- The second member of a left bracketing: `(x, (y, z)) ↦ z`, crossing by the inverse braiding
of the reverse. -/
noncomputable abbrev leftSnd :
    A.bop.carrier × (A.bop.carrier × A.bop.carrier) ⥤ Center A.bop.carrier :=
  CategoryTheory.Prod.snd A.carrier (A.carrier × A.carrier) ⋙
    CategoryTheory.Prod.snd A.carrier A.carrier ⋙ Center.ofBraided A.carrier

/-- The tensor product bracketed to the right. -/
noncomputable abbrev rightBracket :
    A.bop.carrier × (A.bop.carrier × A.bop.carrier) ⥤ A.bop.carrier :=
  ((rightFst A) ⋙ Center.forget A.bop.carrier).prod' ((rightSnd A) ⋙ Center.forget A.bop.carrier) ⋙
    tensor A.bop.carrier

/-- The tensor product bracketed to the left. -/
noncomputable abbrev leftBracket :
    A.bop.carrier × (A.bop.carrier × A.bop.carrier) ⥤ A.bop.carrier :=
  ((leftFst A) ⋙ Center.forget A.bop.carrier).prod' ((leftSnd A) ⋙ Center.forget A.bop.carrier) ⋙
    tensor A.bop.carrier

/-- The associator between the two bracketings. -/
noncomputable def bracketIso : (rightBracket A) ≅ (leftBracket A) :=
  NatIso.ofComponents (fun x => (α_ x.1 x.2.1 x.2.2).symm) fun f =>
    associator_inv_naturality f.1 f.2.1 f.2.2

/-- The tensor constraint of a pointwise tensor product of two monoidal functors. -/
theorem μ_prod'_tensor {V C : Type*} [Category V] [MonoidalCategory V] [Category C]
    [MonoidalCategory C] [BraidedCategory C] (P R : V ⥤ C) [P.Monoidal] [R.Monoidal] (x y : V) :
    μ (P.prod' R ⋙ tensor C) x y =
      tensorμ (P.obj x) (R.obj x) (P.obj y) (R.obj y) ≫ (μ P x y ⊗ₘ μ R x y) := by
  simp

/-- The unit constraint of a pointwise tensor product of two monoidal functors. -/
theorem ε_prod'_tensor {V C : Type*} [Category V] [MonoidalCategory V] [Category C]
    [MonoidalCategory C] [BraidedCategory C] (P R : V ⥤ C) [P.Monoidal] [R.Monoidal] :
    ε (P.prod' R ⋙ tensor C) = (λ_ (𝟙_ C)).inv ≫ (ε P ⊗ₘ ε R) := by
  simp

/-- The unit constraint of the canonical functor is that of the tensor product. -/
theorem regularUnderlying_ε :
    ε (regularUnderlying A) = (λ_ (𝟙_ A.bop.carrier)).inv :=
  (Category.comp_id _).symm.trans
    (NatTrans.IsMonoidal.unit (τ := (regularForgetIso A).hom))

/-- The tensor constraint of a functor followed by the canonical functor. -/
theorem μ_comp_regular {V : Type*} [Category V] [MonoidalCategory V]
    (P : V ⥤ A.carrier × A.carrier) [P.Monoidal] (x y : V) :
    μ ((P ⋙ regularPair A) ⋙ Center.forget A.bop.carrier) x y =
      μ (regularUnderlying A) (P.obj x) (P.obj y) ≫ (regularUnderlying A).map (μ P x y) := by
  simp
  exact (Category.assoc _ _ _).symm

/-- The unit constraint of a functor followed by the canonical functor. -/
theorem ε_comp_regular {V : Type*} [Category V] [MonoidalCategory V]
    (P : V ⥤ A.carrier × A.carrier) [P.Monoidal] :
    ε ((P ⋙ regularPair A) ⋙ Center.forget A.bop.carrier) =
      ε (regularUnderlying A) ≫ (regularUnderlying A).map (ε P) := by
  simp
  exact (Category.assoc _ _ _).symm

/-- The associator between the two bracketings is monoidal. -/
instance bracketIso_isMonoidal : NatTrans.IsMonoidal ((bracketIso A)).hom where
  unit := by
    have h₂ : ε ((rightSnd A) ⋙ Center.forget A.bop.carrier) =
        (λ_ (𝟙_ A.bop.carrier)).inv :=
      (ε_comp_regular A _).trans ((congrArg (ε (regularUnderlying A) ≫ ·)
        ((regularUnderlying A).map_id _)).trans
          ((Category.comp_id _).trans (regularUnderlying_ε A)))
    have h₃ : ε ((leftFst A) ⋙ Center.forget A.bop.carrier) =
        (λ_ (𝟙_ A.bop.carrier)).inv := by
      refine (ε_comp_regular A _).trans ((congrArg (ε (regularUnderlying A) ≫ ·)
        ((congrArg (regularUnderlying A).map (Prod.ext ?_ ?_)).trans
          ((regularUnderlying A).map_id _))).trans
            ((Category.comp_id _).trans (regularUnderlying_ε A)))
      · simp; rfl
      · simp; exact Category.id_comp _
    have h₁ : ε ((rightFst A) ⋙ Center.forget A.bop.carrier) = 𝟙 _ :=
      (Category.id_comp _).trans (Category.id_comp _)
    have h₄ : ε ((leftSnd A) ⋙ Center.forget A.bop.carrier) = 𝟙 _ :=
      (Category.id_comp _).trans ((congrArg (· ≫ _) (Category.id_comp _)).trans
        (Category.id_comp _))
    rw [ε_prod'_tensor, ε_prod'_tensor, h₁, h₂, h₃, h₄]
    change ((λ_ (𝟙_ A.bop.carrier)).inv ≫
        (𝟙 (𝟙_ A.bop.carrier) ⊗ₘ (λ_ (𝟙_ A.bop.carrier)).inv)) ≫
        (α_ (𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier)).inv =
      (λ_ (𝟙_ A.bop.carrier)).inv ≫
        ((λ_ (𝟙_ A.bop.carrier)).inv ⊗ₘ 𝟙 (𝟙_ A.bop.carrier))
    monoidal
  tensor x y := by
    have h₁ : μ ((rightFst A) ⋙ Center.forget A.bop.carrier) x y =
        𝟙 (x.1 ⊗ y.1) := (Category.id_comp _).trans (Category.id_comp _)
    have h₂ : μ ((rightSnd A) ⋙ Center.forget A.bop.carrier) x y =
        tensorμ x.2.1 x.2.2 y.2.1 y.2.2 :=
      (μ_comp_regular A _ x y).trans ((congrArg (μ (regularUnderlying A) x.2 y.2 ≫ ·)
        ((regularUnderlying A).map_id _)).trans
          ((Category.comp_id _).trans (regularUnderlying_μ x.2 y.2)))
    have h₃ : μ ((leftFst A) ⋙ Center.forget A.bop.carrier) x y =
        tensorμ x.1 x.2.1 y.1 y.2.1 := by
      refine (μ_comp_regular A _ x y).trans
        ((congrArg (μ (regularUnderlying A) (x.1, x.2.1) (y.1, y.2.1) ≫ ·)
          ((congrArg (regularUnderlying A).map (Prod.ext ?_ ?_)).trans
            ((regularUnderlying A).map_id _))).trans
          ((Category.comp_id _).trans (regularUnderlying_μ (x.1, x.2.1) (y.1, y.2.1))))
      · simp; rfl
      · simp; exact Category.id_comp _
    have h₄ : μ ((leftSnd A) ⋙ Center.forget A.bop.carrier) x y =
        𝟙 (x.2.2 ⊗ y.2.2) :=
      (Category.id_comp _).trans ((congrArg (· ≫ _) (Category.id_comp _)).trans
        (Category.id_comp _))
    rw [μ_prod'_tensor, μ_prod'_tensor, h₁, h₂, h₃, h₄]
    change (tensorμ x.1 (x.2.1 ⊗ x.2.2) y.1 (y.2.1 ⊗ y.2.2) ≫
        (𝟙 (x.1 ⊗ y.1) ⊗ₘ tensorμ x.2.1 x.2.2 y.2.1 y.2.2)) ≫
        (α_ (x.1 ⊗ y.1) (x.2.1 ⊗ y.2.1) (x.2.2 ⊗ y.2.2)).inv =
      ((α_ x.1 x.2.1 x.2.2).inv ⊗ₘ (α_ y.1 y.2.1 y.2.2).inv) ≫
        tensorμ (x.1 ⊗ x.2.1) x.2.2 (y.1 ⊗ y.2.1) y.2.2 ≫
          (tensorμ x.1 x.2.1 y.1 y.2.1 ⊗ₘ 𝟙 (x.2.2 ⊗ y.2.2))
    rw [id_tensorHom, tensorHom_id,
      ← cancel_epi ((α_ x.1 x.2.1 x.2.2).hom ⊗ₘ (α_ y.1 y.2.1 y.2.2).hom)]
    have h := associator_monoidal x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
    simp only [← Category.assoc, Iso.comp_inv_eq]
    simp only [Category.assoc] at h ⊢
    rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
      Category.id_comp]
    exact h.symm

variable {A}

/-- A morphism into the image of an extended functor, continued along the functor. -/
theorem map_comp_map {Q B V : Type*} [Category Q] [Category B] [Category V] {τ : V ⥤ Q}
    {m : Q ⥤ B} {T : V ⥤ B} (θ : τ ⋙ m ≅ T) {Y : B} {M M' : Q} {w z : V} (a : Y ⟶ m.obj M)
    (b : M ⟶ M') (b' : M' ⟶ τ.obj w) (ι : w ⟶ z) :
    a ≫ m.map (b ≫ b' ≫ τ.map ι) =
      ((a ≫ m.map (b ≫ b') ≫ θ.hom.app w) ≫ T.map ι) ≫ θ.inv.app z := by
  simp

/-- Leaving and entering an extension does nothing. -/
theorem comp_inv_id_hom {B V : Type*} [Category B] [Category V] {F G : V ⥤ B} (θ : F ≅ G) {Y : B}
    {z : V} (i : Y ⟶ G.obj z) : i ≫ θ.inv.app z ≫ 𝟙 _ ≫ θ.hom.app z = i := by
  simp

variable {I : CentralAlg A X} {J : CentralAlg X A} {fr : ZigzagFrame A X I J} (e : Extensions fr)

namespace Extensions

/-- The first leg on generators is the tensor product bracketed to the right. -/
noncomputable def firstLegIso :
    firstLeg (fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier)) e.compose ≅ (rightBracket A) :=
  pairLeg (T := firstGen fr) (G₁ := rightFst A) (G₂ := rightSnd A) fr.firstMiddle
    (chainLeft e.first e.second e.mult) e.firstIso e.multIso

/-- The first leg on generators is monoidally the tensor product. -/
instance firstLegIso_isMonoidal : NatTrans.IsMonoidal e.firstLegIso.hom :=
  pairLeg_isMonoidal (T := firstGen fr) (G₁ := rightFst A) (G₂ := rightSnd A) fr.firstMiddle
    (chainLeft e.first e.second e.mult) e.firstIso e.multIso

/-- The second leg on generators is the tensor product bracketed to the left. -/
noncomputable def secondLegIso :
    secondLeg (fr.middle ⋙ J.left) e.compose ≅ (leftBracket A) :=
  pairLeg (T := secondGen fr) (G₁ := leftFst A) (G₂ := leftSnd A) fr.secondMiddle
    (chainRight e.first e.second e.mult) e.secondIso e.multIso

/-- The second leg on generators is monoidally the tensor product. -/
instance secondLegIso_isMonoidal : NatTrans.IsMonoidal e.secondLegIso.hom :=
  pairLeg_isMonoidal (T := secondGen fr) (G₁ := leftFst A) (G₂ := leftSnd A) fr.secondMiddle
    (chainRight e.first e.second e.mult) e.secondIso e.multIso

/-- The middle isomorphism on generators. -/
noncomputable def genIso :
    firstLeg (fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier)) e.compose ≅
      secondLeg (fr.middle ⋙ J.left) e.compose :=
  e.firstLegIso ≪≫ (bracketIso A) ≪≫ e.secondLegIso.symm

/-- The middle isomorphism on generators is monoidal. -/
instance genIso_isMonoidal : NatTrans.IsMonoidal e.genIso.hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    (e.firstLegIso.hom ≫ (bracketIso A).hom ≫ e.secondLegIso.inv))

/-- The crossing through the first leg on generators. -/
theorem crossesSquare_firstLegIso (v : A.bop.carrier × (A.bop.carrier × A.bop.carrier))
    {z₁ z₂ : A.bop.carrier} (ι₁ : ((rightFst A).obj v).1 ⟶ z₁) (ι₂ : ((rightSnd A).obj v).1 ⟶ z₂)
    (f₁ : ∀ c : A.bop.carrier, z₁ ⊗ c ⟶ c ⊗ z₁) (f₂ : ∀ c : A.bop.carrier, z₂ ⊗ c ⟶ c ⊗ z₂)
    (h₁ : ∀ c, CrossesSquare (X := A.bop.carrier) ι₁ (𝟙 c) (((rightFst A).obj v).2.β c).hom (f₁ c))
    (h₂ : ∀ c, CrossesSquare (X := A.bop.carrier) ι₂ (𝟙 c) (((rightSnd A).obj v).2.β c).hom (f₂ c))
    (γ : ∀ r : e.target.carrier,
      e.pairs.functor.obj (z₁, z₂) ⊗ r ⟶ r ⊗ e.pairs.functor.obj (z₁, z₂))
    (hγ : ∀ {r r' : e.target.carrier} (g : r ⟶ r'), CrossesSquare (𝟙 _) g (γ r) (γ r'))
    (hp : ∀ x, conjMap e.pairs.functor (z := (z₁, z₂)) (p := x)
      (Prod.mkHom (f₁ x.1) (f₂ x.2)) = γ (e.pairs.functor.obj x))
    (p : I.carrier × J.carrier) :
    CrossesSquare
      ((e.firstLegIso.hom.app v ≫ (ι₁ ⊗ₘ ι₂)) ≫ e.multIso.inv.app (z₁, z₂))
      (𝟙 (e.compose.obj p))
      (crossFirst e.compose ((fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier)).obj v) p)
      (conjMap e.mult
        (crossPair (γ (e.first.obj p.1))
          (β_ (e.second.obj p.2) (e.pairs.functor.obj (z₁, z₂))).inv)) := by
  have h := crossesSquare_crossFirst e.first e.second e.mult
    ((fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier)).obj v) _ p _
    (@crossesSquare_pairIso k _ _ _ _ A.bop.toTensCat A.bop.toTensCat I.toTensCat
      e.target.toTensCat (firstProduct fr) (rightFst A) (rightSnd A)
      (fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier))
      (inferInstance : (rightFst A).Monoidal) (inferInstance : (rightSnd A).Monoidal) inferInstance
      fr.firstMiddle e.first e.firstMonoidal e.first_linear
      e.pairs.functor e.pairs.monoidal e.firstIso e.firstIso_isMonoidal v z₁ z₂ ι₁ ι₂ f₁ f₂ h₁ h₂
      γ hγ
      hp p.1)
  refine (congrArg (fun t => CrossesSquare t _ _ _) ?_).mp h
  simp only [firstLegIso, pairLeg_app]
  exact map_comp_map e.multIso _ _ _ (Prod.mkHom ι₁ ι₂)

/-- The crossing through the second leg on generators. -/
theorem crossesSquare_secondLegIso (v : A.bop.carrier × (A.bop.carrier × A.bop.carrier))
    {z₁ z₂ : A.bop.carrier} (ι₁ : ((leftFst A).obj v).1 ⟶ z₁) (ι₂ : ((leftSnd A).obj v).1 ⟶ z₂)
    (f₁ : ∀ c : A.bop.carrier, z₁ ⊗ c ⟶ c ⊗ z₁) (f₂ : ∀ c : A.bop.carrier, z₂ ⊗ c ⟶ c ⊗ z₂)
    (h₁ : ∀ c, CrossesSquare (X := A.bop.carrier) ι₁ (𝟙 c) (((leftFst A).obj v).2.β c).hom (f₁ c))
    (h₂ : ∀ c, CrossesSquare (X := A.bop.carrier) ι₂ (𝟙 c) (((leftSnd A).obj v).2.β c).hom (f₂ c))
    (γ : ∀ r : e.target.carrier,
      e.pairs.functor.obj (z₁, z₂) ⊗ r ⟶ r ⊗ e.pairs.functor.obj (z₁, z₂))
    (hγ : ∀ {r r' : e.target.carrier} (g : r ⟶ r'), CrossesSquare (𝟙 _) g (γ r) (γ r'))
    (hp : ∀ x, conjMap e.pairs.functor (z := (z₁, z₂)) (p := x)
      (Prod.mkHom (f₁ x.1) (f₂ x.2)) = γ (e.pairs.functor.obj x))
    (p : I.carrier × J.carrier) :
    CrossesSquare
      ((e.secondLegIso.hom.app v ≫ (ι₁ ⊗ₘ ι₂)) ≫ e.multIso.inv.app (z₁, z₂))
      (𝟙 (e.compose.obj p))
      (crossSecond e.compose ((fr.middle ⋙ J.left).obj v) p)
      (conjMap e.mult
        (crossPair (β_ (e.pairs.functor.obj (z₁, z₂)) (e.first.obj p.1)).hom
          (γ (e.second.obj p.2)))) := by
  have h := crossesSquare_crossSecond e.first e.second e.mult
    ((fr.middle ⋙ J.left).obj v) _ p _
    (@crossesSquare_pairIso k _ _ _ _ A.bop.toTensCat A.bop.toTensCat J.toTensCat
      e.target.toTensCat (secondProduct fr) (leftFst A) (leftSnd A)
      (fr.middle ⋙ J.left)
      (inferInstance : (leftFst A).Monoidal) (inferInstance : (leftSnd A).Monoidal) inferInstance
      fr.secondMiddle e.second e.secondMonoidal e.second_linear
      e.pairs.functor e.pairs.monoidal e.secondIso e.secondIso_isMonoidal v z₁ z₂ ι₁ ι₂ f₁ f₂ h₁
      h₂ γ hγ
      hp p.2)
  refine (congrArg (fun t => CrossesSquare t _ _ _) ?_).mp h
  simp only [secondLegIso, pairLeg_app]
  exact map_comp_map e.multIso _ _ _ (Prod.mkHom ι₁ ι₂)

/-- The middle isomorphism on generators is crossed at an object when the identifications of
the two crossings with crossings of `Q` differ by the associator. -/
theorem crossesSquare_genIso (v : A.bop.carrier × (A.bop.carrier × A.bop.carrier))
    {p : I.carrier × J.carrier} {z z' : A.bop.carrier × A.bop.carrier}
    (i : (rightBracket A).obj v ⟶ (tensor A.bop.carrier).obj z)
    (j : (leftBracket A).obj v ≅ (tensor A.bop.carrier).obj z')
    {c : e.mult.obj (e.pairs.functor.obj z) ⟶ e.mult.obj (e.pairs.functor.obj z')}
    {g : e.mult.obj (e.pairs.functor.obj z) ⊗ e.compose.obj p ⟶
      e.compose.obj p ⊗ e.mult.obj (e.pairs.functor.obj z)}
    {g' : e.mult.obj (e.pairs.functor.obj z') ⊗ e.compose.obj p ⟶
      e.compose.obj p ⊗ e.mult.obj (e.pairs.functor.obj z')}
    (hi : CrossesSquare ((e.firstLegIso.hom.app v ≫ i) ≫ e.multIso.inv.app z)
      (𝟙 (e.compose.obj p))
      (crossFirst e.compose ((fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier)).obj v) p) g)
    (hc : CrossesSquare c (𝟙 (e.compose.obj p)) g g')
    (hj : CrossesSquare ((e.secondLegIso.hom.app v ≫ j.hom) ≫ e.multIso.inv.app z')
      (𝟙 (e.compose.obj p)) (crossSecond e.compose ((fr.middle ⋙ J.left).obj v) p) g')
    (he : (bracketIso A).hom.app v ≫ j.hom =
      i ≫ e.multIso.inv.app z ≫ c ≫ e.multIso.hom.app z') :
    CrossesSquare (e.genIso.hom.app v) (𝟙 (e.compose.obj p))
      (crossFirst e.compose ((fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier)).obj v) p)
      (crossSecond e.compose ((fr.middle ⋙ J.left).obj v) p) := by
  have hj' := CrossesSquare.symm
    (e := (e.secondLegIso.app v ≪≫ j) ≪≫ (e.multIso.app z').symm)
    (d := Iso.refl (e.compose.obj p)) hj
  have h := (hi.comp hc).comp hj'
  have hd : (𝟙 (e.compose.obj p) ≫ 𝟙 (e.compose.obj p)) ≫ (Iso.refl (e.compose.obj p)).inv =
      𝟙 (e.compose.obj p) := by simp
  rw [hd] at h
  refine (congrArg (fun t => CrossesSquare t _ _ _) ?_).mp h
  have he' : (bracketIso A).hom.app v =
      i ≫ e.multIso.inv.app z ≫ c ≫ e.multIso.hom.app z' ≫ j.inv := by
    have h' := congrArg (· ≫ j.inv) he
    simpa using h'
  simp [genIso, he']

/-- On generators the middle isomorphism is crossed. -/
theorem genIso_isCrossed : IsCrossed e.compose e.genIso := by
  refine isCrossed_of_slots₃ e.compose e.genIso (fun (a : A.bop.carrier) p => ?_)
    (fun (b : A.bop.carrier) p => ?_) (fun (c : A.bop.carrier) p => ?_)
  · have h₁ := e.crossesSquare_firstLegIso (a, (𝟙_ A.bop.carrier, 𝟙_ A.bop.carrier))
      (z₁ := a) (z₂ := 𝟙_ A.bop.carrier) (𝟙 a) (λ_ (𝟙_ A.bop.carrier)).hom
      (fun q : A.bop.carrier => (β_ a q).hom)
      (fun q : A.bop.carrier => (β_ (𝟙_ A.bop.carrier) q).hom)
      (fun q => CrossesSquare.refl _) (fun q => crossesSquare_regular_right A _ q)
      (fun r => (β_ _ r).hom) (fun g => CrossesSquare.braiding _ g)
      (fun x => conjMap_pair_braiding e.pairs (a, _) x) p
    have h₂ := e.crossesSquare_secondLegIso (a, (𝟙_ A.bop.carrier, 𝟙_ A.bop.carrier))
      (z₁ := a) (z₂ := 𝟙_ A.bop.carrier) (ρ_ a).hom (𝟙 _)
      (fun q : A.bop.carrier => (β_ q a).inv)
      (fun q : A.bop.carrier => (β_ q (𝟙_ A.bop.carrier)).inv)
      (fun q => crossesSquare_regular_left A a q) (fun q => CrossesSquare.refl _)
      (fun r => (β_ r _).inv) (fun g => CrossesSquare.braiding_inv _ g)
      (fun x => conjMap_pair_braiding_inv e.pairs (a, _) x) p
    refine e.crossesSquare_genIso _ (z := (a, 𝟙_ A.bop.carrier)) (z' := (a, 𝟙_ A.bop.carrier)) _
      (ρ_ a ⊗ᵢ Iso.refl (𝟙_ A.bop.carrier)) h₁ (CrossesSquare.refl _) h₂ ?_
    refine Eq.trans ?_ (comp_inv_id_hom e.multIso _).symm
    change (α_ a (𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier)).inv ≫ ((ρ_ a).hom ⊗ₘ 𝟙 _) =
      𝟙 a ⊗ₘ (λ_ (𝟙_ A.bop.carrier)).hom
    monoidal
  · have h₁ := e.crossesSquare_firstLegIso (𝟙_ A.bop.carrier, (b, 𝟙_ A.bop.carrier))
      (z₁ := 𝟙_ A.bop.carrier) (z₂ := b) (𝟙 _) (ρ_ b).hom
      (fun q : A.bop.carrier => (β_ q (𝟙_ A.bop.carrier)).inv)
      (fun q : A.bop.carrier => (β_ q b).inv)
      (fun q => by
        change CrossesSquare _ _ (β_ (𝟙_ A.bop.carrier) q).hom _
        rw [braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
        exact CrossesSquare.refl _)
      (fun q => crossesSquare_regular_left A b q)
      (fun r => (β_ r _).inv) (fun g => CrossesSquare.braiding_inv _ g)
      (fun x => conjMap_pair_braiding_inv e.pairs (_, b) x) p
    have h₂ := e.crossesSquare_secondLegIso (𝟙_ A.bop.carrier, (b, 𝟙_ A.bop.carrier))
      (z₁ := b) (z₂ := 𝟙_ A.bop.carrier) (λ_ b).hom (𝟙 _)
      (fun q : A.bop.carrier => (β_ b q).hom)
      (fun q : A.bop.carrier => (β_ (𝟙_ A.bop.carrier) q).hom)
      (fun q => crossesSquare_regular_right A b q)
      (fun q => by
        change CrossesSquare _ _ (β_ q (𝟙_ A.bop.carrier)).inv _
        rw [braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
        exact CrossesSquare.refl _)
      (fun r => (β_ _ r).hom) (fun g => CrossesSquare.braiding _ g)
      (fun x => conjMap_pair_braiding e.pairs (b, _) x) p
    refine e.crossesSquare_genIso _ (z := (𝟙_ A.bop.carrier, b)) (z' := (b, 𝟙_ A.bop.carrier)) _
      (λ_ b ⊗ᵢ Iso.refl (𝟙_ A.bop.carrier)) h₁
      ((congrArg₂ (CrossesSquare _ _) (congrArg (conjMap e.mult) (crossPair_braiding_inv _ _ _))
        (congrArg (conjMap e.mult) (crossPair_braiding _ _ _))).mpr
          (crossesSquare_copies e.pairs e.multIso e.mult_linear b _)) h₂ ?_
    simp [rightCopyIso, leftCopyIso]
    change (α_ (𝟙_ A.bop.carrier) b (𝟙_ A.bop.carrier)).inv ≫ ((λ_ b).hom ⊗ₘ 𝟙 _) =
      (𝟙 _ ⊗ₘ (ρ_ b).hom) ≫ (λ_ b).hom ≫ (ρ_ b).inv
    monoidal
  · have h₁ := e.crossesSquare_firstLegIso (𝟙_ A.bop.carrier, (𝟙_ A.bop.carrier, c))
      (z₁ := 𝟙_ A.bop.carrier) (z₂ := c) (𝟙 _) (λ_ c).hom
      (fun q : A.bop.carrier => (β_ (𝟙_ A.bop.carrier) q).hom)
      (fun q : A.bop.carrier => (β_ c q).hom)
      (fun q => CrossesSquare.refl _) (fun q => crossesSquare_regular_right A c q)
      (fun r => (β_ _ r).hom) (fun g => CrossesSquare.braiding _ g)
      (fun x => conjMap_pair_braiding e.pairs (_, c) x) p
    have h₂ := e.crossesSquare_secondLegIso (𝟙_ A.bop.carrier, (𝟙_ A.bop.carrier, c))
      (z₁ := 𝟙_ A.bop.carrier) (z₂ := c) (ρ_ (𝟙_ A.bop.carrier)).hom (𝟙 c)
      (fun q : A.bop.carrier => (β_ q (𝟙_ A.bop.carrier)).inv)
      (fun q : A.bop.carrier => (β_ q c).inv)
      (fun q => crossesSquare_regular_left A _ q) (fun q => CrossesSquare.refl _)
      (fun r => (β_ r _).inv) (fun g => CrossesSquare.braiding_inv _ g)
      (fun x => conjMap_pair_braiding_inv e.pairs (_, c) x) p
    refine e.crossesSquare_genIso _ (z := (𝟙_ A.bop.carrier, c)) (z' := (𝟙_ A.bop.carrier, c)) _
      (ρ_ (𝟙_ A.bop.carrier) ⊗ᵢ Iso.refl c) h₁
      (CrossesSquare.refl _) h₂ ?_
    refine Eq.trans ?_ (comp_inv_id_hom e.multIso _).symm
    change (α_ (𝟙_ A.bop.carrier) (𝟙_ A.bop.carrier) c).inv ≫
        ((ρ_ (𝟙_ A.bop.carrier)).hom ⊗ₘ 𝟙 c) =
      𝟙 (𝟙_ A.bop.carrier) ⊗ₘ (λ_ c).hom
    monoidal

/-- The legs of the composing functor over the middle category have a crossed isomorphism. -/
theorem exists_middleIso :
    ∃ σ : firstLeg (I.right : X.carrier ⥤ Center I.carrier) e.compose ≅
        secondLeg J.left e.compose,
      IsCrossed e.compose σ := by
  let assoc₁ : fr.middle ⋙ firstLeg (I.right : X.carrier ⥤ Center I.carrier) e.compose ≅
      firstLeg (fr.middle ⋙ (I.right : X.carrier ⥤ Center I.carrier)) e.compose :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm _
  let assoc₂ : fr.middle ⋙ secondLeg J.left e.compose ≅
      secondLeg (fr.middle ⋙ J.left) e.compose :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm _
  have h₁ : NatTrans.IsMonoidal assoc₁.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Functor.associator _ _ _).inv _))
  have h₂ : NatTrans.IsMonoidal assoc₂.inv :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight (Functor.associator _ _ _).hom _ ≫
      (Functor.associator _ _ _).hom))
  have : NatTrans.IsMonoidal (assoc₁ ≪≫ e.genIso ≪≫ assoc₂.symm).hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (assoc₁.hom ≫ e.genIso.hom ≫ assoc₂.inv))
  obtain ⟨σ, hσ, -⟩ := exists_isCrossed_of_dense (k := k) (F := e.compose) X.isPrTensor
    A.isPrTensor e.isCocontinuousBilinear_compose
    (PrTensor.CentralAlg.isCocontinuousLinear_right_forget I)
    (PrTensorLemmas.isCocontinuousLinear_left_forget J) fr.middle_dense
    (TensDual.isCocontDense_id (k := k) (P₁ := I.carrier))
    (TensDual.isCocontDense_id (k := k) (P₁ := J.carrier))
    (assoc₁ ≪≫ e.genIso ≪≫ assoc₂.symm) fun x c d => by
      have h := e.genIso_isCrossed.cross x (c, d)
      have hx : (assoc₁ ≪≫ e.genIso ≪≫ assoc₂.symm).hom.app x = e.genIso.hom.app x := by
        simp [assoc₁, assoc₂]
        erw [e.compose.map_id, e.compose.map_id, Category.id_comp, Category.comp_id]
      rw [hx]
      exact h
  exact ⟨σ, hσ⟩

end Extensions

end BraidedDualizability.Chain
