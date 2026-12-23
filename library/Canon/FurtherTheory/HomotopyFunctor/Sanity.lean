import Canon.Bordism.Higher.BordGamma
import Canon.FurtherTheory.HomotopyFunctor
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.CobordismLow.DimensionOne.OrderedMonoid
import Canon.Lemmas.FurtherTheory.BordismLooping.BarMorphisms
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedStructure
import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels
import Canon.Lemmas.HigherCat.LoopGammaMonoidal

/-!
# Tests for functors induced on homotopy categories

Every symmetric monoidal functor induces one functor, up to isomorphism: for a map of `Γ`-objects it
is the functor of the map, and it is compatible with composites. The structures that maps induce
exist and are unique. Neither a functor with a transformation to the induced one nor a functor that
agrees with it on objects is induced.
-/

namespace FurtherTheory

namespace HomotopyFunctorSanity

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

variable {A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}

/-- The functor that `Φ` induces is read off the strict model of `Φ`; that it is symmetric monoidal
then follows. -/
theorem isHomotopyFunctor_iff_strictify (hT : IsSymmetricMonoidal T) (Φ : SymmMonoidalFunctor A T)
    (G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))) :
    IsHomotopyFunctor Φ G ↔
      Nonempty (G ⋙ hoCat.map ((symmMonoidalFun.resolutionUnit T).app (1 : ℕ)) ≅
        hoCat.map ((symmMonoidalFun.strictify Φ).app (1 : ℕ))) := by
  refine ⟨fun ⟨T', w, Z, γ, hT', hw, hZ, _⟩ => nonempty_comp_resolutionUnit_iso hT' hw hZ γ,
    fun ⟨γ⟩ => isHomotopyFunctor_of_comp_iso (isSymmetricMonoidal_resolution hT)
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T)
      (π₀_mk_postcompObj_resolutionUnit Φ) γ⟩

/-- The functor of the equivalence `w` is an equivalence of categories, so `G` is fixed by the
functor of `Z`, and the structures that are compared exist. -/
theorem exists_isEquivalence_of_isHomotopyFunctor (hA : IsSymmetricMonoidal A)
    (hT : IsSymmetricMonoidal T) {Φ : SymmMonoidalFunctor A T}
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))} (hG : IsHomotopyFunctor Φ G) :
    (∃ (T' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)) (w : T ⟶ T') (Z : A ⟶ T'),
      (hoCat.map (w.app (1 : ℕ))).IsEquivalence ∧
        Nonempty (G ⋙ hoCat.map (w.app (1 : ℕ)) ≅ hoCat.map (Z.app (1 : ℕ)))) ∧
    let _ := (hoSymmMonoidal hA).1
    let _ := (hoSymmMonoidal hA).2
    let _ := (hoSymmMonoidal hT).1
    let _ := (hoSymmMonoidal hT).2
    Nonempty (InducedComparisons A) ∧ Nonempty (InducedComparisons T) ∧ Nonempty G.Braided := by
  obtain ⟨T', w, Z, γ, hT', hw, -⟩ := id hG
  have cA := hoSymmMonoidal_nonempty_comparisons hA
  have cT := hoSymmMonoidal_nonempty_comparisons hT
  refine ⟨⟨T', w, Z, isEquivalence_hoCat_map_app hT hT' w hw, ⟨γ⟩⟩, ?_⟩
  intro _ _ _ _
  exact ⟨cA, cT, hG.nonempty_braided hA hT cA cT⟩

/-- Every symmetric monoidal functor induces one functor, up to isomorphism, and it depends on the
path component only. -/
theorem exists_isHomotopyFunctor_unique (hT : IsSymmetricMonoidal T) :
    (∀ Φ : SymmMonoidalFunctor A T, ∃ G, IsHomotopyFunctor Φ G) ∧
    ∀ (Φ Φ' : SymmMonoidalFunctor A T) (G G' : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))),
      SSet.π₀.mk (X := (symmMonoidalFun A T).core) Φ = SSet.π₀.mk Φ' →
      IsHomotopyFunctor Φ G → (IsHomotopyFunctor Φ' G' ↔ Nonempty (G ≅ G')) := by
  have := isEquivalence_hoCat_map_app hT (isSymmetricMonoidal_resolution hT)
    (symmMonoidalFun.resolutionUnit T) (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T)
  let F := hoCat.map ((symmMonoidalFun.resolutionUnit T).app (1 : ℕ))
  refine ⟨fun Φ => ⟨hoCat.map ((symmMonoidalFun.strictify Φ).app (1 : ℕ)) ⋙ F.inv,
    (isHomotopyFunctor_iff_strictify hT Φ _).2 ⟨Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ F.asEquivalence.counitIso ≪≫ Functor.rightUnitor _⟩⟩,
    fun Φ Φ' G G' h hG => ?_⟩
  rw [isHomotopyFunctor_iff_strictify hT] at hG ⊢
  obtain ⟨γ⟩ := hG
  obtain ⟨β, h₀, h₁⟩ := exists_homotopy_strictify
    (fun m K => (hT.1 m).1.kanComplex_obj 0 K.unop) h
  obtain ⟨ε⟩ := nonempty_hoCat_map_iso_ev (isSymmetricMonoidal_resolution hT) β
  rw [h₀, h₁] at ε
  exact ⟨fun ⟨γ'⟩ => ⟨((Functor.whiskeringRight _ _ _).obj F).preimageIso (γ ≪≫ ε ≪≫ γ'.symm)⟩,
    fun ⟨φ⟩ => ⟨Functor.isoWhiskerRight φ.symm F ≪≫ γ ≪≫ ε⟩⟩

/-- A map of `Γ`-objects induces its functor on homotopy categories. -/
theorem isHomotopyFunctor_ofNatTrans_iff (hT : IsSymmetricMonoidal T) (f : A ⟶ T)
    (G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))) :
    IsHomotopyFunctor (symmMonoidalFun.ofNatTrans f) G ↔ Nonempty (hoCat.map (f.app (1 : ℕ)) ≅ G) :=
  (exists_isHomotopyFunctor_unique hT).2 _ _ _ _ rfl
    ((isHomotopyFunctor_iff_strictify hT _ _).2 (by
      rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app, hoCat.map_comp]
      exact ⟨Iso.refl _⟩))

/-- So the identity induces the identity functor, and the looping of a field theory, a map of
`Γ`-objects out of a bordism `(∞, n)`-category, its functor on homotopy categories. -/
theorem isHomotopyFunctor_id_and_looping (hA : IsSymmetricMonoidal A) :
    IsHomotopyFunctor (symmMonoidalFun.ofNatTrans (𝟙 A)) (𝟭 _) ∧
    ∀ (k : ℕ) (B : HigherBord.BordGamma (1 + k) (1 + k))
      (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + k)) (Z : B.obj ⟶ C)
      (b : (B.obj.obj (0 : ℕ)).Obj), IsSymmetricMonoidal C →
        IsHomotopyFunctor (A := loopGamma k B.obj b)
          (symmMonoidalFun.ofNatTrans (loopGammaMap k Z (e' := objMap (Z.app (0 : ℕ)) b) rfl))
          (hoCat.map ((loopGammaMap k Z (e' := objMap (Z.app (0 : ℕ)) b) rfl).app (1 : ℕ))) :=
  ⟨(isHomotopyFunctor_ofNatTrans_iff hA _ _).2 ⟨eqToIso (hoCat.map_id _)⟩,
    fun k _ _ _ _ hC => (isHomotopyFunctor_ofNatTrans_iff (hC.loopGamma (k := k) _) _ _).2
      ⟨Iso.refl _⟩⟩

/-- Composites with maps of `Γ`-objects on either side induce composites. -/
theorem isHomotopyFunctor_comp {P T' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (hT : IsSymmetricMonoidal T) {Φ : (symmMonoidalFun A T).Obj}
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))} (hG : IsHomotopyFunctor Φ G) :
    (∀ f : P ⟶ A, IsHomotopyFunctor (objMap (symmMonoidalFun.precomp f T) Φ)
      (hoCat.map (f.app (1 : ℕ)) ⋙ G)) ∧
    (IsSymmetricMonoidal T' → ∀ g : T ⟶ T', IsHomotopyFunctor (symmMonoidalFun.postcompObj g Φ)
      (G ⋙ hoCat.map (g.app (1 : ℕ)))) := by
  obtain ⟨γ⟩ := (isHomotopyFunctor_iff_strictify hT Φ G).1 hG
  refine ⟨fun f => (isHomotopyFunctor_iff_strictify hT _ _).2 ?_, fun hT' g =>
    (isHomotopyFunctor_iff_strictify hT' _ _).2 ?_⟩
  · rw [symmMonoidalFun.strictify_precomp, NatTrans.comp_app, hoCat.map_comp]
    exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ γ⟩
  · rw [FusionFieldTheory.strictify_postcompObj, NatTrans.comp_app, hoCat.map_comp]
    refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G (eqToIso ?_) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ _⟩
    rw [← hoCat.map_comp, ← hoCat.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app,
      FusionFieldTheory.resolutionUnit_comp_resolutionMap]

/-- An isomorphic functor is induced too. -/
theorem isHomotopyFunctor_of_iso {Φ : SymmMonoidalFunctor A T}
    {G G' : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))} (hG : IsHomotopyFunctor Φ G)
    (ψ : G ≅ G') : IsHomotopyFunctor Φ G' := by
  obtain ⟨T', w, Z, γ, hT', hw, hZ, -⟩ := hG
  exact isHomotopyFunctor_of_comp_iso hT' hw hZ ((Functor.isoWhiskerRight ψ _).symm ≪≫ γ)

/-- The functor that a map of `Γ`-objects induces has a symmetric monoidal structure that the map
induces, and the map induces only one unit comparison and one tensorator. -/
theorem isHomotopyFunctor_and_exists_isInducedMonoidal
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (T.obj (1 : ℕ)))] [SymmetricCategory (hoCat (T.obj (1 : ℕ)))]
    (cA : InducedComparisons A) (cT : InducedComparisons T) (f : A ⟶ T) :
    IsHomotopyFunctor (symmMonoidalFun.ofNatTrans f) (hoCat.map (f.app (1 : ℕ))) ∧
      (∃ _ : (hoCat.map (f.app (1 : ℕ))).Braided, IsInducedMonoidal cA cT f) ∧
      ∀ b b' : (hoCat.map (f.app (1 : ℕ))).LaxMonoidal,
        @IsInducedMonoidal _ _ _ _ _ _ cA cT f b → @IsInducedMonoidal _ _ _ _ _ _ cA cT f b' →
          b.ε = b'.ε ∧ ∀ X Y, b.μ X Y = b'.μ X Y := by
  refine ⟨(isHomotopyFunctor_ofNatTrans_iff cT.isSymmetricMonoidal f _).2 ⟨Iso.refl _⟩,
    exists_isInducedMonoidal cA cT f, fun b b' h h' => ⟨?_, fun X Y => ?_⟩⟩
  · let S := (hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj (𝟙_ (hoCat (A.obj (1 : ℕ))))
    exact (cancel_mono ((hoCat.map (f.app (1 : ℕ))).map (cA.unitIso.hom.app S))).1
      ((h.2 S).trans (h'.2 S).symm)
  have := Bridge.isEquivalence_segalPair cA.isSymmetricMonoidal
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let S := P.objPreimage (X, Y)
  let e₁ := (CategoryTheory.Prod.fst _ _).mapIso (P.objObjPreimageIso (X, Y))
  let e₂ := (CategoryTheory.Prod.snd _ _).mapIso (P.objObjPreimageIso (X, Y))
  let F := hoCat.map (f.app (1 : ℕ))
  have h₀ : b.μ _ _ = b'.μ _ _ :=
    (cancel_mono (F.map (cA.tensorIso.hom.app S))).1 ((h.1 S).trans (h'.1 S).symm)
  exact (cancel_epi (F.mapIso e₁ ⊗ᵢ F.mapIso e₂).hom).1
    ((@Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F b _ _ _ _ e₁.hom e₂.hom).trans
      ((congrArg (· ≫ F.map (e₁.hom ⊗ₘ e₂.hom)) h₀).trans
        (@Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F b' _ _ _ _ e₁.hom e₂.hom).symm))

/-- An isomorphism with the functor of an equivalence leaves one unit comparison and one tensorator
for which it is monoidal. -/
theorem monoidal_structure_unique {T' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (hT : IsSymmetricMonoidal T) (hT' : IsSymmetricMonoidal T') {w : T ⟶ T'}
    (hw : ∀ m K, IsWeakEquivalence ((w.app m).app K))
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}
    {F : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T'.obj (1 : ℕ))} (e : G ⋙ hoCat.map (w.app (1 : ℕ)) ≅ F)
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [MonoidalCategory (hoCat (T.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (T'.obj (1 : ℕ)))] [(hoCat.map (w.app (1 : ℕ))).Monoidal]
    [F.LaxMonoidal] (b b' : G.LaxMonoidal)
    (h : @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom
      (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ G _ b _) _)
    (h' : @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom
      (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ G _ b' _) _) :
    b.ε = b'.ε ∧ ∀ X Y, b.μ X Y = b'.μ X Y := by
  have := isEquivalence_hoCat_map_app hT hT' w hw
  refine ⟨(hoCat.map (w.app (1 : ℕ))).map_injective
    ((cancel_epi (Functor.LaxMonoidal.ε (hoCat.map (w.app (1 : ℕ))))).1
      ((cancel_mono (e.hom.app (𝟙_ _))).1 (h.unit.trans h'.unit.symm))), fun X Y =>
    (hoCat.map (w.app (1 : ℕ))).map_injective
    ((cancel_epi (Functor.LaxMonoidal.μ (hoCat.map (w.app (1 : ℕ))) _ _)).1 ?_)⟩
  exact (cancel_mono (e.hom.app (X ⊗ Y))).1 ((h.tensor X Y).trans (h'.tensor X Y).symm)

/-- For all symmetric monoidal structures that `A` and `T` induce, the functor carries the unit to
the unit and tensor products to tensor products. -/
theorem nonempty_iso_unit_tensor {Φ : SymmMonoidalFunctor A T}
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))} (hG : IsHomotopyFunctor Φ G)
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (T.obj (1 : ℕ)))] [SymmetricCategory (hoCat (T.obj (1 : ℕ)))]
    (cA : InducedComparisons A) (cT : InducedComparisons T) :
    Nonempty (G.obj (𝟙_ _) ≅ 𝟙_ _) ∧
      ∀ X Y, Nonempty (G.obj (X ⊗ Y) ≅ G.obj X ⊗ G.obj Y) := by
  obtain ⟨_⟩ := hG.nonempty_braided cA.isSymmetricMonoidal cT.isSymmetricMonoidal ⟨cA⟩ ⟨cT⟩
  exact ⟨⟨(Functor.Monoidal.εIso G).symm⟩, fun X Y => ⟨(Functor.Monoidal.μIso G X Y).symm⟩⟩

/-- In the ordered monoid of natural numbers the functor that is constant at the unit is not induced
by the identity: the inequalities `0 ≤ n` are no isomorphisms. -/
theorem not_isHomotopyFunctor_one :
    ¬ IsHomotopyFunctor (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℕ))))
      (hoCat.map ((orderedGamma.map (1 : Multiplicative ℕ →* Multiplicative ℕ)
        monotone_const).app (1 : ℕ))) := by
  rw [isHomotopyFunctor_ofNatTrans_iff (isSymmetricMonoidal_orderedGamma _)]
  rintro ⟨e⟩
  have h : orderedGamma.element (orderedGamma.object (Multiplicative.ofAdd 1)) ≤
      orderedGamma.element (orderedGamma.object (1 : Multiplicative ℕ)) :=
    (CobordismLow.le_of_hom_orderedGamma
      (e.hom.app (hoCat.mk (orderedGamma.object (Multiplicative.ofAdd 1))))).trans_eq
        (congrArg orderedGamma.element (orderedGamma.map_object 1 monotone_const _))
  rw [orderedGamma.element_object, orderedGamma.element_object] at h
  exact absurd h (by decide)

/-- A target whose levels are Kan complexes is a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_of_isHomotopyFunctor
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) {Φ : SymmMonoidalFunctor A T}
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))} (hG : IsHomotopyFunctor Φ G) :
    IsSymmetricMonoidal T := by
  obtain ⟨T', w, _, _, hT', hw, _⟩ := hG
  exact (FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise w kT hT'.2 hw).2 hT'.1

/-- Between symmetric monoidal categories with one object the functor that a homomorphism `φ` of
monoids induces applies `φ` to the morphisms. -/
theorem isHomotopyFunctor_deloop {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] (φ : M →+ M') :
    IsHomotopyFunctor (A := deloop M) (T := deloop M')
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + 1)).map (AddCommMonCat.ofHom φ)))
        (hoCat.map (((barGamma (0 + 1)).map (AddCommMonCat.ofHom φ)).app (1 : ℕ))) ∧
      ∀ (x : ((deloop M).obj (1 : ℕ)).Obj) (a : M),
        (hoCat.map (((barGamma (0 + 1)).map (AddCommMonCat.ofHom φ)).app (1 : ℕ))).map
          (barLabel x a) = barLabel (objMap (((barGamma (0 + 1)).map
            (AddCommMonCat.ofHom φ)).app (1 : ℕ)) x) (φ a) :=
  ⟨(isHomotopyFunctor_ofNatTrans_iff (isSymmetricMonoidal_barGamma M') _ _).2 ⟨Iso.refl _⟩,
    map_barLabel φ⟩

/-- The identity functor is not induced by the zero map there, though the two agree on objects. -/
theorem not_isHomotopyFunctor_deloop_zero :
    ¬ IsHomotopyFunctor (A := deloop ℕ) (T := deloop ℕ)
      (symmMonoidalFun.ofNatTrans ((barGamma (0 + 1)).map (AddCommMonCat.ofHom 0))) (𝟭 _) := by
  rw [isHomotopyFunctor_ofNatTrans_iff (isSymmetricMonoidal_barGamma ℕ)]
  rintro ⟨e⟩
  let x : ((deloop ℕ).obj (1 : ℕ)).Obj := fun _ => 0
  have h := fun a => e.hom.naturality (barLabel x a)
  have h₀ := (map_barLabel (0 : ℕ →+ ℕ) x 0).trans (map_barLabel (0 : ℕ →+ ℕ) x 1).symm
  exact zero_ne_one (barLabel_injective x ((cancel_epi (e.app (hoCat.mk x)).hom).1
    ((h 0).symm.trans ((congrArg (· ≫ e.hom.app _) h₀).trans (h 1)))))

/-- A morphism from bordisms cut along one direction to looped bordisms, followed by the looping of
a field theory, induces the composite functor, an ordinary field theory. -/
theorem isHomotopyFunctor_fieldTheory {k : ℕ} {P : HigherBord.BordGamma (1 + k) (0 + 1)}
    {B : HigherBord.BordGamma (1 + k) (1 + k)} {b : (B.obj.obj (0 : ℕ)).Obj}
    (hB : IsSymmetricMonoidal B.obj) {Φ : SymmMonoidalFunctor P.obj (loopGamma k B.obj b)}
    {G : hoCat (P.obj.obj (1 : ℕ)) ⥤ hoCat ((loopGamma k B.obj b).obj (1 : ℕ))}
    (hG : IsHomotopyFunctor Φ G) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + k)}
    (hC : IsSymmetricMonoidal C) (Z : B.obj ⟶ C) :
    IsHomotopyFunctor (symmMonoidalFun.postcompObj (loopGammaMap k Z rfl) Φ)
      (G ⋙ hoCat.map ((loopGammaMap k Z rfl).app (1 : ℕ))) :=
  (isHomotopyFunctor_comp (P := P.obj) (hB.loopGamma (k := k) _) hG).2 (hC.loopGamma (k := k) _) _

/-- Isomorphic objects of the homotopy category of a Segal space are equivalent. -/
theorem isEquivalentObj_of_iso {X : NUpleSimplicialSpace.{0} 1} (hX : IsSegalSpace X.zeroSlice)
    {x y : X.Obj} (i : hoCat.mk x ≅ hoCat.mk y) : IsEquivalentObj X x y := by
  have comp : ∀ {p q : X.Obj} (a : (X.homSpace p q).Obj) (b : (X.homSpace q p).Obj),
      hoCat.homMk a ≫ hoCat.homMk b = 𝟙 (hoCat.mk p) →
        IsComposite X.zeroSlice (x := X.objZero p) (y := X.objZero q) (z := X.objZero p)
          (SSet.π₀.mk a) (SSet.π₀.mk b)
          (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero p))) := by
    intro p q a b hab
    obtain ⟨c, hc, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice hX
      (x := X.objZero p) (y := X.objZero q) (z := X.objZero p) (SSet.π₀.mk a) (SSet.π₀.mk b)
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    have e := (hoCat.π₀_mk_eq_of_homMk_eq hX
      ((HoCatSanity.hoCat.homMk_comp_of_isComposite X a b c hc).symm.trans
        (hab.trans (hoCat.homMk_idHom p).symm))).trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint p))
    exact e ▸ hc
  obtain ⟨a, ha⟩ := HoCatSanity.hoCat.exists_eq_homMk_of_isSegalSpace X hX i.hom
  obtain ⟨b, hb⟩ := HoCatSanity.hoCat.exists_eq_homMk_of_isSegalSpace X hX i.inv
  refine (isEquivalentObj_iff_exists_isComposite_zeroSlice X (fun p q f g =>
    ⟨fun h => hoCat.π₀_mk_eq_of_homMk_eq hX (hoCat.homMk_congr h), fun h => Quot.sound h⟩) x y).2
    ⟨SSet.π₀.mk a, SSet.π₀.mk b, comp a b (by rw [← ha, ← hb, i.hom_inv_id]),
      comp b a (by rw [← ha, ← hb, i.inv_hom_id])⟩

/-- A map of `Γ`-objects is a Dwyer–Kan equivalence exactly when the functor that it induces is
essentially surjective and its maps of spaces of arrows are equivalences. That functor is then an
equivalence of categories. -/
theorem isDwyerKanEquivalence_iff (hA : IsSymmetricMonoidal A) (hT : IsSymmetricMonoidal T)
    (f : A ⟶ T) {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}
    (hG : IsHomotopyFunctor (symmMonoidalFun.ofNatTrans f) G) :
    (IsDwyerKanEquivalence (f.app (1 : ℕ)) ↔ G.EssSurj ∧
      ∀ x y, IsDwyerKanEquivalence (homSpaceMap (f.app (1 : ℕ)) x y)) ∧
    (IsDwyerKanEquivalence (f.app (1 : ℕ)) → G.IsEquivalence) := by
  obtain ⟨e⟩ := (isHomotopyFunctor_ofNatTrans_iff hT f G).1 hG
  have hS : ∀ {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}, IsSymmetricMonoidal B →
      IsSegalSpace (B.obj (1 : ℕ)).zeroSlice := fun hB => by
    rw [← slice_first_eq_zeroSlice]
    exact (hB.1 (1 : ℕ)).1 0 _
  have key (h : IsDwyerKanEquivalence (f.app (1 : ℕ))) : G.IsEquivalence :=
    have := HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence (hS hA) (hS hT) _ h
    Functor.isEquivalence_of_iso e
  refine ⟨⟨fun h => ⟨(key h).essSurj, h.2⟩, fun h => ⟨fun y => ?_, h.2⟩⟩, key⟩
  have := h.1
  obtain ⟨x, hx⟩ := hoCat.mk_bijective.2 (G.objPreimage (hoCat.mk y))
  exact ⟨x, isEquivalentObj_of_iso (hS hT)
    (e.app (hoCat.mk x) ≪≫ eqToIso (congrArg G.obj hx) ≪≫ G.objObjPreimageIso (hoCat.mk y))⟩

end HomotopyFunctorSanity

end FurtherTheory
