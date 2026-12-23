/-
Following evaluations by an equivalence is locally an equivalence.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.Pseudofunctor
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.Squares
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence

/-!
# Following evaluations by a local equivalence is a local equivalence

If `W : M → N` is an equivalence on each category of 1-morphisms, so is following evaluations by
`W`: modifications lift as their components do, and a transformation between restrictions of `W`
has, after an isomorphism, components and squares in the image of `W`, which form a transformation
between the evaluations.

## Main results

* `Canon.SymmetricMonoidalPresentation.Free.isEquivalence_mapFunctor_postPseudofunctor`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

noncomputable section

namespace Canon

open CategoryTheory Bicategory

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)
  [hF : ∀ a b : B, (F.mapFunctor a b).IsEquivalence]

/-- A local equivalence reflects naturality of squares. -/
theorem isNatural_of_mapPseudofunctor {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁}
    {p : f ⟶ f₁} {q : g ⟶ g₁}
    (h : BicatSquare.IsNatural (BicatSquare.mapPseudofunctor F s)
      (BicatSquare.mapPseudofunctor F t) (F.map₂ p) (F.map₂ q)) :
    BicatSquare.IsNatural s t p q := by
  simp only [BicatSquare.IsNatural, BicatSquare.mapPseudofunctor_hom] at h ⊢
  refine (F.mapFunctor _ _).map_injective ?_
  change F.map₂ _ = F.map₂ _
  rw [← cancel_epi (F.mapComp f v).inv, ← cancel_mono (F.mapComp u g₁).hom]
  simpa using h

/-- A local equivalence reflects squares commuting with 2-cells between their ends. -/
theorem commutes_of_mapPseudofunctor {a a' b b' : B} {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u₁ v₁ f g}
    {p : u ⟶ u₁} {q : v ⟶ v₁}
    (h : F.map f ◁ F.map₂ q ≫ (BicatSquare.mapPseudofunctor F t).hom =
      (BicatSquare.mapPseudofunctor F s).hom ≫ F.map₂ p ▷ F.map g) :
    f ◁ q ≫ t.hom = s.hom ≫ p ▷ g := by
  simp only [BicatSquare.mapPseudofunctor_hom] at h
  refine (F.mapFunctor _ _).map_injective ?_
  change F.map₂ _ = F.map₂ _
  rw [← cancel_epi (F.mapComp f v).inv, ← cancel_mono (F.mapComp u₁ g).hom]
  simpa using h

/-- The square with a given image. -/
def preimageSquare {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare (F.map u) (F.map v) (F.map f) (F.map g)) : BicatSquare u v f g :=
  preimageIso₂ F (F.mapComp f v ≪≫ s ≪≫ (F.mapComp u g).symm)

/-- The image of the square with a given image is that one. -/
theorem mapPseudofunctor_preimageSquare {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (s : BicatSquare (F.map u) (F.map v) (F.map f) (F.map g)) :
    BicatSquare.mapPseudofunctor F (preimageSquare F s) = s := by
  ext
  simp [preimageSquare]

end

namespace SymmetricMonoidalPresentation.Free

open CategoryTheory.Prod SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  Components SymmetricMonoidalTransformation

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type u₁} [Bicategory.{w₁, v₁} M]
  [SymmetricMonoidalBicategory M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [SymmetricMonoidalBicategory N] (W : SymmetricMonoidalHomomorphism M N)

/-- Transformations with equal components and cells have the squares that those determine from
their squares at the generators. -/
theorem square_eq_sentenceSquare {H K : SymmetricMonoidalHomomorphism P.Free N}
    (θ : SymmetricMonoidalTransformation H K)
    {D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData}
    (e : componentsOf θ = D)
    (τ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f))
    (hτ : ∀ {x y : Word P.Obj} (f : P.Hom x y), HEq (θ.square (ofHom f)) (τ f))
    {x y : Word P.Obj} (g : Sentence P.Hom x y) :
    HEq (θ.square (show Free.mk (P := P) x ⟶ Free.mk y from g)) (D.sentenceSquare τ g) := by
  subst e
  have : (fun {x y : Word P.Obj} (f : P.Hom x y) => θ.square (ofHom f)) = @τ :=
    funext fun x => funext fun y => funext fun f => eq_of_heq (hτ f)
  rw [← this]
  exact heq_of_eq (sentenceSquare_square θ g).symm

variable {I J : P.Model M} [hW : ∀ a b : M, (W.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- Following by `W` is full on modifications between transformations in normal form. -/
theorem exists_map₂_app_eq {φ φ' : ∀ x : P.Obj, I.obj x ⟶ J.obj x}
    {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
    {σ' : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ').SquareAt (ofHom f)}
    {h : (evalComponents φ).IsNaturalAtGenerators σ}
    {h' : (evalComponents φ').IsNaturalAtGenerators σ'}
    (μ : SymmetricMonoidalModification (postNormal W h) (postNormal W h')) :
    ∃ ν : SymmetricMonoidalModification ((evalComponents φ).transformation σ h)
      ((evalComponents φ').transformation σ' h'), ∀ a, W.map₂ (ν.app a) = μ.app a := by
  let c : ∀ x : P.Obj, φ x ⟶ φ' x := fun x =>
    preimage₂ W.toPseudofunctor (μ.app (⟨.of x⟩ : P.Free))
  have hc : IsStructureCompatible (postNormal W h) (postNormal W h')
      fun a => W.map₂ (wordTensor₂ c a.word) :=
    { tensor := fun a b =>
        W.tensorComparisonNat_natural (wordTensor₂ c a.word) (wordTensor₂ c b.word)
      unit := by
        erw [W.map₂_id]
        rw [postNormal_unitSquare, postNormal_unitSquare]
        exact BicatSquare.isNatural_refl _ }
  have e := eq_of_isStructureCompatible (isStructureCompatible_app μ) hc fun x =>
    (map₂_preimage₂ W.toPseudofunctor _).symm
  have hn : ∀ {x y : Word P.Obj} (f : P.Hom x y),
      BicatSquare.IsNatural (σ f) (σ' f) (wordTensor₂ c x) (wordTensor₂ c y) := fun {x y} f => by
    refine isNatural_of_mapPseudofunctor W.toPseudofunctor ?_
    have hμ : BicatSquare.IsNatural _ _ _ _ := (isNaturalAt_iff _).2 (μ.naturality (ofHom f))
    rw [postNormal_square, postNormal_square, e] at hμ
    exact hμ
  obtain ⟨ν, hν, -⟩ := existsUnique_evalModification h h' c hn
  refine ⟨ν, fun a => ?_⟩
  rw [modification_app_eq h h' ν, e]
  simp only [hν]
  rfl

omit [SymmetricMonoidalBicategory N] in
/-- A conjugation by invertible 2-cells is undone. -/
theorem cancel_conj {a b c : N} {u u' : a ⟶ b} {h : b ⟶ c} {v w : a ⟶ c} (p : u ≅ u')
    (s : u ≫ h ≅ v) (t : u' ≫ h ≅ w) :
    p.inv ▷ h ≫ s.hom ≫ (s.symm ≪≫ whiskerRightIso p h ≪≫ t).hom = t.hom := by
  simp

section

variable (Θ : SymmetricMonoidalTransformation (restrict I W) (restrict J W))

/-- The values at the generating objects of a transformation over the given one. -/
abbrev liftApp (x : P.Obj) : I.obj x ⟶ J.obj x :=
  (W.toPseudofunctor.mapFunctor (I.obj x) (J.obj x)).objPreimage (Θ.app (⟨.of x⟩ : P.Free))

/-- The components of a transformation are in the image of `W`, up to isomorphism. -/
def liftAppIso : ∀ w : Word P.Obj, Θ.app ⟨w⟩ ≅ W.map (wordTensor (liftApp W Θ) w)
  | .unit => (WeakInverse.ofEquivalence W.unitComparison).whiskerLeftPreimage
      (Θ.unitSquare.symm ≪≫ W.unitComparisonSquare)
  | .of x => ((W.toPseudofunctor.mapFunctor (I.obj x) (J.obj x)).objObjPreimageIso _).symm
  | .tensor a b => (WeakInverse.ofEquivalence
      (W.tensorComparison (I.evalObj a) (I.evalObj b))).whiskerLeftPreimage
        ((Θ.tensorCell ⟨a⟩ ⟨b⟩).symm ≪≫
          whiskerRightIso (tensorIso (liftAppIso a) (liftAppIso b))
            (W.tensorComparison (J.evalObj a) (J.evalObj b)).hom ≪≫
          W.tensorComparisonNat (wordTensor (liftApp W Θ) a) (wordTensor (liftApp W Θ) b))

/-- The transformation with components in the image of `W`. -/
abbrev liftCopy : SymmetricMonoidalTransformation (restrict I W) (restrict J W) :=
  Θ.copy (φ := fun a => W.map (wordTensor (liftApp W Θ) a.word)) fun a => liftAppIso W Θ a.word

/-- With components in the image, the cells `Π` are those of `W`. -/
theorem liftCopy_tensorCell (a b : P.Free) : (liftCopy W Θ).tensorCell a b =
    W.tensorComparisonNat (wordTensor (liftApp W Θ) a.word) (wordTensor (liftApp W Θ) b.word) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  ext
  change (tensorIso (liftAppIso W Θ a) (liftAppIso W Θ b)).inv ▷ _ ≫
    (Θ.tensorCell ⟨a⟩ ⟨b⟩).hom ≫ _ ◁ (liftAppIso W Θ (.tensor a b)).hom = _
  erw [WeakInverse.whiskerLeft_whiskerLeftPreimage]
  exact cancel_conj _ _ _

/-- With components in the image, the cell `M` is that of `W`. -/
theorem liftCopy_unitCell :
    (liftCopy W Θ).unitCell = W.unitComparisonSquare.symm ≪≫ λ_ _ := by
  ext
  change W.unitComparison.hom ◁ (liftAppIso W Θ .unit).inv ≫ Θ.unitCell.hom = _
  rw [← cancel_epi (W.unitComparison.hom ◁ (liftAppIso W Θ .unit).hom),
    whiskerLeft_hom_inv_assoc]
  erw [WeakInverse.whiskerLeft_whiskerLeftPreimage]
  simp [SymmetricMonoidalTransformationData.unitSquare]

/-- With components in the image, the cells are those of `W`. -/
theorem componentsOf_liftCopy : componentsOf (liftCopy W Θ) = postComponents W (liftApp W Θ) := by
  have ht : (liftCopy W Θ).tensorCell = fun (a : P.Free) (b : P.Free) =>
      W.tensorComparisonNat (wordTensor (liftApp W Θ) a.word) (wordTensor (liftApp W Θ) b.word) :=
    funext fun a => funext fun b => liftCopy_tensorCell W Θ a b
  simp only [componentsOf, postComponents]
  rw [ht, liftCopy_unitCell]
  rfl

/-- The squares of a transformation over the given one at the generating 1-morphisms. -/
abbrev liftSquares {x y : Word P.Obj} (f : P.Hom x y) :
    (evalComponents (liftApp W Θ)).SquareAt (ofHom f) :=
  preimageSquare W.toPseudofunctor ((liftCopy W Θ).square (ofHom f))

/-- The squares at all sentences are images. -/
theorem liftCopy_square {a b : P.Free} (g : a ⟶ b) :
    (liftCopy W Θ).square g = postSquare W (fun f => liftSquares W Θ f) g := by
  refine eq_of_heq ((square_eq_sentenceSquare (liftCopy W Θ) (componentsOf_liftCopy W Θ)
    (fun f => BicatSquare.mapPseudofunctor W.toPseudofunctor (liftSquares W Θ f))
    (fun f => heq_of_eq (mapPseudofunctor_preimageSquare W.toPseudofunctor _).symm) g).trans
      (heq_of_eq ?_))
  exact sentenceSquare_postComponents W (fun f => liftSquares W Θ f) g

/-- The squares commute with the generating 2-morphisms. -/
theorem isNaturalAtGenerators_liftSquares :
    (evalComponents (liftApp W Θ)).IsNaturalAtGenerators fun f => liftSquares W Θ f := by
  intro a b f g η
  refine commutes_of_mapPseudofunctor W.toPseudofunctor ?_
  have e := (SymmetricMonoidalTransformation.map₂_pair (liftCopy W Θ) (ofHom₂ η)).commutes
  change _ ◁ _ ≫ ((liftCopy W Θ).square g).hom = ((liftCopy W Θ).square f).hom ≫ _ at e
  rw [liftCopy_square, liftCopy_square] at e
  exact e

/-- A transformation between restrictions is isomorphic to one followed by `W`. -/
theorem exists_postTransformation_iso :
    ∃ θ : SymmetricMonoidalTransformation (evalHomomorphism I) (evalHomomorphism J),
      Nonempty (postTransformation θ W ≅ Θ) := by
  have h : (evalComponents (liftApp W Θ)).IsNaturalAtGenerators fun f => liftSquares W Θ f :=
    isNaturalAtGenerators_liftSquares W Θ
  let T := (evalComponents (liftApp W Θ)).transformation (fun f => liftSquares W Θ f) h
  have hm : IsStructureCompatible (postNormal W h) (liftCopy W Θ) fun _ => 𝟙 _ :=
    { tensor := fun a b => by
        rw [liftCopy_tensorCell]
        exact (congrArg (fun t => BicatSquare.IsNatural _ _ t _) (tensor.map₂_id _)).mpr
          (BicatSquare.isNatural_refl _)
      unit := by
        have eu : (liftCopy W Θ).unitSquare = W.unitComparisonSquare := by
          rw [SymmetricMonoidalTransformationData.unitSquare, liftCopy_unitCell]
          exact postComponents_unitSquare (φ := liftApp W Θ) W
        rw [eu, postNormal_unitSquare]
        exact BicatSquare.isNatural_refl _ }
  let μ : postNormal W h ⟶ liftCopy W Θ := modificationOfFamily hm fun {x y} f => by
    change BicatSquare.IsNatural _ _ _ _
    rw [postNormal_square, liftCopy_square]
    exact BicatSquare.isNatural_refl _
  have : IsIso μ := isIso_of_generators μ fun _ => IsIso.id _
  let ν : postNormal W (isNaturalAtGenerators_normalSquares T) ⟶ postNormal W h :=
    postNormalModification W (normalIso T).inv
  have : IsIso ν := isIso_of_generators ν fun x =>
    (W.toPseudofunctor.map₂Iso (normalIsoApp T ⟨.of x⟩).symm).isIso_hom
  exact ⟨T, ⟨(postIso T W).symm ≪≫ asIso ν ≪≫ asIso μ ≪≫ (copyIso Θ _).symm⟩⟩

end

variable (P) in
/-- Following evaluations by a local equivalence is a local equivalence. -/
theorem isEquivalence_mapFunctor_postPseudofunctor (X Y : Models P M) :
    ((postPseudofunctor P W).mapFunctor X Y).IsEquivalence where
  faithful := ⟨fun {f g m n} e => InducedBicategory.hom₂_ext
    (SymmetricMonoidalModification.ext (funext fun a => (W.mapFunctor _ _).map_injective
      ((postModification_app W m.hom a).symm.trans ((congrArg
        (fun μ : SymmetricMonoidalModification _ _ => μ.app a) e).trans
          (postModification_app W n.hom a)))))⟩
  full := ⟨fun {f g} μ => by
    obtain ⟨ν, hν⟩ := exists_map₂_app_eq W ((postIso f.hom W).hom ≫ μ ≫ (postIso g.hom W).inv)
    refine ⟨InducedBicategory.mkHom₂ ((normalIso f.hom).hom ≫ ν ≫ (normalIso g.hom).inv),
      SymmetricMonoidalModification.ext (funext fun a => ?_)⟩
    refine (postModification_app W _ a).trans ?_
    change W.map₂ ((normalIso f.hom).hom.app a ≫ ν.app a ≫ (normalIso g.hom).inv.app a) = _
    rw [W.map₂_comp, W.map₂_comp, hν]
    change W.map₂ (normalIsoApp f.hom a).hom ≫ (W.map₂ (normalIsoApp f.hom a).inv ≫ μ.app a ≫
      W.map₂ (normalIsoApp g.hom a).hom) ≫ W.map₂ (normalIsoApp g.hom a).inv = _
    simp only [map₂_hom_inv_assoc, Category.assoc]
    erw [Category.assoc, ← W.map₂_comp, (normalIsoApp g.hom a).hom_inv_id, W.map₂_id,
      Category.comp_id]⟩
  essSurj := ⟨fun Θ => by
    obtain ⟨θ, ⟨i⟩⟩ := exists_postTransformation_iso W Θ
    exact ⟨InducedBicategory.mkHom θ, ⟨i⟩⟩⟩

end SymmetricMonoidalPresentation.Free

end Canon
