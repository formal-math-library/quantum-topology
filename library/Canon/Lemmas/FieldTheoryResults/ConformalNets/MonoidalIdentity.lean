/-
The horizontal identity is a braided monoidal functor.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalDefects

/-!
# The horizontal identity is a braided monoidal functor

The identity defect of a tensor product of two finite nets is a tensor product of their identity
defects, so the comparison with the chosen tensor product is the isomorphism of defects that acts
on each factor as the identity. It lies over identities of nets, is natural and respects the
constraints.

## Main definitions

* `FieldTheoryResults.ConformalNets.identityBraided`: the structure on `identityFunctor`.

## Main results

* `FieldTheoryResults.ConformalNets.src_identityComparison`,
  `FieldTheoryResults.ConformalNets.tgt_identityComparison`: the comparisons lie over identities.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Algebras

variable {M N O T U V W P P' S S' R R' : VonNeumannAlgCat.{0}}
  {ι₁ : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
  {ι : NormalStarAlgHom U.alg (spatialTensor M.alg N.alg)}
  {κ₁ : NormalStarAlgHom V.alg (spatialTensor N.alg O.alg)}
  {κ : NormalStarAlgHom W.alg (spatialTensor N.alg O.alg)}
  {π₁ : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
  {π₂ : NormalStarAlgHom S.alg (spatialTensor U.alg O.alg)}
  {π : NormalStarAlgHom R.alg (spatialTensor U.alg O.alg)}
  {π₁' : NormalStarAlgHom P'.alg (spatialTensor M.alg V.alg)}
  {π₂' : NormalStarAlgHom S'.alg (spatialTensor M.alg W.alg)}
  {π' : NormalStarAlgHom R'.alg (spatialTensor M.alg W.alg)}

/-- Reassociations commute with changes of identification made first on a pair of factors and
then on the pair and the third. -/
theorem IsTensorMap.reassociation_natural {l : NormalStarAlgHom T.alg U.alg}
    {n : NormalStarAlgHom V.alg W.alg} {m₁ : NormalStarAlgHom P.alg S.alg}
    {m₂ : NormalStarAlgHom S.alg R.alg} {k₁ : NormalStarAlgHom P'.alg S'.alg}
    {k₂ : NormalStarAlgHom S'.alg R'.alg}
    (hl : IsTensorMap ι₁ ι (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) l)
    (hn : IsTensorMap κ₁ κ (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) n)
    (hm₁ : IsTensorMap π₁ π₂ l (NormalStarAlgHom.id _) m₁)
    (hm₂ : IsTensorMap π₂ π (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) m₂)
    (hk₁ : IsTensorMap π₁' π₂' (NormalStarAlgHom.id _) n k₁)
    (hk₂ : IsTensorMap π₂' π' (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) k₂)
    (hι₁ : Function.Bijective ι₁.toStarAlgHom) (hπ₁ : Function.Bijective π₁.toStarAlgHom)
    (hκ₁ : Function.Bijective κ₁.toStarAlgHom) (hπ' : Function.Bijective π'.toStarAlgHom)
    {Φ : NormalStarAlgHom R.alg R'.alg} {Φ₁ : NormalStarAlgHom P.alg P'.alg}
    (hΦ : IsReassociationMap ι π κ π' Φ) (hΦ₁ : IsReassociationMap ι₁ π₁ κ₁ π₁' Φ₁)
    (z : P.Elements) : Φ (m₂ (m₁ z)) = k₂ (k₁ (Φ₁ z)) :=
  hΦ.natural hι₁ hπ₁ hκ₁ hπ' (μ := _root_.id) (ν := _root_.id) (ω := _root_.id)
    (l := fun x => l x) (n := fun x => n x) (IsOrientedHom.of_hom (M := P) (N := R) (m₂.comp m₁))
    (IsOrientedHom.of_hom (M := P') (N := R') (k₂.comp k₁))
    ⟨fun z x h => hl.1 z x h, fun z y h => hl.2 z y h⟩
    ⟨fun z x h => hn.1 z x h, fun z y h => hn.2 z y h⟩
    ⟨fun z x h => hm₂.1 _ _ (hm₁.1 z x h), fun z y h => hm₂.2 _ _ (hm₁.2 z y h)⟩
    ⟨fun z x h => hk₂.1 _ _ (hk₁.1 z x h), fun z y h => hk₂.2 _ _ (hk₁.2 z y h)⟩ hΦ₁ z

end Algebras

variable {a a' b b' : FiniteNet}

/-- The identity defect of a tensor product of nets is a tensor product of their identity
defects. -/
theorem exists_identityTensorProduct (a b : FiniteNet) :
    ∃ φ : BicolouredNet.TensorProduct (a.tensorProduct b) (a.tensorProduct b)
        (Defect.identity a).net (Defect.identity b).net (Defect.identity (a.tensor b)).net,
      ∀ I, φ.iso I = (a.tensorProduct b).iso I.oriented :=
  ⟨{ iso := fun I => (a.tensorProduct b).iso I.oriented
     bijective := fun I => (a.tensorProduct b).bijective I.oriented
     map_left := fun f => (a.tensorProduct b).map_left f.oriented
     map_right := fun f => (a.tensorProduct b).map_right f.oriented
     white_left := fun {_ I} g => (a.tensorProduct b).map_left (I.toOriented.comp g.toEmb)
     white_right := fun {_ I} g => (a.tensorProduct b).map_right (I.toOriented.comp g.toEmb)
     black_left := fun {_ I} g => (a.tensorProduct b).map_left (I.toOriented.comp g.toEmb)
     black_right := fun {_ I} g => (a.tensorProduct b).map_right (I.toOriented.comp g.toEmb) },
    fun _ => rfl⟩

/-- The chosen product of two identity defects maps to the identity defect of the product, over
identities, acting on each factor as the identity. -/
theorem exists_identityComparison (a b : FiniteNet) :
    ∃ c : DefectObj.tensor (identityFunctor.obj a) (identityFunctor.obj b) ⟶
        identityFunctor.obj (a.tensor b),
      c.src = NetIso.id _ ∧ c.tgt = NetIso.id _ ∧
      ∀ I, IsTensorMap ((DefectObj.tensorProduct (identityFunctor.obj a)
          (identityFunctor.obj b)).iso I)
        ((a.tensorProduct b).iso I.oriented) (NormalStarAlgHom.id _) (NormalStarAlgHom.id _)
        (c.iso.hom I) := by
  obtain ⟨φ, hφ⟩ := exists_identityTensorProduct a b
  obtain ⟨η, hη, -⟩ := existsUnique_defectIso_tensor
    (α := NetIso.id a.net) (α' := NetIso.id b.net) (γ := NetIso.id (a.tensor b).net)
    (β := NetIso.id a.net) (β' := NetIso.id b.net) (δ := NetIso.id (a.tensor b).net)
    (DefectObj.tensorProduct (identityFunctor.obj a) (identityFunctor.obj b)) φ
    (fun I => .id ((a.tensorProduct b).bijective I)) (fun I => .id ((a.tensorProduct b).bijective I))
    (DefectIsoOver.id _) (DefectIsoOver.id _)
  refine ⟨⟨NetIso.id _, NetIso.id _, η⟩, rfl, rfl, fun I => ?_⟩
  have h := hη I
  rw [hφ I] at h
  exact h

/-- The comparison of the horizontal identity with tensor products. -/
def identityComparison (a b : FiniteNet) :
    DefectObj.tensor (identityFunctor.obj a) (identityFunctor.obj b) ⟶
      identityFunctor.obj (a.tensor b) :=
  (exists_identityComparison a b).choose

/-- It lies over the identity of the white net. -/
theorem src_identityComparison (a b : FiniteNet) :
    (identityComparison a b).src = NetIso.id _ :=
  (exists_identityComparison a b).choose_spec.1

/-- It lies over the identity of the black net. -/
theorem tgt_identityComparison (a b : FiniteNet) :
    (identityComparison a b).tgt = NetIso.id _ :=
  (exists_identityComparison a b).choose_spec.2.1

/-- It acts on each factor as the identity. -/
theorem isTensorMap_identityComparison (a b : FiniteNet) (I : BiInterval) :
    IsTensorMap ((DefectObj.tensorProduct (identityFunctor.obj a) (identityFunctor.obj b)).iso I)
      ((a.tensorProduct b).iso I.oriented) (NormalStarAlgHom.id _) (NormalStarAlgHom.id _)
      ((identityComparison a b).iso.hom I) :=
  (exists_identityComparison a b).choose_spec.2.2 I

/-- The comparison is natural. -/
theorem identityComparison_natural (f : a ⟶ a') (g : b ⟶ b') :
    DefectObj.tensorMap (identityFunctor.map f) (identityFunctor.map g) ≫ identityComparison a' b' =
      identityComparison a b ≫ identityFunctor.map (FiniteNet.tensorMap f g) := by
  refine DefectHom.ext ?_ ?_ fun I z => ?_
  · show (FiniteNet.tensorMap f g) ≫ (identityComparison a' b').src =
      (identityComparison a b).src ≫ (FiniteNet.tensorMap f g)
    rw [src_identityComparison, src_identityComparison]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · show (FiniteNet.tensorMap f g) ≫ (identityComparison a' b').tgt =
      (identityComparison a b).tgt ≫ (FiniteNet.tensorMap f g)
    rw [tgt_identityComparison, tgt_identityComparison]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact congr_elements z
      (((DefectObj.isTensorMap_tensorMap (identityFunctor.map f) (identityFunctor.map g) I).comp
        (isTensorMap_identityComparison a' b' I)).hom_eq
        ((DefectObj.tensorProduct (identityFunctor.obj a) (identityFunctor.obj b)).bijective I)
        ((a'.tensorProduct b').bijective I.oriented)
        ((isTensorMap_identityComparison a b I).comp
          (FiniteNet.isTensorMap_tensorMap f g I.oriented)))

/-- The comparison respects the exchange. -/
theorem identityComparison_exchange (a b : FiniteNet) :
    identityComparison a b ≫ identityFunctor.map (FiniteNet.exchange a b) =
      DefectObj.exchange (identityFunctor.obj a) (identityFunctor.obj b) ≫
        identityComparison b a := by
  refine DefectHom.ext ?_ ?_ fun I z => ?_
  · show (identityComparison a b).src ≫ FiniteNet.exchange a b =
      FiniteNet.exchange a b ≫ (identityComparison b a).src
    rw [src_identityComparison, src_identityComparison]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · show (identityComparison a b).tgt ≫ FiniteNet.exchange a b =
      FiniteNet.exchange a b ≫ (identityComparison b a).tgt
    rw [tgt_identityComparison, tgt_identityComparison]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact IsExchangeMap.natural
      ((DefectObj.tensorProduct (identityFunctor.obj a) (identityFunctor.obj b)).bijective I)
      ((b.tensorProduct a).bijective I.oriented)
      (IsOrientedHom.of_hom (M := (DefectObj.tensor (identityFunctor.obj a)
          (identityFunctor.obj b)).defect.net.alg I)
        (N := (a.tensor b).net.alg I.oriented) ((identityComparison a b).iso.hom I))
      (IsOrientedHom.of_hom (M := (DefectObj.tensor (identityFunctor.obj b)
          (identityFunctor.obj a)).defect.net.alg I)
        (N := (b.tensor a).net.alg I.oriented) ((identityComparison b a).iso.hom I))
      (isTensorMap_identityComparison a b I).on_factors
      (isTensorMap_identityComparison b a I).on_factors
      (FiniteNet.isExchangeMap_exchange a b I.oriented)
      (DefectObj.isExchangeMap_exchange (identityFunctor.obj a) (identityFunctor.obj b) I) z

/-- The comparison respects the reassociation. -/
theorem identityComparison_reassociation (a b c : FiniteNet) :
    DefectObj.tensorMap (identityComparison a b) (𝟙 (identityFunctor.obj c)) ≫
        identityComparison (a.tensor b) c ≫
          identityFunctor.map (FiniteNet.reassociation a b c) =
      DefectObj.reassociation (identityFunctor.obj a) (identityFunctor.obj b)
          (identityFunctor.obj c) ≫
        DefectObj.tensorMap (𝟙 (identityFunctor.obj a)) (identityComparison b c) ≫
          identityComparison a (b.tensor c) := by
  refine DefectHom.ext ?_ ?_ fun I z => ?_
  · show FiniteNet.tensorMap (identityComparison a b).src (𝟙 c) ≫
        (identityComparison (a.tensor b) c).src ≫ FiniteNet.reassociation a b c =
      FiniteNet.reassociation a b c ≫ FiniteNet.tensorMap (𝟙 a) (identityComparison b c).src ≫
        (identityComparison a (b.tensor c)).src
    rw [src_identityComparison, src_identityComparison, src_identityComparison,
      src_identityComparison]
    erw [FiniteNet.tensorMap_id, FiniteNet.tensorMap_id, Category.id_comp, Category.id_comp]
  · show FiniteNet.tensorMap (identityComparison a b).tgt (𝟙 c) ≫
        (identityComparison (a.tensor b) c).tgt ≫ FiniteNet.reassociation a b c =
      FiniteNet.reassociation a b c ≫ FiniteNet.tensorMap (𝟙 a) (identityComparison b c).tgt ≫
        (identityComparison a (b.tensor c)).tgt
    rw [tgt_identityComparison, tgt_identityComparison, tgt_identityComparison,
      tgt_identityComparison]
    erw [FiniteNet.tensorMap_id, FiniteNet.tensorMap_id, Category.id_comp, Category.id_comp]
  · exact (isTensorMap_identityComparison a b I).reassociation_natural
      (isTensorMap_identityComparison b c I)
      (DefectObj.isTensorMap_tensorMap (identityComparison a b) (𝟙 (identityFunctor.obj c)) I)
      (isTensorMap_identityComparison (a.tensor b) c I)
      (DefectObj.isTensorMap_tensorMap (𝟙 (identityFunctor.obj a)) (identityComparison b c) I)
      (isTensorMap_identityComparison a (b.tensor c) I)
      ((DefectObj.tensorProduct (identityFunctor.obj a) (identityFunctor.obj b)).bijective I)
      ((DefectObj.tensorProduct (DefectObj.tensor (identityFunctor.obj a) (identityFunctor.obj b))
        (identityFunctor.obj c)).bijective I)
      ((DefectObj.tensorProduct (identityFunctor.obj b) (identityFunctor.obj c)).bijective I)
      ((a.tensorProduct (b.tensor c)).bijective I.oriented)
      (FiniteNet.isReassociationMap_reassociation a b c I.oriented)
      (DefectObj.isReassociationMap_reassociation (identityFunctor.obj a) (identityFunctor.obj b)
        (identityFunctor.obj c) I) z

/-- The comparison respects the removal of the unit. -/
theorem identityComparison_removal (a : FiniteNet) :
    identityComparison a FiniteNet.trivial ≫ identityFunctor.map (FiniteNet.removal a) =
      DefectObj.removal (identityFunctor.obj a) := by
  refine DefectHom.ext ?_ ?_ fun I z => ?_
  · show (identityComparison a FiniteNet.trivial).src ≫ FiniteNet.removal a = FiniteNet.removal a
    rw [src_identityComparison]
    exact Category.id_comp _
  · show (identityComparison a FiniteNet.trivial).tgt ≫ FiniteNet.removal a = FiniteNet.removal a
    rw [tgt_identityComparison]
    exact Category.id_comp _
  · exact IsRightUnitMap.natural (isTensorMap_identityComparison a FiniteNet.trivial I).1
      (FiniteNet.isRightUnitMap_removal a I.oriented)
      (DefectObj.isRightUnitMap_removal (identityFunctor.obj a) I) z

attribute [local instance] FiniteNet.monoidalCategory FiniteNet.symmetricCategory
  DefectObj.monoidalCategory DefectObj.symmetricCategory

/-- **The horizontal identity is a braided monoidal functor.** -/
abbrev identityBraided : identityFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun a b => asIso (identityComparison a b)
      μIso_hom_natural_left := fun f b =>
        (congrArg (DefectObj.tensorMap (identityFunctor.map f) · ≫ _)
          (identityFunctor.map_id b).symm).trans (identityComparison_natural f (𝟙 b))
      μIso_hom_natural_right := fun a f =>
        (congrArg (DefectObj.tensorMap · (identityFunctor.map f) ≫ _)
          (identityFunctor.map_id a).symm).trans (identityComparison_natural (𝟙 a) f)
      associativity := identityComparison_reassociation
      left_unitality := fun a => by
        erw [id_whiskerRight, Category.id_comp, Functor.map_comp, ← Category.assoc,
          identityComparison_exchange, Category.assoc, identityComparison_removal]
        rfl
      right_unitality := fun a => by
        erw [whiskerLeft_id, Category.id_comp, identityComparison_removal]
        rfl }
  braided a b := identityComparison_exchange a b

end FieldTheoryResults.ConformalNets
