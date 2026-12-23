import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Isolated
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.BiproductAdjunction

/-!
# The exceptional inverse image along a trivial finite covering

Let `X` be the disjoint union of the images of finitely many open and closed sections of
`f : X ⟶ Y`. Then the direct image along `f` is left adjoint to the inverse image, and the
exceptional inverse image along `f` is the inverse image. In particular this holds for the map from
a finite discrete space to the point.

## Main results

* `ComplementaryLemmas.sheetsAdjunction`
* `ComplementaryLemmas.exceptionalInverseImageOfSheets`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

/-- An additive functor that kills all summands but one turns the projection to this summand into an
isomorphism. -/
theorem isIso_map_biproduct_π {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasFiniteBiproducts C] (T : C ⥤ D) [T.Additive] {J : Type} [Finite J]
    (F : J → C) (j : J) (h : ∀ k ≠ j, IsZero (T.obj (F k))) : IsIso (T.map (biproduct.π F j)) := by
  have := Fintype.ofFinite J
  classical
  refine ⟨T.map (biproduct.ι F j), ?_, ?_⟩
  · have e := congrArg T.map (biproduct.total (f := F))
    rw [T.map_sum, T.map_id, Finset.sum_eq_single j (fun k _ hk ↦ by
      rw [T.map_comp, (h k hk).eq_zero_of_tgt (T.map (biproduct.π F k)), zero_comp])
      fun hj ↦ (hj (Finset.mem_univ j)).elim] at e
    rw [← T.map_comp]
    exact e
  · rw [← T.map_comp, biproduct.ι_π_self, T.map_id]

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} {f : X ⟶ Y}

/-- The unit of inverse and direct image along an embedding is an isomorphism on the stalks of the
subspace. -/
theorem isIso_stalk_unit {i : Y ⟶ X} (hi : IsInducing i) (F : X.Sheaf (ModuleCat.{u} R)) (y : Y) :
    IsIso ((moduleStalk R (i y)).map
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) i).unit.app F)) := by
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} R) i
  have := isIso_inducingCounit (R := R) hi
  have h : IsIso ((pullback (ModuleCat.{u} R) i).map (adj.unit.app F)) :=
    have e := adj.left_triangle_components F
    have : IsIso ((pullback (ModuleCat.{u} R) i).map (adj.unit.app F) ≫
        adj.counit.app ((pullback (ModuleCat.{u} R) i).obj F)) := e ▸ IsIso.id _
    IsIso.of_isIso_comp_right _ (adj.counit.app _)
  exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) i y) _).1
    (inferInstanceAs (IsIso ((moduleStalk R y).map _)))

attribute [local instance] Abelian.hasFiniteBiproducts

variable {J : Type} [Finite J] {i : J → (Y ⟶ X)}

variable (R i) in
/-- The map from a sheaf to the sum of its restrictions to finitely many pieces. -/
def sheetsMap : 𝟭 (X.Sheaf (ModuleCat.{u} R)) ⟶
    biproductFunctor fun j ↦
      pullback (ModuleCat.{u} R) (i j) ⋙ pushforward (ModuleCat.{u} R) (i j) where
  app F := biproduct.lift fun j ↦
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) (i j)).unit.app F
  naturality F G g := biproduct.hom_ext _ _ fun j ↦ by
    simp [biproductFunctor]

variable (hi : ∀ j, IsClosedEmbedding (i j)) (hd : ∀ x, ∃! j, x ∈ Set.range (i j))

include hi hd in
/-- A sheaf is the sum of its restrictions to the pieces of a finite decomposition into closed
subspaces. -/
theorem isIso_sheetsMap : IsIso (sheetsMap R i) := by
  have (F : X.Sheaf (ModuleCat.{u} R)) : IsIso ((sheetsMap R i).app F) := by
    refine isIso_of_moduleStalk _ fun x ↦ ?_
    obtain ⟨j, ⟨y, rfl⟩, hj⟩ := hd x
    let G (j : J) : X.Sheaf (ModuleCat.{u} R) :=
      (pushforward (ModuleCat.{u} R) (i j)).obj ((pullback (ModuleCat.{u} R) (i j)).obj F)
    have h₁ : IsIso ((moduleStalk R (i j y)).map (biproduct.π G j)) :=
      isIso_map_biproduct_π _ G j fun k hk ↦
        isZero_pushforward_stalk (hi k) (fun h ↦ hk (hj k h)) _
    have h₂ := isIso_stalk_unit (hi j).isInducing F y
    let a : F ⟶ ⨁ G := biproduct.lift fun j ↦
      (pullbackPushforwardAdjunction (ModuleCat.{u} R) (i j)).unit.app F
    have e : a ≫ biproduct.π G j =
        (pullbackPushforwardAdjunction (ModuleCat.{u} R) (i j)).unit.app F := biproduct.lift_π _ j
    rw [← e, Functor.map_comp] at h₂
    exact (IsIso.of_isIso_comp_right ((moduleStalk R (i j y)).map a)
      ((moduleStalk R (i j y)).map (biproduct.π G j)) :)
  exact NatIso.isIso_of_isIso_app _

variable (h : ∀ j, i j ≫ f = 𝟙 Y)

variable (R) in
/-- The direct images along a section and along the map compose to the identity. -/
def pushforwardSectionIso {i : Y ⟶ X} (h : i ≫ f = 𝟙 Y) :
    pushforward (ModuleCat.{u} R) i ⋙ pushforward (ModuleCat.{u} R) f ≅ 𝟭 _ :=
  (eqToIso (congrArg (pushforward (ModuleCat.{u} R)) h) : pushforward (ModuleCat.{u} R) (i ≫ f) ≅ _)

variable (R) in
/-- The inverse images along the map and along a section compose to the identity. -/
def pullbackSectionIso {i : Y ⟶ X} (h : i ≫ f = 𝟙 Y) :
    pullback (ModuleCat.{u} R) f ⋙ pullback (ModuleCat.{u} R) i ≅ 𝟭 _ :=
  ((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).comp
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) i)).leftAdjointUniq
      (Adjunction.id.ofNatIsoRight (pushforwardSectionIso R h).symm)

/-- The direct image is the sum of the restrictions to the sheets. -/
def pushforwardSheetsIso : pushforward (ModuleCat.{u} R) f ≅
    biproductFunctor fun j ↦ pullback (ModuleCat.{u} R) (i j) :=
  have := isIso_sheetsMap (R := R) hi hd
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (asIso (sheetsMap R i)) _ ≪≫
    biproductFunctorCompIso _ _ ≪≫ biproductFunctorIso fun j ↦ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (pushforwardSectionIso R (h j)) ≪≫ Functor.rightUnitor _

/-- The inverse image is the sum of the direct images along the sheets. -/
def pullbackSheetsIso : pullback (ModuleCat.{u} R) f ≅
    biproductFunctor fun j ↦ pushforward (ModuleCat.{u} R) (i j) :=
  have := isIso_sheetsMap (R := R) hi hd
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (asIso (sheetsMap R i)) ≪≫
    biproductFunctorIso (L := fun j ↦ pullback (ModuleCat.{u} R) f ⋙
      pullback (ModuleCat.{u} R) (i j) ⋙ pushforward (ModuleCat.{u} R) (i j))
        fun j ↦ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (pullbackSectionIso R (h j)) _ ≪≫ Functor.leftUnitor _

/-- Along a trivial finite covering the direct image is left adjoint to the inverse image. -/
def sheetsAdjunction : pushforward (ModuleCat.{u} R) f ⊣ pullback (ModuleCat.{u} R) f :=
  ((biproductAdjunction fun j ↦ pullbackPushforwardAdjunction (ModuleCat.{u} R) (i j)).ofNatIsoLeft
    (pushforwardSheetsIso hi hd h).symm).ofNatIsoRight (pullbackSheetsIso hi hd h).symm

include hi hd h in
/-- Along a trivial finite covering the preimages of compact subsets are compact. -/
theorem isCompact_preimage_of_sheets (K : Set Y) (hK : IsCompact K) : IsCompact (f ⁻¹' K) := by
  have : f ⁻¹' K = ⋃ j, i j '' K := by
    ext x
    obtain ⟨j, ⟨y, rfl⟩, -⟩ := hd x
    have e (j : J) (y : Y) : f (i j y) = y := congrArg (fun g ↦ g y) (h j)
    rw [Set.mem_preimage, e, Set.mem_iUnion]
    refine ⟨fun hy ↦ ⟨j, y, hy, rfl⟩, ?_⟩
    rintro ⟨k, z, hz, hzy⟩
    rwa [← e j y, ← hzy, e]
  rw [this]
  exact isCompact_iUnion fun j ↦ hK.image (hi j).continuous

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- Along a trivial finite covering the exceptional inverse image is the inverse image. -/
def exceptionalInverseImageOfSheets : ExceptionalInverseImage R f :=
  let e := properPushforwardIsoPushforward (R := R) (isCompact_preimage_of_sheets hi hd h)
  have := preservesFiniteLimits_of_natIso e.symm
  exceptionalInverseImageOfExact ((sheetsAdjunction hi hd h).ofNatIsoLeft e.symm)

end ComplementaryLemmas
