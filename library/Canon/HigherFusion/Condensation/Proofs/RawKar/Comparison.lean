import Canon.HigherFusion.Condensation.Proofs.Existence.Monad
import Canon.HigherFusion.Condensation.Proofs.Interface
import Canon.HigherFusion.Condensation.Proofs.RawKar.Chains
import Canon.HigherFusion.Condensation.Proofs.RawKar.CompletionUnique
import Canon.HigherFusion.Condensation.Proofs.RawKar.Gluing

/-!
# Monads and bimodules in a completion

Let `f : C ⟶ K` be fully faithful, let every object of `K` be a condensate of one of the image
and let `K` be condensation complete.  A string of bimodules in `C` is then a chain in `K` with
objects `X_j` in the image, and such a chain is a cell of `K` with condensations at its vertices.
So the monads and bimodules of `C` complete to `K`, their identities to `f`.

## Main results

* `HigherFusion.Condensation.isNFoldSegal_monadsAndBimodules`
* `HigherFusion.Condensation.exists_iso_completion`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {C K : NUpleSimplicialSpace.{u} (n + 1)} (f : C ⟶ K)

/-- The components of the images of objects. -/
abbrev imageComponents : Set (SSet.π₀ (K.obj (op (zeroIndex (n + 1))))) :=
  {c | ∃ a : C.Obj, SSet.π₀.mk (objMap f a) = c}

/-- The objects of composites with `f` lie in its image. -/
theorem π₀_vertexObjects_postcomp_mem {A : (Fin (n + 1) → SimplexCategory) ⥤
    NUpleSimplicialSpace.{u} (n + 1)} (α : vertexPoints.{u} n ⟶ A)
    {J : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (φ : ((mapsFrom A C).obj J) _⦋0⦌)
    (v : Fin ((J.unop 0).len + 1)) :
    SSet.π₀.mk ((((vertexObjects α K).app J).app (op ⦋0⦌)
      (((mapsFromPostcomp A f).app J).app (op ⦋0⦌) φ)) v) ∈
        unitComponents (imageComponents f) := by
  refine (π₀_vertexObjects_mem_iff α _ _ v).2
    ⟨(coherentNat.evalAt _ (objMap (α.app J.unop) (ULift.up v))).app (op ⦋0⦌) φ, ?_⟩
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (coherentNat.postcomp_evalAt (F := A.obj J.unop) f _ (objMap (α.app J.unop) (ULift.up v)))
    (op ⦋0⦌)) φ).symm

/-- Composites with `f` of maps out of marked shapes have their objects in the image. -/
theorem exists_postcomp_restrictObjects {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {A : (Fin (n + 1) → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (α : vertexPoints.{u} n ⟶ A) (g : Y ⟶ mapsFrom A C) :
    ∃ g' : Y ⟶ restrictObjects α (imageComponents f),
      g' ≫ restrictPointsι _ _ = g ≫ mapsFromPostcomp A f :=
  exists_restrictPointsLift _ _ fun J y v =>
    π₀_vertexObjects_postcomp_mem f α ((g.app J).app (op ⦋0⦌) y) v

/-- The vertices of a simplex with objects at the marked points in given components. -/
theorem mem_objectComponents_of_vertexObjects {J : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    {S : Set (SSet.π₀ (K.obj (op (zeroIndex (n + 1)))))} {L : SimplexCategoryᵒᵖ}
    (φ : ((mapsFrom (walkingBimoduleStrings.{u} n) K).obj J).obj L)
    (h : ∀ v, ((vertexObjects (stringsPoints) K).app J).app L φ v ∈
      (componentsSubcomplex _ (unitComponents S)).obj L) :
    φ ∈ (componentsSubcomplex _ (objectComponents ((walkingBimoduleStrings.{u} n).obj J.unop) K
        S)).obj
        L := by
  intro i p
  obtain ⟨⟨v⟩, hv⟩ := exists_π₀_stringsObj_eq J.unop p
  have hmem := h v i
  have hnat := congrFun (NatTrans.naturality_apply ((vertexObjects (stringsPoints) K).app J)
    (SimplexCategory.const ⦋0⦌ L.unop i).op φ) v
  have hv' := (π₀_vertexObjects_mem_iff (stringsPoints) S (K := J) _ v).1
    ((congrArg (fun t => SSet.π₀.mk t ∈ unitComponents S) hnat).mpr hmem)
  have e := π₀_mk_evalAt_eq_of_π₀_mk_eq
    ((congrArg SSet.π₀.mk (objMap_stringsPoints J.unop (ULift.up v))).trans hv) (vertex φ i)
  refine (congrArg (· ∈ S) (SSet.mapπ₀_mk (coherentNat.evalAt _ p) (vertex φ i))).mpr ?_
  exact (congrArg (· ∈ S) e).mp hv'

variable {f} (hU : RestrictionEquivalence.{u} n) (hC : IsCompleteNFoldSegal C)
  (hK : IsCompleteNFoldSegal K) (hf : IsFullyFaithful f) (he : CondensatesExhaust f)
  (cK : IsCondensationComplete K)

include hC hK hf in
/-- **Strings in `C` are strings in `K` with objects in the image.** -/
theorem isWeakEquivalence_of_comp_ι
    (ρ : monadsAndBimodules C ⟶ restrictObjects (stringsPoints) (imageComponents f))
    (hρ : ρ ≫ restrictPointsι _ _ = mapsFromPostcomp (walkingBimoduleStrings.{u} n) f)
    (J : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (ρ.app J) := by
  obtain ⟨f', hf', hw⟩ := exists_corestriction f hC hK hf
  have kC : ∀ L, SSet.KanComplex (C.obj L) := fun L => hC.2.1 L.unop
  have kS := kanComplex_fullSub (fun L => hK.2.1 L.unop) (imageComponents f)
  obtain ⟨g, hg⟩ : ∃ g : mapsFrom (walkingBimoduleStrings.{u} n) (fullSub K (imageComponents f)) ⟶
      restrictObjects (stringsPoints) (imageComponents f),
      g ≫ restrictPointsι _ _ = mapsFromPostcomp (walkingBimoduleStrings.{u} n) (fullSubι K
          (imageComponents f)) := by
    refine exists_restrictPointsLift _ _ fun L y v =>
      (π₀_vertexObjects_mem_iff (stringsPoints) _ _ v).2 ?_
    exact mem_componentsSubcomplex_zero.1 (postcomp_fullSubι_mem (L := op ⦋0⦌) y) _
  have hg' : IsIso (g.app J) := by
    refine isIso_app_of_range_eq _ (g.app J) (fun L φ φ' e => ?_) fun L φ h => ?_
    · rw [← NatTrans.comp_app, hg] at e
      refine ((isIso_iff_bijective ((toObjectComponents ((walkingBimoduleStrings.{u} n).obj J.unop)
          K
        (imageComponents f)).app L)).1 inferInstance).1 (Subtype.ext e)
    · obtain ⟨ψ, hψ⟩ := exists_postcomp_fullSubι_eq φ
        (mem_objectComponents_of_vertexObjects φ h)
      refine ⟨ψ, ?_⟩
      rw [← NatTrans.comp_app, hg]
      exact hψ
  have e : ρ.app J = coherentNat.postcomp ((walkingBimoduleStrings.{u} n).obj J.unop) f' ≫ g.app J
      := by
    have h : ρ = mapsFromPostcomp (walkingBimoduleStrings.{u} n) f' ≫ g := by
      refine (cancel_mono (restrictPointsι (vertexObjects (stringsPoints) K)
          (unitComponents (imageComponents f)))).1 ?_
      refine hρ.trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (mapsFromPostcomp (walkingBimoduleStrings.{u} n) f' ≫ ·) hg)).symm)
      ext L : 2
      change coherentNat.postcomp _ f = coherentNat.postcomp _ f' ≫ coherentNat.postcomp _ _
      rw [← coherentNat.postcomp_comp, hf']
    exact congrArg (fun t => t.app J) h
  rw [e]
  exact (Bridge.isWeakEquivalence_postcomp _ hw kC kS).comp
    (@isWeakEquivalence_of_isIso _ _ _ hg')

/-- Chains with marked objects in the image, to strings. -/
noncomputable abbrev chainsToStrings (f : C ⟶ K) :
    restrictObjects (bimoduleShapeX n ≫ walkingChainsUnit.{u} n) (imageComponents f) ⟶
      restrictObjects (stringsPoints) (imageComponents f) :=
  restrictObjectsMap (walkingBimoduleStringsι.{u} n) (stringsPoints_ι) _

/-- Chains with marked objects in the image, to their presentations. -/
noncomputable abbrev chainsToShapes (f : C ⟶ K) :
    restrictObjects (bimoduleShapeX n ≫ walkingChainsUnit.{u} n) (imageComponents f) ⟶
      restrictObjects (bimoduleShapeX.{u} n) (imageComponents f) :=
  restrictObjectsMap (walkingChainsUnit.{u} n) rfl _

include hU hK cK in
/-- **Chains are strings** in a condensation complete category. -/
theorem isWeakEquivalence_chainsToStrings (J : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((chainsToStrings f).app J) := by
  have := kanComplex_mapsFrom (walkingChains.{u} n) (fun L => hK.2.1 L.unop) J
  have := kanComplex_mapsFrom (walkingBimoduleStrings.{u} n) (fun L => hK.2.1 L.unop) J
  exact isWeakEquivalence_restrictPointsMap _ _ _ (hU _ _ _ ((walkingBimoduleStringsι.{u} n).app
      J.unop)
    (isCompleteNFoldSegal_fullSub (isFreeOn_walkingChainsUnit J.unop).1 _)
        (isFreeOn_walkingChainsUnit J.unop).1
    hK cK (isFullyFaithful_fullSubι _ _) (condensatesExhaust_stringsι J.unop))

include hK in
/-- Chains are their presentations. -/
theorem isWeakEquivalence_chainsToShapes (J : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((chainsToShapes f).app J) := by
  have := kanComplex_mapsFrom (walkingChains.{u} n) (fun L => hK.2.1 L.unop) J
  have := kanComplex_mapsFrom (bimoduleShape.{u} n) (fun L => hK.2.1 L.unop) J
  exact isWeakEquivalence_restrictPointsMap _ _ _ ((isFreeOn_walkingChainsUnit J.unop).2 K hK)

include hK in
/-- The restricted spaces of maps have Kan levels. -/
theorem kanComplex_restrictObjects {A : (Fin (n + 1) → SimplexCategory) ⥤
    NUpleSimplicialSpace.{u} (n + 1)} (α : vertexPoints.{u} n ⟶ A)
    (S : Set (SSet.π₀ (K.obj (op (zeroIndex (n + 1)))))) (J : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((restrictObjects α S).obj J) :=
  have := kanComplex_mapsFrom A (fun L => hK.2.1 L.unop) J
  kanComplex_restrictPoints _ _ J

include hU hC hK hf cK in
/-- **The monads and bimodules form an n-fold Segal space.** -/
theorem isNFoldSegal_monadsAndBimodules : IsNFoldSegal (monadsAndBimodules C) := by
  obtain ⟨ρ, hρ⟩ := exists_postcomp_restrictObjects f (stringsPoints) (𝟙 (monadsAndBimodules C))
  exact (isNFoldSegal_iff_of_levelwise ρ (kanComplex_mapsFrom _ fun L => hC.2.1 L.unop)
    (kanComplex_restrictObjects hK _ _)
    (isWeakEquivalence_of_comp_ι hC hK hf ρ (hρ.trans (Category.id_comp _)))).2
      ((isNFoldSegal_iff_of_levelwise (chainsToStrings f) (kanComplex_restrictObjects hK _ _)
        (kanComplex_restrictObjects hK _ _) (isWeakEquivalence_chainsToStrings hU hK cK)).1
      ((isNFoldSegal_iff_of_levelwise (chainsToShapes f) (kanComplex_restrictObjects hK _ _)
        (kanComplex_restrictObjects hK _ _) (isWeakEquivalence_chainsToShapes hK)).2
      (isNFoldSegal_restrictBimoduleShape hK _)))

omit hU hC hK hf he cK

/-- A levelwise weak equivalence followed by a completion is a completion. -/
theorem isCompletion_comp_of_levelwise {X Y T : NUpleSimplicialSpace.{u} (n + 1)} (w : X ⟶ Y)
    {d : Y ⟶ T} (hX : IsNFoldSegal X) (hw : ∀ J, IsWeakEquivalence (w.app J))
    (hd : IsCompletion d) : IsCompletion (w ≫ d) :=
  ⟨hX, hd.2.1, (isDwyerKanEquivalence_iff_of_levelwise (a := w) (b := 𝟙 T)
    (Category.comp_id (w ≫ d)).symm hX hd.2.1.1 hd.1 hd.2.1.1 hw
    (fun _ => isWeakEquivalence_id _) (IsNFoldSegal.kanComplex_level hX)
    (IsNFoldSegal.kanComplex_level hd.2.1.1) (IsNFoldSegal.kanComplex_level hd.1)
    (IsNFoldSegal.kanComplex_level hd.2.1.1)).2 hd.2.2⟩

/-- Identity monads are chains of identities, whose cells are the given ones. -/
theorem exists_identityChains (f : C ⟶ K)
    (ρ : monadsAndBimodules C ⟶ restrictObjects (stringsPoints) (imageComponents f))
    (hρ : ρ ≫ restrictPointsι _ _ = mapsFromPostcomp (walkingBimoduleStrings.{u} n) f) :
    ∃ v : mapsFrom (walkingCells.{u} n) C ⟶
        restrictObjects (bimoduleShapeX n ≫ walkingChainsUnit.{u} n) (imageComponents f),
      v ≫ chainsToStrings f = identityMonads C ≫ ρ ∧
        v ≫ chainsToShapes f ≫ toCells (imageComponents f) =
          mapsFromPrecomp (pushout.inl _ _ ≫ walkingCellsUnit.{u} n) C ≫ mapsFromPostcomp _ f := by
  obtain ⟨v, hv⟩ := exists_postcomp_restrictObjects f
    (bimoduleShapeX n ≫ walkingChainsUnit.{u} n) (mapsFromPrecomp (walkingChainsCollapse.{u} n) C)
  refine ⟨v, ?_, ?_⟩
  · refine (cancel_mono (restrictPointsι (vertexObjects (stringsPoints) K)
      (unitComponents (imageComponents f)))).1 ?_
    rw [Category.assoc, Category.assoc, hρ, restrictPointsMap_ι, ← Category.assoc, hv,
      Category.assoc, mapsFromPrecomp_postcomp, ← Category.assoc, ← mapsFromPrecomp_comp]
    rfl
  · have e : pushout.inl (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))) ≫
          (walkingChainsUnit.{u} n) ≫ (walkingChainsCollapse.{u} n) =
        pushout.inl (vertexFacesι.{u} n) (vertexFacesCollapse n) ≫ walkingCellsUnit.{u} n :=
      (congrArg (pushout.inl (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))) ≫ ·)
          (walkingChainsCollapse_unit.{u} n)).trans (pushout.inl_desc_assoc _ _ _ _)
    change v ≫ chainsToShapes f ≫ restrictPointsι _ _ ≫ mapsFromPrecomp _ K = _
    have h₁ : v ≫ chainsToShapes f ≫ restrictPointsι _ _ =
        (mapsFromPrecomp (walkingChainsCollapse.{u} n) C ≫ mapsFromPostcomp _ f) ≫
          mapsFromPrecomp (walkingChainsUnit.{u} n) K := by
      rw [restrictPointsMap_ι, ← Category.assoc, hv]
    simp only [← Category.assoc] at h₁ ⊢
    rw [h₁]
    -- restriction commutes with composition and composes
    have h₂ : mapsFromPrecomp (walkingChainsUnit.{u} n) K ≫
        mapsFromPrecomp (pushout.inl (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))) K =
        mapsFromPrecomp (pushout.inl (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))) ≫
              walkingChainsUnit.{u} n) K :=
      (mapsFromPrecomp_comp _ (walkingChainsUnit.{u} n) K).symm
    refine ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _)).trans ?_
    refine ((congrArg (_ ≫ ·) (mapsFromPrecomp_postcomp _ f)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (mapsFromPrecomp_comp _ (walkingChainsCollapse.{u} n) C).symm))).trans ?_
    exact congrArg (fun t => mapsFromPrecomp t C ≫ mapsFromPostcomp _ f)
      ((Category.assoc _ _ _).trans e)

/-- **The monads and bimodules complete to `K`, their identities to `f`.** -/
theorem exists_iso_completion {C K : InftyNCat.{u} (n + 1)} (f : C ⟶ K)
    (hU : RestrictionEquivalence.{u} n) (hf : IsFullyFaithful f.hom)
    (he : CondensatesExhaust f.hom) (cK : IsCondensationComplete K.obj) (T : InftyNCat.{u} (n + 1))
    (c : monadsAndBimodules C.space ⟶ T.space) (hc : IsCompletion c)
    (h₁ : IsCompleteNFoldSegal (mapsFrom (representableFunctor.{u} (n + 1)) C.space))
    (h₂ : IsCompleteNFoldSegal (mapsFrom (walkingCells.{u} n) C.space))
    (hr : HigherCat.levelwiseWeakEquivalences (n + 1)
      (ObjectProperty.homMk (mapsFromPrecomp (pushout.inl _ _ ≫ walkingCellsUnit.{u} n) C.space) :
        (⟨_, h₂⟩ : InftyNCat.{u} (n + 1)) ⟶ ⟨_, h₁⟩)) :
    ∃ e : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj T ≅
        (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K,
      (HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map
          (ObjectProperty.homMk (toMapsFromCells C.space) : C ⟶ ⟨_, h₁⟩) ≫
        (Localization.isoOfHom (HigherCat.levelwiseWeakEquivalences (n + 1)).Q
          (HigherCat.levelwiseWeakEquivalences (n + 1)) _ hr).inv ≫
        (HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map
          (ObjectProperty.homMk (identityMonads C.space ≫ c) :
            (⟨_, h₂⟩ : InftyNCat.{u} (n + 1)) ⟶ T) ≫ e.hom =
        (HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map f := by
  let W := HigherCat.levelwiseWeakEquivalences.{u} (n + 1)
  have hC := C.property
  have hK := K.property
  -- the chains, the strings and the glued cells with objects in the image
  obtain ⟨ρ, hρ⟩ := exists_postcomp_restrictObjects f.hom (stringsPoints)
    (𝟙 (monadsAndBimodules C.space))
  obtain ⟨u', hu₁, hu₂⟩ := exists_identityChains f.hom ρ (hρ.trans (Category.id_comp _))
  let τ := chainsToStrings f.hom
  let σ := chainsToShapes f.hom
  have hτ := isWeakEquivalence_chainsToStrings (f := f.hom) hU hK cK
  have hσ := isWeakEquivalence_chainsToShapes (f := f.hom) hK
  have hρ' := isWeakEquivalence_of_comp_ι hC hK hf ρ (hρ.trans (Category.id_comp _))
  have hraw := isNFoldSegal_monadsAndBimodules hU hC hK hf cK
  have hQ := isNFoldSegal_restrictBimoduleShape (n := n) hK (imageComponents f.hom)
  have hT := (isNFoldSegal_iff_of_levelwise σ (kanComplex_restrictObjects hK _ _)
    (kanComplex_restrictObjects hK _ _) hσ).2 hQ
  have hW := (isNFoldSegal_iff_of_levelwise τ (kanComplex_restrictObjects hK _ _)
    (kanComplex_restrictObjects hK _ _) hτ).1 hT
  obtain ⟨Y, d, hd⟩ := exists_isCompletion hW
  have hA := isCompleteNFoldSegal_mapsFrom_representable (N := n + 1) hK
  have hq : IsCompletion (toCells (K := K.obj) (imageComponents f.hom)) :=
    ⟨hQ, hA, isDwyerKanEquivalence_toCells hK _ fun z =>
      let ⟨a, ha⟩ := he z
      ⟨objMap f.hom a, ⟨a, rfl⟩, ha⟩⟩
  obtain ⟨e₁, he₁⟩ := exists_iso_of_isCompletion (T := T) (T' := ⟨Y, hd.2.1⟩) hc
    (isCompletion_comp_of_levelwise ρ hraw hρ' hd)
  obtain ⟨e₂, he₂⟩ := exists_iso_of_isCompletion (T := ⟨Y, hd.2.1⟩) (T' := ⟨_, hA⟩)
    (isCompletion_comp_of_levelwise τ hT hτ hd) (isCompletion_comp_of_levelwise σ hT hσ hq)
  let cl : K ⟶ ⟨_, hA⟩ := ObjectProperty.homMk (toMapsFromCells K.space)
  have hcl : W cl := fun k => isWeakEquivalence_toMapsFromCells K.space (op k)
  refine ⟨e₁ ≪≫ e₂ ≪≫ (Localization.isoOfHom W.Q W cl hcl).symm, ?_⟩
  have key : W.Q.map (ObjectProperty.homMk (identityMonads C.space ≫ c) :
      (⟨_, h₂⟩ : InftyNCat.{u} (n + 1)) ⟶ T) ≫ e₁.hom ≫ e₂.hom =
      W.Q.map (ObjectProperty.homMk (mapsFromPrecomp (pushout.inl _ _ ≫
          walkingCellsUnit.{u} n) C.space) :
        (⟨_, h₂⟩ : InftyNCat.{u} (n + 1)) ⟶ ⟨_, h₁⟩) ≫
      W.Q.map (ObjectProperty.homMk (mapsFromPostcomp _ f.hom) : (⟨_, h₁⟩ : InftyNCat.{u} (n + 1)) ⟶
        ⟨_, hA⟩) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₂.hom)
      (he₁ ⟨_, h₂⟩ (identityMonads C.space)))).trans ?_
    have h₀ : identityMonads C.space ≫ ρ ≫ d = u' ≫ τ ≫ d :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d) hu₁.symm).trans (Category.assoc _ _ _))
    refine (congrArg (fun t => W.Q.map (ObjectProperty.homMk t :
      (⟨_, h₂⟩ : InftyNCat.{u} (n + 1)) ⟶ ⟨Y, hd.2.1⟩) ≫ e₂.hom) h₀).trans ?_
    refine (he₂ ⟨_, h₂⟩ u').trans ?_
    rw [← Functor.map_comp]
    exact congrArg W.Q.map (ObjectProperty.hom_ext _ hu₂)
  have hcell : W.Q.map (ObjectProperty.homMk (toMapsFromCells C.space) : C ⟶ ⟨_, h₁⟩) ≫
      W.Q.map (ObjectProperty.homMk (mapsFromPostcomp _ f.hom) : (⟨_, h₁⟩ : InftyNCat.{u} (n + 1)) ⟶
        ⟨_, hA⟩) = W.Q.map f ≫ W.Q.map cl := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg W.Q.map (ObjectProperty.hom_ext _ (toMapsFromCells_naturality f.hom).symm)
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% key, ← Localization.isoOfHom_hom W.Q W _ hr, Iso.inv_hom_id_assoc,
    reassoc_of% hcell, ← Localization.isoOfHom_hom W.Q W cl hcl, Iso.hom_inv_id,
    Category.comp_id]

end HigherFusion.Condensation
