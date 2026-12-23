import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctor
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSections
import Canon.Lemmas.InfinityCat.Operators.FacePairTransport

/-!
# Universality of counits of free linear functors

Let `g : A ⟶ D` be a monoidal functor of symmetric monoidal infinity-categories and `F` a linear
functor from `A` to `D`, both tensored over `A`, whose functor of underlying infinity-categories
is left adjoint at `v₁` to a map `F v₁ ⟶ c`.  If `x` over `[1]` has the faces `v₀`, a unit, and
`v₁`, and `n` is the value of `F` at `v₀`, then `g r ⊗ n ≅ F v₁ ⟶ c`, for `r` the entry of `x`, is
universal among the maps `g - ⊗ n ⟶ c` (Ben-Zvi, Francis and Nadler, *Integral transforms and
Drinfeld centers*, proof of Theorem 4.7).

## Main results

* `InfinityCat.leftModuleOfFunctor.isEquivalence_markedColours`: the marked objects are all
  objects over `{*, 1}`.
* `InfinityCat.leftModuleOfFunctor.bijective_freeCounit`: the universality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

/-- An equivalence of quasicategories gives one of homotopy categories. -/
theorem IsEquivalence.isEquivalence_mapHomotopyCategory {X Y : SSet.{u}} {F : X ⟶ Y}
    (h : IsEquivalence F) : (mapHomotopyCategory ((truncation 2).map F)).IsEquivalence :=
  isEquivalence_hoFunctor_map h

/-- The objects of the monoidal infinity-category are all objects over `{*, 1}`. -/
theorem Operators.isEquivalence_assocColours (C : SymmetricMonoidalInfinityCategory.{u}) :
    (assocColours C).IsEquivalence := by
  have := isIso_associativeUnderlying C.proj
  have := (isDeltaMonoidal_associativeMonoidal (hq := C.isSymmetricMonoidal)
    C.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := (isEquivalence_of_isIso (associativeUnderlying C.proj)).isEquivalence_mapHomotopyCategory
  exact Functor.isEquivalence_trans _ _

/-- A linear functor lies over `N(Δᵒᵖ)`. -/
theorem IsLinearFunctor.comp_base {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {r' : N ⟶ A} {F : M ⟶ N} (h : IsLinearFunctor p r r' F) : F ≫ r' ≫ p = r ≫ p := by
  rw [← Category.assoc, h.1]

/-- **Objects over `[1]` with a given entry and face.**  For a face pair at `x` in a left-tensored
infinity-category and an object `a` of the base there are an object `y` over `[1]` with entry
equivalent to `a`, a face pair at `y` and an equivalence `γ` of the faces `v₀` such that every map
between the entries underlies squares with `γ` on these faces. -/
theorem FacePair.exists_lift {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    (hM : IsLeftTensored p r)
    {x : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (E : FacePair (r ≫ p) x v₀ v₁)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    ∃ (y : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌)
      (u₀ u₁ : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) (Ey : FacePair (r ≫ p) y u₀ u₁)
      (ξ : HomotopyCategory.mk (V := (truncation 2).obj (deltaUnderlying 1 p : SSet.{u}))
        ((fibreMap r rfl (NDelta.pt fun _ => ⦋1⦌)).app _ y) ⟶ HomotopyCategory.mk a)
      (γ : HomotopyCategory.mk (V := (truncation 2).obj (tensoredUnderlying p r : SSet.{u})) u₀ ⟶
        HomotopyCategory.mk v₀),
      IsIso ξ ∧ IsIso γ ∧ ∀ z, ∃ (w : Edge y x) (w₀ : Edge u₀ v₀) (w₁ : Edge u₁ v₁),
        HomotopyCategory.homMk (w.map (fibreMap r rfl (NDelta.pt fun _ => ⦋1⦌))).toTruncated = z ∧
        HomotopyCategory.homMk w₀.toTruncated = γ ∧
        HomotopyCategory.homMk Ey.face₀.toTruncated ≫
            HomotopyCategory.homMk (w₀.map (fibre _ _).ι).toTruncated =
          HomotopyCategory.homMk (w.map (fibre _ _).ι).toTruncated ≫
            HomotopyCategory.homMk E.face₀.toTruncated ∧
        HomotopyCategory.homMk Ey.face₁.toTruncated ≫
            HomotopyCategory.homMk (w₁.map (fibre _ _).ι).toTruncated =
          HomotopyCategory.homMk (w.map (fibre _ _).ι).toTruncated ≫
            HomotopyCategory.homMk E.face₁.toTruncated := by
  have hMc := hM.isCoCartesianFibration
  have := hMc.1
  have : InnerFibration (r ≫ p) := hMc.1
  have := hM.isDeltaMonoidal.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory M := quasicategory_of_innerFibration (r ≫ p)
  have : Quasicategory (fibre (r ≫ p) (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre p (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  obtain ⟨T₀, D₀, H, K, hTe, ⟨hH, H₀, H₁⟩, hK, K₀, K₁⟩ := hM.exists_transports
  let T : (fibre (r ≫ p) (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
    (tensoredUnderlying p r : SSet.{u}) := T₀.hom
  let D : (fibre (r ≫ p) (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
    (tensoredUnderlying p r : SSet.{u}) := D₀.hom
  obtain ⟨c₀, c₁, hc₀, -, hsq⟩ := E.exists_squares (T := T) (D := D) hMc hH H₀ H₁ hK K₀ K₁
  obtain ⟨-, -, Ψ, -, W, W₀, W₁, hW⟩ := id hTe
  let Φ := CartesianMonoidalCategory.lift (fibreMap r rfl (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌)) T
  let b := (a, T.app _ x)
  let ξ : Edge (Φ.app _ (Ψ.app _ b)) b := MapEdge.component W W₀ W₁ b
  have hξ : IsInvertibleEdge ξ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hW b)
  have hξ₁ := (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    ((isInvertibleEdge_iff_edge _).1 (hξ.map (CartesianMonoidalCategory.fst _ _)))
  have hξ₂ := (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    ((isInvertibleEdge_iff_edge _).1 (hξ.map (CartesianMonoidalCategory.snd _ _)))
  let ξ₂ := ξ.map (CartesianMonoidalCategory.snd _ _)
  refine ⟨Ψ.app _ b, _, _, FacePair.ofTransports hH H₀ H₁ hK K₀ K₁ (Ψ.app _ b),
    HomotopyCategory.homMk (ξ.map (CartesianMonoidalCategory.fst _ _)).toTruncated,
    HomotopyCategory.homMk ξ₂.toTruncated ≫ HomotopyCategory.homMk c₀.toTruncated,
    hξ₁, @IsIso.comp_isIso _ _ _ _ _ _ _ hξ₂ hc₀, fun z => ?_⟩
  obtain ⟨ζ, rfl⟩ := TwoCells.exists_homMk_eq z
  obtain ⟨w, hw⟩ :=
    exists_edge_homMk_map_eq Φ (isFullyFaithful_iff.1 hTe.isFullyFaithful (Ψ.app _ b) x)
    (Edge.mk (ζ.edge, ξ₂.edge) (Prod.ext ζ.src_eq ξ₂.src_eq) (Prod.ext ζ.tgt_eq ξ₂.tgt_eq))
  obtain ⟨w₀, hw₀⟩ := TwoCells.exists_homMk_eq (E := (tensoredUnderlying p r : SSet.{u}))
    (HomotopyCategory.homMk (w.map T).toTruncated ≫ HomotopyCategory.homMk c₀.toTruncated)
  obtain ⟨w₁, hw₁⟩ := TwoCells.exists_homMk_eq (E := (tensoredUnderlying p r : SSet.{u}))
    (HomotopyCategory.homMk (w.map D).toTruncated ≫ HomotopyCategory.homMk c₁.toTruncated)
  have e₁ := congrArg (mapHomotopyCategory ((truncation 2).map
    (CartesianMonoidalCategory.fst (deltaUnderlying 1 p : SSet.{u}) _))).map hw
  have e₂ : HomotopyCategory.homMk (w.map T).toTruncated =
      HomotopyCategory.homMk ξ₂.toTruncated :=
    congrArg (mapHomotopyCategory ((truncation 2).map
      (CartesianMonoidalCategory.snd _ (tensoredUnderlying p r : SSet.{u})))).map hw
  refine ⟨w, w₀, w₁, e₁, ?_, hsq _ w w₀ w₁ hw₀ hw₁⟩
  exact hw₀.trans (congrArg (· ≫ _) e₂)

namespace leftModuleOfFunctor

variable {𝒜 D : SymmetricMonoidalInfinityCategory.{u}}
  {g : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal D.proj}

/-- The marked objects, as objects over `{*, 1}`, form the whole homotopy category. -/
theorem isEquivalence_markedColours
    (hg : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal D.proj) g) :
    (markedColours hg.1).IsEquivalence := by
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have hq := isDeltaMonoidal_associativeMonoidal (hq := D.isSymmetricMonoidal) D.proj
  have := hq.isCoCartesianFibration.1
  have := (hg.isCoCartesianFibration_module hp.isCoCartesianFibration hq.isCoCartesianFibration).1
  have := quasicategory_fibre (associativeMonoidal D.proj) (NDelta.corolla.{u} 1)
  have := quasicategory_fibre (toAlgebra (associativeMonoidal D.proj) g ≫
    associativeMonoidal 𝒜.proj) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  have := ((isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hq hg)).isEquivalence_mapHomotopyCategory
  have h' : (assocColours D).IsEquivalence := isEquivalence_assocColours D
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this h'

/-- The entries of the identity, as objects over `{*, 1}`, form the whole homotopy category. -/
theorem isEquivalence_entryColours_id :
    (entryColours (g := 𝟙 (associativeMonoidalTotal 𝒜.proj))
      (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1).IsEquivalence := by
  have := (isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal)
    𝒜.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have e : fibreMap (𝟙 (associativeMonoidalTotal 𝒜.proj))
      (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1 (NDelta.corolla 1) = 𝟙 _ := by
    rw [← cancel_mono (fibre _ _).ι, fibreMap, Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp]
  have : IsIso (fibreMap (𝟙 (associativeMonoidalTotal 𝒜.proj))
      (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1 (NDelta.corolla 1)) := by
    rw [e]
    infer_instance
  have := (isEquivalence_of_isIso (fibreMap (𝟙 (associativeMonoidalTotal 𝒜.proj))
    (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1
    (NDelta.corolla 1))).isEquivalence_mapHomotopyCategory
  have := isEquivalence_assocColours 𝒜
  exact Functor.isEquivalence_trans _ _

section Algebra

variable {W : Type*} [Category W] [MonoidalCategory W] {a b P Q : W}

/-- Tensoring with an isomorphism onto an object isomorphic to the unit is bijective on maps. -/
private theorem bijective_tensorHom_of_iso_unit (j : Q ≅ 𝟙_ W) (c : P ⟶ Q) [IsIso c] :
    Function.Bijective fun f : a ⟶ b => f ⊗ₘ c := by
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((whiskerLeftIso a (asIso c)).symm.homFromEquiv.bijective.comp
      ((whiskerLeftIso a j ≪≫ ρ_ a).homCongr (whiskerLeftIso b j ≪≫ ρ_ b)).symm.bijective)
  simp only [Function.comp_apply, Iso.homCongr, Iso.homFromEquiv_apply, Iso.symm_inv,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Equiv.coe_fn_symm_mk,
    asIso_hom, Category.assoc, MonoidalCategory.tensorHom_def']
  rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- In a square `m ≫ aX = aY ≫ (φ ⊗ c)` with `c` invertible, `φ ▷ Q ≫ aX⁻¹` is `m` transported. -/
private theorem whiskerRight_comp_inv_of_square {X Y t : W} (aX : X ≅ b ⊗ Q) (aY : Y ≅ a ⊗ P)
    {m : Y ⟶ X} {φ : a ⟶ b} {c : P ⟶ Q} [IsIso c] (h : m ≫ aX.hom = aY.hom ≫ (φ ⊗ₘ c))
    (k : X ⟶ t) : inv (a ◁ c) ≫ aY.inv ≫ m ≫ k = φ ▷ Q ≫ aX.inv ≫ k := by
  rw [(aX.eq_comp_inv).2 h, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc]

/-- Conjugation by the reverse of two equalities is undone by conjugation by them. -/
private theorem eqToHom_conjugate_eq {C : Type*} [Category C] {a a' b b' : C} (h : a = a')
    (h' : b = b') (z : a ⟶ b) (k : a' ⟶ b') (hk : k = eqToHom h.symm ≫ z ≫ eqToHom h') :
    eqToHom h ≫ k ≫ eqToHom h'.symm = z := by
  subst h h' hk
  simp

end Algebra

variable (hg : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal D.proj) g)
  {F : leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) ⟶
    leftModuleOfFunctor (associativeMonoidal D.proj) g}
  (hF : IsLinearFunctor (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) (toAlgebra (associativeMonoidal D.proj) g) F)

include hF in
/-- A linear functor keeps the entries. -/
theorem fibreMap_comp_entry :
    fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌) ≫
        (entry : _ ⟶ (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u})) =
      entry := by
  refine (cancel_mono (deltaUnderlying 1 (associativeMonoidal 𝒜.proj)).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Subcomplex.lift_ι _ _))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF.1).trans (Subcomplex.lift_ι _ _).symm)

/-- The action transports a map of entries along the maps of faces of an edge over it. -/
theorem whiskerRight_actionIso_inv {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {g : A ⟶ associativeMonoidalTotal D.proj}
    (hg : IsMonoidalFunctor p (associativeMonoidal D.proj) g) (hp : IsCoCartesianFibration p)
    {y z : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ w₀ w₁ : (tensoredUnderlying p (toAlgebra (associativeMonoidal D.proj) g) :
      SSet.{u}) _⦋0⦌}
    (E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁)
    (E' : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) z w₀ w₁)
    (u : Edge y z) (u₀ : Edge v₀ w₀) (u₁ : Edge v₁ w₁)
    (h₀ : HomotopyCategory.homMk E.face₀.toTruncated ≫
        HomotopyCategory.homMk (u₀.map (fibre _ _).ι).toTruncated =
      HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated ≫
        HomotopyCategory.homMk E'.face₀.toTruncated)
    (h₁ : HomotopyCategory.homMk E.face₁.toTruncated ≫
        HomotopyCategory.homMk (u₁.map (fibre _ _).ι).toTruncated =
      HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated ≫
        HomotopyCategory.homMk E'.face₁.toTruncated)
    [hu₀ : IsIso ((markedColours hg.1).map (HomotopyCategory.homMk u₀.toTruncated))]
    {t : Colours (isOperatorCategory_homotopyIndex D)}
    (k : (markedColours hg.1).obj (HomotopyCategory.mk w₁) ⟶ t) :
    (entryColours hg.1).map (HomotopyCategory.homMk (u.map entry).toTruncated) ▷ _ ≫
        (actionIso hg hp E').inv ≫ k =
      inv (_ ◁ (markedColours hg.1).map (HomotopyCategory.homMk u₀.toTruncated)) ≫
        (actionIso hg hp E).inv ≫
          (markedColours hg.1).map (HomotopyCategory.homMk u₁.toTruncated) ≫ k :=
  (whiskerRight_comp_inv_of_square _ _ (actionIso_natural hg hp E E' u u₀ u₁ h₀ h₁) k).symm

/-- The maps between marked objects that the action assigns to maps of entries, against a unit. -/
theorem bijective_preimage_action
    (hi : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal 𝒜.proj) (𝟙 _))
    [(markedColours hi.1).IsEquivalence] [(entryColours hi.1).IsEquivalence]
    {x y : (fibre (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫ associativeMonoidal 𝒜.proj)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {u₀ u₁ v₀ v₁ : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (hp : IsCoCartesianFibration (associativeMonoidal 𝒜.proj))
    (Ey : FacePair (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫ associativeMonoidal 𝒜.proj)
      y u₀ u₁)
    (E : FacePair (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫ associativeMonoidal 𝒜.proj)
      x v₀ v₁)
    (j : (markedColours hi.1).obj (HomotopyCategory.mk v₀) ≅ 𝟙_ _)
    (γ : (markedColours hi.1).obj (HomotopyCategory.mk u₀) ⟶
      (markedColours hi.1).obj (HomotopyCategory.mk v₀)) [IsIso γ] :
    Function.Bijective fun z => (markedColours hi.1).preimage ((actionIso hi hp Ey).hom ≫
      ((entryColours hi.1).map z ⊗ₘ γ) ≫ (actionIso hi hp E).inv) := by
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((Functor.FullyFaithful.ofFullyFaithful (markedColours hi.1)).homEquiv.symm.bijective.comp
      (((actionIso hi hp Ey).symm.homCongr (actionIso hi hp E).symm).bijective.comp
        ((bijective_tensorHom_of_iso_unit j γ).comp
          (Functor.FullyFaithful.ofFullyFaithful (entryColours hi.1)).homEquiv.bijective)))
  simp only [Function.comp_apply, Iso.homCongr, Iso.symm_inv, Iso.symm_hom, Equiv.coe_fn_mk]
  rfl

/-- **The counit of a free linear functor is universal.** -/
theorem bijective_freeCounit
    {x : (fibre (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫ associativeMonoidal 𝒜.proj)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (E : FacePair (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫ associativeMonoidal 𝒜.proj)
      x v₀ v₁)
    (j : (markedColours (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1).obj
      (HomotopyCategory.mk v₀) ≅ 𝟙_ _)
    {c : ((truncation 2).obj (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u})).HomotopyCategory}
    (ε : HomotopyCategory.mk (hF.underlying.app _ v₁) ⟶ c)
    (hε : ∀ V, Function.Bijective fun z : V ⟶ HomotopyCategory.mk v₁ =>
      (mapHomotopyCategory ((truncation 2).map hF.underlying)).map z ≫ ε)
    (V : ((truncation 2).obj
      (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u})).HomotopyCategory) :
    Function.Bijective fun z : V ⟶ HomotopyCategory.mk (entry.app _
        ((fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌)).app _ x)) =>
      (entryColours hg.1).map z ▷ _ ≫
        (actionIso hg (isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal)
          𝒜.proj).isCoCartesianFibration (E.map F hF.comp_base hF.2)).inv ≫
          (markedColours hg.1).map ε := by
  let pA := associativeMonoidal 𝒜.proj
  have hi := IsMonoidalFunctor.id pA
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have hpc := hp.isCoCartesianFibration
  obtain ⟨a₀, rfl⟩ := HomotopyCategory.mk_surjective V
  obtain ⟨y, u₀, u₁, Ey, ξ, γ, hξ, hγ, hlift⟩ :=
    FacePair.exists_lift (hi.isLeftTensored_module hp hp) E a₀
  have := hξ
  have := hγ
  let eA := entryColours (g := 𝟙 (associativeMonoidalTotal 𝒜.proj)) hi.1
  let eD := entryColours hg.1
  let mA := markedColours hi.1
  let mD := markedColours hg.1
  let G := mapHomotopyCategory ((truncation 2).map hF.underlying)
  let aX := actionIso hg hpc (E.map F hF.comp_base hF.2)
  let aY := actionIso hg hpc (Ey.map F hF.comp_base hF.2)
  have : eA.IsEquivalence := isEquivalence_entryColours_id
  have : mA.IsEquivalence := isEquivalence_markedColours hi
  have : mD.IsEquivalence := isEquivalence_markedColours hg
  have hent := fibreMap_comp_entry hF
  have hobj : ∀ t, HomotopyCategory.mk (V := (truncation 2).obj (deltaUnderlying 1 pA : SSet.{u}))
      (entry.app _ ((fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌)).app _ t)) =
      HomotopyCategory.mk (entry.app _ t) := fun t =>
    congrArg (fun φ : _ ⟶ (deltaUnderlying 1 pA : SSet.{u}) =>
      HomotopyCategory.mk (V := (truncation 2).obj (deltaUnderlying 1 pA : SSet.{u}))
        (φ.app _ t)) hent
  let Fy := HomotopyCategory.mk (V := (truncation 2).obj (deltaUnderlying 1 pA : SSet.{u}))
    (entry.app _ ((fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌)).app _ y))
  let Fx := HomotopyCategory.mk (V := (truncation 2).obj (deltaUnderlying 1 pA : SSet.{u}))
    (entry.app _ ((fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌)).app _ x))
  let n := mD.obj (HomotopyCategory.mk (hF.underlying.app _ v₀))
  let ε' : G.obj (HomotopyCategory.mk v₁) ⟶ c := ε
  let K (z : Fy ⟶ Fx) : eD.obj Fy ⊗ n ⟶ mD.obj c :=
    eD.map z ▷ n ≫ aX.inv ≫ mD.map ε'
  let θ : Fy ≅ HomotopyCategory.mk a₀ := eqToIso (hobj y) ≪≫ (@asIso _ _ _ _ ξ hξ)
  suffices hK : Function.Bijective K by
    refine (congrArg Function.Bijective (funext fun z => ?_)).mp
      (((whiskerRightIso (eD.mapIso θ) n)).homFromEquiv.bijective.comp
        (hK.comp θ.symm.homFromEquiv.bijective))
    change (eD.map θ.inv ▷ n) ≫ eD.map (θ.hom ≫ z) ▷ n ≫ aX.inv ≫ mD.map ε' = _
    rw [← comp_whiskerRight_assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
    rfl
  have hZ := bijective_preimage_action hi hpc Ey E j (mA.map γ)
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((asIso (eD.obj Fy ◁ mD.map (G.map γ))).homFromEquiv.bijective.comp
      (aY.homFromEquiv.bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful mD).homEquiv.bijective.comp ((hε _).comp
          (hZ.comp ((eqToIso (hobj y)).homCongr (eqToIso (hobj x))).bijective)))))
  obtain ⟨w, w₀, w₁, hw, hw₀, s₀, s₁⟩ := hlift (eqToHom (hobj y).symm ≫ z ≫ eqToHom (hobj x))
  have hwF : HomotopyCategory.homMk
      ((w.map (fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌))).map entry).toTruncated = z := by
    refine (Functor.congr_hom (congrArg (fun φ => mapHomotopyCategory ((truncation 2).map φ)) hent)
      (HomotopyCategory.homMk w.toTruncated)).trans ?_
    exact eqToHom_conjugate_eq (hobj y) (hobj x) z _ hw
  have hZw : mA.preimage ((actionIso hi hpc Ey).hom ≫ (eA.map (eqToHom (hobj y).symm ≫ z ≫
        eqToHom (hobj x)) ⊗ₘ mA.map γ) ≫ (actionIso hi hpc E).inv) =
      HomotopyCategory.homMk w₁.toTruncated := by
    refine mA.map_injective ((Functor.map_preimage _ _).trans ?_)
    refine (congrArg₂ (fun k l => (actionIso hi hpc Ey).hom ≫ (eA.map k ⊗ₘ mA.map l) ≫
      (actionIso hi hpc E).inv) hw.symm hw₀.symm).trans ?_
    exact (((actionIso hi hpc E).eq_comp_inv).2
      (actionIso_natural hi hpc Ey E w w₀ w₁ s₀ s₁)).trans (Category.assoc _ _ _) |>.symm
  change inv (eD.obj Fy ◁ mD.map (G.map γ)) ≫ aY.inv ≫ mD.map (G.map (mA.preimage
    ((actionIso hi hpc Ey).hom ≫ (eA.map (eqToHom (hobj y).symm ≫ z ≫ eqToHom (hobj x)) ⊗ₘ
      mA.map γ) ≫ (actionIso hi hpc E).inv)) ≫ ε') = eD.map z ▷ n ≫ aX.inv ≫ mD.map ε'
  rw [hZw]
  refine (congrArg (fun k => inv (eD.obj Fy ◁ mD.map (G.map γ)) ≫ aY.inv ≫ k)
    (mD.map_comp (G.map (HomotopyCategory.homMk w₁.toTruncated)) ε')).trans ?_
  subst hwF
  subst hw₀
  have : IsIso ((markedColours hg.1).map
      (HomotopyCategory.homMk (w₀.map hF.underlying).toTruncated)) :=
    Functor.map_isIso mD (G.map (HomotopyCategory.homMk w₀.toTruncated))
  have key : eD.map (HomotopyCategory.homMk
        ((w.map (fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌))).map entry).toTruncated) ▷ n ≫
          aX.inv ≫ mD.map ε' =
      inv (eD.obj Fy ◁ mD.map (G.map (HomotopyCategory.homMk w₀.toTruncated))) ≫ aY.inv ≫
        mD.map (G.map (HomotopyCategory.homMk w₁.toTruncated)) ≫ mD.map ε' :=
    whiskerRight_actionIso_inv (hu₀ := this) hg hpc (Ey.map F hF.comp_base hF.2)
    (E.map F hF.comp_base hF.2) (w.map (fibreMap F hF.comp_base (NDelta.pt fun _ => ⦋1⦌)))
    (w₀.map hF.underlying) (w₁.map hF.underlying)
    (((mapHomotopyCategory ((truncation 2).map F)).map_comp _ _).symm.trans
      ((congrArg (mapHomotopyCategory ((truncation 2).map F)).map s₀).trans
        ((mapHomotopyCategory ((truncation 2).map F)).map_comp _ _)))
    (((mapHomotopyCategory ((truncation 2).map F)).map_comp _ _).symm.trans
      ((congrArg (mapHomotopyCategory ((truncation 2).map F)).map s₁).trans
        ((mapHomotopyCategory ((truncation 2).map F)).map_comp _ _))) (mD.map ε')
  exact key.symm

end leftModuleOfFunctor

end InfinityCat
