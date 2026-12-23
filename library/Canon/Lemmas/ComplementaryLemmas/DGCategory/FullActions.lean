import Canon.CategoryTheory.Presentable.DGCategory
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Cylinder
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Tensor products and actions on full subcategories

A tensor product on an infinity-category restricts to a full subcategory that contains the unit and
the tensor products of its objects.  In the same way an action restricts to full subcategories.

## Main definitions

* `ComplementaryLemmas.restrictedMonoidalData`: the restricted tensor product.
* `ComplementaryLemmas.restrictedAction`: the restricted action.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (range_le_fullSubcomplex vertex_mem_fullSubcomplex_iff)
open AdditionalLemmas (IsCoherent mapClass)

noncomputable section

namespace ComplementaryLemmas

variable {X K L : SSet.{u}} {P : Set (X _⦋0⦌)}

/-- A map out of a cylinder takes values in a full simplicial subset if its ends do. -/
theorem range_le_of_ends {p : K ⊗ Δ[1] ⟶ X}
    {f g : K ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u})}
    (h₀ : ι₀ ≫ p = f ≫ (InfinityCat.fullSubcomplex X P).ι)
    (h₁ : ι₁ ≫ p = g ≫ (InfinityCat.fullSubcomplex X P).ι) :
    Subcomplex.range p ≤ InfinityCat.fullSubcomplex X P := by
  refine range_le_fullSubcomplex p fun ⟨a, t⟩ ↦ ?_
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases j
  · have h := congrArg (fun φ : K ⟶ X => φ.app _ a) h₀
    exact h ▸ (vertex_mem_fullSubcomplex_iff _).1 (f.app _ a).2
  · have h := congrArg (fun φ : K ⟶ X => φ.app _ a) h₁
    exact h ▸ (vertex_mem_fullSubcomplex_iff _).1 (g.app _ a).2

/-- A homotopy of maps into an infinity-category, restricted to a full subcategory that contains
the values of both maps. -/
def restrictedHomotopy {f g : K ⟶ X} (H : SSet.Homotopy f g) (i : L ⟶ K)
    {f' g' : L ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u})}
    (hf : f' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ f)
    (hg : g' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ g) : SSet.Homotopy f' g' :=
  have h₀ : ι₀ ≫ i ▷ Δ[1] ≫ H.h = i ≫ f := by rw [ι₀_comp_assoc, H.h₀]
  have h₁ : ι₁ ≫ i ▷ Δ[1] ≫ H.h = i ≫ g := by rw [ι₁_comp_assoc, H.h₁]
  CoherentMonoidal.toHomotopy
    (Subcomplex.lift (i ▷ Δ[1] ≫ H.h) (range_le_of_ends (h₀.trans hf.symm) (h₁.trans hg.symm)))
    (by rw [← cancel_mono (InfinityCat.fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, h₀,
      hf])
    (by rw [← cancel_mono (InfinityCat.fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, h₁,
      hg])

/-- The restricted homotopy has the values of the given one. -/
theorem restrictedHomotopy_ι {f g : K ⟶ X} (H : SSet.Homotopy f g) (i : L ⟶ K)
    {f' g' : L ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u})}
    (hf : f' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ f)
    (hg : g' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ g) :
    (restrictedHomotopy H i hf hg).h ≫ (InfinityCat.fullSubcomplex X P).ι = i ▷ Δ[1] ≫ H.h :=
  rfl

/-- The restriction of a natural equivalence is a natural equivalence. -/
theorem componentwiseInvertible_restrictedHomotopy [Quasicategory X] {f g : K ⟶ X}
    {H : SSet.Homotopy f g} (hH : H.ComponentwiseInvertible) (i : L ⟶ K)
    {f' g' : L ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u})}
    (hf : f' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ f)
    (hg : g' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ g) :
    (restrictedHomotopy H i hf hg).ComponentwiseInvertible := by
  rw [CoherentMonoidal.componentwiseInvertible_iff] at hH ⊢
  intro x
  refine InfinityCat.isInvertibleEdge_fullSubcomplex _ ?_
  have e : (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ (restrictedHomotopy H i hf hg).h)).1 =
      SSet.yonedaEquiv (lift (const (i.app _ x)) (𝟙 Δ[1]) ≫ H.h) := by
    refine (yonedaEquiv_comp (lift (const x) (𝟙 Δ[1]) ≫ (restrictedHomotopy H i hf hg).h)
      (InfinityCat.fullSubcomplex X P).ι).symm.trans ?_
    rw [Category.assoc, restrictedHomotopy_ι, lift_whiskerRight_assoc, const_comp]
  rw [e]
  exact hH (i.app _ x)

/-- An equation of composites holds if a faithful functor makes it hold. -/
theorem comp_comp_eq_of_map {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E) [F.Faithful]
    {X₁ X₂ X₃ X₄ X₅ : D} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄} {g₁ : X₁ ⟶ X₅} {g₂ : X₅ ⟶ X₄}
    (h : F.map f₁ ≫ F.map f₂ ≫ F.map f₃ = F.map g₁ ≫ F.map g₂) : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ :=
  F.map_injective (by simpa using h)

section HomotopyCategory

open Truncated.HomotopyCategory AdditionalLemmas

/-- The functor from the homotopy category of a full subcategory to the one of the whole. -/
abbrev hoInclusion (P : Set (X _⦋0⦌)) :
    ((truncation 2).obj (InfinityCat.fullSubcomplex X P : SSet.{u})).HomotopyCategory ⥤
      ((truncation 2).obj X).HomotopyCategory :=
  Truncated.mapHomotopyCategory ((truncation 2).map (InfinityCat.fullSubcomplex X P).ι)

/-- The functor from the homotopy category of a full subcategory sends the class of an edge to the
class of this edge. -/
theorem hoInclusion_map_edgeClass {x y : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    (e : Edge x y) {f : Edge x.1 y.1} (h : e.edge.1 = f.edge) :
    (hoInclusion P).map (edgeClass e) = edgeClass f :=
  (Truncated.mapHomotopyCategory_homMk _ _).trans (congrArg homMk (Truncated.Edge.ext h))

/-- The functor from the homotopy category of a full subcategory is faithful. -/
instance faithful_hoInclusion [Quasicategory X] : (hoInclusion P).Faithful where
  map_injective {x y} f g h := by
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq g
    let i {x y : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌} (e : Edge x y) : Edge x.1 y.1 :=
      .mk e.edge.1 (congrArg Subtype.val e.src_eq) (congrArg Subtype.val e.tgt_eq)
    obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (i e) (.id _) (i e')).2
      ((congrArg (_ ≫ ·) (homMk_id _)).trans ((Category.comp_id _).trans h))
    have hs := edgeClass_comp (Edge.CompStruct.mk ⟨s.simplex,
      CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _ (s.d₂ ▸ e.edge.2)
        (s.d₀ ▸ ((InfinityCat.fullSubcomplex X P : SSet.{u}).σ 0 y.as.as).2)⟩
          (Subtype.ext s.d₂) (Subtype.ext s.d₀) (Subtype.ext s.d₁) :
          Edge.CompStruct e (.id _) e')
    exact ((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)).symm.trans hs

/-- The components of a restricted homotopy are those of the given one. -/
theorem edge_component_restrictedHomotopy {f g : K ⟶ X} (H : SSet.Homotopy f g) (i : L ⟶ K)
    {f' g' : L ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u})}
    (hf : f' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ f)
    (hg : g' ≫ (InfinityCat.fullSubcomplex X P).ι = i ≫ g) (x : L _⦋0⦌) :
    ((restrictedHomotopy H i hf hg).component x).edge.1 = (H.component (i.app _ x)).edge := by
  change (yonedaEquiv.symm x ▷ Δ[1] ≫ i ▷ Δ[1] ≫ H.h).app _
      (prodStdSimplex.nonDegenerateEquiv₁ 0).1 =
    (yonedaEquiv.symm (i.app _ x) ▷ Δ[1] ≫ H.h).app _ (prodStdSimplex.nonDegenerateEquiv₁ 0).1
  rw [← comp_whiskerRight_assoc, yonedaEquiv_symm_comp]

end HomotopyCategory

section Data

variable {C M : SSet.{u}} {S : Set (C _⦋0⦌)} {P : Set (M _⦋0⦌)}

/-- An action, restricted to full subcategories. -/
def restrictedAct {act : C ⊗ M ⟶ M}
    (h : ∀ x ∈ S, ∀ m ∈ P, act.app (op ⦋0⦌) (x, m) ∈ P) :
    (InfinityCat.fullSubcomplex C S : SSet.{u}) ⊗ (InfinityCat.fullSubcomplex M P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex M P : SSet.{u}) :=
  Subcomplex.lift (((InfinityCat.fullSubcomplex C S).ι ⊗ₘ (InfinityCat.fullSubcomplex M P).ι) ≫ act)
    (range_le_fullSubcomplex _ fun x ↦ h _ ((vertex_mem_fullSubcomplex_iff _).1 x.1.2) _
      ((vertex_mem_fullSubcomplex_iff _).1 x.2.2))

/-- The functor from the homotopy category of a full subcategory respects the action. -/
theorem hoInclusion_map_mapClass {act : C ⊗ M ⟶ M}
    (ha : ∀ x ∈ S, ∀ m ∈ P, act.app (op ⦋0⦌) (x, m) ∈ P)
    {x x' : (InfinityCat.fullSubcomplex C S : SSet.{u}) _⦋0⦌}
    {m m' : (InfinityCat.fullSubcomplex M P : SSet.{u}) _⦋0⦌} (e : Edge x x') (f : Edge m m')
    {e' : Edge x.1 x'.1} {f' : Edge m.1 m'.1} (he : e.edge.1 = e'.edge) (hf : f.edge.1 = f'.edge) :
    (hoInclusion P).map (mapClass (restrictedAct ha) e f) = mapClass act e' f' :=
  (Truncated.mapHomotopyCategory_homMk _ _).trans (congrArg Truncated.HomotopyCategory.homMk
    (Truncated.Edge.ext (congrArg (act.app _) (Prod.ext he hf))))

variable {tensor : C ⊗ C ⟶ C} {unit : C _⦋0⦌} {act : C ⊗ M ⟶ M}

/-- The associativity of an action, restricted to full subcategories. -/
abbrev restrictedAssociator
    (H : SSet.Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act))
    (ht : ∀ x ∈ S, ∀ y ∈ S, tensor.app (op ⦋0⦌) (x, y) ∈ S)
    (ha : ∀ x ∈ S, ∀ m ∈ P, act.app (op ⦋0⦌) (x, m) ∈ P) :
    SSet.Homotopy ((α_ _ _ _).inv ≫ restrictedAct ht ▷ _ ≫ restrictedAct ha)
      (_ ◁ restrictedAct ha ≫ restrictedAct ha) :=
  restrictedHomotopy H ((InfinityCat.fullSubcomplex C S).ι ⊗ₘ
    (InfinityCat.fullSubcomplex C S).ι ⊗ₘ (InfinityCat.fullSubcomplex M P).ι) rfl rfl

/-- The components of the restricted associativity are those of the given one. -/
theorem edge_component_restrictedAssociator
    (H : SSet.Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act))
    (ht : ∀ x ∈ S, ∀ y ∈ S, tensor.app (op ⦋0⦌) (x, y) ∈ S)
    (ha : ∀ x ∈ S, ∀ m ∈ P, act.app (op ⦋0⦌) (x, m) ∈ P)
    (w x : (InfinityCat.fullSubcomplex C S : SSet.{u}) _⦋0⦌)
    (m : (InfinityCat.fullSubcomplex M P : SSet.{u}) _⦋0⦌) :
    ((restrictedAssociator H ht ha).component (w, x, m)).edge.1 =
      (H.component (w.1, x.1, m.1)).edge := by
  let k := (InfinityCat.fullSubcomplex C S).ι ⊗ₘ (InfinityCat.fullSubcomplex C S).ι ⊗ₘ
    (InfinityCat.fullSubcomplex M P).ι
  have e : k.app (op ⦋0⦌) (w, x, m) = (w.1, x.1, m.1) := rfl
  exact (edge_component_restrictedHomotopy H k _ _ (w, x, m)).trans
    (congrArg (fun z ↦ (H.component z).edge) e)

/-- Mac Lane's rules for an action restrict to full subcategories. -/
theorem isCoherent_restrictedAct [Quasicategory M]
    {associator : SSet.Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor) (C ◁ tensor ≫ tensor)}
    {rightUnitor : SSet.Homotopy (lift (𝟙 C) (const unit) ≫ tensor) (𝟙 C)}
    {actAssociator : SSet.Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act)}
    {actUnitor : SSet.Homotopy (lift (const unit) (𝟙 M) ≫ act) (𝟙 M)}
    (h : IsCoherent associator rightUnitor actAssociator actUnitor)
    (hu : unit ∈ (InfinityCat.fullSubcomplex C S).obj (op ⦋0⦌))
    (ht : ∀ x ∈ S, ∀ y ∈ S, tensor.app (op ⦋0⦌) (x, y) ∈ S)
    (ha : ∀ x ∈ S, ∀ m ∈ P, act.app (op ⦋0⦌) (x, m) ∈ P) :
    IsCoherent (u := (⟨unit, hu⟩ : (InfinityCat.fullSubcomplex C S : SSet.{u}) _⦋0⦌))
      (restrictedAssociator associator ht ht)
      (restrictedHomotopy rightUnitor (InfinityCat.fullSubcomplex C S).ι rfl rfl)
      (restrictedAssociator actAssociator ht ha)
      (restrictedHomotopy actUnitor (InfinityCat.fullSubcomplex M P).ι rfl rfl) where
  pentagon w x y m := by
    have e (w x) (m) := hoInclusion_map_edgeClass _
      (edge_component_restrictedAssociator actAssociator ht ha w x m)
    have e₁ := hoInclusion_map_mapClass ha _ (.id m) (f' := .id m.1)
      (edge_component_restrictedAssociator associator ht ht w x y) rfl
    have e₂ := hoInclusion_map_mapClass ha (.id w) _ (e' := .id w.1) rfl
      (edge_component_restrictedAssociator actAssociator ht ha x y m)
    have h₁ := congrArg₂ (· ≫ ·) e₁
      (congrArg₂ (· ≫ ·) (e w ((restrictedAct ht).app _ (x, y)) m) e₂)
    have h₂ := congrArg₂ (· ≫ ·) (e ((restrictedAct ht).app _ (w, x)) y m)
      (e w x ((restrictedAct ha).app _ (y, m)))
    exact comp_comp_eq_of_map (hoInclusion P)
      ((h₁.trans (h.pentagon w.1 x.1 y.1 m.1)).trans h₂.symm)
  triangle x m := by
    let u : (InfinityCat.fullSubcomplex C S : SSet.{u}) _⦋0⦌ := ⟨unit, hu⟩
    let l : SSet.Homotopy (lift (const u) (𝟙 _) ≫ restrictedAct ha) (𝟙 _) :=
      restrictedHomotopy actUnitor (InfinityCat.fullSubcomplex M P).ι rfl rfl
    let r : SSet.Homotopy (lift (𝟙 _) (const u) ≫ restrictedAct ht) (𝟙 _) :=
      restrictedHomotopy rightUnitor (InfinityCat.fullSubcomplex C S).ι rfl rfl
    have e := hoInclusion_map_edgeClass _
      (edge_component_restrictedAssociator actAssociator ht ha x
        ((const u : (InfinityCat.fullSubcomplex M P : SSet.{u}) ⟶ _).app _ m) m)
    have e₁ := hoInclusion_map_mapClass ha (.id x) (l.component m) (e' := .id x.1)
      (f' := actUnitor.component m.1) rfl (edge_component_restrictedHomotopy actUnitor _ _ _ m)
    have e₂ := hoInclusion_map_mapClass ha (r.component x) (.id m)
      (e' := rightUnitor.component x.1) (f' := .id m.1)
      (edge_component_restrictedHomotopy rightUnitor _ _ _ x) rfl
    have h₁ := congrArg₂ (· ≫ ·) e e₁
    exact (hoInclusion P).map_injective (((hoInclusion P).map_comp _ _).trans
      ((h₁.trans (h.triangle x.1 m.1)).trans e₂.symm))

variable [Quasicategory C] (μ : MonoidalData C) (hu : μ.unit ∈ S)
  (ht : ∀ x ∈ S, ∀ y ∈ S, μ.tensor.app (op ⦋0⦌) (x, y) ∈ S)

/-- **The restriction of a tensor product** to a full subcategory. -/
abbrev restrictedMonoidalData : MonoidalData (InfinityCat.fullSubcomplex C S : SSet.{u}) where
  tensor := restrictedAct ht
  unit := ⟨μ.unit, (vertex_mem_fullSubcomplex_iff _).2 hu⟩
  associator := restrictedAssociator μ.associator ht ht
  leftUnitor := restrictedHomotopy μ.leftUnitor (InfinityCat.fullSubcomplex C S).ι rfl rfl
  rightUnitor := restrictedHomotopy μ.rightUnitor (InfinityCat.fullSubcomplex C S).ι rfl rfl
  invertible := ⟨componentwiseInvertible_restrictedHomotopy μ.invertible.1 _ _ _,
    componentwiseInvertible_restrictedHomotopy μ.invertible.2.1 _ _ _,
    componentwiseInvertible_restrictedHomotopy μ.invertible.2.2 _ _ _⟩
  coherent := isCoherent_restrictedAct μ.coherent _ ht ht

/-- **The restriction of an action** to full subcategories. -/
def restrictedAction [Quasicategory M] (A : μ.LeftAction M)
    (ha : ∀ x ∈ S, ∀ m ∈ P, A.act.app (op ⦋0⦌) (x, m) ∈ P) :
    (restrictedMonoidalData μ hu ht).LeftAction (InfinityCat.fullSubcomplex M P : SSet.{u}) where
  act := restrictedAct ha
  associator := restrictedAssociator A.associator ht ha
  unitor := restrictedHomotopy A.unitor (InfinityCat.fullSubcomplex M P).ι rfl rfl
  invertible := ⟨componentwiseInvertible_restrictedHomotopy A.invertible.1 _ _ _,
    componentwiseInvertible_restrictedHomotopy A.invertible.2 _ _ _⟩
  coherent := isCoherent_restrictedAct A.coherent _ ht ha

end Data

end ComplementaryLemmas
