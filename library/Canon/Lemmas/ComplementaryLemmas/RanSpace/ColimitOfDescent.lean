import Canon.Lemmas.ComplementaryLemmas.RanSpace.ColimitOfSections
import Canon.Lemmas.ComplementaryLemmas.RanSpace.RestrictionFamily
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The colimit of a diagram of restrictions with descent

Let `D` be a diagram of presentable infinity-categories over a small category whose maps, read as
restrictions, have left adjoints, and let `β` be a cone on `D` whose point `C` is the limit: the map
from `C` to the Cartesian sections of the family of `D` is an equivalence.  Then `C` is the colimit
of the left adjoints in `Pr^L`.  The insertions are left adjoint to the components of `β`, and every
object `x` of `C` is the colimit of the insertions of its restrictions `β_i x` (Lurie, *Higher topos
theory*, Corollary 5.5.3.4 and Theorem 5.5.3.18).

## Main results

* `ComplementaryLemmas.RestrictionFamily.exists_colimit_of_descent`: the colimit and its description.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas.RestrictionFamily

open InfinityCat InfinityCat.Monadicity LanglandsStatement

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

variable {I : Type w} [SmallCategory I] {D : I ⥤ SSet.{w}}

/-- Maps into the base are determined by their values on edges. -/
theorem base_hom_ext {Z : SSet.{w}} {f g : Z ⟶ (nerve I).op}
    (h : ∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) : f = g := by
  refine opEquivalence.fullyFaithfulFunctor.map_injective
    ((cancel_mono (opFunctorCompOpFunctorIso.hom.app (nerve I))).1
      (nerve_hom_ext_of_edges fun z => ?_))
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  exact congrArg (fun x => (opFunctorCompOpFunctorIso.hom.app (nerve I)).app _
    (opObjEquiv.symm x)) (h z)

/-- The transports of the family have right adjoints. -/
theorem hasRightAdjointTransport_proj (hD : ∀ i, Quasicategory (D.obj i))
    (hp : IsCoCartesianFibration (restrictionFamily.proj D)) :
    HasRightAdjointTransport (restrictionFamily.proj D) := fun s t f => by
  have := innerFibration_proj hD
  obtain ⟨T, hT⟩ := hp.exists_isAssociatedFunctor f
  obtain ⟨G, a⟩ := exists_adjunction_associatedFunctor f (quasicategory_fibre _ s)
    (quasicategory_fibre _ t) T hT fun y hy =>
      exists_cartesian_edge hD y f.edge (f.tgt_eq.trans hy.symm)
  exact ⟨_, _, T, G, hT, a⟩

/-- An equivalence is the right adjoint of an adjunction with invertible unit and counit. -/
theorem exists_adjunction_of_isEquivalence {C E : SSet.QCat.{w}} {Ψ : C ⟶ E}
    (hΨ : InfinityCat.IsEquivalence Ψ.hom) :
    ∃ (Φ : E ⟶ C) (a : Bicategory.Adjunction Φ Ψ), InfinityCat.IsEquivalence Φ.hom ∧
      AreNaturallyEquivalent (Φ.hom ≫ Ψ.hom) (𝟙 _) ∧ IsIso a.unit ∧ IsIso a.counit := by
  obtain ⟨hC, hE, G, h₁, h₂⟩ := hΨ
  let Φ : E ⟶ C := ObjectProperty.homMk G
  obtain ⟨η⟩ := nonempty_iso_of_areNaturallyEquivalent (f := 𝟙 C) (g := Ψ ≫ Φ) h₁
  obtain ⟨ε⟩ := nonempty_iso_of_areNaturallyEquivalent (f := Φ ≫ Ψ) (g := 𝟙 E) h₂
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  exact ⟨Φ, ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩,
    ⟨hE, hC, Ψ.hom, h₂.symm, h₁.symm⟩, h₂, e.unit.isIso_hom, e.counit.isIso_hom⟩

/-- The values of the sections of a cone are the components of the cone. -/
theorem comp_cartesianSectionsValue {C : SSet.{w}} {β : (Functor.const _).obj C ⟶ D}
    {κ : C ⟶ cartesianSections (restrictionFamily.proj D)}
    (hκ : κ ▷ _ ≫ cartesianSectionsEval _ = restrictionFamilyCone β) (i : I)
    {e : D.obj i ⟶ fibre (restrictionFamily.proj D) (opObjEquiv.symm (objVertex i))}
    (he : e ≫ (fibre (restrictionFamily.proj D) _).ι = value D i) :
    κ ≫ cartesianSectionsValue _ (opObjEquiv.symm (objVertex i)) = β.app i ≫ e := by
  rw [← cancel_mono (fibre (restrictionFamily.proj D) _).ι, Category.assoc, Category.assoc, he,
    cartesianSectionsValue_ι, ← cone_value, ← hκ, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [comp_const]

/-- A transformation that exhibits every object of `E` as a colimit, natural in the object,
restricts along every map to `E`. -/
theorem exists_isColimitCocone_comp {B C E R : SSet.{w}} (κ : C ⟶ E) {v : B ⊗ E ⟶ R} {j : R ⟶ E}
    {h : (B ⊗ E) ⊗ Δ[1] ⟶ E} (h₀ : ι₀ ≫ h = v ≫ j) (h₁ : ι₁ ≫ h = snd _ _)
    (hc : ∀ x, IsColimitCocone (lift (𝟙 B) (SSet.const x) ▷ Δ[1] ≫ h) x) :
    ∃ h' : (C ⊗ B) ⊗ Δ[1] ⟶ E, ι₀ ≫ h' = (κ ▷ B ≫ lift (snd _ _) (fst _ _) ≫ v) ≫ j ∧
      ι₁ ≫ h' = fst _ _ ≫ κ ∧ ∀ x,
        IsColimitCocone (lift (SSet.const x) (𝟙 B) ▷ Δ[1] ≫ h') (κ.app _ x) := by
  refine ⟨(κ ▷ B ≫ lift (snd _ _) (fst _ _)) ▷ Δ[1] ≫ h, ?_, ?_, fun x => ?_⟩
  · rw [ι₀_comp_assoc, h₀, Category.assoc, Category.assoc, Category.assoc]
  · rw [ι₁_comp_assoc, h₁, Category.assoc, lift_snd, whiskerRight_fst]
  · have hx : lift (SSet.const x) (𝟙 B) ≫ κ ▷ B ≫ lift (snd _ _) (fst _ _) =
        lift (𝟙 B) (SSet.const (κ.app _ x)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [const_comp])
    rw [← comp_whiskerRight_assoc, hx]
    exact hc _

/-- **The colimit of a diagram with descent.**  If the restrictions have left adjoints and the point
`C` of the cone `β` is the limit of the diagram, the infinity-category of the Cartesian sections of
its family, then `C` is, by an equivalence `Ψ`, the colimit of the diagram in `Pr^L` along these
left adjoints; the insertions into it are left adjoint to the components of `β`; and each object `x`
is, naturally in `x`, the colimit of the insertions of its restrictions `β_i x`. -/
theorem exists_colimit_of_descent (hI : ∀ n, Small.{v} ((nerve I).op.obj n))
    (hD : ∀ i, Quasicategory (D.obj i)) (hP : ∀ i, InfinityCat.IsPresentable.{v} (D.obj i))
    (hl : ∀ {i j : I} (f : i ⟶ j), ∃ l : (⟨D.obj j, hD j⟩ : SSet.QCat.{w}) ⟶ ⟨D.obj i, hD i⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (D.map f))))
    {C : SSet.QCat.{w}} (hC : InfinityCat.IsPresentable.{v} C.obj)
    (β : (Functor.const _).obj C.obj ⟶ D)
    (hβ : ∀ i, ∃ l : (⟨D.obj i, hD i⟩ : SSet.QCat.{w}) ⟶ C,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (β.app i))))
    (κ : C.obj ⟶ cartesianSections (restrictionFamily.proj D)) (hκe : InfinityCat.IsEquivalence κ)
    (hκ : κ ▷ _ ≫ cartesianSectionsEval _ = restrictionFamilyCone β) :
    ∃ (colim : SSet.QCat.{w}) (cocone : restrictionFamily D ⟶ colim.obj) (Φ : colim ⟶ C)
      (Ψ : C ⟶ colim), IsFamilyColimit.{v} (restrictionFamily.proj D) cocone ∧
      (∃ a : Bicategory.Adjunction Φ Ψ, IsIso a.unit ∧ IsIso a.counit) ∧
      (∀ i, Nonempty (Bicategory.Adjunction
        ((ObjectProperty.homMk (value D i ≫ cocone) : (⟨D.obj i, hD i⟩ : SSet.QCat.{w}) ⟶ colim) ≫
          Φ) (ObjectProperty.homMk (β.app i)))) ∧
      ∃ h : (C.obj ⊗ (nerve I).op) ⊗ Δ[1] ⟶ colim.obj,
        ι₀ ≫ h = restrictionFamilyCone β ≫ cocone ∧ ι₁ ≫ h = fst _ _ ≫ Ψ.hom ∧
        ∀ x : C.obj _⦋0⦌,
          IsColimitCocone (lift (SSet.const x) (𝟙 _) ▷ Δ[1] ≫ h) (Ψ.hom.app _ x) := by
  have hB : Quasicategory (nerve I).op := SSet.JoyalHorn.quasicategory_op
  have := innerFibration_proj hD
  have hp := isCoCartesianFibration_proj hD hl
  let S : SSet.QCat.{w} := ⟨(nerve I).op, hB⟩
  let R : SSet.QCat.{w} := ⟨restrictionFamily D,
    quasicategory_of_innerFibration (restrictionFamily.proj D)⟩
  let p : R.obj ⟶ S.obj := restrictionFamily.proj D
  let Ψ : C ⟶ cartesianSectionsQCat p := ObjectProperty.homMk κ
  obtain ⟨Φ, a, hΦ, hΦκ, ha⟩ := exists_adjunction_of_isEquivalence (Ψ := Ψ) hκe
  have hfq := fun s => quasicategory_fibre p s
  obtain ⟨j, hj, hja, h, h₀, h₁, hc⟩ := exists_isFamilyColimit_sections.{v} (p := p)
    (fun _ _ _ => base_hom_ext) hI hp (fun s => by
      obtain ⟨i, rfl⟩ := exists_eq_objVertex s
      obtain ⟨e, -⟩ := exists_iso_fibre D i
      exact ⟨hfq _, (isEquivalence_of_isIso e.hom).isPresentable_iff.1 (hP i)⟩)
    (fun s t f T hT => preservesSmallColimits_transport hD s t f T hT)
    (hasRightAdjointTransport_proj hD hp) (hκe.isPresentable_iff.1 hC) fun s => by
      obtain ⟨i, rfl⟩ := exists_eq_objVertex s
      obtain ⟨e, he⟩ := exists_iso_fibre D i
      obtain ⟨l, ⟨b⟩⟩ := hβ i
      have := hD i
      have hv : κ ≫ cartesianSectionsValue p _ ≫ e.inv = β.app i := by
        rw [← Category.assoc, comp_cartesianSectionsValue hκ i he, Category.assoc, e.hom_inv_id,
          Category.comp_id]
      obtain ⟨L, hL⟩ := exists_leftAdjoint_of_equivalence
        (C := cartesianSectionsQCat p) (D := ⟨_, hfq (opObjEquiv.symm (objVertex i))⟩)
        (ObjectProperty.homMk (cartesianSectionsValue p _)) b (ΦC := Φ)
        (ΦD := ObjectProperty.homMk e.inv) hΦ (isEquivalence_of_isIso e.inv)
        (cast (congrArg₂ AreNaturallyEquivalent (Category.id_comp _)
          ((Category.assoc _ _ _).trans (congrArg (Φ.hom ≫ ·) hv)))
          (hΦκ.comp_right (cartesianSectionsValue p _ ≫ e.inv)).symm)
      exact ⟨_, L, hL⟩
  have hs := exists_isColimitCocone_comp κ h₀ h₁ hc
  rw [← cartesianSectionsEval, hκ] at hs
  refine ⟨_, j.hom, Φ, Ψ, hj, ⟨a, ha⟩, fun i => ?_, hs⟩
  · obtain ⟨e, he⟩ := exists_iso_fibre D i
    obtain ⟨b⟩ := hja (opObjEquiv.symm (objVertex i)) (hfq _)
    obtain ⟨b⟩ := (Adjunction.ofIso (C := ⟨D.obj i, hD i⟩) (D := ⟨_, hfq _⟩)
      (ObjectProperty.homMk e.hom) (ObjectProperty.homMk e.inv) e.hom_inv_id
        e.inv_hom_id).nonempty_comp b
    obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨b⟩
    refine ⟨cast (congrArg₂ Bicategory.Adjunction (congrArg (· ≫ Φ) (ObjectProperty.hom_ext _ ?_))
      (ObjectProperty.hom_ext _ ?_)) (b.comp a)⟩
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j.hom) he)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv)
        (comp_cartesianSectionsValue hκ i he)).trans (by simp))

end ComplementaryLemmas.RestrictionFamily
