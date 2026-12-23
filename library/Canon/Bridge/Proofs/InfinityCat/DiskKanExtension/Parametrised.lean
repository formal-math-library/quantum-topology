/-
Left Kan extensions over split slices with a parameter.
-/
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Underlying
import Canon.HomologyTheories.Proofs.Parametrised.ExtensionComparison
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.HomologyTheories.Proofs.Parametrised.SliceProduct

/-!
# Extensions over split slices with a parameter

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration, `P` a property of its vertices kept by
coCartesian lifts whose slices split into good shapes, and `C` a quasicategory of parameters.  A
family of maps on the vertices with the property, each keeping coCartesian edges, extends to a
family on `X` by colimits: the slice over `(x, c)` has the slice over `x`, put at `c`, as a right
anodyne part.  With cofinal cylinders at the maps to `⟨1⟩` the members of the extended family are
symmetric monoidal left Kan extensions.

See more: Lurie, *Higher algebra*, Proposition 3.1.3.20; *Higher topos theory*, 4.3.2.15.

## Main definitions and results

* `InfinityCat.DiskKanExtension.partAt`: the part on the property, put at a parameter.
* `InfinityCat.DiskKanExtension.exists_isColimitCylinder_slice_prod`
* `InfinityCat.DiskKanExtension.exists_parametrised_extension`
* `InfinityCat.DiskKanExtension.isSymMonFunctor_atVertex_of_extension`
* `InfinityCat.DiskKanExtension.isLeftKanExtendedAt_atVertex_of_extension`
* `InfinityCat.DiskKanExtension.exists_symMon_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon (SegalGamma)
open Canon.RelativeExtension
open FactorizationHomology.Bridge (HasSectionColimit exists_transformation_of_extension)

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {X C V : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{u}}

variable (P) in
/-- The part of `X` on the vertices with a property, put at a parameter. -/
def partAt (c : C _⦋0⦌) : (X.fullSubcomplex_o P : SSet.{u}) ⟶
    ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u}) :=
  atVertex c ≫ (fullSubcomplexProdIso P).inv

/-- The part put at a parameter is included as the part followed by `x ↦ (x, c)`. -/
theorem partAt_ι (c : C _⦋0⦌) :
    partAt P c ≫ ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι =
      (X.fullSubcomplex_o P).ι ≫ atVertex c :=
  rfl

/-- A section over the part of the product, at a parameter at which it keeps coCartesian edges,
has colimits on the split slices. -/
theorem exists_isColimitCylinder_slice_prod (hq : IsSymmetricMonoidal q)
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    {x : X _⦋0⦌} (hx : SplitsInto π P Q x) (c : C _⦋0⦌)
    (l : ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u}) ⟶ elements q)
    (hl : l ≫ elementsBase q = ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ fst X C ≫ π)
    (hA : ∀ e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌, IsCoCartesianEdge π e.1 →
      IsCoCartesianEdge q ((partAt P c ≫ l ≫ elementsToTotal q).app _ e)) :
    ∃ (k : (slice (prodVertices P C) ((x, c) : (X ⊗ C) _⦋0⦌) : SSet.{u}) ⊗ Δ[1] ⟶
        (straighten q).obj (FinPtd.ofSegal.obj
          (vertexObj ((fst X C ≫ π) ≫ toSegalNerve) ((x, c) : (X ⊗ C) _⦋0⦌))))
      (z : ((straighten q).obj (FinPtd.ofSegal.obj
        (vertexObj ((fst X C ≫ π) ≫ toSegalNerve) ((x, c) : (X ⊗ C) _⦋0⦌)))) _⦋0⦌),
      ι₀ ≫ k = sliceDiagram _ (liftPartialSection (fst X C ≫ π) l hl) (x, c) (𝟙 _) ∧
        ∀ (a : SegalGamma)
          (h : vertexObj ((fst X C ≫ π) ≫ toSegalNerve) ((x, c) : (X ⊗ C) _⦋0⦌) ⟶ a),
          IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
            (((straighten q).map (FinPtd.ofSegal.map h)).app _ z) := by
  have hG : ∀ i, Quasicategory ((straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have hlc : (partAt P c ≫ l) ≫ elementsBase q = (X.fullSubcomplex_o P).ι ≫ π :=
    (Category.assoc _ _ _).trans (congrArg (partAt P c ≫ ·) hl)
  have e : sliceAt P x c ≫
      sliceDiagram _ (liftPartialSection (fst X C ≫ π) l hl) (x, c) (𝟙 _) =
      sliceDiagram _ (liftPartialSection π (partAt P c ≫ l) hlc) x (𝟙 _) :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
      refine Eq.trans (b := (liftPartialSection (fst X C ≫ π) l hl).val _
        ((overPush (p := (fst X C ≫ π) ≫ toSegalNerve) (atVertex c) _).app m
          ((sliceOver (π ≫ toSegalNerve) (𝟙 _)).app m σ))
        ((partAt P c).app m ⟨_, forget_mem P σ⟩).2)
        ((PartialSection.val_congr (liftPartialSection (fst X C ≫ π) l hl)
          (x := (sliceOver ((fst X C ≫ π) ≫ toSegalNerve) (𝟙 _)).app m ((sliceAt P x c).app m σ))
          ?_ (forget_mem (prodVertices P C) _) _)) rfl
      refine Eq.trans ?_ (NatTrans.naturality_apply
        (overPush (p := (fst X C ≫ π) ≫ toSegalNerve) (atVertex c) _) _ _).symm
      refine congrArg
        ((Canon.RelativeExtension.over ((fst X C ≫ π) ≫ toSegalNerve) _ : SSet.{u}).map _) ?_
      have key : ∀ (y y' : (X ⊗ C).obj (op ⦋m.unop.len + 1⦌)) (_ : y = y') (b : SegalGamma)
          (h : (baseChain ((fst X C ≫ π) ≫ toSegalNerve) y).obj (Fin.last _) = b)
          (h' : (baseChain ((fst X C ≫ π) ≫ toSegalNerve) y').obj (Fin.last _) = b),
          mk ((fst X C ≫ π) ≫ toSegalNerve) (m := op ⦋m.unop.len + 1⦌) y (eqToHom h ≫ 𝟙 b) =
            mk ((fst X C ≫ π) ≫ toSegalNerve) (m := op ⦋m.unop.len + 1⦌) y'
              (eqToHom h' ≫ 𝟙 b) := by
        rintro _ _ rfl b h h'
        rfl
      exact key _ _ (sliceAt_val_eq_app P x c σ) _ _ _
  obtain ⟨k', z, hk', hc⟩ := exists_isColimitCylinder_slice (C := symmetricMonoidal hq)
    (Φ := liftPartialSection π (partAt P c ≫ l) hlc) hQ hQc
    (invertsCoCartesian_liftPartialSection hq hA _ hlc (Category.assoc _ _ _)) hx
    (rightAnodyne_fibre_slicePart hπ (fun v ↦ isCoCartesianEdge_σ_zero hπ.1 v) hP)
  have hr := rightAnodyne_sliceAt P x c
  have : Mono (sliceAt P x c) := rightAnodyne_le_monomorphisms _ hr
  have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj
      (vertexObj ((fst X C ≫ π) ≫ toSegalNerve) ((x, c) : (X ⊗ C) _⦋0⦌))) := hG _
  obtain ⟨H, eH, -⟩ := (hc _ (𝟙 _)).exists_homotopy
  have h₁ : ι₁ ≫ k' = SSet.const z := by
    have := eH ▸ H.h₁
    simpa using this
  obtain ⟨k, hk, hk₁, hkk⟩ := exists_cylinder_extension_rightAnodyne _ hr
    (sliceDiagram _ (liftPartialSection (fst X C ≫ π) l hl) (x, c) (𝟙 _))
    (hk'.trans e.symm) h₁
  refine ⟨k, z, hk, fun a h ↦ ?_⟩
  have : Quasicategory ((straighten q).obj (FinPtd.ofSegal.obj a)) := hG _
  refine (IsColimitCylinder.precomp_iff_rightAnodyne
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hk₁).trans (SSet.const_comp _ _)))
    _ hr).1 ?_
  exact (congrArg (fun f ↦ IsColimitCylinder f _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (straighten q).map (FinPtd.ofSegal.map h)) hkk))).mpr (hc a h)

/-- A family of maps on the vertices with a property, each keeping coCartesian edges, extends to
the product with the parameters by colimits on the split slices. -/
theorem exists_parametrised_extension [Quasicategory C] (hq : IsSymmetricMonoidal q)
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (g₀ : ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u}) ⟶ V)
    (hg₀ : g₀ ≫ q = ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ fst X C ≫ π)
    (hA : ∀ (c : C _⦋0⦌) (e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌), IsCoCartesianEdge π e.1 →
      IsCoCartesianEdge q ((partAt P c ≫ g₀).app _ e)) :
    ∃ (l : ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u}) ⟶ elements q)
      (hl : l ≫ elementsBase q =
        ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ fst X C ≫ π)
      (Φ : PartialSection ((fst X C ≫ π) ≫ toSegalNerve)
        (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ ↦ True)
      (g : X ⊗ C ⟶ elements q),
      (∀ (a : SegalGamma) {m : SimplexCategoryᵒᵖ}
        (y : (Canon.RelativeExtension.over ((fst X C ≫ π) ≫ toSegalNerve) a : SSet.{u}).obj m)
        (h : under y ∈ ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).obj m),
          Φ.val a y trivial = (liftPartialSection (fst X C ≫ π) l hl).val a y h) ∧
      (∀ z : (X ⊗ C) _⦋0⦌, ¬ prodVertices P C z → ∀ (a : SegalGamma)
        (h : vertexObj ((fst X C ≫ π) ≫ toSegalNerve) z ⟶ a),
        IsColimitCylinder (sliceCocone _ (P := prodVertices P C) Φ z h) (vertexValue _ Φ z h)) ∧
      (g ≫ elementsToTotal q) ≫ q = fst X C ≫ π ∧
      AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
        (g ≫ elementsToRelativeNerve q) (mapOfSection Φ) ∧
      AreNaturallyEquivalentOver q
        (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ g ≫ elementsToTotal q) g₀ := by
  have := hπ.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  have : Quasicategory (X ⊗ C) := SSet.quasicategory_tensor
  exact exists_extension_over hq g₀ hg₀ fun l hl hl₀ ⟨x, c⟩ hz ↦
    exists_isColimitCylinder_slice_prod hq hπ hP hQ hQc (hsplit x hz) c l hl fun e he ↦
      hl₀.symm ▸ hA c e he

/-- A section restricted along a map with right anodyne maps of slices has colimit cocones where
the section has them, and its map is the restricted map. -/
theorem exists_restrictedSection {X' : SSet.{u}} (j : X' ⟶ X) {π' : X' ⟶ NFin.{u}}
    (hπ' : j ≫ π = π') {P' : X' _⦋0⦌ → Prop} (hjP : ∀ v, P' v → P (j.app _ v)) [Mono j]
    (hj : ∀ x, rightAnodyne (sliceRestrict j hjP x)) (hq : IsSymmetricMonoidal q)
    (Ψ : PartialSection (π ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
      fun {_} _ ↦ True) :
    ∃ Ψ' : PartialSection (π' ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
        fun {_} _ ↦ True,
      mapOfSection Ψ' = j ≫ mapOfSection Ψ ∧
      ∀ x : X' _⦋0⦌, (∀ (a : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) (j.app _ x) ⟶ a),
          IsColimitCylinder (sliceCocone _ (P := P) Ψ (j.app _ x) h) (vertexValue _ Ψ _ h)) →
        ∀ (a : SegalGamma) (h : vertexObj (π' ≫ toSegalNerve) x ⟶ a),
          IsColimitCylinder (sliceCocone _ (P := P') Ψ' x h) (vertexValue _ Ψ' x h) := by
  subst hπ'
  refine ⟨restrictSection (p := π ≫ toSegalNerve) j Ψ, ?_, fun x hx a h ↦ ?_⟩
  · refine Eq.trans (congrArg (· ≫ (segalReindexIso (straighten q)).hom) ?_) (Category.assoc _ _ _)
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine Canon.RelativeNerve.Simplex.ext rfl (Function.hfunext rfl fun i i' e ↦ ?_)
    obtain rfl : i = i' := eq_of_heq e
    refine heq_of_eq (PartialSection.val_congr Ψ ?_ trivial trivial)
    have key : ∀ {y y' : X.obj (op ⦋(i : ℕ)⦌)} (_ : y = y') (b : SegalGamma)
        (h : (baseChain (π ≫ toSegalNerve) y).obj (Fin.last (i : ℕ)) = b)
        (h' : (baseChain (π ≫ toSegalNerve) y').obj (Fin.last (i : ℕ)) = b),
        mk (π ≫ toSegalNerve) (m := op ⦋(i : ℕ)⦌) y (eqToHom h) =
          mk (π ≫ toSegalNerve) (m := op ⦋(i : ℕ)⦌) y' (eqToHom h') := by
      rintro y _ rfl b h h'
      rfl
    exact key (NatTrans.naturality_apply j _ σ) _ _ _
  have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj a) :=
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := mono_sliceRestrict j hjP x
  exact (isColimitCylinder_sliceCocone_restrictSection_iff (p := π ≫ toSegalNerve) j hjP Ψ x h
    (hj x)).2 (hx a h)

variable {Φ : PartialSection ((fst X C ≫ π) ≫ toSegalNerve)
    (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ ↦ True}
  (hΦc : ∀ z : (X ⊗ C) _⦋0⦌, ¬ prodVertices P C z → ∀ (a : SegalGamma)
    (h : vertexObj ((fst X C ≫ π) ≫ toSegalNerve) z ⟶ a),
    IsColimitCylinder (sliceCocone _ (P := prodVertices P C) Φ z h) (vertexValue _ Φ z h))
  {g : X ⊗ C ⟶ elements q}
  (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
    (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))

include hΦc hg in
/-- A member of an extended family is a symmetric monoidal functor when it keeps coCartesian
edges on the part and the maps to `⟨1⟩` have cofinal cylinders. -/
theorem isSymMonFunctor_atVertex_of_extension (hq : IsSymmetricMonoidal q)
    (hπ : IsCoCartesianFibration π) (hgq : (g ≫ elementsToTotal q) ≫ q = fst X C ≫ π)
    (c : C _⦋0⦌)
    (hA : ∀ e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌, IsCoCartesianEdge π e.1 →
      IsCoCartesianEdge q
        (((X.fullSubcomplex_o P).ι ≫ atVertex c ≫ g ≫ elementsToTotal q).app _ e))
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e) :
    IsSymMonFunctor π q (atVertex c ≫ g ≫ elementsToTotal q) := by
  have hG : ∀ i, Quasicategory ((straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have : Mono (atVertex (X := X) c) := SplitMono.mono ⟨fst X C, lift_fst _ _⟩
  obtain ⟨Φc, hΦcm, hΦcc⟩ := exists_restrictedSection (π := fst X C ≫ π) (atVertex c)
    (atVertex_fst_comp c) (prodVertices_atVertex (P := P) c)
    (fun x ↦ rightAnodyne_sliceRestrict_atVertex c x) hq Φ
  have hcol : ∀ (x : X _⦋0⦌) (a : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ a),
      IsColimitCylinder (sliceCocone _ (P := P) Φc x h) (vertexValue _ Φc x h) := fun x a h ↦ by
    have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj a) := hG _
    by_cases hx : P x
    · exact isColimitCylinder_sliceCocone_of_prop Φc hx h
    exact hΦcc x (hΦc _ hx) a h
  have hgc : ((atVertex c ≫ g) ≫ elementsToTotal q) ≫ q = π := by
    rw [Category.assoc, Category.assoc, ← Category.assoc g, hgq, atVertex_fst_comp]
  have hgΦ : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      ((atVertex c ≫ g) ≫ elementsToRelativeNerve q)
      (Φc.toMap ≫ (segalReindexIso (straighten q)).hom) := by
    show AreNaturallyEquivalentOver _ _ (mapOfSection Φc)
    rw [hΦcm, Category.assoc]
    exact hg.precomp_of_quasicategory (atVertex c)
  rw [← Category.assoc]
  exact isSymMonFunctor_of_hasCofinalCylinder hπ hq hcol hgc hgΦ
    (g₀ := (X.fullSubcomplex_o P).ι ≫ atVertex c ≫ g ≫ elementsToTotal q) hA
    (AreNaturallyEquivalentOver.refl_of_quasicategory q _) hcyl

include hΦc hg in
/-- A member of an extended family is a left Kan extension from the part at every object. -/
theorem isLeftKanExtendedAt_atVertex_of_extension [hq : IsSymmetricMonoidal q]
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    (c : C _⦋0⦌) (x₀ : (underlying π : SSet.{u}) _⦋0⦌) :
    IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) (atVertex c ≫ g ≫ elementsToTotal q) x₀ := by
  have hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      fst X C ≫ π := by
    obtain ⟨-, K, -, h₁, hK, -⟩ := id hg
    refine Eq.trans ?_ (mapOfSection_base Φ)
    exact Eq.symm ((congrArg (· ≫ _) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hK).trans (ι₁_fst_assoc _ _))))
  have hbc : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫
      relativeNerveBase (straighten q) = π := by
    rw [Category.assoc, Category.assoc, ← Category.assoc g, hb]
    exact atVertex_fst_comp c
  rw [← Category.assoc]
  exact isLeftKanExtendedAt_of_hasSectionColimit hπ hP (atVertex c ≫ g) hbc x₀
    ((hasSectionColimit_atVertex_iff g hb c hbc x₀.1).2
      (hasSectionColimit_of_extension hq Φ hΦc hb hg _))

/-- A functor keeping coCartesian edges on the part receives a transformation from a symmetric
monoidal left Kan extension of its restriction, invertible on the part. -/
theorem exists_symMon_transformation [hq : IsSymmetricMonoidal q] (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e)
    {F : X ⟶ V} (hF : F ≫ q = π)
    (hA : ∀ e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌, IsCoCartesianEdge π e.1 →
      IsCoCartesianEdge q (F.app _ e.1)) :
    ∃ F₀ : X ⟶ V, IsSymMonFunctor π q F₀ ∧
      (∀ x₀, IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) F₀ x₀) ∧
      ∃ h : X ⊗ Δ[1] ⟶ V, ι₀ ≫ h = F₀ ∧ ι₁ ≫ h = F ∧ h ≫ q = fst _ _ ≫ π ∧
        ∀ x, P x → IsEquivalenceEdge_o (Edge.mk' (track h x)) := by
  have := hπ.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  let W := X.fullSubcomplex_o P
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ := exists_extension_over hq (W.ι ≫ F)
    (by rw [Category.assoc, hF]) fun l hl hl₀ x hx ↦
      exists_isColimitCylinder_slice (C := symmetricMonoidal hq) hQ hQc
        (invertsCoCartesian_liftPartialSection hq (g₀ := W.ι ≫ F) hA l hl hl₀) (hsplit x hx)
        (rightAnodyne_fibre_slicePart hπ (fun v ↦ isCoCartesianEdge_σ_zero hπ.1 v) hP)
  have hcol : ∀ (x : X _⦋0⦌) (a : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ a),
      IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h) := fun x a h ↦ by
    by_cases hx : P x
    · have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj a) :=
        quasicategory_straightenObj hq.isCoCartesianFibration _
      exact isColimitCylinder_sliceCocone_of_prop Φ hx h
    · exact hΦc x hx a h
  obtain ⟨h, h₀, h₁, hh, _, _, _, hi⟩ := exists_transformation_of_extension hq hl Φ hΦ hΦc hg hF
    ((AreNaturallyEquivalentOver.symm_of_nerve hgA).trans_of_nerve
      (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hg))
  exact ⟨g ≫ elementsToTotal q,
    isSymMonFunctor_of_hasCofinalCylinder hπ hq hcol hgq hg hA hgA hcyl,
    fun x₀ ↦ isLeftKanExtendedAt_of_extension hπ hP hcol hg x₀,
    h, h₀, h₁, hh, fun x hx ↦ hi x fun n ↦ absurd hx n⟩

end InfinityCat.DiskKanExtension
