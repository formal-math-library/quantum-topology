import Canon.Lemmas.CategoryTheory.RightAdjointCoproducts
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.CategoryTheory.Triangulated.TStructureComap

/-!
# The functor to modules on objects with prescribed support

Let `Ψ : C ⥤ D` be exact and preserve coproducts, let `G` be a compact family in `C` and let `a`
be a member of `localizing G` from which `Ψ` is bijective on maps into `localizing G` and whose
image detects `D`. Then the restriction of `Ψ` to `localizing G` has a fully faithful right
adjoint, along which t-structures of `D` pull back. If moreover `a` alone detects `localizing G`,
the restriction is an equivalence.

For ind-coherent sheaves with prescribed singular support `G` is the coherent ones with that
support and `a` is the structure sheaf, which has support in the zero section.

## Main results

* `CategoryTheory.Triangulated.RestrictedPsi.exists_rightAdjoint`: the fully faithful adjoint.
* `CategoryTheory.Triangulated.RestrictedPsi.isEquivalence`: the case of the zero section.
-/

universe w v u u'

namespace CategoryTheory.Triangulated.RestrictedPsi

open Category Limits Pretriangulated CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [LocallySmall.{w} D]
  (Ψ : C ⥤ D) [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Ψ]
  {ι : Type w} (G : ι → C) (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  {a : C} (ha : localizing G a)
  (hbij : ∀ (n : ℤ) (X : C), localizing G X →
    Function.Bijective (Ψ.map : (a⟦n⟧ ⟶ X) → _))
  (hdet : ∀ Z : D, (∀ (n : ℤ) (f : Ψ.obj (a⟦n⟧) ⟶ Z), f = 0) → IsZero Z)

include hG ha hbij hdet in
/-- The restriction has a fully faithful right adjoint. -/
theorem exists_rightAdjoint :
    ∃ (R : D ⥤ (localizing G).FullSubcategory) (adj : (localizing G).ι ⋙ Ψ ⊣ R),
      R.Full ∧ R.Faithful ∧ IsIso adj.counit := by
  have hι : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (localizing G).ι :=
    fun J => inferInstance
  let G' : ι → (localizing G).FullSubcategory := fun i => ⟨G i, localizing_mem G i⟩
  have hG' : ∀ i, factorsFiniteSums.{w} (localizing G).FullSubcategory (G' i) := fun i =>
    factorsFiniteSums_of_fullyFaithful (F := (localizing G).ι) (hG i)
  have hdet' : ∀ Z : (localizing G).FullSubcategory,
      (∀ (i : ι) (n : ℤ) (f : (G' i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z := fun Z hZ =>
    isZero_of_localizing G Z fun i n f => by
      have := congrArg (fun k => ((localizing G).ι.commShiftIso n).inv.app (G' i) ≫
        (localizing G).ι.map k) (hZ i n ((localizing G).fullyFaithfulι.preimage
          (((localizing G).ι.commShiftIso n).hom.app (G' i) ≫ f)))
      simpa using this
  have : ((localizing G).ι ⋙ Ψ).IsLeftAdjoint :=
    isLeftAdjoint_of_compact_generators G' hG' hdet'
  let adj := Adjunction.ofIsLeftAdjoint ((localizing G).ι ⋙ Ψ)
  let s : ℤ → (localizing G).FullSubcategory := fun n => ⟨a⟦n⟧, (localizing G).le_shift n _ ha⟩
  let S : ObjectProperty D := fun X => ∃ n : ℤ, Nonempty (X ≅ Ψ.obj (a⟦n⟧))
  have hcounit : IsIso adj.counit := by
    refine adj.isIso_counit_of_bijective_map s (fun n X => ?_) fun X Y φ hφ => ?_
    · exact (hbij n X.obj X.property).comp
        ⟨fun k k' h => ObjectProperty.hom_ext _ h, fun k => ⟨ObjectProperty.homMk k, rfl⟩⟩
    refine Pretriangulated.isIso_of_bijective_on_generators S (fun X m ⟨n, ⟨e⟩⟩ => ⟨n + m,
      ⟨(shiftFunctor D m).mapIso e ≪≫ ((Ψ.commShiftIso m).app _).symm ≪≫
        Ψ.mapIso ((shiftFunctorAdd C n m).app a).symm⟩⟩)
      (fun Z hZ => hdet Z fun n f => hZ _ ⟨n, ⟨Iso.refl _⟩⟩ f) φ fun X ⟨n, ⟨e⟩⟩ => ?_
    have h : (fun f : X ⟶ _ => f ≫ φ) = (fun g => e.hom ≫ g) ∘
        (fun g : Ψ.obj (a⟦n⟧) ⟶ _ => g ≫ φ) ∘ fun f => e.inv ≫ f := by
      funext f
      simp
    rw [h]
    exact ((e.symm.homCongr (Iso.refl _)).bijective.comp
      ((hφ n).comp (e.homCongr (Iso.refl _)).bijective)) |> fun hb => by
        convert hb using 1
        funext f
        simp [Iso.homCongr]
  exact ⟨_, adj, adj.fullyFaithfulROfIsIsoCounit.full, adj.fullyFaithfulROfIsIsoCounit.faithful,
    hcounit⟩

include hG ha hbij hdet in
/-- If the object detects the subcategory, the restriction is an equivalence. -/
theorem isEquivalence
    (hadet : ∀ X : C, localizing G X → (∀ (n : ℤ) (f : a⟦n⟧ ⟶ X), f = 0) → IsZero X) :
    ((localizing G).ι ⋙ Ψ).IsEquivalence := by
  obtain ⟨R, adj, hRf, hRfa, hc⟩ := exists_rightAdjoint Ψ G hG ha hbij hdet
  have hunit : ∀ X, IsIso (adj.unit.app X) := by
    intro X
    obtain ⟨Z, p, δ, hT⟩ := distinguished_cocone_triangle (adj.unit.app X)
    have : IsIso (((localizing G).ι ⋙ Ψ).map (adj.unit.app X)) :=
      ⟨adj.counit.app _, adj.left_triangle_components X, by
        have h₁ := adj.left_triangle_components X
        rw [← IsIso.eq_comp_inv, id_comp] at h₁
        rw [h₁]
        exact IsIso.hom_inv_id _⟩
    have hΨZ : IsZero (Ψ.obj Z.obj) :=
      (Triangle.isZero₃_iff_isIso₁ _ (((localizing G).ι ⋙ Ψ).map_distinguished _ hT)).2 this
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((IsZero.iff_id_eq_zero Z).2
      (ObjectProperty.hom_ext _ ((hadet Z.obj Z.property fun n f => ?_).eq_of_src _ _)))
    exact (hbij n Z.obj Z.property).1 (hΨZ.eq_of_tgt _ _)
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact adj.toEquivalence.isEquivalence_functor

end CategoryTheory.Triangulated.RestrictedPsi
