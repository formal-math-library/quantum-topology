import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad

/-!
# Colours of the pointwise structure on functors

For a symmetric monoidal ∞-category `C` and a simplicial set `K` the colours of the pointwise
structure are the functors from `K` to `C`.

## Main definition and results

* `ComplementaryLemmas.PointwiseColours.functor`: the functor that a colour is.
* `ComplementaryLemmas.PointwiseColours.exists_functor_eq`: every functor is a colour.
* `ComplementaryLemmas.PointwiseColours.mem_fullSuboperad_iff`: the colours of a full suboperad.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  InfinityCat SSet Opposite

namespace ComplementaryLemmas.PointwiseColours

/-- The vertex of a diagram is carried to that of its composite. -/
theorem homOfVertex_map {A X Y : SSet.{u}} (q : X ⟶ Y) (w : ((ihom A).obj X) _⦋0⦌) :
    homOfVertex (((ihom A).map q).app _ w) = homOfVertex w ≫ q := by
  simp only [homOfVertex, ← yonedaEquiv_symm_comp]
  rw [uncurry_natural_right, Category.assoc]

variable (C : SymmetricMonoidalInfinityCategory.{u}) (K : SSet.{u})

/-- The pointwise structure of functors to a symmetric monoidal ∞-category is an ∞-operad. -/
theorem isInfinityOperad : IsInfinityOperad ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _) := by
  rw [Category.comp_id]
  exact Checks.SymmetricMonoidalOperad.isInfinityOperad
    (hp := (Operators.pointwise C K).isSymmetricMonoidal)

/-- The functor to the total space that an object of the pointwise structure is. -/
noncomputable def total : (pointwiseFunctorOperad C.proj K).left ⟶ (ihom K).obj C.total :=
  pullback.fst ((ihom K).map C.proj) (curry (snd K NFin.{u}))

theorem total_comp : total C K ≫ (ihom K).map C.proj =
    (pointwiseFunctorOperad C.proj K).hom ≫ curry (snd K NFin.{u}) :=
  pullback.condition

/-- The functor from `K` to `C` that a colour of the pointwise structure is. -/
noncomputable def functor :
    (underlying ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _) : SSet.{u}) ⟶
      (ihom K).obj (underlying C.proj : SSet.{u}) :=
  Subcomplex.lift ((underlying ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _)).ι ≫ total C K)
    (range_le_fibre _ (constVertex K (NFin.pt 1)) _ (by
      have h : (underlying ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _)).ι ≫
          (pointwiseFunctorOperad C.proj K).hom = SSet.const (NFin.pt 1) := by
        have h := fibre_ι_comp ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _) (NFin.pt.{u} 1)
        rwa [Category.comp_id] at h
      rw [Category.assoc, total_comp, reassoc_of% h, constVertex, ← const_comp])) ≫
    (fibreIhomIso K C.proj (NFin.pt 1)).hom

theorem functor_comp : functor C K ≫ (ihom K).map (underlying C.proj).ι =
    (underlying ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _)).ι ≫ total C K := by
  rw [functor, Category.assoc]
  erw [← fibreIhomIso_inv_ι]
  rw [Iso.hom_inv_id_assoc, Subcomplex.lift_ι]

variable {C K}

theorem homOfVertex_functor
    (c : (underlying ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _) : SSet.{u}) _⦋0⦌) :
    homOfVertex ((functor C K).app _ c) ≫ (underlying C.proj).ι =
      homOfVertex ((total C K).app _ c.1) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (functor_comp C K) (op ⦋0⦌)) c
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  rw [← homOfVertex_map, h]
  rfl

/-- Every functor from `K` to `C` is a colour of the pointwise structure. -/
theorem exists_functor_eq (F : K ⟶ (underlying C.proj : SSet.{u})) :
    ∃ c : (underlying ((pointwiseFunctorOperad C.proj K).hom ≫ 𝟙 _) : SSet.{u}) _⦋0⦌,
      homOfVertex ((functor C K).app _ c) = F := by
  let w : ((ihom K).obj (underlying C.proj : SSet.{u})) _⦋0⦌ :=
    yonedaEquiv (curry (fst K Δ[0] ≫ F))
  have hw : homOfVertex w = F := by
    rw [homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (ihom_map_fibre_ι_comp K C.proj (NFin.pt 1)) (op ⦋0⦌)) w
  rw [NatTrans.comp_app_apply, SSet.const_app_vertex] at h
  obtain ⟨v, hv, hv'⟩ := exists_app_of_isPullback (Operators.isPullback_pointwise C K) _ _ h
  refine ⟨⟨v, (vertex_mem_fibre_iff _ _ _).2 hv'⟩, (cancel_mono (underlying C.proj).ι).1 ?_⟩
  exact (homOfVertex_functor _).trans ((congrArg homOfVertex hv).trans
    ((homOfVertex_map _ w).trans (congrArg (· ≫ _) hw)))

/-- If a set of colours is closed under equivalence, the colours of the full suboperad that it spans
are those in the set. -/
theorem mem_fullSuboperad_iff {O : SSet.{u}} {p : O ⟶ NFin.{u}} [Quasicategory O]
    {D : Set (Color p)} (hD : ∀ {c d : Color p} (g : Edge (X := (underlying p : SSet.{u})) c d),
      IsInvertibleEdge g → d ∈ D → c ∈ D) (c : Color p) :
    c.1 ∈ (Published2.fullSuboperad p D).obj (op ⦋0⦌) ↔ c ∈ D := by
  have hc : p.app _ c.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 c.2
  have hρ : (NFin.rho.{u} 1 0).edge = NFin.{u}.σ 0 (NFin.pt 1) := by
    refine (congrArg (ComposableArrows.mk₁ (C := FinPtd.{u})) (funext fun j => ?_)).trans
      (nerve.σ₀_mk₀_eq (C := FinPtd.{u}) (FinPtd.of 1)).symm
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  refine (Published2.mem_fullSuboperad_iff_of_rho hD hc (c := fun _ => c)
    (e := fun _ => O.σ 0 c.1) fun i => ⟨δ_comp_σ_succ_apply (0 : Fin 1) _,
      δ_comp_σ_self_apply (0 : Fin 1) _, ?_,
        isCoCartesianEdge_σ_zero (D := FinPtd) (innerFibration_of_quasicategory_nerve _) _⟩).trans
    ⟨fun h => h 0, fun h _ => h⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (σ_naturality_apply p 0 c.1).trans ((congrArg _ hc).trans hρ.symm)

end ComplementaryLemmas.PointwiseColours
