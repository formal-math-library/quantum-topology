import Canon.Lemmas.FurtherTheory.InfinityCat.MapsOverBase
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Spaces of transformations into a family

Let `p : N ⟶ B` be an inner fibration, `c : A ⟶ N` a map over `B` and `d : A ⊗ K ⟶ N` a family of
maps over `B`, indexed by a Kan complex `K`.  The pairs of a simplex `s` of `K` and a
transformation over `B` from `c` to the member `d s` form a Kan complex.  This applies to the
spaces of functors between enriched infinity-categories, with `K` the space of maps of the spaces
of objects.

## Main results

* `ComplementaryLemmas.kanComplex_underObjects`: the arrows from a fixed object of an infinity-category
  into a family of objects.
* `ComplementaryLemmas.ClassifiesTransformations.kanComplex`: any simplicial set that classifies pairs as
  above is a Kan complex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas

/-- The arrows from a fixed object of an infinity-category into a family of objects that is indexed
by a Kan complex form a Kan complex. -/
theorem kanComplex_underObjects {X K : SSet.{u}} [Quasicategory X] [KanComplex K] (f : K ⟶ X)
    (c : X _⦋0⦌) : KanComplex (underObjects f c) := by
  have := (underObjects.leftFibrations_base f c).fibration_of_kanComplex
  exact HomotopicalAlgebra.isFibrant_of_fibration (underObjects.base f c)

variable {A B K M N : SSet.{u}} {g : A ⟶ B} {p : N ⟶ B}

/-- A simplicial set `M` *classifies transformations* from `c` into the family `d`, over `B`, if it
carries a universal pair of a simplex of `K` and a transformation: here `π` gives the simplex and
`t` the transformation. -/
structure ClassifiesTransformations (g : A ⟶ B) (p : N ⟶ B) (c : A ⟶ N) (d : A ⊗ K ⟶ N) (π : M ⟶ K)
    (t : (A ⊗ M) ⊗ Δ[1] ⟶ N) : Prop where
  source_eq : ι₀ ≫ t = fst A M ≫ c
  target_eq : ι₁ ≫ t = A ◁ π ≫ d
  over : t ≫ p = fst _ _ ≫ fst A M ≫ g
  existsUnique (n : ℕ) (s : K _⦋n⦌) (h : (A ⊗ Δ[n]) ⊗ Δ[1] ⟶ N) : ι₀ ≫ h = fst A Δ[n] ≫ c →
    ι₁ ≫ h = A ◁ yonedaEquiv.symm s ≫ d → h ≫ p = fst _ _ ≫ fst A Δ[n] ≫ g →
      ∃! m : M _⦋n⦌, π.app _ m = s ∧ (A ◁ yonedaEquiv.symm m) ▷ Δ[1] ≫ t = h

namespace ClassifiesTransformations

variable {c : A ⟶ N} {d : A ⊗ K ⟶ N} {π : M ⟶ K} {t : (A ⊗ M) ⊗ Δ[1] ⟶ N}

/-- The simplicial set of transformations is that of the objects of `K` under `c` in the
simplicial set of maps over the base. -/
theorem exists_isIso (h : ClassifiesTransformations g p c d π t) (hc : c ≫ p = g)
    (hd : d ≫ p = fst A K ≫ g) :
    ∃ φ : M ⟶ underObjects (mapOver.curry g p d hd) (vertexOfMap c hc),
      IsIso φ ∧ φ ≫ underObjects.base _ _ = π := by
  let f : K ⟶ mapOver g p := mapOver.curry g p d hd
  let H : M ⊗ Δ[1] ⟶ mapOver g p := mapOver.curry g p ((α_ A M Δ[1]).inv ≫ t) (by
    rw [Category.assoc, h.over]; rfl)
  have hH₀ : ι₀ ≫ H = SSet.const (vertexOfMap c hc) := mapOver.hom_ext _ _ (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← comp_const (stdSimplex.isTerminalObj₀.from M), ← yonedaEquiv_symm_zero,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_yonedaEquiv_symm_ev,
      whiskerLeft_fst_assoc, ← h.source_eq]
    rfl)
  have hH₁ : ι₁ ≫ H = π ≫ f := mapOver.hom_ext _ _ (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← h.target_eq]
    rfl)
  let φ : M ⟶ underObjects f (vertexOfMap c hc) := underObjects.mk π H hH₀ hH₁
  have hφ : ∀ {n : ℕ} (m : M _⦋n⦌) (y : (underObjects f (vertexOfMap c hc)) _⦋n⦌),
      φ.app _ m = y ↔ π.app _ m = (underObjects.base f _).app _ y ∧
        (A ◁ yonedaEquiv.symm m) ▷ Δ[1] ≫ t = (α_ A Δ[n] Δ[1]).hom ≫
          A ◁ underObjects.homotopy (yonedaEquiv.symm y) ≫ mapOver.ev g p := fun {n} m y => by
    have e : (A ◁ underObjects.homotopy (yonedaEquiv.symm m ≫ φ)) ≫ mapOver.ev g p =
        (α_ A Δ[n] Δ[1]).inv ≫ (A ◁ yonedaEquiv.symm m) ▷ Δ[1] ≫ t := by
      rw [underObjects.homotopy_comp, underObjects.homotopy_mk,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      rfl
    refine ⟨?_, fun ⟨e₀, e₁⟩ => yonedaEquiv.symm.injective ?_⟩
    · rintro rfl
      refine ⟨(congrArg (fun θ => θ.app _ m) (underObjects.mk_base π H hH₀ hH₁)).symm, ?_⟩
      rw [← yonedaEquiv_symm_comp, e, Iso.hom_inv_id_assoc]
    · rw [← yonedaEquiv_symm_comp]
      refine underObjects.hom_ext ?_ (mapOver.hom_ext _ _ ?_)
      · rw [Category.assoc, underObjects.mk_base, yonedaEquiv_symm_comp, e₀, yonedaEquiv_symm_comp]
      · rw [e, e₁, Iso.inv_hom_id_assoc]
  refine ⟨φ, ?_, underObjects.mk_base π H hH₀ hH₁⟩
  · rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨n⟩⟩
    refine (isIso_iff_bijective _).2 (Function.bijective_iff_existsUnique _ |>.2 fun y => ?_)
    obtain ⟨e₀, e₁⟩ := underObjects.homotopy_ends (yonedaEquiv.symm y)
    refine (existsUnique_congr fun m => hφ m y).2 (h.existsUnique n _ _ ?_ ?_ ?_)
    · change A ◁ (ι₀ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]) ≫ A ◁ underObjects.homotopy _ ≫ mapOver.ev g p = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₀,
        ← comp_const (stdSimplex.isTerminalObj₀.from Δ[n]), ← yonedaEquiv_symm_zero,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_yonedaEquiv_symm_ev,
        whiskerLeft_fst_assoc]
    · change A ◁ (ι₁ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]) ≫ A ◁ underObjects.homotopy _ ≫ mapOver.ev g p = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₁, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, mapOver.whiskerLeft_curry_ev, yonedaEquiv_symm_comp]
    · rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
      rfl

/-- The transformations into a family that is indexed by a Kan complex form a Kan complex, when
`N ⟶ B` is an inner fibration. -/
theorem kanComplex [InnerFibration p] [KanComplex K] (h : ClassifiesTransformations g p c d π t)
    (hc : c ≫ p = g) (hd : d ≫ p = fst A K ≫ g) : KanComplex M := by
  have := FurtherTheory.quasicategory_mapOver g p
  obtain ⟨φ, hφ, -⟩ := h.exists_isIso hc hd
  have := kanComplex_underObjects (mapOver.curry g p d hd) (vertexOfMap c hc)
  exact HigherCat.kanComplex_of_isIso φ

end ClassifiesTransformations

end ComplementaryLemmas
