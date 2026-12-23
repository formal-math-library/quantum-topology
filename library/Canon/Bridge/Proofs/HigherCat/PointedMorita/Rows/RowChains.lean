/-
The chains of maps of a row with no tensor products.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullPartMonomorphism
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SectionThrough
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Segal
import Canon.Lemmas.HigherCat.RowPresentationObjects

/-!
# The chains of maps of a row

With no tensor products the algebras of the row at `(0, …, 0)` are all objects of its powers, and
those of any row form a full part of the constant families.  So the levels of a `Γ`-object of
composite algebras are the cores of chains of maps of these parts.

## Main results

* `HigherCat.Bridge.isIso_constMaps_over`, `HigherCat.Bridge.rowAlg_zeroIndex_eq_top`
* `HigherCat.Bridge.exists_isIso_chains`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- With no tensor products the only families over the shape are the constant ones. -/
theorem isIso_constMaps_over (I : Fin 0 → SimplexCategory) (D : SSet.{u}) :
    IsIso (constMaps (NDelta.over.{u} I) D) := by
  let v₀ : (NDelta.over.{u} I) _⦋0⦌ := nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I))))
  refine ⟨evalAt v₀ D, constMaps_evalAt v₀ D, MonoidalClosed.uncurry_injective ?_⟩
  rw [MonoidalClosed.uncurry_natural_left, constMaps, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, evalAt, CartesianMonoidalCategory.comp_lift_assoc,
    SSet.comp_const, Category.comp_id]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _
    (NDelta.hom_over_zero_ext I _ _ _) (by simp)

/-- With no tensor products every simplex of maps is over the base. -/
theorem rowHom_zero_eq_top (k : SegalGamma) (I : Fin 0 → SimplexCategory)
    (l : Fin m → SimplexCategory) : rowHom π 0 k I l = ⊤ :=
  top_le_iff.1 fun _ x _ => (mem_overHom_iff _ _ x).2 (NDelta.hom_zero_ext _ _ _)

/-- With no tensor products the algebras of a row are a full part of all families. -/
theorem rowAlg_zero_eq_fullSubcomplex (k : SegalGamma) (I : Fin 0 → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    rowAlg π 0 k I l = ((ihom (NDelta.over.{u} I)).obj
      (deltaPower (π.app (op l)) 0 k : SSet.{u})).fullSubcomplex_o
        fun x => x ∈ (rowAlg π 0 k I l).obj (op ⦋0⦌) := by
  refine le_antisymm (fun Δ x hx i => Subfunctor.map _ _ hx) fun Δ x hx =>
    mem_rowAlg_of_vertices ((rowHom_zero_eq_top k I l).symm ▸ trivial) fun v => ?_
  rw [SimplexCategory.eq_const_of_zero v]
  exact hx _

/-- With no tensor products all families of the row at `(0, …, 0)` are algebras of that row. -/
theorem rowAlg_zeroIndex_eq_top (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (k : SegalGamma) (I : Fin 0 → SimplexCategory) :
    rowAlg π 0 k I (zeroIndex m) = ⊤ := by
  have := isDeltaMonoidal_zero_of_isCoCartesianFibration
    (InfinityCat.isCoCartesianFibration_deltaPower_proj (n := 0) (hπ (op (zeroIndex m))).1 k)
  refine top_le_iff.1 fun Δ x _ => ?_
  refine mem_rowAlg_of_vertices ((rowHom_zero_eq_top k I _).symm ▸ trivial) fun v => ?_
  refine compositeAlg_le_rowAlg_zero (op ⦋0⦌) ?_
  obtain ⟨c, hc⟩ := NDelta.exists_eq_const_of_over_zero I
    ((homVertexEquiv (NDelta.over.{u} I) _).symm (((ihom (NDelta.over.{u} I)).obj
      (deltaPower (π.app (op (zeroIndex m))) 0 k : SSet.{u})).map v.op x))
  have e := curry_snd_app_vertex (NDelta.over.{u} I) c
  rw [← hc, Equiv.apply_symm_apply] at e
  refine e ▸ curry_snd_app_mem_compositeAlg_zero I c fun w => ?_
  exact isCoCartesianEdge_σ_zero this.isCoCartesianFibration.1 _

/-- A monomorphism whose range is the chains of maps of a row identifies its source with the
core of the chains of algebras. -/
theorem exists_isIso_chains (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) {k : SegalGamma}
    {u : Fin (0 + 1) → SimplexCategory} {l : Fin m → SimplexCategory} {B : SSet.{u}}
    (b : B ⟶ ((algAmbient 0).obj (rowBase 𝒱 0 k l)).obj (op u)) [Mono b]
    (hb : Subcomplex.range b = rowLevel π 0 k u l) :
    ∃ e : B ⟶ (SSet.core ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).obj
        (rowAlg π 0 k ((initFunctor 0).obj u) l : SSet.{u})) : SSet.{u}),
      IsIso e ∧ e ≫ (SSet.core _).ι ≫ (ihom (SSet.stdSimplex.{u}.obj (u (Fin.last 0)))).map
        ((rowAlg π 0 k _ l).ι ≫ rowIncl π 0 k _ l) = b := by
  let I := (initFunctor 0).obj u
  let K := SSet.stdSimplex.{u}.obj (u (Fin.last 0))
  have := quasicategory_rowAlg hπ k I l
  let c : (SSet.core ((ihom K).obj (rowAlg π 0 k I l : SSet.{u})) : SSet.{u}) ⟶
      ((algAmbient 0).obj (rowBase 𝒱 0 k l)).obj (op u) :=
    (SSet.core ((ihom K).obj (rowAlg π 0 k I l : SSet.{u}))).ι ≫
      (ihom K).map ((rowAlg π 0 k I l).ι ≫ rowIncl π 0 k I l)
  have hc : Subcomplex.range c = rowLevel π 0 k u l := by
    have key : ∀ {S T : ((ihom K).obj (rowAlg π 0 k I l : SSet.{u})).Subcomplex} {Z : SSet.{u}}
        (g : (ihom K).obj (rowAlg π 0 k I l : SSet.{u}) ⟶ Z), S = T →
          Subcomplex.range (S.ι ≫ g) = Subcomplex.range (T.ι ≫ g) := by
      rintro S T Z g rfl
      rfl
    refine Eq.trans ?_ ((Subfunctor.range_comp _ _).trans rfl)
    refine (key _ (core_eq_core _).symm).trans (congrArg Subcomplex.range ?_)
    exact (congrArg (_ ≫ ·) ((ihom K).map_comp _ _)).trans (Category.assoc _ _ _).symm
  have : Mono c :=
    show Mono ((SSet.core _).ι ≫ (ihom K).map ((rowAlg π 0 k I l).ι ≫ rowIncl π 0 k I l)) from
      inferInstance
  refine ⟨Subfunctor.toRange b ≫ eqToHom (congrArg Subfunctor.toFunctor (hb.trans hc.symm))
    ≫ inv (Subfunctor.toRange c), inferInstance, ?_⟩
  have hcl : inv (Subfunctor.toRange c) ≫ c = (Subcomplex.range c).ι :=
    (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι _).symm
  have heq : ∀ {P Q : (((algAmbient 0).obj (rowBase 𝒱 0 k l)).obj (op u)).Subcomplex}
      (h : P = Q), eqToHom (congrArg Subfunctor.toFunctor h) ≫ Q.ι = P.ι := by
    rintro P _ rfl
    exact Category.id_comp _
  show _ ≫ c = b
  simp only [Category.assoc, hcl]
  rw [heq (hb.trans hc.symm), Subfunctor.toRange_ι]

end HigherCat.Bridge
