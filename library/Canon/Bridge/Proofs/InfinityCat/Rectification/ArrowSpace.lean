/-
The space of arrows out of the vertices of a simplicial set over the nerve of a category.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Arrows out of a simplicial set over the nerve of a category

For a map `a : K ⟶ nerve I` the simplicial set `arrOver a` consists of the simplices of `K` with a
chain of arrows of `I` whose sources are their chain in `I`.  Its map to the nerve of `I` takes
the targets.  The identities embed `K`, and the arrows themselves contract `arrOver a` onto `K`,
away from it.

## Main definitions

* `InfinityCat.Rectification.arrOver a`, `tgtMap a`, `diag a`, `arrMap`.
* `InfinityCat.Rectification.contraction a`: the homotopy from the identities.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {K K' : SSet.{u}}

/-- The functor sending an object to its identity. -/
def idArrow (I : Type u) [Category.{0} I] : I ⥤ Arrow I where
  obj i := Arrow.mk (𝟙 i)
  map g := Arrow.homMk g g ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- Every arrow receives the identity of its source. -/
def fromSource (I : Type u) [Category.{0} I] :
    Arrow.leftFunc ⋙ idArrow I ⟶ 𝟭 (Arrow I) where
  app f := Arrow.homMk (𝟙 _) f.hom ((Category.id_comp _).trans (Category.id_comp _).symm)
  naturality f g φ := by
    refine Arrow.hom_ext _ _ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact φ.w

/-- The retraction of arrows onto identities, as a functor from the cylinder. -/
def retractFunctor (I : Type u) [Category.{0} I] : Fin 2 × Arrow I ⥤ Arrow I :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (fromSource I))

/-- The sources of a chain of arrows. -/
abbrev srcNerve (I : Type u) [Category.{0} I] : nerve (Arrow I) ⟶ nerve I :=
  nerveMap Arrow.leftFunc

/-- The arrows out of the vertices of the simplices of `K`. -/
def arrOver (a : K ⟶ nerve I) : (K ⊗ nerve (Arrow I)).Subcomplex where
  obj Δ := {z | a.app Δ z.1 = (srcNerve I).app Δ z.2}
  map {Δ Δ'} g z hz := by
    show a.app Δ' (K.map g z.1) = (srcNerve I).app Δ' ((nerve (Arrow I)).map g z.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg _ hz

/-- The simplex of `K` below a simplex of arrows out of it. -/
abbrev baseMap (a : K ⟶ nerve I) : (arrOver a : SSet.{u}) ⟶ K :=
  (arrOver a).ι ≫ fst _ _

/-- The targets of the arrows. -/
def tgtMap (a : K ⟶ nerve I) : (arrOver a : SSet.{u}) ⟶ nerve I :=
  (arrOver a).ι ≫ snd _ _ ≫ nerveMap Arrow.rightFunc

/-- The identities out of `K`. -/
def diag (a : K ⟶ nerve I) : K ⟶ (arrOver a : SSet.{u}) :=
  Subcomplex.lift (lift (𝟙 K) (a ≫ nerveMap (idArrow I))) (by
    rintro Δ _ ⟨x, rfl⟩
    rfl)

/-- The identities end where they start. -/
theorem diag_tgtMap (a : K ⟶ nerve I) : diag a ≫ tgtMap a = a :=
  rfl

/-- Arrows are functorial in maps over the nerve. -/
def arrMap (f : K' ⟶ K) {a : K ⟶ nerve I} {a' : K' ⟶ nerve I} (w : f ≫ a = a') :
    (arrOver a' : SSet.{u}) ⟶ (arrOver a : SSet.{u}) :=
  Subcomplex.lift ((arrOver a').ι ≫ (f ▷ _)) (by
    rintro Δ _ ⟨⟨z, hz⟩, rfl⟩
    show a.app Δ (f.app Δ z.1) = (srcNerve I).app Δ z.2
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app w Δ) z.1).trans
      (show a'.app Δ z.1 = (srcNerve I).app Δ z.2 from hz))

/-- The functorial map keeps the targets. -/
theorem arrMap_tgtMap (f : K' ⟶ K) {a : K ⟶ nerve I} {a' : K' ⟶ nerve I} (w : f ≫ a = a') :
    arrMap f w ≫ tgtMap a = tgtMap a' :=
  rfl

/-- The retraction keeps the sources. -/
theorem retractFunctor_comp_leftFunc (I : Type u) [Category.{0} I] :
    retractFunctor I ⋙ Arrow.leftFunc = CategoryTheory.Prod.snd _ _ ⋙ Arrow.leftFunc :=
  CategoryTheory.Functor.ext (fun x => by
      obtain ⟨s, f⟩ := x
      fin_cases s <;> rfl)
    (by
      rintro ⟨s, f⟩ ⟨s', f'⟩ ⟨g, φ⟩
      fin_cases s <;> fin_cases s' <;>
        first
          | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
          | exact ((congrArg (𝟙 f.left ≫ ·) (Category.comp_id φ.left).symm) :))

/-- The retraction fixes the identities. -/
theorem prod_idArrow_comp_retractFunctor (I : Type u) [Category.{0} I] :
    (𝟭 (Fin 2)).prod (idArrow I) ⋙ retractFunctor I =
      CategoryTheory.Prod.snd _ _ ⋙ idArrow I :=
  CategoryTheory.Functor.ext (fun x => by
      obtain ⟨s, i⟩ := x
      fin_cases s <;> rfl)
    (by
      rintro ⟨s, i⟩ ⟨s', i'⟩ ⟨g, φ⟩
      fin_cases s <;> fin_cases s' <;>
        first
          | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
          | exact Arrow.hom_ext _ _
              ((congrArg (𝟙 i ≫ ·) (Category.comp_id φ).symm) :)
              ((congrArg (𝟙 i ≫ ·) (Category.comp_id φ).symm) :))

/-- Chains of arrows, retracted onto their identities. -/
def retractNerve (I : Type u) [Category.{0} I] : nerve (Arrow I) ⊗ Δ[1] ⟶ nerve (Arrow I) where
  app _ := ↾fun z ↦ Functor.prod' (stdSimplex.asOrderHom z.2).monotone.functor z.1 ⋙
    retractFunctor I
  naturality _ _ _ := rfl

/-- The homotopy from the identities to the arrows, keeping the simplices of `K`. -/
def contraction (a : K ⟶ nerve I) : (arrOver a : SSet.{u}) ⊗ Δ[1] ⟶ (arrOver a : SSet.{u}) :=
  Subcomplex.lift (lift (fst _ _ ≫ baseMap a)
      (((arrOver a).ι ≫ snd _ _) ▷ Δ[1] ≫ retractNerve I)) (by
    rintro Δ _ ⟨⟨⟨z, hz⟩, t⟩, rfl⟩
    exact hz.trans (congrArg (fun G : Fin 2 × Arrow I ⥤ I =>
      Functor.prod' (stdSimplex.asOrderHom t).monotone.functor z.2 ⋙ G)
        (retractFunctor_comp_leftFunc I)).symm)

/-- The contraction starts at the identities. -/
theorem ι₀_contraction (a : K ⟶ nerve I) : ι₀ ≫ contraction a = baseMap a ≫ diag a := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨⟨x, c⟩, hz⟩ := z
  refine Subtype.ext (Prod.ext rfl ?_)
  have h : a.app Δ x = (srcNerve I).app Δ c := hz
  show _ = (nerveMap (idArrow I)).app Δ (a.app Δ x)
  rw [h]
  exact CategoryTheory.Functor.ext (fun l => rfl) fun l l' g =>
    (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The contraction ends at the arrows. -/
theorem ι₁_contraction (a : K ⟶ nerve I) : ι₁ ≫ contraction a = 𝟙 _ := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine Subtype.ext (Prod.ext rfl ?_)
  exact CategoryTheory.Functor.ext (fun l => rfl) fun l l' g =>
    (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The contraction is constant on the identities. -/
theorem diag_contraction (a : K ⟶ nerve I) :
    diag a ▷ Δ[1] ≫ contraction a = fst _ _ ≫ diag a := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine Subtype.ext (Prod.ext rfl ?_)
  exact congrArg (fun G : Fin 2 × I ⥤ Arrow I =>
    Functor.prod' (stdSimplex.asOrderHom z.2).monotone.functor (a.app Δ z.1) ⋙ G)
      (prod_idArrow_comp_retractFunctor I)

end

end InfinityCat.Rectification
