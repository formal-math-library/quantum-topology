import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion
import Canon.AlgebraicTopology.Quasicategory.TwoCategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory Simplicial MonoidalClosed

noncomputable section

namespace SSet

/-- A vertex of `Cat∞` is a *small ordinary category* if its quasi-category is isomorphic
to the nerve of some small category `C`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def IsSmallCategoryVertex (σ : quasicategoryOfQuasicategories.{u} _⦋0⦌) : Prop :=
  ∃ C : Cat.{u, u}, Nonempty (((show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift (Fin 1))) QCat.KanCore.{u} from σ).obj ⟨⟨0⟩⟩).obj ≅ nerve C)

/-- `Cat`, the ∞-category of small ordinary categories: the full sub-simplicial set of
`Cat∞` on the vertices that are small ordinary categories (a simplex lies in it when all of its
vertices do).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def smallCategories : quasicategoryOfQuasicategories.{u}.Subcomplex :=
  fullSubcomplex _ IsSmallCategoryVertex

/-- `SymMonCat ≃ Mon_{E∞}(Cat)`, the ∞-category of small symmetric monoidal categories: the full
subcomplex of `Fun(N(Fin_*), Cat)` on the functors `M` whose inert maps `ρⁱ : ⟨n⟩ → ⟨1⟩` exhibit
`M⟨n⟩` as an `n`-fold power of `M⟨1⟩` in `Cat`, for every `n ≥ 0`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14, and §1, pdf p. 4.
Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def symmMonCatInfinity :
    ((ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj smallCategories.{u}.toSSet).Subcomplex :=
  commMonoidObjects smallCategories.{u}.toSSet

/-- `SymMonCat∞ = Mon_{E∞}(Cat∞)`, the ∞-category of small symmetric monoidal ∞-categories: the
full subcomplex of `Fun(N(Fin_*), Cat∞)` on the functors `M` whose inert maps exhibit `M⟨n⟩` as
the `n`-fold product of copies of `M⟨1⟩` in `Cat∞`, for every `n ≥ 0` (the commutative monoid
objects of `Cat∞`).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iv), pdf p. 14, and §1, pdf p. 4.
Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie-2. -/
def symmMonQCatInfinity :
    ((ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj
      quasicategoryOfQuasicategories.{u}).Subcomplex :=
  commMonoidObjects quasicategoryOfQuasicategories.{u}

section NerveMap

open MonoidalCategory CartesianMonoidalCategory

variable {E : Type (u + 1)} [Category.{u} E] [SimplicialCategory E]
  {D : Type (u + 1)} [Category.{u + 1} D]

/-- The map on mapping spaces of the simplicial functor of a chain `x` of `D` under
`G : D ⥤ E`: on paths from `i` to `j` it is constant at the vertex `G(x(i ≤ j))` (all homotopies
trivial); there are no paths when `i > j`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def nerveChainMap (G : D ⥤ E) {n : ℕ} (x : ComposableArrows D n)
    (i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    (i ⟶[SSet.{u}] j) ⟶ (G.obj (x.obj i.as.down) ⟶[SSet.{u}] G.obj (x.obj j.as.down)) :=
  if h : i.as.down ≤ j.as.down then
    toUnit _ ≫ eHomEquiv SSet.{u} (G.map (x.map (homOfLE h)))
  else
    { app := fun _ => ↾fun (p : ComposableArrows (i ⟶ j) _) =>
        absurd (SimplicialThickening.Path.le (J := ULift.{u} (Fin (n + 1))) (p.obj 0)) h
      naturality := fun _ _ _ => by
        ext (p : ComposableArrows (i ⟶ j) _)
        exact absurd (SimplicialThickening.Path.le (J := ULift.{u} (Fin (n + 1))) (p.obj 0)) h }

/-- The simplicial functor from the thickening of `⦋n⦌` of a chain `x` of `D` under
`G : D ⥤ E`, with trivial homotopies.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def nerveChainFunctor (G : D ⥤ E) {n : ℕ} (x : ComposableArrows D n) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) E where
  obj i := G.obj (x.obj i.as.down)
  map i j := nerveChainMap G x i j
  map_id i := by
    rw [nerveChainMap, dif_pos le_rfl, ← Category.assoc,
      toUnit_unique (eId SSet i ≫ toUnit _) (𝟙 _), Category.id_comp]
    rw [show homOfLE (le_refl i.as.down) = 𝟙 i.as.down from rfl, x.map_id, G.map_id]
    exact eHomEquiv_id SSet.{u} _
  map_comp i j k := by
    by_cases hij : i.as.down ≤ j.as.down
    · by_cases hjk : j.as.down ≤ k.as.down
      · rw [nerveChainMap, nerveChainMap, nerveChainMap, dif_pos hij, dif_pos hjk,
          dif_pos (hij.trans hjk), ← Category.assoc,
          toUnit_unique (eComp SSet i j k ≫ toUnit _) (toUnit _),
          ← tensorHom_comp_tensorHom_assoc,
          show (toUnit _ ⊗ₘ toUnit _) = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
            CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
          Category.assoc]
        congr 1
        rw [← eHomEquiv_comp, ← Functor.map_comp, ← Functor.map_comp, homOfLE_comp]
      · ext m ⟨p, q⟩
        exact absurd (SimplicialThickening.Path.le (J := ULift.{u} (Fin (n + 1))) (q.obj 0)) hjk
    · ext m ⟨p, q⟩
      exact absurd (SimplicialThickening.Path.le (J := ULift.{u} (Fin (n + 1))) (p.obj 0)) hij

/-- The `n`-simplex of `N_Δ(E)` of an `n`-simplex of `N(D)` under `G : D ⥤ E`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def nerveToSimplicialNerveApp (G : D ⥤ E) (n : SimplexCategoryᵒᵖ) (x : (nerve D).obj n) :
    (SimplicialNerve E).obj n :=
  nerveChainFunctor G (n := n.unop.len) x

/-- The map `N(D) ⟶ N_Δ(E)` of an ordinary functor `G : D ⥤ E` into a simplicial
category, all homotopies trivial.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def nerveToSimplicialNerve (G : D ⥤ E) : nerve D ⟶ SimplicialNerve E where
  app n := ↾nerveToSimplicialNerveApp G n
  naturality n m θ := by
    ext x
    change nerveToSimplicialNerveApp G m ((nerve D).map θ x) =
      (SimplicialNerve E).map θ (nerveToSimplicialNerveApp G n x)
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
    refine (Category.comp_id _).trans ?_
    by_cases hab : a.as.down ≤ b.as.down
    · have hθ : (θ.unop.toOrderHom a.as.down) ≤ θ.unop.toOrderHom b.as.down :=
        θ.unop.toOrderHom.monotone hab
      dsimp only [nerveToSimplicialNerveApp, nerveChainFunctor, SimplicialNerve,
        EnrichedFunctor.comp]
      let F := SimplicialThickening.functor (SimplexCategory.Hom.toOrderHom θ.unop).uliftMap
      change _ = F.map a b ≫ nerveChainMap G x (F.obj a) (F.obj b)
      have hθ' : (F.obj a).as.down ≤ (F.obj b).as.down := hθ
      rw [show nerveChainMap G x (F.obj a) (F.obj b) =
          toUnit _ ≫ eHomEquiv SSet (G.map (x.map (homOfLE hθ'))) from dif_pos hθ',
        show nerveChainMap G ((nerve D).map θ x) a b =
          toUnit _ ≫ eHomEquiv SSet (G.map (((nerve D).map θ x).map (homOfLE hab))) from
          dif_pos hab, ← Category.assoc, comp_toUnit]
      rfl
    · ext k (p : ComposableArrows (a ⟶ b) _)
      exact absurd (SimplicialThickening.Path.le (J := ULift.{u} (Fin _)) (p.obj 0)) hab

end NerveMap

/-- Small categories as quasi-categories, by the nerve.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def catNerveQCat : Cat.{u, u} ⥤ QCat.KanCore.{u} :=
  ObjectProperty.lift _ nerveFunctor fun C => (inferInstance : Quasicategory (nerve C))

/-- A Γ-category `C : Fin_* ⥤ Cat` as a functor `N(Fin_*) ⟶ Cat` into the ∞-category of
small categories (`⟨n⟩ ↦ C⟨n⟩`, all homotopies trivial). It does not carry a special
Γ-category into `SSet.symmMonCatInfinity` (that the Segal condition passes is not proved here).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14, and §1, pdf p. 4.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def gammaCategoryToCat (C : FinBasedSet.Skel ⥤ Cat.{u, u}) :
    nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶ smallCategories.{u}.toSSet :=
  Subcomplex.lift
    (nerveToSimplicialNerve (E := QCat.KanCore.{u}) (AsSmall.down ⋙ C ⋙ catNerveQCat)) (by
      rintro n _ ⟨x, rfl⟩ g
      exact ⟨C.obj (AsSmall.down.obj (((nerve _).map g.op x).obj 0)), ⟨Iso.refl _⟩⟩)

/-- The vertex of `Fun(N(Fin_*), Cat)` of a Γ-category `C : Fin_* ⥤ Cat`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Example 5.3(iii), pdf p. 14, and §1, pdf p. 4.

Catalogue: ht-not-symmoncat-the-category-of-small-symmetric-monoidal-categorie. -/
def gammaCategoryVertex (C : FinBasedSet.Skel ⥤ Cat.{u, u}) :
    ((ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj smallCategories.{u}.toSSet) _⦋0⦌ :=
  yonedaEquiv (curry (CartesianMonoidalCategory.fst _ _ ≫ gammaCategoryToCat C))

end SSet
