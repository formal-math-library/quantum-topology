import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Canon.CategoryTheory.Localization.Hammock
import Canon.AlgebraicTopology.SimplicialSet.Marked

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory SSet Localization.Construction

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- A map `g : NC ⟶ B` to a quasi-category `B` carries the edge of every weak equivalence to an
isomorphism of `B`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 1.5.
Catalogue: ht-def-relative-nerve-of-a-relative-category. -/
def IsInvertedOnNerve {B : SSet.{max u v}} [B.Quasicategory] (g : nerve C ⟶ B) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → ((nerve.edgeMk f).map g).IsEquivalence

/-- `Fun^W(NC, B) ⊆ Fun(NC, B)`: the simplices all of whose vertices are `W`-inverting maps.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 1.5.
Catalogue: ht-def-relative-nerve-of-a-relative-category. -/
noncomputable def invertingFunctors (B : SSet.{max u v}) [B.Quasicategory] :
    ((ihom (nerve C)).obj B).Subcomplex where
  obj k := {σ | ∀ i : Fin (k.unop.len + 1), ∃ g : nerve C ⟶ B, W.IsInvertedOnNerve g ∧
    ((ihom (nerve C)).obj B).map (SimplexCategory.const ⦋0⦌ k.unop i).op σ = diagramVertex g}
  map {k k'} θ σ hσ i := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rw [← Functor.map_comp_apply, ← θ.op_unop, ← op_comp, SimplexCategory.const_comp]
    exact hσ _

/-- `p : NC ⟶ A` exhibits the quasi-category `A` as a *relative nerve* of `(C, W)`: for every
quasi-category `B`, `p^* : Fun(A, B) ⟶ Fun(NC, B)` lands in `Fun^W(NC, B)` and is an equivalence
onto it (fully faithful, essential image the `W`-inverting functors).
See more: Barwick, On the algebraic K-theory of higher categories, Definition 1.5.
Catalogue: ht-def-relative-nerve-of-a-relative-category. -/
structure IsRelativeNerve {A : SSet.{max u v}} (p : nerve C ⟶ A) : Prop where
  /-- The target `A` is a quasi-category. -/
  quasicategory : A.Quasicategory
  /-- For every quasi-category `B`, `p^*` corestricts to an equivalence onto `Fun^W(NC, B)`. -/
  universal (B : SSet.{max u v}) [B.Quasicategory] :
    ∃ h : Subcomplex.range ((MonoidalClosed.pre p).app B) ≤ W.invertingFunctors B,
      IsCategoricalEquivalence (Subcomplex.lift _ h)

/-- The edges `⊔_{φ ∈ wC} Δ¹ ⟶ NC` of the weak equivalences.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.3).
Catalogue: ht-con-relative-nerve-via-homotopy-pushout-in-the-joyal-model-struc. -/
noncomputable def weakEquivalenceEdges :
    (∐ fun _ : {f : Arrow C // W f.hom} => (Δ[1] : SSet.{max u v})) ⟶ nerve C :=
  Limits.Sigma.desc fun f => SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f.1.hom)

/-- `⊔_{φ ∈ wC} Δ¹ ⟶ ⊔_{φ ∈ wC} J`, on each summand the cofibration `hom : Δ¹ ⟶ J`
through which `Δ¹ ⟶ Δ⁰` factors.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.3).
Catalogue: ht-con-relative-nerve-via-homotopy-pushout-in-the-joyal-model-struc. -/
noncomputable def weakEquivalenceIsos : (∐ fun _ : {f : Arrow C // W f.hom} =>
    (Δ[1] : SSet.{max u v})) ⟶ ∐ fun _ : {f : Arrow C // W f.hom} => coherentIso.{max u v} :=
  Limits.Sigma.map fun _ => SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- The homotopy pushout `NC ⊔_{⊔ Δ¹} ⊔ J` (each weak equivalence freely made invertible).
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.3).
Catalogue: ht-con-relative-nerve-via-homotopy-pushout-in-the-joyal-model-struc. -/
noncomputable def nerveInvertingPushout : SSet.{max u v} :=
  pushout W.weakEquivalenceEdges W.weakEquivalenceIsos

/-- The map `NC ⟶ NC ⊔_{⊔ Δ¹} ⊔ J`; followed by a Joyal fibrant replacement, a relative
nerve.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.3).
Catalogue: ht-con-relative-nerve-via-homotopy-pushout-in-the-joyal-model-struc. -/
noncomputable def toNerveInvertingPushout : nerve C ⟶ W.nerveInvertingPushout :=
  pushout.inl _ _

/-- The marked simplicial set `(NC, NwC)`: the edges of `NC` that are weak equivalences.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.2).
Catalogue: ht-con-relative-nerve-via-marked-simplicial-sets. -/
def markedNerve [W.ContainsIdentities] : SSet.Marked.{max u v} where
  toSSet := nerve C
  marked := {e | W e.hom}
  degenerate_subset := by
    rintro _ ⟨m, hm, f, y, rfl⟩
    obtain rfl : m = 0 := by lia
    have h (a b : Fin 1) (g : a ⟶ b) : W (y.map g) := by
      obtain rfl := Subsingleton.elim a b
      rw [Subsingleton.elim g (𝟙 a), y.map_id]
      exact W.id_mem _
    exact h _ _ _

variable [W.ContainsIdentities]

/-- The natural functor `C ⥤ L^H(C, W)`: `f` is the hammock of width `0` with one forward column.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.1).
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
def toHammockLocalization : C ⥤ W.HammockLocalization where
  obj X := ⟨X⟩
  map {X Y} f := (CategoryTheory.Quotient.functor (ZigzagRel _)).map (ψ₁ _
    (ObjectProperty.homMk (X := ⟨(Functor.const _).obj X, fun _ _ _ => W.id_mem X⟩)
      (Y := ⟨(Functor.const _).obj Y, fun _ _ _ => W.id_mem Y⟩) ((Functor.const _).map f)))
  map_id _ := (CategoryTheory.Quotient.sound _ (ZigzagRel.id _)).trans (Functor.map_id _ _)
  map_comp {X Y Z} f g := by
    let c : C → (W.hammockDiagrams (SimplexCategory.toCat.obj ⦋0⦌)).FullSubcategory :=
      fun X => ⟨(Functor.const _).obj X, fun _ _ _ => W.id_mem X⟩
    exact (CategoryTheory.Quotient.sound _ (ZigzagRel.comp
      (ObjectProperty.homMk (X := c X) (Y := c Y) ((Functor.const _).map f))
      (ObjectProperty.homMk (X := c Y) (Y := c Z) ((Functor.const _).map g)))).trans
      (Functor.map_comp _ _ _)

/-- A fibrant replacement `j : L^H(C, W) ⟶ R(L^H(C, W))` for the Bergner model structure: a
Dwyer–Kan equivalence to a simplicial category whose mapping spaces are Kan complexes.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.1).
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
structure HammockFibrantReplacement where
  /-- The objects of `R(L^H(C, W))`. -/
  carrier : Type u
  /-- The underlying category of `R(L^H(C, W))`. -/
  [category : Category.{max u v} carrier]
  /-- The simplicial enrichment of `R(L^H(C, W))`. -/
  [simplicialCategory : SimplicialCategory carrier]
  /-- The replacement map `j`. -/
  functor : EnrichedFunctor SSet.{max u v} W.HammockLocalization carrier
  /-- `j` is a Dwyer–Kan equivalence. -/
  isDwyerKanEquivalence : functor.IsDwyerKanEquivalence
  /-- Bergner fibrancy: every mapping space of `R(L^H(C, W))` is a Kan complex. -/
  kanComplex (X Y : carrier) : (sHom X Y).KanComplex

attribute [instance] HammockFibrantReplacement.category
  HammockFibrantReplacement.simplicialCategory

end CategoryTheory.MorphismProperty

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{max u v} D] [SimplicialCategory D]

/-- The simplicial functor `C[Δⁿ] ⟶ D` of `σ ∈ NCₙ` under `τ`: `i ↦ τσᵢ`, paths to
`τσ(i ≤ j)`.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.1).
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
noncomputable def Functor.thickeningMap (τ : C ⥤ D) {n : SimplexCategoryᵒᵖ}
    (σ : (nerve C).obj n) :
    EnrichedFunctor SSet.{max u v}
      (SimplicialThickening (ULift.{max u v} (Fin (n.unop.len + 1)))) D where
  obj i := τ.obj (σ.obj i.as.down)
  map i j := if h : i.as ≤ j.as then toUnit _ ≫ eHomEquiv SSet (τ.map (σ.map (homOfLE h)))
    else
    { app k := TypeCat.ofHom fun s =>
        (h (SimplicialThickening.Path.le ((show ComposableArrows (i ⟶ j) _ from s).obj 0))).elim
      naturality _ _ _ := by
        ext s
        exact (h (SimplicialThickening.Path.le
          ((show ComposableArrows (i ⟶ j) _ from s).obj 0))).elim }
  map_id i := by
    rw [dif_pos (le_refl i.as), Subsingleton.elim (homOfLE _) (𝟙 _), σ.map_id, τ.map_id,
      eHomEquiv_id, ← Category.assoc, toUnit_unique (eId SSet i ≫ toUnit _) (𝟙 _),
      Category.id_comp]
  map_comp i j k := by
    by_cases hij : i.as ≤ j.as
    · by_cases hjk : j.as ≤ k.as
      · have e : ∀ {a b c : Fin (n.unop.len + 1)} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c),
            τ.map (σ.map h) = τ.map (σ.map f) ≫ τ.map (σ.map g) := fun f g h => by
          rw [Subsingleton.elim h (f ≫ g), σ.map_comp, τ.map_comp]
        rw [dif_pos hij, dif_pos hjk, dif_pos (hij.trans hjk), e (homOfLE hij) (homOfLE hjk),
          eHomEquiv_comp, ← tensorHom_comp_tensorHom,
          show (toUnit _ ⊗ₘ toUnit _) =
              eComp SSet i j k ≫ toUnit _ ≫ (λ_ (𝟙_ SSet)).inv from
            hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _)]
        simp only [Category.assoc]
      · ext m ⟨s, t⟩
        exact (hjk (SimplicialThickening.Path.le
          ((show ComposableArrows (j ⟶ k) _ from t).obj 0))).elim
    · ext m ⟨s, t⟩
      exact (hij (SimplicialThickening.Path.le
        ((show ComposableArrows (i ⟶ j) _ from s).obj 0))).elim

/-- The simplicial nerve `NC ⟶ N_Δ(D)` of a functor `τ : C ⥤ D` into a simplicial category.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.1).
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
noncomputable def Functor.simplicialNerveMap (τ : C ⥤ D) : nerve C ⟶ SimplicialNerve D where
  app _ := TypeCat.ofHom τ.thickeningMap
  naturality m n θ := by
    ext σ
    show τ.thickeningMap ((nerve C).map θ σ) = (SimplicialThickening.functor
      θ.unop.toOrderHom.uliftMap).comp SSet (τ.thickeningMap σ)
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ?_
    by_cases h : i.as ≤ j.as
    · dsimp only [Functor.thickeningMap, EnrichedFunctor.comp]
      split_ifs with h₁
      · rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]; rfl
      · exact (h₁ (θ.unop.toOrderHom.uliftMap.monotone h)).elim
    · ext k s
      exact (h (SimplicialThickening.Path.le
        ((show ComposableArrows (i ⟶ j) _ from s).obj 0))).elim

/-- The simplicial nerve `N_Δ(D) ⟶ N_Δ(E)` of a simplicial functor `F`.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.1).
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
def EnrichedFunctor.simplicialNerveMap {E : Type u} [Category.{max u v} E] [SimplicialCategory E]
    (F : EnrichedFunctor SSet.{max u v} D E) : SimplicialNerve D ⟶ SimplicialNerve E where
  app _ := TypeCat.ofHom fun G => G.comp SSet F
  naturality _ _ _ := rfl

/-- The candidate relative nerve (1.6.1): the simplicial nerve of
`C ⥤ L^H(C, W) ⥤ R(L^H(C, W))`.
See more: Barwick, On the algebraic K-theory of higher categories, (1.6.1).
Catalogue: ht-con-relative-nerve-via-hammock-localization. -/
noncomputable def MorphismProperty.HammockFibrantReplacement.nerveMap {W : MorphismProperty C}
    [W.ContainsIdentities] (R : W.HammockFibrantReplacement) :
    nerve C ⟶ SimplicialNerve R.carrier :=
  W.toHammockLocalization.simplicialNerveMap ≫ R.functor.simplicialNerveMap

end CategoryTheory
