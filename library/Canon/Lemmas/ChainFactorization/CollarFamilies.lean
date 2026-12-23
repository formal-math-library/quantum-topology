/-
Families of collars given by families of cubes.
-/
import Canon.Lemmas.ChainFactorization.CollarEmbedding
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# Families of collars

The passage from unions of `(d + 1)`-cubes to the parts of `ℝ^n ∖ ℝ^d` over them, on finite
families, as a simplicial functor.

## Main definitions

* `ChainFactorization.Collar.famFunctor h`: the functor on families.
* `ChainFactorization.Collar.enrichedFunctor h`: the simplicial functor.
-/

open CategoryTheory MonoidalCategory InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization.Collar

variable {d n : ℕ} (h : d ≤ n)

/-- The family of the parts over the members of a family. -/
def famObj (X : CubeObj.Families (d + 1)) : FrFam.{1} n :=
  FrFam.of fun i => Sum.inr (collar h (X.2 i).down)

/-- What the image of a morphism of families does with one member. -/
def slotMap {X Y : CubeObj.Families (d + 1)} {i : Fin X.1}
    (c : OperadicNerve.Fam.Component X Y i) :
    FrFam.Slot (Sum.inr (collar h (X.2 i).down) : Piece n) (famObj h Y) :=
  Sum.map id (Sigma.map id fun _ f => collarEmbedding h f.1) c

theorem exists_of_slotMap_eq_inr {X Y : CubeObj.Families (d + 1)} {i : Fin X.1}
    {c : OperadicNerve.Fam.Component X Y i} {j : Fin Y.1}
    {g : Emb1 (Sum.inr (collar h (X.2 i).down) : Piece n) (Sum.inr (collar h (Y.2 j).down))}
    (hc : slotMap h c = Sum.inr ⟨j, g⟩) :
    ∃ f : X.2 i ⟶ Y.2 j, c = Sum.inr ⟨j, f⟩ ∧ collarEmbedding h f.1 = g := by
  rcases c with c | ⟨j', f⟩
  · exact absurd hc Sum.inl_ne_inr
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hc)
    exact ⟨f, rfl, eq_of_heq hg⟩

/-- The functor from families of unions of cubes to families of parts of `ℝ^n ∖ ℝ^d`. -/
def famFunctor : CubeObj.Families (d + 1) ⥤ FrFam.{1} n where
  obj := famObj h
  map {X Y} F := ⟨fun i => slotMap h (F.1 i), fun i i' j e e' hii' he he' => by
    obtain ⟨f, hf, rfl⟩ := exists_of_slotMap_eq_inr h he
    obtain ⟨f', hf', rfl⟩ := exists_of_slotMap_eq_inr h he'
    exact disjoint_range_emb (F.2.2 i i' j f f' hii' hf hf')⟩
  map_id X := Subtype.ext <| funext fun i => congrArg
    (fun g => (Sum.inr ⟨i, g⟩ :
      FrFam.Slot (Sum.inr (collar h (X.2 i).down) : Piece n) (famObj h X))) (emb_id _)
  map_comp {X Y Z} F H := Subtype.ext <| funext fun i => by
    change slotMap h (OperadicNerve.Fam.compComponent (F.1 i) H.1) =
      FrFam.Slot.comp (fun j => slotMap h (H.1 j)) (slotMap h (F.1 i))
    rcases F.1 i with c | ⟨j, f⟩
    · rfl
    · rcases hH : H.1 j with c | ⟨m, g⟩
      · rw [OperadicNerve.Fam.compComponent_inr_of_eq_inl f hH]
        exact (FrFam.Slot.comp_inr_inl (Y := famObj h Y) (Z := famObj h Z)
          (fun j => slotMap h (H.1 j)) j (collarEmbedding h f.1) (u := c)
          (congrArg (slotMap h) hH)).symm
      · rw [OperadicNerve.Fam.compComponent_inr_of_eq_inr f hH]
        refine Eq.trans ?_ (FrFam.Slot.comp_inr_inr (Y := famObj h Y) (Z := famObj h Z)
          (fun j => slotMap h (H.1 j)) j (collarEmbedding h f.1) (congrArg (slotMap h) hH)).symm
        exact congrArg (fun e => (Sum.inr ⟨m, e⟩ :
          FrFam.Slot (Sum.inr (collar h (X.2 i).down) : Piece n) (famObj h Z)))
            (emb_comp g.1 f.1)

theorem continuous_emb_val (a b : CubeObj (d + 1)) :
    Continuous fun f : a ⟶ b => collarEmbedding h f.1 :=
  Continuous.comp (continuous_emb h) continuous_subtype_val

theorem continuous_famFunctor_map (X Y : CubeObj.Families (d + 1)) :
    Continuous fun F : X ⟶ Y => (famFunctor h).map F := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.comp ?_ ((continuous_apply i).comp continuous_subtype_val)
  change Continuous (Sum.map id (Sigma.map (β₁ := fun j : Fin Y.1 => X.2 i ⟶ Y.2 j)
    (β₂ := fun j : Fin Y.1 => Emb1 (Sum.inr (collar h (X.2 i).down) : Piece n)
      (Sum.inr (collar h (Y.2 j).down))) id fun _ f => collarEmbedding h f.1))
  exact continuous_id.sumMap (Continuous.sigma_map fun j => continuous_emb_val h (X.2 i) (Y.2 j))

theorem index_famFunctor_map {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    FrFam.Hom.index ((famFunctor h).map F) = OperadicNerve.Fam.Hom.index F := by
  funext i
  change (slotMap h (F.1 i)).index = Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)
  rcases F.1 i with c | ⟨j, f⟩ <;> rfl

/-- The simplicial functor on families. -/
def enrichedFunctor : EnrichedFunctor SSet.{0} (CubeObj.Families (d + 1)) (FrFam.{1} n) where
  obj := famObj h
  map X Y := TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of (X ⟶ Y))
    (Y := TopCat.of (famObj h X ⟶ famObj h Y))
    ⟨fun F => (famFunctor h).map F, continuous_famFunctor_map h X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext
    exact (famFunctor h).map_id X
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact (famFunctor h).map_comp p.1 p.2

theorem underlying_enrichedFunctor_map {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    (CoherentNerve.underlying (enrichedFunctor h)).map F = (famFunctor h).map F := by
  rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
  exact (FrFam.homEquiv'_symm_eq _).trans rfl

theorem mapOfEnriched_comp_proj :
    CoherentNerve.mapOfEnriched (enrichedFunctor h) ≫ FrOp.proj.{1} n =
      OperadicNerve.proj (CubeObj.points (d + 1)) CubeObj.continuous_comp := by
  ext m T
  change CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) m.unop.len
    (EnrichedFunctor.comp SSet T (enrichedFunctor h)) =
      CoherentNerve.toNerveApp
        (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) m.unop.len T
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up m.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j hij => heq_of_eq ?_)
  refine (congrArg (FrFam.indexFunctor n).map
    ((CoherentNerve.underlying_comp_map T (enrichedFunctor h) _).trans
      (underlying_enrichedFunctor_map h _))).trans ?_
  exact index_famFunctor_map h _

end ChainFactorization.Collar
