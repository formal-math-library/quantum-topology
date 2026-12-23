import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra.Classifying
import Canon.Lemmas.InfinityTwo.HoVertex
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

universe u

noncomputable section

namespace SSet

open CategoryTheory Limits Simplicial Opposite

/-- An edge `z : (D, d) → (D', d')` of the universal family carries, on the
path edge `{0,2} → {0,1,2}` of its `2`-simplex `σ`, an edge of `Fun(Δ⁰, D')` whose source is the
source datum pushed along `σ(1 → 2)` and whose target is the target datum `d'`: over an identity
edge it is an edge `d → d'`, so edges of the fibre over `D` run as in `D` (direction only; that
the fibre is equivalent to `D` is not proved here).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem universalFamily.edge_source_target (z : universalFamily.{u} _⦋1⦌) :
    let τ := (pullback.snd (simplicialNerveMap kanCoreCoInclusion.{u})
      (vertexCoslice.π bicatQuasicategories.{u} bicatPointVertex)).app (op ⦋1⦌) z
    let σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3))) (Co QCat.{u}) :=
      τ.1
    let σ₀ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (Co QCat.{u}) :=
      ((vertexCoslice _ _).map (SimplexCategory.δ 0).op τ).1
    let σ₁ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (Co QCat.{u}) :=
      ((vertexCoslice _ _).map (SimplexCategory.δ 1).op τ).1
    let p01 : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ :=
      ⟨{⟨0⟩, ⟨1⟩}, by simp, by simp, fun _ _ => ULift.down_le.1 (Fin.zero_le _),
        fun _ _ => ULift.down_le.1 (Fin.le_last _)⟩
    let p02 : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ :=
      ⟨{⟨0⟩, ⟨2⟩}, by simp, by simp, fun _ _ => ULift.down_le.1 (Fin.zero_le _),
        fun _ _ => ULift.down_le.1 (Fin.le_last _)⟩
    let p012 : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ :=
      ⟨{⟨0⟩, ⟨1⟩, ⟨2⟩}, by simp, by simp, fun _ _ => ULift.down_le.1 (Fin.zero_le _),
        fun _ _ => ULift.down_le.1 (Fin.le_last _)⟩
    let p12 : SimplicialThickening.Path (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ :=
      ⟨{⟨1⟩, ⟨2⟩}, by simp, by simp,
        fun k hk => by rcases hk with rfl | rfl <;> exact ULift.down_le.1 (by decide),
        fun _ _ => ULift.down_le.1 (Fin.le_last _)⟩
    let η := (σ.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := p02) (X₁ := p012) ⟨⟨⟨fun k hk => by
        rcases hk with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)⟩⟩⟩)
    (SimplicialCategory.sHom (C := QCat.{u}) (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨2⟩⟩)).δ 0 η =
      (σ₀.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ p01) ∧
    (SimplicialCategory.sHom (C := QCat.{u}) (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨2⟩⟩)).δ 1 η =
      (eComp SSet.{u} (C := QCat.{u}) (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨1⟩⟩) (σ.obj ⟨⟨2⟩⟩)).app (op ⦋0⦌)
        ((σ₁.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ p01),
         (σ.map ⟨⟨1⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ p12)) := by
  intro τ σ σ₀ σ₁ p01 p02 p012 p12 η
  refine ⟨?_, ?_⟩
  · refine (congrArg opObjEquiv (op_δ (SimplicialCategory.sHom (C := QCat.{u}) (σ.obj ⟨⟨0⟩⟩)
      (σ.obj ⟨⟨2⟩⟩)) 1 η)).symm.trans ?_
    change (SimplicialCategory.sHom (C := Co QCat.{u}) (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨2⟩⟩)).map
      (SimplexCategory.δ 1).op η = _
    refine (NatTrans.naturality_apply (σ.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩) (SimplexCategory.δ 1).op _).symm.trans ?_
    refine congrArg ((σ.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌)) ?_
    apply ComposableArrows.ext₀
    apply SimplicialThickening.Path.ext
    change ({⟨0⟩, ⟨2⟩} : Set (ULift.{u} (Fin 3))) = _ '' ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 2)))
    rw [Set.image_pair]
    rfl
  · refine (congrArg opObjEquiv (op_δ (SimplicialCategory.sHom (C := QCat.{u}) (σ.obj ⟨⟨0⟩⟩)
      (σ.obj ⟨⟨2⟩⟩)) 0 η)).symm.trans ?_
    change (SimplicialCategory.sHom (C := Co QCat.{u}) (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨2⟩⟩)).map
      (SimplexCategory.δ 0).op η = _
    refine (NatTrans.naturality_apply (σ.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩) (SimplexCategory.δ 0).op _).symm.trans ?_
    let p01x : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ :=
      ⟨{⟨0⟩, ⟨1⟩}, by simp, by simp, fun _ _ => ULift.down_le.1 (Fin.zero_le _),
        fun k hk => by rcases hk with rfl | rfl <;> exact ULift.down_le.1 (by decide)⟩
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (σ.map_comp ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ⟨⟨2⟩⟩) (op ⦋0⦌))
    refine Eq.trans (congrArg ((σ.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋0⦌))
      (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ (p01x ≫ p12)) ?_)) ?_
    · apply SimplicialThickening.Path.ext
      change ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set (ULift.{u} (Fin 3))) = {⟨0⟩, ⟨1⟩} ∪ {⟨1⟩, ⟨2⟩}
      ext ⟨k⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, ULift.up_inj]
      omega
    refine (h (ComposableArrows.mk₀ p01x, ComposableArrows.mk₀ p12)).trans ?_
    refine congrArg ((eComp SSet.{u} (C := QCat.{u}) (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨1⟩⟩)
      (σ.obj ⟨⟨2⟩⟩)).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
    refine congrArg ((σ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)) ?_
    apply ComposableArrows.ext₀
    apply SimplicialThickening.Path.ext
    change ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 3))) = _ '' ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 2)))
    rw [Set.image_pair]
    rfl

/-- The coslice projection sends a vertex of `x\X`, an edge `x → y` of `X`, to its target `y`.
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem vertexCoslice.π_app_zero (X : SSet.{u}) (x : X _⦋0⦌) (σ : (vertexCoslice X x) _⦋0⦌) :
    (vertexCoslice.π X x).app _ σ = X.δ 0 σ.1 := by
  change X.map (SimplexCategory.mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩ :
    ⦋0⦌ ⟶ ⦋1⦌).op σ.1 = X.map (SimplexCategory.δ 0).op σ.1
  exact congrArg (fun f => X.map f.op σ.1) (SimplexCategory.Hom.ext
    (SimplexCategory.mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩ : ⦋0⦌ ⟶ ⦋1⦌)
    (SimplexCategory.δ 0) (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))

/-- A vertex of the coslice `x\X` is an edge of `X` with source `x`.
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem vertexCoslice.δ_one (X : SSet.{u}) (x : X _⦋0⦌) (σ : (vertexCoslice X x) _⦋0⦌) :
    X.δ 1 σ.1 = x := by
  refine Eq.trans ?_ σ.2
  change X.map (SimplexCategory.δ 1).op σ.1 = _
  exact congrArg (fun f => X.map f.op σ.1) (SimplexCategory.Hom.ext
    (SimplexCategory.δ 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))

/-- The universal family over a point: a vertex of `Z` over the vertex `D` of `Cat_∞` yields an
object of `D` (Kerodon, Example 5.5.5.12: vertices of `Z` are pairs `(D, d)`).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem universalFamily.nonempty_of_vertex (D : QCat.KanCore.{u})
    (z : universalFamily.{u} _⦋0⦌) (hz : universalFamily.proj.app _ z = catVertex D) :
    Nonempty ((show QCat.{u} from D).obj _⦋0⦌) := by
  let b := (pullback.snd (simplicialNerveMap kanCoreCoInclusion.{u})
    (vertexCoslice.π bicatQuasicategories.{u} bicatPointVertex)).app _ z
  have h1 : (simplicialNerveMap kanCoreCoInclusion.{u}).app _
      ((pullback.fst (simplicialNerveMap kanCoreCoInclusion.{u})
        (vertexCoslice.π bicatQuasicategories.{u} bicatPointVertex)).app _ z) =
      (vertexCoslice.π bicatQuasicategories.{u} bicatPointVertex).app _ b :=
    congrFun (congrArg (fun f => f.app (Opposite.op ⦋0⦌))
      (pullback.condition (f := simplicialNerveMap kanCoreCoInclusion.{u})
        (g := vertexCoslice.π _ _))) z
  have hD : b.1.obj ⟨⟨1⟩⟩ = (show QCat.{u} from D) := by
    have e0 := congrArg (fun σ => σ.obj ⟨⟨0⟩⟩) h1
    have e1 : ((vertexCoslice.π bicatQuasicategories.{u} bicatPointVertex).app _ b).obj ⟨⟨0⟩⟩ =
        b.1.obj ⟨⟨1⟩⟩ := rfl
    have e3 := congrArg (fun σ => (show QCat.{u} from σ.obj ⟨⟨0⟩⟩)) hz
    exact e1.symm.trans (e0.symm.trans e3)
  have hP : b.1.obj ⟨⟨0⟩⟩ = QCat.point.{u} := congrArg (fun σ => σ.obj ⟨⟨0⟩⟩) b.2
  have v : (b.1.obj ⟨⟨0⟩⟩).obj _⦋0⦌ := by
    rw [hP]; exact stdSimplex.obj₀Equiv.symm 0
  have e : b.1.obj ⟨⟨0⟩⟩ ⟶ b.1.obj ⟨⟨1⟩⟩ :=
    (SimplicialCategory.homEquiv' _ _).symm ((b.1.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _
      (SimplicialCategory.homEquiv' _ _
        { I := {⟨0⟩, ⟨1⟩}, left := Or.inl rfl, right := Or.inr rfl
          left_le := by rintro k (rfl | rfl) <;> decide
          le_right := by rintro k (rfl | rfl) <;> decide }))
  exact hD ▸ ⟨e.hom.app _ v⟩

/-- A map with a vertex over `x` is classified by no `χ` whose value at `x` is an ∞-category
without objects.
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem IsClassifiedBy.not_of_isEmpty {E O : SSet.{u}} (q : E ⟶ O)
    (χ : uliftFunctor.{u + 1, u}.obj O ⟶ catInftyK.{u}) (e : E _⦋0⦌)
    (D : QCat.KanCore.{u}) (hχ : χ.app _ (ULift.up (q.app _ e)) = catVertex D)
    (hD : IsEmpty ((show QCat.{u} from D).obj _⦋0⦌)) : ¬ IsClassifiedBy q χ := by
  rintro ⟨F, hF, -⟩
  let z : universalFamily.{u} _⦋0⦌ :=
    (pullback.snd χ universalFamily.proj).app _ (F.app _ (ULift.up e))
  have hz : universalFamily.proj.app _ z = catVertex D := by
    have := congrFun (congrArg (fun f => f.app (Opposite.op ⦋0⦌))
      (pullback.condition (f := χ) (g := universalFamily.proj.{u}))) (F.app _ (ULift.up e))
    refine (this.symm.trans ?_).trans hχ
    have h2 := congrFun (congrArg (fun f => f.app (Opposite.op ⦋0⦌)) hF) (ULift.up e)
    exact congrArg (χ.app _) h2
  obtain ⟨x⟩ := universalFamily.nonempty_of_vertex D z hz
  exact hD.false x

/-- The constant functor `N(Fin∗)_⟨1⟩ → Cat_∞` at the empty ∞-category does not classify the
underlying map of the identity `N(Fin∗) → N(Fin∗)`, whose fibre over `⟨1⟩` has an object.
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem IsCatClassifyingFunctor.not_const_empty :
    ¬ IsCatClassifyingFunctor (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})
      (const (catVertex (show QCat.KanCore.{u} from
        (⟨(Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1},
          ⟨fun _ _ σ₀ _ _ => (σ₀.app (op ⦋0⦌) (horn.const _ _ 0 (op ⦋0⦌))).elim⟩⟩ :
            QCat.{u})))) := by
  rintro ⟨F, hF, hE⟩
  exact IsClassifiedBy.not_of_isEmpty _ _
    (yonedaEquiv (pullback.lift (const (X := Δ[0]) (finStarVertex 1)) (𝟙 Δ[0])
      (by simp only [Category.comp_id, Category.id_comp]))) _ rfl ⟨fun x => PEmpty.elim x⟩
    ⟨F, hF, hE⟩

end SSet

namespace AdditionalLemmas

open SSet CategoryTheory Limits Simplicial Opposite SimplicialCategory MonoidalCategory

/-- Evaluating a map out of the point and taking the constant map at the value gives the
map back. -/
theorem fromEHomStdSimplexZero_toEHomStdSimplexZero (B : SSet.{u}) :
    B.fromEHomStdSimplexZero ≫ B.toEHomStdSimplexZero = 𝟙 _ := by
  ext n h
  refine Functor.functorHom_ext fun m g => ?_
  ext x
  have hn := ConcreteCategory.congr_hom (h.naturality g (𝟙 n))
    (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
  have hx : (Δ[0] : SSet.{u}).map g
      (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)) = x :=
    (subsingleton_stdSimplex_zero m).elim _ _
  have hf : (ConcreteCategory.hom ((unop (coyoneda.rightOp.obj n)).map g)) (𝟙 n) = g := by
    simp
  refine hn.symm.trans ?_
  rw [hf]
  exact congrArg (fun y => (ConcreteCategory.hom (h.app m g)) y) hx

/-- A categorical equivalence induces an equivalence of homotopy categories. -/
theorem isEquivalence_hoFunctor_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : IsCategoricalEquivalence f) : (hoFunctor.map f).toFunctor.IsEquivalence := by
  have he (B : SSet.{u}) : (hoFunctor.map B.fromEHomStdSimplexZero).toFunctor.IsEquivalence :=
    have : IsIso B.fromEHomStdSimplexZero :=
      ⟨B.toEHomStdSimplexZero, fromEHomStdSimplexZero_toEHomStdSimplexZero B,
        toEHomStdSimplexZero_fromEHomStdSimplexZero B⟩
    (Cat.equivOfIso (asIso (hoFunctor.map B.fromEHomStdSimplexZero))).isEquivalence_functor
  have := h Δ[0]
  have := he X
  have := he Y
  have key : hoEHomMap Δ[0] f ⋙ (hoFunctor.map Y.fromEHomStdSimplexZero).toFunctor =
      (hoFunctor.map X.fromEHomStdSimplexZero).toFunctor ⋙ (hoFunctor.map f).toFunctor := by
    rw [hoEHomMap, ← Cat.Hom.comp_toFunctor, ← Functor.map_comp,
      fromEHomStdSimplexZero_naturality, Functor.map_comp, Cat.Hom.comp_toFunctor]
  have : ((hoFunctor.map X.fromEHomStdSimplexZero).toFunctor ⋙
      (hoFunctor.map f).toFunctor).IsEquivalence := key ▸ inferInstance
  exact Functor.isEquivalence_of_comp_left (hoFunctor.map X.fromEHomStdSimplexZero).toFunctor _

/-- The nerve of a small category, lifted to the next universe, is the nerve of the
lifted category. -/
def uliftNerveIso (C : Type u) [SmallCategory C] :
    uliftFunctor.{u + 1, u}.obj (nerve C) ≅ nerve (AsSmall.{u + 1} C) where
  hom := { app _ := ↾fun s => s.down ⋙ AsSmall.up, naturality _ _ _ := rfl }
  inv := { app _ := ↾fun s => ULift.up (s ⋙ AsSmall.down), naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- If one functor `χ` to `Cat_∞` classifies maps out of the nerves of two categories, the two
categories are equivalent: `χ` determines the total space of what it classifies.
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem nonempty_equivalence_of_isClassifiedBy {C C' : Type u} [SmallCategory C]
    [SmallCategory C'] {O : SSet.{u}} {q : nerve C ⟶ O} {q' : nerve C' ⟶ O}
    {χ : uliftFunctor.{u + 1, u}.obj O ⟶ catInftyK.{u}} (h : IsClassifiedBy q χ)
    (h' : IsClassifiedBy q' χ) : Nonempty (C ≌ C') := by
  obtain ⟨F, -, hF⟩ := h
  obtain ⟨F', -, hF'⟩ := h'
  have e (D : Type u) [SmallCategory D] {P : SSet.{u + 1}}
      (G : uliftFunctor.{u + 1, u}.obj (nerve D) ⟶ P) (hG : IsCategoricalEquivalence G) :
      Nonempty (D ≌ hoFunctor.obj P) := by
    have := isEquivalence_hoFunctor_map hG
    exact ⟨AsSmall.equiv.trans <| (hoNerveTo (AsSmall.{u + 1} D)).asEquivalence.symm.trans <|
      (Cat.equivOfIso (hoFunctor.mapIso (uliftNerveIso D))).symm.trans
        (hoFunctor.map G).toFunctor.asEquivalence⟩
  obtain ⟨a⟩ := e C F hF
  obtain ⟨b⟩ := e C' F' hF'
  exact ⟨a.trans b.symm⟩

/-- A functor to `Cat_∞` records how transports compose. Over the nerve of `ℤ/2`, the projections
from the nerves of `ℤ/4` and of `ℤ/2 × ℤ/2` both have the nerve of `ℤ/2` as fibre, and transport
along every edge is the identity of the fibre; no functor classifies both.
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
theorem not_isClassifiedBy_cyclic_and_klein :
    ¬ ∃ χ : uliftFunctor.{1, 0}.obj (nerve (SingleObj (Multiplicative (ZMod 2)))) ⟶ catInftyK.{0},
      IsClassifiedBy (nerveMap (SingleObj.mapHom _ _
        (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom.toMultiplicative)) χ ∧
      IsClassifiedBy (nerveMap (SingleObj.mapHom _ _
        (AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative)) χ := by
  rintro ⟨χ, h, h'⟩
  obtain ⟨e⟩ := nonempty_equivalence_of_isClassifiedBy h h'
  let g : SingleObj.star (Multiplicative (ZMod 4)) ⟶ SingleObj.star _ :=
    Multiplicative.ofAdd (1 : ZMod 4)
  have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x * x = 1 := by decide
  have hg : e.functor.map (g ≫ g) = e.functor.map (𝟙 _) := by
    rw [e.functor.map_comp, e.functor.map_id]
    exact h2 _
  have h4 : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) = 1 :=
    e.functor.map_injective hg
  exact absurd h4 (by decide)

end AdditionalLemmas
