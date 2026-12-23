import Canon.Lemmas.Checks.PointedMorita.FlagGrids
import Canon.Lemmas.Checks.PointedMorita.Objects
import Canon.Lemmas.HigherCat.UnderlyingSegalCells

/-!
# The cells of a Morita category are iterated bimodules

Let `B` be a Morita `Γ`-object of the rows `π`, with `n` multiplications.  A composite algebra of
shape `K` in the row at `(0, …, 0)` gives a cell of shape `K` of `B⟨1⟩` if it is globular: it
depends on the morphisms to `K` only as far as their first constant component.

## Main results

* `Checks.PointedMorita.exists_isCellOf`: every globular composite algebra gives a cell.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat NUpleSimplicialSpace ComparisonTheorems.TCPresentation StrongArrows
open FactorizationHomology

namespace Checks.PointedMorita

variable {m n : ℕ}

/-- Functors with the same objects and the same image under a faithful functor are equal. -/
theorem functor_eq_of_comp_eq {A B C : Type*} [Category A] [Category B] [Category C] (p : B ⥤ C)
    [p.Faithful] {F G : A ⥤ B} (h : ∀ X, F.obj X = G.obj X) (h' : F ⋙ p = G ⋙ p) : F = G := by
  refine CategoryTheory.Functor.ext h fun X Y φ => p.map_injective ?_
  rw [p.map_comp, p.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h' φ

/-- Two morphisms to `K` that agree as far as the first constant component induce the same functor
to globular morphisms. -/
theorem overMap_op_comp_toGlobular {L K : Fin n → SimplexCategory}
    {f g : DeltaN.of.{u} L ⟶ DeltaN.of K} {d : Fin n} (h : ∀ i ≤ d, f i = g i)
    (hd : IsConstantAt f d) :
    (Over.map f).op ⋙ toGlobular.{u} K = (Over.map g).op ⋙ toGlobular K := by
  refine functor_eq_of_comp_eq (CategoryOfElements.π _) (fun X => ?_) rfl
  refine congrArg (Sigma.mk (op X.unop.left)) (Quotient.sound (.inr ⟨d, fun i hi => ?_, ?_⟩))
  · exact congrArg (X.unop.hom i ≫ ·) (h i hi)
  · obtain ⟨v, hv⟩ := hd
    exact ⟨v, (congrArg (X.unop.hom d ≫ ·) hv).trans rfl⟩

/-- Two morphisms to `K` that agree as far as the first constant component induce the same map to
globular morphisms. -/
theorem overFunctor_map_comp_toGlobular {L K : Fin n → SimplexCategory} {f g : L ⟶ K} {d : Fin n}
    (h : ∀ i ≤ d, f i = g i) (hd : ∃ v, f d = SimplexCategory.const _ _ v) :
    (NDelta.overFunctor.{u} n).map f ≫ nerveMap (toGlobular.{u} K) =
      (NDelta.overFunctor.{u} n).map g ≫ nerveMap (toGlobular.{u} K) :=
  congrArg nerveMap (overMap_op_comp_toGlobular (f := (DeltaN.lift.{u} n).map f)
    (g := (DeltaN.lift.{u} n).map g) h hd)

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {K : Fin (n + 1 + m) → SimplexCategory}

/-- The restriction of a constant chain of maps depends only on the restriction of its value. -/
theorem map_chainMap_symm_const {k : SegalGamma} {L : Fin (n + 1 + m) → SimplexCategory}
    {f g : L ⟶ K}
    (hd : (dropFunctor (n + 1) m).map f = (dropFunctor (n + 1) m).map g)
    {v : ((ihom (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) ⊗
        NDelta.{u} n)) _⦋0⦌}
    (hv : (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map f)) ≫
        (homVertexEquiv _ _).symm v =
      (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map g)) ≫
        (homVertexEquiv _ _).symm v) :
    (((rowsAmbient 𝒱 n).obj k).map f.op).app _ (chainMap.symm (SSet.const v)) =
      (((rowsAmbient 𝒱 n).obj k).map g.op).app _ (chainMap.symm (SSet.const v)) := by
  refine chainMap.injective ?_
  rw [chainMap_map, chainMap_map, Equiv.apply_symm_apply, hd]
  simp only [SSet.comp_const, SSet.const_comp]
  refine congrArg SSet.const ((homVertexEquiv _ _).symm.injective ?_)
  have key (h : L ⟶ K) := (InfinityCat.homVertexEquiv_symm_pre_app ((NDelta.overFunctor.{u} n).map
    ((initFunctor n).map ((takeFunctor (n + 1) m).map h))) _).trans
      (congrArg (_ ≫ ·) (homVertexEquiv_symm_map_app ((ihom (gammaUnder.{u}.obj (op k))).map
        (𝒱.map ((dropFunctor (n + 1) m).map g).op) ▷ NDelta.{u} n) v))
  exact (key f).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hv).trans ((Category.assoc _ _ _).trans (key g).symm)))

variable {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}

/-- Every globular composite algebra in the row at `(0, …, 0)` gives a cell of the Morita
category. -/
theorem exists_isCellOf (hι : IsAlgRowsEmbedding π ι) (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B)
    (hK : ∀ i : Fin (n + 1 + m), n ≤ (i : ℕ) → K i = ⦋0⦌)
    {X : nerve (Globular.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) ⟶
      (deltaPower (π.app (op (zeroIndex m))) n (1 : ℕ) : SSet.{u})}
    (hX : DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n (1 : ℕ)) _
      (nerveMap (toGlobular _) ≫ X)) :
    ∃ f : ((B.obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      IsCellOf ι i ((nerveMap (toGlobular _) ≫ X) ≫ evalOne (π.app (op (zeroIndex m))) n) f := by
  obtain ⟨b, hb⟩ := exists_rowAlg_degenerate (k := (1 : ℕ)) hι K hX
  obtain ⟨y, hy⟩ := (exists_cell_iff (k := (1 : ℕ)) (K := K) hι
    (chainMap.symm (SSet.const b ≫ rowMaps _ _ _ _ _))).2
      ⟨SSet.const b, (chainMap.apply_symm_apply _).symm⟩
  obtain ⟨z, hz⟩ := exists_underlyingSegalCounit_app_eq_of_degenerate (Y.obj (1 : ℕ)) (x := y)
    fun L f g d hfg hd => by
      have hm := (hι (1 : ℕ) L).1
      have hinj : Function.Injective (((ι.app (1 : ℕ)).app (op L)).app (op ⦋0⦌)) :=
        (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 hm) (op ⦋0⦌))
      have hn (f : L ⟶ K) := (congrArg (fun ψ => ψ.app (op ⦋0⦌) y)
        ((ι.app (1 : ℕ)).naturality f.op)).trans
          (congrArg (fun x => (((rowsAmbient 𝒱 n).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) x) hy)
      refine hinj ((hn f).trans (Eq.trans ?_ (hn g).symm))
      have h₀ : ∀ i : Fin (n + 1 + m), n ≤ (i : ℕ) → f i = g i := fun i hi => by
        have : Subsingleton (L i ⟶ K i) := by
          rw [hK i hi]
          infer_instance
        exact Subsingleton.elim _ _
      rw [SSet.const_comp]
      refine map_chainMap_symm_const (funext fun i => h₀ _ (by simp; omega)) ?_
      change _ ≫ rowValue b = _ ≫ rowValue b
      rw [hb]
      rcases lt_or_ge (d : ℕ) n with hdn | hdn
      · have e := overFunctor_map_comp_toGlobular.{u} (d := ⟨d, hdn⟩)
          (f := (initFunctor n).map ((takeFunctor (n + 1) m).map f))
          (g := (initFunctor n).map ((takeFunctor (n + 1) m).map g))
          (fun i hi => hfg _ (Fin.le_def.2 (Fin.le_def.1 hi))) hd
        have := congrArg (· ≫ X ≫ (deltaPower (π.app (op (zeroIndex m))) n (1 : ℕ)).ι ≫
          (ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).map
            (𝒱.map (toZero ((dropFunctor (n + 1) m).obj K)).op) ▷ NDelta.{u} n) e
        simp only [StrongArrows.degenerate, Category.assoc]
        exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))
      · have e : (initFunctor n).map ((takeFunctor (n + 1) m).map f) =
            (initFunctor n).map ((takeFunctor (n + 1) m).map g) :=
          funext fun i => hfg _ (Fin.le_def.2 (i.2.le.trans hdn))
        rw [e]
  refine ⟨_, z, ?_, rfl⟩
  have hy' : ((((underlyingSegalCounit (n + 1 + m)).app (Y.obj (1 : ℕ)) ≫
      ι.app (1 : ℕ)).app _).app (op ⦋0⦌) z) = chainMap.symm (SSet.const b ≫ rowMaps _ _ _ _ _) :=
    (congrArg (((ι.app (1 : ℕ)).app _).app (op ⦋0⦌)) hz).trans hy
  rw [hy', firstAlgebra_eq (chainMap.apply_symm_apply _).symm (hb.symm.trans
    (congrArg rowValue (InfinityCat.const_app_vertex b _).symm))]

end Checks.PointedMorita
