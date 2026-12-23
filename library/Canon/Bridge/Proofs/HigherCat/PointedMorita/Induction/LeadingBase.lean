import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.LeadingOver
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.JoinStage

/-!
# The bases of the levels beside a leading block

The base of the levels at a multi-simplex with a block `a` in front is, naturally in the other
block, the product of the base of the levels at the other block and the chains of maps into `a`,
over the multi-simplices joined the same way.

## Main definitions

* `HigherCat.Bridge.leadingBaseMap`

## Main results

* `HigherCat.Bridge.bijective_leadingBaseMap`
* `HigherCat.Bridge.leadingBaseMap_natural`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift lift_fst)
open Canon (MultiSimplex)

namespace HigherCat.Bridge

variable {r : ℕ} (a : MultiSimplex r) (m : ℕ)

/-- The multi-simplices with `a` in front. -/
abbrev leadingIndex : MultiSimplex (m + 1) ⥤ MultiSimplex (r + m + 1) :=
  Prod.sectR a (MultiSimplex (m + 1)) ⋙ MultiSimplex.joinIndex r (m + 1)

/-- The first indices of a multi-simplex with `a` in front. -/
theorem leadingIndex_firstIndices :
    MultiSimplex.firstIndices m ⋙ Prod.sectR a (MultiSimplex m) ⋙ MultiSimplex.joinIndex r m =
      leadingIndex a m ⋙ MultiSimplex.firstIndices (r + m) := by
  refine Functor.pi_ext _ _ fun j => ?_
  refine Fin.addCases (motive := fun j : Fin (r + m) =>
    MultiSimplex.firstIndices m ⋙ Prod.sectR a _ ⋙ (MultiSimplex.joinIndex r m ⋙
        Pi.eval (fun _ => SimplexCategory) j) =
      Prod.sectR a _ ⋙ (MultiSimplex.joinIndex r (m + 1) ⋙
        Pi.eval (fun _ => SimplexCategory) j.castSucc)) (fun i => ?_) (fun i => ?_) j
  · rw [MultiSimplex.joinIndex_eval_castAdd]
    exact (congrArg (Prod.sectR a (MultiSimplex (m + 1)) ⋙ ·)
      (MultiSimplex.joinIndex_eval_castAdd (n := m + 1) i)).symm
  · rw [MultiSimplex.joinIndex_eval_natAdd]
    exact (congrArg (Prod.sectR a (MultiSimplex (m + 1)) ⋙ ·)
      (MultiSimplex.joinIndex_eval_natAdd (k := r) i.castSucc)).symm

/-- The last index of a multi-simplex with `a` in front. -/
theorem leadingIndex_last :
    Pi.eval (fun _ : Fin (m + 1) => SimplexCategory) (Fin.last m) =
      leadingIndex a m ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.last (r + m)) := by
  exact (congrArg (Prod.sectR a (MultiSimplex (m + 1)) ⋙ ·)
    (MultiSimplex.joinIndex_eval_natAdd (k := r) (Fin.last m))).symm

/-- A pairing of the first factor with a third one is natural in the first two. -/
theorem lift_whiskerRight_natural {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A A' B B' D D' E E' X : C} {u : A ⊗ X ⟶ D} {u' : A' ⊗ X ⟶ D'} {w : B ⟶ E} {w' : B' ⟶ E'}
    (f : A' ⟶ A) (f' : B' ⟶ B) (g : D' ⟶ D) (g' : E' ⟶ E)
    (h : f ▷ X ≫ u = u' ≫ g) (h' : f' ≫ w = w' ≫ g') :
    (f ⊗ₘ f') ▷ X ≫ lift (lift (fst _ _ ≫ fst A B) (snd _ _) ≫ u) (fst _ _ ≫ snd A B ≫ w) =
      lift (lift (fst _ _ ≫ fst A' B') (snd _ _) ≫ u') (fst _ _ ≫ snd A' B' ≫ w') ≫ (g ⊗ₘ g') := by
  rw [CartesianMonoidalCategory.lift_map, Category.assoc, Category.assoc (fst (A' ⊗ B') X),
    Category.assoc (snd A' B'), ← h, ← h']
  ext
  · simp only [Category.assoc, lift_fst]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext <;> simp
  · simp

variable {m} (v : MultiSimplex (m + 1))

/-- The chains of maps into the first indices beside a leading block. -/
noncomputable def leadingFirstChains :
    nerve (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ⊗ nerve (Over a)ᵒᵖ ⟶
      nerve (Over ((MultiSimplex.firstIndices (r + m)).obj ((leadingIndex a m).obj v)))ᵒᵖ :=
  MultiSimplex.leadingChains a ((MultiSimplex.firstIndices m).obj v) ≫
    nerveMap (Over.map ((eqToHom (leadingIndex_firstIndices a m)).app v)).op

/-- The product of the base of the levels at `v` and the chains of maps into `a`, as the base of
the levels at `v` with `a` in front. -/
noncomputable def leadingBaseMap :
    (levelBase m).obj v ⊗ nerve (Over a)ᵒᵖ ⟶ (levelBase (r + m)).obj ((leadingIndex a m).obj v) :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ leadingFirstChains a v)
    (fst _ _ ≫ snd _ _ ≫ SSet.stdSimplex.map ((eqToHom (leadingIndex_last a m)).app v))

/-- The pairs of bases cover the base bijectively. -/
theorem bijective_leadingBaseMap (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((leadingBaseMap a v).app k) := by
  have h₁ : Function.Bijective ((leadingFirstChains a v).app k) := by
    show Function.Bijective
      ((nerveMap (Over.map _).op).app k ∘ (MultiSimplex.leadingChains a _).app k)
    refine Function.Bijective.comp ?_ (MultiSimplex.bijective_leadingChains a _ k)
    have e : ∀ {x y : MultiSimplex (r + m)} (f : x ⟶ y), IsIso f →
        Function.Bijective ((nerveMap (Over.map f).op).app k) := by
      intro x y f _
      have h : ∀ {p q : MultiSimplex (r + m)} (g : p ⟶ q) [IsIso g],
          Over.map g ⋙ Over.map (inv g) = 𝟭 _ := fun g _ => by
        rw [← Over.mapComp_eq, IsIso.hom_inv_id, Over.mapId_eq]
      refine Function.bijective_iff_has_inverse.2
        ⟨(nerveMap (Over.map (inv f)).op).app k, fun σ => ?_, fun σ => ?_⟩
      · exact congrArg (fun Φ : Over x ⥤ Over x => (nerveMap Φ.op).app k σ) (h f)
      · have h' : Over.map (inv f) ⋙ Over.map f = 𝟭 _ := by
          rw [← Over.mapComp_eq, IsIso.inv_hom_id, Over.mapId_eq]
        exact congrArg (fun Φ : Over y ⥤ Over y => (nerveMap Φ.op).app k σ) h'
    exact e _ ((eqToIso (leadingIndex_firstIndices a m)).app v).isIso_hom
  have h₂ : Function.Bijective ((SSet.stdSimplex.map.{0}
      ((eqToHom (leadingIndex_last a m)).app v)).app k) :=
    (isIso_iff_bijective _).1 ((NatTrans.isIso_iff_isIso_app _).1
      ((SSet.stdSimplex.{0}.mapIso ((eqToIso (leadingIndex_last a m)).app v)).isIso_hom) k)
  exact ⟨fun x y h => Prod.ext
      (Prod.ext (congrArg Prod.fst (h₁.1 (congrArg Prod.fst h :) :) :)
        (h₂.1 (congrArg Prod.snd h :)))
      (congrArg Prod.snd (h₁.1 (congrArg Prod.fst h :) :) :),
    fun z => ⟨(((h₁.2 z.1).choose.1, (h₂.2 z.2).choose), (h₁.2 z.1).choose.2),
      Prod.ext (h₁.2 z.1).choose_spec (h₂.2 z.2).choose_spec⟩⟩

/-- The pairs of bases are natural in the other block. -/
theorem leadingBaseMap_natural {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    (levelBase m).map g ▷ _ ≫ leadingBaseMap a v =
      leadingBaseMap a v' ≫ (levelBase (r + m)).map ((leadingIndex a m).map g) := by
  have hf : nerveMap (Over.map ((MultiSimplex.firstIndices m).map g)).op ▷ _ ≫
      leadingFirstChains a v =
        leadingFirstChains a v' ≫ nerveMap (Over.map ((MultiSimplex.firstIndices (r + m)).map
          ((leadingIndex a m).map g))).op := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (MultiSimplex.leadingChains_whiskerRight a _ ((MultiSimplex.firstIndices m).map g))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) (SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    have h : ∀ {x y z w : MultiSimplex (r + m)} (f : x ⟶ y) (f' : y ⟶ w) (g : x ⟶ z) (g' : z ⟶ w),
        f ≫ f' = g ≫ g' → ∀ σ : (nerve (Over x)ᵒᵖ).obj k,
          (nerveMap (Over.map f').op).app k ((nerveMap (Over.map f).op).app k σ) =
            (nerveMap (Over.map g').op).app k ((nerveMap (Over.map g).op).app k σ) := by
      intro x y z w f f' g g' hfg σ
      exact congrArg (fun Φ : Over x ⥤ Over w => (nerveMap Φ.op).app k σ)
        ((Over.mapComp_eq f f').symm.trans ((congrArg Over.map hfg).trans (Over.mapComp_eq g g')))
    exact h _ _ _ _ ((eqToHom (leadingIndex_firstIndices a m)).naturality g) σ
  exact lift_whiskerRight_natural _ _ _ _ hf
    ((SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map
      ((eqToHom (leadingIndex_last a m)).naturality g)).trans (SSet.stdSimplex.map_comp _ _)))

end HigherCat.Bridge
