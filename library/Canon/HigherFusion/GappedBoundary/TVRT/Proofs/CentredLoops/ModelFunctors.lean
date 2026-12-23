import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.TwoVectModel
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.FiniteModels

/-!
# Bimodule functors of finite models and 3-morphisms of braided fusion categories

## Main results

* `FurtherNotions.CentredLoops.FiniteModel.exists_three`: bimodule functors extend to 3-morphisms.
* `FurtherNotions.CentredLoops.FiniteModel.exists_hom`: 3-morphisms restrict to bimodule functors.
* `FurtherNotions.CentredLoops.FiniteModel.bijective_four`: the transformations correspond.
* `FurtherNotions.CentredLoops.FiniteModel.four_hcomp`: so do their horizontal composites.
-/

open CategoryTheory Bicategory PrTensor TensorCat FurtherProofs.WittPowers

noncomputable section

namespace FurtherNotions.CentredLoops.FiniteModel

variable {S : SubBrTens ℂ} {N N' : S.Two (unitOne S) (unitOne S)} (m : FiniteModel N)
  (m' : FiniteModel N')

/-- The 3-morphism `F` extends the bimodule functor `f`. -/
abbrev Extends (f : m.cat ⟶ m'.cat) (F : S.Three N N') : Type _ :=
  f.toFunctor ⋙ m'.incl ≅ m.incl ⋙ functorOf F

/-- Bimodule functors of the models extend to 3-morphisms. -/
theorem exists_three (hS : S.IsBrFus) (f : m.cat ⟶ m'.cat) :
    ∃ F : S.Three N N', Nonempty (m.Extends m' f F) := by
  have := m.isSemisimple
  have := m.additive
  have := m.linear
  have := m'.additive
  have := m'.linear
  have := f.isRightExactLinear.1
  have := f.isRightExactLinear.2.1
  obtain ⟨Φ, h₁, h₂, e⟩ := exists_extension (k := ℂ) m.isIndCompletion
    m'.isIndCompletion f.toFunctor
  obtain ⟨F, rfl⟩ := CentredLoops.exists_three hS h₁ h₂
  exact ⟨F, e⟩

/-- 3-morphisms restrict to bimodule functors of the models. -/
theorem exists_hom (hS : S.IsBrFus) (F : S.Three N N') :
    ∃ f : m.cat ⟶ m'.cat, Nonempty (m.Extends m' f F) := by
  have := m.isSemisimple
  have := m.additive
  have := m.linear
  have := m'.additive
  have := m'.linear
  have := (isCocontinuousLinear_functorOf F).1
  have := (isCocontinuousLinear_functorOf F).2.1
  obtain ⟨g, _, _, e⟩ := exists_restriction (k := ℂ) m.isIndCompletion m'.isIndCompletion
    (preservesCompactObjects_functorOf hS F)
  obtain ⟨f, rfl⟩ := FurtherProofs.CatC.exists_toFunctor_eq m.cat m'.cat g
  exact ⟨f, e⟩

variable {m m'} {f f' f'' : m.cat ⟶ m'.cat} {F F' F'' : S.Three N N'} (σ : m.Extends m' f F)
  (σ' : m.Extends m' f' F') (σ'' : m.Extends m' f'' F'')

variable (m) in
/-- 4-morphisms agree as soon as they agree on the objects of the model. -/
theorem four_ext {Φ Ψ : F.1 ⟶ F'.1}
    (h : ∀ x, Φ.1.app (m.incl.obj x) = Ψ.1.app (m.incl.obj x)) : Φ = Ψ := by
  have := (isCocontinuousLinear_functorOf F).2.2
  exact Subtype.ext (HigherFusion.IndExtension.hom_ext m.isIndCompletion h)

/-- The extension of a transformation of bimodule functors to a 4-morphism. -/
def four (φ : f ⟶ f') : F.1 ⟶ F'.1 :=
  have := (isCocontinuousLinear_functorOf F).2.2
  fourOf (existsUnique_extend σ σ' m.isIndCompletion φ.1).choose

/-- The extension of a transformation at the objects of the model. -/
theorem four_app (φ : f ⟶ f') (x : m.cat.carrier) : (four σ σ' φ).1.app (m.incl.obj x) =
    σ.inv.app x ≫ m'.incl.map (φ.1.app x) ≫ σ'.hom.app x := by
  have := (isCocontinuousLinear_functorOf F).2.2
  have h := (existsUnique_extend σ σ' m.isIndCompletion φ.1).choose_spec.1 x
  rw [h, ← Category.assoc, ← NatTrans.comp_app, σ.inv_hom_id]
  exact (Category.id_comp _).symm

/-- The extension of the identity. -/
theorem four_id : four σ σ (𝟙 f) = 𝟙 F.1 := by
  refine m.four_ext fun x => (four_app σ σ _ x).trans ?_
  change σ.inv.app x ≫ m'.incl.map (𝟙 _) ≫ σ.hom.app x = 𝟙 _
  rw [m'.incl.map_id]
  exact (congrArg _ (Category.id_comp _)).trans (σ.inv_hom_id_app x)

/-- The extension of a composite. -/
theorem four_comp (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    four σ σ'' (φ ≫ ψ) = four σ σ' φ ≫ four σ' σ'' ψ := by
  refine m.four_ext fun x => (four_app σ σ'' _ x).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (four_app σ σ' φ x) (four_app σ' σ'' ψ x)).symm
  change σ.inv.app x ≫ m'.incl.map (φ.1.app x ≫ ψ.1.app x) ≫ σ''.hom.app x =
    (σ.inv.app x ≫ m'.incl.map (φ.1.app x) ≫ σ'.hom.app x) ≫
      σ'.inv.app x ≫ m'.incl.map (ψ.1.app x) ≫ σ''.hom.app x
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- Every 4-morphism extends exactly one transformation. -/
theorem bijective_four : Function.Bijective (four σ σ') := by
  refine ⟨fun φ ψ h => ?_, fun Φ => ?_⟩
  · have := m'.isIndCompletion.faithful
    refine Subtype.ext (NatTrans.ext (funext fun x => m'.incl.map_injective ?_))
    have e := ((four_app σ σ' φ x).symm.trans
      (congrArg (fun Φ : F.1 ⟶ F'.1 => Φ.1.app (m.incl.obj x)) h)).trans (four_app σ σ' ψ x)
    exact (cancel_mono (σ'.hom.app x)).1 ((cancel_epi (σ.inv.app x)).1 e)
  · obtain ⟨φ, hφ, -⟩ := existsUnique_restrict σ σ' m'.isIndCompletion Φ.1
    refine ⟨⟨φ, FusionFieldTheory.isBimoduleTransformation_vect φ⟩, m.four_ext fun x => ?_⟩
    refine (four_app σ σ' _ x).trans ((congrArg _ (hφ x)).trans ?_)
    rw [← Category.assoc, σ.inv_hom_id_app]
    exact Category.id_comp _

/-- Two 3-morphisms that extend one bimodule functor are isomorphic. -/
def threeIso (σ' : m.Extends m' f F') : F.1 ≅ F'.1 where
  hom := four σ σ' (𝟙 f)
  inv := four σ' σ (𝟙 f)
  hom_inv_id := by rw [← four_comp, Category.comp_id, four_id]
  inv_hom_id := by rw [← four_comp, Category.comp_id, four_id]

variable (m) in
/-- The identity extends the identity. -/
def idExtends : m.Extends m (𝟙 m.cat) ⟨𝟙 N.1, S.three_id N.2⟩ :=
  Functor.leftUnitor m.incl ≪≫ (Functor.rightUnitor m.incl).symm

variable {N'' : S.Two (unitOne S) (unitOne S)} {m'' : FiniteModel N''} {g g' : m'.cat ⟶ m''.cat}
  {G G' : S.Three N' N''} (τ : m'.Extends m'' g G) (τ' : m'.Extends m'' g' G')

/-- Composites extend composites. -/
def compExtends : m.Extends m'' (f ≫ g) ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩ :=
  NatIso.ofComponents (fun x => τ.app (f.toFunctor.obj x) ≪≫ (functorOf G).mapIso (σ.app x))
    fun {x y} h => by
      have h₁ := τ.hom.naturality (f.toFunctor.map h)
      have h₂ := congrArg (functorOf G).map (σ.hom.naturality h)
      rw [Functor.map_comp, Functor.map_comp] at h₂
      change m''.incl.map (g.toFunctor.map (f.toFunctor.map h)) ≫ τ.hom.app _ ≫
          (functorOf G).map (σ.hom.app y) =
        (τ.hom.app _ ≫ (functorOf G).map (σ.hom.app x)) ≫
          (functorOf G).map ((functorOf F).map (m.incl.map h))
      rw [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (functorOf G).map _) h₁).trans
        ((Category.assoc _ _ _).trans (congrArg (τ.hom.app _ ≫ ·) h₂)))

/-- The extension of a horizontal composite. -/
theorem four_hcomp (φ : f ⟶ f') (ψ : g ⟶ g') :
    four (compExtends σ τ) (compExtends σ' τ') (φ ▷ g ≫ f' ◁ ψ) =
      four σ σ' φ ▷ G.1 ≫ F'.1 ◁ four τ τ' ψ := by
  refine m.four_ext fun x => (four_app _ _ _ x).trans ?_
  let s : m'.incl.obj (f'.toFunctor.obj x) ⟶ (functorOf F').obj (m.incl.obj x) := σ'.hom.app x
  let r : (functorOf F).obj (m.incl.obj x) ⟶ m'.incl.obj (f.toFunctor.obj x) := σ.inv.app x
  let t (y : m'.cat.carrier) :
      (functorOf G).obj (m'.incl.obj y) ⟶ m''.incl.obj (g.toFunctor.obj y) :=
    τ.inv.app y
  have h₁ : (functorOf G).map s ≫ (four τ τ' ψ).1.app ((functorOf F').obj (m.incl.obj x)) =
      t (f'.toFunctor.obj x) ≫ m''.incl.map (ψ.1.app (f'.toFunctor.obj x)) ≫
        τ'.hom.app (f'.toFunctor.obj x) ≫ (functorOf G').map s := by
    refine ((four τ τ' ψ).1.naturality s).trans ((congrArg (· ≫ _) (four_app τ τ' ψ _)).trans ?_)
    simp only [Category.assoc]
    rfl
  have h₂ : (functorOf G).map (m'.incl.map (φ.1.app x)) ≫ t (f'.toFunctor.obj x) =
      t (f.toFunctor.obj x) ≫ m''.incl.map (g.toFunctor.map (φ.1.app x)) :=
    τ.inv.naturality (φ.1.app x)
  have h₃ : (four σ σ' φ).1.app (m.incl.obj x) = r ≫ m'.incl.map (φ.1.app x) ≫ s :=
    four_app σ σ' φ x
  change ((functorOf G).map r ≫ t (f.toFunctor.obj x)) ≫
      m''.incl.map (g.toFunctor.map (φ.1.app x) ≫ ψ.1.app (f'.toFunctor.obj x)) ≫
        τ'.hom.app (f'.toFunctor.obj x) ≫ (functorOf G').map s =
    (functorOf G).map ((four σ σ' φ).1.app (m.incl.obj x)) ≫
      (four τ τ' ψ).1.app ((functorOf F').obj (m.incl.obj x))
  rw [h₃, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, h₁, reassoc_of% h₂]

end FurtherNotions.CentredLoops.FiniteModel
