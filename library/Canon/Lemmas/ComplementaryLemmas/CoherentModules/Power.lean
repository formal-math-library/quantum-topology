import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre

/-!
# Families of diagrams in the fibres of a map

For a map `p : X ⟶ S` and a simplicial set `K` the simplicial set `power K p` over `S` has as its
simplices over `σ : Δ[n] ⟶ S` the maps `K ⊗ Δ[n] ⟶ X` over `σ`.  So its fibre over a vertex `s` is
the simplicial set of maps from `K` to the fibre of `p`, and it is a coCartesian fibration if `p`
is, with the pointwise coCartesian edges.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.power`, `ComplementaryLemmas.CoherentModules.powerProj`: the simplicial
  set and its map to `S`.
* `ComplementaryLemmas.CoherentModules.powerMk`: maps into it.
* `ComplementaryLemmas.CoherentModules.isCoCartesianFibration_powerProj`
* `ComplementaryLemmas.CoherentModules.isCoCartesianEdge_powerMk`: the pointwise coCartesian edges.
* `ComplementaryLemmas.CoherentModules.powerMap`, `ComplementaryLemmas.CoherentModules.powerPre`: functoriality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComplementaryLemmas

namespace CoherentModules

open MonoidalClosed (curry uncurry)

variable (K : SSet.{u}) {L X Y S : SSet.{u}} (p : X ⟶ S)

/-- The families of diagrams of shape `K` in the fibres of `p`. -/
noncomputable def power : SSet.{u} where
  obj n := {x : (K ⊗ SSet.stdSimplex.obj n.unop ⟶ X) × S.obj n //
    x.1 ≫ p = snd K _ ≫ SSet.yonedaEquiv.symm x.2}
  map f := ↾fun x => ⟨((K ◁ SSet.stdSimplex.map f.unop) ≫ x.1.1, S.map f x.1.2), by
    rw [Category.assoc, x.2, whiskerLeft_snd_assoc]
    exact congrArg (snd K _ ≫ ·) (SSet.yonedaEquiv_symm_naturality_left f.unop x.1.2)⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext
    ((congrArg (· ≫ x.1.1) ((congrArg (K ◁ ·) (SSet.stdSimplex.map_id n.unop)).trans
      (MonoidalCategory.whiskerLeft_id _ _))).trans (Category.id_comp _))
    (congrArg (fun f : S.obj n ⟶ S.obj n => f x.1.2) (S.map_id n)))
  map_comp {l m n} f g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext
    ((congrArg (· ≫ x.1.1) ((congrArg (K ◁ ·) (SSet.stdSimplex.map_comp g.unop f.unop)).trans
      (MonoidalCategory.whiskerLeft_comp _ _ _))).trans (Category.assoc _ _ _))
    (congrArg (fun f : S.obj l ⟶ S.obj n => f x.1.2) (S.map_comp f g)))

/-- The vertex of the base that a family of diagrams lies over. -/
noncomputable def powerProj : power K p ⟶ S where
  app _ := ↾fun x => x.1.2
  naturality _ _ _ := rfl

/-- A family of diagrams as a family of maps to the total space. -/
noncomputable def powerFun : power K p ⟶ (ihom K).obj X where
  app _ := ↾fun x => SSet.yonedaEquiv (curry x.1.1)
  naturality _ _ f := by
    ext x
    change SSet.yonedaEquiv (curry ((K ◁ SSet.stdSimplex.map f.unop) ≫ x.1.1)) = _
    rw [MonoidalClosed.curry_natural_left]
    exact (SSet.yonedaEquiv_naturality f.unop _).symm

/-- The square that defines the families of diagrams. -/
theorem isPullback_power :
    IsPullback (powerFun K p) (powerProj K p) ((ihom K).map p) (curry (snd K S)) where
  w := by
    ext n x
    change ((ihom K).map p).app _ (SSet.yonedaEquiv (curry x.1.1)) = (curry (snd K S)).app _ x.1.2
    rw [← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, x.2,
      ← whiskerLeft_snd, MonoidalClosed.curry_natural_left, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s => {
      app := fun n => ↾fun z => ⟨(uncurry (SSet.yonedaEquiv.symm z ≫ s.fst), s.snd.app _ z), by
        rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, s.condition,
          ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          whiskerLeft_snd, SSet.yonedaEquiv_symm_comp]⟩
      naturality := fun n m f => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        refine Subtype.ext (Prod.ext ?_
          (congrArg (fun h : s.pt.obj n ⟶ S.obj m => h z) (s.snd.naturality f)))
        change uncurry (SSet.yonedaEquiv.symm (s.pt.map f z) ≫ s.fst) =
          (K ◁ SSet.stdSimplex.map f.unop) ≫ uncurry (SSet.yonedaEquiv.symm z ≫ s.fst)
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc]
        exact congrArg (fun g => uncurry (g ≫ s.fst))
          (SSet.yonedaEquiv_symm_naturality_left f.unop z).symm })
    (fun s => by
      ext n z
      change SSet.yonedaEquiv (curry (uncurry (SSet.yonedaEquiv.symm z ≫ s.fst))) = s.fst.app _ z
      rw [MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    (fun s => rfl)
    (fun s m h₁ h₂ => by
      ext n z
      refine Subtype.ext (Prod.ext ?_ (congrArg (fun f : s.pt ⟶ S => f.app n z) h₂))
      have e : SSet.yonedaEquiv (curry (m.app n z).1.1) = s.fst.app _ z :=
        congrArg (fun f : s.pt ⟶ (ihom K).obj X => f.app n z) h₁
      change (m.app n z).1.1 = uncurry (SSet.yonedaEquiv.symm z ≫ s.fst)
      rw [SSet.yonedaEquiv_symm_comp, ← e, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry])⟩

variable {K p} {Z W : SSet.{u}}

/-- The map to the families of diagrams given by a map out of a product. -/
noncomputable def powerMk (φ : K ⊗ Z ⟶ X) (σ : Z ⟶ S) (h : φ ≫ p = snd K Z ≫ σ) :
    Z ⟶ power K p :=
  (isPullback_power K p).lift (curry φ) σ (by
    rw [← MonoidalClosed.curry_natural_right, h, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd])

/-- The projection of a map given by a map out of a product. -/
@[reassoc (attr := simp)]
theorem powerMk_proj (φ : K ⊗ Z ⟶ X) (σ : Z ⟶ S) (h : φ ≫ p = snd K Z ≫ σ) :
    powerMk φ σ h ≫ powerProj K p = σ :=
  (isPullback_power K p).lift_snd _ _ _

/-- The map to the maps out of `K` given by a map out of a product. -/
@[reassoc (attr := simp)]
theorem powerMk_fun (φ : K ⊗ Z ⟶ X) (σ : Z ⟶ S) (h : φ ≫ p = snd K Z ≫ σ) :
    powerMk φ σ h ≫ powerFun K p = curry φ :=
  (isPullback_power K p).lift_fst _ _ _

/-- Maps given by maps out of products are natural in the source. -/
theorem comp_powerMk (f : W ⟶ Z) (φ : K ⊗ Z ⟶ X) (σ : Z ⟶ S) (h : φ ≫ p = snd K Z ≫ σ) :
    f ≫ powerMk φ σ h = powerMk ((K ◁ f) ≫ φ) (f ≫ σ)
      (by rw [Category.assoc, h, whiskerLeft_snd_assoc]) := by
  apply (isPullback_power K p).hom_ext
  · rw [Category.assoc, powerMk_fun, powerMk_fun, MonoidalClosed.curry_natural_left]
  · rw [Category.assoc, powerMk_proj, powerMk_proj]

/-- Equal data give equal maps to the families of diagrams. -/
theorem powerMk_congr {φ φ' : K ⊗ Z ⟶ X} {σ σ' : Z ⟶ S} (e : φ = φ') (e' : σ = σ')
    (h : φ ≫ p = snd K Z ≫ σ) (h' : φ' ≫ p = snd K Z ≫ σ') : powerMk φ σ h = powerMk φ' σ' h' := by
  subst e e'
  rfl

/-- Every map to the families of diagrams is given by a map out of a product. -/
theorem exists_powerMk (f : Z ⟶ power K p) :
    ∃ (φ : K ⊗ Z ⟶ X) (h : φ ≫ p = snd K Z ≫ f ≫ powerProj K p),
      powerMk φ (f ≫ powerProj K p) h = f := by
  have h : uncurry (f ≫ powerFun K p) ≫ p = snd K Z ≫ f ≫ powerProj K p := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, (isPullback_power K p).w,
      ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd]
  refine ⟨_, h, (isPullback_power K p).hom_ext ?_ (powerMk_proj _ _ _)⟩
  rw [powerMk_fun, MonoidalClosed.curry_uncurry]

variable (K p)

/-- Families of diagrams in the fibres of a coCartesian fibration form a coCartesian fibration. -/
theorem isCoCartesianFibration_powerProj [Quasicategory S] (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (powerProj K p) :=
  (hp.ihom_map K).of_isPullback (isPullback_power K p)

variable {K p}

/-- A homotopy with coCartesian components is a coCartesian edge of the families of diagrams. -/
theorem isCoCartesianEdge_powerMk [Quasicategory S] (hp : InnerFibration p)
    (H : K ⊗ Δ[1] ⟶ X) (σ : Δ[1] ⟶ S) (h : H ≫ p = snd K Δ[1] ≫ σ)
    (hH : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) :
    IsCoCartesianEdge (powerProj K p) (SSet.yonedaEquiv (powerMk H σ h)) := by
  refine IsCoCartesianEdge.of_isPullback (isPullback_power K p) ?_
  refine isCoCartesianEdge_ihom_map hp _ fun k => ?_
  refine cast (congrArg (IsCoCartesianEdge p) ?_) (hH k)
  refine Eq.trans ?_ (congrArg (fun z => ((ihom.ev K).app X).app _ (K.σ 0 k, z))
    (SSet.yonedaEquiv_comp (powerMk H σ h) (powerFun K p)))
  rw [powerMk_fun, ← ev_app_component, ← Category.id_comp (curry H),
    ← lift_whiskerLeft, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-! ### Functoriality -/

/-- Postcomposition with a map over the base. -/
noncomputable def powerMap (K : SSet.{u}) {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p) :
    power K p ⟶ power K q where
  app _ := ↾fun x => ⟨(x.1.1 ≫ F, x.1.2), by rw [Category.assoc, hF, x.2]⟩
  naturality _ _ _ := rfl

/-- Postcomposition lies over the base. -/
@[reassoc (attr := simp)]
theorem powerMap_proj {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p) :
    powerMap K F hF ≫ powerProj K q = powerProj K p :=
  rfl

/-- Postcomposition on the underlying maps out of `K`. -/
@[reassoc (attr := simp)]
theorem powerMap_fun {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p) :
    powerMap K F hF ≫ powerFun K q = powerFun K p ≫ (ihom K).map F := by
  ext n x
  change SSet.yonedaEquiv (curry (x.1.1 ≫ F)) =
    ((ihom K).map F).app _ (SSet.yonedaEquiv (curry x.1.1))
  rw [MonoidalClosed.curry_natural_right, SSet.yonedaEquiv_comp]

/-- Postcomposition of a map given by a map out of a product. -/
theorem powerMk_map {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p) (φ : K ⊗ Z ⟶ X) (σ : Z ⟶ S)
    (h : φ ≫ p = snd K Z ≫ σ) :
    powerMk φ σ h ≫ powerMap K F hF = powerMk (φ ≫ F) σ (by rw [Category.assoc, hF, h]) := by
  apply (isPullback_power K q).hom_ext
  · rw [Category.assoc, powerMap_fun, powerMk_fun_assoc, powerMk_fun,
      MonoidalClosed.curry_natural_right]
  · rw [Category.assoc, powerMap_proj, powerMk_proj, powerMk_proj]

variable (p) in
/-- Restriction of diagrams. -/
noncomputable def powerPre (j : L ⟶ K) : power K p ⟶ power L p where
  app _ := ↾fun x => ⟨((j ▷ _) ≫ x.1.1, x.1.2), by
    rw [Category.assoc, x.2, whiskerRight_snd_assoc]⟩
  naturality _ _ _ := rfl

/-- Restriction lies over the base. -/
@[reassoc (attr := simp)]
theorem powerPre_proj (j : L ⟶ K) : powerPre p j ≫ powerProj L p = powerProj K p :=
  rfl

/-- Restriction on the underlying maps out of `K`. -/
@[reassoc (attr := simp)]
theorem powerPre_fun (j : L ⟶ K) :
    powerPre p j ≫ powerFun L p = powerFun K p ≫ (MonoidalClosed.pre j).app X := by
  ext n x
  change SSet.yonedaEquiv (curry ((j ▷ _) ≫ x.1.1)) =
    ((MonoidalClosed.pre j).app X).app _ (SSet.yonedaEquiv (curry x.1.1))
  rw [← SSet.yonedaEquiv_comp, MonoidalClosed.curry_pre_app]

/-- Restriction of a map given by a map out of a product. -/
theorem powerMk_pre (j : L ⟶ K) (φ : K ⊗ Z ⟶ X) (σ : Z ⟶ S) (h : φ ≫ p = snd K Z ≫ σ) :
    powerMk φ σ h ≫ powerPre p j = powerMk ((j ▷ Z) ≫ φ) σ
      (by rw [Category.assoc, h, whiskerRight_snd_assoc]) := by
  apply (isPullback_power L p).hom_ext
  · rw [Category.assoc, powerPre_fun, powerMk_fun_assoc, powerMk_fun, MonoidalClosed.curry_pre_app]
  · rw [Category.assoc, powerPre_proj, powerMk_proj, powerMk_proj]

end CoherentModules

end ComplementaryLemmas
