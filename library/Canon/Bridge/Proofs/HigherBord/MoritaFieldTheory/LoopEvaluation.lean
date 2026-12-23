import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.LoopCellsTracked
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.UnderlyingLoops
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects

/-!
# The object under a loop of composite algebras

The `n`-fold loops of the composite algebras of a symmetric monoidal quasicategory at a unit are
the quasicategory, and the object of a loop is the one that generates its cell.

## Main results

* `HigherBord.exists_nFoldLoopGamma_of_isTracked`, `HigherBord.exists_nFoldLoopGamma_tracked`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open Canon (IsLevelwiseWeakEquivalence)

namespace HigherBord

variable {n : ℕ}

/-- A map of diagrams as one of `Γ`-objects with renamed directions. -/
def ofGammaSpaceCastMap {A A' : Canon.GammaSpace.{u} (n + 1)} (f : A ⟶ A') :
    ofGammaSpaceCast A ⟶ ofGammaSpaceCast A' :=
  Functor.whiskerRight (Functor.whiskerLeft toCanonGamma (Functor.curry.map f))
    (castIndex (Nat.add_comm n 1))

/-- The classifying diagram of a symmetric monoidal quasicategory at `⟨1⟩`. -/
noncomputable def classifyingLevel (S : Canon.SymmetricMonoidalQuasicategory.{u}) :
    Canon.classifyingDiagram S.underlying ⟶
      (Canon.classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram)).levels.obj
        (Canon.SegalGamma.mk 1) where
  app v := 𝟙 ((Canon.classifyingDiagram S.underlying).obj v)
  naturality v w g := by
    dsimp [Canon.classifyingGamma]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (NatTrans.congr_app
      ((congrArg Canon.classifyingDiagramFunctor.map (S.diagram.map_id _)).trans
        (Canon.classifyingDiagramFunctor.map_id _)) v)).symm

/-- Let `M` be a diagram joined to a `Γ`-object `Y` of uple Segal spaces by a span of levelwise weak
equivalences. If the strict loops of the replacement of `M` at a unit map to a fibrant space by a
levelwise weak equivalence that sends a loop to `κ x` when its cell is `g x`, then so do the loops
of the fold Segal spaces under `Y`, with cells compared along the span. -/
theorem exists_nFoldLoopGamma_of_isTracked {E : Type v} {N : NUpleSimplicialSpace.{u} 1}
    (hN : Canon.IsInjectivelyFibrant N) {κ : E → N.Obj}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hY : ∀ m, IsNUpleSegal (Y.obj m))
    {Z M : Canon.GammaSpace.{u} (n + 1)} {χ₁ : Z ⟶ toGammaSpace Y} {χ₂ : Z ⟶ M}
    (kZ : ∀ p, SSet.KanComplex (Z.obj p)) (kM : ∀ p, SSet.KanComplex (M.obj p))
    (w₁ : IsLevelwiseWeakEquivalence χ₁) (w₂ : IsLevelwiseWeakEquivalence χ₂)
    (e : (M.obj (Canon.SegalGamma.mk 0, op fun _ => ⦋0⦌)) _⦋0⦌)
    (g : E → (M.obj ((Canon.GammaSpace.cellFunctor n 1).obj
      (Canon.SegalGamma.mk 1, op fun _ => ⦋0⦌))) _⦋0⦌)
    (t₁ : IsTracked (T := (Canon.GammaSpace.strictLoops (k := n) (n := 1)
        (Canon.InjectiveReplacement.obj M) (Canon.GammaSpace.replacedPoint e)).levels.obj
          (Canon.SegalGamma.mk 1)) κ fun σ x =>
      SSet.π₀.mk (((Canon.GammaSpace.loopsι (Canon.InjectiveReplacement.obj M)
          (Canon.GammaSpace.replacedPoint e)).app
            (Canon.SegalGamma.mk 1, op fun _ => ⦋0⦌)).app (op ⦋0⦌) σ) =
        SSet.π₀.mk (((Canon.InjectiveReplacement.unit M).app _).app (op ⦋0⦌) (g x))) :
    ∃ α : (fun i : Fin (n + 1) => loopIndex n (fun _ : Fin 1 => ⦋0⦌)
          (Fin.cast (Nat.add_comm n 1) i)) ⟶
        (Canon.MultiSimplex.innerIncl (n := 1) fun _ : Fin n => ⦋1⦌).obj fun _ => ⦋0⦌,
      IsIso α ∧ ∃ (e₀ : ((Y ⋙ underlyingSegal (n + 1)).obj (0 : ℕ)).Obj)
        (f : (nFoldLoopGamma n (Y ⋙ underlyingSegal (n + 1)) e₀).obj (1 : ℕ) ⟶ N),
        IsLevelwiseWeakEquivalence f ∧ ∀ γ,
          ∃ (x : E)
            (z : (Z.obj (Canon.SegalGamma.mk 1, op fun i : Fin (n + 1) =>
              loopIndex n (fun _ : Fin 1 => ⦋0⦌) (Fin.cast (Nat.add_comm n 1) i))) _⦋0⦌),
            SSet.π₀.mk ((χ₁.app _).app (op ⦋0⦌) z) =
              SSet.π₀.mk (((((underlyingSegalCounit (n + 1)).app (Y.obj (1 : ℕ)))).app _).app
                (op ⦋0⦌) (loopCell ((Y ⋙ underlyingSegal (n + 1)) ⋙ renumberFunctor n) e₀ γ)) ∧
            SSet.π₀.mk ((χ₂.app _).app (op ⦋0⦌) z) =
              SSet.π₀.mk ((M.map
                ((𝟙 _, α.op) : (Canon.SegalGamma.mk 1, _) ⟶ (Canon.SegalGamma.mk 1, _))).app
                  (op ⦋0⦌) (g x)) ∧
            SSet.π₀.mk (objMap f γ) = SSet.π₀.mk (κ x) := by
  let o : Canon.SegalGamma := Canon.SegalGamma.mk 1
  let z₀ : Canon.SegalGamma × (Canon.MultiSimplex (n + 1))ᵒᵖ :=
    (Canon.SegalGamma.mk 0, op fun _ => ⦋0⦌)
  let j₀ : (Canon.MultiSimplex 1)ᵒᵖ := op fun _ => ⦋0⦌
  obtain ⟨α, hα, hloop⟩ := exists_loopsToLooping_toCell.{u} (fun _ : Fin 1 => ⦋0⦌) n
  refine ⟨α, hα, ?_⟩
  let R : Canon.GammaSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj M
  let η := Canon.InjectiveReplacement.unit M
  have hη : IsLevelwiseWeakEquivalence η :=
    Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit M
  have hR : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant kM
  let e' := Canon.GammaSpace.replacedPoint e
  let L : (Canon.MultiSimplex (n + 1))ᵒᵖ := op fun i : Fin (n + 1) =>
    loopIndex n (fun _ : Fin 1 => ⦋0⦌) (Fin.cast (Nat.add_comm n 1) i)
  let a : (o, ((Canon.GammaSpace.cellFunctor n 1).obj (o, j₀)).2) ⟶ (o, L) := (𝟙 o, α.op)
  have kY : ∀ (m : SegalGamma) K, SSet.KanComplex ((Y.obj m).obj K) := fun m K =>
    (hY m).kanComplex_obj 0 K.unop
  have kR : ∀ p, SSet.KanComplex (R.obj p) := fun p => hR.kanComplex_obj p
  -- the loops of the replacement
  let C := ofGammaSpaceCast R
  have kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K) := fun m K => kR _
  have t₂ : IsTracked (T := (loopGamma n C (zeroObj e')).obj (1 : ℕ)) κ fun ℓ x =>
      SSet.π₀.mk (loopCell C (zeroObj e') ℓ) =
        SSet.π₀.mk ((R.map a).app (op ⦋0⦌) ((η.app _).app (op ⦋0⦌) (g x))) := by
    refine t₁.postcomp hN (s := (strictLoopGammaTo e' (𝟙 C) rfl).app (1 : ℕ))
      (fun v => (isWeakEquivalence_iff _).2 (isWeakEquivalence_strictLoopGammaTo e' (𝟙 C) rfl hR kC
        (fun _ _ => isWeakEquivalence_id _) (1 : ℕ) v)) ?_
    intro σ x ℓ hσ hℓ
    refine (π₀_mk_app_eq (iteratedLooping.toCell n (C.obj (1 : ℕ)) (gammaBase C _ (1 : ℕ))
      fun _ => ⦋0⦌) hℓ).symm.trans (Eq.trans (congrArg SSet.π₀.mk ?_)
        (π₀_mk_app_eq (R.map a) hσ))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hloop (R.levels.obj o)
      (R.levelUnit e' o) (C.obj (1 : ℕ)) (𝟙 _) _ (objMap_levelUnit e' (𝟙 C) rfl (1 : ℕ)))
        (op ⦋0⦌)) σ
  -- the loops of the apex of the span
  obtain ⟨c, hc⟩ := (w₂ z₀).bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨b, rfl⟩ := c.mk_surjective
  let D := ofGammaSpaceCast Z
  have kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((D.obj m).obj K) := fun m K => kZ _
  have t₃ := t₂.changeBase hN kC (P := fun c x => c =
    SSet.π₀.mk ((R.map a).app (op ⦋0⦌) ((η.app _).app (op ⦋0⦌) (g x))))
    (b' := ((η.app z₀).app (op ⦋0⦌) ((χ₂.app z₀).app (op ⦋0⦌) b) : (C.obj (0 : ℕ)).Obj))
    (π₀_mk_app_eq (η.app z₀) hc).symm
  have t₄ : IsTracked (T := (loopGamma n D (zeroObj b)).obj (1 : ℕ)) κ fun ℓ x =>
      SSet.π₀.mk ((χ₂.app _).app (op ⦋0⦌) (loopCell D (zeroObj b) ℓ)) =
        SSet.π₀.mk ((M.map a).app (op ⦋0⦌) (g x)) := by
    refine t₃.precomp (isLevelwiseWeakEquivalence_loopGammaMap (ofGammaSpaceCastMap (χ₂ ≫ η))
      (b := zeroObj b) rfl kD kC fun m K => (isWeakEquivalence_iff _).1 ((w₂ _).comp (hη _))) ?_
    intro ℓ x hℓ
    have hℓ' := (congrArg SSet.π₀.mk (loopCell_loopGammaMap (ofGammaSpaceCastMap (χ₂ ≫ η))
      (b := zeroObj b) rfl ℓ)).symm.trans hℓ
    refine (hη _).bijective_mapπ₀.1 ?_
    exact hℓ'.trans (congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality a) (op ⦋0⦌)) (g x)).symm)
  -- the loops of the composite algebras
  obtain ⟨e₀, he₀⟩ := objMap_underlyingSegalCounit_surjective (n + 1) (Y.obj (0 : ℕ))
    ((χ₁.app z₀).app (op ⦋0⦌) b)
  let F := Y ⋙ renumberFunctor n
  have kF : ∀ (m : SegalGamma) K, SSet.KanComplex ((F.obj m).obj K) := fun m K => kY m _
  let y₀ : (F.obj (0 : ℕ)).Obj :=
    (((underlyingSegalCounit (n + 1)).app (Y.obj (0 : ℕ))).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e₀
  have t₅ : IsTracked (T := (loopGamma n F y₀).obj (1 : ℕ)) κ fun ℓ x =>
      ∃ z : (Z.obj (o, L)) _⦋0⦌,
        SSet.π₀.mk ((χ₁.app (o, L)).app (op ⦋0⦌) z) = SSet.π₀.mk (loopCell F y₀ ℓ) ∧
        SSet.π₀.mk ((χ₂.app _).app (op ⦋0⦌) z) = SSet.π₀.mk ((M.map a).app (op ⦋0⦌) (g x)) := by
    refine t₄.postcomp hN (isLevelwiseWeakEquivalence_loopGammaMap
      (ofGammaSpaceCastMap χ₁ ≫ (toRenumbered Y).hom) (b := zeroObj b) (b' := y₀) he₀.symm kD kF
      fun m K => (isWeakEquivalence_iff _).1 ((w₁ _).comp (Canon.IsWeakEquivalence.id _))) ?_
    intro ℓ x ℓ' hℓ hℓ'
    refine ⟨loopCell D (zeroObj b) ℓ, ?_, hℓ⟩
    have := π₀_mk_app_eq (iteratedLooping.toCell n (F.obj (1 : ℕ)) (gammaBase F y₀ (1 : ℕ))
      fun _ => ⦋0⦌) hℓ'
    refine Eq.trans (congrArg SSet.π₀.mk ?_) this
    exact (loopCell_loopGammaMap (ofGammaSpaceCastMap χ₁ ≫ (toRenumbered Y).hom) (b := zeroObj b)
      (b' := y₀) he₀.symm ℓ).symm
  -- the loops of the underlying fold Segal spaces
  obtain ⟨f, hf, h⟩ := t₅.precomp (s := (nFoldLoopGammaMap n
    (Functor.whiskerLeft Y (underlyingSegalCounit (n + 1))) (e := e₀) rfl).app (1 : ℕ))
    (fun K => (isWeakEquivalence_iff _).2
      (isWeakEquivalence_nFoldLoopGammaMap_underlyingSegalCounit Y hY e₀ (1 : ℕ) K))
    (R' := fun γ x => ∃ z : (Z.obj (o, L)) _⦋0⦌, SSet.π₀.mk ((χ₁.app (o, L)).app (op ⦋0⦌) z) =
        SSet.π₀.mk (((((underlyingSegalCounit (n + 1)).app (Y.obj (1 : ℕ)))).app _).app
          (op ⦋0⦌) (loopCell ((Y ⋙ underlyingSegal (n + 1)) ⋙ renumberFunctor n) e₀ γ)) ∧
      SSet.π₀.mk ((χ₂.app _).app (op ⦋0⦌) z) = SSet.π₀.mk ((M.map a).app (op ⦋0⦌) (g x)))
    (fun γ x ⟨z, h₁, h₂⟩ => ⟨z, h₁.trans (congrArg SSet.π₀.mk (loopCell_loopGammaMap
      (Functor.whiskerRight (Functor.whiskerLeft Y (underlyingSegalCounit (n + 1)))
        (renumberFunctor n)) rfl γ)), h₂⟩)
  exact ⟨e₀, f, hf, fun γ => let ⟨x, ⟨z, h₁, h₂⟩, h₃⟩ := h γ; ⟨x, z, h₁, h₂, h₃⟩⟩


/-- The `n`-fold loops of the fold Segal spaces under composite algebras map to the quasicategory
by a levelwise weak equivalence that sends a loop to the object that generates its cell. -/
theorem exists_nFoldLoopGamma_tracked {S : Canon.SymmetricMonoidalQuasicategory.{u}}
    {N : NUpleSimplicialSpace.{u} 1} (hN : Canon.IsInjectivelyFibrant N)
    (κ : Canon.classifyingDiagram S.underlying ⟶ N) (hκ : IsLevelwiseWeakEquivalence κ)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hY : ∀ m, IsNUpleSegal (Y.obj m))
    {Z : Canon.GammaSpace.{u} (n + 1)} {χ₁ : Z ⟶ toGammaSpace Y} {χ₂ : Z ⟶ S.moritaGamma n}
    (kZ : ∀ p, SSet.KanComplex (Z.obj p)) (kM : ∀ p, SSet.KanComplex ((S.moritaGamma n).obj p))
    (w₁ : IsLevelwiseWeakEquivalence χ₁) (w₂ : IsLevelwiseWeakEquivalence χ₂) :
    ∃ α : (fun i : Fin (n + 1) => loopIndex n (fun _ : Fin 1 => ⦋0⦌)
          (Fin.cast (Nat.add_comm n 1) i)) ⟶
        (Canon.MultiSimplex.innerIncl (n := 1) fun _ : Fin n => ⦋1⦌).obj fun _ => ⦋0⦌,
      IsIso α ∧ ∃ (e₀ : ((Y ⋙ underlyingSegal (n + 1)).obj (0 : ℕ)).Obj)
        (f : (nFoldLoopGamma n (Y ⋙ underlyingSegal (n + 1)) e₀).obj (1 : ℕ) ⟶ N),
        IsLevelwiseWeakEquivalence f ∧ ∀ γ,
          ∃ (x : ((Canon.classifyingDiagram S.underlying).obj (op fun _ => ⦋0⦌)) _⦋0⦌)
            (z : (Z.obj (Canon.SegalGamma.mk 1, op fun i : Fin (n + 1) =>
              loopIndex n (fun _ : Fin 1 => ⦋0⦌) (Fin.cast (Nat.add_comm n 1) i))) _⦋0⦌),
            SSet.π₀.mk ((χ₁.app _).app (op ⦋0⦌) z) =
              SSet.π₀.mk (((((underlyingSegalCounit (n + 1)).app (Y.obj (1 : ℕ)))).app _).app
                (op ⦋0⦌) (loopCell ((Y ⋙ underlyingSegal (n + 1)) ⋙ renumberFunctor n) e₀ γ)) ∧
            SSet.π₀.mk ((χ₂.app _).app (op ⦋0⦌) z) =
              SSet.π₀.mk (((S.moritaGamma n).map
                ((𝟙 _, α.op) : (Canon.SegalGamma.mk 1, _) ⟶ (Canon.SegalGamma.mk 1, _))).app
                  (op ⦋0⦌) (((S.generatedFamilies n).app _).app (op ⦋0⦌)
                    (((S.classifyingCells n).app (Canon.SegalGamma.mk 1, op fun _ => ⦋0⦌)).app
                      (op ⦋0⦌) x))) ∧
            SSet.π₀.mk (objMap f γ) = SSet.π₀.mk (objMap κ x) := by
  let o : Canon.SegalGamma := Canon.SegalGamma.mk 1
  let j₀ : (Canon.MultiSimplex 1)ᵒᵖ := op fun _ => ⦋0⦌
  obtain ⟨e, w, hw, hcell⟩ := S.exists_classifyingGamma_moritaLoops n kM
  have t₀ : IsTracked (T := Canon.classifyingDiagram S.underlying) (objMap κ)
      fun t x => t = x := ⟨κ, hκ, fun t => ⟨t, rfl, rfl⟩⟩
  refine exists_nFoldLoopGamma_of_isTracked hN hY kZ kM w₁ w₂ e
    (fun x => ((S.generatedFamilies n).app _).app (op ⦋0⦌)
      (((S.classifyingCells n).app (o, j₀)).app _ x))
    (t₀.postcomp hN (s := classifyingLevel S ≫ (Functor.curry.map w).app o)
      (fun v => (Canon.IsWeakEquivalence.id _).comp (hw (o, v))) ?_)
  rintro t _ σ rfl hσ
  exact (π₀_mk_app_eq ((Canon.GammaSpace.loopsι _ _).app (o, j₀)) hσ).symm.trans
    (hcell (o, j₀) t)

end HigherBord
