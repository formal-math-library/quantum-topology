import Canon.CobordismLow.Powers.Proofs.Components
import Canon.CobordismLow.Powers.Proofs.Evaluation

/-!
# The globular powers

The power of an injectively fibrant symmetric monoidal complete `n`-fold Segal space by a
multi-simplicial space is complete Segal in each direction but not globular.  Its globular part,
the levelwise core, is again an injectively fibrant symmetric monoidal complete `n`-fold Segal
space, and maps into it out of diagrams with globular levels are maps into the power.

## Main definitions and results

* `CobordismLow.Powers.corePower`: the globular power, with its inclusion `corePowerι`.
* `CobordismLow.Powers.isSymmetricMonoidalCompleteNFoldSegalSpace_corePower`.
* `CobordismLow.Powers.exists_constCore`: the constant objects are globular.
* `CobordismLow.Powers.isIso_postcomp_corePowerι`: maps out of globular diagrams.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace CobordismLow.Powers

open Canon Canon.GammaSpace Canon.MultiSimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ} (Z : GammaSpace.{0} n) (W : MultiSimplicialSpace.{0} n)

/-- The components of a power that are globular. -/
def coreSet (p : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    Set (SSet.π₀ ((cotensor Z W).obj p)) :=
  ((cotensor Z W).levels.obj p.1).coreComponents p.2.unop

/-- An arrow of indices preserves globular components. -/
theorem mapπ₀_mem_coreSet {p p' : SegalGamma × (MultiSimplex n)ᵒᵖ} (u : p ⟶ p')
    {c : SSet.π₀ ((cotensor Z W).obj p)} (hc : c ∈ coreSet Z W p) :
    SSet.mapπ₀ ((cotensor Z W).map u) c ∈ coreSet Z W p' := by
  have h := MultiSimplicialSpace.mapπ₀_mem_coreComponents _
    ((cotensor Z W).levels.map u.1) u.2.unop hc
  have e : (cotensor Z W).map u = (cotensor Z W).map (X := p) (Y := (p.1, p'.2)) (𝟙 p.1, u.2) ≫
      (cotensor Z W).map (X := (p.1, p'.2)) (Y := p') (u.1, 𝟙 p'.2) :=
    Eq.trans (congrArg (cotensor Z W).map
      (show u = ((𝟙 p.1, u.2) : p ⟶ (p.1, p'.2)) ≫ ((u.1, 𝟙 p'.2) : (p.1, p'.2) ⟶ p') from
        Prod.ext (Category.id_comp u.1).symm (Category.comp_id u.2).symm))
      ((cotensor Z W).map_comp _ _)
  rw [e]
  exact h

/-- Restriction of globular components along an arrow of indices. -/
noncomputable def coreRestrict {p p' : SegalGamma × (MultiSimplex n)ᵒᵖ} (u : p ⟶ p') :
    (componentsSubcomplex ((cotensor Z W).obj p) (coreSet Z W p) : SSet) ⟶
      (componentsSubcomplex ((cotensor Z W).obj p') (coreSet Z W p') : SSet) :=
  componentsLift _ ((componentsSubcomplex _ (coreSet Z W p)).ι ≫ (cotensor Z W).map u) fun x => by
    have := mapπ₀_mem_coreSet Z W u (π₀_mk_mem_of_componentsSubcomplex (coreSet Z W p) x)
    rwa [SSet.mapπ₀_mk] at this

/-- Restriction of globular components lies over restriction of the power. -/
@[reassoc]
theorem coreRestrict_ι {p p' : SegalGamma × (MultiSimplex n)ᵒᵖ} (u : p ⟶ p') :
    coreRestrict Z W u ≫ (componentsSubcomplex _ (coreSet Z W p')).ι =
      (componentsSubcomplex _ (coreSet Z W p)).ι ≫ (cotensor Z W).map u :=
  componentsLift_ι _ _ _

/-- The globular power: at every index the union of the globular components of the power. -/
noncomputable def corePower : GammaSpace.{0} n where
  obj p := (componentsSubcomplex ((cotensor Z W).obj p) (coreSet Z W p) : SSet)
  map u := coreRestrict Z W u
  map_id p := by
    refine (cancel_mono (componentsSubcomplex _ (coreSet Z W p)).ι).1 ?_
    rw [coreRestrict_ι, (cotensor Z W).map_id, Category.comp_id, Category.id_comp]
  map_comp {p p' p''} u v := by
    refine (cancel_mono (componentsSubcomplex _ (coreSet Z W p'')).ι).1 ?_
    rw [coreRestrict_ι, Category.assoc, coreRestrict_ι, coreRestrict_ι_assoc, Functor.map_comp]

/-- The inclusion of the globular power. -/
noncomputable def corePowerι : corePower Z W ⟶ cotensor Z W where
  app p := (componentsSubcomplex _ (coreSet Z W p)).ι
  naturality _ _ u := coreRestrict_ι Z W u

instance instMonoCorePowerιApp (p : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    Mono ((corePowerι Z W).app p) :=
  show Mono (componentsSubcomplex ((cotensor Z W).obj p) (coreSet Z W p)).ι from inferInstance

instance instMonoCorePowerι : Mono (corePowerι Z W) :=
  NatTrans.mono_of_mono_app _

/-- A map into a power whose points are globular factors through the globular power. -/
theorem exists_comp_corePowerι {B : GammaSpace.{0} n} (v : B ⟶ cotensor Z W)
    (h : ∀ p x, SSet.π₀.mk ((v.app p).app (op ⦋0⦌) x) ∈ coreSet Z W p) :
    ∃ w : B ⟶ corePower Z W, w ≫ corePowerι Z W = v := by
  let e : ∀ p, B.obj p ⟶ (corePower Z W).obj p := fun p => componentsLift _ (v.app p) (h p)
  have he : ∀ p, e p ≫ (corePowerι Z W).app p = v.app p := fun p => componentsLift_ι _ _ _
  refine ⟨{ app := e, naturality := fun p p' f => (cancel_mono ((corePowerι Z W).app p')).1 ?_ },
    NatTrans.ext (funext he)⟩
  exact (Category.assoc _ _ _).trans ((congrArg (B.map f ≫ ·) (he p')).trans
    ((v.naturality f).trans ((congrArg (· ≫ _) (he p).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (e p ≫ ·) ((corePowerι Z W).naturality f).symm).trans
        (Category.assoc _ _ _).symm)))))

/-- The level of a globular power is the core of the level of the power. -/
noncomputable def corePowerLevelIso (m : ℕ) :
    (corePower Z W).level m ≅ ((cotensor Z W).level m).core :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {k k'} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (cancel_mono (componentsSubcomplex _ (coreSet Z W (SegalGamma.mk m, k'))).ι).1 ?_
    exact (coreRestrict_ι Z W ((𝟙 _, f) : (SegalGamma.mk m, k) ⟶ (SegalGamma.mk m, k'))).trans
      (((cotensor Z W).level m).coreι.naturality f).symm

variable {Z}

/-- The globular power is injectively fibrant. -/
theorem isInjectivelyFibrant_corePower (hZ' : IsInjectivelyFibrant Z) :
    IsInjectivelyFibrant (corePower Z W) := by
  intro A B c hc hw u
  obtain ⟨v, hv⟩ := isInjectivelyFibrant_cotensor Z hZ' W c hc hw (u ≫ corePowerι Z W)
  obtain ⟨w, hw'⟩ := exists_comp_corePowerι Z W v fun p x => by
    obtain ⟨d, hd⟩ := (hw p).bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨y, rfl⟩ := d.mk_surjective
    have := congrArg (SSet.mapπ₀ (v.app p)) hd
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app, hv] at this
    rw [← this]
    exact π₀_mk_mem_of_componentsSubcomplex (coreSet Z W p) ((u.app p).app _ y)
  exact ⟨w, (cancel_mono (corePowerι Z W)).1 (by rw [Category.assoc, hw', hv])⟩

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z)

include hZ hZ'

/-- A level of the globular power is a complete `n`-fold Segal space. -/
theorem isCompleteNFoldSegalSpace_level_corePower (m : ℕ) :
    ((corePower Z W).level m).IsCompleteNFoldSegalSpace :=
  (isCompleteNFoldSegalSpace_core
    (fun i k => isCompleteSegalSpace_direction_cotensor hZ hZ' W m i k)
    ((isInjectivelyFibrant_cotensor Z hZ' W).gammaLevel (SegalGamma.mk m))).of_levelwise
      (F := (corePowerLevelIso Z W m).inv)
      (fun k => IsWeakEquivalence.of_isIso ((corePowerLevelIso Z W m).inv.app k))
      fun k => (isInjectivelyFibrant_corePower W hZ').kanComplex_obj (SegalGamma.mk m, k)

/-- A component of a power at a finite set is globular exactly when all its projections are. -/
theorem mem_coreSet_iff (m : ℕ) (k : (MultiSimplex n)ᵒᵖ)
    (c : SSet.π₀ (((cotensor Z W).level m).obj k)) :
    c ∈ coreSet Z W (SegalGamma.mk m, k) ↔ ∀ β, SSet.mapπ₀
      (((cotensor Z W).levelMap (SegalGamma.proj m β)).app k) c ∈
        coreSet Z W (SegalGamma.mk 1, k) := by
  constructor
  · intro h β
    exact mapπ₀_mem_coreSet Z W
      (((SegalGamma.proj m β), 𝟙 k) : (SegalGamma.mk m, k) ⟶ (SegalGamma.mk 1, k)) h
  · intro h i k' θ hk'
    choose d hd using fun β => h β i k' θ hk'
    let S : ∀ l, Fin m → (((cotensor Z W).level m).obj l ⟶ ((cotensor Z W).level 1).obj l) :=
      fun l β => ((cotensor Z W).levelMap (SegalGamma.proj m β)).app l
    have hS : ∀ l, Canon.IsWeakEquivalence (Pi.lift (S l)) := fun l =>
      isWeakEquivalence_segalMap_cotensor hZ hZ' W m l
    obtain ⟨e, he⟩ := exists_mapπ₀_eq_of_forall
      (hS (op (MultiSimplicialSpace.zeroAbove i k'))) d
    refine ⟨e, eq_of_forall_mapπ₀_eq (hS (op k')) fun β => ?_⟩
    let φ := (cotensor Z W).levelMap (SegalGamma.proj m β)
    have comm : ∀ {l l' : (MultiSimplex n)ᵒᵖ} (g : l ⟶ l')
        (x : SSet.π₀ (((cotensor Z W).level m).obj l)),
        SSet.mapπ₀ (φ.app l') (SSet.mapπ₀ (((cotensor Z W).level m).map g) x) =
          SSet.mapπ₀ (((cotensor Z W).level 1).map g) (SSet.mapπ₀ (φ.app l) x) := fun g x =>
      (SSet.mapπ₀_comp_apply _ _ x).symm.trans
        ((congrArg (SSet.mapπ₀ · x) (φ.naturality g)).trans (SSet.mapπ₀_comp_apply _ _ x))
    exact (comm _ e).trans ((congrArg (SSet.mapπ₀ _) (he β)).trans
      ((hd β).trans (comm θ.op c).symm))

/-- The Segal maps of the globular power are weak equivalences. -/
theorem isWeakEquivalence_segalMap_corePower (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    Canon.IsWeakEquivalence ((corePower Z W).segalMap m k) := by
  have hE := isInjectivelyFibrant_cotensor Z hZ' W
  have : SSet.KanComplex (((cotensor Z W).level m).obj k) :=
    hE.kanComplex_obj (SegalGamma.mk m, k)
  have : SSet.KanComplex (((cotensor Z W).level 1).obj k) :=
    hE.kanComplex_obj (SegalGamma.mk 1, k)
  exact isWeakEquivalence_piLift_components
    (isWeakEquivalence_segalMap_cotensor hZ hZ' W m k)
    (T := fun _ => coreSet Z W (SegalGamma.mk 1, k)) (mem_coreSet_iff W hZ hZ' m k) _
    fun β => coreRestrict_ι Z W ((SegalGamma.proj m β, 𝟙 k) :
      (SegalGamma.mk m, k) ⟶ (SegalGamma.mk 1, k))

/-- The globular power of an injectively fibrant symmetric monoidal complete `n`-fold Segal space
is one again. -/
theorem isSymmetricMonoidalCompleteNFoldSegalSpace_corePower :
    (corePower Z W).IsSymmetricMonoidalCompleteNFoldSegalSpace where
  isNFold m := (isCompleteNFoldSegalSpace_level_corePower W hZ hZ' m).toIsNFoldSegalSpace
  segal := isWeakEquivalence_segalMap_corePower W hZ hZ'
  isComplete := isCompleteNFoldSegalSpace_level_corePower W hZ hZ'

omit hZ' in
/-- The constant objects are globular. -/
theorem exists_constCore :
    ∃ c : Z ⟶ corePower Z W, c ≫ corePowerι Z W = constPow Z W :=
  exists_comp_corePowerι Z W (constPow Z W) fun p x => by
    let L := (Z.levels.obj p.1)
    have hL : L.IsNFoldSegalSpace := hZ.isNFold p.1.card
    have := MultiSimplicialSpace.mapπ₀_mem_coreComponents L
      ((Functor.curry.map (constPow Z W)).app p.1) (𝟙 p.2.unop)
        (hL.mem_coreComponents (SSet.π₀.mk x))
    rw [op_id, L.map_id, Category.id_comp] at this
    exact (SSet.mapπ₀_mk _ x).symm ▸ this

omit hZ hZ'

variable (Z) in
/-- Out of a diagram with globular levels the maps into the globular power are those into the
power. -/
theorem isIso_postcomp_corePowerι {X : GammaSpace.{0} n}
    (hX : ∀ (m : SegalGamma) (i : Fin n) (k : MultiSimplex n), k i = ⦋0⦌ →
      Canon.IsWeakEquivalence ((X.levels.obj m).map (toZeroAbove i k).op)) :
    IsIso (mapSpace.postcomp X (corePowerι Z W)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  rw [isIso_iff_bijective]
  refine ⟨fun φ φ' h => (cancel_mono (corePowerι Z W)).1 h, fun φ => ?_⟩
  refine exists_comp_corePowerι Z W φ fun p z => ?_
  obtain ⟨x, t⟩ := z
  let U := (cotensor Z W).levels.obj p.1
  let L := X.levels.obj p.1
  let g : ∀ b, L.obj b ⟶ U.obj b := fun b =>
    lift (𝟙 _) (SSet.const t) ≫ φ.app (p.1, b)
  have hg : ∀ {b b' : (MultiSimplex n)ᵒᵖ} (f : b ⟶ b'), L.map f ≫ g b' = g b ≫ U.map f :=
    fun {b b'} f => by
      have := φ.naturality ((𝟙 p.1, f) : (p.1, b) ⟶ (p.1, b'))
      change (L.map f ▷ _) ≫ φ.app (p.1, b') = φ.app (p.1, b) ≫ U.map f at this
      refine Eq.trans ?_ ((congrArg (lift (𝟙 _) (SSet.const t) ≫ ·) this).trans
        (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ φ.app (p.1, b')) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hgx : (g p.2).app _ x = (φ.app p).app _ (x, t) := by
    refine congrArg ((φ.app p).app (op ⦋0⦌)) (Prod.ext rfl ?_)
    change (SSet.stdSimplex.obj l.unop).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    simp
  intro i k' θ hk'
  obtain ⟨c, hc⟩ := (hX p.1 i k' hk').bijective_mapπ₀.2 (SSet.π₀.mk ((L.map θ.op).app _ x))
  refine ⟨SSet.mapπ₀ (g (op (MultiSimplicialSpace.zeroAbove i k'))) c, ?_⟩
  have comm : ∀ {b b' : (MultiSimplex n)ᵒᵖ} (f : b ⟶ b') (y : SSet.π₀ (L.obj b)),
      SSet.mapπ₀ (U.map f) (SSet.mapπ₀ (g b) y) = SSet.mapπ₀ (g b') (SSet.mapπ₀ (L.map f) y) :=
    fun f y => (SSet.mapπ₀_comp_apply _ _ y).symm.trans
      ((congrArg (SSet.mapπ₀ · y) (hg f).symm).trans (SSet.mapπ₀_comp_apply _ _ y))
  refine (comm _ c).trans ((congrArg (SSet.mapπ₀ _) hc).trans ?_)
  refine Eq.trans ?_ (congrArg (fun y => SSet.mapπ₀ (U.map θ.op) (SSet.π₀.mk y)) hgx)
  exact (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk (L.map θ.op) x).symm).trans
    ((comm θ.op (SSet.π₀.mk x)).symm.trans (congrArg _ (SSet.mapπ₀_mk (g p.2) x)))

end CobordismLow.Powers
