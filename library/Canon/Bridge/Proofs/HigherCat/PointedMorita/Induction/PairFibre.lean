import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.FibreStep
import Canon.Lemmas.HigherCat.InvertibleArrow

/-!
# Homotopy fibres through the kernel pair

Let `φ : A ⟶ B` be a map of n-uple simplicial spaces with Kan levels, and let two maps
`i' i : Z ⟶ A` with one composite to `B` make `Z` the homotopy fibre product of `A` with itself
over `B`, with a common section `d`.  A 1-morphism of a homotopy fibre of `φ` starting at an
object over `a` is one of the homotopy fibre of `i` over `a` starting at the diagonal object
`d a`, so adjoints for the latter give adjoints for all 1-morphisms of the homotopy fibres of `φ`.

## Main definitions and results

* `HigherCat.Bridge.sourceObject`, `HigherCat.Bridge.HasAdjointsFrom`
* `HigherCat.Bridge.hasAdjointsFrom_iff_of_isWeakEquivalence`
* `HigherCat.Bridge.admitsAdjointCells_fibre_of_kernelPair`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The first end of a 1-morphism of the underlying n-fold Segal space, as an object. -/
noncomputable def sourceObject {X : NUpleSimplicialSpace.{u} n}
    (f : (((((underlyingSegal n).obj X).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) : X.Obj :=
  (X.map (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex n ⟶ (cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
    ((((underlyingSegalCounit n).app X).app _).app (op ⦋0⦌) f)

/-- The 1-morphisms of the underlying n-fold Segal space starting in the component of an object
are, up to paths, left and right adjoints. -/
def HasAdjointsFrom (X : NUpleSimplicialSpace.{u} n) (o : X.Obj) : Prop :=
  ∀ f, SSet.π₀.mk (sourceObject f) = SSet.π₀.mk o →
    HasAdjointCells (((underlyingSegal n).obj X).cells 1) f

/-- The first ends are natural. -/
theorem sourceObject_map {X X' : NUpleSimplicialSpace.{u} n} (g : X ⟶ X')
    (f : (((((underlyingSegal n).obj X).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    sourceObject ((((cellsMap 1 ((underlyingSegal n).map g)).app (op ⦋1⦌)).app (op ⦋0⦌)).app
      (op ⦋0⦌) f) = objMap g (sourceObject f) := by
  refine Eq.trans (congrArg (ConcreteCategory.hom ((X'.map _).app (op ⦋0⦌))) ?_)
    (ConcreteCategory.congr_hom (congrArg
      (fun t : X.obj _ ⟶ X'.obj _ => t.app (op ⦋0⦌)) (g.naturality _)) _).symm
  exact congrArg (fun t => (t.app (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) f)
    ((underlyingSegalCounit n).naturality g)

/-- Adjoints for the 1-morphisms from an object are invariant under levelwise weak
equivalences. -/
theorem hasAdjointsFrom_iff_of_isWeakEquivalence {X X' : NUpleSimplicialSpace.{u} n} (g : X ⟶ X')
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kX' : ∀ K, SSet.KanComplex (X'.obj K))
    (hg : ∀ K, IsWeakEquivalence (g.app K)) {o : X.Obj} {o' : X'.Obj}
    (ho : SSet.π₀.mk (objMap g o) = SSet.π₀.mk o') :
    HasAdjointsFrom X o ↔ HasAdjointsFrom X' o' := by
  have hU := isWeakEquivalence_underlyingSegal_map_app n X X' g kX kX' hg
  have kU := kanComplex_underlyingSegal_obj n X kX
  have kU' := kanComplex_underlyingSegal_obj n X' kX'
  refine ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · obtain ⟨c, hc⟩ := (hU (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))).bijective_mapπ₀.2
      (SSet.π₀.mk f)
    obtain ⟨f', rfl⟩ := SSet.π₀.mk_surjective c
    have hc' := (SSet.mapπ₀_mk _ _).symm.trans hc
    refine (HasAdjointCells.map (cellsMap 1 ((underlyingSegal n).map g)) (h f' ?_)).congr hc'
    refine (hg (op (zeroIndex n))).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine Eq.trans ?_ (hf.trans ho.symm)
    refine (congrArg SSet.π₀.mk (sourceObject_map g f').symm).trans ?_
    exact π₀_mk_app_eq (X'.map _)
      (π₀_mk_app_eq (((underlyingSegalCounit n).app X').app _) hc')
  · refine HasAdjointCells.of_map (cellsMap 1 ((underlyingSegal n).map g)) (fun _ _ => kU _)
      (fun _ _ => kU' _) (fun _ _ => hU _) (h _ ?_)
    rw [sourceObject_map]
    exact (π₀_mk_app_eq (g.app (op (zeroIndex n))) hf).trans ho

/-- The value at the zero index of the degenerate images of an object is the object. -/
theorem pointMap_app_zeroIndex (B : NUpleSimplicialSpace.{u} n) (p : B.Obj) :
    (pointMap B p).app (op (zeroIndex n)) = SSet.const p := by
  show (SSet.const ((B.map (toZero (zeroIndex n)).op).app (op ⦋0⦌) p) :
    Δ[0] ⟶ B.obj (op (zeroIndex n))) = SSet.const p
  rw [show toZero (zeroIndex n) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id, B.map_id]
  rfl

variable {A B Z : NUpleSimplicialSpace.{u} n} (φ : A ⟶ B) {i i' : Z ⟶ A} (d : A ⟶ Z)
  (w : i' ≫ φ = i ≫ φ) (hd : d ≫ i = 𝟙 A) (hd' : d ≫ i' = 𝟙 A)
  (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))

include kA kB in
/-- Adjoints from an object with the constant path give adjoints from the object over the same
point with a path to another one. -/
theorem hasAdjointsFrom_fibre_of_path {q : B.Obj} (a : A.Obj) (γ : Δ[1] ⟶ B.obj (op (zeroIndex n)))
    (h₁ : intervalVertex 1 ≫ γ = SSet.const q)
    (w₀ : (SSet.const a : Δ[0] ⟶ _) ≫ φ.app (op (zeroIndex n)) =
      𝟙 _ ≫ (pointMap B (objMap φ a)).app (op (zeroIndex n)))
    (c₀ : (SSet.const a : Δ[0] ⟶ _) ≫ φ.app (op (zeroIndex n)) =
      pathSpace.ofHom γ ≫ pathSpace.ev _ 0)
    (c₁ : 𝟙 _ ≫ (pointMap B q).app (op (zeroIndex n)) = pathSpace.ofHom γ ≫ pathSpace.ev _ 1)
    (h : HasAdjointsFrom (fibre φ (objMap φ a)) (SSet.yonedaEquiv (hoPullback.lift w₀))) :
    HasAdjointsFrom (fibre φ q)
      (SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (𝟙 _) (pathSpace.ofHom γ) c₀ c₁)) := by
  have kP : ∀ K, SSet.KanComplex ((paths B).obj K) := fun K => by
    have := kB K
    exact kanComplex_pathSpace _
  let ρ : (paths B).Obj := SSet.yonedaEquiv (pathSpace.ofHom γ)
  let Γ := MonoidalClosed.curry (intervalMin ≫ γ)
  have hγ₀ : (SSet.const a : Δ[0] ⟶ _) ≫ φ.app (op (zeroIndex n)) = intervalVertex 0 ≫ γ :=
    c₀.trans (pathSpace.ofHom_ev γ 0)
  have hρ : ∀ {i : Fin 2} {p : B.Obj}, intervalVertex i ≫ γ = SSet.const p →
      objMap (pathsEv B i) ρ = p := fun {i p} hp => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_const p))
    exact (pathSpace.ofHom_ev γ i).trans hp
  have hρ₀ : objMap (pathsEv B 0) ρ = objMap φ a :=
    hρ (hγ₀.symm.trans (SSet.const_comp _ _))
  have hρ₁ : objMap (pathsEv B 1) ρ = q := hρ h₁
  have hs : φ ≫ pathsConst B = 𝟙 A ≫ φ ≫ pathsConst B := (Category.id_comp _).symm
  have e₀ : (SSet.const a : Δ[0] ⟶ _) ≫ (φ ≫ pathsConst B).app (op (zeroIndex n)) =
      pathSpace.ofHom Γ ≫ pathSpace.ev _ 0 := by
    rw [pathSpace.ofHom_ev]
    refine Eq.trans ?_ (pathSpace.vertex_zero_comp_curry_intervalMin γ).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hγ₀)
  have e₁ : 𝟙 _ ≫ (pointMap (paths B) ρ).app (op (zeroIndex n)) =
      pathSpace.ofHom Γ ≫ pathSpace.ev _ 1 := by
    rw [pathSpace.ofHom_ev, Category.id_comp, pointMap_app_zeroIndex]
    exact (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const ρ)).trans
      (pathSpace.vertex_one_comp_curry_intervalMin γ).symm
  have cE : ∀ {i : Fin 2} {ρ' : Δ[1] ⟶ B.obj (op (zeroIndex n))},
      Γ ≫ pathSpace.ev _ i = ρ' →
      pathSpace.ofHom Γ ≫ (ihom Δ[1]).map ((pathsEv B i).app (op (zeroIndex n))) =
        pathSpace.ofHom ρ' := fun e => (pathSpace.ofHom_map _ _).trans (congrArg _ e)
  have E₀ : Γ ≫ pathSpace.ev _ 0 = SSet.const (objMap φ a) := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_zero_id_intervalMin]
    refine (congrArg (· ≫ γ) (SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) _).symm
      ).trans ((Category.assoc _ _ _).trans ?_)
    rw [← hγ₀, SSet.const_comp, SSet.comp_const]
  have E₁ : Γ ≫ pathSpace.ev _ 1 = γ := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMin]
  let o : (fibre (φ ≫ pathsConst B) ρ).Obj :=
    SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (𝟙 _) (pathSpace.ofHom Γ) e₀ e₁)
  have hsq : ∀ j : Fin 2, (φ ≫ pathsConst B) ≫ pathsEv B j = 𝟙 A ≫ φ := fun j => by
    rw [Category.assoc, pathsConst_comp_pathsEv, Category.comp_id, Category.id_comp]
  let m : ∀ (j : Fin 2) {p : B.Obj}, objMap (pathsEv B j) ρ = p →
      (fibre (φ ≫ pathsConst B) ρ ⟶ fibre φ p) := fun j p hp =>
    hoPullbackFunctor.map (𝟙 A) (𝟙 _) (pathsEv B j) (hsq j)
      ((pointMap_comp (pathsEv B j) ρ).trans ((congrArg (pointMap B) hp).trans
        (Category.id_comp _).symm))
  have key : ∀ (j : Fin 2) {p : B.Obj} (hp : objMap (pathsEv B j) ρ = p) (o' : (fibre φ p).Obj),
      SSet.π₀.mk (objMap (m j hp) o) = SSet.π₀.mk o' →
      (HasAdjointsFrom (fibre (φ ≫ pathsConst B) ρ) o ↔ HasAdjointsFrom (fibre φ p) o') :=
    fun j p hp o' e =>
    hasAdjointsFrom_iff_of_isWeakEquivalence (m j hp) (kanComplex_fibre _ kA kP ρ)
      (kanComplex_fibre φ kA kB _) (fun K => by
        have := kA
        have := kB
        have := kP
        have : ∀ K, SSet.KanComplex ((point.{u} n).obj K) := fun _ => kanComplex_stdSimplex_zero
        exact isWeakEquivalence_hoPullbackFunctor_map_app (hsq j)
          ((pointMap_comp (pathsEv B j) ρ).trans ((congrArg (pointMap B) hp).trans
            (Category.id_comp _).symm)) K
          (isWeakEquivalence_id _) (isWeakEquivalence_id _)
          (isWeakEquivalence_pathSpace_ev _ j)) e
  have image : ∀ (j : Fin 2) {p : B.Obj} (hp : objMap (pathsEv B j) ρ = p)
      {ρ' : Δ[1] ⟶ B.obj (op (zeroIndex n))}, Γ ≫ pathSpace.ev _ j = ρ' →
      ∀ d₀ d₁, objMap (m j hp) o = SSet.yonedaEquiv
        (hoPullback.mk (SSet.const a) (𝟙 _) (pathSpace.ofHom ρ') d₀ d₁) := fun j p hp ρ' e d₀ d₁ => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    refine (hoPullback.mk_map _ _ _ e₀ e₁ ((𝟙 A :).app (op (zeroIndex n)))
      ((𝟙 (point.{u} n) :).app (op (zeroIndex n))) ((pathsEv B j).app (op (zeroIndex n)))
      (congrArg (fun t => t.app (op (zeroIndex n))) (hsq j))
      (congrArg (fun t => t.app (op (zeroIndex n))) ((pointMap_comp (pathsEv B j) ρ).trans
        ((congrArg (pointMap B) hp).trans (Category.id_comp _).symm)))).trans
      (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · exact Category.comp_id _
    · exact Category.comp_id _
    · exact cE e
  refine (key 1 hρ₁ _ (congrArg SSet.π₀.mk (image 1 hρ₁ E₁ c₀ c₁))).1 ?_
  have d₀ : (SSet.const a : Δ[0] ⟶ _) ≫ φ.app (op (zeroIndex n)) =
      pathSpace.ofHom (SSet.const (objMap φ a)) ≫ pathSpace.ev _ 0 := by
    rw [pathSpace.ofHom_ev, SSet.const_comp, SSet.comp_const]
  have d₁ : 𝟙 _ ≫ (pointMap B (objMap φ a)).app (op (zeroIndex n)) =
      pathSpace.ofHom (SSet.const (objMap φ a)) ≫ pathSpace.ev _ 1 := by
    rw [pathSpace.ofHom_ev, Category.id_comp, pointMap_app_zeroIndex, SSet.comp_const]
  refine (key 0 hρ₀ _ (congrArg SSet.π₀.mk ((image 0 hρ₀ E₀ d₀ d₁).trans
    (congrArg SSet.yonedaEquiv ?_)))).2 h
  rw [hoPullback.lift_eq_mk]
  refine hoPullback.mk_congr _ _ rfl rfl ?_
  rw [← pathSpace.const_comp_const]
  exact (congrArg (· ≫ _) (SSet.const_comp _ _).symm).trans (Category.assoc _ _ _)

variable (kZ : ∀ K, SSet.KanComplex (Z.obj K))
  (hZ : ∀ K, IsWeakEquivalence ((hoPullbackFunctor.lift w).app K))

include hd hd' kA kB kZ hZ

/-- Adjoints from the diagonal objects in the homotopy fibres of a leg of the kernel pair give
adjoints for all 1-morphisms of the homotopy fibres of the map. -/
theorem admitsAdjointCells_fibre_of_kernelPair
    (h : ∀ (x : A.Obj) (o : (fibre i x).Obj),
      o = SSet.yonedaEquiv (hoPullback.lift (f := i.app (op (zeroIndex n)))
        (g := (pointMap A x).app (op (zeroIndex n))) (a := SSet.const (objMap d x)) (b := 𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp, pointMap_app_zeroIndex]
            exact congrArg (fun t => SSet.const ((t.app (op (zeroIndex n))).app (op ⦋0⦌) x)) hd)) →
      HasAdjointsFrom (fibre i x) o) (q : B.Obj) :
    AdmitsAdjointCells (((underlyingSegal n).obj (fibre φ q)).cells 1) := by
  intro f
  let t : Δ[0] ⟶ (fibre φ q).obj (op (zeroIndex n)) := SSet.const (sourceObject f)
  let a : A.Obj := SSet.yonedaEquiv (t ≫ hoPullback.fst _ _)
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (t ≫ hoPullback.path _ _)
  have ta : t ≫ hoPullback.fst _ _ = SSet.const a :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const a).symm
  have c₀ : (SSet.const a : Δ[0] ⟶ _) ≫ φ.app (op (zeroIndex n)) =
      pathSpace.ofHom γ ≫ pathSpace.ev _ 0 := by
    rw [← ta, hγ]
    exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  have c₁ : 𝟙 _ ≫ (pointMap B q).app (op (zeroIndex n)) =
      pathSpace.ofHom γ ≫ pathSpace.ev _ 1 := by
    rw [hγ]
    exact ((congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
      (Category.assoc _ _ _)).trans ((congrArg (t ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)
  have h₁ : intervalVertex 1 ≫ γ = SSet.const q := by
    rw [← pathSpace.ofHom_ev, ← c₁, Category.id_comp, pointMap_app_zeroIndex]
  have w₀ : (SSet.const a : Δ[0] ⟶ _) ≫ φ.app (op (zeroIndex n)) =
      𝟙 _ ≫ (pointMap B (objMap φ a)).app (op (zeroIndex n)) := by
    rw [SSet.const_comp, Category.id_comp, pointMap_app_zeroIndex]
  refine hasAdjointsFrom_fibre_of_path φ kA kB a γ h₁ w₀ c₀ c₁ ?_ f ?_
  swap
  · refine congrArg SSet.π₀.mk ((SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv ?_))
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [hoPullback.mk_fst]
      exact ta
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [hoPullback.mk_path, hγ]
      rfl
  have : ∀ K, SSet.KanComplex ((point.{u} n).obj K) := fun _ => kanComplex_stdSimplex_zero
  have := kA
  have := kB
  have := kZ
  let s := hoPullbackFunctor.snd φ φ
  have kP := kanComplex_hoPullbackFunctor φ φ
  have hs : i ≫ 𝟙 A = hoPullbackFunctor.lift w ≫ s := (Category.comp_id i).trans
    (NatTrans.ext (funext fun K => (hoPullback.lift_snd (congrArg (fun t => t.app K) w)).symm))
  let m := hoPullbackFunctor.map (f := φ) (g := pointMap A a ≫ φ) (f' := φ) (g' := φ) (𝟙 A)
    (pointMap A a) (𝟙 B) ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  have hm : ∀ K, IsHomotopyPullback (m.app K)
      ((hoPullbackFunctor.snd φ (pointMap A a ≫ φ)).app K) (s.app K) ((pointMap A a).app K) :=
    fun K => isHomotopyPullback_hoPullback_map_snd (φ.app K) (φ.app K) ((pointMap A a).app K)
  have wm : m ≫ s = hoPullbackFunctor.snd φ (pointMap A a ≫ φ) ≫ pointMap A a :=
    NatTrans.ext (funext fun K => (hm K).w)
  have hp : 𝟙 _ ≫ pointMap A a = pointMap A a ≫ 𝟙 A :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  have e₀ : (SSet.const (objMap d a) : Δ[0] ⟶ _) ≫ i.app (op (zeroIndex n)) =
      𝟙 _ ≫ (pointMap A a).app (op (zeroIndex n)) := by
    rw [SSet.const_comp, Category.id_comp, pointMap_app_zeroIndex]
    exact congrArg (fun t => SSet.const ((t.app (op (zeroIndex n))).app (op ⦋0⦌) a)) hd
  have hi : HasAdjointsFrom (fibre i a) (SSet.yonedaEquiv (hoPullback.lift e₀)) := h a _ rfl
  have w₁ : (SSet.const a : Δ[0] ⟶ _) ≫ φ.app (op (zeroIndex n)) =
      𝟙 _ ≫ (pointMap A a ≫ φ).app (op (zeroIndex n)) :=
    w₀.trans (congrArg (fun t => 𝟙 _ ≫ NatTrans.app t (op (zeroIndex n))) (pointMap_comp φ a).symm)
  have d₁ : (SSet.const (objMap d a) : Δ[0] ⟶ _) ≫ i'.app (op (zeroIndex n)) = SSet.const a := by
    rw [SSet.const_comp]
    exact congrArg (fun t => SSet.const ((t.app (op (zeroIndex n))).app (op ⦋0⦌) a)) hd'
  have d₂ : (SSet.const (objMap d a) : Δ[0] ⟶ _) ≫ i.app (op (zeroIndex n)) = SSet.const a := by
    rw [SSet.const_comp]
    exact congrArg (fun t => SSet.const ((t.app (op (zeroIndex n))).app (op ⦋0⦌) a)) hd
  have wz := congrArg (fun t : Z ⟶ B => t.app (op (zeroIndex n))) w
  have hsz := congrArg (fun t : Z ⟶ A => t.app (op (zeroIndex n))) hs
  have hpz := congrArg (fun t => NatTrans.app t (op (zeroIndex n))) hp.symm
  have hmz := congrArg (fun t => NatTrans.app t (op (zeroIndex n))) wm
  have hpath : 𝟙 _ ≫ (pointMap A a).app (op (zeroIndex n)) = SSet.const a := by
    rw [Category.id_comp, pointMap_app_zeroIndex]
  have image : hoPullback.lift w₁ ≫ hoPullback.lift hmz =
      hoPullback.lift e₀ ≫ hoPullback.map (hoPullback.lift wz) (𝟙 _) (𝟙 _) hsz hpz := by
    refine (hoPullback.comp_lift hmz (hoPullback.lift w₁)).trans (Eq.trans ?_
      (hoPullback.lift_map e₀ (hoPullback.lift wz) (𝟙 _) (𝟙 _) hsz hpz).symm)
    refine hoPullback.lift_congr _ ?_ ?_
    · refine (hoPullback.lift_map w₁ ((𝟙 A :).app (op (zeroIndex n)))
        ((pointMap A a).app (op (zeroIndex n))) ((𝟙 B :).app (op (zeroIndex n)))
        (congrArg (fun t => NatTrans.app t (op (zeroIndex n)))
          ((Category.comp_id φ).trans (Category.id_comp φ).symm))
        (congrArg (fun t => NatTrans.app t (op (zeroIndex n)))
          (Category.comp_id (pointMap A a ≫ φ)))).trans (Eq.trans ?_
        (hoPullback.comp_lift wz (SSet.const (objMap d a))).symm)
      exact hoPullback.lift_congr _ ((Category.comp_id _).trans d₁.symm) (hpath.trans d₂.symm)
    · exact (hoPullback.lift_snd w₁).trans (Category.comp_id _).symm
  let μ := hoPullbackFunctor.map (hoPullbackFunctor.lift w) (𝟙 _) (𝟙 A) hs hp.symm
  have hμ : objMap μ (SSet.yonedaEquiv (hoPullback.lift e₀)) = SSet.yonedaEquiv
      (hoPullback.lift e₀ ≫ hoPullback.map (hoPullback.lift wz) (𝟙 _) (𝟙 _) hsz hpz) :=
    (SSet.yonedaEquiv_comp _ _).symm
  have h₂ := (hasAdjointsFrom_iff_of_isWeakEquivalence μ (kanComplex_fibre i kZ kA a)
    (kanComplex_hoPullbackFunctor s (pointMap A a))
    (fun K => isWeakEquivalence_hoPullbackFunctor_map_app hs hp.symm K (hZ K)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _))
    (congrArg SSet.π₀.mk (hμ.trans (congrArg SSet.yonedaEquiv image).symm))).1 hi
  have h₃ := (hasAdjointsFrom_iff_of_isWeakEquivalence (hoPullbackFunctor.lift wm)
    (kanComplex_hoPullbackFunctor φ (pointMap A a ≫ φ)) (kanComplex_hoPullbackFunctor s _)
    (fun K => (hm K).isWeakEquivalence_lift) (o := SSet.yonedaEquiv (hoPullback.lift w₁))
    (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp (hoPullback.lift w₁) _).symm)).2 h₂
  revert w₀
  unfold fibre
  rw [← pointMap_comp φ a]
  intro w₀
  exact h₃

end HigherCat.Bridge
