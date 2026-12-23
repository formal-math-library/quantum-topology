import Canon.HigherFusion.GappedBoundary.CircleValue.StrictModel
import Canon.Lemmas.CircleCore.PathLifts
import Canon.Lemmas.HigherCat.StrictificationPrecomp
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.HigherFusion.Pants.StrictModels

/-!
# Common refinements of strict models

A symmetric monoidal functor is, after an equivalence of targets, a strict one with values in an
injectively fibrant diagram (`HigherFusion.exists_strictModel`). Two such strict models have a
common refinement: a third one with trivial fibrations to both that respect, on the nose, the
functors and the equivalences from the target.

## Main results

* `AdditionalLemmas.CircleCore.exists_isStrictModel`
* `AdditionalLemmas.CircleCore.exists_strict_homotopy`
* `AdditionalLemmas.CircleCore.IsStrictModel.exists_refinement`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits HomotopicalAlgebra HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Gamma

variable {n : ℕ} {A D R R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Maps to an injectively fibrant functor from Segal's category extend along levelwise injective
weak equivalences. -/
theorem exists_extension_gamma (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (i : A ⟶ D)
    (hi : ∀ m K, Mono ((i.app m).app K)) (hi' : ∀ m K, IsWeakEquivalence ((i.app m).app K))
    (f : A ⟶ R) : ∃ g : D ⟶ R, i ≫ g = f := by
  have (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) : Mono ((Functor.uncurry.map i).app d) :=
    hi d.1 d.2
  have : Mono (Functor.uncurry.map i) := NatTrans.mono_of_mono_app _
  obtain ⟨g, hg⟩ := hR (Functor.uncurry.map i) (fun d => hi' d.1 d.2) (Functor.uncurry.map f)
  refine ⟨Functor.currying.functor.preimage g, Functor.currying.functor.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage]
  exact hg

/-- An injectively fibrant functor from Segal's category is a retract of its resolution. -/
theorem exists_resolution_retraction (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) :
    ∃ r : symmMonoidalFun.resolution R ⟶ R, symmMonoidalFun.resolutionUnit R ≫ r = 𝟙 R := by
  refine exists_extension_gamma hR _ (fun m K => ?_)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app R) _
  have : SSet.KanComplex ((R.obj m).obj K) := kanComplex_obj hR (m, K)
  have (L : SimplexCategoryᵒᵖ) :
      Mono ((((symmMonoidalFun.resolutionUnit R).app m).app K).app L) :=
    (mono_iff_injective _).2 (symmMonoidalFun.resolutionUnit_app_app_app_injective R m K L)
  exact NatTrans.mono_of_mono_app _

/-- A map of functors from Segal's category, on their paths. -/
def pathGammaMap (r : R ⟶ R') : pathGamma R ⟶ pathGamma R' :=
  Functor.whiskerRight r ((Functor.whiskeringRight _ _ _).obj (ihom Δ[1]))

/-- The ends of paths are natural. -/
theorem pathGammaMap_ev (r : R ⟶ R') (k : Fin 2) :
    pathGammaMap r ≫ pathGamma.ev R' k = pathGamma.ev R k ≫ r := by
  ext m K : 4
  exact pathSpace.map_ev ((r.app m).app K) k

/-- **Strict symmetric monoidal functors in one path component are homotopic** when their target is
injectively fibrant. -/
theorem exists_strict_homotopy (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) {f f' : A ⟶ R}
    (h : SSet.π₀.mk (X := (symmMonoidalFun A R).core) (symmMonoidalFun.ofNatTrans f) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans f')) :
    ∃ β : A ⟶ pathGamma R, β ≫ pathGamma.ev R 0 = f ∧ β ≫ pathGamma.ev R 1 = f' := by
  obtain ⟨r, hr⟩ := exists_resolution_retraction hR
  obtain ⟨β, h₀, h₁⟩ := FurtherTheory.exists_homotopy_strictify
    (fun m K => kanComplex_obj hR (m, K)) h
  refine ⟨β ≫ pathGammaMap r, ?_, ?_⟩
  · rw [Category.assoc, pathGammaMap_ev, ← Category.assoc, h₀, symmMonoidalFun.strictify_ofNatTrans,
      Category.assoc, hr, Category.comp_id]
  · rw [Category.assoc, pathGammaMap_ev, ← Category.assoc, h₁, symmMonoidalFun.strictify_ofNatTrans,
      Category.assoc, hr, Category.comp_id]

/-- **A map to an injectively fibrant functor extends** along a levelwise weak equivalence up to
homotopy. -/
theorem exists_extension_homotopy (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R')) (j : D ⟶ R)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (j' : D ⟶ R') :
    ∃ (k : R ⟶ R') (γ : D ⟶ pathGamma R'),
      γ ≫ pathGamma.ev R' 0 = j ≫ k ∧ γ ≫ pathGamma.ev R' 1 = j' := by
  have kR' : ∀ m K, SSet.KanComplex ((R'.obj m).obj K) := fun m K => kanComplex_obj hR' (m, K)
  obtain ⟨r, hr⟩ := exists_resolution_retraction hR'
  obtain ⟨q, hq⟩ := (FurtherTheory.isWeakEquivalence_precomp_app j hj kR'
    (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk (symmMonoidalFun.ofNatTrans j'))
  obtain ⟨Φ, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  obtain ⟨β, h₀, h₁⟩ := FurtherTheory.exists_homotopy_strictify kR' hq
  refine ⟨symmMonoidalFun.strictify Φ ≫ r, β ≫ pathGammaMap r, ?_, ?_⟩
  · rw [Category.assoc, pathGammaMap_ev, ← Category.assoc, h₀]
    exact (congrArg (· ≫ r) (symmMonoidalFun.strictify_precomp j Φ)).trans (Category.assoc _ _ _)
  · rw [Category.assoc, pathGammaMap_ev, ← Category.assoc, h₁, symmMonoidalFun.strictify_ofNatTrans,
      Category.assoc, hr, Category.comp_id]

/-- Followed by the two ends of paths, a symmetric monoidal functor to paths gives functors in one
path component. -/
theorem π₀_mk_postcomp_ev (kR : ∀ m K, SSet.KanComplex ((R.obj m).obj K))
    (Φ : (symmMonoidalFun A (pathGamma R)).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun A R).core)
        ((symmMonoidalFun.postcomp A (pathGamma.ev R 0)).app _ Φ) =
      SSet.π₀.mk ((symmMonoidalFun.postcomp A (pathGamma.ev R 1)).app _ Φ) := by
  obtain ⟨q, hq⟩ := (HigherCat.coherentNat.isWeakEquivalence_postcomp _
    (Functor.uncurry.map (FurtherTheory.constPath R))
    (fun _ => isWeakEquivalence_pathSpace_const _) (fun d => kR d.1 d.2) fun d =>
      have := kR d.1 d.2
      kanComplex_pathSpace _).bijective_mapπ₀.2 (SSet.π₀.mk Φ)
  obtain ⟨Ψ, rfl⟩ := SSet.π₀.mk_surjective q
  have key (k : Fin 2) : SSet.π₀.mk (X := (symmMonoidalFun A R).core)
      ((symmMonoidalFun.postcomp A (pathGamma.ev R k)).app _ Φ) = SSet.π₀.mk Ψ := by
    refine (congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp A (pathGamma.ev R k))) hq).symm.trans
      (congrArg SSet.π₀.mk (Subtype.ext (funext fun m => funext fun σ => ?_)))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.comp_id _))
    exact congrArg (Ψ.1 m σ ≫ ·) (pathSpace.const_ev _ k)
  exact (key 0).trans (key 1).symm

/-- A simplicial set with one simplex in every dimension is terminal. -/
def isTerminalOfUnique {X : SSet.{u}} (h : ∀ L, Nonempty (Unique (X.obj L))) : IsTerminal X :=
  .ofUniqueHom (fun _ =>
    { app L := ↾fun _ => (h L).some.default
      naturality _ L _ := ConcreteCategory.hom_ext _ _ fun _ => ((h L).some.eq_default _).symm })
    fun _ _ => NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun _ =>
      (h L).some.eq_default _)

/-- A terminal simplicial set has one simplex in every dimension. -/
theorem nonempty_unique_of_isTerminal {X : SSet.{u}} (h : IsTerminal X) (L : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (X.obj L)) :=
  have : Unique (SSet.stdSimplex.obj L.unop ⟶ X) := ⟨⟨h.from _⟩, fun _ => h.hom_ext _ _⟩
  ⟨(SSet.yonedaEquiv (X := X) (n := L.unop)).symm.unique⟩

/-- The paths in a functor from Segal's category are those in its diagram. -/
def toPaths (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    Functor.uncurry.obj (pathGamma R) ⟶ pathDiagram (Functor.uncurry.obj R) where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans
    (((ihom Δ[1]).map_comp _ _).symm.trans (Category.id_comp _).symm)

/-- Following a symmetric monoidal functor by two maps is following it by their composite. -/
theorem postcomp_postcomp (T : (symmMonoidalFun A D).Obj) (i : D ⟶ R) (p : R ⟶ R') :
    (symmMonoidalFun.postcomp A p).app (op ⦋0⦌) ((symmMonoidalFun.postcomp A i).app (op ⦋0⦌) T) =
      (symmMonoidalFun.postcomp A (i ≫ p)).app (op ⦋0⦌) T :=
  Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- A symmetric monoidal functor has a strict model. -/
theorem exists_isStrictModel {n : ℕ} {A D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hD : IsSymmetricMonoidal D) (T : (symmMonoidalFun A D).Obj) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (j : D ⟶ R) (f : A ⟶ R),
      IsStrictModel T j f := by
  obtain ⟨R, j, f, h₁, h₂, h₃, h₄⟩ := HigherFusion.exists_strictModel hD T
  exact ⟨R, j, f, h₁, h₂, h₃, h₄⟩

namespace IsStrictModel

variable {T : (symmMonoidalFun A D).Obj} {j : D ⟶ R} {f : A ⟶ R} {j' : D ⟶ R'} {f' : A ⟶ R'}

/-- The levels of the target are Kan complexes. -/
theorem kanComplex (h : IsStrictModel T j f) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((R.obj m).obj K) :=
  kanComplex_obj h.fibrant (m, K)

/-- A map between the targets of strict models that respects the equivalences from the target of `T`
is a levelwise weak equivalence. -/
theorem isWeakEquivalence_app (h : IsStrictModel T j f) (h' : IsStrictModel T j' f') {p : R ⟶ R'}
    (hp : j ≫ p = j') (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((p.app m).app K) := by
  refine (h.weakEquivalence m K).of_comp_left ?_
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, hp]
  exact h'.weakEquivalence m K

/-- A map that a levelwise weak equivalence `p` carries to a strict model is a strict model. -/
theorem of_comp {i : D ⟶ R} {g : A ⟶ R} {p : R ⟶ R'} (h : IsStrictModel T j' f')
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (hp : ∀ m K, IsWeakEquivalence ((p.app m).app K)) (hi : i ≫ p = j') (hg : g ≫ p = f') :
    IsStrictModel T i g := by
  refine ⟨hR, h₀, fun m K => .of_comp_right (hp m K) ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, hi]
    exact h.weakEquivalence m K
  · refine (HigherCat.coherentNat.isWeakEquivalence_postcomp _ (Functor.uncurry.map p)
      (fun d => hp d.1 d.2) (kanComplex_obj hR) (kanComplex_obj h.fibrant)).bijective_mapπ₀.1 ?_
    exact (congrArg SSet.π₀.mk ((postcomp_postcomp T i p).trans (hi ▸ rfl))).trans
      (h.component.trans (congrArg SSet.π₀.mk
        ((FurtherTheory.postcompObj_ofNatTrans g p).trans (hg ▸ rfl)).symm))

/-- **Two strict models have a common refinement**: a third one with trivial fibrations to both that
respect the functors and the equivalences from the target of `T`. -/
theorem exists_refinement (h : IsStrictModel T j f) (h' : IsStrictModel T j' f') :
    ∃ (Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : D ⟶ Q) (g : A ⟶ Q) (p : Q ⟶ R)
      (p' : Q ⟶ R'), IsStrictModel T i g ∧
        (MorphismProperty.monomorphisms _).rlp (Functor.uncurry.map p) ∧
        (MorphismProperty.monomorphisms _).rlp (Functor.uncurry.map p') ∧
        i ≫ p = j ∧ g ≫ p = f ∧ i ≫ p' = j' ∧ g ≫ p' = f' := by
  obtain ⟨k, γ, hγ₀, hγ₁⟩ := exists_extension_homotopy h'.fibrant j h.weakEquivalence j'
  have hk (m K) : IsWeakEquivalence ((k.app m).app K) := by
    refine (h.weakEquivalence m K).of_comp_left ?_
    have e (a : Fin 2) : ((γ ≫ pathGamma.ev R' a).app m).app K =
      (γ.app m).app K ≫ pathSpace.ev _ a := rfl
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← hγ₀, e]
    refine .comp (.of_comp_right (isWeakEquivalence_pathSpace_ev _ 1) ?_)
      (isWeakEquivalence_pathSpace_ev _ 0)
    rw [← e, hγ₁]
    exact h'.weakEquivalence m K
  obtain ⟨β, hβ₀, hβ₁⟩ := exists_strict_homotopy h'.fibrant (f := f ≫ k) (f' := f') (by
    refine (congrArg SSet.π₀.mk (FurtherTheory.postcompObj_ofNatTrans f k)).symm.trans
      ((congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp A k)) h.component).symm.trans (Eq.trans ?_
        ((π₀_mk_postcomp_ev h'.kanComplex ((symmMonoidalFun.postcomp A γ).app _ T)).trans
          (Eq.trans ?_ h'.component))))
    · exact congrArg SSet.π₀.mk ((postcomp_postcomp T j k).trans
        (hγ₀ ▸ (postcomp_postcomp T γ (pathGamma.ev R' 0)).symm))
    · exact congrArg SSet.π₀.mk (hγ₁ ▸ postcomp_postcomp T γ (pathGamma.ev R' 1)))
  let κ := Functor.uncurry.map k
  have hx {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (x : B ⟶ R) (y : B ⟶ pathGamma R')
      (h : y ≫ pathGamma.ev R' 0 = x ≫ k) :
      Functor.uncurry.map x ≫ κ =
        (Functor.uncurry.map y ≫ toPaths R') ≫ pathEnd (Functor.uncurry.obj R') 0 := by
    ext d : 2
    exact (congrArg (fun t => (t.app d.1).app d.2) h).symm.trans
      (congrArg (· ≫ pathSpace.ev _ 0) (Category.comp_id _).symm)
  let l {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (x : B ⟶ R) (y : B ⟶ pathGamma R')
      (h : y ≫ pathGamma.ev R' 0 = x ≫ k) : B ⟶ Functor.curry.obj (pathsFrom κ) :=
    curryHom (pullback.lift (Functor.uncurry.map x) (Functor.uncurry.map y ≫ toPaths R') (hx x y h))
  let p : Functor.curry.obj (pathsFrom κ) ⟶ R :=
    Functor.curry.map (pullback.fst _ _) ≫ Functor.currying.unitIso.inv.app R
  let p' : Functor.curry.obj (pathsFrom κ) ⟶ R' :=
    Functor.curry.map (pathsFromEnd κ) ≫ Functor.currying.unitIso.inv.app R'
  have hp {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (x : B ⟶ R) (y : B ⟶ pathGamma R')
      (h : y ≫ pathGamma.ev R' 0 = x ≫ k) : l x y h ≫ p = x := by
    ext m K : 4
    exact (congrArg ((pullback.lift _ _ (hx x y h)).app (m, K) ≫ ·) (Category.comp_id _)).trans
      (NatTrans.congr_app (pullback.lift_fst _ _ (hx x y h)) (m, K))
  have hp' {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (x : B ⟶ R) (y : B ⟶ pathGamma R')
      (h : y ≫ pathGamma.ev R' 0 = x ≫ k) : l x y h ≫ p' = y ≫ pathGamma.ev R' 1 := by
    ext m K : 4
    refine (congrArg ((pullback.lift _ _ (hx x y h)).app (m, K) ≫ ·) (Category.comp_id _)).trans
      ((NatTrans.congr_app (pullback.lift_snd_assoc _ _ (hx x y h) _) (m, K)).trans ?_)
    exact congrArg (· ≫ pathSpace.ev _ 1) (Category.comp_id _)
  refine ⟨Functor.curry.obj (pathsFrom κ), l j γ hγ₀, l f β hβ₀, p, p',
    h.of_comp ?_ (fun K => ?_) (fun m K => ?_) (hp j γ hγ₀) (hp f β hβ₀), ?_, ?_,
    hp j γ hγ₀, hp f β hβ₀, (hp' j γ hγ₀).trans hγ₁, (hp' f β hβ₀).trans hβ₁⟩
  · exact HigherFusion.isInjectivelyFibrant_of_retract
      (isInjectivelyFibrant_pathsFrom h.fibrant h'.fibrant)
      (Functor.currying.counitIso.app (pathsFrom κ)).hom_inv_id
  · have sq := (IsPullback.of_hasPullback κ (pathEnd (Functor.uncurry.obj R') 0)).map
      ((evaluation (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) SSet.{u}).obj ((0 : ℕ), K))
    have hX := isTerminalOfUnique (h.point K)
    have hY := isTerminalOfUnique (h'.point K)
    have hP := pathSpace.isTerminal hY
    exact nonempty_unique_of_isTerminal (.ofUniqueHom
      (fun _ => sq.lift (hX.from _) (hP.from _) (hY.hom_ext _ _))
      fun _ _ => sq.hom_ext (hX.hom_ext _ _) (hP.hom_ext _ _))
  · exact (isWeakEquivalence_pathsFrom_fst h'.fibrant (m, K)).comp (isWeakEquivalence_id _)
  · have e : Functor.uncurry.map p =
        (Functor.currying.counitIso.app (pathsFrom κ)).hom ≫ pullback.fst _ _ :=
      NatTrans.ext (funext fun d => (Category.comp_id _).trans (Category.id_comp _).symm)
    rw [e]
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 (rlp_pathsFrom_fst h'.fibrant)
  · have e : Functor.uncurry.map p' =
        (Functor.currying.counitIso.app (pathsFrom κ)).hom ≫ pathsFromEnd κ :=
      NatTrans.ext (funext fun d => (Category.comp_id _).trans (Category.id_comp _).symm)
    rw [e]
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
      (rlp_pathsFromEnd h.fibrant h'.fibrant fun d => hk d.1 d.2)

end IsStrictModel

end Gamma

end AdditionalLemmas.CircleCore

end
