/-
Detection of the loop of one turn along families of composable arrows.
-/
import Canon.Lemmas.FusionFieldTheory.RotationSphere.DetectsTurn
import Canon.FusionFieldTheory.Proofs.RotationSphere.MiddleWitnesses
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Lifting

/-!
# Detection along families of composable arrows

Let arrows out of `a` and arrows into `c` of a simplicial space be given over one family of middle
objects. Then composition detects the loop of one turn at the pair over one parameter exactly when
it does at the pair over any other parameter of the same component: over a contractible space of
parameters the witnesses with moving middle object are those over any parameter.

## Main results

* `FusionFieldTheory.RotationSphere.CompositionDetectsTurn.of_contractibleFamily`: over a
  contractible Kan complex of parameters.
* `FusionFieldTheory.RotationSphere.CompositionDetectsTurn.of_family`: over any parameters in one
  component.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherBord Matrix CobordismLow.DualLink

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {X Z' S : SSet.{0}} (g : X ⟶ Z') (k : S ⟶ Z')

/-- The point over one parameter of a section of a homotopy fibre product lies in the fibre over
that parameter. -/
theorem hoPullback_map_app_eq {Q : SSet.{0}} {h : Q ⟶ Z'} {τ : S ⟶ Q}
    (P : S ⟶ hoPullback g h) {s : S _⦋0⦌}
    (σ : (Δ[0] : SSet.{0}) ⟶ Z') (hσ : σ ≫ 𝟙 Z' = SSet.const s ≫ k)
    (w : σ ≫ 𝟙 Z' = SSet.const (τ.app _ s) ≫ h)
    (h₀ : (P ≫ hoPullback.fst g h) ≫ g = (P ≫ hoPullback.path g h) ≫ pathSpace.ev Z' 0)
    (h₁ : 𝟙 S ≫ k = (P ≫ hoPullback.path g h) ≫ pathSpace.ev Z' 1)
    (f : (hoPullback g σ) _⦋0⦌)
    (hf : (hoPullback.map (𝟙 X) (SSet.const (τ.app _ s)) (𝟙 Z') (by simp) w).app _ f =
      P.app _ s) :
    (hoPullback.map (f' := g) (g' := k) (𝟙 X) (SSet.const s) (𝟙 Z') (by simp) hσ).app _ f =
      (hoPullback.mk (P ≫ hoPullback.fst g h) (𝟙 S) (P ≫ hoPullback.path g h) h₀ h₁).app _ s := by
  refine SSet.yonedaEquiv.symm.injective ?_
  have e : ∀ {A B : SSet.{0}} (φ : A ⟶ B) (x : A _⦋0⦌),
      SSet.yonedaEquiv.symm (φ.app _ x) = SSet.yonedaEquiv.symm x ≫ φ := fun φ x ↦
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply])
  have hf' := congrArg SSet.yonedaEquiv.symm hf
  rw [e, e] at hf'
  rw [e, e]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simpa only [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst, Category.comp_id] using
      congrArg (· ≫ hoPullback.fst g h) hf'
  · simp only [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd, Category.comp_id,
      SSet.comp_const, SSet.yonedaEquiv_symm_zero]
  · simpa only [Category.assoc, hoPullback.map_path, hoPullback.mk_path, Functor.map_id,
      Category.comp_id] using congrArg (· ≫ hoPullback.path g h) hf'

variable {Y : SimplicialObject SSet.{0}} {a c b b' : (Y _⦋0⦌) _⦋0⦌}

/-- **Detection over a contractible family.** Arrows `P` out of `a` and `R` into `c` over one
family of middle objects, parametrised by a contractible Kan complex, detect the turn at one
parameter when they do at another. -/
theorem CompositionDetectsTurn.of_contractibleFamily (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌))
    {S : SSet.{0}} [SSet.KanComplex S]
    (hS : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from S))
    {τ : S ⟶ Y _⦋0⦌} {P : S ⟶ arrowsFrom Y a} (hP : P ≫ hoPullback.snd _ _ = τ)
    {R : S ⟶ arrowsInto Y c} (hR : R ≫ hoPullback.snd _ _ = τ) (s t : S _⦋0⦌)
    (hs : τ.app _ s = b) (ht : τ.app _ t = b') {f : (HigherCat.mapSpace Y a b) _⦋0⦌}
    {r : (HigherCat.mapSpace Y b c) _⦋0⦌} {f' : (HigherCat.mapSpace Y a b') _⦋0⦌}
    {r' : (HigherCat.mapSpace Y b' c) _⦋0⦌}
    (hf : (targetIncl Y a b).app _ f = P.app _ s) (hr : (sourceIncl Y c b).app _ r = R.app _ s)
    (hf' : (targetIncl Y a b').app _ f' = P.app _ t)
    (hr' : (sourceIncl Y c b').app _ r' = R.app _ t)
    (h : CompositionDetectsTurn f r) : CompositionDetectsTurn f' r' := by
  subst hs ht
  have := hY 0
  have := hY 1
  have := hY 2
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌ ⊗ Y _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{0}
  have hpt : ∀ x : S _⦋0⦌, HigherCat.IsWeakEquivalence (SSet.const x : (Δ[0] : SSet.{0}) ⟶ S) :=
    fun x ↦ HigherCat.IsWeakEquivalence.of_comp_right hS (by
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _)]
      exact isWeakEquivalence_id _)
  -- the sides and the triangles with middle object in the family
  let kA := τ ≫ lift (SSet.const a) (𝟙 (Y _⦋0⦌))
  let kB := τ ≫ lift (𝟙 (Y _⦋0⦌)) (SSet.const c)
  let kW := τ ≫ lift (SSet.const a) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))
  let A' := hoPullback (arrowEnds Y) kA
  let B' := hoPullback (arrowEnds Y) kB
  let W' := hoPullback (triangleVertices Y) kW
  have : SSet.KanComplex A' := kanComplex_hoPullback _ _
  have : SSet.KanComplex B' := kanComplex_hoPullback _ _
  have : SSet.KanComplex W' := kanComplex_hoPullback _ _
  let first : W' ⟶ A' :=
    hoPullback.map (Y.δ 2) (𝟙 _) (lift (fst _ _) (snd _ _ ≫ fst _ _))
      (by ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
      (by ext : 1 <;> simp [kW, kA, SSet.comp_const])
  let second : W' ⟶ B' :=
    hoPullback.map (Y.δ 0) (𝟙 _) (snd _ _)
      (by ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
      (by ext : 1 <;> simp [kW, kB, SSet.comp_const])
  let composite : W' ⟶ HigherCat.mapSpace Y a c :=
    hoPullback.map (Y.δ 1) (SSet.stdSimplex.isTerminalObj₀.from _)
      (lift (fst _ _) (snd _ _ ≫ snd _ _))
      (by ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
      (by ext : 1 <;> simp [kW, SSet.comp_const])
  -- the inclusions over a parameter
  let inA (x : S _⦋0⦌) : HigherCat.mapSpace Y a (τ.app _ x) ⟶ A' :=
    hoPullback.map (𝟙 _) (SSet.const x) (𝟙 _) (by simp)
      (by ext : 1 <;> simp [kA, SSet.comp_const, SSet.const_comp])
  let inB (x : S _⦋0⦌) : HigherCat.mapSpace Y (τ.app _ x) c ⟶ B' :=
    hoPullback.map (𝟙 _) (SSet.const x) (𝟙 _) (by simp)
      (by ext : 1 <;> simp [kB, SSet.comp_const, SSet.const_comp])
  let inW (x : S _⦋0⦌) : compSpace Y a (τ.app _ x) c ⟶ W' :=
    hoPullback.map (𝟙 _) (SSet.const x) (𝟙 _) (by simp)
      (by ext : 1 <;> [skip; ext : 1] <;> simp [kW, SSet.comp_const, SSet.const_comp])
  have hA : ∀ x, HigherCat.IsWeakEquivalence (inA x) := fun x ↦
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) (hpt x)
      (isWeakEquivalence_id _) _ _
  have hB : ∀ x, HigherCat.IsWeakEquivalence (inB x) := fun x ↦
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) (hpt x)
      (isWeakEquivalence_id _) _ _
  have hW : ∀ x, HigherCat.IsWeakEquivalence (inW x) := fun x ↦
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) (hpt x)
      (isWeakEquivalence_id _) _ _
  have e₁ : ∀ x, inW x ≫ first = compSpace.first Y a (τ.app _ x) c ≫ inA x := fun x ↦ by
    refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
    congr 1
  have e₂ : ∀ x, inW x ≫ second = compSpace.second Y a (τ.app _ x) c ≫ inB x := fun x ↦ by
    refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
    congr 1
  have e₃ : ∀ x, inW x ≫ composite =
      compSpace.composite Y a (τ.app _ x) c ≫ 𝟙 (HigherCat.mapSpace Y a c) := fun x ↦ by
    rw [Category.comp_id]
    refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
    unfold compSpace.composite
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hKan : ∀ x, SSet.KanComplex (HigherCat.mapSpace Y a (τ.app _ x)) ∧
      SSet.KanComplex (HigherCat.mapSpace Y (τ.app _ x) c) ∧
      SSet.KanComplex (compSpace Y a (τ.app _ x) c) := fun x ↦
    ⟨(kanComplex_mapSpace_and_compSpace hY a _ c).1,
      (kanComplex_mapSpace_and_compSpace hY _ c c).1,
      (kanComplex_mapSpace_and_compSpace hY a _ c).2⟩
  have := (hKan s).1
  have := (hKan s).2.1
  have := (hKan s).2.2
  have := (hKan t).1
  have := (kanComplex_mapSpace_and_compSpace hY a c c).1
  have hd : DetectsTurn first second composite ((inA s).app _ f) ((inB s).app _ r) :=
    DetectsTurn.map h (hW s) (hA s) (hB s) (isWeakEquivalence_id _) (e₁ s) (e₂ s) (e₃ s)
  -- the sections
  let secA : S ⟶ A' := hoPullback.mk (P ≫ hoPullback.fst _ _) (𝟙 S) (P ≫ hoPullback.path _ _)
    (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
    (by rw [Category.id_comp, Category.assoc, ← hoPullback.condition₁, reassoc_of% hP])
  let secB : S ⟶ B' := hoPullback.mk (R ≫ hoPullback.fst _ _) (𝟙 S) (R ≫ hoPullback.path _ _)
    (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
    (by rw [Category.id_comp, Category.assoc, ← hoPullback.condition₁, reassoc_of% hR])
  have hst : SSet.π₀.mk t = SSet.π₀.mk s := hS.bijective_mapπ₀.1 (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)))
  have hsecA := congrArg (SSet.mapπ₀ secA) hst
  have hsecB := congrArg (SSet.mapπ₀ secB) hst
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hsecA hsecB
  refine DetectsTurn.of_map (hd.congr (a' := (inA t).app _ f') (b' := (inB t).app _ r') ?_ ?_)
    (e₁ t) (e₂ t) (e₃ t) fun k hk ↦ hk.of_comp (hA t)
  · exact (congrArg SSet.π₀.mk (hoPullback_map_app_eq _ kA P _ _ _ _ _ f' hf')).trans
      (hsecA.trans (congrArg SSet.π₀.mk (hoPullback_map_app_eq _ kA P _ _ _ _ _ f hf)).symm)
  · exact (congrArg SSet.π₀.mk (hoPullback_map_app_eq _ kB R _ _ _ _ _ r' hr')).trans
      (hsecB.trans (congrArg SSet.π₀.mk (hoPullback_map_app_eq _ kB R _ _ _ _ _ r hr)).symm)

/-- Detection at the two ends of an edge of parameters is the same: the family along the edge
extends over a contractible Kan complex. -/
theorem compositionDetectsTurn_iff_of_edge (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌))
    {S : SSet.{0}} {τ : S ⟶ Y _⦋0⦌} {P : S ⟶ arrowsFrom Y a} (hP : P ≫ hoPullback.snd _ _ = τ)
    {R : S ⟶ arrowsInto Y c} (hR : R ≫ hoPullback.snd _ _ = τ) {x y : S _⦋0⦌} (e : SSet.Edge x y)
    {p : (HigherCat.mapSpace Y a (τ.app _ x)) _⦋0⦌} {q : (HigherCat.mapSpace Y (τ.app _ x) c) _⦋0⦌}
    {p' : (HigherCat.mapSpace Y a (τ.app _ y)) _⦋0⦌}
    {q' : (HigherCat.mapSpace Y (τ.app _ y) c) _⦋0⦌}
    (hp : (targetIncl Y a _).app _ p = P.app _ x) (hq : (sourceIncl Y c _).app _ q = R.app _ x)
    (hp' : (targetIncl Y a _).app _ p' = P.app _ y)
    (hq' : (sourceIncl Y c _).app _ q' = R.app _ y) :
    CompositionDetectsTurn p q ↔ CompositionDetectsTurn p' q' := by
  have := hY 0
  have := hY 1
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := fibration_hoPullback_snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))
  have := kanComplex_hoPullback (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌)))
  have := kanComplex_hoPullback (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))
  let E := SSet.yonedaEquiv.symm e.edge
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have hi : Canon.IsWeakEquivalence d.i := Canon.IsWeakEquivalence.of_anodyne d.hi
  have := Canon.mono_of_anodyneExtensions d.hi
  have hT : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from d.Z) :=
    HigherCat.IsWeakEquivalence.of_comp_left ((Bridge.isWeakEquivalence_iff _).1 hi) (by
      rw [SSet.stdSimplex.isTerminalObj₀.comp_from]
      exact isWeakEquivalence_stdSimplex_one_from)
  obtain ⟨P', hP'⟩ := exists_extension_of_anodyneExtensions d.hi (E ≫ P)
  obtain ⟨R', hR', hR''⟩ := Canon.exists_lift_of_isWeakEquivalence
    (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))) d.i hi (E ≫ R)
    (P' ≫ hoPullback.snd _ _) (by rw [Category.assoc, hR, reassoc_of% hP', hP])
  have hE : ∀ {v : (Δ[1] : SSet.{0}) _⦋0⦌} {z : S _⦋0⦌},
      (SSet.const v : Δ[0] ⟶ Δ[1]) ≫ E = SSet.const z → E.app _ v = z := fun {v z} h ↦ by
    rw [SSet.const_comp] at h
    rw [← SSet.yonedaEquiv_const (E.app (op ⦋0⦌) v), h, SSet.yonedaEquiv_const]
  have hxE := hE (intervalVertex_zero_comp_edge e)
  have hyE := hE (intervalVertex_one_comp_edge e)
  have at' : ∀ (v : (Δ[1] : SSet.{0}) _⦋0⦌) (z : S _⦋0⦌), E.app _ v = z →
      P'.app _ (d.i.app _ v) = P.app _ z ∧ R'.app _ (d.i.app _ v) = R.app _ z ∧
      (P' ≫ hoPullback.snd _ _).app _ (d.i.app _ v) = τ.app _ z := by
    rintro v z rfl
    exact ⟨congrArg (fun φ ↦ φ.app (op ⦋0⦌) v) hP', congrArg (fun φ ↦ φ.app (op ⦋0⦌) v) hR',
      (congrArg ((hoPullback.snd _ _).app _) (congrArg (fun φ ↦ φ.app (op ⦋0⦌) v) hP')).trans
        (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (E.app _ v)) hP)⟩
  obtain ⟨h₀, h₀', h₀''⟩ := at' _ x hxE
  obtain ⟨h₁, h₁', h₁''⟩ := at' _ y hyE
  exact ⟨fun hd ↦ .of_contractibleFamily hY hT rfl hR'' _ _ h₀'' h₁'' (hp.trans h₀.symm)
      (hq.trans h₀'.symm) (hp'.trans h₁.symm) (hq'.trans h₁'.symm) hd,
    fun hd ↦ .of_contractibleFamily hY hT rfl hR'' _ _ h₁'' h₀'' (hp'.trans h₁.symm)
      (hq'.trans h₁'.symm) (hp.trans h₀.symm) (hq.trans h₀'.symm) hd⟩

/-- **Detection along a family**: arrows out of `a` and into `c` over one family of middle
objects detect the turn at one parameter when they do at another of the same component. -/
theorem CompositionDetectsTurn.of_family (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌))
    {S : SSet.{0}} {τ : S ⟶ Y _⦋0⦌} {P : S ⟶ arrowsFrom Y a} (hP : P ≫ hoPullback.snd _ _ = τ)
    {R : S ⟶ arrowsInto Y c} (hR : R ≫ hoPullback.snd _ _ = τ) {s t : S _⦋0⦌}
    (hst : SSet.π₀.mk s = SSet.π₀.mk t)
    (hs : τ.app _ s = b) (ht : τ.app _ t = b') {f : (HigherCat.mapSpace Y a b) _⦋0⦌}
    {r : (HigherCat.mapSpace Y b c) _⦋0⦌} {f' : (HigherCat.mapSpace Y a b') _⦋0⦌}
    {r' : (HigherCat.mapSpace Y b' c) _⦋0⦌}
    (hf : (targetIncl Y a b).app _ f = P.app _ s) (hr : (sourceIncl Y c b).app _ r = R.app _ s)
    (hf' : (targetIncl Y a b').app _ f' = P.app _ t)
    (hr' : (sourceIncl Y c b').app _ r' = R.app _ t)
    (h : CompositionDetectsTurn f r) : CompositionDetectsTurn f' r' := by
  -- arrows over every parameter
  have hasArrows : ∀ x, ∃ (p : (HigherCat.mapSpace Y a (τ.app _ x)) _⦋0⦌)
      (q : (HigherCat.mapSpace Y (τ.app _ x) c) _⦋0⦌),
      (targetIncl Y a _).app _ p = P.app _ x ∧ (sourceIncl Y c _).app _ q = R.app _ x := by
    intro x
    have sq : IsPullback (targetIncl Y a (τ.app _ x)) (hoPullback.snd _ _)
        (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
        (SSet.const (τ.app _ x)) := isPullback_hoPullback_map_snd_of_eq _ _ _ _
    have sq' : IsPullback (sourceIncl Y c (τ.app _ x)) (hoPullback.snd _ _)
        (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))
        (SSet.const (τ.app _ x)) := isPullback_hoPullback_map_snd_of_eq _ _ _ _
    refine ⟨SSet.yonedaEquiv (sq.lift (SSet.const (P.app _ x)) (𝟙 _) ?_),
      SSet.yonedaEquiv (sq'.lift (SSet.const (R.app _ x)) (𝟙 _) ?_), ?_, ?_⟩
    · rw [SSet.const_comp, Category.id_comp, ← hP]; rfl
    · rw [SSet.const_comp, Category.id_comp, ← hR]; rfl
    · rw [← SSet.yonedaEquiv_comp, sq.lift_fst, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, sq'.lift_fst, SSet.yonedaEquiv_const]
  subst hs ht
  suffices key : ∀ x y : S _⦋0⦌, Relation.EqvGen SSet.π₀Rel x y →
      ∀ (p : (HigherCat.mapSpace Y a (τ.app _ x)) _⦋0⦌)
        (q : (HigherCat.mapSpace Y (τ.app _ x) c) _⦋0⦌)
        (p' : (HigherCat.mapSpace Y a (τ.app _ y)) _⦋0⦌)
        (q' : (HigherCat.mapSpace Y (τ.app _ y) c) _⦋0⦌),
      (targetIncl Y a _).app _ p = P.app _ x → (sourceIncl Y c _).app _ q = R.app _ x →
      (targetIncl Y a _).app _ p' = P.app _ y → (sourceIncl Y c _).app _ q' = R.app _ y →
      (CompositionDetectsTurn p q ↔ CompositionDetectsTurn p' q') from
    (key s t ((SSet.π₀.mk_eq_mk_iff _ _).1 hst) f r f' r' hf hr hf' hr').1 h
  intro x y hxy
  induction hxy with
  | rel x y e => exact fun p q p' q' hp hq hp' hq' ↦
      compositionDetectsTurn_iff_of_edge hY hP hR (Nonempty.some e) hp hq hp' hq'
  | refl x =>
    exact fun p q p' q' hp hq hp' hq' ↦
      compositionDetectsTurn_iff_of_edge hY hP hR (SSet.Edge.id x) hp hq hp' hq'
  | symm x y _ ih => exact fun p q p' q' hp hq hp' hq' ↦ (ih p' q' p q hp' hq' hp hq).symm
  | trans x y z _ _ ih₁ ih₂ =>
    intro p q p' q' hp hq hp' hq'
    obtain ⟨p₀, q₀, hp₀, hq₀⟩ := hasArrows y
    exact (ih₁ p q p₀ q₀ hp hq hp₀ hq₀).trans (ih₂ p₀ q₀ p' q' hp₀ hq₀ hp' hq')

end FusionFieldTheory.RotationSphere
