import Canon.Bridge.Proofs.InfinityCat.Presheaves.TwistedArrowInitial
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.Descent.PairingSections
import Canon.Lemmas.InfinityCat.PresentableTensor.ArrowFamily
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.PresentableTensor.TwistedClass
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Functors made up by universal arrows

For `f : Y ⟶ X` and `g : A ⊗ Yᵒᵖ ⟶ X` the arrows from the values of `f` to those of `g` form a
left fibration over `A ⊗ Yᵒᵖ`.  A universal arrow from `f y` to `g (-, y)` is an initial vertex
of its fibre over `y`.  So universal arrows at all vertices make up a functor `V : Y ⟶ A` with a
family of arrows, and such a functor maps to any other, uniquely at the level of components.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `InfinityCat.exists_arrowFamily`: existence.
* `InfinityCat.IsArrowFamily.exists_transformation`: comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.edgewiseSubdivision (toOp toSelf)

noncomputable section

namespace SSet

/-- Maps out of two copies of a simplicial set, as a product with the boundary of an interval. -/
theorem exists_boundaryOne {K Z : SSet.{u}} (a b : K ⟶ Z) :
    ∃ G : K ⊗ (∂Δ[1] : SSet.{u}) ⟶ Z, K ◁ boundary.ι (1 : Fin 2) ≫ G = fst _ _ ≫ a ∧
      K ◁ boundary.ι (0 : Fin 2) ≫ G = fst _ _ ≫ b := by
  obtain ⟨G, -, h⟩ := InfinityCat.exists_boundaryOne_family
    (π := stdSimplex.isTerminalObj₀.from Z) a b (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨G, h⟩

open MonoidalClosed in
/-- Two maps out of a product with the boundary of an interval agree if they do at both ends. -/
theorem boundaryOne_hom_ext {K Z : SSet.{u}} {G G' : K ⊗ (∂Δ[1] : SSet.{u}) ⟶ Z}
    (h₁ : K ◁ boundary.ι (1 : Fin 2) ≫ G = K ◁ boundary.ι (1 : Fin 2) ≫ G')
    (h₀ : K ◁ boundary.ι (0 : Fin 2) ≫ G = K ◁ boundary.ι (0 : Fin 2) ≫ G') : G = G' :=
  curry_injective (boundary.hom_ext fun j => by
    rw [← curry_natural_left, ← curry_natural_left]
    fin_cases j
    · exact congrArg curry h₀
    · exact congrArg curry h₁)

namespace TwistedArrow

variable {X : SSet.{u}}

/-- The twisted arrows of `X` out of `x`, with their right ends. -/
abbrev source (x : X _⦋0⦌) : SSet.{u} :=
  pullback X.twistedDiagonal (lift (SSet.const (opObjEquiv.symm x)) (𝟙 X))

/-- The right ends of the twisted arrows out of `x`. -/
abbrev source.target (x : X _⦋0⦌) : source x ⟶ X := pullback.snd _ _

/-- The left ends of the twisted arrows out of `x` are `x`. -/
theorem source.fst_toOp (x : X _⦋0⦌) :
    pullback.fst _ _ ≫ toOp X = (SSet.const (opObjEquiv.symm x) : source x ⟶ X.op) := by
  rw [← twistedDiagonal_fst, pullback.condition_assoc, lift_fst, comp_const]

/-- Maps to the twisted arrows out of `x`. -/
def source.mk {T : SSet.{u}} (x : X _⦋0⦌) (a : T ⟶ edgewiseSubdivision.obj X)
    (h : a ≫ toOp X = SSet.const (opObjEquiv.symm x)) : T ⟶ source x :=
  pullback.lift a (a ≫ toSelf X) (CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, twistedDiagonal_fst, h, Category.assoc, lift_fst, comp_const])
    (by rw [Category.assoc, twistedDiagonal_snd, Category.assoc, lift_snd, Category.comp_id]))

theorem source.mk_fst {T : SSet.{u}} (x : X _⦋0⦌) (a : T ⟶ edgewiseSubdivision.obj X)
    (h : a ≫ toOp X = SSet.const (opObjEquiv.symm x)) :
    source.mk x a h ≫ pullback.fst _ _ = a :=
  pullback.lift_fst _ _ _

theorem source.mk_target {T : SSet.{u}} (x : X _⦋0⦌) (a : T ⟶ edgewiseSubdivision.obj X)
    (h : a ≫ toOp X = SSet.const (opObjEquiv.symm x)) :
    source.mk x a h ≫ source.target x = a ≫ toSelf X :=
  pullback.lift_snd _ _ _

/-- The left end of an identity. -/
theorem toOp_idArrow (x : X _⦋0⦌) : (toOp X).app _ (idArrow x) = opObjEquiv.symm x :=
  opObjEquiv.injective ((map_comp_op X _ _ x).symm.trans ((congrArg (fun g => X.map g x)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
      (Functor.map_id_apply X _ x)))

/-- The right end of an identity. -/
theorem target_idArrow' (x : X _⦋0⦌) : (toSelf X).app _ (idArrow x) = x :=
  target_idArrow x

theorem source.hom_ext {T : SSet.{u}} {x : X _⦋0⦌} {a b : T ⟶ source x}
    (h : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a = b := by
  refine pullback.hom_ext h ?_
  have e : (source.target x : source x ⟶ X) = pullback.fst _ _ ≫ toSelf X := by
    rw [← twistedDiagonal_snd, pullback.condition_assoc, lift_snd, Category.comp_id]
  rw [show pullback.snd _ _ = source.target x from rfl, e, reassoc_of% h]

/-- The identity among the twisted arrows out of `x` is strongly initial. -/
theorem isStronglyInitial_source [Quasicategory X] {x : X _⦋0⦌} {v : (source x) _⦋0⦌}
    (hv : (pullback.fst _ _ : source x ⟶ _).app _ v = idArrow x) :
    InfinityCat.IsStronglyInitial v := by
  have h : IsPullback ((pullback.fst _ _ : source x ⟶ _) ≫ (flipIso X).inv)
      (stdSimplex.isTerminalObj₀.from _)
      (X.op.twistedDiagonal ≫ snd _ _) (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ X.op) := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => source.mk x (s.fst ≫ (flipIso X).hom) ?_)
      (fun s => ?_) (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s m hm _ => ?_)⟩⟩
    · rw [Category.assoc, ← flipIso_hom_source, Iso.inv_hom_id_assoc, twistedDiagonal_fst,
        comp_const, source.fst_toOp]
    · rw [Category.assoc, ← twistedDiagonal_fst, flipIso_hom_source, s.condition, comp_const]
    · rw [reassoc_of% (source.mk_fst x _ _), Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · refine source.hom_ext ?_
      rw [source.mk_fst, ← cancel_mono (flipIso X).inv, Category.assoc, hm, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
  have := JoyalHorn.quasicategory_op (S := X)
  refine isStronglyInitial_of_isPullback h ?_
  rw [NatTrans.comp_app_apply, hv]
  refine (congrArg ((flipIso X).inv.app (op ⦋0⦌))
    (flipIso_hom_idArrow (opObjEquiv.symm x)).symm).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (flipIso X).hom_inv_id _) _

open SimplexCategory in
/-- Every twisted arrow out of `x` receives an edge from the identity over its own edge. -/
theorem exists_edge_out_of_idArrow {x : X _⦋0⦌} (v w : (source x) _⦋0⦌)
    (hv : (pullback.fst _ _ : source x ⟶ _).app _ v = idArrow x) :
    ∃ e : Edge v w, (source.target x).app _ e.edge =
      (pullback.fst _ _ : source x ⟶ _).app _ w := by
  let p₁ : source x ⟶ edgewiseSubdivision.obj X := pullback.fst _ _
  let u : X _⦋1⦌ := p₁.app _ w
  let ψ : edgewise.obj ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
    { toFun := fun q => if q.val = 3 then 1 else 0
      monotone' := fun a b hab => by
        have hb := b.is_lt
        have e : (edgewise.obj ⦋1⦌).len = 3 := rfl
        have e' : (⦋1⦌ : SimplexCategory).len = 1 := rfl
        have hab' : a.val ≤ b.val := hab
        dsimp only
        split_ifs <;> first | (exact le_rfl) | (exact Fin.zero_le _) | omega }
  let τ : (edgewiseSubdivision.obj X) _⦋1⦌ := X.map ψ.op u
  have hu : opObjEquiv ((toOp X).app _ (p₁.app _ w)) = x := by
    refine (congrArg opObjEquiv ?_).trans (opObjEquiv.apply_symm_apply x)
    exact ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (source.fst_toOp x) _) w)).trans
        (const_app_vertex _ _)
  have hτ : SSet.yonedaEquiv.symm τ ≫ toOp X = SSet.const (opObjEquiv.symm x) := by
    refine SSet.yonedaEquiv.injective ?_
    refine ((SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)))).trans ?_
    refine opObjEquiv.injective ?_
    change X.map (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj ⦋1⦌) ⦋1⦌).op
      (X.map ψ.op u) = X.map (SimplexCategory.rev.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op x
    rw [← hu]
    change _ = X.map _ (X.map _ u)
    refine (Functor.map_comp_apply X _ _ u).symm.trans (Eq.trans ?_ (Functor.map_comp_apply X _ _ u))
    refine congrArg (fun t => X.map t u) (Quiver.Hom.unop_inj ?_)
    ext q : 3
    fin_cases q <;> rfl
  let t : Δ[1] ⟶ source x := source.mk x (SSet.yonedaEquiv.symm τ) hτ
  have ht : ∀ j : Fin 2, ∀ r : (source x) _⦋0⦌,
      X.map (edgewise.map (SimplexCategory.δ j) ≫ ψ).op u = p₁.app _ r →
      (source x).δ j (SSet.yonedaEquiv t) = r := fun j r hr => by
    refine SSet.yonedaEquiv.symm.injective (source.hom_ext (SSet.yonedaEquiv.injective ?_))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    change p₁.app _ ((source x).map (SimplexCategory.δ j).op _) = p₁.app _ r
    rw [NatTrans.naturality_apply, ← SSet.yonedaEquiv_comp, source.mk_fst,
      Equiv.apply_symm_apply, ← hr, op_comp, Functor.map_comp_apply]
    rfl
  refine ⟨Edge.mk (SSet.yonedaEquiv t) (ht 1 v ?_) (ht 0 w ?_), ?_⟩
  · rw [hv]
    conv_rhs => rw [← hu]
    change _ = X.map _ (X.map _ u)
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ u)
    refine congrArg (fun t => X.map t u) (Quiver.Hom.unop_inj ?_)
    ext q : 3
    fin_cases q <;> rfl
  · refine (congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map t.op u)
      (?_ : _ = 𝟙 _)).trans (Functor.map_id_apply X _ u)
    ext q : 3
    fin_cases q <;> rfl
  · change (source.target x).app _ (SSet.yonedaEquiv t) = u
    rw [← SSet.yonedaEquiv_comp, source.mk_target, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    change X.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌).op (X.map ψ.op u) = u
    refine ((Functor.map_comp_apply X _ _ u).symm.trans (congrArg (fun t => X.map t u)
      (Quiver.Hom.unop_inj (?_ : _ = 𝟙 _)))).trans (Functor.map_id_apply X _ u)
    ext q : 3
    fin_cases q <;> rfl

end TwistedArrow

end SSet

namespace InfinityCat

open SSet.TwistedArrow

variable {A X Y : SSet.{u}} (f : Y ⟶ X) (g : A ⊗ Y.op ⟶ X)

/-- The arrows from the values of `f` to those of `g`, over `A ⊗ Yᵒᵖ`. -/
abbrev arrowsBetween : SSet.{u} :=
  pullback X.twistedDiagonal (lift (snd A Y.op ≫ opFunctor.map f) g)

/-- Their projection. -/
abbrev arrowsBetween.proj : arrowsBetween f g ⟶ A ⊗ Y.op := pullback.snd _ _

/-- The value of a family at a vertex is universal. -/
def IsUniversalFamily (V : Y ⟶ A) (φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X) :
    Prop :=
  ∀ (y : Y _⦋0⦌) (e : Edge (f.app _ y) ((sliceAt g y).app _ (V.app _ y))),
    e.edge = φ.app _ (idArrow y) → IsUniversalArrow (sliceAt g y) e

variable {f g}

/-- The left and right ends of a map to the arrows. -/
theorem arrowsBetween.ends {T : SSet.{u}} (a : T ⟶ arrowsBetween f g) :
    a ≫ pullback.fst _ _ ≫ toOp X = a ≫ proj f g ≫ snd _ _ ≫ opFunctor.map f ∧
      a ≫ pullback.fst _ _ ≫ toSelf X = a ≫ proj f g ≫ g := by
  constructor
  · rw [← twistedDiagonal_fst, pullback.condition_assoc, lift_fst]
  · rw [← twistedDiagonal_snd, pullback.condition_assoc, lift_snd]

variable [Quasicategory A] [Quasicategory X]

/-- A universal arrow gives a vertex initial in its fibre over `Yᵒᵖ`. -/
theorem isFibrewiseInitialOver_arrowsBetween (η : (arrowsBetween f g) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (arrowsBetween.proj f g ≫ snd A Y.op).app _ η = opObjEquiv.symm y)
    (e : Edge (f.app _ y) ((sliceAt g y).app _ ((arrowsBetween.proj f g ≫ fst A Y.op).app _ η)))
    (he₁ : e.edge = (pullback.fst _ _ : arrowsBetween f g ⟶ _).app _ η)
    (he : IsUniversalArrow (sliceAt g y) e) :
    IsFibrewiseInitialOver (arrowsBetween.proj f g ≫ snd A Y.op) (𝟙 Y.op) η := by
  intro n σ τ hστ hσ₀ hτ
  rw [Category.comp_id, hy] at hτ
  change τ = SSet.const (opObjEquiv.symm y) at hτ
  subst hτ
  let x := f.app _ y
  let pk : source x ⟶ X := source.target x
  let G : A ⟶ X := sliceAt g y
  let Yk := pullback pk G
  have hx : (opFunctor.map f).app _ (opObjEquiv.symm y) = opObjEquiv.symm x := rfl
  have hσop : (σ ≫ pullback.fst _ _) ≫ toOp X = SSet.const (opObjEquiv.symm x) := by
    rw [Category.assoc, (arrowsBetween.ends σ).1, ← Category.assoc, ← Category.assoc,
      show (σ ≫ arrowsBetween.proj f g) ≫ snd A Y.op = _ from (Category.assoc _ _ _).trans hστ,
      comp_const, const_comp, hx]
  have hσg : (σ ≫ pullback.fst _ _) ≫ toSelf X =
      (σ ≫ arrowsBetween.proj f g ≫ fst A Y.op) ≫ G := by
    rw [Category.assoc, (arrowsBetween.ends σ).2]
    simp only [G, sliceAt, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
    refine congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst]) ?_)
    rw [lift_snd]
    exact (Category.assoc _ _ _).trans (hστ.trans (comp_const _ _))
  let σk : (∂Δ[n + 1] : SSet.{u}) ⟶ Yk :=
    pullback.lift (source.mk x (σ ≫ pullback.fst _ _) hσop)
      (σ ≫ arrowsBetween.proj f g ≫ fst A Y.op)
      (by rw [← hσg]; exact pullback.lift_snd _ _ _)
  have hπ : leftFibrations pk :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback _ _) (leftFibrations_twistedDiagonal X)
  let w : Yk _⦋0⦌ := σk.app _ (boundaryVertex n 0)
  have hwfst : (pullback.fst _ _ : source x ⟶ _).app _ ((pullback.fst pk G).app _ w) = e.edge := by
    refine Eq.trans ?_ ((congrArg _ hσ₀).trans he₁.symm)
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    refine ConcreteCategory.congr_hom (NatTrans.congr_app ?_ _) _
    rw [pullback.lift_fst_assoc, source.mk_fst]
  let idv : (Δ[0] : SSet.{u}) ⟶ source x := source.mk x (SSet.const (idArrow x))
    ((const_comp _ _).trans (congrArg SSet.const (toOp_idArrow x)))
  let s : (source x) _⦋0⦌ := SSet.yonedaEquiv idv
  have hs : IsStronglyInitial s := isStronglyInitial_source (by
    rw [← SSet.yonedaEquiv_comp, source.mk_fst, yonedaEquiv_const])
  have hv : IsStronglyInitial w := by
    obtain ⟨fe, hfe⟩ := exists_edge_out_of_idArrow s ((pullback.fst pk G).app _ w) (by
      rw [← SSet.yonedaEquiv_comp, source.mk_fst, yonedaEquiv_const])
    have hsnd : (pullback.snd pk G).app _ w = (arrowsBetween.proj f g ≫ fst A Y.op).app _ η := by
      rw [← hσ₀, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _) _) _
    obtain ⟨e', he', hu⟩ : ∃ e' : Edge (pk.app _ s) (G.app _ ((pullback.snd pk G).app _ w)),
        e'.edge = e.edge ∧ IsUniversalArrow G e' := by
      have hsx : pk.app _ s = x := by
        rw [← SSet.yonedaEquiv_comp, source.mk_target, const_comp, yonedaEquiv_const]
        exact TwistedArrow.target_idArrow' x
      rw [hsnd, hsx]
      exact ⟨e, rfl, he⟩
    exact isStronglyInitial_pullback_of_edge hπ hs w fe e' (by rw [he', hfe, hwfst]) hu
  obtain ⟨τk, hτk⟩ := hv n σk rfl
  let toE : Yk ⟶ arrowsBetween f g :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
      (lift (pullback.snd _ _) (SSet.const (opObjEquiv.symm y))) (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, twistedDiagonal_fst, lift_fst, lift_snd_assoc]
          rw [source.fst_toOp, comp_const, const_comp, hx]
        · simp only [Category.assoc, twistedDiagonal_snd, lift_snd]
          rw [show pullback.fst X.twistedDiagonal _ ≫ toSelf X = pk by
              rw [← twistedDiagonal_snd, pullback.condition_assoc, lift_snd, Category.comp_id],
            pullback.condition]
          simp only [G, sliceAt, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
          rfl)
  have hσE : σk ≫ toE = σ := by
    refine pullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, source.mk_fst]
    · simp only [σk, toE, Category.assoc, pullback.lift_snd, lift_fst]

    · simp only [σk, toE, Category.assoc, pullback.lift_snd_assoc, lift_snd, comp_const]
      exact ((Category.assoc _ _ _).trans hστ).trans (comp_const _ _) |>.symm
  refine ⟨τk ≫ toE, by rw [reassoc_of% hτk, hσE], ?_⟩
  rw [Category.assoc, pullback.lift_snd_assoc, lift_snd, comp_const]

omit [Quasicategory A] in
/-- The projection of the arrows is a left fibration. -/
theorem leftFibrations_arrowsBetween : leftFibrations (arrowsBetween.proj f g) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    (IsPullback.of_hasPullback _ _) (leftFibrations_twistedDiagonal X)

/-- The vertex of the arrows of an edge. -/
def arrowsBetween.mkVertex (y : Y _⦋0⦌) (a : A _⦋0⦌)
    (e : Edge (f.app _ y) ((sliceAt g y).app _ a)) : Δ[0] ⟶ arrowsBetween f g :=
  pullback.lift (SSet.const (ofEdge e)) (lift (SSet.const a) (SSet.const (opObjEquiv.symm y))) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, twistedDiagonal_fst, const_comp, toOp_ofEdge, Category.assoc, lift_fst,
        lift_snd_assoc, const_comp]
      rfl
    · rw [Category.assoc, twistedDiagonal_snd, const_comp, toSelf_ofEdge, Category.assoc, lift_snd]
      exact (const_comp a (sliceAt g y)).symm.trans (by
        rw [sliceAt, ← Category.assoc, comp_lift, Category.comp_id, comp_const]))

/-- **Universal arrows make up a functor.** -/
theorem exists_arrowFamily
    (h : ∀ y, ∃ (a : A _⦋0⦌) (e : Edge (f.app _ y) ((sliceAt g y).app _ a)),
      IsUniversalArrow (sliceAt g y) e) :
    ∃ (V : Y ⟶ A) (φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X),
      IsArrowFamily f g V φ ∧ IsUniversalFamily f g V φ := by
  choose a e he using h
  let η : Y.op _⦋0⦌ → (arrowsBetween f g) _⦋0⦌ := fun k =>
    SSet.yonedaEquiv (arrowsBetween.mkVertex (opObjEquiv k) (a _) (e _))
  have hη₁ : ∀ k, (arrowsBetween.proj f g).app _ (η k) = (a (opObjEquiv k), k) := fun k => by
    rw [← SSet.yonedaEquiv_comp, arrowsBetween.mkVertex, pullback.lift_snd]
    exact Prod.ext (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _)
  have hη₂ : ∀ k, (pullback.fst _ _ : arrowsBetween f g ⟶ _).app _ (η k) =
      (e (opObjEquiv k)).edge := fun k => by
    rw [← SSet.yonedaEquiv_comp, arrowsBetween.mkVertex, pullback.lift_fst, yonedaEquiv_const]
    rfl
  have hη₃ : ∀ k, (arrowsBetween.proj f g ≫ fst A Y.op).app _ (η k) = a (opObjEquiv k) :=
    fun k => congrArg Prod.fst (hη₁ k)
  obtain ⟨U, F, hF, hFη⟩ := exists_representingPair (q := arrowsBetween.proj f g)
    leftFibrations_arrowsBetween η (fun k => congrArg Prod.snd (hη₁ k)) fun k => by
      obtain ⟨e', he₁, he₂⟩ : ∃ e' : Edge (f.app _ (opObjEquiv k))
          ((sliceAt g (opObjEquiv k)).app _ ((arrowsBetween.proj f g ≫ fst A Y.op).app _ (η k))),
          e'.edge = (e (opObjEquiv k)).edge ∧ IsUniversalArrow (sliceAt g (opObjEquiv k)) e' := by
        rw [hη₃]
        exact ⟨_, rfl, he _⟩
      exact isFibrewiseInitialOver_arrowsBetween (η k) (opObjEquiv k)
        (congrArg Prod.snd (hη₁ k)) e' (he₁.trans (hη₂ k).symm) he₂
  let U' : Y.op.op ⟶ A := U
  have hF' : F ≫ arrowsBetween.proj f g = lift (toOp Y.op ≫ U') (toSelf Y.op) := hF
  let V : Y ⟶ A := toOpOp Y ≫ U'
  let φ := (flipIso Y).inv ≫ F ≫ pullback.fst _ _
  have hFop : (F ≫ pullback.fst _ _) ≫ toOp X = toSelf Y.op ≫ opFunctor.map f := by
    rw [Category.assoc, (arrowsBetween.ends F).1, reassoc_of% hF, lift_snd_assoc]
  have hFself : (F ≫ pullback.fst _ _) ≫ toSelf X =
      lift (toOp Y.op ≫ U') (toSelf Y.op) ≫ g := by
    rw [Category.assoc, (arrowsBetween.ends F).2, reassoc_of% hF']
  refine ⟨V, φ, ⟨?_, ?_⟩, fun y e' he' => ?_⟩
  · simp only [φ, Category.assoc] at hFop ⊢
    rw [hFop, ← Category.assoc, flipIso_inv_toSelf]
  · simp only [φ, V, Category.assoc] at hFself ⊢
    rw [hFself, ← Category.assoc, comp_lift, flipIso_inv_toSelf, ← Category.assoc (flipIso Y).inv,
      flipIso_inv_toOp, Category.assoc]
  · have h₁ : (flipIso Y).inv.app _ (idArrow y) = pointInterval (opObjEquiv.symm y) := by
      refine (congrArg ((flipIso Y).inv.app (op ⦋0⦌))
        (flipIso_hom_idArrow (opObjEquiv.symm y)).symm).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (flipIso Y).hom_inv_id _) _
    have hval : φ.app _ (idArrow y) = (e y).edge := by
      refine (congrArg (fun z => (pullback.fst _ _ : arrowsBetween f g ⟶ _).app _ (F.app _ z))
        h₁).trans ?_
      exact (congrArg _ (hFη _)).trans (hη₂ _)
    have hV : V.app _ y = a y := by
      have h := congrArg Prod.fst ((ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌))
        (pointInterval (opObjEquiv.symm y))).symm.trans ((congrArg
          ((arrowsBetween.proj f g).app _) (hFη _)).trans (hη₁ _)))
      refine Eq.trans ?_ h
      refine congrArg (U.app (op ⦋0⦌)) ?_
      refine Eq.trans ?_ (congrArg ((toOp Y.op).app (op ⦋0⦌))
        (?_ : (flipIso Y).inv.app _ (idArrow y) = _))
      · refine Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app (flipIso_inv_toOp Y) _) (idArrow y)).symm
        exact congrArg ((toOpOp Y).app _) (TwistedArrow.target_idArrow' y).symm
      · exact h₁
    exact (he y).of_edge_eq hV (he'.trans hval)

/-- The map to the arrows of a family, on the opposite. -/
def IsArrowFamily.toArrows {V : Y ⟶ A} {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X}
    (h : IsArrowFamily f g V φ) : edgewiseSubdivision.obj Y.op ⟶ arrowsBetween f g :=
  pullback.lift ((flipIso Y).hom ≫ φ)
    (lift (toOp Y.op ≫ opFunctorCompOpFunctorIso.hom.app Y ≫ V) (toSelf Y.op)) (by
    have e₁ : (flipIso Y).hom ≫ toOp Y = toSelf Y.op := by
      rw [← flipIso_inv_toSelf, Iso.hom_inv_id_assoc]
    have e₂ : (flipIso Y).hom ≫ toSelf Y =
        toOp Y.op ≫ opFunctorCompOpFunctorIso.hom.app Y := by
      rw [← cancel_epi (flipIso Y).inv, Iso.inv_hom_id_assoc, ← Category.assoc, flipIso_inv_toOp,
        Category.assoc, toOpOp]
      exact ((congrArg (toSelf Y ≫ ·) (Iso.inv_hom_id_app _ _)).trans (Category.comp_id _)).symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, twistedDiagonal_fst, lift_fst, lift_snd_assoc, h.1]
      rw [reassoc_of% e₁]
    · simp only [Category.assoc, twistedDiagonal_snd, lift_snd, h.2]
      rw [← Category.assoc, comp_lift, reassoc_of% e₂, e₁])

omit [Quasicategory A] [Quasicategory X] in
/-- The arrows of a family lie over its ends. -/
theorem IsArrowFamily.toArrows_proj {V : Y ⟶ A}
    {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X} (h : IsArrowFamily f g V φ) :
    h.toArrows ≫ arrowsBetween.proj f g =
      lift (toOp Y.op ≫ opFunctorCompOpFunctorIso.hom.app Y ≫ V) (toSelf Y.op) :=
  pullback.lift_snd _ _ _

omit [Quasicategory A] [Quasicategory X] in
/-- The value at a point of the arrows of a family. -/
theorem IsArrowFamily.fst_toArrows_app {V : Y ⟶ A}
    {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X} (h : IsArrowFamily f g V φ)
    (y : Y _⦋0⦌) :
    (pullback.fst _ _ : arrowsBetween f g ⟶ _).app _
        (h.toArrows.app _ (pointInterval (opObjEquiv.symm y))) = φ.app _ (idArrow y) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    h.toArrows ≫ pullback.fst _ _ = _) _) _).trans ?_
  exact congrArg (φ.app (op ⦋0⦌)) (flipIso_hom_idArrow (opObjEquiv.symm y))

omit [Quasicategory A] [Quasicategory X] in
/-- The edge of a family at a vertex. -/
theorem IsArrowFamily.exists_edge {V : Y ⟶ A}
    {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X} (h : IsArrowFamily f g V φ)
    (y : Y _⦋0⦌) :
    ∃ e : Edge (f.app _ y) ((sliceAt g y).app _ (V.app _ y)), e.edge = φ.app _ (idArrow y) := by
  have h₁ : opObjEquiv ((toOp X).app _ (φ.app _ (idArrow y))) = f.app _ y :=
    (congrArg opObjEquiv ((ConcreteCategory.congr_hom (NatTrans.congr_app h.1 _) (idArrow y)).trans
      (congrArg ((opFunctor.map f).app _) (toOp_idArrow y))))
  have h₂ : (toSelf X).app _ (φ.app _ (idArrow y)) = (sliceAt g y).app _ (V.app _ y) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h.2 _) (idArrow y)).trans
      (congrArg (g.app (op ⦋0⦌)) ?_)
    exact Prod.ext (congrArg (V.app _) (target_idArrow' y)) ((toOp_idArrow y).trans
      (const_app_vertex _ _).symm)
  exact ⟨Edge.mk (edge (φ.app _ (idArrow y))).edge ((edge _).src_eq.trans h₁)
    ((edge _).tgt_eq.trans h₂), rfl⟩

/-- **Comparison of families.**  A universal family maps to every family: there is a
transformation of the functors, and the second arrow at a vertex is the composite of the first
with the image of the component. -/
theorem IsArrowFamily.exists_transformation {V₀ V₁ : Y ⟶ A}
    {φ₀ φ₁ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X}
    (h₀ : IsArrowFamily f g V₀ φ₀) (hu : IsUniversalFamily f g V₀ φ₀)
    (h₁ : IsArrowFamily f g V₁ φ₁) :
    ∃ θ : Y ⊗ Δ[1] ⟶ A, ι₀ ≫ θ = V₀ ∧ ι₁ ≫ θ = V₁ ∧
      ∀ (y : Y _⦋0⦌) (r : Edge (V₀.app _ y) (V₁.app _ y))
        (e₀ : Edge (f.app _ y) ((sliceAt g y).app _ (V₀.app _ y)))
        (e₁ : Edge (f.app _ y) ((sliceAt g y).app _ (V₁.app _ y))),
        r.edge = SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ θ) →
        e₀.edge = φ₀.app _ (idArrow y) → e₁.edge = φ₁.app _ (idArrow y) →
        Nonempty (Edge.CompStruct e₀ (r.map (sliceAt g y)) e₁) := by
  let K := Y.op
  let c : K.op ⟶ Y := opFunctorCompOpFunctorIso.hom.app Y
  let Z₀ : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let u₀ : (reindexing SimplexCategory.rev).obj K ⟶ A := c ≫ V₀
  let u₁ : (reindexing SimplexCategory.rev).obj K ⟶ A := c ≫ V₁
  obtain ⟨U₀, hU₁, hU₀⟩ := SSet.exists_boundaryOne u₀ u₁
  obtain ⟨F₀, hF₁, hF₀⟩ := SSet.exists_boundaryOne h₀.toArrows h₁.toArrows
  have hF : F₀ ≫ arrowsBetween.proj f g = intervalEnds U₀ (𝟙 K) := by
    refine SSet.boundaryOne_hom_ext ?_ ?_
    · rw [reassoc_of% hF₁, toArrows_proj, intervalEnds, comp_lift, comp_lift,
        whisker_exchange_assoc, hU₁, whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
      rfl
    · rw [reassoc_of% hF₀, toArrows_proj, intervalEnds, comp_lift, comp_lift,
        whisker_exchange_assoc, hU₀, whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
      rfl
  have hmem : ∀ z : (Δ[1] : SSet.{u}) _⦋0⦌, z ∈ Z₀.obj (op ⦋0⦌) := fun z => by
    change z ∈ (∂Δ[1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 1 Nat.one_pos]
    exact Set.mem_univ _
  obtain ⟨s, hs⟩ := intervalFamilies.exists_section_of_vertices (q := arrowsBetween.proj f g)
    leftFibrations_arrowsBetween hF hmem fun k m z hz => by
      obtain ⟨e, he⟩ := h₀.exists_edge (opObjEquiv k)
      have hz₀ : (⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z, hmem _⟩ :
          (Z₀ : SSet.{u}) _⦋0⦌) = (boundary.ι.{u} (1 : Fin 2)).app _
            (stdSimplex.obj₀Equiv.symm 0) := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
        obtain ⟨l, hl⟩ : ∃ l, stdSimplex.asOrderHom z l = 0 := by
          by_contra hl
          exact hz ((mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨l, h⟩ => hl ⟨l, h⟩⟩)
        refine Eq.trans (le_antisymm ?_ (Fin.zero_le _)) (?_ : (0 : Fin 2) = _)
        · exact ((stdSimplex.asOrderHom z).monotone (Fin.zero_le l)).trans hl.le
        · fin_cases j
          rfl
      have hval : F₀.app _ (pointInterval k, ⟨(Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z, hmem _⟩) =
          h₀.toArrows.app _ (pointInterval k) := by
        rw [hz₀]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hF₁ (op ⦋0⦌))
          ((pointInterval k, stdSimplex.obj₀Equiv.symm 0) :
            (edgewiseSubdivision.obj K ⊗ Δ[0] : SSet.{u}) _⦋0⦌)
      rw [hval]
      have hp := ConcreteCategory.congr_hom (NatTrans.congr_app h₀.toArrows_proj _) (pointInterval k)
      have hy : (arrowsBetween.proj f g ≫ snd A Y.op).app _
          (h₀.toArrows.app _ (pointInterval k)) = opObjEquiv.symm (opObjEquiv k) := by
        refine (congrArg Prod.snd hp).trans ?_
        exact target_idArrow' k
      have ha : (arrowsBetween.proj f g ≫ fst A Y.op).app _
          (h₀.toArrows.app _ (pointInterval k)) = V₀.app _ (opObjEquiv k) := by
        refine (congrArg Prod.fst hp).trans ?_
        exact congrArg (V₀.app _) (congrArg (c.app _) (toOp_idArrow k))
      obtain ⟨e', he'⟩ : ∃ e' : Edge (f.app _ (opObjEquiv k)) ((sliceAt g (opObjEquiv k)).app _
          ((arrowsBetween.proj f g ≫ fst A Y.op).app _ (h₀.toArrows.app _ (pointInterval k)))),
          e'.edge = e.edge := by
        rw [ha]
        exact ⟨e, rfl⟩
      exact isFibrewiseInitialOver_arrowsBetween _ (opObjEquiv k) hy e'
        ((he'.trans he).trans (h₀.fst_toArrows_app (opObjEquiv k)).symm)
        ((hu _ e he).of_edge_eq ha he')
  let θK := intervalFamilies.lowPart s
  let Fθ := intervalFamilies.intervalPart s
  have hlow := intervalFamilies.lowPart_restrict s
  rw [hs, CategoryTheory.Functor.map_id, id_whiskerRight] at hlow
  have hint := intervalFamilies.intervalPart_restrict s
  rw [hs, CategoryTheory.Functor.map_id, id_whiskerRight] at hint
  have hcomp := intervalFamilies.intervalPart_comp s
  rw [hs] at hcomp
  obtain ⟨he₀, he₁⟩ := ends_of_boundaryOne (hlow.trans (Category.id_comp _)) hU₁ hU₀
  obtain ⟨hf₀, hf₁⟩ := ends_of_boundaryOne (hint.trans (Category.id_comp _)) hF₁ hF₀
  let t : Y ⟶ (reindexing SimplexCategory.rev).obj K := toOpOp Y
  let θ : Y ⊗ Δ[1] ⟶ A := t ▷ _ ≫ θK
  have hc : toOpOp Y ≫ c = 𝟙 Y := Iso.inv_hom_id_app _ _
  refine ⟨θ, ?_, ?_, fun y r e₀ e₁ hr h₀' h₁' => ?_⟩
  · rw [ι₀_comp_assoc, he₀]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (Category.id_comp _))
  · rw [ι₁_comp_assoc, he₁]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (Category.id_comp _))
  · let pt : (edgewiseSubdivision.obj K) _⦋0⦌ := pointInterval (opObjEquiv.symm y)
    let H : Δ[1] ⟶ edgewiseSubdivision.obj X :=
      lift (SSet.const pt) (𝟙 Δ[1]) ≫ Fθ ≫ pullback.fst _ _
    have hend : ∀ (j : Fin 2) (l : edgewiseSubdivision.obj K ⟶ arrowsBetween f g),
        (SSet.stdSimplex.δ j : Δ[0] ⟶ Δ[1]) ≫ lift (SSet.const pt) (𝟙 Δ[1]) ≫ Fθ =
          SSet.const pt ≫ l →
        (edgewiseSubdivision.obj X).δ j (SSet.yonedaEquiv H) =
          (pullback.fst _ _ : arrowsBetween f g ⟶ _).app _ (l.app _ pt) := fun j l hl => by
      have := congrArg SSet.yonedaEquiv (congrArg (· ≫ pullback.fst _ _) hl)
      simp only [Category.assoc, const_comp, yonedaEquiv_const] at this
      rw [← this]
      exact (SSet.stdSimplex.yonedaEquiv_δ_comp H j).symm
    have hpt : ∀ (i : Fin 2), (SSet.stdSimplex.δ i.rev : Δ[0] ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := fun i => by
      fin_cases i <;> exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => by
        fin_cases j; rfl)
    have hz := (hend 1 h₀.toArrows (by
      rw [← hf₀, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ Fθ) ?_
      rw [comp_lift, Category.comp_id, comp_const, const_comp]
      exact congrArg (lift _) (hpt 0))).trans (h₀.fst_toArrows_app y)
    have hz' := (hend 0 h₁.toArrows (by
      rw [← hf₁, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ Fθ) ?_
      rw [comp_lift, Category.comp_id, comp_const, const_comp]
      exact congrArg (lift _) (hpt 1))).trans (h₁.fst_toArrows_app y)
    have hop : H ≫ toOp X = SSet.const (opObjEquiv.symm (f.app _ y)) := by
      simp only [H, Category.assoc]
      rw [(arrowsBetween.ends Fθ).1, reassoc_of% hcomp, intervalEnds, lift_snd_assoc]
      simp only [Category.assoc, Category.comp_id]
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toSelf Y.op ≫ opFunctor.map f)
        (lift_fst _ _)).trans (const_comp _ _))).trans (congrArg SSet.const ?_)
      exact congrArg ((opFunctor.map f).app (op ⦋0⦌)) (target_idArrow' (opObjEquiv.symm y))
    have hself : H ≫ toSelf X = lift (SSet.const y) (𝟙 Δ[1]) ≫ θ ≫ sliceAt g y := by
      simp only [H, Category.assoc]
      rw [(arrowsBetween.ends Fθ).2, reassoc_of% hcomp]
      simp only [sliceAt, intervalEnds, θ, ← Category.assoc, comp_lift]
      refine congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp only [lift_fst, Category.comp_id, lift_whiskerRight, const_comp]
        congr 2
        exact congrArg SSet.const (toOp_idArrow (opObjEquiv.symm y))
      · simp only [lift_snd, Category.comp_id, comp_const, lift_fst, const_comp]
        exact congrArg SSet.const (target_idArrow' (opObjEquiv.symm y))
    have hre : (r.map (sliceAt g y)).edge =
        (toSelf X).app _ (SSet.yonedaEquiv H) := by
      rw [← SSet.yonedaEquiv_comp, hself, ← Category.assoc, SSet.yonedaEquiv_comp, ← hr]
      rfl
    have hp : (Edge.id (f.app _ y)).edge =
        opObjEquiv ((toOp X).app _ (SSet.yonedaEquiv H)) := by
      rw [← SSet.yonedaEquiv_comp, hop, opObjEquiv_yonedaEquiv_const, Edge.id_edge]
      exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op (f.app _ y))
        (Subsingleton.elim _ _)
    rw [TwoCells.nonempty_compStruct_iff, homMk_eq_of_edge (SSet.yonedaEquiv H) e₀ e₁ (Edge.id _)
      (r.map (sliceAt g y)) (hz.trans h₀'.symm) (hz'.trans h₁'.symm) hp.symm hre.symm]
    exact ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X)
      (f.app _ y))).trans (Category.id_comp _)).symm

end InfinityCat
