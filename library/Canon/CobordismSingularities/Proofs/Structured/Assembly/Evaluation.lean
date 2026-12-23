import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.CobordismSingularities.Proofs.Assembly.Core
import Canon.CobordismSingularities.Proofs.Assembly.Squares
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ForgetFrames

/-!
# Functors as pairs with equivariant families of values

A symmetric monoidal functor is evaluated along an invariant pairing of a diagram with a free
space by giving, equivariantly in the space, the values at the images of the pairing.  This is
restriction along the map out of the orbits.  So a cocartesian square of orbits identifies the
functors with the pairs of their restriction and their equivariant family.

## Main results

* `CobordismSingularities.Structured.curry_pair_eq`: values along a pairing, through the orbits.
* `CobordismSingularities.Structured.isWeakEquivalence_lift_values`: functors are pairs.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow (PairOrbit.diagram PairOrbit.desc PairOrbit.map PairOrbit.toEquivariant
  equivariantPostcomp)
open CobordismLow.Local (Diagram IsTarget)

noncomputable section

namespace CobordismSingularities.Structured

section Values

variable {D : Type} [SmallCategory D] {G : SSet.{0}} [GrpObj G] {F F' F'' : D ⥤ SSet.{0}}
  {S : SSet.{0}} [∀ d, ModObj G (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
  [ModObj G S]

/-- **Values along a pairing are restriction along the orbits.**  When the pairing `p'` is the
pairing `p` followed by `t`, the equivariant family of values along `p'` of a transformation is
that of its restriction along `t` and along the map of the orbits given by `p`. -/
theorem curry_pair_eq (p : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hp : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ p d' = p d ≫ F'.map f)
    (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c) (s : S.obj c),
      (p d).app c (smulApp G (F.obj d) g x, smulApp G S g s) = (p d).app c (x, s))
    (p' : ∀ d, F.obj d ⊗ S ⟶ F''.obj d)
    (hp' : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ p' d' = p' d ≫ F''.map f)
    (t : F' ⟶ F'') (ht : ∀ d, p' d = p d ≫ t.app d) (C : D ⥤ SSet.{0})
    (heq : letI := coherentNat.modObj G F C
      ∀ (c : SimplexCategoryᵒᵖ) (w : (coherentNat F'' C).obj c) (g : G.obj c) (s : S.obj c),
        (coherentNat.pair p' hp' C).app c (w, smulApp G S g s) =
          smulApp G (coherentNat F C) g ((coherentNat.pair p' hp' C).app c (w, s))) :
    letI := coherentNat.modObj G F C
    equivariantHom.curry G (coherentNat.pair p' hp' C) heq =
      coherentNat.precomp t C ≫ coherentNat.precomp (PairOrbit.desc p hp hinv) C ≫
        PairOrbit.toEquivariant G F S C := by
  obtain rfl : p' = fun d => p d ≫ t.app d := funext ht
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun Z => Subtype.ext ?_)
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext s
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  refine NatTrans.ext (funext fun e => ?_)
  ext x
  rfl

end Values

section Pairs

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
  {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {G : SSet.{0}} [GrpObj G] {S : SSet.{0}}
  [ModObj G S] [IsModHom G (𝟙 S)] {P Q : Diagram N} [∀ d, ModObj G (P.obj d)]
  [∀ d, ModObj G (Q.obj d)] [∀ (d d' : CobordismLow.Local.Index N) (f : d ⟶ d'),
    IsModHom G (P.map f)]
  [∀ (d d' : CobordismLow.Local.Index N) (f : d ⟶ d'), IsModHom G (Q.map f)]
  {p : ∀ d, P.obj d ⊗ S ⟶ (Functor.uncurry.obj B).obj d}
  {hp : ∀ d d' (f : d ⟶ d'), P.map f ▷ S ≫ p d' = p d ≫ (Functor.uncurry.obj B).map f}
  {hpi : ∀ d c (g : G.obj c) (x : (P.obj d).obj c) (s : S.obj c),
    (p d).app c (smulApp G (P.obj d) g x, smulApp G S g s) = (p d).app c (x, s)}
  {q : ∀ d, Q.obj d ⊗ S ⟶ (Functor.uncurry.obj A).obj d}
  {hq : ∀ d d' (f : d ⟶ d'), Q.map f ▷ S ≫ q d' = q d ≫ (Functor.uncurry.obj A).map f}
  {hqi : ∀ d c (g : G.obj c) (x : (Q.obj d).obj c) (s : S.obj c),
    (q d).app c (smulApp G (Q.obj d) g x, smulApp G S g s) = (q d).app c (x, s)}

/-- The square of the maps out of the orbits commutes. -/
theorem desc_comp (ι : B ⟶ A) (u : P ⟶ Q) [∀ d, IsModHom G (u.app d)]
    (h : ∀ d, p d ≫ (Functor.uncurry.map ι).app d = u.app d ▷ S ≫ q d) :
    PairOrbit.desc p hp hpi ≫ Functor.uncurry.map ι =
      PairOrbit.map (G := G) u (𝟙 S) ≫ PairOrbit.desc q hq hqi := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext z
  induction z using Quot.ind with
  | _ z => exact ConcreteCategory.congr_hom (NatTrans.congr_app (h d) c) z

/-- **Functors are pairs.**  If the square of the orbits of two compatible pairings is cocartesian
for `C` and the action on the space is free, the functors out of `A` are, by restriction and by
their values along the second pairing, the homotopy pullback of the functors out of `B` and the
two spaces of equivariant maps. -/
theorem isWeakEquivalence_lift_values (hC : IsTarget C)
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (s : S.obj c),
      Function.Injective fun g : G.obj c => smulApp G S g s)
    (ι : B ⟶ A) (u : P ⟶ Q) [∀ d, IsModHom G (u.app d)]
    (hu : ∀ d, p d ≫ (Functor.uncurry.map ι).app d = u.app d ▷ S ≫ q d)
    (hsq : IsCocartesianFor C (PairOrbit.desc p hp hpi) (PairOrbit.map (G := G) u (𝟙 S))
      (Functor.uncurry.map ι) (PairOrbit.desc q hq hqi))
    {f : letI := coherentNat.modObj G P (Functor.uncurry.obj C)
      (symmMonoidalFun B C).core ⟶
        (equivariantHom G S (coherentNat P (Functor.uncurry.obj C))).toSSet}
    (hf : letI := coherentNat.modObj G P (Functor.uncurry.obj C)
      f = coreToCoherentNat B C ≫
        coherentNat.precomp (PairOrbit.desc p hp hpi) (Functor.uncurry.obj C) ≫
          PairOrbit.toEquivariant G P S (Functor.uncurry.obj C))
    {b : letI := coherentNat.modObj G Q (Functor.uncurry.obj C)
      (symmMonoidalFun A C).core ⟶
        (equivariantHom G S (coherentNat Q (Functor.uncurry.obj C))).toSSet}
    (hb : letI := coherentNat.modObj G Q (Functor.uncurry.obj C)
      b = coreToCoherentNat A C ≫
        coherentNat.precomp (PairOrbit.desc q hq hqi) (Functor.uncurry.obj C) ≫
          PairOrbit.toEquivariant G Q S (Functor.uncurry.obj C))
    (w : letI := coherentNat.modObj G P (Functor.uncurry.obj C)
      letI := coherentNat.modObj G Q (Functor.uncurry.obj C)
      haveI := CobordismLow.PairOrbit.isModHom_precomp (G := G) u (Functor.uncurry.obj C)
      coreRestrict ι C ≫ f =
        b ≫ equivariantPostcomp S (coherentNat.precomp u (Functor.uncurry.obj C))) :
    IsWeakEquivalence (hoPullback.lift w) := by
  let Z := Functor.uncurry.obj C
  let _ := coherentNat.modObj G P Z
  let _ := coherentNat.modObj G Q Z
  have := CobordismLow.PairOrbit.isModHom_precomp (G := G) u Z
  have hK : ∀ d, SSet.KanComplex (Z.obj d) := hC.kan
  have := Bridge.kanComplex_coherentNat P hK
  have := Bridge.kanComplex_coherentNat Q hK
  have := kanComplex_equivariantHom hfree (coherentNat P Z)
  have := kanComplex_equivariantHom hfree (coherentNat Q Z)
  have := Bridge.kanComplex_coherentNat (PairOrbit.diagram G P S) hK
  have := Bridge.kanComplex_coherentNat (PairOrbit.diagram G Q S) hK
  have : SSet.KanComplex (symmMonoidalFun B C).core := Bridge.kanComplex_coherentNat _ hK
  have wd := desc_comp (hp := hp) (hpi := hpi) (hq := hq) (hqi := hqi) ι u hu
  have w₁ : coreRestrict ι C ≫
        coreToCoherentNat B C ≫ coherentNat.precomp (PairOrbit.desc p hp hpi) Z =
      (coreToCoherentNat A C ≫ coherentNat.precomp (PairOrbit.desc q hq hqi) Z) ≫
        coherentNat.precomp (PairOrbit.map (G := G) u (𝟙 S)) Z := by
    rw [← Category.assoc, precomp_coreToCoherentNat, Category.assoc,
      coherentNat_precomp_comm wd Z, ← Category.assoc]
  have h₁ := isWeakEquivalence_coreSquare hK ι
    ((isCocartesianFor_iff_coherentNat hC wd).1 hsq) w₁
  have := CobordismLow.PairOrbit.isIso_toEquivariant (G := G) (F := P) (S := S) (C := Z)
  have := CobordismLow.PairOrbit.isIso_toEquivariant (G := G) (F := Q) (S := S) (C := Z)
  have hl : coherentNat.precomp (PairOrbit.map (G := G) u (𝟙 S)) Z ≫
        PairOrbit.toEquivariant G P S Z =
      PairOrbit.toEquivariant G Q S Z ≫ equivariantPostcomp S (coherentNat.precomp u Z) := by
    rw [CobordismLow.PairOrbit.precomp_map_toEquivariant]
    refine congrArg (_ ≫ ·) ?_
    ext n a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext s
    rfl
  have hX : (coreToCoherentNat B C ≫ coherentNat.precomp (PairOrbit.desc p hp hpi) Z) ≫
      PairOrbit.toEquivariant G P S Z = 𝟙 _ ≫ f := by
    rw [Category.id_comp, hf, Category.assoc]
  have w₂ : (coreRestrict ι C ≫ 𝟙 _) ≫ f =
      ((coreToCoherentNat A C ≫ coherentNat.precomp (PairOrbit.desc q hq hqi) Z) ≫
        PairOrbit.toEquivariant G Q S Z) ≫
          equivariantPostcomp S (coherentNat.precomp u Z) := by
    rw [Category.comp_id, w, hb]
    simp only [Category.assoc, Z]
  rw [hoPullback.lift_congr w (Category.comp_id (coreRestrict ι C)).symm
    (hb.trans (Category.assoc _ _ _).symm)]
  exact (isWeakEquivalence_hoPullback_lift_comp_iff (isWeakEquivalence_id _)
    (isWeakEquivalence_of_isIso (PairOrbit.toEquivariant G Q S Z))
    (isWeakEquivalence_of_isIso (PairOrbit.toEquivariant G P S Z)) hX hl w₁ w₂).2 h₁

end Pairs

end CobordismSingularities.Structured
