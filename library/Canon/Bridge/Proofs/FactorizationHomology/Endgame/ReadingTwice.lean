/-
Attaching twice along a collar, read: the associator up to twists.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripMultiplication
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachTwist
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingLaws

/-!
# Attaching twice along a collar, read

Let a multiplication of planes be the tensor product at two strips moved to two round discs.
Then, on the tame planes of the surface, acting twice along the collar is the associator of the
action followed by automorphisms of the two labels, for the path of the isotopy of associativity.

## Main definitions

* `FactorizationHomology.Bridge.readingBeside`: tame planes beside the disc.
* `FactorizationHomology.Bridge.readingTwice`: the two planes beside the two discs.

## Main results

* `FactorizationHomology.Bridge.exists_readingTensorAt_inv`: the associator up to twists.
-/

universe w uS

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve PrTensor
  PrTensor.PrOp.Fam
open scoped MonoidalRightAction
open Canon (DiscConfiguration swapFirst)

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op Mfld2Op DiskFunctor DiskFunctor.Elements

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] (hS : SendsAttachmentsTo 𝔽 c A M)
  (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
  {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η₁ : K.one ≅ planeIn hS)
  (η₂ : K.mult 2 ≅ labelsIn hS) (hc : Surface.IsProperAtEnd c)

/-- Tame planes beside the disc, which attaching carries to the attached planes. -/
def readingBeside (join : ∀ r, C(TamePlanes S r, TamePlanes S (r + 1)))
    (hjoin : join = TamePlanes.attach c hc) :
    (readingElements hS h𝔽 η₁ hc).Beside (smoothModel S K.mem) join where
  beside := besideDisc S
  beside_fst y := besideDisc_fst y
  beside_snd y := besideDisc_snd y
  beside_attach y := by
    subst hjoin
    exact besideDisc_attach c hc y

/-- The comparison of the round halves with the half-planes. -/
abbrev halfPath : Path (configHom.{w + 1} (DiscConfiguration.pair 0))
    mulMap.toHom :=
  pairBack.symm

variable {O : PlaneMultiplication K} (hO : ∀ x : Fin 2 → A.carrier,
  O.mul x = Elements.move (K.ofNatIso (readingMul hS η₁ η₂) x) pairBack) (y₀ : TamePlanes S 0)

include hO in
/-- The tensor product at two strips is the multiplication moved to them. -/
theorem move_mulTo_halfPath (a b : A.carrier) :
    Elements.move (O.mulTo (PlaneCoordinates.pairObj a b) (a := a ⊗ b) rfl)
        (halfPath.cast (O.mulTo_base _ _) rfl) =
      K.ofNatIso (readingMul hS η₁ η₂) (PlaneCoordinates.pairObj a b) := by
  refine (move_ext ((O.mulTo_rfl _).trans (hO _)) _ halfPath fun t => rfl).trans ?_
  exact (move_trans _ _ _).trans ((move_congr _ ⟨(Path.Homotopy.reflTransSymm _).symm⟩).trans
    (move_refl _))

/-- Two planes beside two discs, the first attached before the second. -/
def readingTwice :
    TwiceData O (readingBeside hS h𝔽 η₁ hc (TamePlanes.attach c hc) rfl) y₀
      (readingTwoElements hS h𝔽 η₁ η₂ hc
        ((O.surfaceValue (surfaceEquiv hS) (smoothModel S K.mem)).obj y₀ Fin.elim0)) where
  twice := twiceDiscs S
  twice_fst := twiceDiscs_fst y₀
  twice_two := twiceDiscs_forgetFirstHom S
  twice_left := twiceDiscs_attachLeftHom y₀ c hc
  mulBase₂ := mulMap.toHom
  mulPath := halfPath
  mul_snd a b := (mul_comp_snd hS h𝔽 η₁ η₂ hc _ a b).trans
    (congrArg (_ ≫ ·) (move_mulTo_halfPath hS η₁ η₂ hO a b).symm)
  halves := (pathPostcomp (fullPart IsFamily.{w}).continuous_comp halfPath (besideDisc S 0 y₀) rfl
    rfl).cast rfl (twiceDiscs_attachMulHom y₀)
  halves_fst t := by
    refine (Category.assoc (halfPath t) (besideDisc S 0 y₀) _).trans
      ((congrArg (halfPath t ≫ ·) (besideDisc_fst y₀)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ y₀.planes.toHom) ?_)
    exact hom_ext_planeProj fun i => i.elim0
  halves_snd t := by
    refine (Category.assoc (halfPath t) (besideDisc S 0 y₀) _).trans
      ((congrArg (halfPath t ≫ ·) ((besideDisc_snd y₀).trans planeProj_zero)).trans ?_)
    exact Category.comp_id _

/-- The halves, attached, and then the isotopy are the tame path of associativity. -/
theorem homotopic_tameAssocPath :
    ((pathPostcomp (fullPart IsFamily.{w}).continuous_comp
        (readingTwice hS h𝔽 η₁ η₂ hc hO y₀).halves (attachHom c hc)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (besideDisc_attach c hc y₀)))
        (Category.assoc _ _ _)).trans
      (pathPrecomp (fullPart IsFamily.{w}).continuous_comp (twiceDiscs S) (attachAssocPath c hc)
        rfl ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ attachHom c hc) (twiceDiscs_attachLeftHom y₀ c hc)).trans
            ((Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·)
              (configHom_relabel (swapFirst 0)).symm (besideDisc_attach c hc _)).trans
                ((smoothModel S K.mem).map_pre _ _).symm)))))).Homotopic
      ((tameAssocPath y₀ c hc).map ((smoothModel S K.mem).map 2).continuous) := by
  refine ⟨(Path.Homotopy.refl _).cast ?_ rfl⟩
  ext t : 2
  change ((smoothModel S K.mem).map 2)
    (((tamePairPath y₀ c hc).trans (tameAssocPlanes y₀ c hc)) t) = _
  refine (congrArg _ (Path.trans_apply _ _ _)).trans (Eq.trans ?_ (Path.trans_apply _ _ _).symm)
  split_ifs with h
  · refine ((TamePlanes.attach c hc 0 y₀).planes.toHom_precomp _).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·)
      (congrArg (fun u => (pairFamily u).toHom) (unitInterval.symm_symm _))
      (besideDisc_attach c hc y₀))
  · exact (twiceDiscs_attachAssocPath y₀ c hc _).symm

variable {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map (DiscSystem.smooth S) (DiscSystem.disc o)} {J : Canon.DiscJoining o o}

include hO in
/-- Along the collar, acting twice on the tame planes is the associator up to twists. -/
theorem exists_readingTensorAt_inv (L : DiscSystem.JoinLift φ J)
    (hL : L.join = TamePlanes.attach c hc) :
    ∃ γ : Path ((DiscSystem.smooth S).pre (DiscConfiguration.pair 0) (L.join 0 y₀))
        ((DiscSystem.smooth S).pre (DiscConfiguration.relabel (swapFirst 0))
          (L.join 1 (L.join 0 y₀))),
      (∀ t, γ t = tameAssocPath y₀ c hc t) ∧
      ∃ (Q : ∀ a : A.carrier,
          (O.surfaceValue (surfaceEquiv hS) (smoothModel S K.mem)).obj y₀ Fin.elim0 ⊙ᵣ a ⟶
            (O.surfaceValue (surfaceEquiv hS) (smoothModel S K.mem)).obj y₀ Fin.elim0 ⊙ᵣ a)
        (R : 𝟭 A.carrier ≅ 𝟭 A.carrier), ∀ a b,
        ((DiscElements.Beside.liftedIso O
            (readingBeside hS h𝔽 η₁ hc L.join hL)).tensorAt y₀ γ a b).inv =
          (αᵣ _ a b).hom ≫ Q a ⊵ᵣ b ≫ _ ⊴ᵣ R.hom.app b := by
  obtain ⟨join, h₁, h₂, h₃, h₄⟩ := L
  revert hL
  change ∀ hL : join = TamePlanes.attach c hc, _
  rintro rfl
  let L : DiscSystem.JoinLift φ J := ⟨TamePlanes.attach c hc, h₁, h₂, h₃, h₄⟩
  refine ⟨tameAssocPath y₀ c hc, fun _ => rfl, ?_⟩
  have := isEquivalence_one hS η₁
  let W : TwiceData O (readingBeside hS h𝔽 η₁ hc L.join rfl) y₀
      (readingTwoElements hS h𝔽 η₁ η₂ hc
        ((O.surfaceValue (surfaceEquiv hS) (smoothModel S K.mem)).obj y₀ Fin.elim0)) :=
    readingTwice hS h𝔽 η₁ η₂ hc hO y₀
  have h := W.exists_tensorAt_inv (fun a b => (αᵣ _ a b).hom) (attachAssocPath c hc)
    (fun a b => move_mul_comp_attach hS h𝔽 η₁ η₂ hc _ a b) (tameAssocPath y₀ c hc)
  obtain ⟨Q, R, h'⟩ := h (homotopic_tameAssocPath hS h𝔽 η₁ η₂ hc hO y₀)
  exact ⟨Q, R, h'⟩

end FactorizationHomology.Bridge

end
