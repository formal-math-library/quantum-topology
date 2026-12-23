/-
Fillers of squares with one moving side, as arrows out of a fixed one.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers
import Canon.FusionFieldTheory.Proofs.RotationSphere.MiddleWitnesses
import Canon.FusionFieldTheory.Proofs.RotationSphere.MovingFibre

/-!
# Fillers with one moving side

In a bisimplicial space, Segal in rows, let squares with free boundary move over a parameter,
their two sides in the second direction staying put and pinned. They give arrows of pinned
squares out of the fixed side, with free end the moving side, and over one boundary this is the
weak homotopy equivalence from fillers to arrows between the two sides.

## Main results

* `FusionFieldTheory.RotationSphere.exists_pinnedFillers`: squares as pinned squares.
* `FusionFieldTheory.RotationSphere.exists_movingFillers`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.RotationSphere

open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (W.obj a))
  {K : SSet.{u}} [SSet.KanComplex K]
  {h : K ⟶ (W _⦋1⦌) _⦋0⦌ ⊗ (W _⦋1⦌) _⦋0⦌} {v : K ⟶ (W _⦋0⦌) _⦋1⦌ ⊗ (W _⦋0⦌) _⦋1⦌}
  (hK : IsHomotopyPullback h v (edgeVertices W) (columnVertices W))
  (g : (W _⦋1⦌) _⦋1⦌ ⟶ K) [Fibration g] (hgh : g ≫ h = squareRows W)
  (hgv : g ≫ v = squareColumns W (op ⦋1⦌))
  (a : ((pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌)
  (c : ((pinned W _⦋0⦌) _⦋1⦌ ⊗ (pinned W _⦋0⦌) _⦋1⦌) _⦋0⦌)

/-- `φ` sends a filler to the arrow of its pinned square with the pins `c`. -/
def IsFillerArrow {β : K _⦋0⦌} {b : ((pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (φ : pullback g (SSet.const β : Δ[0] ⟶ K) ⟶ mapSpace (pinned W _⦋1⦌) a b) : Prop :=
  ∀ z, ∃ (k : ((pinned W _⦋1⦌) _⦋1⦌) _⦋0⦌) (hs : edgeSource (pinned W _⦋1⦌) k = a)
    (ht : edgeTarget (pinned W _⦋1⦌) k = b),
    (((pinnedι W).app (op ⦋1⦌)).app (op ⦋1⦌)).app _ k = (pullback.fst g _).app _ z ∧
      (squareColumns (pinned W) (op ⦋1⦌)).app _ k = c ∧
        φ.app _ z = HigherCat.mapSpace.point (pinned W _⦋1⦌) k hs ht

include hgh hgv in
omit [SSet.KanComplex K] [Fibration g] in
/-- **Squares with constant pinned sides in the second direction** and given pins of the sides in
the first are pinned squares with these sides. -/
theorem exists_pinnedFillers {P : SSet.{u}} (E₀ : P ⟶ (W _⦋1⦌) _⦋1⦌)
    (τ : P ⟶ (pinned W _⦋1⦌) _⦋0⦌)
    (hc : (E₀ ≫ g) ≫ v = SSet.const ((((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c))
    (hp : lift (SSet.const a) τ ≫ (((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)) = (E₀ ≫ g) ≫ h)
    (hcorner : lift (SSet.const a) τ ≫ edgeVertices (pinned W) =
      SSet.const ((columnVertices (pinned W)).app _ c)) :
    ∃ ψ : P ⟶ (pinned W _⦋1⦌) _⦋1⦌,
      ψ ≫ ((pinnedι W).app (op ⦋1⦌)).app (op ⦋1⦌) = E₀ ∧
        ψ ≫ squareColumns (pinned W) (op ⦋1⦌) = SSet.const c ∧
          ψ ≫ squareRows (pinned W) = lift (SSet.const a) τ := by
  let ι₀ := ((pinnedι W).app (op ⦋0⦌)).app (op ⦋0⦌)
  have sS : IsPullback (((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)) (edgeVertices (pinned W)) (edgeVertices W)
      ((ι₀ ⊗ₘ ι₀) ⊗ₘ (ι₀ ⊗ₘ ι₀)) :=
    isPullback_tensorHom (isPullback_pinned_columns _) (isPullback_pinned_columns _)
  have sC := isPullback_pinned_columns (Y := W) (op ⦋1⦌)
  let ψP : P ⟶ (pinned W _⦋1⦌) _⦋1⦌ := sC.lift E₀ (SSet.const c) (by
    rw [← hgv, ← Category.assoc, hc, SSet.const_comp])
  have hψ₁ : ψP ≫ ((pinnedι W).app (op ⦋1⦌)).app (op ⦋1⦌) = E₀ := sC.lift_fst _ _ _
  have hψ₂ : ψP ≫ squareColumns (pinned W) (op ⦋1⦌) = SSet.const c := sC.lift_snd _ _ _
  refine ⟨ψP, hψ₁, hψ₂, sS.hom_ext ?_ ?_⟩
  · rw [Category.assoc, ← squareRows_pinnedι, hp, ← Category.assoc, hψ₁, ← hgh, ← Category.assoc]
  · rw [Category.assoc, squareRows_edgeVertices, hcorner, ← Category.assoc, hψ₂, SSet.const_comp]

include hrows hK hgh hgv in
/-- **Fillers with a moving side.** Squares `H` with a path from their boundary to a free one,
whose boundaries have constant sides `c` in the second direction and pinned sides `a` and `τ` in
the first, give arrows out of `a` over `τ`. Over a boundary with the side `b` the fillers map by a
weak homotopy equivalence to the arrows from `a` to `b`, compatibly with the parameters. -/
theorem exists_movingFillers {P : SSet.{u}} (H : P ⟶ hoPullback g (𝟙 K))
    (τ : P ⟶ (pinned W _⦋1⦌) _⦋0⦌)
    (hc : (H ≫ hoPullback.snd g (𝟙 K)) ≫ v =
      SSet.const ((((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c))
    (hp : lift (SSet.const a) τ ≫ (((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)) = (H ≫ hoPullback.snd g (𝟙 K)) ≫ h)
    (hcorner : lift (SSet.const a) τ ≫ edgeVertices (pinned W) =
      SSet.const ((columnVertices (pinned W)).app _ c))
    (β : K _⦋0⦌) (b : ((pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (hcβ : (((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c = v.app _ β)
    (hpβ : (((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ (a, b) = h.app _ β)
    (hcornerβ : (edgeVertices (pinned W)).app (op ⦋0⦌) (a, b) =
      (columnVertices (pinned W)).app _ c) :
    ∃ (L : P ⟶ arrowsFrom (pinned W _⦋1⦌) a)
      (φ : hoPullback g (SSet.const β : Δ[0] ⟶ K) ⟶ mapSpace (pinned W _⦋1⦌) a b),
      L ≫ hoPullback.snd _ _ = τ ∧ HigherCat.IsWeakEquivalence φ ∧
        IsFillerArrow g a c
          (hoPullback.lift (pullback.condition (f := g) (g := SSet.const β)) ≫ φ) ∧
        ∀ {Q : SSet.{u}} (η : Q ⟶ P) (e : Q ⟶ hoPullback g (SSet.const β : Δ[0] ⟶ K)),
          η ≫ H = e ≫ hoPullback.map (𝟙 _) (SSet.const β) (𝟙 K) (by simp) rfl →
            η ≫ τ = SSet.const b →
              η ≫ L = (e ≫ φ) ≫ targetIncl (pinned W _⦋1⦌) a b := by
  obtain ⟨T, hT, hTi⟩ := exists_strictify g
  obtain ⟨σ, hσ, hσi, hσw⟩ := exists_strictify_fibre g hT hTi β
  have hf : (H ≫ T) ≫ g = H ≫ hoPullback.snd g (𝟙 K) := by rw [Category.assoc, hT]
  obtain ⟨ψ, hψ₁, hψ₂, hψ⟩ := exists_pinnedFillers g hgh hgv a c (H ≫ T) τ
    (by rw [hf, hc]) (by rw [hf, hp]) hcorner
  have w : ψ ≫ arrowEnds (pinned W _⦋1⦌) = τ ≫ lift (SSet.const a) (𝟙 _) :=
    hψ.trans (by ext : 1 <;> simp [SSet.comp_const])
  obtain ⟨ψ', hψι, hψc, hF⟩ := exists_isHomotopyPullback_fillers hrows hK g hgh hgv β c hcβ
    ((a, b) : ((pinned W _⦋1⦌) _⦋0⦌ ⊗ (pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌) hpβ hcornerβ
  have := (isSegalSpace_pinned_row (Y := W) hrows (op ⦋1⦌)).kanComplex_obj (op ⦋1⦌)
  have := (isSegalSpace_pinned_row (Y := W) hrows (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have := kanComplex_tensor ((pinned W _⦋1⦌) _⦋0⦌) ((pinned W _⦋1⦌) _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  refine ⟨hoPullback.lift w, σ ≫ hoPullback.lift hF.w, hoPullback.lift_snd _,
    hσw.comp hF.isWeakEquivalence_lift, ?_, fun {Q} η e hη hτ ↦ ?_⟩
  · intro z
    have hrow : (squareRows (pinned W)).app _ (ψ'.app _ z) =
        ((a, b) : ((pinned W _⦋1⦌) _⦋0⦌ ⊗ (pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌) := by
      refine eq_of_const_eq ?_
      rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc, hF.w]
      exact (congrArg (SSet.const z ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
    refine ⟨ψ'.app _ z, congrArg Prod.fst hrow, congrArg Prod.snd hrow, ?_, ?_, ?_⟩
    · exact congrArg (fun t ↦ t.app (op ⦋0⦌) z) hψι
    · exact eq_of_const_eq (by
        rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc, hψc, SSet.comp_const,
          SSet.comp_const])
    · refine (congrArg (fun t ↦ t.app (op ⦋0⦌) z) ((Category.assoc _ σ _).symm.trans
        ((congrArg (· ≫ hoPullback.lift hF.w) hσi).trans (Category.id_comp _)))).trans ?_
      refine SSet.yonedaEquiv.symm.injective (((SSet.yonedaEquiv_symm_zero _).trans
        ((SSet.const_comp (X := Δ[0]) z _).symm.trans (hoPullback.comp_lift _ _))).trans
          (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm))
      exact hoPullback.lift_congr _ (SSet.const_comp _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · have hψj : η ≫ ψ = (e ≫ σ) ≫ ψ' := by
      refine (isPullback_pinned_columns _).hom_ext ?_ ?_
      · rw [Category.assoc, hψ₁, ← Category.assoc, hη, Category.assoc, Category.assoc, hψι,
          Category.assoc, hσ]
      · rw [Category.assoc, hψ₂, Category.assoc, hψc, SSet.comp_const, SSet.comp_const,
          SSet.comp_const]
    have key : (e ≫ σ) ≫ hoPullback.lift hF.w ≫ targetIncl (pinned W _⦋1⦌) a b =
        η ≫ hoPullback.lift w :=
      ((congrArg ((e ≫ σ) ≫ ·) (hoPullback.lift_map _ _ _ _ _ _)).trans
        (hoPullback.comp_lift _ _)).trans ((hoPullback.lift_congr _
          ((congrArg ((e ≫ σ) ≫ ·) (Category.comp_id _)).trans hψj.symm)
          ((((congrArg ((e ≫ σ) ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))).trans
            hτ.symm)).trans (hoPullback.comp_lift _ _).symm)
    refine key.symm.trans ?_
    exact ((congrArg (· ≫ _) (Category.assoc e σ _).symm).trans (Category.assoc _ _ _)).symm

end FusionFieldTheory.RotationSphere
