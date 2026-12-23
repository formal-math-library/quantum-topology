/-
The associator of fusion of defects.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AssociatorExtension
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TripleFusion

/-!
# The associator of fusion of defects

On the upper half both bracketings of a fusion of three defects act faithfully on fusions of
three vacuum sectors, and the associator of Connes fusion carries the one action to the other, so
the bracketings are isomorphic by an isomorphism that matches the maps of each of the three.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isAssociator`: the associator.
-/

open Set VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
open FieldTheoryResults.ConnesFusion (pairVector ext_triple)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

section Bimodules

universe u

variable {H K L G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra G} {S : StandardForm N} {T : StandardForm P}
  {X : Bimodule M N} {Y : Bimodule N P} {Z : Bimodule P Q}
  (XY : RelativeTensorProduct S X Y) (XY_Z : RelativeTensorProduct T XY.toBimodule Z)
  (YZ : RelativeTensorProduct T Y Z) (X_YZ : RelativeTensorProduct S X YZ.toBimodule)

/-- The associator carries a map of the first space to that map of it. -/
theorem fuseAssoc_mapFirst (a : X.space →L[ℂ] X.space) (ha) (ha') :
    (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM ∘L XY_Z.mapFirst XY_Z (XY.mapFirst XY a ha) ha' =
      X_YZ.mapFirst X_YZ a ha ∘L (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM := by
  refine ext_triple XY_Z fun ξ η ζ => ?_
  refine (congrArg (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM
    (XY_Z.mapFirst_tmul XY_Z _ _ _ ζ)).trans (Eq.trans ?_ ((congrArg _
      (fuseAssoc_tmul XY XY_Z YZ X_YZ ξ η ζ)).trans (X_YZ.mapFirst_tmul X_YZ _ _ _ _)).symm)
  refine (congrArg (fun θ => (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM (XY_Z.tmul θ ζ))
    (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))).trans
      (fuseAssoc_tmul XY XY_Z YZ X_YZ _ η ζ)
  exact XY.mapFirst_tmul XY a ha ξ (η.1 v)

/-- The associator carries a map of the middle space to that map of it. -/
theorem fuseAssoc_mapMiddle (b : Y.space →L[ℂ] Y.space) (hl) (hr) (hb) (hb') :
    (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM ∘L XY_Z.mapFirst XY_Z (XY.mapSecond XY b hl) hb =
      X_YZ.mapSecond X_YZ (YZ.mapFirst YZ b hr) hb' ∘L
        (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM := by
  refine ext_triple XY_Z fun ξ η ζ => ?_
  refine (congrArg (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM
    (XY_Z.mapFirst_tmul XY_Z _ _ _ ζ)).trans (Eq.trans ?_ ((congrArg _
      (fuseAssoc_tmul XY XY_Z YZ X_YZ ξ η ζ)).trans ((X_YZ.mapSecond_tmul X_YZ _ _ _ _).trans
        (congrArg (X_YZ.tmul ξ) (YZ.mapFirst_tmul YZ b hr η ζ)))).symm)
  refine (congrArg (fun θ => (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM (XY_Z.tmul θ ζ))
    (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))).trans
      (fuseAssoc_tmul XY XY_Z YZ X_YZ ξ _ ζ)
  exact XY.mapSecond_tmul XY b hl ξ (η.1 v)

/-- The associator carries a map of the last space to that map of it. -/
theorem fuseAssoc_mapSecond (c : Z.space →L[ℂ] Z.space) (hc) (hc') :
    (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM ∘L XY_Z.mapSecond XY_Z c hc =
      X_YZ.mapSecond X_YZ (YZ.mapSecond YZ c hc) hc' ∘L
        (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM := by
  refine ext_triple XY_Z fun ξ η ζ => ?_
  refine (congrArg (fuseAssoc XY XY_Z YZ X_YZ).hom.toCLM
    (XY_Z.mapSecond_tmul XY_Z _ _ _ ζ)).trans (Eq.trans ?_ ((congrArg _
      (fuseAssoc_tmul XY XY_Z YZ X_YZ ξ η ζ)).trans ((X_YZ.mapSecond_tmul X_YZ _ _ _ _).trans
        (congrArg (X_YZ.tmul ξ) (YZ.mapSecond_tmul YZ c hc η ζ)))).symm)
  exact fuseAssoc_tmul XY XY_Z YZ X_YZ ξ η (c ζ)

end Bimodules

variable {A B C N : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {G : BicolouredNet C N}
  {F : BicolouredNet A C} {F' : BicolouredNet B N} {P Q : BicolouredNet A N}

/-- The three families of maps into the bracketing from the left. -/
def leftBracket (φ : BicolouredNet.Fusion D E F) (a : BicolouredNet.Fusion F G P) :
    TripleMaps D E G P where
  left I := (a.left I).comp (φ.left I.leftPart)
  middle I := (a.left I).comp (φ.right I.leftPart)
  right I := a.right I
  generate I := by
    refine ((a.generate I).2 (subset_generated _)).trans (generated_le ?_)
    rintro _ (⟨w, rfl⟩ | ⟨z, rfl⟩)
    · refine IsNormalMap.apply_mem_of_generators ((φ.generate I.leftPart).2 (subset_generated _))
        (a.left I).rep (a.left I).isNormalMap_rep _ ?_ w
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨φ.left I.leftPart x, rfl, subset_generated _ (.inl (.inl ⟨x, rfl⟩))⟩
      · exact ⟨φ.right I.leftPart y, rfl, subset_generated _ (.inl (.inr ⟨y, rfl⟩))⟩
    · exact subset_generated _ (.inr ⟨z, rfl⟩)
  left_natural {I J} f f' h x :=
    (congrArg (a.left J) (φ.left_natural f' f'
      (fun t => ⟨(h t).1, fun u hu _ => congrArg (fun s => (f'.toFun s : ℝ)) (Subtype.ext hu.symm)⟩)
      x)).trans (a.left_natural f f' h _)
  middle_natural {I J} f g hg y := by
    obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
    refine (congrArg (a.left J) (φ.right_natural f₁ g (fun t => ⟨fun _ => hg t, ?_⟩) y)).trans
      (a.left_natural f f₁ hf₁ _)
    exact fun u hu h0 => (hg t).trans (hu.symm.trans ((hf₁ u).1 h0).symm)
  right_natural f f' h z := a.right_natural f f' h z
  left_white {K I} g g' h x :=
    (congrArg (a.left I) (φ.left_white g' g' (fun _ => rfl) x)).trans (a.left_white g g' h x)
  right_black g g' h x := a.right_black g g' h x

/-- The three families of maps into the bracketing from the right. -/
def rightBracket (ψ : BicolouredNet.Fusion E G F') (b : BicolouredNet.Fusion D F' Q) :
    TripleMaps D E G Q where
  left I := b.left I
  middle I := (b.right I).comp (ψ.left I.rightPart)
  right I := (b.right I).comp (ψ.right I.rightPart)
  generate I := by
    refine ((b.generate I).2 (subset_generated _)).trans (generated_le ?_)
    rintro _ (⟨x, rfl⟩ | ⟨w, rfl⟩)
    · exact subset_generated _ (.inl (.inl ⟨x, rfl⟩))
    · refine IsNormalMap.apply_mem_of_generators ((ψ.generate I.rightPart).2 (subset_generated _))
        (b.right I).rep (b.right I).isNormalMap_rep _ ?_ w
      rintro _ (⟨y, rfl⟩ | ⟨z, rfl⟩)
      · exact ⟨ψ.left I.rightPart y, rfl, subset_generated _ (.inl (.inr ⟨y, rfl⟩))⟩
      · exact ⟨ψ.right I.rightPart z, rfl, subset_generated _ (.inr ⟨z, rfl⟩)⟩
  left_natural f f' h x := b.left_natural f f' h x
  middle_natural {I J} f g hg y := by
    obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
    refine (congrArg (b.right J) (ψ.left_natural f₂ g (fun t => ⟨fun _ => hg t, ?_⟩) y)).trans
      (b.right_natural f f₂ hf₂ _)
    exact fun u hu h0 => (hg t).trans (hu.symm.trans ((hf₂ u).1 h0).symm)
  right_natural {I J} f f' h z :=
    (congrArg (b.right J) (ψ.right_natural f' f'
      (fun t => ⟨(h t).1, fun u hu _ => congrArg (fun s => (f'.toFun s : ℝ)) (Subtype.ext hu.symm)⟩)
      z)).trans (b.right_natural f f' h _)
  left_white g g' h x := b.left_white g g' h x
  right_black {K I} g g' h x :=
    (congrArg (b.right I) (ψ.right_black g' g' (fun _ => rfl) x)).trans (b.right_black g g' h x)

/-- **The two bracketings of a fusion of three defects are isomorphic by an associator.** -/
theorem exists_isAssociator (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (hN : N.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect) (hG : G.IsDefect) (hF : F.IsDefect)
    (hF' : F'.IsDefect) (φ : BicolouredNet.Fusion D E F) (a : BicolouredNet.Fusion F G P)
    (ψ : BicolouredNet.Fusion E G F') (b : BicolouredNet.Fusion D F' Q) :
    ∃ α : DefectIso P Q, BicolouredNet.IsAssociator φ a ψ b α := by
  obtain ⟨H, K, hH, hK, G₀, -⟩ := φ.realised
  obtain ⟨_, L, -, hL, G₁, -⟩ := ψ.realised
  let R := VonNeumannAlgebra.ConnesFusion.fusion G₀.std H.firstBimodule (middleBimodule K)
  let R' := VonNeumannAlgebra.ConnesFusion.fusion G₁.std (middleBimodule K) L.secondBimodule
  obtain ⟨Ψ, hΨ, hΨi⟩ := (exists_faithful_pairActions φ hA hB hC hD hE hH hK G₀.std).1 R
  obtain ⟨Ψ', hΨ', hΨi'⟩ := (exists_faithful_pairActions ψ hB hC hN hE hG hK hL G₁.std).2 R'
  let Z := VonNeumannAlgebra.ConnesFusion.fusion G₁.std R.toBimodule L.secondBimodule
  let Z' := VonNeumannAlgebra.ConnesFusion.fusion G₀.std H.firstBimodule R'.toBimodule
  obtain ⟨σ, hσ, hσi, hσl, hσr⟩ := exists_rep_tripleLeft φ hΨ a hC hF hG hΨi hL Z
  obtain ⟨ρ, hρ, hρi, hρl, hρr⟩ := exists_rep_tripleRight ψ hΨ' b hB hD hF' hΨi' hH Z'
  let i := fuseAssoc R Z R' Z'
  let e : Z.toBimodule.space ≃ₗᵢ[ℂ] Z'.toBimodule.space :=
    LinearIsometryEquiv.ofSurjective ⟨i.hom.toCLM.toLinearMap, norm_fuseAssoc R Z R' Z'⟩
      fun w => ⟨i.inv.toCLM w, DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.inv_hom_id) w⟩
  let σ' := e.conjStarAlgEquiv.toStarAlgHom.comp σ
  have hσ' : IsNormalMap fun z => σ' z := by
    have h := hσ.compress (e.symm.toContinuousLinearEquiv :
      Z'.toBimodule.space →L[ℂ] Z.toBimodule.space)
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [e.symm.adjoint_eq_symm] at h
  have key : ∀ p q, i.hom.toCLM ∘L σ p = ρ q ∘L i.hom.toCLM → σ' p = ρ q := fun p q h =>
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun h (e.symm v)).trans
      (congrArg (ρ q) (e.apply_symm_apply v))
  obtain ⟨α, hα⟩ := TripleMaps.exists_iso (leftBracket φ a) (rightBracket ψ b) σ' hσ'
    (e.conjStarAlgEquiv.injective.comp hσi) ρ hρ hρi
    (fun x => key _ _ (by
      refine (congrArg (i.hom.toCLM ∘L ·) ((hσl _).trans (Z.mapFirst_congr Z
        (pairLeftPart_left φ hΨ x) _ fun y => ?_))).trans
        ((fuseAssoc_mapFirst R Z R' Z' _ _ _).trans (congrArg (· ∘L i.hom.toCLM) (hρl x).symm))
      rw [← pairLeftPart_left φ hΨ x]
      exact pairLeftPart_comp_right φ hΨ _ y))
    (fun y => key _ _ (by
      refine (congrArg (i.hom.toCLM ∘L ·) ((hσl _).trans (Z.mapFirst_congr Z
        (pairLeftPart_right φ hΨ y) _ fun n => ?_))).trans ((fuseAssoc_mapMiddle R Z R' Z' _ _
          (upper_leftPart_comp_right K (IsUpper.rightPart isUpper_standard) y) _ fun n => ?_).trans
            (congrArg (· ∘L i.hom.toCLM) ?_))
      · rw [← pairLeftPart_right φ hΨ y]
        exact pairLeftPart_comp_right φ hΨ _ n
      · rw [← pairRightPart_left ψ hΨ' y]
        exact pairRightPart_comp_left ψ hΨ' _ n
      · refine Eq.trans ?_ (hρr _).symm
        congr 1
        exact (pairRightPart_left ψ hΨ' y).symm))
    fun z => key _ _ (by
      refine (congrArg (i.hom.toCLM ∘L ·) (hσr z)).trans ((fuseAssoc_mapSecond R Z R' Z' _ _
        fun n => ?_).trans (congrArg (· ∘L i.hom.toCLM) ?_))
      · exact (congrArg (· ∘L R'.toBimodule.left n) (pairRightPart_right ψ hΨ' z).symm).trans
          ((pairRightPart_comp_left ψ hΨ' _ n).trans
            (congrArg (R'.toBimodule.left n ∘L ·) (pairRightPart_right ψ hΨ' z)))
      · refine Eq.trans ?_ (hρr _).symm
        congr 1
        exact (pairRightPart_right ψ hΨ' z).symm)
  exact ⟨α, hα⟩

end FieldTheoryResults.ConformalNets
