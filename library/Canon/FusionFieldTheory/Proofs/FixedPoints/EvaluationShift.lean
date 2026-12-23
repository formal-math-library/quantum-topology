/-
Evaluation of families at the base of a connected space of parameters.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.MappingTensor
import Canon.Lemmas.FusionFieldTheory.FixedPoints.BasedMaps
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Truncated

/-!
# Evaluation of families at a vertex of the parameters

For a Kan complex `K` filling the boundaries of dimensions `1` to `d`, evaluation at a vertex of
the maps from `K` into a Kan complex which fills the boundaries of dimension at least `N` lifts
against boundaries from `N - d` on. Maps of diagrams out of a product with `K` into an
injectively fibrant diagram are such maps into the mapping space, so restriction to a vertex of
the parameters does the same.

* `FusionFieldTheory.exists_extension_of_connected`: the extension.
* `FusionFieldTheory.liftsFrom_precomp_insertParam`: restriction to a vertex of the parameters.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

/-- A family on a boundary extends with prescribed value at a vertex of connected parameters. -/
theorem exists_extension_of_connected {K P : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex P]
    (v : K _⦋0⦌) (d : ℕ)
    (hK : ∀ k, 1 ≤ k → k ≤ d → ∀ F : (∂Δ[k] : SSet.{u}) ⟶ K,
      ∃ g : Δ[k] ⟶ K, ∂Δ[k].ι ≫ g = F)
    {N : ℕ} (hP : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ P, ∃ s : Δ[n] ⟶ P, ∂Δ[n].ι ≫ s = F)
    {m : ℕ} (hm : N - d ≤ m) (a : K ⊗ (∂Δ[m] : SSet.{u}) ⟶ P) (b : Δ[m] ⟶ P)
    (hab : lift (SSet.const v) (𝟙 _) ≫ a = ∂Δ[m].ι ≫ b) :
    ∃ L : K ⊗ Δ[m] ⟶ P, K ◁ ∂Δ[m].ι ≫ L = a ∧ lift (SSet.const v) (𝟙 _) ≫ L = b := by
  have := kanComplex_stdSimplex_zero.{u}
  have : Fibration (SSet.stdSimplex.isTerminalObj₀.from P) :=
    (isFibrant_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  have hq : LiftsFrom (SSet.stdSimplex.isTerminalObj₀.from P) N := fun n hn => ⟨fun {c e} sq => by
    obtain ⟨s, hs⟩ := hP n hn c
    exact CommSq.HasLift.mk'
      { l := s, fac_left := hs, fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩
  let f : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K
  let f' : Δ[0] ⟶ (Δ[0] : SSet.{u}) := 𝟙 _
  have hv : SSet.yonedaEquiv.symm v ≫ f = f' := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hlift := (hq.liftSpace_precomp_point v d hK hv) m hm
  -- every map to the point lies in the lifts
  have hall : ∀ {W K' : SSet.{u}} (g : K' ⟶ (Δ[0] : SSet.{u})) (l : W ⟶ (ihom K').obj P),
      l ≫ (ihom K').map (SSet.stdSimplex.isTerminalObj₀.from P) =
        SSet.const (CobordismLow.homVertex g) := fun g l =>
    uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let point : ∀ W : SSet.{u}, (Δ[0] : SSet.{u}) ⊗ W ⟶ W := fun W => snd _ _
  let c : (∂Δ[m] : SSet.{u}) ⟶ (CobordismLow.liftSpace
      (SSet.stdSimplex.isTerminalObj₀.from P) f).toSSet :=
    SSet.Subcomplex.lift (curry a) (CobordismLow.range_le_liftSpace (hall f _))
  let e : Δ[m] ⟶ (CobordismLow.liftSpace
      (SSet.stdSimplex.isTerminalObj₀.from P) f').toSSet :=
    SSet.Subcomplex.lift (curry (point _ ≫ b)) (CobordismLow.range_le_liftSpace (hall f' _))
  have hfac : ∀ (W : SSet.{u}), point W ≫ lift (SSet.const v) (𝟙 W) =
      SSet.yonedaEquiv.symm v ▷ W := fun W => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerRight_fst, SSet.comp_const]
      rw [show SSet.yonedaEquiv.symm v = SSet.const v from
        SSet.yonedaEquiv_symm_zero v, SSet.comp_const]
    · simp [point]
  have sq : CommSq c (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
      (CobordismLow.liftSpace.precomp (SSet.yonedaEquiv.symm v)
        (SSet.stdSimplex.isTerminalObj₀.from P) hv) e := by
    refine ⟨(cancel_mono (CobordismLow.liftSpace _ f').ι).1 ?_⟩
    rw [Category.assoc, CobordismLow.liftSpace.precomp_ι]
    refine Eq.trans (b := curry a ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm v)).app P) ?_ ?_
    · rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    · rw [Category.assoc, SSet.Subcomplex.lift_ι, ← curry_natural_left, curry_pre_app]
      refine congrArg _ ?_
      rw [← hfac, Category.assoc, hab]
      simp [point]
  refine ⟨uncurry (sq.lift ≫ (CobordismLow.liftSpace _ f).ι), ?_, ?_⟩
  · rw [← uncurry_natural_left, ← Category.assoc, sq.fac_left, SSet.Subcomplex.lift_ι,
      uncurry_curry]
  · have h := congrArg (fun t => uncurry (t ≫ (CobordismLow.liftSpace _ f').ι)) sq.fac_right
    simp only [Category.assoc, CobordismLow.liftSpace.precomp_ι] at h
    rw [← Category.assoc, uncurry_pre_app] at h
    have : Epi (point (Δ[m] : SSet.{u})) :=
      (SplitEpi.mk (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _))
        (lift_snd _ _)).epi
    rw [← cancel_epi (point (Δ[m] : SSet.{u})), ← Category.assoc, hfac]
    exact h.trans ((congrArg uncurry (SSet.Subcomplex.lift_ι _ _)).trans (uncurry_curry _))

variable {J : Type} [SmallCategory J] {X Z : J ⥤ SSet.{u}}

/-- Restriction to a vertex of the parameters is evaluation at it. -/
theorem tensorEquiv_comp_precomp_insertParam {K W : SSet.{u}} (v : K _⦋0⦌)
    (i : X ⟶ X ⋙ tensorRight K)
    (hi : ∀ j, i.app j = lift (𝟙 (X.obj j)) (SSet.const v))
    (ψ : W ⟶ Canon.mapSpace (X ⋙ tensorRight K) Z) :
    ψ ≫ Canon.mapSpace.precomp i Z =
      lift (SSet.const v) (𝟙 W) ≫ Canon.mapSpace.tensorEquiv X Z K W ψ := by
  refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun j => ?_))
  change i.app j ▷ W ≫ (Canon.mapSpace.homEquiv ψ).app j =
    X.obj j ◁ lift (SSet.const v) (𝟙 W) ≫
      (Canon.mapSpace.homEquiv (Canon.mapSpace.tensorEquiv X Z K W ψ)).app j
  rw [Canon.mapSpace.homEquiv_tensorEquiv, hi, ← Category.assoc]
  congr 1

end FusionFieldTheory

namespace FusionFieldTheory

open CobordismLow

variable {n : ℕ} {X Z : Local.Diagram n}

/-- **Restriction to a vertex of the parameters** lifts against boundaries of dimension `d` less
than those filled by the mapping space, for parameters filling the boundaries of dimensions `1`
to `d`. -/
theorem liftsFrom_precomp_insertParam (hZ : Canon.IsInjectivelyFibrant Z) {K : SSet.{0}}
    [SSet.KanComplex K] (v : K _⦋0⦌) (d : ℕ)
    (hK : ∀ k, 1 ≤ k → k ≤ d → ∀ F : (∂Δ[k] : SSet.{0}) ⟶ K,
      ∃ g : Δ[k] ⟶ K, ∂Δ[k].ι ≫ g = F)
    {N : ℕ} (hP : ∀ m, N ≤ m → ∀ F : (∂Δ[m] : SSet.{0}) ⟶ Canon.mapSpace X Z,
      ∃ s : Δ[m] ⟶ Canon.mapSpace X Z, ∂Δ[m].ι ≫ s = F) :
    LiftsFrom (Canon.mapSpace.precomp (Local.insertParam X v) Z) (N - d) := by
  intro m hm
  have : SSet.KanComplex (Canon.mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  refine ⟨fun {a b} sq => ?_⟩
  have key : ∀ {W : SSet.{0}} (ψ : W ⟶ Canon.mapSpace (X ⋙ tensorRight K) Z),
      ψ ≫ Canon.mapSpace.precomp (Local.insertParam X v) Z =
        lift (SSet.const v) (𝟙 W) ≫ Canon.mapSpace.tensorEquiv X Z K W ψ := fun ψ =>
    tensorEquiv_comp_precomp_insertParam v _ (fun _ => rfl) ψ
  obtain ⟨L, hL, hLb⟩ := exists_extension_of_connected v d hK hP hm
    (Canon.mapSpace.tensorEquiv X Z K _ a) b (by rw [← key, sq.w])
  exact CommSq.HasLift.mk'
    { l := (Canon.mapSpace.tensorEquiv X Z K _).symm L
      fac_left := (Canon.mapSpace.tensorEquiv X Z K _).injective (by
        rw [MappingTensor.tensorEquiv_naturality, Equiv.apply_symm_apply, hL])
      fac_right := by rw [key, Equiv.apply_symm_apply, hLb] }

end FusionFieldTheory
