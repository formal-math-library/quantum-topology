/-
Loops which compose as a group, trivialised by a map to a simply connected space.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.FusionFieldTheory.GradedVect.Proofs.Scalar.LoopClass
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Models.FinalPoint.Square

/-!
# Loops in the fibre of a map to a simply connected space

Let `q : S ⟶ T` be a map of Kan complexes whose target is simply connected at the image of `s`
and let the fibre there have its constant path as base. Loops at `s` then lift to the fibre.

## Main results

* `FusionFieldTheory.exists_hoFiber_loop`: **the loops of the fibre.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {E B : SSet.{0}}

/-- A fibration lifts a simplex from compatible lifts of all faces but one. -/
theorem exists_lift_of_isCompatible (p : E ⟶ B) [Fibration p] {n : ℕ} {i : Fin (n + 2)}
    {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ E} (hf : SSet.horn.IsCompatible f)
    (σ : Δ[n + 1] ⟶ B) (h : ∀ j hj, f j hj ≫ p = SSet.stdSimplex.δ j ≫ σ) :
    ∃ τ : Δ[n + 1] ⟶ E, (∀ j hj, SSet.stdSimplex.δ j ≫ τ = f j hj) ∧ τ ≫ p = σ := by
  have hlp : HasLiftingProperty (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι p :=
    SSet.anodyneExtensions.horn_ι i _ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have sq : CommSq hf.desc (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι p σ :=
    ⟨SSet.horn.hom_ext' fun j hj ↦ by
      rw [hf.ι_desc_assoc, h j hj, SSet.horn.ι_ι_assoc]⟩
  refine ⟨sq.lift, fun j hj ↦ ?_, sq.fac_right⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, sq.fac_left, hf.ι_desc]

variable {S T : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex T] {q : S ⟶ T}

/-- **Loops in the fibre.** A loop at `s` lifts exactly to a loop of the fibre at the constant
path, when the loops of the target at the image of `s` are null homotopic. -/
theorem exists_hoFiber_loop (q : S ⟶ T) (s : S _⦋0⦌) {t : T _⦋0⦌} (ht : q.app (op ⦋0⦌) s = t)
    (hT : ∀ P : Δ[1] ⟶ T, (∀ i, intervalVertex i ≫ P = SSet.const t) →
      ∃ u : Δ[2] ⟶ T, SSet.stdSimplex.δ 2 ≫ u = P ∧ SSet.stdSimplex.δ 0 ≫ u = SSet.const t ∧
        SSet.stdSimplex.δ 1 ≫ u = SSet.const t)
    (l : Δ[1] ⟶ S) (hl : ∀ i, intervalVertex i ≫ l = SSet.const s) :
    ∃ L : Δ[1] ⟶ hoFiber q t,
      (∀ i, intervalVertex i ≫ L = SSet.const (SSet.yonedaEquiv (hoPullback.lift
        (a := (SSet.const s : Δ[0] ⟶ S)) (b := 𝟙 _) (f := q) (g := SSet.const t)
        (by rw [SSet.const_comp, ht, Category.id_comp])))) ∧
      L ≫ hoFiber.ι q t = l := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoFiber q t) := kanComplex_hoPullback _ _
  have : Fibration (hoFiber.ι q t) := fibration_hoPullback_fst _ _
  have w : (SSet.const s : Δ[0] ⟶ S) ≫ q = 𝟙 _ ≫ (SSet.const t : Δ[0] ⟶ T) := by
    rw [SSet.const_comp, ht, Category.id_comp]
  let e := hoPullback.lift (f := q) (g := (SSet.const t : Δ[0] ⟶ T)) w
  let z : (hoFiber q t) _⦋0⦌ := SSet.yonedaEquiv e
  have he : (SSet.const z : Δ[0] ⟶ hoFiber q t) = e := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have hz : (hoFiber.ι q t).app (op ⦋0⦌) z = s := by
    refine eq_of_const_eq ?_
    rw [← SSet.const_comp, he]
    exact hoPullback.lift_fst _
  -- every point over `s` is joined to `z` over `s`
  have hjoin : ∀ e' : Δ[0] ⟶ hoFiber q t, e' ≫ hoFiber.ι q t = SSet.const s →
      ∃ R : Δ[1] ⟶ hoFiber q t, intervalVertex 0 ≫ R = e' ∧
        intervalVertex 1 ≫ R = SSet.const z ∧ R ≫ hoFiber.ι q t = SSet.const s := by
    intro e' he'
    change Δ[0] ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T) at e'
    change e' ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) = SSet.const s at he'
    obtain ⟨P, hP⟩ := pathSpace.exists_ofHom_eq (e' ≫ hoPullback.path _ _)
    have hP₀ : intervalVertex 0 ≫ P = SSet.const t := by
      rw [intervalVertex, ← pathSpace.ofHom_ev, hP, Category.assoc, ← hoPullback.condition₀]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) he')).trans ?_
      rw [SSet.const_comp, ht]
    have hP₁ : intervalVertex 1 ≫ P = SSet.const t := by
      rw [intervalVertex, ← pathSpace.ofHom_ev, hP, Category.assoc, ← hoPullback.condition₁,
        ← Category.assoc, SSet.comp_const]
    obtain ⟨u, hu₂, hu₀, hu₁⟩ := hT P (Fin.forall_fin_two.2 ⟨hP₀, hP₁⟩)
    let H : Δ[1] ⊗ Δ[1] ⟶ T := SSet.squareMap ≫ u
    have hside₀ : pathSpace.incl (Δ[1] : SSet.{0}) 0 ≫ SSet.squareMap =
        SSet.stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i <;> rfl
    have hside₁ : pathSpace.incl (Δ[1] : SSet.{0}) 1 ≫ SSet.squareMap =
        SSet.stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i <;> rfl
    have hbot : (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :
        (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1]) ≫ SSet.squareMap = SSet.stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i <;> rfl
    refine ⟨hoPullback.mk (SSet.const s) (SSet.stdSimplex.isTerminalObj₀.from _)
      (MonoidalClosed.curry H) ?_ ?_, ?_, ?_, hoPullback.mk_fst _ _ _ _ _⟩
    · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc, hside₀, hu₁,
        SSet.const_comp, ht]
    · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc, hside₁, hu₀,
        SSet.comp_const]
    · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      · exact (Category.assoc _ _ _).trans ((congrArg _ (hoPullback.mk_fst ..)).trans
          ((SSet.comp_const _ _).trans he'.symm))
      · refine (Category.assoc _ _ _).trans ((congrArg _ (hoPullback.mk_path ..)).trans ?_)
        rw [← hP, pathSpace.ofHom, ← MonoidalClosed.curry_natural_left, intervalVertex,
          whiskerLeft_intervalVertex, Category.assoc, ← Category.assoc (lift _ _), hbot, hu₂]
    · rw [he]
      refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      · exact (Category.assoc _ _ _).trans ((congrArg _ (hoPullback.mk_fst ..)).trans
          ((SSet.comp_const _ _).trans (hoPullback.lift_fst _).symm))
      · refine (Category.assoc _ _ _).trans ((congrArg _ (hoPullback.mk_path ..)).trans
          (Eq.trans ?_ (hoPullback.lift_path _).symm))
        rw [← MonoidalClosed.curry_natural_left, intervalVertex, whiskerLeft_intervalVertex,
          Category.assoc, ← Category.assoc (lift _ _), SSet.lift_const_one_squareMap,
          SSet.const_comp, ← Category.assoc, SSet.const_comp, ht, pathSpace.const,
          ← MonoidalClosed.curry_natural_left]
        simp [SSet.comp_const]
        refine congrArg (fun x ↦ MonoidalClosed.curry (SSet.const x)) ?_
        refine Eq.trans ?_ (const_app_vertex t (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        rw [← hu₀]
        refine congrArg (u.app (op ⦋0⦌)) ?_
        ext i
        fin_cases i
        rfl
  obtain ⟨P, hP₀, hP⟩ := exists_path_lift (hoFiber.ι q t) (SSet.const z) l
    (by rw [hl, SSet.const_comp, hz])
  obtain ⟨R, hR₀, hR₁, hR⟩ := hjoin (intervalVertex 1 ≫ P) (by rw [Category.assoc, hP, hl])
  have hf : SSet.horn.IsCompatible (i := (1 : Fin 3))
      (fun j _ ↦ if j = 2 then P else R) := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    change SSet.stdSimplex.δ (1 : Fin 2) ≫ R = SSet.stdSimplex.δ (0 : Fin 2) ≫ P
    rw [SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_zero_eq_const]
    exact hR₀
  obtain ⟨τ, hτ, hτp⟩ := exists_lift_of_isCompatible (hoFiber.ι q t) hf
    (SSet.stdSimplex.σ 1 ≫ l) (by
    intro j hj
    fin_cases j
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      rw [hR, reassoc_of% δ_zero_σ_one, SSet.const_comp]
      refine congrArg SSet.const (eq_of_const_eq ?_)
      rw [← hl 1, intervalVertex, SSet.const_comp]
    · exact absurd rfl hj
    · simp only [Fin.reduceFinMk, ↓reduceIte]
      rw [hP, reassoc_of% δ_two_σ_one])
  refine ⟨SSet.stdSimplex.δ 1 ≫ τ, Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
  · rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const]
    have e : (SSet.stdSimplex.δ 1 : Δ[0] ⟶ (Δ[1] : SSet.{0})) ≫ SSet.stdSimplex.δ 1 =
        SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 2 :=
      (SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl).symm
    rw [reassoc_of% e, hτ 2 (by decide), if_pos rfl, SSet.stdSimplex.δ_one_eq_const]
    exact hP₀
  · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const]
    have e : (SSet.stdSimplex.δ 0 : Δ[0] ⟶ (Δ[1] : SSet.{0})) ≫ SSet.stdSimplex.δ 1 =
        SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 :=
      SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl
    rw [reassoc_of% e, hτ 0 (by decide), if_neg (by decide), SSet.stdSimplex.δ_zero_eq_const]
    exact hR₁
  · rw [Category.assoc, hτp, reassoc_of% δ_one_σ_one]

end FusionFieldTheory
