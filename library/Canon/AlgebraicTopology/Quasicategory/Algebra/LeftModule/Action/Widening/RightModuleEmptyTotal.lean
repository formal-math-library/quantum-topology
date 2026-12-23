import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace RightModuleWideningProbe

open SSet

/-- Over the first projection `RM^⊗ × {0, 1} → RM^⊗`, the simplicial set `RMod(C_m)` of right
module objects has a vertex: the section `RM^⊗ → RM^⊗ × {1}`, which sends each coCartesian edge
`e` over `N(Fin∗)` to the edge `(e, 1)`, again coCartesian (a horn in the constant factor is
constant, so it fills). -/
theorem nonempty_rightModuleObjects_fst :
    Nonempty ((rightModuleObjects
      (fst rmNerve.{0} ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) : SSet.{0}) _⦋0⦌) := by
  have app_eq : ∀ {m : ℕ} (σ : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool)
      {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k), σ.app k y = yonedaEquiv σ := by
    intro m σ k y
    conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ]
    rfl
  have hK : KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj Bool : SSet.{0}) := by
    rw [KanComplex.iff]
    intro n i f hf
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
    let s : Bool := yonedaEquiv (f j₀ hj₀)
    refine ⟨yonedaEquiv.symm s, fun j hj ↦ ?_⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, app_eq, Equiv.apply_symm_apply]
    cases n with
    | zero =>
      have : j = j₀ := by omega
      subst this; rfl
    | succ n =>
      rcases lt_trichotomy j₀ j with h | h | h
      · have := congrArg yonedaEquiv (hf j₀ j hj₀ hj h)
        rw [yonedaEquiv_comp, yonedaEquiv_comp, app_eq, app_eq] at this
        exact this
      · subst h; rfl
      · have := congrArg yonedaEquiv (hf j j₀ hj hj₀ h)
        rw [yonedaEquiv_comp, yonedaEquiv_comp, app_eq, app_eq] at this
        exact this.symm
  let s : rmNerve.{0} ⟶ rmNerve.{0} ⊗ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
    lift (𝟙 _) (SSet.const (true : Bool))
  have hs : s ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  let v : (relativeFunctorSpace (𝟙 rmNerve.{0})
      (fst rmNerve.{0} ((Functor.const SimplexCategoryᵒᵖ).obj Bool))) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ s)) (𝟙 _) (by
      rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
        Equiv.symm_apply_apply, ← curry_natural_right, Category.assoc, hs]))
  have hv : relativeFunctorSpace.toHom v = s := by
    rw [relativeFunctorSpace.toHom, homOfVertex, ← SSet.yonedaEquiv_comp,
      Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]
  have memLW : ∀ {X : SSet.{0}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (_ : R x),
      x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
    intro X R x hx
    have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
      refine le_sSup fun t ht => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at ht
      obtain ⟨g, rfl⟩ := ht
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp only [op_id, Functor.map_id_apply]
      exact hx
    exact hle _ (Subcomplex.mem_ofSimplex_obj x)
  refine ⟨⟨v, memLW (fun e he => ?_)⟩⟩
  rw [hv]
  obtain ⟨hin, hco⟩ := he
  refine ⟨?_, ?_⟩
  · have h1 : (s ≫ fst _ _ ≫ rmProj).app _ e = rmProj.app _ e := by
      rw [← Category.assoc, hs, Category.id_comp]
    change FinPointed.inert ((s ≫ fst _ _ ≫ rmProj).app _ e).down.hom
    rw [h1]
    exact hin
  · intro n σ τ hσe sq
    have h2 : (s ≫ fst _ _).app _ e = e := by rw [hs]; rfl
    have sq₁ : CommSq (σ ≫ fst _ _) Λ[n + 2, 0].ι rmProj τ :=
      ⟨by rw [Category.assoc, sq.w]⟩
    obtain ⟨⟨l₁⟩⟩ := hco n (σ ≫ fst _ _) τ
      ((congrArg ((fst rmNerve.{0} ((Functor.const SimplexCategoryᵒᵖ).obj Bool)).app _)
        hσe).trans h2) sq₁
    obtain ⟨l₂, hl₂⟩ := KanComplex.hornFilling (σ ≫ snd _ _)
    exact ⟨⟨{ l := lift l₁.l l₂
              fac_left := CartesianMonoidalCategory.hom_ext _ _
                (by rw [Category.assoc, lift_fst, l₁.fac_left])
                (by rw [Category.assoc, lift_snd, ← hl₂])
              fac_right := by rw [lift_fst_assoc, l₁.fac_right] }⟩⟩

/-- The first projection `RM^⊗ × {0, 1} → RM^⊗` is not a fibration of ∞-operads: the point
`(⟨0⟩, 1)` over `⟨0⟩` is not a relative limit of the empty family, since the boundary of an edge
from `(⟨0⟩, 0)` to `(⟨0⟩, 1)`, over the identity of `⟨0⟩`, has no filler (an edge of the constant
factor is constant). -/
theorem not_isFibrationOfOperads_fst :
    ¬ IsFibrationOfOperads rmProj
      (fst rmNerve.{0} ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) := by
  intro h
  have app_eq : ∀ {m : ℕ} (σ : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool)
      {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k), σ.app k y = yonedaEquiv σ := by
    intro m σ k y
    conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ]
    rfl
  let φ : (∂Δ[1] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
    { app := fun _ => ↾fun s => decide (stdSimplex.asOrderHom s.1 0 = 1)
      naturality := fun m m' g => by
        ext s
        have hc : ∀ a b, stdSimplex.asOrderHom s.1 a = stdSimplex.asOrderHom s.1 b := by
          intro a b
          by_contra hab
          apply s.2
          intro j
          by_cases hj : stdSimplex.asOrderHom s.1 a = j
          · exact ⟨a, hj⟩
          · refine ⟨b, ?_⟩
            rw [Fin.ext_iff] at hab hj ⊢
            have := (stdSimplex.asOrderHom s.1 a).isLt
            have := (stdSimplex.asOrderHom s.1 b).isLt
            have := j.isLt
            omega
        change decide (stdSimplex.asOrderHom s.1 (g.unop.toOrderHom 0) = 1) =
          decide (stdSimplex.asOrderHom s.1 0 = 1)
        rw [hc (g.unop.toOrderHom 0) 0] }
  have hb : ∀ j : Fin 2,
      stdSimplex.obj₀Equiv.symm j ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) :=
    fun j => by rw [boundary_obj_eq_univ 0 1]; trivial
  let w : Fin 2 → (∂Δ[1] : SSet.{0}) _⦋0⦌ := fun j => ⟨_, hb j⟩
  let o0 : rmNerve.{0} _⦋0⦌ :=
    ULift.up (show (nerve RM) _⦋0⦌ from ComposableArrows.mk₀ (⟨0, Fin.elim0⟩ : RM))
  let ω₀ : (∂Δ[1] : SSet.{0}) ⟶ rmNerve.{0} ⊗ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
    lift (SSet.const o0) φ
  have hconst : ∀ (y : finPointedNerve.{0} _⦋0⦌) (z : (∂Δ[1] : SSet.{0}) _⦋0⦌),
      (SSet.const y : (∂Δ[1] : SSet.{0}) ⟶ _).app _ z = y := fun y z => by
    change finPointedNerve.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  have hp : ω₀ ≫ fst _ _ ≫ rmProj = SSet.const (finStarVertex 0) := by
    rw [lift_fst_assoc, const_comp]
    rfl
  have hx : (fst rmNerve.{0} ((Functor.const SimplexCategoryᵒᵖ).obj Bool) ≫ rmProj).app _
      (ω₀.app _ (w 1)) = finStarVertex 0 := by
    change (ω₀ ≫ fst _ _ ≫ rmProj).app _ (w 1) = _
    rw [hp, hconst]
  obtain ⟨ω, hω, -, -⟩ := h.2.1.2.2.1 0 (ω₀.app _ (w 1)) Fin.elim0 hx (fun i => i.elim0)
    0 ω₀ Fin.elim0 (SSet.const (finStarVertex 0)) Fin.elim0
    (fun v hv => congrArg (ω₀.app _) (Subtype.ext hv)) (fun i => i.elim0) (fun i => i.elim0)
    (by rw [comp_const, hp]) (fun i => i.elim0) (fun i => i.elim0)
  have e0 : (boundary.{0} 1).ι ≫ ω ≫ snd _ _ = φ := by
    rw [← Category.assoc, hω, lift_snd]
  have h0 : φ.app _ (w 0) = SSet.yonedaEquiv (ω ≫ snd _ _) :=
    (congrArg (fun f => f.app _ (w 0)) e0).symm.trans
      (app_eq (ω ≫ snd _ _) (k := op ⦋0⦌) (w 0).1)
  have h1 : φ.app _ (w 1) = SSet.yonedaEquiv (ω ≫ snd _ _) :=
    (congrArg (fun f => f.app _ (w 1)) e0).symm.trans
      (app_eq (ω ≫ snd _ _) (k := op ⦋0⦌) (w 1).1)
  have f0 : φ.app _ (w 0) = false := rfl
  have f1 : φ.app _ (w 1) = true := rfl
  exact Bool.false_ne_true (f0.symm.trans (h0.trans (h1.symm.trans f1)))

/-- Degenerate instance: over the inclusion of the empty subcomplex of `RM^⊗`, the simplicial set
`RMod(C_m)` of right module objects has no vertices: a vertex names a section `RM^⊗ → C`, and `C`
is empty while `RM^⊗` has the vertex `⟨0⟩`. -/
theorem isEmpty_rightModuleObjects_bot :
    IsEmpty ((rightModuleObjects (⊥ : (rmNerve.{u}).Subcomplex).ι : SSet.{u}) _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  let x : (rmNerve.{u}) _⦋0⦌ :=
    ULift.up (show (nerve RM) _⦋0⦌ from ComposableArrows.mk₀ (⟨0, Fin.elim0⟩ : RM))
  have h := ((relativeFunctorSpace.toHom v.1).app (Opposite.op ⦋0⦌) x).2
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at h

/-- Degenerate instance: the inclusion of the empty subcomplex of `RM^⊗` is not a fibration of
∞-operads: its total space would be an ∞-operad, and an ∞-operad has a vertex over `⟨0⟩` (the
empty family of colours has a lift), while the empty simplicial set has no vertex. -/
theorem not_isFibrationOfOperads_bot :
    ¬ IsFibrationOfOperads rmProj (⊥ : (rmNerve.{u}).Subcomplex).ι := by
  intro h
  obtain ⟨x, -⟩ := h.2.1.2.2.2 0 Fin.elim0 (fun i => i.elim0)
  have hx := x.2
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

end RightModuleWideningProbe
