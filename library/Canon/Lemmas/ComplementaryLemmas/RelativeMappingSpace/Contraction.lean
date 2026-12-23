import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Basic
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Contraction of the arrows that start in a cylinder

Let `C` be a quasi-category and `f : Δ[1] ⊗ T ⟶ C`. An arrow of `C` that starts at `f (t, x)` gives
one that starts at `f (0, x)` and has the same end, by composition with the path from `0` to `t`.

## Main result

* `ComplementaryLemmas.RelativeMappingSpace.exists_contraction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.RelativeMappingSpace

variable {C T Z Z' : SSet.{u}}

/-- The map to the arrows that start in `T` that is given by the starts and a homotopy. -/
def arrowsFrom.lift (f : T ⟶ C) (β : Z ⟶ T) (K : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ K = β ≫ f) :
    Z ⟶ arrowsFrom f where
  app k := ↾fun z ↦ ⟨(β.app k z, SSet.yonedaEquiv.symm z ▷ Δ[1] ≫ K), by
    rw [ι₀_comp_assoc, h, SSet.yonedaEquiv_symm_comp]; rfl⟩
  naturality k j b := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact NatTrans.naturality_apply β b z
    · change SSet.yonedaEquiv.symm (Z.map b z) ▷ Δ[1] ≫ K =
        (SSet.stdSimplex.{u}).map b.unop ▷ Δ[1] ≫ SSet.yonedaEquiv.symm z ▷ Δ[1] ≫ K
      rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_naturality_left]
      rfl

/-- The arrows that start in `T`, as a homotopy. -/
def arrowsFrom.homotopy (f : T ⟶ C) : arrowsFrom f ⊗ Δ[1] ⟶ C where
  app k := ↾fun q ↦ q.1.1.2.app k (SSet.yonedaEquiv (𝟙 _), q.2)
  naturality k j b := ConcreteCategory.hom_ext _ _ fun q ↦ by
    refine Eq.trans (congrArg (q.1.1.2.app j) (Prod.ext ?_ rfl))
      (NatTrans.naturality_apply q.1.1.2 b
        ((SSet.yonedaEquiv (𝟙 _), q.2) : (SSet.stdSimplex.obj k.unop ⊗ Δ[1] : SSet.{u}).obj k))
    exact (SSet.yonedaEquiv_comp (𝟙 _) ((SSet.stdSimplex.{u}).map b.unop)).symm.trans
      ((congrArg SSet.yonedaEquiv ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (SSet.yonedaEquiv_naturality b.unop (𝟙 _)).symm)

/-- The arrows begin at their starts. -/
theorem arrowsFrom.ι₀_homotopy (f : T ⟶ C) : ι₀ ≫ homotopy f = start f ≫ f := by
  ext k p
  exact (congrArg SSet.yonedaEquiv p.2).trans (Equiv.apply_symm_apply _ _)

/-- The ends of the arrows of a homotopy. -/
theorem arrowsFrom.lift_target (f : T ⟶ C) (β : Z ⟶ T) (K : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ K = β ≫ f) :
    lift f β K h ≫ target f = ι₁ ≫ K := by
  ext k z
  change SSet.yonedaEquiv (ι₁ ≫ SSet.yonedaEquiv.symm z ▷ Δ[1] ≫ K) = _
  rw [ι₁_comp_assoc, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  rfl

/-- Equal starts and homotopies give equal maps. -/
theorem arrowsFrom.lift_congr (f : T ⟶ C) {β β' : Z ⟶ T} {K K' : Z ⊗ Δ[1] ⟶ C}
    (h : ι₀ ≫ K = β ≫ f) (h' : ι₀ ≫ K' = β' ≫ f) (hβ : β = β') (hK : K = K') :
    lift f β K h = lift f β' K' h' := by
  subst hβ hK
  rfl

/-- Maps to the arrows are natural. -/
theorem arrowsFrom.comp_lift (f : T ⟶ C) (β : Z ⟶ T) (K : Z ⊗ Δ[1] ⟶ C) (h : ι₀ ≫ K = β ≫ f)
    (φ : Z' ⟶ Z) (h' : ι₀ ≫ φ ▷ Δ[1] ≫ K = (φ ≫ β) ≫ f) :
    φ ≫ lift f β K h = lift f (φ ≫ β) (φ ▷ Δ[1] ≫ K) h' := by
  ext k z
  refine Subtype.ext (Prod.ext rfl ?_)
  change SSet.yonedaEquiv.symm (φ.app k z) ▷ Δ[1] ≫ K =
    SSet.yonedaEquiv.symm z ▷ Δ[1] ≫ φ ▷ Δ[1] ≫ K
  rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp]

/-- The arrows themselves give the identity. -/
theorem arrowsFrom.lift_self (f : T ⟶ C) :
    lift f (start f) (homotopy f) (ι₀_homotopy f) = 𝟙 _ := by
  ext k p
  refine Subtype.ext (Prod.ext rfl ?_)
  change SSet.yonedaEquiv.symm p ▷ Δ[1] ≫ homotopy f = p.1.2
  ext j ⟨a, s⟩
  refine congrArg (p.1.2.app j) (Prod.ext ?_ rfl)
  exact SSet.stdSimplex.ext _ _ fun i ↦ rfl

/-- The map of the square to the triangle that sends the side at the end `1` of the second factor
to the last vertex. -/
def toTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ := ↾fun x ↦ stdSimplex.objMk
    ⟨fun k ↦ if (stdSimplex.asOrderHom x.2 k : Fin 2) = 0 then
        (stdSimplex.asOrderHom x.1 k : Fin 2).castSucc else Fin.last 2, fun a b hab ↦ by
      dsimp only
      by_cases hb : (stdSimplex.asOrderHom x.2 b : Fin 2) = 0
      · rw [if_pos hb, if_pos (le_antisymm
          (((stdSimplex.asOrderHom x.2).monotone hab).trans hb.le) (Fin.zero_le _))]
        exact (stdSimplex.asOrderHom x.1).monotone hab
      · rw [if_neg hb]
        exact Fin.le_last _⟩
  naturality _ _ _ := rfl

/-- Contraction of a cylinder to its start. -/
def contract (T : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ Δ[1] ⊗ T :=
  CartesianMonoidalCategory.lift (Δ[1] ◁ fst _ _ ≫ pullToZero 1) (snd _ _ ≫ snd _ _)

/-- **Contraction of arrows.** The arrows that start in a cylinder move to the start of the
cylinder, their ends unchanged. -/
theorem exists_contraction [Quasicategory C] (f : Δ[1] ⊗ T ⟶ C) :
    ∃ H : Δ[1] ⊗ arrowsFrom f ⟶ arrowsFrom f,
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = 𝟙 _ ∧
      H ≫ arrowsFrom.start f = Δ[1] ◁ arrowsFrom.start f ≫ contract T ∧
      H ≫ arrowsFrom.target f = snd _ _ ≫ arrowsFrom.target f := by
  let Z := arrowsFrom f
  let a : Z ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift (snd _ _) (fst _ _ ≫ arrowsFrom.start f) ≫
    contract T ≫ f
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from C)
    stdSimplex.isTerminalObj₀).1 inferInstance
  have hc : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      contract T = 𝟙 _ := by
    ext d x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (lift_one_pullToZero 1) d) x.1
    · rfl
  obtain ⟨κ, hκ₂, hκ₀, -⟩ := exists_prism_over (q := stdSimplex.isTerminalObj₀.from C) a
    (arrowsFrom.homotopy f) (by
      rw [arrowsFrom.ι₀_homotopy]
      have e : ι₁ ≫ CartesianMonoidalCategory.lift (snd _ _) (fst _ _ ≫ arrowsFrom.start f) =
          arrowsFrom.start f ≫
            CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := rfl
      change ι₁ ≫ CartesianMonoidalCategory.lift (snd _ _) (fst _ _ ≫ arrowsFrom.start f) ≫ _ = _
      rw [← Category.assoc, e, Category.assoc, ← Category.assoc _ _ f, hc, Category.id_comp])
    (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₂ (d : SimplexCategoryᵒᵖ) (z : Z.obj d) (s : (Δ[1] : SSet.{u}).obj d) :
      κ.app d (z, (stdSimplex.δ 2).app d s) = a.app d (z, s) :=
    congrArg (fun φ : Z ⊗ Δ[1] ⟶ C ↦ φ.app d (z, s)) hκ₂
  have h₀ (d : SimplexCategoryᵒᵖ) (z : Z.obj d) (t : (Δ[1] : SSet.{u}).obj d) :
      κ.app d (z, (stdSimplex.δ 0).app d t) = (arrowsFrom.homotopy f).app d (z, t) :=
    congrArg (fun φ : Z ⊗ Δ[1] ⟶ C ↦ φ.app d (z, t)) hκ₀
  let K : (Δ[1] ⊗ Z) ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _)
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ toTriangle) ≫ κ
  have hK₀ : ι₀ ≫ K = (Δ[1] ◁ arrowsFrom.start f ≫ contract T) ≫ f := by
    ext d ⟨s, z⟩
    refine Eq.trans (congrArg (fun w ↦ κ.app d (z, w)) ?_) (h₂ d z s)
    refine SSet.stdSimplex.ext _ _ fun k ↦ ?_
    exact (Fin.succAbove_last_apply (stdSimplex.asOrderHom s k)).symm
  refine ⟨arrowsFrom.lift f _ K hK₀, ?_, rfl, ?_⟩
  · refine (arrowsFrom.comp_lift f _ K hK₀ _ (by rw [ι₀_comp_assoc, hK₀]; rfl)).trans
      ((arrowsFrom.lift_congr f _ (arrowsFrom.ι₀_homotopy f) ?_ ?_).trans (arrowsFrom.lift_self f))
    · exact arrowsFrom.start f ≫= hc
    · ext d ⟨z, t⟩
      refine Eq.trans (congrArg (fun w ↦ κ.app d (z, w)) ?_) (h₀ d z t)
      refine SSet.stdSimplex.ext _ _ fun k ↦ ?_
      exact (by decide : ∀ i : Fin 2, (if i = 0 then (1 : Fin 2).castSucc else Fin.last 2) =
        Fin.succAbove 0 i) (stdSimplex.asOrderHom t k)
  · rw [arrowsFrom.lift_target]
    ext d ⟨s, z⟩
    refine Eq.trans (congrArg (fun w ↦ κ.app d (z, w)) ?_) (h₀ d z (endSimplex d 1))
    refine SSet.stdSimplex.ext _ _ fun k ↦ ?_
    rfl

end ComplementaryLemmas.RelativeMappingSpace
