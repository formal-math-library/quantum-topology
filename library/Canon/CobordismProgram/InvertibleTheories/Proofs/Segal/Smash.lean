import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Reduced
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# The Γ-space of a level of the delooping

For a Γ-space `A` and a number `n`, the diagonal of the reduced Γ-space at `S^n ∧ ⟨m⟩` is a
Γ-space in `⟨m⟩`. Its value at `⟨1⟩` is the `n`-th level of the spectrum of `A`, its diagonal
along `S¹` is the next level, and it is grouplike special when `A` is.

## Main definitions

* `CobordismProgram.Segal.smashLevel A n`: the Γ-space `⟨m⟩ ↦ diag Ā(S^n ∧ ⟨m⟩)`.
* `CobordismProgram.Segal.smashSlices A n m`: the bisimplicial set whose diagonal is its value.
* `CobordismProgram.Segal.nextLevelIso`: the next level as a diagonal along the circle.

## Main results

* `CobordismProgram.Segal.isWeakEquivalence_pi_lift_smashRight`: a special Γ-space turns
  `⟨l⟩ ∧ ⟨m⟩` into a power.
* `CobordismProgram.Segal.isWeakEquivalence_segal_smashLevel`: the Segal maps
  of `smashLevel A n` are weak equivalences.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.SegalGamma

noncomputable section

namespace CobordismProgram.Segal

/-- A special Γ-space of Kan complexes turns `⟨l⟩ ∧ ⟨m⟩` into a power. -/
theorem isWeakEquivalence_pi_lift_smashRight_of_kanComplex {F : SegalGamma ⥤ SSet.{0}}
    [∀ m, SSet.KanComplex (F.obj m)]
    (hF : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m => F.map (segalMorphism m β)))
    (l m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      F.map ((smashRight.map (segalMorphism m β)).app (l : ℕ))) := by
  let s := fun β : Fin m => F.map ((smashRight.map (segalMorphism m β)).app (l : ℕ))
  let P := ∏ᶜ fun _ : Fin m => F.obj ((smashRight.obj ((1 : ℕ) : SegalGamma)).obj (l : ℕ))
  have comp (β : Fin m) (γ : Fin (l * 1)) :
      s β ≫ F.map (segalMorphism (l * 1) γ) =
        F.map (segalMorphism (l * m) (smashSigmaEquiv l m ⟨β, γ⟩)) := by
    exact (F.map_comp _ _).symm.trans
      (congrArg F.map (smashRight_map_segalMorphism_app_comp l m β γ))
  obtain ⟨g, hg⟩ := exists_hom (hF (l * m)) (K := P) fun δ =>
    Pi.π _ ((smashSigmaEquiv l m).symm δ).1 ≫
      F.map (segalMorphism (l * 1) ((smashSigmaEquiv l m).symm δ).2)
  have hgs (β : Fin m) : HomotopyClass.mk (g ≫ s β) = HomotopyClass.mk (Pi.π _ β : P ⟶ _) :=
    mk_ext (hF (l * 1)) fun γ => by
      refine (congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) (comp β γ)))).trans ?_
      have := hg (smashSigmaEquiv l m ⟨β, γ⟩)
      rwa [Equiv.symm_apply_apply] at this
  refine isWeakEquivalence_of_homotopyInverse _ g (mk_ext (hF (l * m)) fun δ => ?_) ?_
  · refine ((congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans
      (HomotopyClass.mk_comp_congr_right (Pi.lift s) (hg δ))).trans (congrArg HomotopyClass.mk ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Limits.Pi.lift_π s _))).trans ((comp _ _).trans ?_)
    exact (congrArg (fun δ => F.map (segalMorphism (l * m) δ))
      ((smashSigmaEquiv l m).apply_symm_apply δ)).trans (Category.id_comp _).symm
  · have key : ∀ k : P ⟶ P,
        k = (Pi.lift fun _ : Fin m => 𝟙 P) ≫ Limits.Pi.map fun β => k ≫ Pi.π _ β :=
      fun k => Limits.Pi.hom_ext _ _ fun β => by simp
    refine ((congrArg HomotopyClass.mk (key (g ≫ Pi.lift s))).trans ?_).trans
      (congrArg HomotopyClass.mk (key (𝟙 P))).symm
    refine HomotopyClass.mk_comp_congr_right _ (HomotopyClass.mk_pi_map_congr fun β => ?_)
    exact ((congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (Limits.Pi.lift_π s β)))).trans (hgs β)).trans
        (congrArg HomotopyClass.mk (Category.id_comp _).symm)

/-- The diagonal of bisimplicial sets preserves products. -/
local instance (J : Type) : PreservesLimitsOfShape (Discrete J) Bisimplicial.diag.{0} := by
  have : (Functor.uncurry : (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type) ⥤ _).IsEquivalence :=
    inferInstanceAs Functor.currying.functor.IsEquivalence
  have : PreservesLimitsOfShape (Discrete J) BisSet.diagonal.{0} := by
    unfold BisSet.diagonal
    infer_instance
  exact inferInstanceAs (PreservesLimitsOfShape (Discrete J) (Functor.uncurry ⋙ BisSet.diagonal))

/-- A special Γ-space turns `⟨l⟩ ∧ ⟨m⟩` into a power. -/
theorem isWeakEquivalence_pi_lift_smashRight {F : SegalGamma ⥤ SSet.{0}}
    (hF : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m => F.map (segalMorphism m β)))
    (l m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      F.map ((smashRight.map (segalMorphism m β)).app (l : ℕ))) := by
  have : ∀ j, SSet.KanComplex ((F ⋙ kanReplacement).obj j) := fun j =>
    kanComplex_kanReplacement_obj _
  let η := toKanModel F
  have hη : ∀ j, IsWeakEquivalence (η.app j) := fun _ => isWeakEquivalence_kanReplacementUnit_app _
  have h := isWeakEquivalence_pi_lift_smashRight_of_kanComplex (F := F ⋙ kanReplacement)
    (fun j => isWeakEquivalence_segal_of_natTrans η hη j (hF j)) l m
  have hu := (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_piMap
    (fun _ : Fin m => η.app ((smashRight.obj ((1 : ℕ) : SegalGamma)).obj (l : ℕ)))
    fun _ => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hη _))
  refine hu.of_comp_right ?_
  refine Eq.mpr (congrArg IsWeakEquivalence (Limits.Pi.hom_ext _ _ fun β => ?_))
    ((hη ((smashRight.obj (m : SegalGamma)).obj (l : ℕ))).comp h)
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π_assoc, Limits.Pi.lift_π]
  exact η.naturality _

variable (A : SegalGamma ⥤ SSet.{0}) (n : ℕ)

/-- In the simplicial degree `k`, the reduced Γ-space at `S^n_k ∧ ⟨m⟩`. -/
def smashSlices : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  smashRight ⋙ (Functor.whiskeringLeft _ _ _).obj (sphereIndex n) ⋙
    (Functor.whiskeringRight _ _ _).obj (reducedGamma A)

/-- The Γ-space whose value at `⟨m⟩` is the diagonal of the reduced Γ-space at `S^n ∧ ⟨m⟩`. -/
def smashLevel : SegalGamma ⥤ SSet.{0} :=
  smashSlices A n ⋙ Bisimplicial.diag

/-- The bisimplicial set whose diagonal is the next level. -/
def nextSlices : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  SegalGamma.ofSimplex ⋙ smashLevel A n

/-- The next level is the diagonal of the Γ-space of this one along the circle. -/
def nextLevelIso : Bisimplicial.diag.obj (nextSlices A n) ≅ deloopingLevel A (n + 1) := by
  refine NatIso.ofComponents (fun k => Iso.refl _) fun {k l} θ => ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  change (reducedSimplices A).map
      (((smashRight.map (SegalGamma.ofSimplex.map θ)).app ((sphereIndex n).obj k), 𝟙 k) :
        (_, k) ⟶ (_, k)) ≫
    ((reducedSimplices A).map
      (((smashRight.obj (SegalGamma.ofSimplex.obj l)).map ((sphereIndex n).map θ), 𝟙 k) :
        (_, k) ⟶ (_, k)) ≫
      (reducedSimplices A).map ((𝟙 _, θ) : (_, k) ⟶ (_, l))) =
    (reducedSimplices A).map ((SegalGamma.smash.map (((sphereIndex n).map θ,
      SegalGamma.ofSimplex.map θ) : (_, _) ⟶ (_, _)), θ) : (_, k) ⟶ (_, l))
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (congrArg SegalGamma.smash.map
      (Prod.ext (Category.id_comp _) (Category.comp_id _) :
        ((𝟙 _, SegalGamma.ofSimplex.map θ) : ((sphereIndex n).obj k, _) ⟶ (_, _)) ≫
          (((sphereIndex n).map θ, 𝟙 _) : (_, _) ⟶ (_, SegalGamma.ofSimplex.obj l)) = _))
    rw [Functor.map_comp]
    change _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  · exact (Category.id_comp _).trans (Category.id_comp _)

variable {A}

/-- The Segal maps of the Γ-space of a level are weak equivalences. -/
theorem isWeakEquivalence_segal_smashLevel
    (hA : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m => A.map (segalMorphism m β)))
    (m : ℕ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => (smashLevel A n).map (segalMorphism m β)) := by
  have hR := isWeakEquivalence_pi_lift_smashRight
    (fun j => isWeakEquivalence_segal_of_natTrans (toReduced A)
      (isWeakEquivalence_toReduced_app (hA 0)) j (hA j))
  let s := Pi.lift fun β : Fin m => (smashSlices A n).map (segalMorphism m β)
  have hs : ∀ k, IsWeakEquivalence (s.app k) := fun k => by
    let e := piComparison ((evaluation SimplexCategoryᵒᵖ SSet.{0}).obj k)
      fun _ : Fin m => (smashSlices A n).obj ((1 : ℕ) : SegalGamma)
    refine (isWeakEquivalence_of_isIso e).of_comp_right ?_
    have : s.app k ≫ e = Pi.lift fun β : Fin m => (reducedGamma A).map
        ((smashRight.map (segalMorphism m β)).app ((sphereIndex n).obj k)) :=
      Limits.Pi.hom_ext _ _ fun β => by
        rw [Category.assoc, piComparison_comp_π]
        exact (NatTrans.congr_app (Limits.Pi.lift_π
          (fun β : Fin m => (smashSlices A n).map (segalMorphism m β)) β) k).trans
            (Limits.Pi.lift_π (fun β : Fin m => (reducedGamma A).map
              ((smashRight.map (segalMorphism m β)).app ((sphereIndex n).obj k))) β).symm
    rw [this]
    exact hR ((sphereIndex n).obj k) m
  have hd := (Bisimplicial.isWeakEquivalence_diag_map s hs).comp (isWeakEquivalence_of_isIso
    (piComparison Bisimplicial.diag fun _ : Fin m => (smashSlices A n).obj ((1 : ℕ) : SegalGamma)))
  have hc : Bisimplicial.diag.map s ≫ piComparison Bisimplicial.diag
      (fun _ : Fin m => (smashSlices A n).obj ((1 : ℕ) : SegalGamma)) =
        Pi.lift fun β : Fin m =>
          Bisimplicial.diag.map ((smashSlices A n).map (segalMorphism m β)) :=
    Limits.Pi.hom_ext _ _ fun β => by
      rw [Category.assoc, piComparison_comp_π, ← Functor.map_comp, Limits.Pi.lift_π,
        Limits.Pi.lift_π]
  exact hc ▸ hd

end CobordismProgram.Segal
