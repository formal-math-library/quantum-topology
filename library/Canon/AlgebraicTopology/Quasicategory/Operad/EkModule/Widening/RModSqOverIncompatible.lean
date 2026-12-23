import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace EkModuleWidening

open SSet

section General

variable {C E E' Ek L P : SSet.{u}}

theorem comp_eq_of_rmodSqOver_vertex (π : P ⟶ E) (πL : L ⟶ E) (IL : L _⦋1⦌ → Prop)
    (j : P ⟶ L) (q : C ⟶ Ek) (pEk : Ek ⟶ finPointedNerve.{u}) (pE : E ⟶ finPointedNerve.{u})
    (box : E ⊗ E' ⟶ Ek)
    (A : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌)
    (x : (rmodSqOver π πL IL j q pEk pE box A) _⦋0⦌) : j ≫ πL = π := by
  have e1 : curry (ekAlgebraSection π q pEk box A) ≫
      (ihom P).map (pullback.snd q box ≫ fst E E') = curry (fst P E' ≫ π) := by
    rw [← curry_natural_right, ekAlgebraSection, pullback.lift_snd_assoc, tensorHom_fst]
  have e2 : (familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.fst _ _ ≫
      (pre j).app _ ≫ (ihom P).map (pullback.snd q box ≫ fst E E') =
      (familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.snd _ _ ≫
        curry (fst P E' ≫ j ≫ πL) := by
    rw [← (pre j).naturality, Functor.map_comp, Category.assoc, pullback.condition_assoc,
      ← curry_natural_right_assoc, tensorHom_fst, curry_pre_app, whiskerRight_fst_assoc]
  have hc := pullback.condition (f := lift (curry (ekAlgebraSection π q pEk box A)) (𝟙 E'))
    (g := lift ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.fst _ _ ≫
      (pre j).app _) ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.snd _ _))
  have h1 := congrArg (· ≫ fst _ _ ≫ (ihom P).map (pullback.snd q box ≫ fst E E')) hc
  simp only [Category.assoc, lift_fst_assoc] at h1
  rw [e1, e2] at h1
  simp only [← Category.assoc] at h1
  rw [← curry_natural_left, ← curry_natural_left] at h1
  have h2 := curry_injective h1
  simp only [Category.assoc, whiskerLeft_fst_assoc] at h2
  have key : ∀ {R : SSet.{u}}, fst P R ≫ π = fst P R ≫ j ≫ πL → (P ⟶ R) → j ≫ πL = π :=
    fun h s => by simpa using (congrArg (lift (𝟙 P) s ≫ ·) h).symm
  exact key h2 (stdSimplex.isTerminalObj₀.from P ≫ yonedaEquiv.symm x)

end General

section Instance

abbrev v₀ : Δ[1] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

abbrev v₁ : Δ[1] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

abbrev toOne (X : SSet.{0}) : X ⟶ finPointedNerve.{0} := const (finStarVertex 1)

theorem inertPreservingFunctors_point_eq_top :
    edgePreservingFunctors (𝟙 Δ[0]) (𝟙 Δ[0]) (IsInertOver (toOne Δ[0]))
      (IsInertOver (𝟙 Δ[0] ≫ toOne Δ[0])) = ⊤ :=
  top_le_iff.mp (le_sSup fun v _ e he => by
    have h : relativeFunctorSpace.toHom v = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]
    simpa using he)

def pointVertex : (relativeFunctorSpace (𝟙 Δ[0]) (𝟙 Δ[0])) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst Δ[0] Δ[0] ≫ 𝟙 Δ[0])) (𝟙 Δ[0]) (by
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
      ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]))

def pointAlgebra : (edgePreservingFunctors (𝟙 Δ[0]) (𝟙 Δ[0]) (IsInertOver (toOne Δ[0]))
    (IsInertOver (𝟙 Δ[0] ≫ toOne Δ[0])) : SSet.{0}) _⦋0⦌ :=
  ⟨pointVertex, by rw [inertPreservingFunctors_point_eq_top]; trivial⟩

theorem instance_not_over :
    ¬ (𝟙 Δ[0] ≫ (const v₁ : Δ[0] ⟶ Δ[1]) = const v₀) := by
  intro h
  rw [Category.id_comp, ← yonedaEquiv_symm_zero, ← yonedaEquiv_symm_zero] at h
  have h' := stdSimplex.obj₀Equiv.symm.injective (yonedaEquiv.symm.injective h)
  exact absurd h' (by decide)

theorem rmodSqOver_instance_isEmpty :
    IsEmpty ((rmodSqOver (E' := Δ[0]) (const v₀ : Δ[0] ⟶ Δ[1]) (const v₁ : Δ[0] ⟶ Δ[1])
      (fun _ => True) (𝟙 Δ[0]) (𝟙 Δ[0]) (toOne Δ[0]) (toOne Δ[1])
      (stdSimplex.isTerminalObj₀.from _) pointAlgebra) _⦋0⦌) :=
  ⟨fun x => instance_not_over (comp_eq_of_rmodSqOver_vertex _ _ _ _ _ _ _ _ _ x)⟩

end Instance

end EkModuleWidening
