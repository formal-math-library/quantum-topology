import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra


universe u

noncomputable section

namespace SSet.WideningSymmetricMonoidalFunctors

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

def vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

theorem toHom_vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

theorem vertexOfHom_mem_inertPreservingFunctors {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    {IA : A _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop} (F : A ⟶ C) (hF : F ≫ q = f)
    (h : ∀ e, IA e → IC (F.app _ e)) :
    vertexOfHom F hF ∈ (edgePreservingFunctors f q IA IC).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex (vertexOfHom F hF) ≤ edgePreservingFunctors f q IA IC := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa [toHom_vertexOfHom] using h
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)


abbrev boolK : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

theorem isCocartesianEdge_fst (X : SSet.{u}) (e : (X ⊗ boolK.{u}) _⦋1⦌) :
    IsCocartesianEdge (fst X boolK.{u}) e := by
  intro n σ τ _ sq
  have hb : σ ≫ snd X boolK.{u} =
      const ((σ ≫ snd X boolK.{u}).app _ (horn.const n 0 0 (op ⦋0⦌))) := by
    apply horn.hom_ext
    intro j hj
    have hv : (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
        (horn.face 0 j hj) = horn.const n 0 0 (op ⦋0⦌) := by
      apply Subtype.ext
      ext i : 1
      fin_cases i
      exact Fin.succAbove_ne_zero_zero hj
    rw [← hv, NatTrans.naturality_apply]
    rfl
  refine ⟨⟨{ l := lift τ (const ((σ ≫ snd X boolK.{u}).app _ (horn.const n 0 0 (op ⦋0⦌)))),
              fac_left := ?_,
              fac_right := lift_fst _ _ }⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    exact sq.w.symm
  · rw [Category.assoc, lift_snd, comp_const]
    exact hb.symm

abbrev prK : finPointedNerve.{u} ⊗ boolK.{u} ⟶ finPointedNerve.{u} :=
  fst finPointedNerve.{u} boolK.{u}

theorem not_isSymmetricMonoidalInfinityCategory_prK :
    ¬ IsSymmetricMonoidalInfinityCategory prK.{u} := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨x, e, -, he⟩ := h 2
    (fun i => ((finStarVertex 1, ULift.up (decide (i = 1))) :
      (finPointedNerve.{u} ⊗ boolK.{u}) _⦋0⦌)) (fun _ => rfl)
  have key : ∀ i : Fin 2, (x.2 : ULift.{u} Bool) = ULift.up (decide (i = 1)) := fun i => by
    rw [← (he i).1]
    exact congrArg Prod.snd (he i).2.1
  exact absurd (congrArg ULift.down ((key 0).symm.trans (key 1))) (by decide)

abbrev constK (b : Bool) : finPointedNerve.{u} ⊗ boolK.{u} ⟶ finPointedNerve.{u} ⊗ boolK.{u} :=
  lift prK (const (ULift.up b))

def constFunctor (b : Bool) :
    (symmetricMonoidalFunctors prK.{u} prK.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom (constK b) (lift_fst _ _),
    vertexOfHom_mem_inertPreservingFunctors (constK b) (lift_fst _ _) fun _ _ =>
      isCocartesianEdge_fst _ _⟩

theorem toHom_constFunctor (b : Bool) :
    relativeFunctorSpace.toHom (constFunctor.{u} b).1 = constK b :=
  toHom_vertexOfHom _ (lift_fst _ _)

theorem constFunctor_false_ne_true :
    (constFunctor.{u} false).1 ≠ (constFunctor.{u} true).1 := by
  intro h
  have h1 := congrArg (fun v => relativeFunctorSpace.toHom v ≫ snd _ _) h
  simp only [toHom_constFunctor, lift_snd] at h1
  have h2 := congrArg (fun φ : finPointedNerve.{u} ⊗ boolK.{u} ⟶ boolK.{u} =>
    (φ.app (op ⦋0⦌) ((finStarVertex 1, ULift.up false) :
      (finPointedNerve.{u} ⊗ boolK.{u}) _⦋0⦌)).down) h1
  exact Bool.false_ne_true h2

theorem symmetricMonoidalFunctors_prK_wider :
    (∃ v w : (symmetricMonoidalFunctors prK.{u} prK.{u} : SSet.{u}) _⦋0⦌, v.1 ≠ w.1) ∧
      ¬ IsSymmetricMonoidalInfinityCategory prK.{u} :=
  ⟨⟨constFunctor false, constFunctor true, constFunctor_false_ne_true⟩,
    not_isSymmetricMonoidalInfinityCategory_prK⟩


abbrev pt : (Δ[0] : SSet.{u}) ⟶ finPointedNerve.{u} := const (finStarVertex.{u} 1)

theorem not_isSymmetricMonoidalInfinityCategory_pt :
    ¬ IsSymmetricMonoidalInfinityCategory pt.{u} := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨x, -, hx, -⟩ := h 0 Fin.elim0 (fun i => i.elim0)
  have h10 := congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => (v.down.obj 0 : ℕ)) hx
  exact Nat.one_ne_zero h10

def idFunctor : (symmetricMonoidalFunctors pt.{u} pt.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom (𝟙 _) (Category.id_comp _),
    vertexOfHom_mem_inertPreservingFunctors (𝟙 _) (Category.id_comp _) fun _ he => he⟩

theorem toHom_idFunctor : relativeFunctorSpace.toHom (idFunctor.{u}).1 = 𝟙 _ :=
  toHom_vertexOfHom _ (Category.id_comp _)

theorem symmetricMonoidalFunctors_pt_wider :
    (∃ v : (symmetricMonoidalFunctors pt.{u} pt.{u} : SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom v.1 = 𝟙 _) ∧
      ¬ IsSymmetricMonoidalInfinityCategory pt.{u} :=
  ⟨⟨idFunctor, toHom_idFunctor⟩, not_isSymmetricMonoidalInfinityCategory_pt⟩


theorem symmetricMonoidalFunctors_comm :
    IsSymmetricMonoidalInfinityCategory (𝟙 finPointedNerve.{u}) ∧
      ∃ v : (symmetricMonoidalFunctors (𝟙 finPointedNerve.{u}) (𝟙 _) : SSet.{u}) _⦋0⦌,
        relativeFunctorSpace.toHom v.1 = 𝟙 _ := by
  have hid : ∀ e : finPointedNerve.{u} _⦋1⦌, IsCocartesianEdge (𝟙 finPointedNerve.{u}) e :=
    fun _ _ _ τ _ sq =>
      ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩
  refine ⟨⟨⟨MorphismProperty.id_mem _ _, fun _ g hg => ⟨g, hg, rfl, hid g⟩⟩,
    MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, hid g⟩, ?_, ?_⟩,
    ⟨vertexOfHom (𝟙 _) (Category.id_comp _),
      vertexOfHom_mem_inertPreservingFunctors (𝟙 _) (Category.id_comp _) fun _ he => he⟩,
    toHom_vertexOfHom _ (Category.id_comp _)⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp,
      fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl, hid _⟩⟩

end SSet.WideningSymmetricMonoidalFunctors
