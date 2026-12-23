import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra


universe u

noncomputable section

namespace SSet.WideningNonunitalAlgebras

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

theorem not_isInfinityOperad_prK_comp_id :
    ¬ IsInfinityOperad (prK.{u} ≫ 𝟙 finPointedNerve.{u}) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, e, -, he⟩ := h 2
    (fun i => ((finStarVertex 1, ULift.up (decide (i = 1))) :
      (finPointedNerve.{u} ⊗ boolK.{u}) _⦋0⦌)) (fun _ => rfl)
  have key : ∀ i : Fin 2, (x.2 : ULift.{u} Bool) = ULift.up (decide (i = 1)) := fun i => by
    rw [← (he i).1]
    exact congrArg Prod.snd (he i).2.1
  exact absurd (congrArg ULift.down ((key 0).symm.trans (key 1))) (by decide)

theorem isCocartesianEdge_prK_comp_id (e : (finPointedNerve.{u} ⊗ boolK.{u}) _⦋1⦌) :
    IsCocartesianEdge (prK.{u} ≫ 𝟙 finPointedNerve.{u}) e := by
  rw [Category.comp_id]
  exact isCocartesianEdge_fst _ _

abbrev constK (b : Bool) : finPointedNerve.{u} ⊗ boolK.{u} ⟶ finPointedNerve.{u} ⊗ boolK.{u} :=
  lift prK (const (ULift.up b))

abbrev constNuK (b : Bool) :
    (nonunitalSuboperad (prK.{u} ≫ 𝟙 finPointedNerve.{u}) : SSet.{u}) ⟶
      finPointedNerve.{u} ⊗ boolK.{u} :=
  (nonunitalSuboperad (prK.{u} ≫ 𝟙 _)).ι ≫ constK b

theorem constNuK_comp (b : Bool) :
    constNuK.{u} b ≫ prK.{u} = (nonunitalSuboperad (prK.{u} ≫ 𝟙 _)).ι ≫ prK.{u} := by
  rw [Category.assoc, lift_fst]

def constNu (b : Bool) :
    (nonunitalAlgebras prK.{u} prK.{u} (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom (constNuK b) (constNuK_comp b),
    vertexOfHom_mem_inertPreservingFunctors (constNuK b) (constNuK_comp b) fun _ he =>
      ⟨he.1, isCocartesianEdge_prK_comp_id _⟩⟩

theorem toHom_constNu (b : Bool) :
    relativeFunctorSpace.toHom (constNu.{u} b).1 = constNuK b :=
  toHom_vertexOfHom _ (constNuK_comp b)

theorem mem_nonunitalSuboperad_one :
    ((finStarVertex 1, ULift.up false) : (finPointedNerve.{u} ⊗ boolK.{u}) _⦋0⦌) ∈
      (nonunitalSuboperad (prK.{u} ≫ 𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex
      ((finStarVertex 1, ULift.up false) : (finPointedNerve.{u} ⊗ boolK.{u}) _⦋0⦌) ≤
        nonunitalSuboperad (prK.{u} ≫ 𝟙 finPointedNerve.{u}) := by
    refine le_sSup fun s hs => ?_
    obtain ⟨g, rfl⟩ := hs
    exact fun y => ⟨y, rfl⟩
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

theorem constNu_false_ne_true : (constNu.{u} false).1 ≠ (constNu.{u} true).1 := by
  intro h
  have h1 := congrArg (fun v => relativeFunctorSpace.toHom v ≫ snd _ _) h
  simp only [toHom_constNu] at h1
  have h2 := congrArg (fun φ : (nonunitalSuboperad (prK.{u} ≫ 𝟙 finPointedNerve.{u}) :
      SSet.{u}) ⟶ boolK.{u} =>
    (φ.app (op ⦋0⦌) ⟨_, mem_nonunitalSuboperad_one.{u}⟩).down) h1
  exact Bool.false_ne_true h2

theorem nonunitalAlgebras_prK_wider :
    (∃ v w : (nonunitalAlgebras prK.{u} prK.{u} (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌,
      v.1 ≠ w.1) ∧ ¬ IsInfinityOperad (prK.{u} ≫ 𝟙 finPointedNerve.{u}) :=
  ⟨⟨constNu false, constNu true, constNu_false_ne_true⟩, not_isInfinityOperad_prK_comp_id⟩


theorem nonunitalAlgebras_comm :
    IsInfinityOperad (𝟙 finPointedNerve.{u} ≫ 𝟙 finPointedNerve.{u}) ∧
      ∃ v : (nonunitalAlgebras (𝟙 finPointedNerve.{u}) (𝟙 _) (𝟙 _) : SSet.{u}) _⦋0⦌,
        relativeFunctorSpace.toHom v.1 =
          (nonunitalSuboperad (𝟙 finPointedNerve.{u} ≫ 𝟙 _)).ι ≫ 𝟙 _ := by
  have hid : ∀ e : finPointedNerve.{u} _⦋1⦌, IsCocartesianEdge (𝟙 finPointedNerve.{u}) e :=
    fun _ _ _ τ _ sq =>
      ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩
  have hid' : ∀ e : finPointedNerve.{u} _⦋1⦌,
      IsCocartesianEdge (𝟙 finPointedNerve.{u} ≫ 𝟙 finPointedNerve.{u}) e := by
    rw [Category.comp_id]
    exact hid
  have hop : IsInfinityOperad (𝟙 finPointedNerve.{u}) := by
    refine ⟨MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, hid g⟩, ?_, ?_⟩
    · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
      exact ⟨τ₀, by simpa using h₀, by simp,
        fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
    · intro n c hc
      exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
        ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
          Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
            (hc i).symm, rfl, hid _⟩⟩
  refine ⟨by rw [Category.comp_id]; exact hop,
    ⟨vertexOfHom _ (Category.comp_id _),
      vertexOfHom_mem_inertPreservingFunctors _ (Category.comp_id _) fun _ he =>
        ⟨he.1, hid' _⟩⟩,
    toHom_vertexOfHom _ (Category.comp_id _)⟩

end SSet.WideningNonunitalAlgebras
