/-
Equivalent sections of the relative nerve give equivalent maps to the total space.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsLifts
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex

/-!
# Equivalences of maps and of their sections

Along a map with lifts up to vertical homotopy, over the nerve of a category, maps with naturally
equivalent images over the base are naturally equivalent over the base.  So two maps into a
symmetric monoidal infinity-category are naturally equivalent over finite pointed sets as soon as
lifts of them to the simplices with slice sections have naturally equivalent images in the
relative nerve of the straightened diagram.

## Main results

* `SSet.HasVerticalLifts.areNaturallyEquivalentOver`
* `InfinityCat.Rectification.areNaturallyEquivalentOver_of_lifts`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

variable {X Y B : SSet.{u}} [Quasicategory X] [Quasicategory Y] {C : Type u} [Category.{0} C]
  {f : X ⟶ Y} {q : Y ⟶ nerve C}

/-- Along lifts up to vertical homotopy, maps with equivalent images over the base are
equivalent over it. -/
theorem HasVerticalLifts.areNaturallyEquivalentOver (h : HasVerticalLifts f q) {a b : B ⟶ X}
    (e : InfinityCat.AreNaturallyEquivalentOver q (a ≫ f) (b ≫ f)) :
    InfinityCat.AreNaturallyEquivalentOver (f ≫ q) a b := by
  have := InfinityCat.innerFibration_of_quasicategory_nerve (f ≫ q)
  obtain ⟨H, h₀, h₁, hq, hH⟩ := e.exists_invertibleTransformation
  have := quasicategory_of_rlp (rlp_pathStart f)
  let H₀ : Homotopy (a ≫ f) (b ≫ f) := Homotopy.ofCylinder H h₀ h₁
  have hH₀ : H₀.IsInvertible :=
    (InfinityCat.isInvertibleTransformation_iff_isInvertible H₀).1 hH
  obtain ⟨L, hL⟩ := exists_homotopy_of_rlp h.rlp_pathEnd H₀
    (f := a ≫ constPath f) (g := b ≫ constPath f)
    (by rw [Category.assoc, constPath_pathEnd]) (by rw [Category.assoc, constPath_pathEnd])
  have hLi : L.IsInvertible := Homotopy.IsInvertible.of_rlp h.rlp_pathEnd hL hH₀
  have hLs : InfinityCat.IsInvertibleTransformation (L.h ≫ pathStart f) :=
    (InfinityCat.isInvertibleTransformation_iff_edges _).2 fun c =>
      isEquivalenceEdge_mk'_app
        ((InfinityCat.isInvertibleTransformation_iff_edges L.h).1
          ((InfinityCat.isInvertibleTransformation_iff_isInvertible L).2 hLi) c) (pathStart f)
  refine InfinityCat.areNaturallyEquivalentOver_of_transformation (L.h ≫ pathStart f)
    (by rw [L.h₀_assoc]; rfl) (by rw [L.h₁_assoc]; rfl) ?_ hLs
  -- the base of the starts of the paths is the base of their ends
  obtain ⟨K, -, hKw⟩ := exists_homotopy_pathSpace L.h
  let β : B ⟶ nerve C := a ≫ f ≫ q
  let ρ : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve C := K.h ≫ q
  have hend : ι₁ ≫ ρ = fst _ _ ≫ β := by
    show ι₁ ≫ K.h ≫ q = _
    rw [← Category.assoc, K.h₁, hL]
    exact hq.trans (congrArg (fst B Δ[1] ≫ ·) (Category.assoc _ _ _))
  have hstart : ι₀ ≫ ρ = (L.h ≫ pathStart f) ≫ f ≫ q := by
    show ι₀ ≫ K.h ≫ q = _
    rw [← Category.assoc, K.h₀]
    simp only [Category.assoc]
  have hside : ∀ (c : B ⟶ X) (t : B ⟶ (B ⊗ Δ[1] : SSet.{u})), t ≫ L.h = c ≫ constPath f →
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : B.obj Δ) (s : (Δ[1] : SSet.{u}).obj Δ),
        ρ.app Δ (t.app Δ x, s) = (c ≫ f ≫ q).app Δ x := fun c t ht Δ x s => by
    let z : (Δ[Δ.unop.len] : SSet.{u}).obj Δ := stdSimplex.objEquiv.symm (𝟙 Δ.unop)
    have h' : (SSet.yonedaEquiv.symm (t.app Δ x) ▷ Δ[1] ≫ K.h).app Δ (z, s) =
        (L.h.app Δ (t.app Δ x)).path.app Δ (z, s) := by rw [hKw]
    have e₁ : (SSet.yonedaEquiv.symm (t.app Δ x)).app Δ z = t.app Δ x :=
      (yonedaEquiv_symm_app_objEquiv_symm _ _).trans ((B ⊗ Δ[1] : SSet.{u}).map_id_apply _ _)
    have e₂ : L.h.app Δ (t.app Δ x) = (constPath f).app Δ (c.app Δ x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app ht Δ) x
    refine congrArg (q.app Δ) ?_
    refine Eq.trans (congrArg (fun y => K.h.app Δ (y, s)) e₁.symm) (h'.trans ?_)
    rw [e₂]
    refine congrArg (f.app Δ) ?_
    refine (yonedaEquiv_symm_app_objEquiv_symm _ _).trans ?_
    exact X.map_id_apply _ _
  have hβb : b ≫ f ≫ q = β := by
    rw [← Category.assoc, ← h₁, Category.assoc, hq, ι₁_fst_assoc, Category.assoc]
  refine InfinityCat.Rectification.nerve_hom_ext fun e => ?_
  obtain ⟨x, s⟩ := e
  obtain ⟨l, rfl⟩ := stdSimplex.objMk₁_surjective s
  show ((L.h ≫ pathStart f) ≫ f ≫ q).app _ (x, _) = β.app _ x
  rw [← hstart]
  show ρ.app _ ((x, stdSimplex.objMk₁ l), stdSimplex.const 1 0 _) = β.app _ x
  have ends : ∀ (t : Fin 2) (s : (Δ[1] : SSet.{u}) _⦋1⦌),
      ρ.app _ ((x, stdSimplex.const 1 t _), s) = β.app _ x := fun t s => by
    fin_cases t
    · exact hside a ι₀ L.h₀ _ x s
    · exact (hside b ι₁ L.h₁ _ x s).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hβb _) x)
  let c₀ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.const 1 0 _
  let c₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.const 1 1 _
  let i₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objMk₁ 1
  have hc₁ : stdSimplex.objMk₁ 0 = c₁ := stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl
  have hc₀ : stdSimplex.objMk₁ 2 = c₀ := stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl
  fin_cases l
  · show ρ.app _ ((x, stdSimplex.objMk₁ 0), c₀) = _
    rw [hc₁]
    exact ends 1 c₀
  · show ρ.app _ ((x, i₁), c₀) = _
    let t₁₁ : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 1 i₁
    let t₀₁ : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 0 i₁
    let y : B _⦋1⦌ := B.σ 0 (B.δ 0 x)
    have hx₀ : B.δ 0 (B.σ 1 x) = y := δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl x
    have hx₁ : B.δ 1 (B.σ 1 x) = x := δ_comp_σ_self_apply (i := (1 : Fin 2)) x
    have hx₂ : B.δ 2 (B.σ 1 x) = x := δ_comp_σ_succ_apply (i := (1 : Fin 2)) x
    have face : ∀ (i : Fin 3) (r s : (Δ[1] : SSet.{u}) _⦋2⦌) (r' s' : (Δ[1] : SSet.{u}) _⦋1⦌)
        (x' : B _⦋1⦌), B.δ i (B.σ 1 x) = x' → (Δ[1] : SSet.{u}).δ i r = r' →
        (Δ[1] : SSet.{u}).δ i s = s' →
        (nerve C).δ i (ρ.app (op ⦋2⦌)
          (((B.σ 1 x, r), s) : ((B ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋2⦌)) =
          ρ.app _ ((x', r'), s') := by
      rintro i r s _ _ _ rfl rfl rfl
      exact (NatTrans.naturality_apply ρ (SimplexCategory.δ i).op
        (((B.σ 1 x, r), s) : ((B ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm
    have hβy : β.app _ y = (nerve C).σ 0 (β.app _ (B.δ 0 x)) := σ_naturality_apply β 0 _
    have k₁ : (nerve C).δ 0 (ρ.app (op ⦋2⦌)
        (((B.σ 1 x, t₁₁), t₀₁) : ((B ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋2⦌)) =
        (nerve C).σ 0 (β.app _ (B.δ 0 x)) := by
      rw [face 0 t₁₁ t₀₁ c₁ i₁ y hx₀ (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)
        (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl), ← hβy]
      exact (hside b ι₁ L.h₁ _ y i₁).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hβb _) y)
    have k₂ : (nerve C).δ 0 (ρ.app (op ⦋2⦌)
        (((B.σ 1 x, t₀₁), t₁₁) : ((B ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋2⦌)) =
        (nerve C).σ 0 (β.app _ (B.δ 0 x)) := by
      rw [face 0 t₀₁ t₁₁ i₁ c₁ y hx₀ (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)
        (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl), ← hβy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hend _)
        ((y, i₁) : (B ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
    have e₁ := InfinityCat.Rectification.nerve_δ_two_eq_δ_one k₁
    rw [face 2 t₁₁ t₀₁ i₁ c₀ x hx₂ (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)
        (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl),
      face 1 t₁₁ t₀₁ i₁ i₁ x hx₁ (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)
        (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)] at e₁
    have e₂ := InfinityCat.Rectification.nerve_δ_two_eq_δ_one k₂
    rw [face 2 t₀₁ t₁₁ c₀ i₁ x hx₂ (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)
        (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl),
      face 1 t₀₁ t₁₁ i₁ i₁ x hx₁ (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)
        (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)] at e₂
    exact e₁.trans (e₂.symm.trans (ends 0 i₁))
  · show ρ.app _ ((x, stdSimplex.objMk₁ 2), c₀) = _
    rw [hc₀]
    exact ends 0 c₀

end SSet

namespace InfinityCat.Rectification

variable {V X : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Maps into a symmetric monoidal infinity-category with lifts whose sections of the relative
nerve are equivalent are equivalent over finite pointed sets. -/
theorem areNaturallyEquivalentOver_of_lifts (hq : IsSymmetricMonoidal q) {a b : X ⟶ elements q}
    (h : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (a ≫ elementsToRelativeNerve q) (b ≫ elementsToRelativeNerve q)) :
    AreNaturallyEquivalentOver q (a ≫ elementsToTotal q) (b ≫ elementsToTotal q) := by
  have hc := hq.isCoCartesianFibration
  have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
    quasicategory_straightenObj hc _
  have := quasicategory_elements (I := FinPtd.{u}) hc
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hc.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have e :=
    (hasVerticalLifts_elementsToRelativeNerve (I := FinPtd.{u}) hc).areNaturallyEquivalentOver h
  refine AreNaturallyEquivalentOver.postcomp_of_quasicategory (q' := q) (elementsToTotal q) ?_ e
  exact (elementsToTotal_comp (I := FinPtd.{u})).trans
    (elementsToRelativeNerve_base (I := FinPtd.{u}) (p := q)).symm

end InfinityCat.Rectification
