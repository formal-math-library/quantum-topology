/-
Universal arrows to maps of quasicategories with few simplices.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.SliceSimplices

/-!
# A criterion for universal arrows

In the Duskin nerve of a bicategory the boundaries of simplices of dimension at least four extend.
In a quasicategory with this property an arrow to a functor is universal if a condition on its
triangles and tetrahedra holds.

* `ComparisonTheorems.TCPresentation.FillsBoundaries`: the property.
* `ComparisonTheorems.TCPresentation.IsUniversalOnSimplices`: the condition.
* `ComparisonTheorems.TCPresentation.IsUniversalOnSimplices.isUniversalArrow`: the criterion.
-/

universe u v

open CategoryTheory SSet Simplicial Opposite Limits InfinityFoundations InfinityCat

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {A X : SSet.{u}}

/-- The boundaries of simplices of dimension at least four extend. -/
def FillsBoundaries (X : SSet.{u}) : Prop :=
  ∀ n, 4 ≤ n → ∀ σ : (∂Δ[n] : SSet.{u}) ⟶ X, ∃ τ : Δ[n] ⟶ X, ∂Δ[n].ι ≫ τ = σ

/-- The first vertex of a face that contains the first vertex. -/
theorem map_boundaryFace_succ {n : ℕ} (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (boundaryFace σ i.succ) =
      σ.app _ (boundaryVertex n 0) := by
  rw [boundaryFace, SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply]
  refine congrArg (σ.app _) (Eq.trans ?_ ((boundary_ι_app_vertex n i.succ 0).trans
    (congrArg (boundaryVertex n) (Fin.succ_succAbove_zero i))))
  exact (SSet.yonedaEquiv_naturality _ _).trans (yonedaEquiv_zero _)

/-- The first vertex of a triangle. -/
theorem δ_one_δ_two (t : X _⦋2⦌) :
    X.δ 1 (X.δ 2 t) = X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t :=
  (Functor.map_comp_apply _ _ _ _).symm.trans (congrArg (fun g : ⦋0⦌ ⟶ ⦋2⦌ => X.map g.op t)
    (SimplexCategory.Hom.ext_zero_left _ _ rfl))

/-- Faces that meet off an inner vertex are the faces of a simplex of a quasicategory. -/
theorem exists_simplex_of_innerHorn [Quasicategory X] {m : ℕ} {i : Fin (m + 3)} (h₀ : 0 < i)
    (h₁ : i < Fin.last (m + 2)) (g : Fin (m + 3) → X _⦋m + 1⦌)
    (hg : ∀ a b : Fin (m + 2), a ≤ b → a.castSucc ≠ i → b.succ ≠ i →
      X.δ a (g b.succ) = X.δ b (g a.castSucc)) :
    ∃ s : X _⦋m + 2⦌, ∀ j, j ≠ i → X.δ j s = g j := by
  obtain ⟨σ₀, h⟩ := exists_hornMap i g hg
  obtain ⟨s, hs⟩ := Quasicategory.hornFilling h₀ h₁ σ₀
  exact ⟨SSet.yonedaEquiv s, fun j hj => (δ_eq_hornFace hs.symm j hj).trans
    ((congrArg SSet.yonedaEquiv (h j hj)).trans (Equiv.apply_symm_apply _ _))⟩

namespace UnderAlong

variable {G : A ⟶ X} {c : X _⦋0⦌} {n : ℕ}

/-- A map from a boundary extends if its simplices of `A` do. -/
theorem exists_extension_of_base (hX : ∀ σ : (∂Δ[n + 2] : SSet.{u}) ⟶ X, ∃ τ : Δ[n + 2] ⟶ X,
    ∂Δ[n + 2].ι ≫ τ = σ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ UnderAlong G c) (t : A _⦋n + 1⦌)
    (ht : ∀ i : Fin (n + 2), A.δ i t = base (boundaryFace σ i)) :
    ∃ τ : Δ[n + 1] ⟶ UnderAlong G c, ∂Δ[n + 1].ι ≫ τ = σ := by
  obtain ⟨ρ, hρ⟩ := exists_boundaryFace_eq (X := X)
    (Fin.cases (G.app _ t) fun i => leg (boundaryFace σ i)) fun a b hab => by
      induction a using Fin.cases with
      | zero =>
        exact (δ_zero_leg _).trans ((congrArg (G.app _) (ht b).symm).trans
          (SSet.δ_naturality_apply G b t))
      | succ a =>
        obtain ⟨b, rfl⟩ := b.eq_succ_of_ne_zero (Fin.ne_zero_of_lt ((Fin.succ_pos a).trans_le hab))
        exact δ_leg_boundaryFace σ (Fin.succ_le_succ_iff.1 hab)
  obtain ⟨T, hT⟩ := hX ρ
  have h := (boundary_ι_comp_eq_iff _ _).1 hT
  exact exists_extension σ t (SSet.yonedaEquiv T) ht ((h 0).trans (hρ 0)) fun i =>
    (h i.succ).trans (hρ i.succ)

end UnderAlong

/-- The conditions on the simplices of dimension at most three for an arrow `e` from an object to
the image of `x` under the functions `φ` to be universal. -/
structure IsUniversalOnSimplices {A : SSet.{u}} {X : SSet.{v}} (φ : ∀ n, A _⦋n⦌ → X _⦋n⦌)
    (x : A _⦋0⦌) (e : X _⦋1⦌) : Prop where
  exists_triangle {y : A _⦋0⦌} {f : X _⦋1⦌} (h₀ : X.δ 0 f = φ 0 y) (h₁ : X.δ 1 f = X.δ 1 e) :
    ∃ (g : A _⦋1⦌) (t : X _⦋2⦌), A.δ 0 g = y ∧ A.δ 1 g = x ∧
      X.δ 0 t = φ 1 g ∧ X.δ 1 t = f ∧ X.δ 2 t = e
  exists_tetrahedron {g₀ g₁ g₂ : A _⦋1⦌} {t₁ t₂ t₃ : X _⦋2⦌} (hx₁ : A.δ 1 g₁ = x)
    (hx₂ : A.δ 1 g₂ = x) (h₀₀ : A.δ 0 g₁ = A.δ 0 g₀) (h₁₀ : A.δ 0 g₂ = A.δ 1 g₀)
    (h₁ : X.δ 0 t₁ = φ 1 g₀) (h₂ : X.δ 0 t₂ = φ 1 g₁) (h₃ : X.δ 0 t₃ = φ 1 g₂)
    (h₁₂ : X.δ 1 t₂ = X.δ 1 t₁) (h₁₃ : X.δ 1 t₃ = X.δ 2 t₁) (he₂ : X.δ 2 t₂ = e)
    (he₃ : X.δ 2 t₃ = e) :
    ∃ (t : A _⦋2⦌) (T : X _⦋3⦌), A.δ 0 t = g₀ ∧ A.δ 1 t = g₁ ∧ A.δ 2 t = g₂ ∧
      X.δ 0 T = φ 2 t ∧ X.δ 1 T = t₁ ∧ X.δ 2 T = t₂ ∧ X.δ 3 T = t₃
  ext_triangle {t t' : A _⦋2⦌} {T T' : X _⦋3⦌} (hx : A.δ 1 (A.δ 2 t) = x)
    (he : X.δ 2 (X.δ 3 T) = e) (h : ∀ i, A.δ i t = A.δ i t') (h₀ : X.δ 0 T = φ 2 t)
    (h₀' : X.δ 0 T' = φ 2 t') (hT : ∀ i : Fin 3, X.δ i.succ T = X.δ i.succ T') : t = t'

open UnderAlong in
/-- **A criterion for universal arrows.** -/
theorem IsUniversalOnSimplices.isUniversalArrow [Quasicategory A] [Quasicategory X]
    (hA : FillsBoundaries A) (hX : FillsBoundaries X) {G : A ⟶ X} {c : X _⦋0⦌} {x : A _⦋0⦌}
    {e : Edge c (G.app _ x)} (h : IsUniversalOnSimplices (fun _ => G.app _) x e.edge) :
    IsUniversalArrow G e := by
  obtain ⟨v, hv, hv'⟩ := exists_eq (G := G) (c := c) x e.edge e.tgt_eq (map_const_zero_edge e)
  refine UnderAlong.isUniversalArrow hv hv' ?_
  intro n σ hσ
  match n with
  | 0 =>
    have h₀ : boundaryFace σ 1 = v := by
      refine Eq.trans ?_ hσ
      exact (yonedaEquiv_zero _).trans (congrArg (σ.app _) (boundary_ι_app_vertex 0 1 0))
    obtain ⟨g, t, hy, hx, ht₀, ht₁, ht₂⟩ := h.exists_triangle (δ_zero_leg (boundaryFace σ 0))
      ((δ_one_leg (boundaryFace σ 0)).trans e.src_eq.symm)
    refine exists_extension σ g t (fun i => ?_) ht₀ fun i => ?_
    · fin_cases i
      · exact hy
      · exact hx.trans (hv.symm.trans (congrArg base h₀.symm))
    · fin_cases i
      · exact ht₁
      · exact ht₂.trans (hv'.symm.trans (congrArg leg h₀.symm))
  | 1 =>
    have hF : ∀ i : Fin 2, (UnderAlong G c).δ 1 (boundaryFace σ i.succ) = v := fun i =>
      (map_const_zero_edge (.mk' _)).symm.trans ((map_boundaryFace_succ σ i).trans hσ)
    have hb : ∀ s : (UnderAlong G c) _⦋1⦌, ∀ i, A.δ i (base s) = base ((UnderAlong G c).δ i s) :=
      fun s i => (SSet.δ_naturality_apply (pullback.snd (sliceUnderVertexForget c) G) i s).symm
    have h₀₁ : (UnderAlong G c).δ 0 (boundaryFace σ 1) = (UnderAlong G c).δ 0 (boundaryFace σ 0) :=
      δ_boundaryFace σ (a := 0) (b := 0) le_rfl
    have h₀₂ : (UnderAlong G c).δ 0 (boundaryFace σ 2) = (UnderAlong G c).δ 1 (boundaryFace σ 0) :=
      δ_boundaryFace σ (a := 0) (b := 1) (by decide)
    obtain ⟨t, T, ht₀, ht₁, ht₂, hT₀, hT₁, hT₂, hT₃⟩ := h.exists_tetrahedron
      ((hb _ 1).trans ((congrArg base (hF 0)).trans hv))
      ((hb _ 1).trans ((congrArg base (hF 1)).trans hv))
      ((hb _ 0).trans ((congrArg base h₀₁).trans (hb _ 0).symm))
      ((hb _ 0).trans ((congrArg base h₀₂).trans (hb _ 1).symm))
      (δ_zero_leg (boundaryFace σ 0)) (δ_zero_leg (boundaryFace σ 1))
      (δ_zero_leg (boundaryFace σ 2))
      ((δ_succ_leg _ 0).trans ((congrArg leg h₀₁).trans (δ_succ_leg _ 0).symm))
      ((δ_succ_leg _ 0).trans ((congrArg leg h₀₂).trans (δ_succ_leg _ 1).symm))
      ((δ_succ_leg _ 1).trans ((congrArg leg (hF 0)).trans hv'))
      ((δ_succ_leg _ 1).trans ((congrArg leg (hF 1)).trans hv'))
    refine exists_extension σ t T (fun i => ?_) hT₀ fun i => ?_
    · fin_cases i
      · exact ht₀
      · exact ht₁
      · exact ht₂
    · fin_cases i
      · exact hT₁
      · exact hT₂
      · exact hT₃
  | 2 =>
    let a : Fin 4 → A _⦋2⦌ := fun i => base (boundaryFace σ i)
    let b : Fin 4 → X _⦋3⦌ := fun i => leg (boundaryFace σ i)
    have ha : ∀ {i j : Fin 3}, i ≤ j → A.δ i (a j.succ) = A.δ j (a i.castSucc) := fun {i j} h =>
      (SSet.δ_naturality_apply (pullback.snd (sliceUnderVertexForget c) G) i _).symm.trans
        ((congrArg base (δ_boundaryFace σ h)).trans
          (SSet.δ_naturality_apply (pullback.snd (sliceUnderVertexForget c) G) j _))
    obtain ⟨R, hR⟩ := exists_simplex_of_innerHorn (i := (1 : Fin 4)) (by decide) (by decide) a
      fun i j h _ _ => ha h
    obtain ⟨W, hW⟩ := exists_simplex_of_innerHorn (i := (2 : Fin 5)) (by decide) (by decide)
      (Fin.cases (G.app _ R) b) fun i j h hi hj => by
        induction i using Fin.cases with
        | zero =>
          exact (δ_zero_leg _).trans ((congrArg (G.app _)
            (hR j fun h => hj (by rw [h]; rfl)).symm).trans (SSet.δ_naturality_apply G j R))
        | succ i =>
          obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt ((Fin.succ_pos i).trans_le h))
          exact δ_leg_boundaryFace σ (Fin.succ_le_succ_iff.1 h)
    have hF : (UnderAlong G c).δ 1 ((UnderAlong G c).δ 2 (boundaryFace σ 1)) = v :=
      (δ_one_δ_two _).trans ((map_boundaryFace_succ σ 0).trans hσ)
    have h₁ : a 1 = A.δ 1 R := by
      refine h.ext_triangle (T := b 1) (T' := X.δ 2 W) ?_ ?_ (fun i => ?_) (δ_zero_leg _) ?_
        fun i => ?_
      · refine Eq.trans ?_ ((congrArg base hF).trans hv)
        refine (congrArg (A.δ 1) (SSet.δ_naturality_apply
          (pullback.snd (sliceUnderVertexForget c) G) 2 _).symm).trans ?_
        exact (SSet.δ_naturality_apply (pullback.snd (sliceUnderVertexForget c) G) 1 _).symm
      · exact (congrArg (X.δ 2) (δ_succ_leg _ 2)).trans ((δ_succ_leg _ 1).trans
          ((congrArg leg hF).trans hv'))
      · fin_cases i
        · exact (ha (i := 0) (j := 0) le_rfl).trans
            ((congrArg (A.δ 0) (hR 0 (by decide))).symm.trans
              (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl R).symm)
        · exact (ha (i := 1) (j := 1) le_rfl).symm.trans
            ((congrArg (A.δ 1) (hR 2 (by decide))).symm.trans
              (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl R))
        · exact (ha (i := 1) (j := 2) (by decide)).symm.trans
            ((congrArg (A.δ 1) (hR 3 (by decide))).symm.trans
              (SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) R))
      · exact (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) W).trans
          ((congrArg (X.δ 1) (hW 0 (by decide))).trans (SSet.δ_naturality_apply G 1 R).symm)
      · fin_cases i
        · exact (δ_leg_boundaryFace σ (a := 0) (b := 0) le_rfl).trans
            ((congrArg (X.δ 1) (hW 1 (by decide))).symm.trans
              (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl W).symm)
        · exact (δ_leg_boundaryFace σ (a := 1) (b := 1) le_rfl).symm.trans
            ((congrArg (X.δ 2) (hW 3 (by decide))).symm.trans
              (SSet.δ_comp_δ_apply (i := 2) (j := 2) le_rfl W))
        · exact (δ_leg_boundaryFace σ (a := 1) (b := 2) (by decide)).symm.trans
            ((congrArg (X.δ 2) (hW 4 (by decide))).symm.trans
              (SSet.δ_comp_δ_apply (i := 2) (j := 3) (by decide) W))
    refine exists_extension_of_base (hX _ le_rfl) σ R fun i => ?_
    by_cases hi : i = 1
    · subst hi
      exact h₁.symm
    · exact hR i hi
  | n + 3 =>
    obtain ⟨t, ht⟩ := hA _ (by omega) (σ ≫ pullback.snd _ _)
    exact exists_extension_of_base (hX _ (by omega)) σ (SSet.yonedaEquiv t) fun i =>
      ((boundary_ι_comp_eq_iff _ _).1 ht i).trans (boundaryFace_comp_snd σ i)

end ComparisonTheorems.TCPresentation
