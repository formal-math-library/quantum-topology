import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

universe u

namespace CosmosBasicSanity

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
open scoped SSet.modelCategoryQuillen

/-- The identity of the constant simplicial set `K(S)` on a type `S` (the discrete ∞-groupoid with
vertex set `S`; for `S = Bool`, two points in two components) is an ∞-groupoid core of `K(S)`,
in `SSet` and, `K(S)` being a quasi-category, in the ∞-cosmos of quasi-categories `QCat`: every
`Fun(X, K(S))` is a Kan complex, and every simplex of `Fun(G, K(S))` is constant along its
simplex, so `core Fun(G, K(S))` is all of `Fun(G, K(S))`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 12.1.14.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.2.6; Riehl–Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835, 4.1.1; Riehl–Verity, The comprehension construction,
arXiv:1706.10023, 5.2.
Catalogue: ht-def-groupoid-core-of-an-1-category. -/
theorem isGroupoidCore_id_const (S : Type u) :
    IsGroupoidCore (C := SSet.{u}) (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj S)) ∧
      SSet.Quasicategory ((Functor.const SimplexCategoryᵒᵖ).obj S) ∧
      ∀ h : SSet.Quasicategory ((Functor.const SimplexCategoryᵒᵖ).obj S),
        IsGroupoidCore (𝟙 (⟨(Functor.const SimplexCategoryᵒᵖ).obj S, h⟩ : SSet.QCat.{u})) := by
  have happ : ∀ {m : ℕ} (g : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S)
      (k : SimplexCategoryᵒᵖ) (y : (Δ[m] : SSet.{u}).obj k), g.app k y = SSet.yonedaEquiv g := by
    intro m g k y
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
    rfl
  have hKan : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) := by
    rw [SSet.KanComplex.iff]
    intro n i f hf
    have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
        SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
      obtain _ | n := n
      · intro j k hj hk
        obtain rfl : j = k := by omega
        rfl
      · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
            SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
          simp only [NatTrans.comp_app_apply] at h
          rwa [happ, happ] at h
        intro j k hj hk
        rcases lt_trichotomy j k with h | rfl | h
        · exact hlt j k hj hk h
        · rfl
        · exact (hlt k j hk hj h).symm
    let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
    have hj₀ : j₀ ≠ i := by
      simp only [j₀]; split_ifs with h
      · rw [h]; exact Fin.zero_ne_one.symm
      · exact Ne.symm h
    let x : S := SSet.yonedaEquiv (f j₀ hj₀)
    refine ⟨(SSet.yonedaEquiv (X := (Functor.const SimplexCategoryᵒᵖ).obj S)
      (n := ⦋n + 1⦌)).symm x, fun j hj ↦ ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [← happ (SSet.stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
      NatTrans.comp_app_apply, happ, Equiv.apply_symm_apply, key]
  suffices main : ∀ G : SSet.{u},
      ∃ c : sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S) ⟶
        (SSet.coherentCore (sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S))).toSSet,
        c ≫ (SSet.coherentCore (sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S))).ι = 𝟙 _ ∧
          IsHoEquivalence (C := SSet.{u}) c by
    refine ⟨⟨fun X ↦ inferInstanceAs (SSet.KanComplex ((ihom X).obj _)), fun G _ ↦ ?_⟩,
      inferInstance, fun h ↦ ⟨fun X ↦ inferInstanceAs (SSet.KanComplex ((ihom X.obj).obj _)),
        fun G _ ↦ ?_⟩⟩
    · simp only [eHomWhiskerLeft_id]
      exact main G
    · obtain ⟨c, hc, he⟩ := main G.obj
      refine ⟨c, hc.trans ?_, he⟩
      exact (eHomWhiskerLeft_id (V := SSet.{u}) G
        (⟨(Functor.const SimplexCategoryᵒᵖ).obj S, h⟩ : SSet.QCat.{u})).symm
  intro G
  have hvert : ∀ {n m : SimplexCategoryᵒᵖ}
      (τ : (G.functorHom ((Functor.const SimplexCategoryᵒᵖ).obj S)).obj n) (f : n ⟶ m)
      (x : G.obj m) (φ : m ⟶ op ⦋0⦌), τ.app m f x = τ.app _ (f ≫ φ) (G.map φ x) := by
    intro n m τ f x φ
    exact (ConcreteCategory.congr_hom (τ.naturality φ f) x).symm
  have hpt : ∀ {n : SimplexCategoryᵒᵖ}
      (τ : (G.functorHom ((Functor.const SimplexCategoryᵒᵖ).obj S)).obj n)
      (a b : n ⟶ op ⦋0⦌), a.unop.toOrderHom 0 ≤ b.unop.toOrderHom 0 →
      ∀ y : G.obj (op ⦋0⦌), τ.app _ a y = τ.app _ b y := by
    intro n τ a b hab y
    let g : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe _ _ hab
    have ha : g.op ≫ (SimplexCategory.δ 1).op = a := by
      apply Quiver.Hom.unop_inj
      ext j
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      rfl
    have hb : g.op ≫ (SimplexCategory.δ 0).op = b := by
      apply Quiver.Hom.unop_inj
      ext j
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      rfl
    have hσ₁ : (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _ :=
      SimplexCategory.δ_comp_σ_succ (i := 0)
    have hσ₀ : (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _ :=
      SimplexCategory.δ_comp_σ_self (i := 0)
    have hy₁ : G.map (SimplexCategory.δ 1).op (G.map (SimplexCategory.σ 0).op y) = y := by
      rw [← Functor.map_comp_apply, ← op_comp, hσ₁, op_id, Functor.map_id_apply]
    have hy₀ : G.map (SimplexCategory.δ 0).op (G.map (SimplexCategory.σ 0).op y) = y := by
      rw [← Functor.map_comp_apply, ← op_comp, hσ₀, op_id, Functor.map_id_apply]
    have e₁ := hvert τ g.op (G.map (SimplexCategory.σ 0).op y) (SimplexCategory.δ 1).op
    have e₀ := hvert τ g.op (G.map (SimplexCategory.σ 0).op y) (SimplexCategory.δ 0).op
    rw [ha, hy₁] at e₁
    rw [hb, hy₀] at e₀
    exact e₁.symm.trans e₀
  have hind : ∀ {n m : SimplexCategoryᵒᵖ}
      (τ : (G.functorHom ((Functor.const SimplexCategoryᵒᵖ).obj S)).obj n) (f f' : n ⟶ m)
      (x : G.obj m), τ.app m f x = τ.app m f' x := by
    intro n m τ f f' x
    let φ : m ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ m.unop 0).op
    rw [hvert τ f x φ, hvert τ f' x φ]
    rcases le_total ((f ≫ φ).unop.toOrderHom 0) ((f' ≫ φ).unop.toOrderHom 0) with h | h
    · exact hpt τ _ _ h _
    · exact (hpt τ _ _ h _).symm
  have hle : SSet.Subcomplex.range (𝟙 (sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S))) ≤
      SSet.coherentCore (sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S)) := by
    rintro n _ ⟨σ, rfl⟩ e
    refine ⟨SSet.const ((sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        ((sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S)).map e.op σ)), ?_⟩
    refine Functor.functorHom_ext fun m f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact hind ((sHom G ((Functor.const SimplexCategoryᵒᵖ).obj S)).map e.op σ)
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ f) f x
  refine ⟨SSet.Subcomplex.lift _ hle, SSet.Subcomplex.lift_ι _ _,
    isHoEquivalence_of_comp_eq _ (SSet.Subcomplex.ι _) (SSet.Subcomplex.lift_ι _ _) ?_⟩
  exact (cancel_mono (SSet.Subcomplex.ι _)).1 (by
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, Category.id_comp])

end CosmosBasicSanity
