import Canon.Bridge.Proofs.TensorCat.TC.Universe.HomotopyPullback.FibreComparison
import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.InvertibleSimplices

/-!
# Homotopy fibre products of Kan complexes

Maps into them are determined by their two components and their families of paths. They are Kan
complexes: a horn in one is filled in both factors and the family of paths extends along an
anodyne pushout-product.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- Fill a map on a horn into a Kan complex. -/
theorem exists_horn_extension {m : ℕ} (i : Fin (m + 2)) (u : (Λ[m + 1, i] : SSet.{u}) ⟶ X) :
    ∃ v : Δ[m + 1] ⟶ X, Λ[m + 1, i].ι ≫ v = u := by
  obtain ⟨v, hv⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex
    (SSet.horn.IsCompatible.of_hom u)
  refine ⟨v, SSet.horn.hom_ext' fun j hj ↦ ?_⟩
  rw [SSet.horn.ι_ι_assoc, hv j hj]

/-- A family of paths over a horn extends over the simplex, with the ends prescribed. -/
theorem exists_path_extension {m : ℕ} (i : Fin (m + 2)) (p₀ p₁ : Δ[m + 1] ⟶ Z)
    (H : (Λ[m + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ Z) (hH₀ : SSet.ι₀ ≫ H = Λ[m + 1, i].ι ≫ p₀)
    (hH₁ : SSet.ι₁ ≫ H = Λ[m + 1, i].ι ≫ p₁) :
    ∃ G : Δ[m + 1] ⊗ Δ[1] ⟶ Z, SSet.ι₀ ≫ G = p₀ ∧ SSet.ι₁ ≫ G = p₁ ∧
      Λ[m + 1, i].ι ▷ Δ[1] ≫ G = H := by
  classical
  let D : ((Δ[m + 1] : SSet.{u}) ⊗ Δ[1]).Subcomplex := Λ[m + 1, i].unionProd ∂Δ[1]
  have h₀ : ∀ (l : SimplexCategoryᵒᵖ) (x : (Λ[m + 1, i] : SSet.{u}).obj l)
      (w : (Δ[1] : SSet.{u}).obj l), (∀ j, SSet.stdSimplex.asOrderHom w j = 0) →
      H.app l (x, w) = p₀.app l x.1 := by
    intro l x w hw
    have hwe : w = (SSet.const (X := Δ[m + 1]) (SSet.stdSimplex.obj₀Equiv.symm
        (0 : Fin 2))).app l x.1 :=
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j ↦ hw j)))
    rw [hwe]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ l) x
  have h₁ : ∀ (l : SimplexCategoryᵒᵖ) (x : (Λ[m + 1, i] : SSet.{u}).obj l)
      (w : (Δ[1] : SSet.{u}).obj l), (∀ j, SSet.stdSimplex.asOrderHom w j = 1) →
      H.app l (x, w) = p₁.app l x.1 := by
    intro l x w hw
    have hwe : w = (SSet.const (X := Δ[m + 1]) (SSet.stdSimplex.obj₀Equiv.symm
        (1 : Fin 2))).app l x.1 :=
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j ↦ hw j)))
    rw [hwe]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ l) x
  have dichotomy : ∀ {l : SimplexCategoryᵒᵖ} (z : (D : SSet.{u}).obj l),
      z.1.1 ∉ Λ[m + 1, i].obj l →
      (∀ j, SSet.stdSimplex.asOrderHom z.1.2 j = 0) ∨
        ∀ j, SSet.stdSimplex.asOrderHom z.1.2 j = 1 := by
    intro l z hz
    have hw : z.1.2 ∈ ∂Δ[1].obj l := (z.2).resolve_right (fun h ↦ hz h.1) |>.2
    simp only [SSet.boundary, Set.mem_ofPred_eq, Function.Surjective, not_forall, not_exists] at hw
    obtain ⟨c, hc⟩ := hw
    fin_cases c
    · exact Or.inr fun j ↦ Fin.eq_one_of_ne_zero _ (hc j)
    · exact Or.inl fun j ↦ by
        by_contra h
        exact hc j (Fin.eq_one_of_ne_zero _ h)
  let val : ∀ l, (D : SSet.{u}).obj l → Z.obj l := fun l z ↦
    if hx : z.1.1 ∈ Λ[m + 1, i].obj l then H.app l (⟨z.1.1, hx⟩, z.1.2)
    else if ∀ j, SSet.stdSimplex.asOrderHom z.1.2 j = 0 then p₀.app l z.1.1
    else p₁.app l z.1.1
  have val₀ : ∀ {l} (z : (D : SSet.{u}).obj l),
      (∀ j, SSet.stdSimplex.asOrderHom z.1.2 j = 0) → val l z = p₀.app l z.1.1 := by
    intro l z hw
    by_cases hx : z.1.1 ∈ Λ[m + 1, i].obj l
    · exact (dif_pos hx).trans (h₀ l ⟨_, hx⟩ _ hw)
    · exact (dif_neg hx).trans (if_pos hw)
  have val₁ : ∀ {l} (z : (D : SSet.{u}).obj l),
      (∀ j, SSet.stdSimplex.asOrderHom z.1.2 j = 1) → val l z = p₁.app l z.1.1 := by
    intro l z hw
    by_cases hx : z.1.1 ∈ Λ[m + 1, i].obj l
    · exact (dif_pos hx).trans (h₁ l ⟨_, hx⟩ _ hw)
    · refine (dif_neg hx).trans (if_neg fun h ↦ ?_)
      exact absurd ((h 0).symm.trans (hw 0)) (by decide)
  let w : (D : SSet.{u}) ⟶ Z :=
    { app := fun l ↦ ↾val l
      naturality := fun l l' r ↦ by
        ext z
        change val l' ((D : SSet.{u}).map r z) = Z.map r (val l z)
        by_cases hx : z.1.1 ∈ Λ[m + 1, i].obj l
        · refine (dif_pos (Λ[m + 1, i].map r hx)).trans (Eq.trans ?_
            (congrArg _ (dif_pos hx).symm))
          exact NatTrans.naturality_apply H r
            (Prod.mk (⟨z.1.1, hx⟩ : (Λ[m + 1, i] : SSet.{u}).obj l) z.1.2 : _ × _)
        · rcases dichotomy z hx with hw | hw
          · refine (val₀ ((D : SSet.{u}).map r z) fun j ↦ hw _).trans
              (Eq.trans ?_ (congrArg _ (val₀ z hw).symm))
            exact NatTrans.naturality_apply p₀ r z.1.1
          · refine (val₁ ((D : SSet.{u}).map r z) fun j ↦ hw _).trans
              (Eq.trans ?_ (congrArg _ (val₁ z hw).symm))
            exact NatTrans.naturality_apply p₁ r z.1.1 }
  have hA : SSet.anodyneExtensions D.ι :=
    SSet.anodyneExtensions_unionProd_ι' _ _ (SSet.anodyneExtensions.horn_ι i)
  let t := Limits.terminal.from Z
  have hp : SSet.modelCategoryQuillen.J.rlp t :=
    (SSet.modelCategoryQuillen.fibration_iff t).1 ((isFibrant_iff Z).1 inferInstance)
  have := hA t hp
  have sq : CommSq w D.ι t (Limits.terminal.from _) := ⟨Limits.terminal.hom_ext _ _⟩
  have hG : D.ι ≫ sq.lift = w := sq.fac_left
  have hD : ∀ {l} (z : (D : SSet.{u}).obj l), sq.lift.app l z.1 = val l z :=
    fun {l} z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hG l) z
  have e₀ : SSet.ι₀ ≫ sq.lift = p₀ := by
    ext l x
    refine (hD ⟨(x, _), Or.inl ⟨trivial, ?_⟩⟩).trans (val₀ _ fun j ↦ rfl)
    simp only [SSet.boundary]
    intro hs
    obtain ⟨j, hj⟩ := hs (1 : Fin 2)
    exact absurd hj (show ¬ ((0 : Fin 2) = 1) by decide)
  have e₁ : SSet.ι₁ ≫ sq.lift = p₁ := by
    ext l x
    refine (hD ⟨(x, _), Or.inl ⟨trivial, ?_⟩⟩).trans (val₁ _ fun j ↦ rfl)
    simp only [SSet.boundary]
    intro hs
    obtain ⟨j, hj⟩ := hs (0 : Fin 2)
    exact absurd hj (show ¬ ((1 : Fin 2) = 0) by decide)
  refine ⟨sq.lift, e₀, e₁, ?_⟩
  ext l x
  exact (hD ⟨(x.1.1, x.2), Or.inr ⟨x.1.2, trivial⟩⟩).trans (dif_pos x.1.2)

omit [SSet.KanComplex X] [SSet.KanComplex Y] in
/-- The tautological family of paths at a simplex is its family of paths. -/
theorem whiskerRight_hofibEval (f : X ⟶ Z) (g : Y ⟶ Z) {l : SimplexCategoryᵒᵖ}
    (s : (homotopyFiberProduct f g).obj l) :
    SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ hofibEval f g = s.path := by
  apply SSet.hom_ext; intro l'
  ext ⟨r, q⟩
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv.symm_apply_apply _).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _)
  change lift (𝟙 _) (SSet.yonedaEquiv.symm q) ≫
    ((homotopyFiberProduct f g).map (SSet.stdSimplex.objEquiv r).op s).path = _
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.path) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · apply SSet.yonedaEquiv.injective
    rfl
  · apply SSet.yonedaEquiv.injective
    rfl

omit [SSet.KanComplex X] [SSet.KanComplex Y] in
/-- Maps into a homotopy fibre product are equal when their two components and their families of
paths are. -/
theorem hofib_hom_ext {B : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {s t : B ⟶ homotopyFiberProduct f g} (h₀ : s ≫ hofibSource f g = t ≫ hofibSource f g)
    (h₁ : s ≫ hofibTarget f g = t ≫ hofibTarget f g)
    (h : s ▷ Δ[1] ≫ hofibEval f g = t ▷ Δ[1] ≫ hofibEval f g) : s = t := by
  have path : ∀ (w : B ⟶ homotopyFiberProduct f g) l (b : B.obj l),
      (w.app l b).path = SSet.yonedaEquiv.symm b ▷ Δ[1] ≫ w ▷ Δ[1] ≫ hofibEval f g :=
    fun w l b ↦ by
      rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp, whiskerRight_hofibEval]
  exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ HomotopyFiberProductSimplex.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ l) b)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) b)
    ((path s l b).trans ((congrArg (_ ≫ ·) h).trans (path t l b).symm))

omit [SSet.KanComplex X] [SSet.KanComplex Y] in
/-- The tautological path of a map into a homotopy fibre product is its family of paths. -/
theorem toFiberProduct_whiskerRight_hofibEval {B : SSet.{u}} {f : X ⟶ Z}
    {g : Y ⟶ Z} (x : B ⟶ X) (y : B ⟶ Y) (γ : B ⊗ Δ[1] ⟶ Z)
    (h₀ : SSet.ι₀ ≫ γ = x ≫ f) (h₁ : SSet.ι₁ ≫ γ = y ≫ g) :
    toFiberProduct x y γ h₀ h₁ ▷ Δ[1] ≫ hofibEval f g = γ := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨b, e⟩ ↦ ?_
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv.symm_apply_apply _).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ γ))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp]
    rfl
  · rw [Category.assoc, whiskerRight_snd, lift_snd]
    rfl

/-- A homotopy fibre product of Kan complexes is a Kan complex. -/
theorem kanComplex_homotopyFiberProduct (f : X ⟶ Z) (g : Y ⟶ Z) :
    SSet.KanComplex (homotopyFiberProduct f g) := by
  rw [SSet.KanComplex.iff]
  intro m i φ hφ
  obtain ⟨u, hu⟩ : ∃ u : (Λ[m + 1, i] : SSet.{u}) ⟶ homotopyFiberProduct f g,
      ∀ j hj, SSet.horn.ι i j hj ≫ u = φ j hj := ⟨hφ.desc, hφ.ι_desc⟩
  obtain ⟨a, ha⟩ := exists_horn_extension i (u ≫ hofibSource f g)
  obtain ⟨b, hb⟩ := exists_horn_extension i (u ≫ hofibTarget f g)
  obtain ⟨G, e₀, e₁, hH⟩ := exists_path_extension i (a ≫ f) (b ≫ g)
    (u ▷ Δ[1] ≫ hofibEval f g)
    (by rw [SSet.ι₀_comp_assoc, ι₀_hofibEval, ← Category.assoc, ← ha, Category.assoc])
    (by rw [SSet.ι₁_comp_assoc, ι₁_hofibEval, ← Category.assoc, ← hb, Category.assoc])
  refine ⟨toFiberProduct a b G e₀ e₁, fun j hj ↦ ?_⟩
  rw [← hu j hj]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have hδ : (SSet.stdSimplex.δ j).app l x = Λ[m + 1, i].ι.app l ((SSet.horn.ι i j hj).app l x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.horn.ι_ι i j hj) l) x).symm
  change (toFiberProduct a b G e₀ e₁).app l ((SSet.stdSimplex.δ j).app l x) =
    u.app l ((SSet.horn.ι i j hj).app l x)
  rw [hδ]
  generalize (SSet.horn.ι i j hj).app l x = y
  refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha l) y
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb l) y
  · refine Eq.trans ?_ (whiskerRight_hofibEval f g (u.app l y))
    change SSet.yonedaEquiv.symm (Λ[m + 1, i].ι.app l y) ▷ Δ[1] ≫ G = _
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, comp_whiskerRight,
      comp_whiskerRight, Category.assoc, Category.assoc, hH]

end Canon
