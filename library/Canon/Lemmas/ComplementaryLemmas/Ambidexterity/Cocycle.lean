import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Comparison
import Canon.Lemmas.InfinityCat.CartesianEdgeDual

/-!
# The comparisons of the pullback functors are associative

Let `q : C ⟶ X` be an inner fibration over a quasicategory.  A 3-simplex of `X` gives two ways to
compare the pullback functor of its long edge with the composite of those of its three short edges.
They agree.

## Main results

* `ComplementaryLemmas.isCompositeOver_exchange`: a homotopy of functors is natural.
* `ComplementaryLemmas.IsPullbackComparison.cocycle`: the comparisons are associative.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace ComplementaryLemmas

section Families

variable {C X K L : SSet.{u}} {q : C ⟶ X}

/-- The map that sends the first edge of a triangle to the start. -/
theorem comp_δ_two_σ_zero {M : SSet.{u}} (v : M ⟶ Δ[1]) :
    v ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [show stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.{u}.σ (0 : Fin 2) = _ from
    CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide),
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (v ≫ _)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
  rfl

/-- The map that sends the last edge of a triangle to the end. -/
theorem comp_δ_zero_σ_one {M : SSet.{u}} (v : M ⟶ Δ[1]) :
    v ≫ stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [show stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.{u}.σ (1 : Fin 2) = _ from
    CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide),
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (v ≫ _)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
  rfl

/-- A homotopy `Γ` of maps of `L`, applied to the two ends of a homotopy `w` of maps to `L`: both ways
around the square are composites, over the two degenerate 2-simplices on the edge below `Γ`. -/
theorem isCompositeOver_exchange {a : X _⦋1⦌} {Γ : L ⊗ Δ[1] ⟶ C}
    (hΓ : Γ ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm a) (w : K ⊗ Δ[1] ⟶ L) :
    IsCompositeOver q (X.σ 0 a) (w ≫ ι₀ ≫ Γ) ((ι₁ ≫ w) ▷ Δ[1] ≫ Γ) (lift w (snd _ _) ≫ Γ) ∧
      IsCompositeOver q (X.σ 1 a) ((ι₀ ≫ w) ▷ Δ[1] ≫ Γ) (w ≫ ι₁ ≫ Γ) (lift w (snd _ _) ≫ Γ) := by
  have hδ (i : Fin 3) (j k : Fin 2) :
      K ◁ stdSimplex.δ i ≫ lift (K ◁ stdSimplex.σ j ≫ w) (snd _ _ ≫ stdSimplex.σ k) =
        lift (lift (fst _ _) (snd _ _ ≫ stdSimplex.δ i ≫ stdSimplex.σ j) ≫ w)
          (snd _ _ ≫ stdSimplex.δ i ≫ stdSimplex.σ k) := by
    rw [comp_lift, whiskerLeft_snd_assoc, ← Category.assoc]
    congr 2
  have h₀ : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.{u}.σ (1 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (1 : Fin 2))
  have h₁ : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.{u}.σ (1 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self stdSimplex (i := (1 : Fin 2))
  have h₂ : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.{u}.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (0 : Fin 2))
  have h₃ : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.{u}.σ (0 : Fin 2) = 𝟙 _ :=
    CosimplicialObject.δ_comp_σ_self stdSimplex (i := (0 : Fin 2))
  have hs : lift w (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = w ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      rw [lift_snd, Category.assoc, ι₀_snd, comp_const])
  have he : lift w (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = w ≫ ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      rw [lift_snd, Category.assoc, ι₁_snd, comp_const])
  have hs' : lift (fst K Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = fst _ _ ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      rw [lift_snd, Category.assoc, ι₀_snd, comp_const])
  have he' : lift (fst K Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = fst _ _ ≫ ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      rw [lift_snd, Category.assoc, ι₁_snd, comp_const])
  have hw (v : K ⟶ L) : lift (fst K Δ[1] ≫ v) (snd _ _) = v ▷ Δ[1] :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  constructor
  · refine ⟨lift (K ◁ stdSimplex.σ 1 ≫ w) (snd _ _ ≫ stdSimplex.σ 0) ≫ Γ, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, hΓ, lift_snd_assoc, Category.assoc, stdSimplex.σ_comp_yonedaEquiv_symm]
    · rw [reassoc_of% hδ, h₀, comp_δ_two_σ_zero, Category.comp_id, lift_fst_snd, Category.id_comp,
        reassoc_of% hs]
    · rw [reassoc_of% hδ, h₃, comp_δ_zero_σ_one, Category.comp_id, he', Category.assoc, hw]
    · rw [reassoc_of% hδ, h₁, h₂, Category.comp_id, lift_fst_snd, Category.id_comp]
  · refine ⟨lift (K ◁ stdSimplex.σ 0 ≫ w) (snd _ _ ≫ stdSimplex.σ 1) ≫ Γ, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, hΓ, lift_snd_assoc, Category.assoc, stdSimplex.σ_comp_yonedaEquiv_symm]
    · rw [reassoc_of% hδ, h₀, comp_δ_two_σ_zero, Category.comp_id, hs', Category.assoc, hw]
    · rw [reassoc_of% hδ, h₃, comp_δ_zero_σ_one, Category.comp_id, lift_fst_snd, Category.id_comp,
        reassoc_of% he]
    · rw [reassoc_of% hδ, h₁, h₂, Category.comp_id, lift_fst_snd, Category.id_comp]

/-- The components of a composite of homotopies with Cartesian components are Cartesian. -/
theorem IsCompositeOver.isCartesianEdge [Quasicategory X] (hq : InnerFibration q) {t : X _⦋2⦌}
    {a b c : K ⊗ Δ[1] ⟶ C} (h : IsCompositeOver q t a b c) (k : K _⦋0⦌)
    (ha : SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (hb : SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))) :
    SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)) := by
  obtain ⟨σ, -, rfl, rfl, rfl⟩ := h
  have hδ (i : Fin 3) : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) =
      C.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id]
  rw [hδ] at ha hb ⊢
  exact InfinityCat.IsCartesianEdge.long_of_triangle hq _ hb ha

end Families

section Cocycle

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatCocycle (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

open InfinityCat.TwoCells

/-- Postcomposition of a 2-morphism with a functor, on homotopies. -/
theorem isHomotopyClass_whiskerRight {A B D : QCat.{u}} {P Q : A ⟶ B} {φ : P ⟶ Q}
    {w : A.obj ⊗ Δ[1] ⟶ B.obj} (hw : IsHomotopyClass w φ.base) (k : B ⟶ D) :
    IsHomotopyClass (w ≫ k.hom) (Bicategory.whiskerRight φ k).base := by
  obtain ⟨h₀, h₁, rfl⟩ := (isHomotopyClass_iff _ _).1 hw
  exact (isHomotopyClass_iff _ _).2 ⟨by rw [← Category.assoc, h₀]; rfl,
    by rw [← Category.assoc, h₁]; rfl, (twoCell_whiskerRight _ _ _ _ _ _).symm⟩

/-- Precomposition of a 2-morphism with a functor, on homotopies. -/
theorem isHomotopyClass_whiskerLeft {A B D : QCat.{u}} {P Q : B ⟶ D} {φ : P ⟶ Q}
    {w : B.obj ⊗ Δ[1] ⟶ D.obj} (hw : IsHomotopyClass w φ.base) (k : A ⟶ B) :
    IsHomotopyClass (k.hom ▷ Δ[1] ≫ w) (Bicategory.whiskerLeft k φ).base := by
  obtain ⟨h₀, h₁, rfl⟩ := (isHomotopyClass_iff _ _).1 hw
  exact (isHomotopyClass_iff _ _).2 ⟨by rw [ι₀_comp_assoc, h₀]; rfl,
    by rw [ι₁_comp_assoc, h₁]; rfl, (whiskerLeft_twoCell _ _ _ _ _ _).symm⟩

/-- The associators of the homotopy 2-category do not change the homotopy of a 2-morphism. -/
theorem isHomotopyClass_comp_associator {A B D T : QCat.{u}} {P : A ⟶ T} {a : A ⟶ B} {b : B ⟶ D}
    {c : D ⟶ T} {φ : P ⟶ (a ≫ b) ≫ c} {w : A.obj ⊗ Δ[1] ⟶ T.obj} (hw : IsHomotopyClass w φ.base) :
    IsHomotopyClass w (φ ≫ (Bicategory.associator a b c).hom).base := by
  obtain ⟨h₀, h₁, rfl⟩ := (isHomotopyClass_iff _ _).1 hw
  exact (isHomotopyClass_iff _ _).2 ⟨h₀, h₁, (twoCell_comp_eqToHom _ _ _ (Category.assoc a b c) _).symm⟩

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] [Quasicategory X]

/-- **The comparisons of the pullback functors are associative**: a 3-simplex with short edges `a`, `b`
and `c` gives one comparison of the pullback functor of its long edge with `c^* b^* a^*`. -/
theorem IsPullbackComparison.cocycle {x₀ x₁ x₂ x₃ : X _⦋0⦌} {a : Edge x₀ x₁} {b : Edge x₁ x₂}
    {c : Edge x₂ x₃} {ab : Edge x₀ x₂} {bc : Edge x₁ x₃} {abc : Edge x₀ x₃}
    {τ₀ : Edge.CompStruct b c bc} {τ₁ : Edge.CompStruct ab c abc} {τ₂ : Edge.CompStruct a bc abc}
    {τ₃ : Edge.CompStruct a b ab} (t : X _⦋3⦌) (h₀ : X.δ 0 t = τ₀.simplex)
    (h₁ : X.δ 1 t = τ₁.simplex) (h₂ : X.δ 2 t = τ₂.simplex) (h₃ : X.δ 3 t = τ₃.simplex)
    {A : FiberAdjunction q a} {B : FiberAdjunction q b} {D : FiberAdjunction q c}
    {AB : FiberAdjunction q ab} {BD : FiberAdjunction q bc} {ABD : FiberAdjunction q abc}
    {φ₀ : BD.pull ⟶ D.pull ≫ B.pull} {φ₁ : ABD.pull ⟶ D.pull ≫ AB.pull}
    {φ₂ : ABD.pull ⟶ BD.pull ≫ A.pull} {φ₃ : AB.pull ⟶ B.pull ≫ A.pull}
    (hφ₀ : IsPullbackComparison τ₀ B D BD φ₀) (hφ₁ : IsPullbackComparison τ₁ AB D ABD φ₁)
    (hφ₂ : IsPullbackComparison τ₂ A BD ABD φ₂) (hφ₃ : IsPullbackComparison τ₃ A B AB φ₃) :
    φ₂ ≫ Bicategory.whiskerRight φ₀ A.pull ≫
      (Bicategory.associator _ _ _).hom = φ₁ ≫ Bicategory.whiskerLeft D.pull φ₃ := by
  obtain ⟨w₀, e₀, hw₀, he₀, hH₀⟩ := hφ₀
  obtain ⟨w₁, e₁, hw₁, he₁, hH₁⟩ := hφ₁
  obtain ⟨w₂, e₂, hw₂, he₂, hH₂⟩ := hφ₂
  obtain ⟨w₃, e₃, hw₃, he₃, hH₃⟩ := hφ₃
  have he₃' := he₃.whiskerRight D.pull.hom
  have hH₃' := hH₃.whiskerRight D.pull.hom
  -- the composite `E` of the three homotopies over the long edge
  obtain ⟨E, hE⟩ := exists_isCompositeOver (q := q) τ₁.simplex
    (a := D.pull.hom ▷ Δ[1] ≫ e₃) (b := D.pullHomotopy)
    (by rw [ι₁_comp_assoc, he₃.ι₁_comp, ι₁_pullHomotopy, ι₀_pullHomotopy])
    (by rw [Category.assoc, he₃.comp_eq.2.2, whiskerRight_snd_assoc,
      show X.δ 1 τ₃.simplex = ab.edge from τ₃.d₁, show X.δ 2 τ₁.simplex = ab.edge from τ₁.d₂])
    (by rw [D.pullHomotopy_over, show X.δ 0 τ₁.simplex = c.edge from τ₁.d₀])
  have hE₂ : IsCompositeOver q τ₂.simplex (D.pull.hom ▷ Δ[1] ≫ B.pull.hom ▷ Δ[1] ≫ A.pullHomotopy)
      e₀ E := by
    rw [← h₂]
    exact IsCompositeOver.assoc' t (by rw [h₃]; exact he₃') (by rw [h₀]; exact he₀)
      (by rw [h₁]; exact hE)
  -- the first comparison
  obtain ⟨m, hm⟩ := exists_isHomotopyClass_of_hom (φ₂ ≫ Bicategory.whiskerRight φ₀ A.pull ≫
    (Bicategory.associator _ _ _).hom)
  have hm' : IsCompositeOver q (X.σ 0 abc.edge) (m ≫ pullback.fst _ _) E ABD.pullHomotopy := by
    have hc := (comp_eq_iff_isCompositeOver hw₂
      (isHomotopyClass_comp_associator (isHomotopyClass_whiskerRight hw₀ A.pull)) hm).1 rfl
    obtain ⟨hx, hx'⟩ := isCompositeOver_exchange A.pullHomotopy_over w₀
    have k₀ : ι₀ ≫ w₀ = BD.pull.hom := ((isHomotopyClass_iff _ _).1 hw₀).choose
    have k₁ : ι₁ ≫ w₀ = (D.pull ≫ B.pull).hom := ((isHomotopyClass_iff _ _).1 hw₀).choose_spec.choose
    rw [ι₀_pullHomotopy, k₁] at hx
    rw [ι₁_pullHomotopy, k₀] at hx'
    rw [← show X.δ 2 τ₂.simplex = a.edge from τ₂.d₂] at hx hx'
    rw [← show X.δ 0 τ₂.simplex = bc.edge from τ₂.d₀] at hH₀
    have h₄ := (IsCompositeOver.assoc₁ _ hx' hH₀).2 he₂
    have h₅ := (IsCompositeOver.assoc₀ _ hx (by
      rw [hom_comp, comp_whiskerRight, Category.assoc]
      exact hE₂)).1 h₄
    rw [show X.δ 1 τ₂.simplex = abc.edge from τ₂.d₁] at h₅
    exact (IsCompositeOver.assoc_edge abc.src_eq (by simpa using hc) h₅).2 hH₂
  -- the second comparison
  obtain ⟨n, hn⟩ := exists_isHomotopyClass_of_hom (φ₁ ≫ Bicategory.whiskerLeft D.pull φ₃)
  have hn' : IsCompositeOver q (X.σ 0 abc.edge) (n ≫ pullback.fst _ _) E ABD.pullHomotopy := by
    have hc := (comp_eq_iff_isCompositeOver hw₁ (isHomotopyClass_whiskerLeft hw₃ D.pull) hn).1 rfl
    rw [← show X.δ 2 τ₁.simplex = ab.edge from τ₁.d₂] at hH₃'
    have h₅ := (IsCompositeOver.assoc₀ _ hH₃' hE).1 he₁
    rw [show X.δ 1 τ₁.simplex = abc.edge from τ₁.d₁] at h₅
    exact (IsCompositeOver.assoc_edge abc.src_eq (by simpa using hc) h₅).2 hH₁
  -- both factor the same homotopy through `E`, whose components are Cartesian
  have hq : InnerFibration q := inferInstance
  have hEc (k : (fiber q x₃) _⦋0⦌) :
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ E)) := by
    refine hE.isCartesianEdge hq k ?_ (D.pullHomotopy_cartesian k)
    rw [component_whiskerRight]
    refine he₃.isCartesianEdge hq _ ?_ (B.pullHomotopy_cartesian _)
    rw [component_whiskerRight]
    exact A.pullHomotopy_cartesian _
  have key := isCompositeOver_of_comp_eq abc.src_eq hEc hm' hn'
    (isCompositeOver_const_left ABD.pullHomotopy_over)
  rw [ι₀_pullHomotopy] at key
  exact (eq_of_isCompositeOver hn hm key).symm

end Cocycle

end ComplementaryLemmas
