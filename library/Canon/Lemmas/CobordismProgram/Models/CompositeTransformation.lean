import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Composites of transformations

A transformation between maps `X ⟶ Y` is a map `X ⊗ Δ[1] ⟶ Y`, and `c` is a composite of `a`
followed by `b` when a map out of the prism has the three of them as its faces.  Composites are
preserved by maps into the source; two transformations in different variables commute; and into a
quasicategory composites exist and are associative, as they are the composites of edges of the
simplicial set of maps.

## Main definitions

* `InfinityCat.ProductLocalization.IsComposite`: `c` is a composite of `a` and `b`.
* `InfinityCat.ProductLocalization.Homotopic`: `b` is a composite of `a` and a constant.

## Main results

* `InfinityCat.ProductLocalization.IsComposite.assoc`: associativity.
* `InfinityCat.ProductLocalization.exists_interchange`: two transformations in different
  variables commute.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace InfinityCat.ProductLocalization

variable {S T X Y Z : SSet.{u}}

/-- A map out of the prism whose faces opposite to `2`, `0` and `1` are `a`, `b` and `c` exhibits
`c` as a composite of `a` followed by `b`. -/
def IsComposite (a b c : X ⊗ Δ[1] ⟶ Y) : Prop :=
  ∃ σ : X ⊗ Δ[2] ⟶ Y, (X ◁ stdSimplex.δ 2) ≫ σ = a ∧ (X ◁ stdSimplex.δ 0) ≫ σ = b ∧
    (X ◁ stdSimplex.δ 1) ≫ σ = c

/-- Restricting along a map into the source preserves composites. -/
theorem IsComposite.restrict {a b c : X ⊗ Δ[1] ⟶ Y} (h : IsComposite a b c) (k : S ⟶ X) :
    IsComposite ((k ▷ Δ[1]) ≫ a) ((k ▷ Δ[1]) ≫ b) ((k ▷ Δ[1]) ≫ c) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  exact ⟨(k ▷ Δ[2]) ≫ σ, whisker_exchange_assoc _ _ _, whisker_exchange_assoc _ _ _,
    whisker_exchange_assoc _ _ _⟩

/-- A vertex inclusion of a cylinder followed by a face of the prism. -/
theorem lift_const_comp_whiskerLeft_δ (i : Fin 3) (j : Fin 2) :
    lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ (X ◁ stdSimplex.δ i) =
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove j))) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, SSet.const_comp]
    congr 1

/-- The end `0` of the cylinder. -/
theorem ι₀_eq_lift : (ι₀ : X ⟶ X ⊗ Δ[1]) =
    lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by rw [ι₀_snd, lift_snd])

/-- The end `1` of the cylinder. -/
theorem ι₁_eq_lift : (ι₁ : X ⟶ X ⊗ Δ[1]) =
    lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by rw [ι₁_snd, lift_snd])

/-- A composite starts where the first transformation starts. -/
theorem IsComposite.source {a b c : X ⊗ Δ[1] ⟶ Y} (h : IsComposite a b c) :
    ι₀ ≫ c = ι₀ ≫ a := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  rw [ι₀_eq_lift, ← Category.assoc, ← Category.assoc, lift_const_comp_whiskerLeft_δ,
    lift_const_comp_whiskerLeft_δ]
  rfl

/-- A composite ends where the second transformation ends. -/
theorem IsComposite.target {a b c : X ⊗ Δ[1] ⟶ Y} (h : IsComposite a b c) :
    ι₁ ≫ c = ι₁ ≫ b := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  rw [ι₁_eq_lift, ← Category.assoc, ← Category.assoc, lift_const_comp_whiskerLeft_δ,
    lift_const_comp_whiskerLeft_δ]
  rfl

/-- The second transformation starts where the first ends. -/
theorem IsComposite.middle {a b c : X ⊗ Δ[1] ⟶ Y} (h : IsComposite a b c) :
    ι₁ ≫ a = ι₀ ≫ b := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  rw [ι₀_eq_lift, ι₁_eq_lift, ← Category.assoc, ← Category.assoc, lift_const_comp_whiskerLeft_δ,
    lift_const_comp_whiskerLeft_δ]
  rfl

/-- The end `1` is natural in the source. -/
theorem ι₁_whiskerRight (k : S ⟶ X) (a : X ⊗ Δ[1] ⟶ Y) :
    ι₁ ≫ (k ▷ Δ[1]) ≫ a = k ≫ ι₁ ≫ a := by
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ a) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [Category.assoc, whiskerRight_snd, ι₁_snd, Category.assoc, ι₁_snd, SSet.comp_const]

/-- The composite of two faces and degeneracies of the interval and the triangle. -/
theorem δ_σ (i : Fin 3) (j : Fin 2) (f : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h : ∀ t : Fin 2, (stdSimplex.asOrderHom (yonedaEquiv f)) t =
      (Fin.predAbove j (i.succAbove t) : Fin 2)) :
    stdSimplex.δ i ≫ stdSimplex.σ j = f :=
  SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun t => (h t).symm)

/-- A constant transformation is a left unit. -/
theorem isComposite_fst_left (a : X ⊗ Δ[1] ⟶ Y) {f : X ⟶ Y} (h : ι₀ ≫ a = f) :
    IsComposite (fst _ _ ≫ f) a a := by
  refine ⟨(X ◁ stdSimplex.σ 0) ≫ a, ?_, ?_, ?_⟩
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_σ 2 0 (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (fun t => by fin_cases t <;> rfl), ← h,
      ← Category.assoc]
    refine congrArg (· ≫ a) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const, SSet.comp_const]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_σ 0 0 (𝟙 _) (fun t => by fin_cases t <;> rfl)]
    simp
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_σ 1 0 (𝟙 _) (fun t => by fin_cases t <;> rfl)]
    simp

/-- A constant transformation is a right unit. -/
theorem isComposite_fst_right (a : X ⊗ Δ[1] ⟶ Y) {g : X ⟶ Y} (h : ι₁ ≫ a = g) :
    IsComposite a (fst _ _ ≫ g) a := by
  refine ⟨(X ◁ stdSimplex.σ 1) ≫ a, ?_, ?_, ?_⟩
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_σ 2 1 (𝟙 _) (fun t => by fin_cases t <;> rfl)]
    simp
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_σ 0 1 (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fun t => by fin_cases t <;> rfl), ← h,
      ← Category.assoc]
    refine congrArg (· ≫ a) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const, SSet.comp_const]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_σ 1 1 (𝟙 _) (fun t => by fin_cases t <;> rfl)]
    simp

/-- **Interchange**: a transformation `h` of maps into `X` and a transformation `k` of maps out
of `X` have one composite in either order. -/
theorem exists_interchange (h : S ⊗ Δ[1] ⟶ X) (k : X ⊗ Δ[1] ⟶ Y) {P Q : S ⟶ X} {F G : X ⟶ Y}
    (hP : ι₀ ≫ h = P) (hQ : ι₁ ≫ h = Q) (hF : ι₀ ≫ k = F) (hG : ι₁ ≫ k = G) :
    ∃ d : S ⊗ Δ[1] ⟶ Y, IsComposite (h ≫ F) ((Q ▷ Δ[1]) ≫ k) d ∧
      IsComposite ((P ▷ Δ[1]) ≫ k) (h ≫ G) d := by
  have hend : ∀ (j : Fin 2) {R : S ⟶ X}, lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      h = R → (S ◁ SSet.const (stdSimplex.obj₀Equiv.symm j) : S ⊗ Δ[1] ⟶ _) ≫ h =
        fst S Δ[1] ≫ R := fun j R hR => by
    rw [← hR, ← Category.assoc]
    exact congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]))
  have hfirst : ∀ (j : Fin 2) {K : X ⟶ Y}, lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      k = K → lift h (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ k = h ≫ K := fun j K hK => by
    rw [← hK, ← Category.assoc]
    exact congrArg (· ≫ k) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by rw [lift_snd, Category.assoc, lift_snd, SSet.comp_const]))
  have hboth : ∀ (j : Fin 2) {R : S ⟶ X}, lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      h = R → lift ((S ◁ SSet.const (stdSimplex.obj₀Equiv.symm j) : S ⊗ Δ[1] ⟶ _) ≫ h)
        (snd S Δ[1]) ≫ k = (R ▷ Δ[1]) ≫ k := fun j R hR => by
    rw [hend j hR]
    exact congrArg (· ≫ k) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hdiag : ∀ (i : Fin 3) (a b : Fin 2) (α β : (Δ[1] : SSet.{u}) ⟶ Δ[1]),
      stdSimplex.δ i ≫ stdSimplex.σ a = α → stdSimplex.δ i ≫ stdSimplex.σ b = β →
      (S ◁ stdSimplex.δ i) ≫ lift ((S ◁ stdSimplex.σ a) ≫ h) (snd S Δ[2] ≫ stdSimplex.σ b) ≫ k =
        lift ((S ◁ α) ≫ h) (snd S Δ[1] ≫ β) ≫ k := fun i a b α β ha hb => by
    rw [← Category.assoc, comp_lift, ← MonoidalCategory.whiskerLeft_comp_assoc, ha,
      whiskerLeft_snd_assoc, hb]
  refine ⟨lift h (snd _ _) ≫ k,
    ⟨lift ((S ◁ stdSimplex.σ 1) ≫ h) (snd _ _ ≫ stdSimplex.σ 0) ≫ k, ?_, ?_, ?_⟩,
    ⟨lift ((S ◁ stdSimplex.σ 0) ≫ h) (snd _ _ ≫ stdSimplex.σ 1) ≫ k, ?_, ?_, ?_⟩⟩
  · rw [hdiag 2 1 0 (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (δ_σ _ _ _ fun t => by fin_cases t <;> rfl) (δ_σ _ _ _ fun t => by fin_cases t <;> rfl),
      SSet.comp_const]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact hfirst 0 (by rw [← ι₀_eq_lift]; exact hF)
  · rw [hdiag 0 1 0 (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
      (δ_σ _ _ _ fun t => by fin_cases t <;> rfl) (δ_σ _ _ _ fun t => by fin_cases t <;> rfl),
      Category.comp_id]
    exact hboth 1 (by rw [← ι₁_eq_lift]; exact hQ)
  · rw [hdiag 1 1 0 (𝟙 _) (𝟙 _) (δ_σ _ _ _ fun t => by fin_cases t <;> rfl)
      (δ_σ _ _ _ fun t => by fin_cases t <;> rfl)]
    simp
  · rw [hdiag 2 0 1 (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
      (δ_σ _ _ _ fun t => by fin_cases t <;> rfl) (δ_σ _ _ _ fun t => by fin_cases t <;> rfl),
      Category.comp_id]
    exact hboth 0 (by rw [← ι₀_eq_lift]; exact hP)
  · rw [hdiag 0 0 1 (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      (δ_σ _ _ _ fun t => by fin_cases t <;> rfl) (δ_σ _ _ _ fun t => by fin_cases t <;> rfl),
      SSet.comp_const]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact hfirst 1 (by rw [← ι₁_eq_lift]; exact hG)
  · rw [hdiag 1 0 1 (𝟙 _) (𝟙 _) (δ_σ _ _ _ fun t => by fin_cases t <;> rfl)
      (δ_σ _ _ _ fun t => by fin_cases t <;> rfl)]
    simp

/-! ### Transformations as edges of the simplicial set of maps -/

/-- A face of the simplex of a map out of a product is the simplex of its restriction. -/
theorem δ_yonedaEquiv_curry {n : ℕ} (i : Fin (n + 2)) (h : X ⊗ Δ[n + 1] ⟶ Y) :
    ((ihom X).obj Y).δ i (SSet.yonedaEquiv (curry h)) =
      SSet.yonedaEquiv (curry ((X ◁ stdSimplex.δ i) ≫ h)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left]

/-- A face of the cylinder is a vertex of the simplicial set of maps. -/
theorem yonedaEquiv_curry_face (i : Fin 2) (h : X ⊗ Δ[1] ⟶ Y) {f : X ⟶ Y}
    (hf : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm ((i.succAbove 0 : Fin 2)))) ≫ h = f) :
    SSet.yonedaEquiv (curry ((X ◁ stdSimplex.δ i) ≫ h)) = diagramVertex f := by
  rw [diagramVertex, ← hf, ← Category.assoc]
  refine congrArg (fun t => SSet.yonedaEquiv (curry (t ≫ h))) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const,
      ← SSet.comp_const (snd X Δ[0]) (stdSimplex.obj₀Equiv.symm ((i.succAbove 0 : Fin 2)))]
    refine congrArg (snd X Δ[0] ≫ ·) (SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun t => ?_))
    obtain rfl := Subsingleton.elim (α := Fin 1) t 0
    rfl

/-- The edge of the simplicial set of maps of a transformation. -/
def homEdge (h : X ⊗ Δ[1] ⟶ Y) {f g : X ⟶ Y} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    Edge (X := (ihom X).obj Y) (diagramVertex f) (diagramVertex g) :=
  Edge.mk (SSet.yonedaEquiv (curry h))
    ((δ_yonedaEquiv_curry 1 h).trans
      (yonedaEquiv_curry_face 1 h (by rw [← h₀, ι₀_eq_lift]; rfl)))
    ((δ_yonedaEquiv_curry 0 h).trans
      (yonedaEquiv_curry_face 0 h (by rw [← h₁, ι₁_eq_lift]; rfl)))

/-- A transformation of an edge of the simplicial set of maps, with the same simplex. -/
theorem exists_homEdge_eq {f g : X ⟶ Y}
    (e : Edge (X := (ihom X).obj Y) (diagramVertex f) (diagramVertex g)) :
    ∃ (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g), homEdge h h₀ h₁ = e := by
  let h : X ⊗ Δ[1] ⟶ Y := uncurry (SSet.yonedaEquiv.symm e.edge)
  have he : SSet.yonedaEquiv (curry h) = e.edge := by
    rw [curry_uncurry, Equiv.apply_symm_apply]
  have key : ∀ (i : Fin 2) (k : X ⟶ Y), ((ihom X).obj Y).δ i e.edge = diagramVertex k →
      (X ◁ stdSimplex.δ i) ≫ h = fst X Δ[0] ≫ k := fun i k hk => by
    rw [← he, δ_yonedaEquiv_curry] at hk
    exact curry_injective (SSet.yonedaEquiv.injective hk)
  have hends : ∀ (i : Fin 2) (k : X ⟶ Y), ((ihom X).obj Y).δ i e.edge = diagramVertex k →
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm ((i.succAbove 0 : Fin 2)))) ≫ h = k :=
    fun i k hk => by
      have h' := congrArg (lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫ ·) (key i k hk)
      simp only [lift_fst_assoc, Category.id_comp] at h'
      rw [← h', ← Category.assoc]
      refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        ← SSet.comp_const (stdSimplex.isTerminalObj₀.from X)
          (stdSimplex.obj₀Equiv.symm ((i.succAbove 0 : Fin 2)))]
      refine congrArg (stdSimplex.isTerminalObj₀.from X ≫ ·)
        (SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun t => ?_))
      obtain rfl := Subsingleton.elim (α := Fin 1) t 0
      rfl
  exact ⟨h, by rw [ι₀_eq_lift]; exact hends 1 f e.src_eq,
    by rw [ι₁_eq_lift]; exact hends 0 g e.tgt_eq, Edge.ext he⟩

/-- Transformations with one edge are equal. -/
theorem eq_of_homEdge_edge_eq {h h' : X ⊗ Δ[1] ⟶ Y}
    (e : SSet.yonedaEquiv (curry h) = SSet.yonedaEquiv (curry h')) : h = h' :=
  curry_injective (SSet.yonedaEquiv.injective e)

/-- The edge of a constant transformation is degenerate. -/
theorem homEdge_fst (f : X ⟶ Y) (h₀ : ι₀ ≫ fst X Δ[1] ≫ f = f) (h₁ : ι₁ ≫ fst X Δ[1] ≫ f = f) :
    homEdge (fst X Δ[1] ≫ f) h₀ h₁ = Edge.id (diagramVertex f) := by
  refine Edge.ext ?_
  change SSet.yonedaEquiv (curry (fst X Δ[1] ≫ f)) = _
  rw [Edge.id_edge, diagramVertex, ← stdSimplex.yonedaEquiv_σ_comp, ← curry_natural_left,
    whiskerLeft_fst_assoc]

section Quasicategory

variable [Quasicategory Y] {f g k : X ⟶ Y}

/-- The class of a transformation in the homotopy category of the simplicial set of maps. -/
abbrev cls (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom X).obj Y)) (diagramVertex f) ⟶
      Truncated.HomotopyCategory.mk (diagramVertex g) :=
  Truncated.HomotopyCategory.homMk (homEdge h h₀ h₁).toTruncated

/-- Every morphism between maps in the homotopy category of the simplicial set of maps is the
class of a transformation. -/
theorem exists_cls_eq
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom X).obj Y))
      (diagramVertex f) ⟶ Truncated.HomotopyCategory.mk (diagramVertex g)) :
    ∃ (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g), cls h h₀ h₁ = m := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (ihom X).obj Y) m
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_homEdge_eq e
  exact ⟨h, h₀, h₁, he⟩

/-- Composites are composites of classes. -/
theorem isComposite_iff_cls (a b c : X ⊗ Δ[1] ⟶ Y) (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
    (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k) (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = k) :
    IsComposite a b c ↔ cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁ := by
  refine Iff.trans ?_ (TwoCells.nonempty_compStruct_iff (E := (ihom X).obj Y) (homEdge a a₀ a₁)
    (homEdge b b₀ b₁) (homEdge c c₀ c₁))
  refine ⟨fun ⟨σ, h₂, h₀, h₁⟩ => ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (curry σ))
    ((δ_yonedaEquiv_curry 2 σ).trans (by rw [h₂]; rfl))
    ((δ_yonedaEquiv_curry 0 σ).trans (by rw [h₀]; rfl))
    ((δ_yonedaEquiv_curry 1 σ).trans (by rw [h₁]; rfl))⟩, fun ⟨s⟩ => ?_⟩
  have hs : SSet.yonedaEquiv (curry (uncurry (SSet.yonedaEquiv.symm s.simplex))) = s.simplex := by
    rw [curry_uncurry, Equiv.apply_symm_apply]
  exact ⟨uncurry (SSet.yonedaEquiv.symm s.simplex),
    eq_of_homEdge_edge_eq ((δ_yonedaEquiv_curry 2 _).symm.trans (by rw [hs]; exact s.d₂)),
    eq_of_homEdge_edge_eq ((δ_yonedaEquiv_curry 0 _).symm.trans (by rw [hs]; exact s.d₀)),
    eq_of_homEdge_edge_eq ((δ_yonedaEquiv_curry 1 _).symm.trans (by rw [hs]; exact s.d₁))⟩

omit [Quasicategory Y] in
/-- The class of a constant transformation is the identity. -/
theorem cls_fst (f : X ⟶ Y) (h₀ : ι₀ ≫ fst X Δ[1] ≫ f = f) (h₁ : ι₁ ≫ fst X Δ[1] ≫ f = f) :
    cls (fst X Δ[1] ≫ f) h₀ h₁ = 𝟙 _ := by
  rw [cls, homEdge_fst]
  exact Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj ((ihom X).obj Y)) _

/-- Transformations into a quasicategory compose. -/
theorem exists_isComposite (a b : X ⊗ Δ[1] ⟶ Y) (h : ι₁ ≫ a = ι₀ ≫ b) :
    ∃ c, IsComposite a b c := by
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cls_eq (cls a (f := ι₀ ≫ a) (g := ι₀ ≫ b) rfl h ≫
    cls b (g := ι₁ ≫ b) rfl rfl)
  exact ⟨c, (isComposite_iff_cls a b c rfl h rfl rfl c₀ c₁).2 hc.symm⟩

/-- **Associativity**: `ab` followed by `c` and `a` followed by `bc` have the same composites. -/
theorem IsComposite.assoc {a b c ab bc : X ⊗ Δ[1] ⟶ Y} (hab : IsComposite a b ab)
    (hbc : IsComposite b c bc) (x : X ⊗ Δ[1] ⟶ Y) :
    IsComposite a bc x ↔ IsComposite ab c x := by
  have e₁ := hab.middle
  have e₂ := hbc.middle
  constructor <;> intro hx
  · have key := (isComposite_iff_cls a bc x (g := ι₁ ≫ a) rfl rfl (hbc.source.trans e₁.symm)
      hbc.target hx.source (hx.target.trans hbc.target)).1 hx
    rw [← (isComposite_iff_cls b c bc (g := ι₁ ≫ b) e₁.symm rfl e₂.symm rfl _ _).1 hbc,
      ← Category.assoc, (isComposite_iff_cls a b ab rfl rfl e₁.symm rfl hab.source
        hab.target).1 hab] at key
    exact (isComposite_iff_cls ab c x _ _ _ _ _ _).2 key
  · have key := (isComposite_iff_cls ab c x (g := ι₁ ≫ b) hab.source hab.target e₂.symm rfl
      (hx.source.trans hab.source) hx.target).1 hx
    rw [← (isComposite_iff_cls a b ab (g := ι₁ ≫ a) rfl rfl e₁.symm rfl _ _).1 hab,
      Category.assoc, (isComposite_iff_cls b c bc e₁.symm rfl e₂.symm rfl
        (hbc.source.trans e₁.symm) hbc.target).1 hbc] at key
    exact (isComposite_iff_cls a bc x _ _ _ _ _ _).2 key

end Quasicategory

/-- Two transformations are homotopic when the second is a composite of the first with the
constant transformation at its end. -/
def Homotopic (a b : X ⊗ Δ[1] ⟶ Y) : Prop :=
  IsComposite a (fst _ _ ≫ ι₁ ≫ a) b

/-- Homotopic transformations restrict to homotopic ones. -/
theorem Homotopic.restrict {a b : X ⊗ Δ[1] ⟶ Y} (h : Homotopic a b) (k : S ⟶ X) :
    Homotopic ((k ▷ Δ[1]) ≫ a) ((k ▷ Δ[1]) ≫ b) := by
  have h' := IsComposite.restrict h k
  rw [Homotopic]
  convert h' using 1
  rw [whiskerRight_fst_assoc, ← ι₁_whiskerRight k a]

/-- Homotopic transformations begin at one map. -/
theorem Homotopic.source {a b : X ⊗ Δ[1] ⟶ Y} (h : Homotopic a b) : ι₀ ≫ b = ι₀ ≫ a :=
  IsComposite.source h

/-- Homotopic transformations end at one map. -/
theorem Homotopic.target {a b : X ⊗ Δ[1] ⟶ Y} (h : Homotopic a b) : ι₁ ≫ b = ι₁ ≫ a := by
  rw [IsComposite.target h, ι₁_fst_assoc]

/-- A transformation is homotopic to itself. -/
theorem Homotopic.refl (a : X ⊗ Δ[1] ⟶ Y) : Homotopic a a :=
  isComposite_fst_right a rfl

section Quasicategory

variable [Quasicategory Y] {f g : X ⟶ Y}

/-- Homotopy is equality of classes. -/
theorem homotopic_iff_cls (a b : X ⊗ Δ[1] ⟶ Y) (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
    (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g) :
    Homotopic a b ↔ cls a a₀ a₁ = cls b b₀ b₁ := by
  subst a₁
  rw [Homotopic, isComposite_iff_cls a _ b a₀ rfl (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) b₀ b₁,
    cls_fst, Category.comp_id]

/-- Homotopy is symmetric. -/
theorem Homotopic.symm {a b : X ⊗ Δ[1] ⟶ Y} (h : Homotopic a b) : Homotopic b a :=
  (homotopic_iff_cls b a rfl rfl h.source.symm h.target.symm).2
    ((homotopic_iff_cls a b h.source.symm h.target.symm rfl rfl).1 h).symm

/-- Homotopy is transitive. -/
theorem Homotopic.trans {a b c : X ⊗ Δ[1] ⟶ Y} (h : Homotopic a b) (h' : Homotopic b c) :
    Homotopic a c :=
  (homotopic_iff_cls a c rfl rfl (h'.source.trans h.source) (h'.target.trans h.target)).2
    (((homotopic_iff_cls a b rfl rfl h.source h.target).1 h).trans
      ((homotopic_iff_cls b c h.source h.target (h'.source.trans h.source)
        (h'.target.trans h.target)).1 h'))

/-- Composites only depend on the transformations up to homotopy. -/
theorem IsComposite.congr {a a' b b' c c' : X ⊗ Δ[1] ⟶ Y} (h : IsComposite a b c)
    (ha : Homotopic a a') (hb : Homotopic b b') (hc : Homotopic c c') : IsComposite a' b' c' := by
  have key := (isComposite_iff_cls a b c (g := ι₁ ≫ a) rfl rfl h.middle.symm rfl h.source
    h.target).1 h
  rw [(homotopic_iff_cls a a' rfl rfl ha.source ha.target).1 ha,
    (homotopic_iff_cls b b' h.middle.symm rfl (hb.source.trans h.middle.symm) hb.target).1 hb,
    (homotopic_iff_cls c c' h.source h.target (hc.source.trans h.source)
      (hc.target.trans h.target)).1 hc] at key
  exact (isComposite_iff_cls a' b' c' _ _ _ _ _ _).2 key

/-- Two composites of one pair are homotopic. -/
theorem IsComposite.homotopic {a b c c' : X ⊗ Δ[1] ⟶ Y} (h : IsComposite a b c)
    (h' : IsComposite a b c') : Homotopic c c' :=
  (homotopic_iff_cls c c' h.source h.target h'.source h'.target).2
    (((isComposite_iff_cls a b c (g := ι₁ ≫ a) rfl rfl h.middle.symm rfl h.source h.target).1
      h).symm.trans ((isComposite_iff_cls a b c' rfl rfl h.middle.symm rfl h'.source
        h'.target).1 h'))

end Quasicategory

end InfinityCat.ProductLocalization

end
