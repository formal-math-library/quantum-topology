/-
Equivalences of quasicategories as adjoint equivalences.
-/
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.InfinityCat.Adjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Equivalences of quasicategories as adjoint equivalences

Transformations between functors into a quasicategory are the edges of the quasicategory of
functors, and composites of their classes are witnessed by prisms.  Classes can be whiskered on
both sides and satisfy the interchange law.  So two functors that are inverse up to invertible
transformations are the two adjoints of an adjoint equivalence: the unit is kept and the counit
is corrected.

## Main results

* `HomologyTheories.cylinderHom_interchange`
* `HomologyTheories.cylinderHom_left_triangle`, `HomologyTheories.cylinderHom_right_triangle`
* `HomologyTheories.exists_isAdjointEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat
open SSet.Truncated (HomotopyCategory₂)

namespace HomologyTheories

noncomputable section

variable {W X Y Z : SSet.{u}}

section Classes

variable [Quasicategory Y]

/-- The class of a transformation between two functors in the homotopy category of the
quasicategory of functors. -/
abbrev cylinderHom {f g : X ⟶ Y} (a : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ a = f) (h₁ : ι₁ ≫ a = g) :
    (HomotopyCategory₂.mk (homVertex_o f) :
      HomotopyCategory₂ ((truncation 2).obj ((ihom X).obj Y))) ⟶
      HomotopyCategory₂.mk (homVertex_o g) :=
  HomotopyCategory₂.homMk (funEdge a h₀ h₁).toTruncated

/-- The class of the constant transformation is the identity. -/
theorem cylinderHom_fst (f : X ⟶ Y) (h₀ : ι₀ ≫ fst X Δ[1] ≫ f = f)
    (h₁ : ι₁ ≫ fst X Δ[1] ≫ f = f) : cylinderHom (fst X Δ[1] ≫ f) h₀ h₁ = 𝟙 _ := by
  unfold cylinderHom
  rw [funEdge_fst]
  exact HomotopyCategory₂.homMk_id _

/-- Composites of classes are witnessed by prisms. -/
theorem cylinderHom_comp_iff {f g k : X ⟶ Y} {a b c : X ⊗ Δ[1] ⟶ Y} (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k) (c₀ : ι₀ ≫ c = f)
    (c₁ : ι₁ ≫ c = k) :
    cylinderHom a a₀ a₁ ≫ cylinderHom b b₀ b₁ = cylinderHom c c₀ c₁ ↔
      ∃ σ : X ⊗ Δ[2] ⟶ Y, IsCompositionTriangle σ a b c := by
  rw [isCompositionTriangle_iff a₀ a₁ b₀ b₁ c₀ c₁]
  refine Iff.trans Truncated.Edge.CompStruct.nonempty_iff.symm ?_
  exact ⟨fun ⟨s⟩ => ⟨Edge.CompStruct.ofTruncated s⟩, fun ⟨s⟩ => ⟨s.toTruncated⟩⟩

/-- Every morphism between functors is the class of a transformation. -/
theorem exists_cylinderHom_eq {f g : X ⟶ Y}
    (m : (HomotopyCategory₂.mk (homVertex_o f) :
      HomotopyCategory₂ ((truncation 2).obj ((ihom X).obj Y))) ⟶
        HomotopyCategory₂.mk (homVertex_o g)) :
    ∃ a h₀ h₁, cylinderHom (f := f) (g := g) a h₀ h₁ = m := by
  obtain ⟨e, rfl⟩ := HomotopyCategory₂.homMk_surjective m
  let e' : Edge (homVertex_o f) (homVertex_o g) := Edge.ofTruncated e
  let a : X ⊗ Δ[1] ⟶ Y := uncurry (yonedaEquiv.symm e'.edge)
  have hinj : ∀ {k k' : X ⟶ Y}, homVertex_o k = homVertex_o k' → k = k' := fun hk =>
    (homVertexEquiv X Y).injective (by
      refine Eq.trans ?_ (hk.trans ?_) <;> (apply Functor.functorHom_ext; intro _ _; rfl))
  have ha : (funEdge a rfl rfl).edge = e'.edge := by
    rw [funEdge_edge, curry_uncurry, Equiv.apply_symm_apply]
  have h₀ : ι₀ ≫ a = f := hinj ((funEdge a rfl rfl).src_eq.symm.trans
    ((congrArg (((ihom X).obj Y).δ 1) ha).trans e'.src_eq))
  have h₁ : ι₁ ≫ a = g := hinj ((funEdge a rfl rfl).tgt_eq.symm.trans
    ((congrArg (((ihom X).obj Y).δ 0) ha).trans e'.tgt_eq))
  refine ⟨a, h₀, h₁, congrArg HomotopyCategory₂.homMk ?_⟩
  exact congrArg Edge.toTruncated (Edge.ext (by
    rw [funEdge_edge, curry_uncurry, Equiv.apply_symm_apply]) : funEdge a h₀ h₁ = e')

/-- A transformation with invertible components has an invertible class. -/
theorem isIso_cylinderHom {f g : X ⟶ Y} (a : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ a = f)
    (h₁ : ι₁ ≫ a = g) (ha : IsInvertibleTransformation a) : IsIso (cylinderHom a h₀ h₁) := by
  refine (Canon.isEquivalenceEdge_iff_isIso_homMk _).1
    (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      ((isEquivalenceEdge_iff_evalVertex _).2 fun x => ?_))
  refine (isInvertibleEdge_iff_isEquivalenceEdge _).1 (isInvertibleEdge_of_edge_eq ?_ (ha x))
  change SSet.yonedaEquiv _ = (Canon.evalVertex x Y).app _ (funEdge a h₀ h₁).edge
  rw [funEdge_edge, ← yonedaEquiv_comp, Canon.comp_evalVertex, uncurry_curry]

/-- A transformation with an invertible class has invertible components. -/
theorem isInvertibleTransformation_of_isIso_cylinderHom {f g : X ⟶ Y} (a : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ a = f) (h₁ : ι₁ ≫ a = g) (ha : IsIso (cylinderHom a h₀ h₁)) :
    IsInvertibleTransformation a := by
  intro x
  have he := isEquivalenceEdge_of_edge_eq (e' := Edge.mk' (funEdge a h₀ h₁).edge)
    (e := funEdge a h₀ h₁) rfl
    ((Canon.isEquivalenceEdge_iff_isIso_homMk (funEdge a h₀ h₁)).2 ha)
  refine isInvertibleEdge_of_edge_eq ?_
    ((isInvertibleEdge_iff_isEquivalenceEdge _).2 ((isEquivalenceEdge_iff_evalVertex _).1 he x))
  change (Canon.evalVertex x Y).app _ (funEdge a h₀ h₁).edge = SSet.yonedaEquiv _
  rw [funEdge_edge, ← yonedaEquiv_comp, Canon.comp_evalVertex, uncurry_curry]

/-- A composite of classes stays one after whiskering on the inside. -/
theorem cylinderHom_whiskerRight_comp (w : W ⟶ X) {f g k : X ⟶ Y} {a b c : X ⊗ Δ[1] ⟶ Y}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k)
    (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = k) {f' g' k' : W ⟶ Y}
    (hf : w ≫ f = f') (hg : w ≫ g = g') (hk : w ≫ k = k')
    (h : cylinderHom a a₀ a₁ ≫ cylinderHom b b₀ b₁ = cylinderHom c c₀ c₁) :
    cylinderHom (w ▷ Δ[1] ≫ a) (g := g') (by rw [ι₀_comp_assoc, a₀, hf])
        (by rw [ι₁_comp_assoc, a₁, hg]) ≫
      cylinderHom (w ▷ Δ[1] ≫ b) (g := k') (by rw [ι₀_comp_assoc, b₀, hg])
        (by rw [ι₁_comp_assoc, b₁, hk]) =
      cylinderHom (w ▷ Δ[1] ≫ c) (by rw [ι₀_comp_assoc, c₀, hf])
        (by rw [ι₁_comp_assoc, c₁, hk]) := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cylinderHom_comp_iff a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (cylinderHom_comp_iff _ _ _ _ _ _).2 ⟨w ▷ _ ≫ σ, ?_, ?_, ?_⟩
  · rw [whisker_exchange_assoc, s₂]
  · rw [whisker_exchange_assoc, s₀]
  · rw [whisker_exchange_assoc, s₁]

/-- A composite of classes stays one after whiskering on the outside. -/
theorem cylinderHom_postcomp_comp [Quasicategory Z] (φ : Y ⟶ Z) {f g k : X ⟶ Y}
    {a b c : X ⊗ Δ[1] ⟶ Y} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g)
    (b₁ : ι₁ ≫ b = k) (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = k) {f' g' k' : X ⟶ Z}
    (hf : f ≫ φ = f') (hg : g ≫ φ = g') (hk : k ≫ φ = k')
    (h : cylinderHom a a₀ a₁ ≫ cylinderHom b b₀ b₁ = cylinderHom c c₀ c₁) :
    cylinderHom (a ≫ φ) (g := g') (by rw [← Category.assoc, a₀, hf])
        (by rw [← Category.assoc, a₁, hg]) ≫
      cylinderHom (b ≫ φ) (g := k') (by rw [← Category.assoc, b₀, hg])
        (by rw [← Category.assoc, b₁, hk]) =
      cylinderHom (c ≫ φ) (by rw [← Category.assoc, c₀, hf])
        (by rw [← Category.assoc, c₁, hk]) := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cylinderHom_comp_iff a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (cylinderHom_comp_iff _ _ _ _ _ _).2 ⟨σ ≫ φ, ?_, ?_, ?_⟩
  · rw [← Category.assoc, s₂]
  · rw [← Category.assoc, s₀]
  · rw [← Category.assoc, s₁]

/-- Two simplices of the interval with the same vertices are equal. -/
theorem interval_ext {l : SimplexCategoryᵒᵖ} {t t' : (Δ[1] : SSet.{u}).obj l}
    (h : ∀ r, stdSimplex.asOrderHom t r = stdSimplex.asOrderHom t' r) : t = t' := by
  refine stdSimplex.objEquiv.injective ?_
  ext r
  exact congrArg Fin.val (h r)

/-- The interchange law: the two ways round the square of a transformation followed by another
have the same class. -/
theorem cylinderHom_interchange {φ₀ φ₁ : W ⟶ X} {k k' : X ⟶ Y} {η : W ⊗ Δ[1] ⟶ X}
    {m : X ⊗ Δ[1] ⟶ Y} (η₀ : ι₀ ≫ η = φ₀) (η₁ : ι₁ ≫ η = φ₁) (m₀ : ι₀ ≫ m = k)
    (m₁ : ι₁ ≫ m = k') :
    cylinderHom (φ₀ ▷ Δ[1] ≫ m) (f := φ₀ ≫ k) (g := φ₀ ≫ k') (by rw [ι₀_comp_assoc, m₀])
        (by rw [ι₁_comp_assoc, m₁]) ≫
      cylinderHom (η ≫ k') (g := φ₁ ≫ k') (by rw [← Category.assoc, η₀])
        (by rw [← Category.assoc, η₁]) =
      cylinderHom (η ≫ k) (f := φ₀ ≫ k) (g := φ₁ ≫ k) (by rw [← Category.assoc, η₀])
        (by rw [← Category.assoc, η₁]) ≫
      cylinderHom (φ₁ ▷ Δ[1] ≫ m) (g := φ₁ ≫ k') (by rw [ι₀_comp_assoc, m₀])
        (by rw [ι₁_comp_assoc, m₁]) := by
  let diag : W ⊗ Δ[1] ⟶ Y := lift η (snd W Δ[1]) ≫ m
  have d₀ : ι₀ ≫ diag = φ₀ ≫ k := by
    rw [← η₀, ← m₀, Category.assoc]
    ext l w
    rfl
  have d₁ : ι₁ ≫ diag = φ₁ ≫ k' := by
    rw [← η₁, ← m₁, Category.assoc]
    ext l w
    rfl
  let prism : (Δ[2] ⟶ (Δ[1] : SSet.{u})) → (Δ[2] ⟶ (Δ[1] : SSet.{u})) → (W ⊗ Δ[2] ⟶ Y) :=
    fun a b => lift (lift (fst _ _) (snd _ _ ≫ a) ≫ η) (snd _ _ ≫ b) ≫ m
  have hc : ∀ (i : Fin 3) (j : Fin 2) (v : Fin 2) {l} (t : (Δ[1] : SSet.{u}).obj l),
      (∀ r, j.predAbove (i.succAbove r) = v) → ∀ r,
        stdSimplex.asOrderHom ((stdSimplex.σ (n := 1) j).app l
          ((stdSimplex.δ (n := 1) i).app l t)) r = v := fun i j v l t hr r => hr _
  have hid : ∀ (i : Fin 3) (j : Fin 2) {l} (t : (Δ[1] : SSet.{u}).obj l),
      (∀ r, j.predAbove (i.succAbove r) = r) →
        (stdSimplex.σ (n := 1) j).app l ((stdSimplex.δ (n := 1) i).app l t) = t :=
    fun i j l t hr => interval_ext fun r => hr _
  have end₀ : ∀ {l} (w : W.obj l) (t : (Δ[1] : SSet.{u}).obj l),
      (∀ r, stdSimplex.asOrderHom t r = 0) → η.app l (w, t) = φ₀.app l w := by
    intro l w t ht
    rw [← η₀]
    exact congrArg (η.app l) (Prod.ext rfl (interval_ext fun r => ht r))
  have end₁ : ∀ {l} (w : W.obj l) (t : (Δ[1] : SSet.{u}).obj l),
      (∀ r, stdSimplex.asOrderHom t r = 1) → η.app l (w, t) = φ₁.app l w := by
    intro l w t ht
    rw [← η₁]
    exact congrArg (η.app l) (Prod.ext rfl (interval_ext fun r => ht r))
  have e₁ : cylinderHom (φ₀ ▷ Δ[1] ≫ m) (f := φ₀ ≫ k) (g := φ₀ ≫ k')
        (by rw [ι₀_comp_assoc, m₀]) (by rw [ι₁_comp_assoc, m₁]) ≫
      cylinderHom (η ≫ k') (g := φ₁ ≫ k') (by rw [← Category.assoc, η₀])
        (by rw [← Category.assoc, η₁]) = cylinderHom diag d₀ d₁ := by
    refine (cylinderHom_comp_iff _ _ _ _ _ _).2
      ⟨prism (stdSimplex.σ 0) (stdSimplex.σ 1), ?_, ?_, ?_⟩
    · ext l q
      exact congrArg (m.app l) (Prod.ext (end₀ _ _ (hc 2 0 0 q.2 (by decide)))
        (hid 2 1 q.2 (by decide)))
    · rw [← m₁]
      ext l q
      exact congrArg (m.app l) (Prod.ext
        (congrArg (fun t => η.app l (q.1, t)) (hid 0 0 q.2 (by decide)))
        (interval_ext fun r => hc 0 1 1 q.2 (by decide) r))
    · ext l q
      exact congrArg (m.app l) (Prod.ext
        (congrArg (fun t => η.app l (q.1, t)) (hid 1 0 q.2 (by decide)))
        (hid 1 1 q.2 (by decide)))
  have e₂ : cylinderHom (η ≫ k) (f := φ₀ ≫ k) (g := φ₁ ≫ k)
        (by rw [← Category.assoc, η₀]) (by rw [← Category.assoc, η₁]) ≫
      cylinderHom (φ₁ ▷ Δ[1] ≫ m) (g := φ₁ ≫ k') (by rw [ι₀_comp_assoc, m₀])
        (by rw [ι₁_comp_assoc, m₁]) = cylinderHom diag d₀ d₁ := by
    refine (cylinderHom_comp_iff _ _ _ _ _ _).2
      ⟨prism (stdSimplex.σ 1) (stdSimplex.σ 0), ?_, ?_, ?_⟩
    · rw [← m₀]
      ext l q
      exact congrArg (m.app l) (Prod.ext
        (congrArg (fun t => η.app l (q.1, t)) (hid 2 1 q.2 (by decide)))
        (interval_ext fun r => hc 2 0 0 q.2 (by decide) r))
    · ext l q
      exact congrArg (m.app l) (Prod.ext (end₁ _ _ (hc 0 1 1 q.2 (by decide)))
        (hid 0 0 q.2 (by decide)))
    · ext l q
      exact congrArg (m.app l) (Prod.ext
        (congrArg (fun t => η.app l (q.1, t)) (hid 1 1 q.2 (by decide)))
        (hid 1 0 q.2 (by decide)))
  exact e₁.trans e₂.symm

/-- The interchange law with the four corners named. -/
theorem cylinderHom_interchange_of_eq {φ₀ φ₁ : W ⟶ X} {k k' : X ⟶ Y} {η : W ⊗ Δ[1] ⟶ X}
    {m : X ⊗ Δ[1] ⟶ Y} (η₀ : ι₀ ≫ η = φ₀) (η₁ : ι₁ ≫ η = φ₁) (m₀ : ι₀ ≫ m = k)
    (m₁ : ι₁ ≫ m = k') {t₀₀ t₀₁ t₁₀ t₁₁ : W ⟶ Y} (h₀₀ : φ₀ ≫ k = t₀₀) (h₀₁ : φ₀ ≫ k' = t₀₁)
    (h₁₀ : φ₁ ≫ k = t₁₀) (h₁₁ : φ₁ ≫ k' = t₁₁) :
    cylinderHom (φ₀ ▷ Δ[1] ≫ m) (f := t₀₀) (g := t₀₁) (by rw [ι₀_comp_assoc, m₀, h₀₀])
        (by rw [ι₁_comp_assoc, m₁, h₀₁]) ≫
      cylinderHom (η ≫ k') (g := t₁₁) (by rw [← Category.assoc, η₀, h₀₁])
        (by rw [← Category.assoc, η₁, h₁₁]) =
      cylinderHom (η ≫ k) (g := t₁₀) (by rw [← Category.assoc, η₀, h₀₀])
        (by rw [← Category.assoc, η₁, h₁₀]) ≫
      cylinderHom (φ₁ ▷ Δ[1] ≫ m) (by rw [ι₀_comp_assoc, m₀, h₁₀])
        (by rw [ι₁_comp_assoc, m₁, h₁₁]) := by
  subst h₀₀ h₀₁ h₁₀ h₁₁
  exact cylinderHom_interchange η₀ η₁ m₀ m₁

/-- An invertible class stays one after whiskering on the inside. -/
theorem isIso_cylinderHom_whiskerRight (w : W ⟶ X) {f g : X ⟶ Y} {a : X ⊗ Δ[1] ⟶ Y}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) [IsIso (cylinderHom a a₀ a₁)] {f' g' : W ⟶ Y}
    (hf : w ≫ f = f') (hg : w ≫ g = g') (h₀ : ι₀ ≫ w ▷ Δ[1] ≫ a = f')
    (h₁ : ι₁ ≫ w ▷ Δ[1] ≫ a = g') : IsIso (cylinderHom (w ▷ Δ[1] ≫ a) h₀ h₁) := by
  obtain ⟨b, b₀, b₁, hb⟩ := exists_cylinderHom_eq (inv (cylinderHom a a₀ a₁))
  have e₁ := cylinderHom_whiskerRight_comp w a₀ a₁ b₀ b₁ (ι₀_fst_assoc _ f) (ι₁_fst_assoc _ f)
    hf hg hf (by rw [hb, IsIso.hom_inv_id, cylinderHom_fst])
  have e₂ := cylinderHom_whiskerRight_comp w b₀ b₁ a₀ a₁ (ι₀_fst_assoc _ g) (ι₁_fst_assoc _ g)
    hg hf hg (by rw [hb, IsIso.inv_hom_id, cylinderHom_fst])
  simp only [whiskerRight_fst_assoc, hf, hg, cylinderHom_fst] at e₁ e₂
  exact ⟨_, e₁, e₂⟩

/-- An invertible class stays one after whiskering on the outside. -/
theorem isIso_cylinderHom_postcomp [Quasicategory Z] (φ : Y ⟶ Z) {f g : X ⟶ Y}
    {a : X ⊗ Δ[1] ⟶ Y} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) [IsIso (cylinderHom a a₀ a₁)]
    {f' g' : X ⟶ Z} (hf : f ≫ φ = f') (hg : g ≫ φ = g') (h₀ : ι₀ ≫ a ≫ φ = f')
    (h₁ : ι₁ ≫ a ≫ φ = g') : IsIso (cylinderHom (a ≫ φ) h₀ h₁) := by
  obtain ⟨b, b₀, b₁, hb⟩ := exists_cylinderHom_eq (inv (cylinderHom a a₀ a₁))
  have e₁ := cylinderHom_postcomp_comp φ a₀ a₁ b₀ b₁ (ι₀_fst_assoc _ f) (ι₁_fst_assoc _ f)
    hf hg hf (by rw [hb, IsIso.hom_inv_id, cylinderHom_fst])
  have e₂ := cylinderHom_postcomp_comp φ b₀ b₁ a₀ a₁ (ι₀_fst_assoc _ g) (ι₁_fst_assoc _ g)
    hg hf hg (by rw [hb, IsIso.inv_hom_id, cylinderHom_fst])
  simp only [Category.assoc, hf, hg, cylinderHom_fst] at e₁ e₂
  exact ⟨_, e₁, e₂⟩

end Classes

section Triangles

variable [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y} {g : Y ⟶ X} {a : X ⊗ Δ[1] ⟶ X}
  {b c : Y ⊗ Δ[1] ⟶ Y}

omit [Quasicategory X] in
/-- Correcting the class of a transformation `g ≫ f ⟶ 𝟙` by the inverses of two whiskerings
makes it, with an invertible transformation `𝟙 ⟶ f ≫ g`, satisfy the left triangle identity. -/
theorem cylinderHom_left_triangle (a₀ : ι₀ ≫ a = 𝟙 X) (a₁ : ι₁ ≫ a = f ≫ g)
    (b₀ : ι₀ ≫ b = g ≫ f) (b₁ : ι₁ ≫ b = 𝟙 Y) (c₀ : ι₀ ≫ c = g ≫ f) (c₁ : ι₁ ≫ c = 𝟙 Y)
    (af₀ : ι₀ ≫ a ≫ f = f) (af₁ : ι₁ ≫ a ≫ f = f ≫ g ≫ f)
    (z₀ : ι₀ ≫ g ▷ Δ[1] ≫ a ≫ f = g ≫ f) (z₁ : ι₁ ≫ g ▷ Δ[1] ≫ a ≫ f = g ≫ f ≫ g ≫ f)
    (q₀ : ι₀ ≫ (g ≫ f) ▷ Δ[1] ≫ b = g ≫ f ≫ g ≫ f) (q₁ : ι₁ ≫ (g ≫ f) ▷ Δ[1] ≫ b = g ≫ f)
    [IsIso (cylinderHom (a ≫ f) af₀ af₁)] [IsIso (cylinderHom _ q₀ q₁)]
    [IsIso (cylinderHom _ z₀ z₁)]
    (hc : cylinderHom c c₀ c₁ =
      inv (cylinderHom _ q₀ q₁) ≫ inv (cylinderHom _ z₀ z₁) ≫ cylinderHom b b₀ b₁) :
    cylinderHom (a ≫ f) af₀ af₁ ≫ cylinderHom (f ▷ Δ[1] ≫ c) (g := f)
      (by rw [ι₀_comp_assoc, c₀]) (by rw [ι₁_comp_assoc, c₁, Category.comp_id]) = 𝟙 _ := by
  obtain ⟨p, p₀, p₁, hp⟩ := exists_cylinderHom_eq (inv (cylinderHom _ q₀ q₁))
  obtain ⟨r, r₀, r₁, hr⟩ := exists_cylinderHom_eq (inv (cylinderHom _ z₀ z₁))
  obtain ⟨d, d₀, d₁, hd⟩ := exists_cylinderHom_eq (cylinderHom r r₀ r₁ ≫ cylinderHom b b₀ b₁)
  have ecomp := cylinderHom_whiskerRight_comp f p₀ p₁ d₀ d₁ c₀ c₁ rfl rfl (Category.comp_id f)
    (by rw [hd, hc, hp, hr])
  have dcomp := cylinderHom_whiskerRight_comp f r₀ r₁ b₀ b₁ d₀ d₁ rfl rfl (Category.comp_id f)
    hd.symm
  have pinv := cylinderHom_whiskerRight_comp f p₀ p₁ q₀ q₁ (ι₀_fst_assoc _ (g ≫ f))
    (ι₁_fst_assoc _ (g ≫ f)) rfl rfl rfl (by rw [hp, IsIso.inv_hom_id, cylinderHom_fst])
  have rinv := cylinderHom_whiskerRight_comp f r₀ r₁ z₀ z₁ (ι₀_fst_assoc _ (g ≫ f ≫ g ≫ f))
    (ι₁_fst_assoc _ (g ≫ f ≫ g ≫ f)) rfl rfl rfl
    (by rw [hr, IsIso.inv_hom_id, cylinderHom_fst])
  simp only [whiskerRight_fst_assoc, cylinderHom_fst] at pinv rinv
  have i₁ := cylinderHom_interchange_of_eq a₀ a₁ af₀ af₁ (Category.id_comp f)
    (Category.id_comp _) (Category.assoc f g f) (Category.assoc f g (f ≫ g ≫ f))
  have i₂ := cylinderHom_interchange_of_eq a₀ a₁ (m := f ▷ Δ[1] ≫ b) (k := f ≫ g ≫ f)
    (k' := f) (by rw [ι₀_comp_assoc, b₀]) (by rw [ι₁_comp_assoc, b₁, Category.comp_id])
    (Category.id_comp _) (Category.id_comp f) (Category.assoc f g (f ≫ g ≫ f))
    (Category.assoc f g f)
  simp only [id_whiskerRight, Category.id_comp, comp_whiskerRight, Category.assoc] at i₁ i₂
  rw [cancel_epi] at i₁
  rw [i₁] at i₂
  simp only [comp_whiskerRight, Category.assoc] at pinv
  rw [← cancel_mono (cylinderHom (a ≫ f) af₀ af₁), Category.assoc, ← ecomp, ← dcomp,
    Category.assoc, Category.assoc, i₂, reassoc_of% rinv, pinv, Category.id_comp,
    Category.comp_id]

/-- For an invertible transformation `𝟙 ⟶ f ≫ g` and a transformation `g ≫ f ⟶ 𝟙` the left
triangle identity implies the right one, as soon as some transformation `g ≫ f ⟶ 𝟙` is
invertible. -/
theorem cylinderHom_right_triangle (a₀ : ι₀ ≫ a = 𝟙 X) (a₁ : ι₁ ≫ a = f ≫ g)
    (b₀ : ι₀ ≫ b = g ≫ f) (b₁ : ι₁ ≫ b = 𝟙 Y) (c₀ : ι₀ ≫ c = g ≫ f) (c₁ : ι₁ ≫ c = 𝟙 Y)
    [IsIso (cylinderHom a a₀ a₁)] [IsIso (cylinderHom b b₀ b₁)]
    (af₀ : ι₀ ≫ a ≫ f = f) (af₁ : ι₁ ≫ a ≫ f = f ≫ g ≫ f)
    (u₀ : ι₀ ≫ g ▷ Δ[1] ≫ a = g) (u₁ : ι₁ ≫ g ▷ Δ[1] ≫ a = g ≫ f ≫ g)
    (v₀ : ι₀ ≫ c ≫ g = g ≫ f ≫ g) (v₁ : ι₁ ≫ c ≫ g = g)
    (left : cylinderHom (a ≫ f) af₀ af₁ ≫ cylinderHom (f ▷ Δ[1] ≫ c) (g := f)
      (by rw [ι₀_comp_assoc, c₀]) (by rw [ι₁_comp_assoc, c₁, Category.comp_id]) = 𝟙 _) :
    cylinderHom _ u₀ u₁ ≫ cylinderHom _ v₀ v₁ = 𝟙 _ := by
  obtain ⟨w, w₀, w₁, hw⟩ := exists_cylinderHom_eq
    (cylinderHom _ u₀ u₁ ≫ cylinderHom _ v₀ v₁)
  rw [← hw]
  have ew := cylinderHom_whiskerRight_comp f u₀ u₁ v₀ v₁ w₀ w₁ (f' := f ≫ g) rfl rfl rfl
    hw.symm
  have i₁ := cylinderHom_interchange_of_eq a₀ a₁ a₀ a₁ (Category.id_comp (𝟙 X))
    (Category.id_comp _) (Category.comp_id _) (Category.assoc f g (f ≫ g))
  simp only [id_whiskerRight, Category.id_comp, Category.comp_id, comp_whiskerRight,
    Category.assoc] at i₁
  rw [cancel_epi] at i₁
  have l := cylinderHom_postcomp_comp g af₀ af₁
    (by rw [ι₀_comp_assoc, c₀] : ι₀ ≫ f ▷ Δ[1] ≫ c = f ≫ g ≫ f)
    (by rw [ι₁_comp_assoc, c₁, Category.comp_id] : ι₁ ≫ f ▷ Δ[1] ≫ c = f)
    (ι₀_fst_assoc _ f) (ι₁_fst_assoc _ f) (f' := f ≫ g) rfl
    (g' := f ≫ g ≫ f ≫ g) (by simp only [Category.assoc]) rfl
    (left.trans (cylinderHom_fst f _ _).symm)
  simp only [Category.assoc, cylinderHom_fst] at l
  rw [← i₁, l] at ew
  have ew' : cylinderHom (f ▷ Δ[1] ≫ w) (f := f ≫ g) (g := f ≫ g) _ _ =
      cylinderHom (fst _ Δ[1] ≫ f ≫ g) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) :=
    ew.symm.trans (cylinderHom_fst _ _ _).symm
  have eg := cylinderHom_whiskerRight_comp g (by rw [ι₀_comp_assoc, w₀])
    (by rw [ι₁_comp_assoc, w₁]) (ι₀_fst_assoc _ (f ≫ g)) (ι₁_fst_assoc _ (f ≫ g))
    (ι₀_fst_assoc _ (f ≫ g)) (ι₁_fst_assoc _ (f ≫ g)) rfl rfl rfl
    (by rw [ew', cylinderHom_fst, Category.comp_id] : cylinderHom (f ▷ Δ[1] ≫ w) _ _ ≫ _ = _)
  simp only [whiskerRight_fst_assoc, cylinderHom_fst, Category.comp_id] at eg
  have i₂ := cylinderHom_interchange_of_eq b₀ b₁ w₀ w₁ (Category.assoc g f g)
    (Category.assoc g f g) (Category.id_comp g) (Category.id_comp g)
  simp only [id_whiskerRight, Category.id_comp, comp_whiskerRight, Category.assoc] at i₂
  rw [eg, Category.id_comp] at i₂
  have := isIso_cylinderHom_postcomp g b₀ b₁ (Category.assoc _ _ _) (Category.id_comp g)
    (by rw [← Category.assoc, b₀, Category.assoc] : ι₀ ≫ b ≫ g = g ≫ f ≫ g)
    (by rw [← Category.assoc, b₁, Category.id_comp] : ι₁ ≫ b ≫ g = g)
  exact (cancel_epi _).1 (i₂.symm.trans (Category.comp_id _).symm)

end Triangles

/-- Two functors of quasicategories that are inverse up to invertible transformations are the
left and the right adjoint of an adjoint equivalence: the unit is kept and the counit is
corrected. -/
theorem exists_isAdjointEquivalence {C D : SSet.QCat.{u}} (F : C ⟶ D) (G : D ⟶ C)
    (hη : AreNaturallyEquivalent (𝟙 C.obj) (F.hom ≫ G.hom))
    (hε : AreNaturallyEquivalent (G.hom ≫ F.hom) (𝟙 D.obj)) :
    ∃ adj : InfinityCat.Adjunction F G, adj.IsAdjointEquivalence := by
  have := C.property
  have := D.property
  obtain ⟨a, a₀, a₁, ha⟩ := hη
  obtain ⟨b, b₀, b₁, hb⟩ := hε
  obtain ⟨f, hfdef⟩ : ∃ f, f = F.hom := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = G.hom := ⟨_, rfl⟩
  rw [← hfdef, ← hgdef] at a₁ b₀
  have := isIso_cylinderHom a a₀ a₁ ha
  have := isIso_cylinderHom b b₀ b₁ hb
  have af₀ : ι₀ ≫ a ≫ f = f := by rw [← Category.assoc, a₀, Category.id_comp]
  have af₁ : ι₁ ≫ a ≫ f = f ≫ g ≫ f := by rw [← Category.assoc, a₁, Category.assoc]
  have := isIso_cylinderHom_postcomp f a₀ a₁ (Category.id_comp f) (Category.assoc _ _ _) af₀ af₁
  have z₀ : ι₀ ≫ g ▷ Δ[1] ≫ a ≫ f = g ≫ f := by rw [ι₀_comp_assoc, af₀]
  have z₁ : ι₁ ≫ g ▷ Δ[1] ≫ a ≫ f = g ≫ f ≫ g ≫ f := by rw [ι₁_comp_assoc, af₁]
  have := isIso_cylinderHom_whiskerRight g af₀ af₁ rfl rfl z₀ z₁
  have q₀ : ι₀ ≫ (g ≫ f) ▷ Δ[1] ≫ b = g ≫ f ≫ g ≫ f := by
    rw [ι₀_comp_assoc, b₀, Category.assoc]
  have q₁ : ι₁ ≫ (g ≫ f) ▷ Δ[1] ≫ b = g ≫ f := by rw [ι₁_comp_assoc, b₁, Category.comp_id]
  have := isIso_cylinderHom_whiskerRight (g ≫ f) b₀ b₁ (Category.assoc _ _ _)
    (Category.comp_id _) q₀ q₁
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cylinderHom_eq
    (inv (cylinderHom _ q₀ q₁) ≫ inv (cylinderHom _ z₀ z₁) ≫ cylinderHom b b₀ b₁)
  have : IsIso (cylinderHom c c₀ c₁) := by rw [hc]; infer_instance
  have hcinv := isInvertibleTransformation_of_isIso_cylinderHom c c₀ c₁ inferInstance
  have left := cylinderHom_left_triangle a₀ a₁ b₀ b₁ c₀ c₁ af₀ af₁ z₀ z₁ q₀ q₁ hc
  have u₀ : ι₀ ≫ g ▷ Δ[1] ≫ a = g := by rw [ι₀_comp_assoc, a₀, Category.comp_id]
  have u₁ : ι₁ ≫ g ▷ Δ[1] ≫ a = g ≫ f ≫ g := by rw [ι₁_comp_assoc, a₁]
  have v₀ : ι₀ ≫ c ≫ g = g ≫ f ≫ g := by rw [← Category.assoc, c₀, Category.assoc]
  have v₁ : ι₁ ≫ c ≫ g = g := by rw [← Category.assoc, c₁, Category.id_comp]
  have right := cylinderHom_right_triangle a₀ a₁ b₀ b₁ c₀ c₁ af₀ af₁ u₀ u₁ v₀ v₁ left
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (cylinderHom_comp_iff af₀ af₁ _ _ (ι₀_fst_assoc _ f)
    (ι₁_fst_assoc _ f)).1 (left.trans (cylinderHom_fst f _ _).symm)
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (cylinderHom_comp_iff u₀ u₁ v₀ v₁ (ι₀_fst_assoc _ g)
    (ι₁_fst_assoc _ g)).1 (right.trans (cylinderHom_fst g _ _).symm)
  subst hfdef hgdef
  exact ⟨{ unit := a
           counit := c
           ι₀_unit := a₀
           ι₁_unit := a₁
           ι₀_counit := c₀
           ι₁_counit := c₁
           left_triangle := ⟨σ, σ₂, σ₀, σ₁⟩
           right_triangle := ⟨τ, τ₂, τ₀, τ₁⟩ },
    ha, hcinv⟩

end

end HomologyTheories
