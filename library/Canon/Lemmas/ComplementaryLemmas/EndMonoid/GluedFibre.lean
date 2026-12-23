import Canon.Lemmas.ComplementaryLemmas.ActionBar
import Canon.Lemmas.ComplementaryLemmas.CommaObject.Equivalence
import Canon.Lemmas.ComplementaryLemmas.EndMonoid.StrictFibre

/-!
# Homotopy fibres of glued objects

Let `E₀` and `E₁` lie over Kan complexes `N₀` and `N₁`, and let these map to `Z`.  Gluing along `Z`
gives comma objects over a comma object.  The homotopy fibre of the glued object over a point of the
glued base is the product of the two homotopy fibres.  The reason is that comma objects are base
changes: both sides are base changes of contractible objects over `N₀ × N₁`.

## Main results

* `ComplementaryLemmas.EndMonoid.isPullback_map`: comma objects are base changes.
* `ComplementaryLemmas.EndMonoid.isEquivalence_lift_map`: homotopy fibres of glued objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat Published2 SimplicialCategory

noncomputable section

namespace ComplementaryLemmas.EndMonoid

open ComplementaryLemmas.CommaObject (map_toArrow map_toProd map_source map_comp)

variable {E F B E' F' : SSet.{u}}

/-- **Comma objects are base changes.** The comma object of two maps that factor through `p'` and
`q'` is a base change of the comma object of `p'` and `q'`. -/
theorem isPullback_map {p : E ⟶ B} {q : F ⟶ B} {p' : E' ⟶ B} {q' : F' ⟶ B} (e : E ⟶ E')
    (f : F ⟶ F') (he : e ≫ p' = p ≫ 𝟙 B) (hf : f ≫ q' = q ≫ 𝟙 B) :
    IsPullback (CommaObject.map e f (𝟙 B) he hf) (comma.toProd p q) (comma.toProd p' q')
      (e ⊗ₘ f) := by
  refine IsPullback.of_right ?_ (map_toProd e f (𝟙 B) he hf)
    (FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds p' q')
  have h := FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds p q
  have h₁ : CommaObject.map e f (𝟙 B) he hf ≫ comma.toArrow p' q' = comma.toArrow p q :=
    (map_toArrow e f (𝟙 B) he hf).trans
      ((congrArg _ (eHomWhiskerLeft_id SSet Δ[1] B)).trans (Category.comp_id _))
  have h₂ : (e ⊗ₘ f) ≫ (p' ⊗ₘ q') = p ⊗ₘ q := by
    rw [tensorHom_comp_tensorHom, he, hf, Category.comp_id, Category.comp_id]
  rw [h₁, h₂]
  exact h

/-- A product with a fixed factor is a base change along the projection. -/
theorem isPullback_tensorHom_id_fst (e : E ⟶ E') :
    IsPullback (e ⊗ₘ 𝟙 F) (fst E F) (fst E' F) e :=
  ⟨⟨tensorHom_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.snd (s.fst ≫ snd _ _))
    (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simpa using s.condition.symm) (by simp))
    (fun s => lift_fst _ _) fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using h₂) (by simp [← h₁])⟩⟩

/-- The comma object of `e ≫ p'` and `q` is the base change along `e` of that of `p'` and `q`. -/
theorem isPullback_map_source {p : E ⟶ B} {q : F ⟶ B} {p' : E' ⟶ B} (e : E ⟶ E')
    (he : e ≫ p' = p ≫ 𝟙 B) (hf : 𝟙 F ≫ q = q ≫ 𝟙 B) :
    IsPullback (CommaObject.map e (𝟙 F) (𝟙 B) he hf) (CommaObject.source p q)
      (CommaObject.source p' q) e :=
  (isPullback_map e (𝟙 F) he hf).paste_vert (isPullback_tensorHom_id_fst e)

/-- A product of isofibrations is an isofibration. -/
theorem isIsofibration_tensorHom {f : E ⟶ E'} {g : F ⟶ F'} (hf : InfinityCat.IsIsofibration f)
    (hg : InfinityCat.IsIsofibration g) : InfinityCat.IsIsofibration (f ⊗ₘ g) := by
  have := hf.1
  have := hf.2.1
  have := hg.1
  have := hg.2.1
  have h₁ : InfinityCat.IsIsofibration (f ▷ F) := by
    have : Quasicategory (E' ⊗ F) := quasicategory_tensorObj E' F
    have h := (isPullback_tensorHom_id_fst (F := F) f).flip
    rw [tensorHom_id] at h
    exact hf.of_isPullback h
  have h₂ : InfinityCat.IsIsofibration (E' ◁ g) := by
    have : Quasicategory (E' ⊗ F') := quasicategory_tensorObj E' F'
    refine hg.of_isPullback (t := snd E' F) (g := snd E' F') ⟨⟨(whiskerLeft_snd _ _).symm⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.snd ≫ fst _ _) s.fst) (fun s => lift_snd _ _)
        (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simpa using s.condition))
        fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ (by simp [← h₂])
          (by simpa using h₁)⟩⟩
  rw [MonoidalCategory.tensorHom_def]
  exact h₁.trans h₂

/-- The map of comma objects given by a map of diagrams acts on the second source. -/
theorem map_target {B' : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B} {p' : E' ⟶ B'} {q' : F' ⟶ B'}
    (e : E ⟶ E') (f : F ⟶ F') (b : B ⟶ B') (he : e ≫ p' = p ≫ b) (hf : f ≫ q' = q ≫ b) :
    CommaObject.map e f b he hf ≫ CommaObject.target p' q' = CommaObject.target p q ≫ f :=
  (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ snd E' F') (map_toProd e f b he hf)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (tensorHom_snd e f)).trans
      (Category.assoc _ _ _).symm

/-- The two projections of a comma object together. -/
theorem lift_source_target {X : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (f : X ⟶ comma p q) :
    lift (f ≫ CommaObject.source p q) (f ≫ CommaObject.target p q) = f ≫ comma.toProd p q :=
  CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans (Category.assoc _ _ _).symm)
    ((lift_snd _ _).trans (Category.assoc _ _ _).symm)

/-- The product with the point is the other factor. -/
theorem isIso_fst_point (D : SSet.{u}) : IsIso (fst D (Δ[0] : SSet.{u})) :=
  ⟨lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _),
    lift_fst _ _⟩

/-- The comma object of the identity of a Kan complex and a point is contractible. -/
theorem isEquivalence_toPoint {D : SSet.{u}} [KanComplex D] (c : Δ[0] ⟶ D) :
    IsEquivalence (stdSimplex.isTerminalObj₀.from (comma (𝟙 D) c)) := by
  have := HomInitial.quasicategory_point.{u}
  have h := StrictPullback.isEquivalence_comma_id_snd c
  rwa [stdSimplex.isTerminalObj₀.hom_ext (comma.toProd (𝟙 D) c ≫ snd D Δ[0])
    (stdSimplex.isTerminalObj₀.from _)] at h

section Step

variable {E₀ E₁ N₀ N₁ Z : SSet.{u}} [Quasicategory E₀] [Quasicategory E₁] [KanComplex N₀]
  [KanComplex N₁] [Quasicategory Z] {o₀ : E₀ ⟶ N₀} {o₁ : E₁ ⟶ N₁} {p : N₀ ⟶ Z} {q : N₁ ⟶ Z}
  {p' : E₀ ⟶ Z} {q' : E₁ ⟶ Z} (hp : o₀ ≫ p = p' ≫ 𝟙 Z) (hq : o₁ ≫ q = q' ≫ 𝟙 Z)
  {c₀ : Δ[0] ⟶ N₀} {c₁ : Δ[0] ⟶ N₁} {c : Δ[0] ⟶ comma p q}
  (h₀ : 𝟙 Δ[0] ≫ c₀ = c ≫ CommaObject.source p q) (h₁ : 𝟙 Δ[0] ≫ c₁ = c ≫ CommaObject.target p q)

/-- **The homotopy fibre of a glued object is the product of the homotopy fibres.** Let objects `E₀`
over `N₀` and `E₁` over `N₁` be glued along `Z`.  The homotopy fibre of the result over a point of
the glued base is the product of the two homotopy fibres. -/
theorem isEquivalence_lift_map_of_comma : IsEquivalence (lift
    (CommaObject.map (CommaObject.source p' q') (𝟙 Δ[0]) (CommaObject.source p q)
      (map_source o₀ o₁ (𝟙 Z) hp hq).symm h₀)
    (CommaObject.map (CommaObject.target p' q') (𝟙 Δ[0]) (CommaObject.target p q)
      (map_target o₀ o₁ (𝟙 Z) hp hq).symm h₁) :
        comma (CommaObject.map o₀ o₁ (𝟙 Z) hp hq) c ⟶ comma o₀ c₀ ⊗ comma o₁ c₁) := by
  have := HomInitial.quasicategory_point.{u}
  have hD : KanComplex (comma p q) := FieldTheoryResults.DefectTriple.kanComplex_comma p q
  have : Quasicategory (N₀ ⊗ N₁) := quasicategory_tensorObj N₀ N₁
  have : Quasicategory (E₀ ⊗ E₁) := quasicategory_tensorObj E₀ E₁
  have hs : ∀ {D : SSet.{u}} [KanComplex D] (c : Δ[0] ⟶ D),
      InfinityCat.IsIsofibration (CommaObject.source (𝟙 D) c) := fun {D} _ c =>
    have : Quasicategory (D ⊗ Δ[0]) := quasicategory_tensorObj D Δ[0]
    have := isIso_fst_point D
    (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd (𝟙 D) c).trans (isIsofibration_isoMap _)
  let α : comma (𝟙 (comma p q)) c ⟶ comma (𝟙 N₀) c₀ ⊗ comma (𝟙 N₁) c₁ := lift
    (CommaObject.map (CommaObject.source p q) (𝟙 Δ[0]) (CommaObject.source p q)
      ((Category.comp_id _).trans (Category.id_comp _).symm) h₀)
    (CommaObject.map (CommaObject.target p q) (𝟙 Δ[0]) (CommaObject.target p q)
      ((Category.comp_id _).trans (Category.id_comp _).symm) h₁)
  refine isEquivalence_of_isPullback (α := α) (κ := 𝟙 (N₀ ⊗ N₁)) (ρ := 𝟙 (E₀ ⊗ E₁))
    ((hs c).trans (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd p q))
    (isIsofibration_tensorHom (hs c₀) (hs c₁)) ?_ ?_ ?_ ?_ ?_
    ((isPullback_map_source (p := CommaObject.map o₀ o₁ (𝟙 Z) hp hq) (q := c)
      (p' := 𝟙 (comma p q)) (CommaObject.map o₀ o₁ (𝟙 Z) hp hq) rfl rfl).paste_vert
        (isPullback_map o₀ o₁ hp hq))
    (isPullback_tensorHom (isPullback_map_source (p := o₀) (q := c₀) (p' := 𝟙 N₀) o₀ rfl rfl)
      (isPullback_map_source (p := o₁) (q := c₁) (p' := 𝟙 N₁) o₁ rfl rfl)) ?_ ?_
  · have := isIso_fst_point Δ[0]
    have : Quasicategory ((Δ[0] : SSet.{u}) ⊗ Δ[0]) := quasicategory_tensorObj _ _
    refine ((LanglandsTheory.isEquivalence_tensorHom (isEquivalence_toPoint c₀)
      (isEquivalence_toPoint c₁)).comp (isEquivalence_of_isIso (fst Δ[0] Δ[0]))).of_comp_right ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (α ≫ _) (stdSimplex.isTerminalObj₀.from _)]
    exact isEquivalence_toPoint c
  · exact isEquivalence_of_isIso (𝟙 _)
  · exact isEquivalence_of_isIso (𝟙 _)
  · rw [lift_map, map_source, map_source, Category.comp_id]
    exact lift_source_target _ _ _
  · rw [Category.id_comp, Category.comp_id]
  · rw [lift_map, comp_lift]
    exact congrArg₂ lift
      ((map_comp _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (by simp [map_source])
        (by simpa using h₀)).symm.trans
          (map_comp _ _ _ _ _ _ _ _ _ _ (map_source _ _ _ _ _).symm rfl (by simp) _ _))
      ((map_comp _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (by simp [map_target])
        (by simpa using h₁)).symm.trans
          (map_comp _ _ _ _ _ _ _ _ _ _ (map_target _ _ _ _ _).symm rfl (by simp) _ _))
  · rw [lift_map, map_source, map_source, Category.comp_id]
    exact lift_source_target _ _ _

variable {E₂ N₂ : SSet.{u}} {o₂ : E₂ ⟶ N₂} {c₂ : Δ[0] ⟶ N₂}

/-- **The homotopy fibre of a glued object is the product of the homotopy fibres**, for an object
that is glued up to equivalence. -/
theorem isEquivalence_lift_map {s : E₂ ⟶ comma p' q'} (hs : IsEquivalence s) {t : N₂ ⟶ comma p q}
    (ht : IsEquivalence t) (hst : s ≫ CommaObject.map o₀ o₁ (𝟙 Z) hp hq = o₂ ≫ t) {a₀ : E₂ ⟶ E₀}
    {a₁ : E₂ ⟶ E₁} {b₀ : N₂ ⟶ N₀} {b₁ : N₂ ⟶ N₁} (hs' : s ≫ comma.toProd p' q' = lift a₀ a₁)
    (ht' : t ≫ comma.toProd p q = lift b₀ b₁) (h₀ : a₀ ≫ o₀ = o₂ ≫ b₀) (h₁ : a₁ ≫ o₁ = o₂ ≫ b₁)
    (k₀ : 𝟙 Δ[0] ≫ c₀ = c₂ ≫ b₀) (k₁ : 𝟙 Δ[0] ≫ c₁ = c₂ ≫ b₁) :
    IsEquivalence (lift (CommaObject.map a₀ (𝟙 Δ[0]) b₀ h₀ k₀)
      (CommaObject.map a₁ (𝟙 Δ[0]) b₁ h₁ k₁) : comma o₂ c₂ ⟶ comma o₀ c₀ ⊗ comma o₁ c₁) := by
  have := HomInitial.quasicategory_point.{u}
  have ha₀ : s ≫ CommaObject.source p' q' = a₀ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hs').trans (lift_fst _ _))
  have ha₁ : s ≫ CommaObject.target p' q' = a₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hs').trans (lift_snd _ _))
  have hb₀ : t ≫ CommaObject.source p q = b₀ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) ht').trans (lift_fst _ _))
  have hb₁ : t ≫ CommaObject.target p q = b₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) ht').trans (lift_snd _ _))
  have e₁ := CommaObject.isEquivalence_map (q := c₂) (q' := c₂ ≫ t) hs
    (isEquivalence_of_isIso (𝟙 (Δ[0] : SSet.{u}))) ht hst (Category.id_comp _)
  have e₂ := e₁.comp (isEquivalence_lift_map_of_comma hp hq (c₀ := c₀) (c₁ := c₁) (c := c₂ ≫ t)
    (by rw [Category.assoc, hb₀, k₀]) (by rw [Category.assoc, hb₁, k₁]))
  rw [comp_lift] at e₂
  refine Eq.mp (congrArg IsEquivalence (congrArg₂ lift ?_ ?_)) e₂
  · exact (map_comp _ _ _ _ _ _ _ _ _ _ ha₀.symm (Category.id_comp _).symm hb₀.symm _ _).symm
  · exact (map_comp _ _ _ _ _ _ _ _ _ _ ha₁.symm (Category.id_comp _).symm hb₁.symm _ _).symm

end Step

end ComplementaryLemmas.EndMonoid
