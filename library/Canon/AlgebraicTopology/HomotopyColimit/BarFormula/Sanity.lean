import Canon.AlgebraicTopology.HomotopyColimit.BarFormula
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Limits.Lattice

section

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory SimplexCategory
  HomotopicalAlgebra Simplicial

namespace BarFormulaSanity

/-- Squares of the coordinates are unchanged by pushing forward along an injection. -/
theorem sum_sq_filter_of_injective {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : α → ℝ) :
    ∑ b, (∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), s a) ^ 2 = ∑ a, s a ^ 2 := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun a ↦ s a ^ 2)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases (Finset.univ.filter (fun a ↦ f a = b)).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp only [h, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · have hs : Finset.univ.filter (fun a' ↦ f a' = b) = {a} := by
      ext a'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ha ⊢
      exact ⟨fun h' ↦ hf (h'.trans ha.symm), fun h' ↦ h' ▸ ha⟩
    simp only [hs, Finset.sum_singleton]

/-- The bifunctor whose coend is `‖X‖`. -/
noncomputable abbrev fatBifunctor (X : SimplicialObject TopCat.{0}) :=
  (realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
    (SemiSimplexCategory.toSimplexCategory.op ⋙ X)

/-- Degenerate case: the fat realization of the empty simplicial space is empty. -/
theorem fatGeometricRealization_empty :
    IsEmpty (SimplicialObject.fatGeometricRealization.obj
      ((SimplicialObject.const TopCat.{0}).obj (TopCat.of PEmpty))) := by
  refine ⟨fun x ↦ ?_⟩
  let f := coend.desc (F := fatBifunctor ((SimplicialObject.const TopCat.{0}).obj
      (TopCat.of PEmpty))) (X := TopCat.of PEmpty)
    (fun _ ↦ CartesianMonoidalCategory.fst _ _) (fun _ _ _ ↦ by ext p; exact Subsingleton.elim _ _)
  exact PEmpty.elim (f x)

/-- `u ↦ Σₖ uₖ²` on the topological simplex `Δ^n`. -/
noncomputable def sumSq (n : SimplexCategory) : toTop.{0}.obj n ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨fun u ↦ ∑ k, ((ULift.down u : stdSimplex ℝ (Fin (n.len + 1))) : _ → ℝ) k ^ 2,
    continuous_finsetSum _ fun k _ ↦ by
      refine Continuous.pow ?_ 2
      exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_uliftDown)⟩

theorem sumSq_map {i j : SemiSimplexCategory} (g : i ⟶ j)
    (u : toTop.{0}.obj (SemiSimplexCategory.toSimplexCategory.obj i)) :
    sumSq (SemiSimplexCategory.toSimplexCategory.obj j)
        (toTop.{0}.map (SemiSimplexCategory.toSimplexCategory.map g) u) =
      sumSq (SemiSimplexCategory.toSimplexCategory.obj i) u := by
  have hg : Function.Injective (SemiSimplexCategory.toSimplexCategory.map g).toOrderHom :=
    SimplexCategory.mono_iff_injective.1 inferInstance
  change ∑ k, (FunOnFinite.linearMap ℝ ℝ (SemiSimplexCategory.toSimplexCategory.map g).toOrderHom
    (ULift.down u).1 k) ^ 2 = _
  simp only [FunOnFinite.linearMap_apply_apply]
  exact sum_sq_filter_of_injective _ hg _

/-- The face-invariant function `‖*‖ → ℝ`, `[x, u] ↦ Σₖ uₖ²`. -/
noncomputable def fatPointSumSq :
    SimplicialObject.fatGeometricRealization.obj
      ((SimplicialObject.const TopCat.{0}).obj (TopCat.of PUnit)) ⟶ TopCat.of ℝ :=
  coend.desc (F := fatBifunctor ((SimplicialObject.const TopCat.{0}).obj (TopCat.of PUnit)))
    (fun j ↦ CartesianMonoidalCategory.snd _ _ ≫
      sumSq (SemiSimplexCategory.toSimplexCategory.obj j))
    (fun _ _ g ↦ by ext p; exact (sumSq_map g p.2).symm)

/-- The fat realization of the constant simplicial point is not a point: the images of
the vertex `(1, 0)` and the barycentre `(1/2, 1/2)` of `Δ^1` are distinct. -/
theorem fatGeometricRealization_point_not_subsingleton :
    ¬ Subsingleton (SimplicialObject.fatGeometricRealization.obj
      ((SimplicialObject.const TopCat.{0}).obj (TopCat.of PUnit))) := by
  intro h
  let F := fatBifunctor ((SimplicialObject.const TopCat.{0}).obj (TopCat.of PUnit))
  let j : SemiSimplexCategory := ⦋1⦌ₛ
  let v : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 0
  let m : stdSimplex ℝ (Fin 2) := ⟨![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
    by
      simp only [one_div, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num⟩
  have key (u : stdSimplex ℝ (Fin 2)) :
      fatPointSumSq (coend.ι F j ((PUnit.unit, ULift.up u) : PUnit × ULift _)) =
        ∑ k, (u : Fin 2 → ℝ) k ^ 2 :=
    ConcreteCategory.congr_hom (coend.ι_desc (F := F) _ _ j) _
  have := (key v).symm.trans ((congrArg fatPointSumSq (h.elim _ _)).trans (key m))
  simp only [Fin.isValue, stdSimplex.vertex_coe, Fin.sum_univ_two, Pi.single_eq_same, one_pow,
    ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
    OfNat.ofNat_ne_zero, zero_pow, add_zero, one_div, v, m] at this
  have h2 : (1 : ℝ) = 2⁻¹ ^ 2 + 2⁻¹ ^ 2 := this
  norm_num at h2

/-- The category `{0 < 1}`. -/
abbrev TwoPoints : Type := Fin 2

/-- `B_I(1)` for `I = {0 < 1}` has a single vertex: `1↓I` has one object. -/
theorem underNerveDiagram_one_vertex :
    Subsingleton ((SSet.underNerveDiagram TwoPoints).obj (op 1) _⦋0⦌) := by
  have key : ∀ A B : Under (1 : TwoPoints), A = B := by
    rintro ⟨⟨⟨⟩⟩, a, f⟩ ⟨⟨⟨⟩⟩, b, g⟩
    obtain rfl : a = 1 := le_antisymm (Fin.le_last a) (leOfHom f)
    obtain rfl : b = 1 := le_antisymm (Fin.le_last b) (leOfHom g)
    obtain rfl : f = g := Subsingleton.elim _ _
    rfl
  exact ⟨fun F G ↦ ComposableArrows.ext₀ (Opposite.unop_injective (key _ _))⟩

/-- `B_I(0)` for `I = {0 < 1}` has two distinct vertices, `0 ≤ 0` and `0 ≤ 1`: the diagram uses
the comma categories `i↓I`, not `I↓i`. -/
theorem underNerveDiagram_zero_two_vertices :
    ¬ Subsingleton ((SSet.underNerveDiagram TwoPoints).obj (op 0) _⦋0⦌) := by
  intro h
  have := congrArg (fun F : ComposableArrows (Under (0 : TwoPoints))ᵒᵖ 0 ↦ (F.obj 0).unop.right)
    (h.elim (ComposableArrows.mk₀ (op (Under.mk (homOfLE (le_refl (0 : TwoPoints))))))
      (ComposableArrows.mk₀ (op (Under.mk (homOfLE (Fin.zero_le (1 : TwoPoints)))))))
  exact absurd this (by decide)

/-- `B_I(0)` for `I = {0 < 1}`: the image `0 ≤ 1` of the vertex of `B_I(1)` under `B_I(0 ≤ 1)`
has an edge to every vertex. Catches a diagram built on the nerve of `i↓I` rather than of
`(i↓I)ᵒᵖ`, where that vertex is terminal and has no edge to `0 ≤ 0`.
Catalogue: ht-not-notation-b-i-for-the-overcategory-classifying-space-diagram. -/
theorem underNerveDiagram_map_vertex_initial :
    ∀ (v : (SSet.underNerveDiagram (Fin 2)).obj (op 1) _⦋0⦌)
      (u : (SSet.underNerveDiagram (Fin 2)).obj (op 0) _⦋0⦌),
      ∃ e : (SSet.underNerveDiagram (Fin 2)).obj (op 0) _⦋1⦌,
        ((SSet.underNerveDiagram (Fin 2)).obj (op 0)).δ 1 e =
          ((SSet.underNerveDiagram (Fin 2)).map (op (homOfLE (Fin.zero_le (1 : Fin 2))))).app
            _ v ∧
        ((SSet.underNerveDiagram (Fin 2)).obj (op 0)).δ 0 e = u := by
  intro v u
  refine ⟨ComposableArrows.mk₁ (X₀ := ((SSet.underNerveDiagram (Fin 2)).map
      (op (homOfLE (Fin.zero_le (1 : Fin 2))))).app _ v |>.obj 0) (X₁ := u.obj 0)
    (Quiver.Hom.op (Under.homMk (homOfLE ((Fin.le_last _).trans (leOfHom (v.obj 0).unop.hom)))
      (Subsingleton.elim _ _))), ?_, ?_⟩
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl

/-- Agreement: Dugger's bar formula `hocolim_I D = D ⊗_I B_I` is the definition of `TopCat.hocolim`
with `B_I = underClassifyingDiagram I`. -/
theorem hocolim_eq_coendTensor {J : Type} [SmallCategory J] (D : J ⥤ TopCat.{0}) :
    TopCat.hocolim.{0, 0} D =
      TopCat.coendTensor (TopCat.underClassifyingDiagram.{0, 0} J) D :=
  rfl

section KanExtension

variable {C D M : Type} [SmallCategory C] [SmallCategory D] [Category.{0} M]
  [CategoryWithWeakEquivalences M]

theorem functorCategory_le_isomorphisms (h : weakEquivalences M ≤ isomorphisms M) :
    (weakEquivalences M).functorCategory C ≤ isomorphisms (C ⥤ M) :=
  fun _ _ f hf ↦ (NatTrans.isIso_iff_isIso_app f).2 fun j ↦ h _ (hf j)

/-- Agreement: if every weak equivalence of `M` is an isomorphism, the ordinary left Kan
extension functor `Lan_K` (with identity localizations and identity unit) is a homotopy left Kan
extension. -/
theorem lan_isHomotopyLeftKanExtension (h : weakEquivalences M ≤ isomorphisms M) (K : C ⥤ D)
    [∀ F : C ⥤ M, K.HasLeftKanExtension F] :
    haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := C) h)
    haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := D) h)
    Functor.IsHomotopyLeftKanExtension (𝟭 (C ⥤ M)) (𝟭 (D ⥤ M)) K K.lan (𝟙 K.lan) :=
  haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := C) h)
  haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := D) h)
  Functor.isLeftDerivedFunctor_of_inverts _ K.lan
    (Iso.refl _ : 𝟭 (C ⥤ M) ⋙ K.lan ≅ K.lan ⋙ 𝟭 (D ⥤ M))

/-- Agreement: if every weak equivalence of `M` is an isomorphism, `Ran_K` is a homotopy right
Kan extension. -/
theorem ran_isHomotopyRightKanExtension (h : weakEquivalences M ≤ isomorphisms M) (K : C ⥤ D)
    [∀ F : C ⥤ M, K.HasRightKanExtension F] :
    haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := C) h)
    haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := D) h)
    Functor.IsHomotopyRightKanExtension (𝟭 (C ⥤ M)) (𝟭 (D ⥤ M)) K K.ran (𝟙 K.ran) :=
  haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := C) h)
  haveI := Functor.IsLocalization.for_id _ (functorCategory_le_isomorphisms (C := D) h)
  Functor.isRightDerivedFunctor_of_inverts _ K.ran
    (Iso.refl _ : 𝟭 (C ⥤ M) ⋙ K.ran ≅ K.ran ⋙ 𝟭 (D ⥤ M))

/-- Characterisation: if `Lan_K ⋙ LD` sends objectwise weak equivalences to isomorphisms
(`Lan_K` is homotopical), the functor it induces on `Ho(M^C)` is the homotopy left Kan
extension. -/
theorem lift_isHomotopyLeftKanExtension {HC HD : Type} [Category.{0} HC] [Category.{0} HD]
    (LC : (C ⥤ M) ⥤ HC) (LD : (D ⥤ M) ⥤ HD)
    [LC.IsLocalization ((weakEquivalences M).functorCategory C)]
    [LD.IsLocalization ((weakEquivalences M).functorCategory D)] (K : C ⥤ D)
    [∀ F : C ⥤ M, K.HasLeftKanExtension F]
    (hK : ((weakEquivalences M).functorCategory C).IsInvertedBy (K.lan ⋙ LD)) :
    Functor.IsHomotopyLeftKanExtension LC LD K (Localization.lift _ hK LC)
      (Localization.fac _ hK LC).hom :=
  inferInstanceAs (Functor.IsLeftDerivedFunctor _ _ _)

end KanExtension

/-- Non-instance: with the isomorphisms as weak equivalences and identity localizations, no
transformation from the constant empty diagram to `Lan_K` (`K = 𝟭`) is a homotopy left Kan
extension, since none is invertible. Catches a definition that accepts any comparison `α` and
drops its universal property.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem not_isHomotopyLeftKanExtension_empty :
    ∀ [CategoryWithWeakEquivalences Type], weakEquivalences Type = isomorphisms Type →
      ∀ [(𝟭 (Discrete PUnit.{1} ⥤ Type)).IsLocalization
          ((weakEquivalences Type).functorCategory (Discrete PUnit.{1}))]
        (α : 𝟭 (Discrete PUnit.{1} ⥤ Type) ⋙ (Functor.const _).obj ((Functor.const _).obj PEmpty)
          ⟶ (𝟭 (Discrete PUnit.{1})).lan ⋙ 𝟭 (Discrete PUnit.{1} ⥤ Type)),
        ¬ Functor.IsHomotopyLeftKanExtension (𝟭 (Discrete PUnit.{1} ⥤ Type))
          (𝟭 (Discrete PUnit.{1} ⥤ Type)) (𝟭 (Discrete PUnit.{1}))
          ((Functor.const _).obj ((Functor.const _).obj PEmpty)) α := by
  intro _ hW _ α h
  have hF : ((weakEquivalences Type).functorCategory (Discrete PUnit.{1})).IsInvertedBy
      ((𝟭 (Discrete PUnit.{1})).lan ⋙ 𝟭 _) := fun _ _ f hf ↦ by
    have : IsIso f := (NatTrans.isIso_iff_isIso_app f).2 fun j ↦ by
      have := hf j
      rw [hW] at this
      exact this
    infer_instance
  obtain ⟨β, -, -⟩ := (Functor.isLeftDerivedFunctor_iff_of_inverts _ _ hF).1 h
  let F0 : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj PUnit
  exact PEmpty.elim ((β.app F0).app ⟨⟨⟩⟩
    (((𝟭 (Discrete PUnit.{1})).lanUnit.app F0).app ⟨⟨⟩⟩ PUnit.unit))

/-- Characterisation on a non-homotopical `Lan_K`: `M = Set Bool` with `s ⟶ t` a weak
equivalence when `r s ↔ r t` for `r s = (s = univ)`, localized by `r` onto `Prop`, which is
coreflective via `i P = {_ | P}`; `K : Discrete Bool ⥤ *`, so `Lan_K` is the union. `Lan_K` is not
homotopical (`({false}, {true})` and `(∅, ∅)` are equivalent, their unions are not), and its total
left derived functor is `Y ↦ r (Lan_K (i ∘ Y))` (precompose with the coreflection), whose
comparison `α` at `({false}, {true})` is `False ⟶ True`, not invertible. Catches a definition that
asks only that `α` be invertible.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem setBool_isHomotopyLeftKanExtension :
    ∀ [CategoryWithWeakEquivalences (Set Bool)] (r : Set Bool ⥤ Prop) (i : Prop ⥤ Set Bool),
      (∀ s, r.obj s = ∀ b, b ∈ s) → (∀ P, i.obj P = {_b | P}) →
      weakEquivalences (Set Bool) = (isomorphisms Prop).inverseImage r →
      ∀ [((Functor.whiskeringRight (Discrete Bool) _ _).obj r).IsLocalization
          ((weakEquivalences (Set Bool)).functorCategory (Discrete Bool))]
        [((Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r).IsLocalization
          ((weakEquivalences (Set Bool)).functorCategory (Discrete PUnit.{1}))]
        (ε : (Functor.whiskeringRight (Discrete Bool) _ _).obj r ⋙
          (Functor.whiskeringRight (Discrete Bool) _ _).obj i ⟶ 𝟭 _),
        Functor.IsHomotopyLeftKanExtension ((Functor.whiskeringRight (Discrete Bool) _ _).obj r)
          ((Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r) (Functor.star (Discrete Bool))
          ((Functor.whiskeringRight (Discrete Bool) _ _).obj i ⋙
            (Functor.star (Discrete Bool)).lan ⋙
              (Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r)
          (Functor.whiskerRight ε ((Functor.star (Discrete Bool)).lan ⋙
            (Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r)) := by
  intro _ r i hr hi _ _ _ ε
  refine ⟨⟨⟨IsTerminal.ofUniqueHom (fun s ↦ CostructuredArrow.homMk
    { app := fun Y ↦ s.left.map ({ app := fun c ↦ homOfLE (by
          show Y.obj c ≤ r.obj (i.obj (Y.obj c))
          rw [hr, hi]
          exact fun h _ ↦ h) } : Y ⟶ (Y ⋙ i) ⋙ r) ≫ s.hom.app (Y ⋙ i)
      naturality := fun _ _ _ ↦ by ext; exact Subsingleton.elim _ _ }
    (by ext; exact Subsingleton.elim _ _)) fun _ _ ↦ ?_⟩⟩⟩
  exact CostructuredArrow.hom_ext _ _ (by ext; exact Subsingleton.elim _ _)

section PointSet

variable {C D M : Type} [SmallCategory C] [SmallCategory D] [Category.{0} M]
  [CategoryWithWeakEquivalences M] {HC HD : Type} [Category.{0} HC] [Category.{0} HD]
  (LC : (C ⥤ M) ⥤ HC) (LD : (D ⥤ M) ⥤ HD)
  [LC.IsLocalization ((weakEquivalences M).functorCategory C)]
  [LD.IsLocalization ((weakEquivalences M).functorCategory D)] (K : C ⥤ D)

/-- Agreement: a homotopical `Lan_K` (it sends objectwise weak equivalences to objectwise weak
equivalences) is, with the identity `Lan_K ⟶ Lan_K`, a point-set homotopy left Kan extension.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem lan_isPointSetHomotopyLeftKanExtension [∀ F : C ⥤ M, K.HasLeftKanExtension F]
    (hK : (weakEquivalences M).functorCategory C ≤
      ((weakEquivalences M).functorCategory D).inverseImage K.lan) :
    Functor.IsPointSetHomotopyLeftKanExtension LC LD K K.lan (𝟙 K.lan) := by
  refine ⟨hK, ?_⟩
  rw [Functor.whiskerRight_id', Category.comp_id]
  exact Functor.isLeftDerivedFunctor_of_inverts _ _ (Localization.fac _ _ _)

/-- Agreement: a homotopical `Ran_K` is, with the identity `Ran_K ⟶ Ran_K`, a point-set homotopy
right Kan extension.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem ran_isPointSetHomotopyRightKanExtension [∀ F : C ⥤ M, K.HasRightKanExtension F]
    (hK : (weakEquivalences M).functorCategory C ≤
      ((weakEquivalences M).functorCategory D).inverseImage K.ran) :
    Functor.IsPointSetHomotopyRightKanExtension LC LD K K.ran (𝟙 K.ran) := by
  refine ⟨hK, ?_⟩
  rw [Functor.whiskerRight_id', Category.id_comp]
  exact Functor.isRightDerivedFunctor_of_inverts _ _ (Localization.fac _ _ _)

/-- Characterisation: a point-set homotopy left Kan extension `(LF, l)` yields a total one on the
homotopy categories.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem isPointSetHomotopyLeftKanExtension_total [∀ F : C ⥤ M, K.HasLeftKanExtension F]
    (LF : (C ⥤ M) ⥤ (D ⥤ M)) (l : LF ⟶ K.lan)
    (h : Functor.IsPointSetHomotopyLeftKanExtension LC LD K LF l) :
    ∃ (F' : HC ⥤ HD) (α : LC ⋙ F' ⟶ K.lan ⋙ LD), Functor.IsHomotopyLeftKanExtension LC LD K F' α :=
  ⟨_, _, h.choose_spec⟩

/-- Characterisation: a point-set homotopy right Kan extension `(RF, r)` yields a total one on
the homotopy categories.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem isPointSetHomotopyRightKanExtension_total [∀ F : C ⥤ M, K.HasRightKanExtension F]
    (RF : (C ⥤ M) ⥤ (D ⥤ M)) (r : K.ran ⟶ RF)
    (h : Functor.IsPointSetHomotopyRightKanExtension LC LD K RF r) :
    ∃ (F' : HC ⥤ HD) (α : K.ran ⋙ LD ⟶ LC ⋙ F'),
      Functor.IsHomotopyRightKanExtension LC LD K F' α :=
  ⟨_, _, h.choose_spec⟩

end PointSet

/-- Probe (point-set against total level): in the model of `setBool_isHomotopyLeftKanExtension`,
where a total homotopy left Kan extension exists, `Lan_K` (the union) is not a point-set one: the
objectwise weak equivalence `(∅, ∅) ⟶ ({false}, {true})` goes to `∅ ⟶ univ`, which is not a weak
equivalence, so `Lan_K` is not homotopical. Catches a definition that asks only for a total
derived functor with a comparison through `LF`.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem setBool_lan_not_isPointSetHomotopyLeftKanExtension :
    ∀ [CategoryWithWeakEquivalences (Set Bool)] (r : Set Bool ⥤ Prop),
      (∀ s, r.obj s = ∀ b, b ∈ s) →
      weakEquivalences (Set Bool) = (isomorphisms Prop).inverseImage r →
      ∀ [((Functor.whiskeringRight (Discrete Bool) _ _).obj r).IsLocalization
          ((weakEquivalences (Set Bool)).functorCategory (Discrete Bool))]
        [((Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r).IsLocalization
          ((weakEquivalences (Set Bool)).functorCategory (Discrete PUnit.{1}))],
        ¬ Functor.IsPointSetHomotopyLeftKanExtension
          ((Functor.whiskeringRight (Discrete Bool) _ _).obj r)
          ((Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r) (Functor.star (Discrete Bool))
          (Functor.star (Discrete Bool)).lan (𝟙 _) := by
  intro _ r hr hW _ _ ⟨h, _⟩
  let X : Discrete Bool ⥤ Set Bool := Discrete.functor fun c ↦ {c}
  let Y : Discrete Bool ⥤ Set Bool := (Functor.const _).obj ∅
  let f : Y ⟶ X := { app := fun _ ↦ homOfLE (Set.empty_subset _) }
  have hf : (weakEquivalences (Set Bool)).functorCategory (Discrete Bool) f := fun ⟨c⟩ ↦ by
    rw [hW]
    refine ⟨⟨homOfLE fun hc ↦ ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have hc' : ∀ b, b ∈ X.obj ⟨c⟩ := Eq.mp (hr _) hc
    have h1 : ∀ b : Bool, b = c := fun b ↦ hc' b
    exact absurd ((h1 true).trans (h1 false).symm) (by decide)
  have hL := h f hf ⟨⟨⟩⟩
  rw [hW] at hL
  have : IsIso (r.map (((Functor.star (Discrete Bool)).lan.map f).app ⟨⟨⟩⟩)) := hL
  have hX : ∀ b, b ∈ ((Functor.star (Discrete Bool)).lan.obj X).obj ⟨⟨⟩⟩ :=
    fun b ↦ (((Functor.star (Discrete Bool)).lanUnit.app X).app ⟨b⟩).le rfl
  let e : Y ⟶ Functor.star (Discrete Bool) ⋙
      (Functor.const (Discrete PUnit.{1})).obj (∅ : Set Bool) :=
    { app := fun _ ↦ homOfLE le_rfl }
  have hY := ((((Functor.star (Discrete Bool)).lanAdjunction (Set Bool)).homEquiv _ _).symm
    e).app ⟨⟨⟩⟩
  have hR : ∀ b, b ∈ ((Functor.star (Discrete Bool)).lan.obj Y).obj ⟨⟨⟩⟩ :=
    Eq.mp (hr _) ((inv (r.map (((Functor.star (Discrete Bool)).lan.map f).app ⟨⟨⟩⟩))).le
      (Eq.mpr (hr _) hX))
  exact hY.le (hR true)

/-- Probe (point-set against total level), right side: `M = Set Bool` with `s ⟶ t` a weak
equivalence when `r s ↔ r t` for `r s = (s ≠ ∅)`, `K : Discrete Bool ⥤ *`, so `Ran_K` is the
intersection. `Ran_K` is not a point-set homotopy right Kan extension: the objectwise weak
equivalence `({false}, {true}) ⟶ (univ, univ)` goes to `∅ ⟶ univ`, which is not a weak
equivalence, so `Ran_K` is not homotopical. Catches a definition that asks only for a total
derived functor with a comparison through `RF`.
Catalogue: ht-con-homotopy-kan-extension. -/
theorem setBool_ran_not_isPointSetHomotopyRightKanExtension :
    ∀ [CategoryWithWeakEquivalences (Set Bool)] (r : Set Bool ⥤ Prop),
      (∀ s, r.obj s = ∃ b, b ∈ s) →
      weakEquivalences (Set Bool) = (isomorphisms Prop).inverseImage r →
      ∀ [((Functor.whiskeringRight (Discrete Bool) _ _).obj r).IsLocalization
          ((weakEquivalences (Set Bool)).functorCategory (Discrete Bool))]
        [((Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r).IsLocalization
          ((weakEquivalences (Set Bool)).functorCategory (Discrete PUnit.{1}))],
        ¬ Functor.IsPointSetHomotopyRightKanExtension
          ((Functor.whiskeringRight (Discrete Bool) _ _).obj r)
          ((Functor.whiskeringRight (Discrete PUnit.{1}) _ _).obj r) (Functor.star (Discrete Bool))
          (Functor.star (Discrete Bool)).ran (𝟙 _) := by
  intro _ r hr hW _ _ ⟨h, _⟩
  let X : Discrete Bool ⥤ Set Bool := Discrete.functor fun c ↦ {c}
  let Y : Discrete Bool ⥤ Set Bool := (Functor.const _).obj Set.univ
  let f : X ⟶ Y := { app := fun _ ↦ homOfLE (Set.subset_univ _) }
  have hf : (weakEquivalences (Set Bool)).functorCategory (Discrete Bool) f := fun ⟨c⟩ ↦ by
    rw [hW]
    refine ⟨⟨homOfLE fun _ ↦ ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    exact Eq.mpr (hr (X.obj ⟨c⟩)) ⟨c, rfl⟩
  have hL := h f hf ⟨⟨⟩⟩
  rw [hW] at hL
  have : IsIso (r.map (((Functor.star (Discrete Bool)).ran.map f).app ⟨⟨⟩⟩)) := hL
  let e : Functor.star (Discrete Bool) ⋙
      (Functor.const (Discrete PUnit.{1})).obj (Set.univ : Set Bool) ⟶ Y :=
    { app := fun _ ↦ homOfLE le_rfl }
  have hY := ((((Functor.star (Discrete Bool)).ranAdjunction (Set Bool)).homEquiv _ _)
    e).app ⟨⟨⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∈ ((Functor.star (Discrete Bool)).ran.obj X).obj ⟨⟨⟩⟩ :=
    Eq.mp (hr _) ((inv (r.map (((Functor.star (Discrete Bool)).ran.map f).app ⟨⟨⟩⟩))).le
      (Eq.mpr (hr _) ⟨true, hY.le (Set.mem_univ true)⟩))
  have h1 : ∀ c : Bool, b = c := fun c ↦
    (((Functor.star (Discrete Bool)).ranCounit.app X).app ⟨c⟩).le hb
  exact absurd ((h1 true).symm.trans (h1 false)) (by decide)

end BarFormulaSanity

end
