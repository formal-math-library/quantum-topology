import Canon.AlgebraicTopology.Quasicategory.Stable.Filtered
import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence.Sanity

universe u u' v'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Pretriangulated

noncomputable section

namespace SSet.FilteredSanity

/-- `Y` is subterminal: any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{0}) : Prop := ∀ ⦃Z : SSet.{0}⦄ (a b : Z ⟶ Y), a = b

/-- `Δ⁰` is subterminal. -/
theorem subterminal_point : Subterminal (Δ[0] : SSet.{0}) :=
  fun _ a b => stdSimplex.isTerminalObj₀.hom_ext a b

/-- Internal homs into a subterminal object are subterminal. -/
theorem subterminal_ihom {A Y : SSet.{0}} (hY : Subterminal Y) : Subterminal ((ihom A).obj Y) :=
  fun _ _ _ => uncurry_injective (hY _ _)

/-- Products of subterminal objects are subterminal. -/
theorem subterminal_tensor {A B : SSet.{0}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

/-- Pullbacks of subterminal objects are subterminal. -/
theorem subterminal_pullback {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ => pullback.hom_ext (hA _ _) (hB _ _)

/-- The constant vertex of `Fun(A, Y)` at a point of `Y`. -/
def ptIhom {A Y : SSet.{0}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

/-- A pointed subterminal simplicial set is a trivial fibration over the point. -/
theorem trivialFibrations_toUnit {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ =>
    ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

/-- Every vertex of a pointed subterminal simplicial set is terminal and initial. -/
theorem terminal_initial {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v : Y _⦋0⦌) :
    IsHomTerminal Y v ∧ IsHomInitial Y v := by
  have hs (v w : Y _⦋0⦌) : Subterminal (homSpace Y v w) := by
    unfold homSpace; exact subterminal_pullback (subterminal_ihom hY) subterminal_point
  have pt (v w : Y _⦋0⦌) : Δ[0] ⟶ homSpace Y v w := by
    unfold homSpace; exact pullback.lift (ptIhom p) (𝟙 _) (subterminal_tensor hY hY _ _)
  exact ⟨fun w => trivialFibrations_toUnit (hs w v) (pt w v),
    fun w => trivialFibrations_toUnit (hs v w) (pt v w)⟩

/-- A subterminal simplicial set has at most one `n`-simplex. -/
theorem simplex_eq_of_subterminal {X : SSet.{0}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) :
    a = b :=
  SSet.yonedaEquiv.symm.injective (hX _ _)

/-- Every square of `Δ⁰` is a pushout square. -/
theorem isPushoutSquare_point {x'' x y'' y : (Δ[0] : SSet.{0}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hY := subterminal_point
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    subterminal_pullback (subterminal_ihom (subterminal_ihom hY)) hY
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') :=
    pullback.lift (ptIhom (ptIhom (𝟙 _))) (𝟙 _)
      (subterminal_tensor (subterminal_ihom (subterminal_ihom hY))
        (subterminal_ihom (subterminal_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, (terminal_initial hs pt _).2⟩

/-- The vertex of `Δ⁰` is a zero object. -/
theorem isZeroVertex_point (v : (Δ[0] : SSet.{0}) _⦋0⦌) : IsZeroVertex Δ[0] v :=
  ⟨(terminal_initial subterminal_point (𝟙 _) v).2,
    (terminal_initial subterminal_point (𝟙 _) v).1⟩

/-- The topological realisation of a simplicial set without vertices is empty. -/
theorem toTop_isEmpty (X : SSet.{u}) (hX : ¬ X.Nonempty) : IsEmpty (toTop.obj X) :=
  ⟨fun x => ((IsInitial.isInitialObj toTop _ (isInitialOfNotNonempty hX)).to
    (TopCat.of PEmpty) x).elim⟩

/-- The topological realisation of a simplicial set with a vertex is nonempty. -/
theorem toTop_nonempty (X : SSet.{u}) [X.Nonempty] : Nonempty (toTop.obj X) :=
  ⟨(toTopSimplex.inv.app ⦋0⦌ ≫ toTop.map (yonedaEquiv.symm (Classical.arbitrary (X _⦋0⦌))))
    (Classical.arbitrary _)⟩

/-- Restriction along `φ[1]` preserves `I`-complexes (read off `gapCategoryRestrict`). -/
theorem isIComplex_comp {C : SSet.{u}} {I J : Type u} [LinearOrder I] [LinearOrder J]
    (φ : J →o I) (G : nerve (ArrowPoset I) ⟶ C) (hG : IsIComplex G) :
    IsIComplex (nerveMap (ArrowPoset.map φ).monotone.functor ≫ G) := by
  let v : ((ihom (nerve (ArrowPoset I))).obj C) _⦋0⦌ := yonedaEquiv (curry (fst _ _ ≫ G))
  have hv : homOfVertex v = G := by
    simp only [homOfVertex, v, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
      Category.id_comp]
  have hv' (f : ⦋0⦌ ⟶ ⦋0⦌) : ((ihom (nerve (ArrowPoset I))).obj C).map f.op v = v := by
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
  have h := ((gapCategoryRestrict C φ).app _ ⟨v, fun f => by
    change IsIComplex (homOfVertex _); rw [hv', hv]; exact hG⟩).2 (𝟙 _)
  have e : yonedaEquiv.symm (((pre (nerveMap (ArrowPoset.map φ).monotone.functor)).app C).app
      _ v) = yonedaEquiv.symm v ≫ (pre (nerveMap (ArrowPoset.map φ).monotone.functor)).app C :=
    yonedaEquiv.symm_apply_eq.2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply])
  rw [op_id, Functor.map_id_apply] at h
  change IsIComplex (homOfVertex (((pre (nerveMap
    (ArrowPoset.map φ).monotone.functor)).app C).app _ v)) at h
  convert h using 1
  rw [homOfVertex, e, uncurry_pre_app, ← hv]
  simp only [homOfVertex, lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id,
    Category.id_comp]
  congr 2

/-- The point `(a, b)` of `[2][1]`. -/
abbrev finPt (a b : Fin 3) (h : a ≤ b := by decide) : ArrowPoset (ULift.{u} (Fin 3)) :=
  ⟨(⟨a⟩, ⟨b⟩), ULift.up_le.2 h⟩

/-- The vertices of a 2-simplex of a nerve. -/
theorem nerve_δ_δ {P : Type u} [Preorder P] (σ : Fin 3 →o P) :
    (nerve P).δ 1 ((nerve P).δ 2 σ.monotone.functor) = nerveEquiv.symm (σ 0) ∧
    (nerve P).δ 0 ((nerve P).δ 2 σ.monotone.functor) = nerveEquiv.symm (σ 1) ∧
    (nerve P).δ 1 ((nerve P).δ 0 σ.monotone.functor) = nerveEquiv.symm (σ 1) ∧
    (nerve P).δ 0 ((nerve P).δ 0 σ.monotone.functor) = nerveEquiv.symm (σ 2) :=
  ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl,
    ComposableArrows.ext₀ rfl⟩

/-- Every diagram `N(P) ⟶ Δ⁰` is a gap diagram, whatever its zeros `Z` and squares `S`. -/
theorem isGapDiagram_point {P : Type} [Preorder P] (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) (F : nerve P ⟶ (Δ[0] : SSet.{0})) :
    IsGapDiagram Z S F := by
  refine ⟨fun _ _ => isZeroVertex_point _, fun σ₁ σ₂ _ => ?_⟩
  let v : (Δ[0] : SSet.{0}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  have e {n : ℕ} (a b : (Δ[0] : SSet.{0}) _⦋n⦌) : a = b :=
    simplex_eq_of_subterminal subterminal_point a b
  exact ⟨v, v, v, v, .id v, .id v, .id v, .id v, .id v,
    .mk (F.app _ σ₁.monotone.functor) (e _ _) (e _ _) (e _ _),
    .mk (F.app _ σ₂.monotone.functor) (e _ _) (e _ _) (e _ _), rfl, rfl, isPushoutSquare_point _ _⟩

/-- Degenerate: every diagram `N(I[1]) ⟶ Δ⁰` is an `I`-complex (`Δ⁰` is the zero ∞-category: its
vertex is a zero object and every square is a pushout).
Catalogue: ht-def-i-complex-in-a-pointed-category. -/
theorem isIComplex_point (I : Type) [LinearOrder I] (F : nerve (ArrowPoset I) ⟶ (Δ[0] : SSet.{0})) :
    IsIComplex F :=
  isGapDiagram_point _ _ F

/-- Non-instance: if `C` has no zero object, no diagram indexed by a nonempty `I` is an `I`-complex.
Catalogue: ht-def-i-complex-in-a-pointed-category. -/
theorem not_isIComplex_of_forall_not_isZeroVertex {C : SSet.{u}} (hC : ∀ z, ¬ IsZeroVertex C z)
    {I : Type u} [LinearOrder I] [Nonempty I] (F : nerve (ArrowPoset I) ⟶ C) : ¬ IsIComplex F :=
  fun h => hC _ (h.1 ⟨(Classical.arbitrary I, Classical.arbitrary I), le_rfl⟩ rfl)

/-- Test (`I = [2]`): an `I`-complex on `[2]` is a cofiber sequence `F(0,1) → F(0,2) → F(1,2)`,
a pushout square with corners `F(0,1)`, `F(1,1)`, `F(0,2)`, `F(1,2)` whose corner `F(1,1)` is a
zero object (the pushout clause of `IsIComplex` on the square `0 ≤ 1 ≤ 2`).
Catalogue: ht-def-i-complex-in-a-pointed-category.
Catalogue: ht-con-gap-i-c-the-category-of-i-complexes. -/
theorem gap_two_cofiber {C : SSet.{u}} (F : nerve (ArrowPoset (ULift.{u} (Fin 3))) ⟶ C)
    (hF : IsIComplex F) :
    ∃ (x'' x y'' y : C _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
      (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h),
      x'' = F.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (finPt 0 1)) ∧
      x = F.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (finPt 0 2)) ∧
      y = F.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (finPt 1 2)) ∧
      IsZeroVertex C y'' ∧ IsPushoutSquare τ₁ τ₂ := by
  let σ₁ : Fin 3 →o ArrowPoset (ULift.{u} (Fin 3)) :=
    ⟨![finPt 0 1, finPt 1 1, finPt 1 2], by decide⟩
  let σ₂ : Fin 3 →o ArrowPoset (ULift.{u} (Fin 3)) :=
    ⟨![finPt 0 1, finPt 0 2, finPt 1 2], by decide⟩
  obtain ⟨x'', x, y'', y, f'', g, g'', f, h, τ₁, τ₂, e₁, e₂, hpo⟩ :=
    hF.2 σ₁ σ₂ ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have nat (i : Fin 2) (j : Fin 3) (s : (nerve (ArrowPoset (ULift.{u} (Fin 3)))) _⦋2⦌) :
      C.δ i (C.δ j (F.app _ s)) = F.app _ ((nerve _).δ i ((nerve _).δ j s)) := by
    simp only [SimplicialObject.δ, ← NatTrans.naturality_apply]
  have v₁ := nerve_δ_δ σ₁
  have v₂ := nerve_δ_δ σ₂
  refine ⟨x'', x, y'', y, f'', g, g'', f, h, τ₁, τ₂, ?_, ?_, ?_, ?_, hpo⟩
  · rw [← f''.src_eq, ← τ₁.d₂, e₁]; exact (nat 1 2 _).trans (congrArg _ v₁.1)
  · rw [← f.src_eq, ← τ₂.d₀, e₂]; exact (nat 1 0 _).trans (congrArg _ v₂.2.2.1)
  · rw [← f.tgt_eq, ← τ₂.d₀, e₂]; exact (nat 0 0 _).trans (congrArg _ v₂.2.2.2)
  · rw [← f''.tgt_eq, ← τ₁.d₂, e₁, show C.δ 0 (C.δ 2 (F.app _ σ₁.monotone.functor)) = _ from
      (nat 0 2 _).trans (congrArg _ v₁.2.1)]
    exact hF.1 _ rfl

/-- Non-instance: if `C` has no zero object, `Gap(I, C)` has no vertices (`I` nonempty).
Catalogue: ht-con-gap-i-c-the-category-of-i-complexes. -/
theorem gapCategory_vertex_false {C : SSet.{u}} (hC : ∀ z, ¬ IsZeroVertex C z) (I : Type u)
    [LinearOrder I] [Nonempty I] (F : (gapCategory C I : SSet.{u}) _⦋0⦌) : False :=
  hC _ ((F.2 (𝟙 _)).1 ⟨(Classical.arbitrary I, Classical.arbitrary I), le_rfl⟩ rfl)

/-- Degenerate: `Gap(I, Δ⁰) = Fun(N(I[1]), Δ⁰)`, every simplex included (a full subcategory).
Catalogue: ht-con-gap-i-c-the-category-of-i-complexes. -/
theorem gapCategory_point (I : Type) [LinearOrder I] : gapCategory (Δ[0] : SSet.{0}) I = ⊤ :=
  le_antisymm le_top (by intro U σ _ f; exact isIComplex_point I _)

/-- Degenerate: `Gap(∅, C) = Fun(N(∅[1]), C)`, whatever `C` is.
Catalogue: ht-con-gap-i-c-the-category-of-i-complexes. -/
theorem gapCategory_of_isEmpty (C : SSet.{u}) (I : Type u) [LinearOrder I] [IsEmpty I] :
    gapCategory C I = ⊤ :=
  le_antisymm le_top (by
    intro U σ _ f
    exact ⟨fun p => isEmptyElim p.1.1, fun _ _ ⟨i, _⟩ => isEmptyElim i⟩)

/-- Non-instance: if `C` has no zero object, its Waldhausen K-theory space is empty
(`Gap([0], C)` has no vertex).
Catalogue: ht-con-waldhausen-k-theory. -/
theorem waldhausenKTheory_isEmpty {C : SSet.{u}} (hC : ∀ z, ¬ IsZeroVertex C z) :
    IsEmpty (waldhausenKTheory C) :=
  toTop_isEmpty _ fun ⟨v⟩ => hC _ ((v.1.2 (𝟙 _)).1 ⟨⟨(0, 0), le_rfl⟩⟩ rfl)

/-- Degenerate: the Waldhausen K-theory space of the zero ∞-category `Δ⁰` is nonempty: the zero
complex is a vertex of `Gap([0], Δ⁰)^≃`.
Catalogue: ht-con-waldhausen-k-theory. -/
theorem waldhausenKTheory_point_nonempty : Nonempty (waldhausenKTheory (Δ[0] : SSet.{0})) := by
  have hs (P : Type) [Preorder P] {n : ℕ} (a b : ((ihom (nerve P)).obj (Δ[0] : SSet.{0})) _⦋n⦌) :
      a = b := simplex_eq_of_subterminal (subterminal_ihom subterminal_point) a b
  let F : (gap (Δ[0] : SSet.{0}) 0 : SSet.{0}) _⦋0⦌ :=
    ⟨yonedaEquiv (ptIhom (𝟙 _)), by intro f; exact isGapDiagram_point _ _ _⟩
  have hF {n : ℕ} (a b : (gap (Δ[0] : SSet.{0}) 0 : SSet.{0}) _⦋n⦌) : a = b :=
    Subtype.ext (hs _ a.1 b.1)
  have : (SSet.diagonal (sInftyIso (Δ[0] : SSet.{0}))).Nonempty :=
    ⟨⟨F, by
      intro f
      let X : SSet.{0} := gap (Δ[0] : SSet.{0}) 0
      exact ⟨trivial, ⟨⟨.mk (X.σ 0 F) (hF _ _) (hF _ _),
        .mk (X.σ 0 (X.σ 0 F)) (hF _ _) (hF _ _) (hF _ _),
        .mk (X.σ 0 (X.σ 0 F)) (hF _ _) (hF _ _) (hF _ _)⟩⟩⟩⟩⟩
  exact toTop_nonempty _

section

variable {C : SSet.{u}} [Preadditive (hoFunctor.obj C)] [HasZeroObject (hoFunctor.obj C)]
  [HasShift (hoFunctor.obj C) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] {F : nerve (ArrowPoset (ULift.{u} ℤ)) ⟶ C}

/-- Shift convention: `C_n[n] ≅ F(n - 1, n)`, i.e. `C_n = F(n - 1, n)[-n]`.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem zComplexChainObj_shift_iso (b : ZComplexBoundary F) (n : ℤ) :
    Nonempty ((zComplexChainObj b n)⟦n⟧ ≅ zComplexObj F (n - 1) n) :=
  ⟨(shiftFunctorCompIsoId (hoFunctor.obj C) (-n) n (by lia)).app _ ≪≫ b.iso _ _ _⟩

/-- The boundary `δ_n : F(n-1, n) ⟶ F(n-2, n-1)[1]` of `F`, the boundary of the spectral
object transported along `X(a ⟶ b) ≅ F(a, b)`. -/
def zBoundary (b : ZComplexBoundary F) (n : ℤ) :
    zComplexObj F (n - 1) n ⟶ (zComplexObj F (n - 1 - 1) (n - 1))⟦(1 : ℤ)⟧ :=
  (b.iso (n - 1) n (by lia)).inv ≫ b.spectralObject.δ (homOfLE (show n - 1 - 1 ≤ n - 1 by lia))
    (homOfLE (show n - 1 ≤ n by lia)) ≫ ((b.iso (n - 1 - 1) (n - 1) (by lia)).hom)⟦(1 : ℤ)⟧'

/-- Any two maps of `ComposableArrows ℤ 1` with the same source and target agree. -/
theorem composableArrows_hom_eq {D E : ComposableArrows ℤ 1} (f g : D ⟶ E) : f = g :=
  ComposableArrows.hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Characterisation: the triangles of the boundary are the cofiber sequences of `F`:
`F(n-2, n-1) ⟶ F(n-2, n) ⟶ F(n-1, n) ⟶ F(n-2, n-1)[1]`, closed by `δ_n`, is distinguished.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem ZComplexBoundary.cofiber_distinguished (b : ZComplexBoundary F) (n : ℤ) :
    Triangle.mk (C := hoFunctor.obj C)
      (zComplexHom F (n - 1 - 1) (n - 1) (n - 1 - 1) n) (zComplexHom F (n - 1 - 1) n (n - 1) n)
        (zBoundary b n) ∈ distTriang (hoFunctor.obj C) := by
  have h₁ := b.iso_hom_naturality (n - 1 - 1) (n - 1) (n - 1 - 1) n (by lia) (by lia) le_rfl
    (by lia)
  have h₂ := b.iso_hom_naturality (n - 1 - 1) n (n - 1) n (by lia) (by lia) (by lia) le_rfl
  refine isomorphic_distinguished _ (b.spectralObject.triangle_distinguished
    (homOfLE (show n - 1 - 1 ≤ n - 1 by lia)) (homOfLE (show n - 1 ≤ n by lia))) _
    (Triangle.isoMk _ _ (b.iso (n - 1 - 1) (n - 1) (by lia)).symm
      (b.iso (n - 1 - 1) n (by lia)).symm (b.iso (n - 1) n (by lia)).symm ?_ ?_ ?_)
  · change zComplexHom F (n - 1 - 1) (n - 1) (n - 1 - 1) n ≫ (b.iso (n - 1 - 1) n (by lia)).inv =
      (b.iso (n - 1 - 1) (n - 1) (by lia)).inv ≫ b.spectralObject.ω₁.map
        (ComposableArrows.twoδ₂Toδ₁ (homOfLE (show n - 1 - 1 ≤ n - 1 by lia))
          (homOfLE (show n - 1 ≤ n by lia)) _ rfl)
    rw [← cancel_epi (b.iso (n - 1 - 1) (n - 1) (by lia)).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact congrArg _ (composableArrows_hom_eq _ _)
  · change zComplexHom F (n - 1 - 1) n (n - 1) n ≫ (b.iso (n - 1) n (by lia)).inv =
      (b.iso (n - 1 - 1) n (by lia)).inv ≫ b.spectralObject.ω₁.map
        (ComposableArrows.twoδ₁Toδ₀ (homOfLE (show n - 1 - 1 ≤ n - 1 by lia))
          (homOfLE (show n - 1 ≤ n by lia)) _ rfl)
    rw [← cancel_epi (b.iso (n - 1 - 1) n (by lia)).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact congrArg _ (composableArrows_hom_eq _ _)
  · change zBoundary b n ≫ ((b.iso (n - 1 - 1) (n - 1) (by lia)).inv)⟦(1 : ℤ)⟧' =
      (b.iso (n - 1) n (by lia)).inv ≫ b.spectralObject.δ
        (homOfLE (show n - 1 - 1 ≤ n - 1 by lia)) (homOfLE (show n - 1 ≤ n by lia))
    simp only [zBoundary, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
    rw [CategoryTheory.Functor.map_id]
    exact congrArg _ (Category.comp_id _)

/-- Characterisation: `δ` followed by `(F(n-2, n-1) ⟶ F(n-2, n))[1]` is zero (distinguished
triangle).
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem ZComplexBoundary.δ_comp_eq_zero (b : ZComplexBoundary F) (n : ℤ) :
    zBoundary b n ≫ (zComplexHom F (n - 1 - 1) (n - 1) (n - 1 - 1) n)⟦(1 : ℤ)⟧' = 0 :=
  comp_distTriang_mor_zero₃₁ _ (ZComplexBoundary.cofiber_distinguished b n)

/-- Characterisation: `d_n = 0` iff `δ = 0` (`d_n` is `δ` shifted, up to isomorphism).
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem ZComplexBoundary.chainD_eq_zero_iff (b : ZComplexBoundary F) (n : ℤ) :
    b.chainD n = 0 ↔ b.spectralObject.δ (homOfLE (show n - 1 - 1 ≤ n - 1 by lia))
      (homOfLE (show n - 1 ≤ n by lia)) = 0 :=
  Iff.trans ((shiftFunctorAdd' (hoFunctor.obj C) 1 (-n) (-(n - 1)) (by lia)).app
    (b.spectralObject.ω₁.obj (ComposableArrows.mk₁
      (homOfLE (show n - 1 - 1 ≤ n - 1 by lia))))).comp_inv_eq
      ⟨fun h => ((shiftFunctor (hoFunctor.obj C) (-n)).map_eq_zero_iff).1 (h.trans zero_comp),
        fun h => (((shiftFunctor (hoFunctor.obj C) (-n)).map_eq_zero_iff).2 h).trans
          zero_comp.symm⟩

/-- Characterisation: the differential `C_n ⟶ C_{n-1}` of the chain complex is `d_n`.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem ZComplexBoundary.chainComplex_d (b : ZComplexBoundary F) (n : ℤ) :
    b.chainComplex.d n (n - 1) = b.chainD n := by
  simp only [ZComplexBoundary.chainComplex, dif_pos, eqToHom_refl, Category.comp_id]

/-- Characterisation: `d_{n-1} ∘ d_n = 0`, the identity that makes `(C_*, d_*)` a chain complex
(read off the chain complex `ZComplexBoundary.chainComplex`).
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem ZComplexBoundary.chainD_comp_chainD (b : ZComplexBoundary F) (n : ℤ) :
    b.chainD n ≫ b.chainD (n - 1) = 0 := by
  have h := b.chainComplex.d_comp_d n (n - 1) (n - 1 - 1)
  rw [ZComplexBoundary.chainComplex_d, ZComplexBoundary.chainComplex_d] at h
  exact h

/-- Non-instance: if `C` has no zero object, no `ℤ`-complex of `C` has boundary data (a boundary
carries `F ∈ Gap(ℤ, C)`, and `F(0, 0)` would be a zero object).
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem isEmpty_zComplexBoundary (hC : ∀ z, ¬ IsZeroVertex C z)
    (F : nerve (ArrowPoset (ULift.{u} ℤ)) ⟶ C) : IsEmpty (ZComplexBoundary F) :=
  ⟨fun b => not_isIComplex_of_forall_not_isZeroVertex hC F b.isIComplex⟩

end

/-- Degenerate: every filtered object of `Δ⁰` extends to a `(ℤ ∪ {-∞})`-complex.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem gapExtension_point (X : FilteredObject (Δ[0] : SSet.{0})) : Nonempty X.GapExtension :=
  ⟨⟨stdSimplex.isTerminalObj₀.from _, isIComplex_point _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- Non-instance: if `C` has no zero object, no filtered object of `C` extends to a
`(ℤ ∪ {-∞})`-complex (`X̄(-∞, -∞)` would be a zero object).
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem isEmpty_gapExtension {C : SSet.{u}} (hC : ∀ z, ¬ IsZeroVertex C z)
    (X : FilteredObject C) : IsEmpty X.GapExtension :=
  ⟨fun E => not_isIComplex_of_forall_not_isZeroVertex hC _ E.isIComplex⟩

/-- Characterisation: the extension restricts to the filtered object, `X̄(-∞, n) = X(n)`.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem GapExtension.complex_bot {C : SSet.{u}} {X : FilteredObject C} (E : X.GapExtension)
    (n : ℤ) : E.complex.app (Opposite.op ⦋0⦌) (nerveEquiv.symm ⟨(⊥, WithBot.some ⟨n⟩), bot_le⟩) =
      (show nerve (ULift.{u} ℤ) ⟶ C from X).app (Opposite.op ⦋0⦌) (nerveEquiv.symm ⟨n⟩) :=
  (congrArg (fun x => E.complex.app (Opposite.op ⦋0⦌) x)
    (nerveMap_app_mk₀ bottomArrows.monotone.functor ⟨n⟩)).symm.trans
      (congrArg (fun G : nerve (ULift.{u} ℤ) ⟶ C => G.app (Opposite.op ⦋0⦌) (nerveEquiv.symm ⟨n⟩))
        E.restrict)

/-- Characterisation: the associated `ℤ`-complex is `X̄` on `ℤ[1]`, `X̄|ℤ(a, b) = X̄(a, b)`.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem GapExtension.zComplex_app {C : SSet.{u}} {X : FilteredObject C} (E : X.GapExtension)
    (a b : ℤ) (h : a ≤ b) : E.zComplex.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (zPt a b h)) =
      E.complex.app (Opposite.op ⦋0⦌) (nerveEquiv.symm ⟨(WithBot.some ⟨a⟩, WithBot.some ⟨b⟩),
        WithBot.coe_le_coe.2 (ULift.up_le.2 h)⟩) :=
  congrArg (fun x => E.complex.app (Opposite.op ⦋0⦌) x) (nerveMap_app_mk₀ _ (zPt a b h))

/-- Characterisation: the associated `ℤ`-complex lies in `Gap(ℤ, C)`.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem GapExtension.isIComplex_zComplex {C : SSet.{u}} {X : FilteredObject C}
    (E : X.GapExtension) : IsIComplex E.zComplex :=
  isIComplex_comp _ _ E.isIComplex

/-- Transport of a map `δX` along isomorphisms `M`, `M'` commuting with it. -/
theorem comp_trans_inv_eq {𝒜 : Type*} [Category 𝒜] {P Q Q' S R R' : 𝒜} (e : P ≅ Q)
    (M : Q ≅ Q') (e' : S ≅ R) (M' : R ≅ R') (δX : Q ⟶ R) (δF : Q' ⟶ R')
    (h : M.hom ≫ δF = δX ≫ M'.hom) :
    (e ≪≫ M).hom ≫ δF ≫ (e' ≪≫ M').inv = e.hom ≫ δX ≫ e'.inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, reassoc_of% h, Iso.hom_inv_id_assoc]

section

variable {C : SSet.{u}} [Preadditive (hoFunctor.obj C)] [HasZeroObject (hoFunctor.obj C)]
  [HasShift (hoFunctor.obj C) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] {F : nerve (ArrowPoset (ULift.{u} ℤ)) ⟶ C}

/-- The cofiber sequence `F(i, j) ⟶ F(i, k) ⟶ F(j, k) ⟶ F(i, j)[1]` of `F`, closed by the
boundary `δ` of the spectral object transported along `X(a ⟶ b) ≅ F(a, b)`. -/
def zTriangle (b : ZComplexBoundary F) (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
    Triangle (hoFunctor.obj C) :=
  Triangle.mk (zComplexHom F i j i k) (zComplexHom F i k j k)
    ((b.iso j k hjk).inv ≫ b.spectralObject.δ (homOfLE hij) (homOfLE hjk) ≫
      ((b.iso i j hij).hom)⟦(1 : ℤ)⟧')

/-- The triangle `X(i ⟶ j) ⟶ X(i ⟶ k) ⟶ X(j ⟶ k) ⟶` of the spectral object is isomorphic,
through `X(a ⟶ b) ≅ F(a, b)`, to the cofiber sequence `zTriangle` of `F`. -/
def zTriangleIso (b : ZComplexBoundary F) (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
    b.spectralObject.triangle (homOfLE hij) (homOfLE hjk) ≅ zTriangle b i j k hij hjk :=
  Triangle.isoMk _ _ (b.iso i j hij) (b.iso i k (hij.trans hjk)) (b.iso j k hjk)
    ((congrArg (fun φ => b.spectralObject.ω₁.map φ ≫ _) (composableArrows_hom_eq _ _)).trans
      (b.iso_hom_naturality i j i k hij (hij.trans hjk) le_rfl hjk))
    ((congrArg (fun φ => b.spectralObject.ω₁.map φ ≫ _) (composableArrows_hom_eq _ _)).trans
      (b.iso_hom_naturality i k j k (hij.trans hjk) hjk hij le_rfl))
    (Iso.hom_inv_id_assoc _ _).symm

variable {A : Type u'} [Category.{v'} A] [Abelian A]

/-- `E_1^{p,q} ≅ π_{-n} X̄|ℤ(a, p)` for `a = p - 1`, `n = -(p + q)`: the first-page
isomorphism of the spectral object (as in `spectralSequence_page_one` of the spectral-sequence
sanity module) composed with `π_{-n}` of `X(a ⟶ p) ≅ X̄|ℤ(a, p)`. -/
def pageOneIso {X : FilteredObject C} (E : X.GapExtension) (b : ZComplexBoundary E.zComplex)
    (π : hoFunctor.obj C ⥤ A) [π.IsHomological] [π.ShiftSequence ℤ] (p q a n : ℤ)
    (ha : a = p - 1) (hn : n = -(p + q)) :
    ((E.spectralSequence b π).page 1).X (p, q) ≅
      (π.shift n).obj (zComplexObj E.zComplex a p) :=
  (b.spectralObject.mapHomologicalFunctor π).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₁Homological (p, q) a p ha rfl n hn ≪≫
    (π.shift n).mapIso (b.iso a p (by lia))

/-- Test (HA Remark 1.2.2.8): the first page of the spectral sequence of a filtered object is
`E_1^{p,q} ≅ π_{p+q} X̄(p-1, p) = π_{p+q}(X(p)/X(p-1))`, with `π_n = π.shift (-n)`.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem GapExtension.spectralSequence_page_one {X : FilteredObject C} (E : X.GapExtension)
    (b : ZComplexBoundary E.zComplex) (π : hoFunctor.obj C ⥤ A) [π.IsHomological]
    [π.ShiftSequence ℤ] (p q : ℤ) :
    Nonempty (((E.spectralSequence b π).page 1).X (p, q) ≅
      (π.shift (-(p + q))).obj (zComplexObj E.zComplex (p - 1) p)) :=
  ⟨pageOneIso E b π p q (p - 1) (-(p + q)) rfl rfl⟩

/-- (HA Remark 1.2.2.8): under `E_1^{p,q} ≅ π_{p+q} X̄(p-1, p)`, the differential
`d_1 : E_1^{p,q} ⟶ E_1^{p-1,q}` is the connecting map of the long exact sequence obtained by
applying `π` to the cofiber sequence
`X̄(p-2, p-1) ⟶ X̄(p-2, p) ⟶ X̄(p-1, p) ⟶ X̄(p-2, p-1)[1]` of `X̄|ℤ`.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem GapExtension.spectralSequence_page_one_d {X : FilteredObject C} (E : X.GapExtension)
    (b : ZComplexBoundary E.zComplex) (π : hoFunctor.obj C ⥤ A) [π.IsHomological]
    [π.ShiftSequence ℤ] (p q : ℤ) :
    ((E.spectralSequence b π).page 1).d (p, q) (p - 1, q) =
      (pageOneIso E b π p q (p - 1) (-(p + q)) rfl rfl).hom ≫
        π.homologySequenceδ (zTriangle b (p - 2) (p - 1) p (by lia) (by lia))
          (-(p + q)) (-(p + q) + 1) rfl ≫
        (pageOneIso E b π (p - 1) q (p - 2) (-(p + q) + 1) (by lia) (by lia)).inv := by
  have hX := Abelian.SpectralObject.spectralSequence_first_page_d_eq
    (b.spectralObject.mapHomologicalFunctor π)
    Abelian.SpectralObject.coreE₁Homological (p, q) (p - 1, q)
    (by simp only [ComplexShape.up'_Rel, Prod.mk_add_mk]; ext <;> lia) (p - 2) (p - 1) p
    (by show p - 2 = p - 1 - 1; lia) rfl rfl (-(p + q)) (-(p + q) + 1) rfl rfl
  have hnat := π.homologySequenceδ_naturality _ _
    (zTriangleIso b (p - 2) (p - 1) p (by lia) (by lia)).hom (-(p + q)) (-(p + q) + 1) rfl
  exact hX.trans (comp_trans_inv_eq _ _ _ _ _ _ hnat).symm

end

section Point

/-- Every square of `Δ⁰` is a pullback square. -/
theorem isPullbackSquare_point {x'' x y'' y : (Δ[0] : SSet.{0}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ := by
  have hY := subterminal_point
  have hs : Subterminal (coneSpace (hornCospan f g)) :=
    subterminal_pullback (subterminal_ihom (subterminal_ihom hY)) hY
  have pt : Δ[0] ⟶ coneSpace (hornCospan f g) := pullback.lift (ptIhom (ptIhom (𝟙 _))) (𝟙 _)
    (subterminal_tensor (subterminal_ihom (subterminal_ihom hY))
      (subterminal_ihom (subterminal_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, simplex_eq_of_subterminal hY _ _,
    simplex_eq_of_subterminal hY _ _, (terminal_initial hs pt _).1⟩

/-- `Δ⁰` (a point) is a stable ∞-category. -/
theorem isStableCategory_point : IsStableCategory (Δ[0] : SSet.{0}) where
  quasicategory := ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, subterminal_point _ _⟩⟩
  exists_zero := ⟨SSet.yonedaEquiv (𝟙 _), isZeroVertex_point _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
    isZeroVertex_point _, isPullbackSquare_point _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', isZeroVertex_point _, isPushoutSquare_point _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (isPullbackSquare_point τ₁ τ₂) (isPushoutSquare_point τ₁ τ₂)

/-- The homotopy category `h(Δ⁰)` of the point. -/
abbrev PointHo : Type := hoFunctor.obj (Δ[0] : SSet.{0})

/-- `h(Δ⁰)` has one object. -/
local instance pointHo_unique : Unique PointHo :=
  inferInstanceAs (Unique ((truncation.{0} 2).obj Δ[0]).HomotopyCategory)

/-- `h(Δ⁰)` has subsingleton hom-sets. -/
local instance pointHo_subsingleton_hom (X Y : PointHo) : Subsingleton (X ⟶ Y) :=
  IsDiscrete.subsingleton (C := ((truncation.{0} 2).obj Δ[0]).HomotopyCategory) X Y

/-- `h(Δ⁰)` has a unique map between any two objects. -/
local instance pointHo_unique_hom (X Y : PointHo) : Unique (X ⟶ Y) where
  default := eqToHom (Subsingleton.elim X Y)
  uniq _ := Subsingleton.elim _ _

/-- The (zero) preadditive structure on `h(Δ⁰)`. -/
local instance pointHo_preadditive : Preadditive PointHo where
  homGroup X Y := Equiv.addCommGroup (Equiv.ofUnique (X ⟶ Y) PUnit.{1})
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The object of `h(Δ⁰)` is a zero object. -/
local instance pointHo_hasZeroObject : HasZeroObject PointHo :=
  ⟨⟨default, ⟨fun _ => ⟨inferInstance⟩, fun _ => ⟨inferInstance⟩⟩⟩⟩

/-- The trivial shift by `ℤ` on `h(Δ⁰)`, every shift the identity. -/
local instance pointHo_hasShift : HasShift PointHo ℤ :=
  hasShiftMk PointHo ℤ
    { F := fun _ => 𝟭 PointHo
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }

/-- The shifts of `h(Δ⁰)` are additive. -/
local instance pointHo_shift_additive (n : ℤ) : (shiftFunctor PointHo n).Additive :=
  ⟨Subsingleton.elim _ _⟩

/-- `h(Δ⁰)` is pretriangulated, every triangle distinguished. -/
local instance pointHo_pretriangulated : Pretriangulated PointHo where
  distinguishedTriangles := Set.univ
  isomorphic_distinguished _ _ _ _ := trivial
  contractible_distinguished _ := trivial
  distinguished_cocone_triangle _ := ⟨default, default, default, trivial⟩
  rotate_distinguished_triangle _ := iff_of_true trivial trivial
  complete_distinguished_triangle_morphism _ _ _ _ _ _ _ :=
    ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The triangulated structure of `h(Δ⁰)` is that of the zero stable ∞-category. -/
theorem isHoTriangulation_point : IsHomotopyTriangulation (Δ[0] : SSet.{0}) where
  isStableCategory := isStableCategory_point
  shift_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨⟨default, default, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩
  distinguished _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨default, trivial⟩

/-- The zero spectral object of `h(Δ⁰)`, every boundary the zero map. -/
def spectralObjectPoint : Triangulated.SpectralObject PointHo ℤ where
  ω₁ := (Functor.const _).obj default
  δ' := { app := fun _ => default, naturality := fun _ _ _ => Subsingleton.elim _ _ }
  distinguished' _ := trivial

/-- The (unique) `ℤ`-complex `N(ℤ[1]) ⟶ Δ⁰`, the zero complex. -/
def zComplexPoint : nerve (ArrowPoset (ULift.{0} ℤ)) ⟶ (Δ[0] : SSet.{0}) :=
  stdSimplex.isTerminalObj₀.from _

/-- Degenerate: the boundary data of the zero `ℤ`-complex of the zero stable ∞-category `Δ⁰`
(the zero spectral object, every `δ` the zero map, every triangle of `h(Δ⁰)` distinguished).
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
def zComplexBoundary_point : ZComplexBoundary zComplexPoint where
  isHomotopyTriangulation := isHoTriangulation_point
  isIComplex := isIComplex_point _ _
  spectralObject := spectralObjectPoint
  iso _ _ _ := ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  iso_hom_naturality _ _ _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The (unique) filtered object `N(ℤ) ⟶ Δ⁰` of the zero ∞-category. -/
def filteredPoint : FilteredObject (Δ[0] : SSet.{0}) :=
  stdSimplex.isTerminalObj₀.from _

/-- Degenerate: the extension of the zero filtered object of `Δ⁰` to a `(ℤ ∪ {-∞})`-complex.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
def gapExtension_zero : filteredPoint.GapExtension :=
  ⟨stdSimplex.isTerminalObj₀.from _, isIComplex_point _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Every object of `h(Δ⁰)` is a zero object. -/
theorem isZero_pointHo (X : PointHo) : IsZero X :=
  ⟨fun _ => ⟨inferInstance⟩, fun _ => ⟨inferInstance⟩⟩

/-- Degenerate: the chain complex of the zero `ℤ`-complex of `Δ⁰` is zero in every degree.
Catalogue: ht-con-associated-chain-complex-of-a-z-complex. -/
theorem zComplexBoundary_point_chainComplex_isZero (n : ℤ) :
    IsZero (zComplexBoundary_point.chainComplex.X n) :=
  isZero_pointHo _

/-- The `ℤ`-complex `X̄|ℤ` of the extension `gapExtension_zero` is the zero `ℤ`-complex
of `Δ⁰`. -/
theorem gapExtension_zero_zComplex : gapExtension_zero.zComplex = zComplexPoint :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The boundary data `zComplexBoundary_point`, transported along
`gapExtension_zero.zComplex = zComplexPoint` to a boundary of `X̄|ℤ` for `gapExtension_zero`. -/
def gapExtension_zero_boundary : ZComplexBoundary gapExtension_zero.zComplex :=
  gapExtension_zero_zComplex ▸ zComplexBoundary_point

/-- Degenerate: for every homological `π : h(Δ⁰) ⥤ A` with a shift sequence, the first page of the
spectral sequence of the zero filtered object of `Δ⁰` is zero in every bidegree.
Catalogue: ht-def-spectral-sequence-of-a-filtered-object. -/
theorem gapExtension_zero_spectralSequence_page_one_isZero {A : Type u'} [Category.{v'} A]
    [Abelian A] (π : PointHo ⥤ A) [π.IsHomological] [π.ShiftSequence ℤ] (p q : ℤ) :
    IsZero (((gapExtension_zero.spectralSequence gapExtension_zero_boundary π).page 1).X
      (p, q)) :=
  (π.map_isZero (isZero_pointHo _)).of_iso ((π.isoShift (-(p + q))).app _).symm |>.of_iso
    (pageOneIso gapExtension_zero gapExtension_zero_boundary π p q (p - 1) (-(p + q)) rfl rfl)

end Point

end SSet.FilteredSanity

