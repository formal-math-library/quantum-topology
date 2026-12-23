import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions.SumProd

universe u

open CategoryTheory Limits Simplicial

noncomputable section

namespace HomotopicalAlgebra.SConstructionSanity

/-- `Fin 2` with the cofibrations `W`. -/
abbrev cof (W : MorphismProperty (Fin 2)) : CategoryWithCofibrations (Fin 2) := ⟨W⟩

/-- `Fin 2` with the weak equivalences `W`. -/
abbrev weq (W : MorphismProperty (Fin 2)) : CategoryWithWeakEquivalences (Fin 2) := ⟨W⟩

/-- Every morphism of `Fin 1` is an isomorphism. -/
instance (x y : Fin 1) (f : x ⟶ y) : IsIso f :=
  ⟨⟨homOfLE (le_of_eq (Subsingleton.elim y x)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The square `0 = 0 = 0 ⟶ 1` of `Fin 2` (not a pushout). -/
def badSquare : Square (Fin 2) :=
  Square.mk (𝟙 0) (𝟙 0) (homOfLE (Fin.zero_le 1)) (homOfLE (Fin.zero_le 1)) (Subsingleton.elim _ _)

/-- The pushout square `1 ⟵ 0 ⟶ 1`, `1 = 1 = 1` of `Fin 2`, neither leg invertible. -/
def spanSquare : Square (Fin 2) :=
  Square.mk (homOfLE (Fin.zero_le 1)) (homOfLE (Fin.zero_le 1)) (𝟙 1) (𝟙 1) (Subsingleton.elim _ _)

/-- An isomorphism of `Fin 2` joins equal objects. -/
lemma eq_of_iso {x y : Fin 2} (f : x ⟶ y) (_ : IsIso f) : x = y :=
  le_antisymm (leOfHom f) (leOfHom (inv f))

/-- With every map a weak equivalence, `0 ⟶ 1` is a weak cofibration (zig-zag to `𝟙 1`) even
though only isomorphisms are cofibrations. -/
theorem isWeakCofibration_of_top :
    letI := cof (MorphismProperty.isomorphisms _); letI := weq ⊤
    IsWeakCofibration (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) := by
  let i₁ := cof (MorphismProperty.isomorphisms _); let i₂ := weq ⊤
  exact ⟨Arrow.mk (𝟙 (1 : Fin 2)), (inferInstance : IsIso (𝟙 (1 : Fin 2))),
    Relation.EqvGen.rel _ _ ⟨Arrow.homMk (homOfLE (Fin.zero_le 1)) (𝟙 _)
      (Subsingleton.elim _ _), trivial, trivial⟩⟩

/-- With only isomorphisms as cofibrations and weak equivalences, `0 ⟶ 1` is not a weak
cofibration. -/
theorem not_isWeakCofibration_of_isomorphisms :
    letI := cof (MorphismProperty.isomorphisms _); letI := weq (MorphismProperty.isomorphisms _)
    ¬ IsWeakCofibration (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) := by
  let i₁ := cof (MorphismProperty.isomorphisms _); let i₂ := weq (MorphismProperty.isomorphisms _)
  rintro ⟨g, hg, hz⟩
  have key (a b : Arrow (Fin 2)) (h : WZigzag (weakEquivalences (Fin 2)).arrow a b) :
      (a.left = a.right ↔ b.left = b.right) := by
    unfold WZigzag at h
    induction h with
    | rel a b h =>
      obtain ⟨φ, h₁, h₂⟩ := h
      rw [eq_of_iso _ h₁, eq_of_iso _ h₂]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact absurd ((key _ _ hz).2 (eq_of_iso _ hg)) (by decide)

/-- With all maps cofibrations and only isomorphisms weak equivalences, the non-pushout square
`0 = 0 = 0 ⟶ 1` is not homotopy cocartesian. -/
theorem not_isHomotopyCocartesian_badSquare :
    letI := cof ⊤; letI := weq (MorphismProperty.isomorphisms _)
    ¬ IsHomotopyCocartesian badSquare := by
  let i₁ := cof ⊤; let i₂ := weq (MorphismProperty.isomorphisms _)
  rintro ⟨sq, hpo, -, hz⟩
  have key (a b : Square (Fin 2)) (h : WZigzag squareWeakEquivalences a b) :
      ((a.X₁ = a.X₂ → a.X₁ = a.X₃ → a.X₄ = a.X₁) ↔
        (b.X₁ = b.X₂ → b.X₁ = b.X₃ → b.X₄ = b.X₁)) := by
    unfold WZigzag at h
    induction h with
    | rel a b h =>
      obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := h
      rw [eq_of_iso _ h₁, eq_of_iso _ h₂, eq_of_iso _ h₃, eq_of_iso _ h₄]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hsq : sq.X₁ = sq.X₂ → sq.X₁ = sq.X₃ → sq.X₄ = sq.X₁ := fun h₂ h₃ =>
    le_antisymm (leOfHom (IsPushout.desc (hpo : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄)
      (eqToHom h₂.symm) (eqToHom h₃.symm) (Subsingleton.elim _ _))) (leOfHom (sq.f₁₂ ≫ sq.f₂₄))
  exact absurd ((key _ _ hz).2 hsq rfl rfl) (by decide)

/-- With only isomorphisms as cofibrations and weak equivalences, the pushout square
`1 ⟵ 0 ⟶ 1` (no leg a cofibration) is not homotopy cocartesian. -/
theorem not_isHomotopyCocartesian_spanSquare :
    letI := cof (MorphismProperty.isomorphisms _); letI := weq (MorphismProperty.isomorphisms _)
    ¬ IsHomotopyCocartesian spanSquare := by
  let i₁ := cof (MorphismProperty.isomorphisms _); let i₂ := weq (MorphismProperty.isomorphisms _)
  rintro ⟨sq, -, hcof, hz⟩
  have key (a b : Square (Fin 2)) (h : WZigzag squareWeakEquivalences a b) :
      ((a.X₁ = a.X₂ ∨ a.X₁ = a.X₃) ↔ (b.X₁ = b.X₂ ∨ b.X₁ = b.X₃)) := by
    unfold WZigzag at h
    induction h with
    | rel a b h =>
      obtain ⟨φ, h₁, h₂, h₃, -⟩ := h
      rw [eq_of_iso _ h₁, eq_of_iso _ h₂, eq_of_iso _ h₃]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact absurd ((key _ _ hz).2 (hcof.imp (eq_of_iso _) (eq_of_iso _))) (by decide)

/-- `Fin 2` has no zero object, so `S_0′` is empty even when every map is a cofibration and a
weak equivalence. -/
theorem not_sPrime_zero :
    letI := cof ⊤; letI := weq ⊤
    ∀ A : SimplexCategory.Ar 0 ⥤ Fin 2, ¬ sPrime 0 A := by
  let i₁ := cof ⊤; let i₂ := weq ⊤
  rintro A ⟨hz, -⟩
  obtain ⟨Z, hZ, -⟩ := hz 0
  exact absurd (le_trans (leOfHom (hZ.from_ 1)) (leOfHom (hZ.to_ 0))) (by decide)

/-- In `Fin 1` (every object zero, every map invertible), every `A : Ar[n] ⥤ Fin 1` lies in
`S_n′`. -/
theorem sPrime_fin_one :
    letI : CategoryWithCofibrations (Fin 1) := ⟨⊤⟩
    letI : CategoryWithWeakEquivalences (Fin 1) := ⟨⊤⟩
    ∀ (n : ℕ) (A : SimplexCategory.Ar n ⥤ Fin 1), sPrime n A := by
  let i₁ : CategoryWithCofibrations (Fin 1) := ⟨⊤⟩
  let i₂ : CategoryWithWeakEquivalences (Fin 1) := ⟨⊤⟩
  intro n A
  refine ⟨fun i => ⟨A.obj ⟨(i, i), le_rfl⟩, ?_, Relation.EqvGen.refl _⟩, fun i j k hij hjk =>
    ⟨⟨Arrow.mk (gapSquare A hij hjk).f₁₂, trivial, Relation.EqvGen.refl _⟩,
      ⟨gapSquare A hij hjk, IsPushout.of_horiz_isIso ⟨(gapSquare A hij hjk).fac⟩, Or.inl trivial,
        Relation.EqvGen.refl _⟩⟩⟩
  exact ⟨fun _ => ⟨⟨⟨homOfLE (le_of_eq (Subsingleton.elim _ _))⟩, fun _ => Subsingleton.elim _ _⟩⟩,
    fun _ => ⟨⟨⟨homOfLE (le_of_eq (Subsingleton.elim _ _))⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩

end HomotopicalAlgebra.SConstructionSanity

namespace SSet.SConstructionSanity

/-- If `C` has no zero object, `Gap([n], C)` has no objects. -/
theorem gap_isEmpty (C : SSet.{u}) (hC : ∀ z, ¬ IsZeroVertex C z) (n : ℕ)
    (F : (gap C n : SSet.{u}) _⦋0⦌) : False :=
  hC _ ((F.2 (𝟙 _)).1 ⟨⟨(0, 0), le_rfl⟩⟩ rfl)

/-- An object of `Gap([n], C)` sends the square `(i,j), (i,k), (j,j), (j,k)` to a pushout. -/
theorem gap_isPushout (C : SSet.{u}) (n : ℕ) (F : (gap C n : SSet.{u}) _⦋0⦌)
    (σ₁ σ₂ : Fin 3 →o ULift.{u} (SimplexCategory.Ar n)) (i j k : Fin (n + 1))
    (h₁ : (σ₁ 0).down.1 = (i, j)) (h₂ : (σ₁ 1).down.1 = (j, j)) (h₃ : (σ₁ 2).down.1 = (j, k))
    (h₄ : (σ₂ 0).down.1 = (i, j)) (h₅ : (σ₂ 1).down.1 = (i, k)) (h₆ : (σ₂ 2).down.1 = (j, k)) :
    IsPushoutTriangles ((homOfVertex F.1).app _ σ₁.monotone.functor)
      ((homOfVertex F.1).app _ σ₂.monotone.functor) := by
  simpa using (F.2 (𝟙 _)).2 σ₁ σ₂ ⟨i, j, k, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- For `q = 0` there are no conditions: `Gap((), C)` is all of `Fun(N(pt), C)` (⸢`= C`⸣). -/
theorem multiGap_zero (C : SSet.{u}) (n : Fin 0 → ℕ) (U : SimplexCategoryᵒᵖ)
    (x : ((ihom (nerve (multiAr.{u} n))).obj C).obj U) : x ∈ (multiGap C n).obj U :=
  fun _ => ⟨fun _ ⟨r, _⟩ => r.elim0, fun _ _ ⟨r, _⟩ => r.elim0⟩

/-- Every edge of `(S•∞C)^iso_n` is an equivalence of `Gap([n], C)`. -/
theorem sInftyIso_isInvertibleEdge (C : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (e : ((sInftyIso C).obj n) _⦋1⦌) : ((sInfty C).obj n).IsInvertibleEdge e.1 := by
  simpa using (e.2 (𝟙 _)).2

/-- If `C` has no zero object, no level of `S•∞C` has objects. -/
theorem sInfty_isEmpty (C : SSet.{u}) (hC : ∀ z, ¬ IsZeroVertex C z) (n : SimplexCategoryᵒᵖ)
    (F : ((sInfty C).obj n) _⦋0⦌) : False :=
  gap_isEmpty C hC _ F

/-- Every level of the `q = 0` multisimplicial gap construction is all of `Fun(N(pt), C)`. -/
theorem multiGapDiag_zero (C : SSet.{u}) (k : SimplexCategoryᵒᵖ) (U : SimplexCategoryᵒᵖ)
    (x : ((ihom (nerve (multiAr.{u} fun _ : Fin 0 => k.unop.len))).obj C).obj U) :
    x ∈ (multiGap C fun _ : Fin 0 => k.unop.len).obj U :=
  multiGap_zero C _ U x

end SSet.SConstructionSanity

namespace SSet.SConstructionSanity

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

/-- A vertex of `Fun(N P, C)` restricted along `φ`, as a map `N P' ⟶ C`. -/
theorem homOfVertex_pre {P P' : Type u} [Preorder P] [Preorder P'] (C : SSet.{u}) (φ : P' →o P)
    (F : ((ihom (nerve P)).obj C) _⦋0⦌) :
    homOfVertex (((pre (nerveMap φ.monotone.functor)).app C).app _ F) =
      nerveMap φ.monotone.functor ≫ homOfVertex F := by
  have e : yonedaEquiv.symm (((pre (nerveMap φ.monotone.functor)).app C).app _ F) =
      yonedaEquiv.symm F ≫ (pre (nerveMap φ.monotone.functor)).app C :=
    yonedaEquiv.symm_apply_eq.2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply])
  simp only [homOfVertex, e, uncurry_pre_app, lift_whiskerRight_assoc, comp_lift_assoc,
    Category.comp_id, Category.id_comp]
  congr 2

/-- The simplicial structure of `S•∞C` is restriction along `Ar[θ]`: for a vertex `F` of
`Gap([m], C)` and `θ : [n] ⟶ [m]`, the vertex `θ^* F` of `Gap([n], C)` takes the value
`F(θ i, θ j)` at `(i, j)`. -/
theorem sInfty_map_vertex (C : SSet.{u}) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (F : (gap C k.unop.len : SSet.{u}) _⦋0⦌) (p : ULift.{u} (SimplexCategory.Ar l.unop.len)) :
    (homOfVertex (((sInfty C).map θ).app _ F : (gap C l.unop.len : SSet.{u}) _⦋0⦌).1).app
        (Opposite.op ⦋0⦌) (nerveEquiv.symm p) =
      (homOfVertex F.1).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (SimplexCategory.Ar.map θ.unop.toOrderHom p)) := by
  change (homOfVertex (((pre (nerveMap (SimplexCategory.Ar.map.{u}
    θ.unop.toOrderHom).monotone.functor)).app C).app _ F.1)).app (Opposite.op ⦋0⦌) _ = _
  rw [homOfVertex_pre]
  exact congrArg (fun x => (homOfVertex F.1).app (Opposite.op ⦋0⦌) x) (nerveMap_app_mk₀ _ p)

/-- `Ar^{(n)} ⟶ Ar[n]`, the projection onto the single coordinate. -/
def multiArOne (n : ℕ) : multiAr.{u} (fun _ : Fin 1 => n) →o ULift.{u} (SimplexCategory.Ar n) :=
  ⟨fun p => ⟨p.down 0⟩, fun _ _ h => h 0⟩

/-- For `q = 1` the multisimplicial gap conditions are the `Gap([n], C)` conditions: a diagram
`F : N(Ar[n]) ⟶ C` satisfies the conditions of `Gap([n], C)` iff its transport along
`Ar^{(n)} ≃o Ar[n]` satisfies those of `Gap(([n]), C)`. -/
theorem multiGap_one_iff_gap (C : SSet.{u}) (n : ℕ)
    (F : nerve (ULift.{u} (SimplexCategory.Ar n)) ⟶ C) :
    IsGapDiagram (fun p => p.down.1.1 = p.down.1.2) (gapShape n) F ↔
      IsGapDiagram (fun p => ∃ r, (p.down r).1.1 = (p.down r).1.2)
        (multiGapShape fun _ : Fin 1 => n) (nerveMap (multiArOne n).monotone.functor ≫ F) := by
  have h₀ (p : multiAr.{u} fun _ : Fin 1 => n) :
      (nerveMap (multiArOne n).monotone.functor ≫ F).app (Opposite.op ⦋0⦌) (nerveEquiv.symm p) =
        F.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (multiArOne n p)) :=
    congrArg (fun x => F.app (Opposite.op ⦋0⦌) x) (nerveMap_app_mk₀ _ p)
  have h₂ (σ : Fin 3 →o multiAr.{u} fun _ : Fin 1 => n) :
      (nerveMap (multiArOne n).monotone.functor ≫ F).app (Opposite.op ⦋2⦌) σ.monotone.functor =
        F.app (Opposite.op ⦋2⦌) ((multiArOne n).comp σ).monotone.functor :=
    congrArg (fun x => F.app (Opposite.op ⦋2⦌) x) (CategoryTheory.Functor.ext (fun _ => rfl)
      fun _ _ _ => Subsingleton.elim _ _)
  let ι : ULift.{u} (SimplexCategory.Ar n) →o multiAr.{u} fun _ : Fin 1 => n :=
    ⟨fun p => ⟨fun _ => p.down⟩, fun _ _ h _ => h⟩
  refine ⟨fun ⟨hZ, hS⟩ => ⟨fun p ⟨r, hr⟩ => ?_, fun σ₁ σ₂ hσ => ?_⟩,
    fun ⟨hZ, hS⟩ => ⟨fun p hp => ?_, fun σ₁ σ₂ hσ => ?_⟩⟩
  · rw [h₀]
    obtain rfl := Subsingleton.elim r 0
    exact hZ _ hr
  · rw [h₂, h₂]
    obtain ⟨r, i, j, k, -, h₁, h₂', h₃, h₄, h₅, h₆⟩ := hσ
    obtain rfl := Subsingleton.elim r 0
    exact hS _ _ ⟨i, j, k, h₁, h₂', h₃, h₄, h₅, h₆⟩
  · have := hZ (ι p) ⟨0, hp⟩
    rwa [h₀] at this
  · have := hS (ι.comp σ₁) (ι.comp σ₂) (by
      obtain ⟨i, j, k, h₁, h₂', h₃, h₄, h₅, h₆⟩ := hσ
      exact ⟨0, i, j, k, fun _ r' hr' => absurd (Subsingleton.elim r' 0) hr', h₁, h₂', h₃, h₄, h₅,
        h₆⟩)
    rwa [h₂, h₂] at this

/-- Any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{u}) : Prop := ∀ ⦃Z : SSet.{u}⦄ (a b : Z ⟶ Y), a = b

theorem sub_point : Subterminal (Δ[0] : SSet.{u}) :=
  fun _ a b => stdSimplex.isTerminalObj₀.hom_ext a b

theorem sub_ihom {A Y : SSet.{u}} (hY : Subterminal Y) : Subterminal ((ihom A).obj Y) :=
  fun _ _ _ => uncurry_injective (hY _ _)

theorem sub_tensor {A B : SSet.{u}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

theorem sub_pullback {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ => pullback.hom_ext (hA _ _) (hB _ _)

/-- The point of `Y^A` at a point `p` of `Y`. -/
def ptIhom {A Y : SSet.{u}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

theorem triv {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ => ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

theorem sub_homSpace {Y : SSet.{u}} (hY : Subterminal Y) (v w : Y _⦋0⦌) :
    Subterminal (homSpace Y v w) := by
  unfold homSpace; exact sub_pullback (sub_ihom hY) sub_point

/-- The point of a mapping space of a subterminal simplicial set. -/
def ptHomSpace {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v w : Y _⦋0⦌) :
    Δ[0] ⟶ homSpace Y v w := by
  unfold homSpace; exact pullback.lift (ptIhom p) (𝟙 _) (sub_tensor hY hY _ _)

theorem terminal_initial {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v : Y _⦋0⦌) :
    IsHomTerminal Y v ∧ IsHomInitial Y v :=
  ⟨fun w => triv (sub_homSpace hY w v) (ptHomSpace hY p w v),
    fun w => triv (sub_homSpace hY v w) (ptHomSpace hY p v w)⟩

theorem simplex_eq {X : SSet.{u}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) : a = b :=
  yonedaEquiv.symm.injective (hX _ _)

/-- The vertex of `Δ[0]` is a zero object. -/
theorem zero_point (v : (Δ[0] : SSet.{u}) _⦋0⦌) : IsZeroVertex Δ[0] v :=
  ⟨(terminal_initial sub_point (𝟙 _) v).2, (terminal_initial sub_point (𝟙 _) v).1⟩

/-- Every square of `Δ[0]` is a pushout. -/
theorem isPushoutSquare_point {x'' x y'' y : (Δ[0] : SSet.{u}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    sub_pullback (sub_ihom (sub_ihom sub_point)) sub_point
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') := pullback.lift (ptIhom (ptIhom (𝟙 _)))
    (𝟙 _) (sub_tensor (sub_ihom (sub_ihom sub_point)) (sub_ihom (sub_ihom sub_point)) _ _)
  exact ⟨yonedaEquiv pt, simplex_eq sub_point _ _, simplex_eq sub_point _ _,
    simplex_eq sub_point _ _, simplex_eq sub_point _ _, (terminal_initial hs pt _).2⟩

/-- Any two 2-simplices of `Δ[0]` form a pushout square. -/
theorem isPushoutTriangles_point (σ₁ σ₂ : (Δ[0] : SSet.{u}) _⦋2⦌) : IsPushoutTriangles σ₁ σ₂ := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  exact ⟨v, v, v, v, Edge.id v, Edge.id v, Edge.id v, Edge.id v, Edge.id v,
    Edge.CompStruct.idCompId v, Edge.CompStruct.idCompId v, simplex_eq sub_point _ _,
    simplex_eq sub_point _ _, isPushoutSquare_point _ _⟩

/-- `Gap([n], Δ[0])` is all of `Fun(N Ar[n], Δ[0])`. -/
theorem gap_point (n : ℕ) : gap (Δ[0] : SSet.{u}) n = ⊤ := by
  refine le_antisymm le_top fun U s _ => ?_
  exact fun _ => ⟨fun _ _ => zero_point _, fun _ _ _ => isPushoutTriangles_point _ _⟩

/-- A map out of `Δ[0]` into a subterminal simplicial set is onto. -/
theorem range_eq_top {A : SSet.{u}} (hA : Subterminal A) (f : Δ[0] ⟶ A) :
    Subcomplex.range f = ⊤ := by
  refine le_antisymm le_top fun U s _ => ?_
  refine ⟨(stdSimplex.isTerminalObj₀.from A).app U s, ?_⟩
  change (stdSimplex.isTerminalObj₀.from A ≫ f).app U s = s
  rw [hA (stdSimplex.isTerminalObj₀.from A ≫ f) (𝟙 A)]
  rfl

/-- Every vertex of a simplicial set lies in its core. -/
theorem mem_core_zero (X : SSet.{u}) (v : X _⦋0⦌) : v ∈ X.isoCore.obj (Opposite.op ⦋0⦌) := by
  intro f
  obtain rfl : f = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  exact ⟨trivial, ⟨(Edge.InvStruct.invStructId v).ofEq rfl⟩⟩

/-- The realisation of a simplicial object of simplicial sets without vertices has no
vertices. -/
theorem realizationH_not_nonempty (B : SimplicialObject SSet.{u})
    (hB : ∀ k, ¬ (B.obj k).Nonempty) :
    ¬ (realizationH B).Nonempty := by
  have h (a : SimplexCategoryᵒᵖ) (b : SimplexCategory) : IsInitial (B.obj a ⊗ stdSimplex.obj b) :=
    isInitialOfNotNonempty fun _ => hB a (nonempty_of_hom (fst (B.obj a) (stdSimplex.obj b)))
  intro hne
  have := hne
  have hI : IsInitial (realizationH B) := IsInitial.ofUniqueHom
    (fun Y => coend.desc (fun j => (h _ j).to Y) fun _ _ _ => (h _ _).hom_ext _ _)
    fun _ _ => coend.hom_ext fun j => (h _ j).hom_ext _ _
  exact hB (Opposite.op ⦋0⦌) (nonempty_of_hom (hI.to (B.obj (Opposite.op ⦋0⦌))))

/-- The topological realisation of a simplicial set without vertices is empty. -/
theorem toTop_isEmpty (X : SSet.{u}) (hX : ¬ X.Nonempty) : IsEmpty (toTop.obj X) :=
  ⟨fun x => ((IsInitial.isInitialObj toTop _ (isInitialOfNotNonempty hX)).to
    (TopCat.of PEmpty) x).elim⟩

/-- The topological realisation of a simplicial set with a vertex is nonempty. -/
theorem toTop_nonempty (X : SSet.{u}) [X.Nonempty] : Nonempty (toTop.obj X) :=
  ⟨(toTopSimplex.inv.app ⦋0⦌ ≫ toTop.map (yonedaEquiv.symm (Classical.arbitrary (X _⦋0⦌))))
    (Classical.arbitrary _)⟩

/-- `K_C^{(0)} = |C^iso|` is nonempty for `C = Δ[1]`, which has no zero object. -/
theorem kTheorySpectrumSpace_zero_nonempty :
    Nonempty (kTheorySpectrumSpace (Δ[1] : SSet.{u}) 0) := by
  let P := multiAr.{u} fun _ : Fin 0 => 0
  let F : ((ihom (nerve P)).obj Δ[1]) _⦋0⦌ :=
    yonedaEquiv (curry (stdSimplex.isTerminalObj₀.from _ ≫
      yonedaEquiv.symm (Classical.arbitrary (Δ[1] _⦋0⦌))))
  let B := multiGapDiag (Δ[1] : SSet.{u}) 0 ⋙ coreFunctor
  let v : (B.obj (Opposite.op ⦋0⦌)) _⦋0⦌ :=
    ⟨⟨F, fun _ => ⟨fun _ ⟨r, _⟩ => r.elim0, fun _ _ ⟨r, _⟩ => r.elim0⟩⟩, mem_core_zero _ _⟩
  have : (realizationH B).Nonempty := nonempty_of_hom (lift (yonedaEquiv.symm v) (𝟙 Δ[0]) ≫
    coend.ι (B ⋙ curriedTensor SSet ⋙ (Functor.whiskeringLeft _ _ _).obj stdSimplex) ⦋0⦌)
  exact toTop_nonempty _

/-- Without zero objects, `K_C^{(1)} = |(S•∞C)^iso|` is empty. -/
theorem kTheorySpectrumSpace_one_isEmpty (C : SSet.{u}) (hC : ∀ z, ¬ IsZeroVertex C z) :
    IsEmpty (kTheorySpectrumSpace C 1) :=
  toTop_isEmpty _ (realizationH_not_nonempty _ fun _ ⟨v⟩ =>
    hC _ ((v.1.2 (𝟙 _)).1 ⟨fun _ => ⟨(0, 0), le_rfl⟩⟩ ⟨0, rfl⟩))

end SSet.SConstructionSanity

namespace SSet.SConstructionSanity

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

/-- The loops of `kTheorySpaceAt C v` start at a vertex of `|(S•∞C)^iso|`: the image of a map
`Δ[0] ⟶ realizationH (sInftyIso C)`. -/
theorem kTheorySpaceAt_basepoint_vertex (C : SSet.{u})
    (v : ((sInftyIso C).obj (Opposite.op ⦋0⦌)) _⦋0⦌) :
    ∃ f : Δ[0] ⟶ realizationH (sInftyIso C),
      ∀ γ : kTheorySpaceAt C v, γ 0 ∈ Set.range (toTop.map f) :=
  ⟨_, fun γ => ⟨toTopSimplex.inv.app ⦋0⦌ default, γ.source.symm⟩⟩

/-- The K-theory space of `Δ[0]` at the vertex of `Gap([0], Δ[0])` is defined and inhabited. -/
theorem kTheorySpaceAt_point_nonempty :
    ∃ v : ((sInftyIso (Δ[0] : SSet.{u})).obj (Opposite.op ⦋0⦌)) _⦋0⦌,
      Nonempty (kTheorySpaceAt (Δ[0] : SSet.{u}) v) := by
  let F : ((ihom (nerve (ULift.{u} (SimplexCategory.Ar 0)))).obj Δ[0]) _⦋0⦌ :=
    yonedaEquiv (curry (stdSimplex.isTerminalObj₀.from _ ≫ 𝟙 _))
  have hF : F ∈ (gap (Δ[0] : SSet.{u}) 0).obj (Opposite.op ⦋0⦌) := by
    rw [gap_point]; trivial
  exact ⟨⟨⟨F, hF⟩, mem_core_zero _ _⟩, ⟨Path.refl _⟩⟩

/-- `multiGapDiag C q` is the diagonal of the multisimplicial ∞-category `multiSInfty C q`: its
composite with `Δ^op ⥤ (Δ^op)^q`, `[k] ↦ ([k], …, [k])`. -/
theorem multiGapDiag_eq_diagonal (C : SSet.{u}) (q : ℕ) :
    multiGapDiag C q = Functor.pi' (fun _ : Fin q => 𝟭 SimplexCategoryᵒᵖ) ⋙ multiSInfty C q :=
  rfl

/-- The multisimplicial structure of `(S∞)^{(q)}C` acts coordinatewise: for a vertex `F` of
`Gap(([k_1],…,[k_q]), C)` and `θ_r : [l_r] ⟶ [k_r]`, the vertex `(θ_r)_r^* F` of
`Gap(([l_1],…,[l_q]), C)` takes the value `F((θ_1 i_1, θ_1 j_1); …; (θ_q i_q, θ_q j_q))`. -/
theorem multiSInfty_map_vertex (C : SSet.{u}) {q : ℕ} {k l : Fin q → SimplexCategoryᵒᵖ}
    (θ : k ⟶ l) (F : (multiGap C fun r => (k r).unop.len : SSet.{u}) _⦋0⦌)
    (p : multiAr.{u} fun r => (l r).unop.len) :
    (homOfVertex (((multiSInfty C q).map θ).app _ F :
        (multiGap C fun r => (l r).unop.len : SSet.{u}) _⦋0⦌).1).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm p) =
      (homOfVertex F.1).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (multiArMapPi (fun r => (θ r).unop.toOrderHom) p)) := by
  change (homOfVertex (((pre (nerveMap (multiArMapPi.{u} fun r =>
    (θ r).unop.toOrderHom).monotone.functor)).app C).app _ F.1)).app (Opposite.op ⦋0⦌) _ = _
  rw [homOfVertex_pre]
  exact congrArg (fun x => (homOfVertex F.1).app (Opposite.op ⦋0⦌) x) (nerveMap_app_mk₀ _ p)

end SSet.SConstructionSanity
