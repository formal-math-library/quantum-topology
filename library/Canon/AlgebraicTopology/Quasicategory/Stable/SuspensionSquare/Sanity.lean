import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.CategoryTheory.Triangulated.FiberCofiber
import Canon.Lemmas.FoundationalLemmas.SuspensionSquare.NonzeroLoop
import Canon.Lemmas.FoundationalLemmas.SuspensionSquare.ShiftEquivalence
import Canon.Lemmas.InfinityCat.Stable.ShiftFunctorValues
import Canon.Lemmas.Quasicategory.StableTerminal
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveSquareFamily
import Canon.Models.NerveCofiberAb
import Canon.Models.NerveSquare
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Tests: suspension squares, loop squares, shift functors

* In any `C`: the simplices of `C_Σ`, `C_Ω` are those with all vertices there; `C_Σ` is the
  simplicial set `SSet.suspensionSquares` of the library; the values of shift functors close, or
  open, squares of `C_Σ`, `C_Ω`.
* In a stable `C`: `C_Σ = C_Ω`; every object has both universal squares; `ΩΣc` and `ΣΩc` may be
  taken to be `c`.
* In every stable `C` shift functors exist, their values are unique up to isomorphism and inverse
  to each other in the homotopy category, and no iterate of either kills a nonzero object; so the
  zero functor of abelian groups shows that their nerve is not stable. As functors, they are
  unique up to natural equivalence and are inverse equivalences.
* Outside nerves of categories the far corners need not vanish: pointed spaces have a loop square,
  and their opposite a suspension square, with a nonzero object there.
* In the nerve of a category: a commutative square is a (co)exact triangle exactly when it is a
  pushout (pullback) with zero lower left corner, and lies in `C_Σ` (`C_Ω`) when the upper right
  corner is zero also.
* In the nerve of abelian groups: the square `ℤ → 0, 0 → 0` is in `C_Σ` and not in `C_Ω`, its
  mirror `0 → 0, 0 → ℤ` is in `C_Ω` and not in `C_Σ`; the squares `ℤ = ℤ, 0 = 0` and its transpose
  are pushouts and pullbacks and are in neither; the zero functor is the shift in both directions
  and the identity is neither.
-/

namespace SSet.SuspensionSquareSanity

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite NervePushout NerveFiberLegs NerveCofiberAb NerveSquare

universe u

variable {C : SSet.{u}}

/-- A simplex lies in `C_Σ` exactly when each of its vertices is a coexact triangle that is zero
at the upper right. -/
theorem mem_suspensionDiagrams_vertex_iff (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) :
    F ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ↔
      IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0) :=
  ⟨fun h ↦ by simpa using h (𝟙 _), fun h f ↦ by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]⟩

/-- The same for `C_Ω`. -/
theorem mem_loopDiagrams_vertex_iff (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) :
    F ∈ (loopDiagrams C).obj (op ⦋0⦌) ↔
      IsExactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0) :=
  ⟨fun h ↦ by simpa using h (𝟙 _), fun h f ↦ by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]⟩

/-- A map into the full simplicial subset, followed by evaluation, at a vertex. -/
theorem comp_ι_evalAt_app {A : ((ihom (Δ[1] ⊗ Δ[1])).obj C).Subcomplex} (s : C ⟶ (A : SSet.{u}))
    (i j : Fin 2) (c : C _⦋0⦌) :
    (s ≫ A.ι ≫ evalAt C (unitSquareVertex i j)).app _ c =
      squareCorner C (s.app _ c).1 i j :=
  evalAt_app_eq_homOfVertex_app _ _

/-- The value of a suspension functor at `c` closes a square of `C_Σ` that starts at `c`. -/
theorem exists_suspensionSquare {S L : C ⟶ C} (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    ∃ F ∈ (suspensionDiagrams C).obj (op ⦋0⦌),
      squareCorner C F 0 0 = c ∧ squareCorner C F 1 1 = S.app _ c := by
  obtain ⟨⟨s, h₀, h₁⟩, -⟩ := h
  exact ⟨(s.app _ c).1, (s.app _ c).2,
    by rw [← comp_ι_evalAt_app, h₀]; rfl, by rw [← comp_ι_evalAt_app, h₁]⟩

/-- The value of a loop functor at `c` opens a square of `C_Ω` that ends at `c`. -/
theorem exists_loopSquare {S L : C ⟶ C} (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    ∃ F ∈ (loopDiagrams C).obj (op ⦋0⦌),
      squareCorner C F 1 1 = c ∧ squareCorner C F 0 0 = L.app _ c := by
  obtain ⟨-, l, h₀, h₁⟩ := h
  exact ⟨(l.app _ c).1, (l.app _ c).2,
    by rw [← comp_ι_evalAt_app, h₀]; rfl, by rw [← comp_ι_evalAt_app, h₁]⟩

/-- The triangle through `(0, 1)` of a square is `squareTriangle` of index `1`. -/
theorem simplex_map_lower (f : Δ[1] ⊗ Δ[1] ⟶ C) :
    ((unitSquareTriangle 0 1).map f).simplex = squareTriangle f 1 := by
  rw [Edge.CompStruct.map_simplex, squareTriangle, yonedaEquiv_comp]
  congr 1

/-- The triangle through `(1, 0)` of a square is `squareTriangle` of index `0`. -/
theorem simplex_map_upper (f : Δ[1] ⊗ Δ[1] ⟶ C) :
    ((unitSquareTriangle 1 0).map f).simplex = squareTriangle f 0 := by
  rw [Edge.CompStruct.map_simplex, squareTriangle, yonedaEquiv_comp]
  congr 1

/-- `C_Σ` is the library's simplicial set of suspension squares. -/
theorem suspensionDiagrams_eq_suspensionSquares :
    suspensionDiagrams C = suspensionSquares C := by
  have key : ∀ F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌,
      IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0) ↔
        ∃ (x'' x y'' y : C _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
          (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
          (τ₂ : Edge.CompStruct g'' f h), τ₁.simplex = squareTriangle (homOfVertex F) 1 ∧
            τ₂.simplex = squareTriangle (homOfVertex F) 0 ∧ IsZeroVertex C x ∧
            IsZeroVertex C y'' ∧ IsPushoutSquare τ₁ τ₂ := by
    intro F
    constructor
    · rintro ⟨⟨hV, hP⟩, hU⟩
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, simplex_map_lower _, simplex_map_upper _, hU, hV, hP⟩
    · rintro ⟨_, x, y'', _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hx, hy, hP⟩
      obtain ⟨ex, ey, e⟩ := isPushoutSquare_congr (h₁.trans (simplex_map_lower _).symm)
        (h₂.trans (simplex_map_upper _).symm)
      exact ⟨⟨(congrArg (IsZeroVertex C) ey).mp hy, e.1 hP⟩, (congrArg (IsZeroVertex C) ex).mp hx⟩
  refine Subfunctor.ext (funext fun n ↦ Set.ext fun σ ↦ ?_)
  exact ⟨fun h f ↦ (key _).1 (h f), fun h f ↦ (key _).2 (h f)⟩

/-! ### Stable ∞-categories -/

/-- In a stable ∞-category, `C_Σ` and `C_Ω` coincide. -/
theorem suspensionDiagrams_eq_loopDiagrams (hC : IsStableCategory C) :
    suspensionDiagrams C = loopDiagrams C := by
  refine Subfunctor.ext (funext fun n ↦ Set.ext fun σ ↦ ?_)
  exact ⟨fun h f ↦ ⟨⟨(h f).1.1, (hC.pullback_iff_pushout _ _ (h f).1.1).2 (h f).1.2⟩, (h f).2⟩,
    fun h f ↦ ⟨⟨(h f).1.1, (hC.pullback_iff_pushout _ _ (h f).1.1).1 (h f).1.2⟩, (h f).2⟩⟩

/-- In a stable ∞-category `c` is the loop object of `Σc`: the square of `Σc` is also in
`C_Ω`. -/
theorem exists_loopSquare_suspension (hC : IsStableCategory C) {S L : C ⟶ C}
    (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    ∃ F ∈ (loopDiagrams C).obj (op ⦋0⦌),
      squareCorner C F 1 1 = S.app _ c ∧ squareCorner C F 0 0 = c := by
  obtain ⟨F, hF, h₀, h₁⟩ := exists_suspensionSquare h c
  exact ⟨F, suspensionDiagrams_eq_loopDiagrams hC ▸ hF, h₁, h₀⟩

/-- In a stable ∞-category `c` is the suspension of `Ωc`. -/
theorem exists_suspensionSquare_loop (hC : IsStableCategory C) {S L : C ⟶ C}
    (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    ∃ F ∈ (suspensionDiagrams C).obj (op ⦋0⦌),
      squareCorner C F 0 0 = L.app _ c ∧ squareCorner C F 1 1 = c := by
  obtain ⟨F, hF, h₀, h₁⟩ := exists_loopSquare h c
  exact ⟨F, (suspensionDiagrams_eq_loopDiagrams hC).symm ▸ hF, h₁, h₀⟩

/-- An edge to a terminal vertex. -/
theorem nonempty_edge_to_zero {z : C _⦋0⦌} (hz : IsZeroVertex C z) (c : C _⦋0⦌) :
    Nonempty (Edge c z) :=
  nonempty_edge_of_homSpace _ _ _ (nonempty_hom_of_trivialFibrations_toUnit (hz.2 c)).some

/-- In a stable ∞-category every object starts a pushout square on zero objects and ends a pullback
square on zero objects. -/
theorem exists_universal_squares (hC : IsStableCategory C) (c : C _⦋0⦌) :
    (∃ (z z' s : C _⦋0⦌) (a : Edge c z) (b : Edge z s) (a' : Edge c z') (b' : Edge z' s)
      (d : Edge c s) (τ₁ : Edge.CompStruct a b d) (τ₂ : Edge.CompStruct a' b' d),
      IsZeroVertex C z ∧ IsZeroVertex C z' ∧ IsPushoutSquare τ₁ τ₂) ∧
    ∃ (z z' w : C _⦋0⦌) (a : Edge w z) (b : Edge z c) (a' : Edge w z') (b' : Edge z' c)
      (d : Edge w c) (τ₁ : Edge.CompStruct a b d) (τ₂ : Edge.CompStruct a' b' d),
      IsZeroVertex C z ∧ IsZeroVertex C z' ∧ IsPullbackSquare τ₁ τ₂ := by
  obtain ⟨z, hz⟩ := hC.exists_zero
  obtain ⟨v, s, a, b, b', d, τ₁, τ₂, hv, h⟩ :=
    hC.exists_cofiber (nonempty_edge_to_zero hz c).some
  obtain ⟨w, v', a₂, b₂, a₂', d₂, σ₁, σ₂, hv', h'⟩ :=
    hC.exists_fiber (nonempty_edge_of_isHomInitial hz.1 c).some
  exact ⟨⟨v, z, s, a, b, _, b', d, τ₁, τ₂, hv, hz, h⟩,
    v', z, w, a₂, b₂, a₂', _, d₂, σ₁, σ₂, hv', hz, h'⟩

/-- Every stable ∞-category has shift functors. -/
theorem shiftFunctors_exist (hC : IsStableCategory C) : ∃ S L : C ⟶ C, AreShiftFunctors C S L :=
  InfinityCat.exists_areShiftFunctors hC

/-- In a stable ∞-category the shifts are unique up to isomorphism, and `[1]` and `[-1]` are
inverse to each other in the homotopy category. -/
theorem shift_values (hC : IsStableCategory C) {S L S' L' : C ⟶ C}
    (h : AreShiftFunctors C S L) (h' : AreShiftFunctors C S' L') (c : C _⦋0⦌) :
    Nonempty (hoObj (S.app _ c) ≅ hoObj (S'.app _ c)) ∧
      Nonempty (hoObj (L.app _ c) ≅ hoObj (L'.app _ c)) ∧
      Nonempty (hoObj (S.app _ (L.app _ c)) ≅ hoObj c) ∧
      Nonempty (hoObj (L.app _ (S.app _ c)) ≅ hoObj c) :=
  ⟨(InfinityCat.nonempty_iso_of_areShiftFunctors hC h h' c).1,
    (InfinityCat.nonempty_iso_of_areShiftFunctors hC h h' c).2,
    InfinityCat.nonempty_iso_suspension_loop hC h c,
    InfinityCat.nonempty_iso_loop_suspension hC h c⟩

/-- In a stable ∞-category `[1]` and `[-1]` are determined as functors, up to natural
equivalence: an objectwise choice of universal squares that is not natural gives neither. -/
theorem shift_functors_unique (hC : IsStableCategory C) {S L S' L' : C ⟶ C}
    (h : AreShiftFunctors C S L) (h' : AreShiftFunctors C S' L') :
    InfinityCat.AreNaturallyEquivalent S S' ∧ InfinityCat.AreNaturallyEquivalent L L' :=
  FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_of_areShiftFunctors hC h h'

/-- In a stable ∞-category `[1]` and `[-1]` are equivalences, inverse to each other up to natural
equivalence. -/
theorem shift_functors_inverse (hC : IsStableCategory C) {S L : C ⟶ C}
    (h : AreShiftFunctors C S L) :
    InfinityCat.AreNaturallyEquivalent (S ≫ L) (𝟙 C) ∧
      InfinityCat.AreNaturallyEquivalent (L ≫ S) (𝟙 C) ∧
      InfinityCat.IsEquivalence S ∧ InfinityCat.IsEquivalence L :=
  ⟨FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_suspension_loop hC h,
    FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_loop_suspension hC h,
    FoundationalLemmas.SuspensionSquare.isEquivalence_of_areShiftFunctors hC h⟩

/-- Every shift `[n]`, `n` positive or negative, of a nonzero object is nonzero. -/
theorem shift_ne_zero (hC : IsStableCategory C) {S L : C ⟶ C} (h : AreShiftFunctors C S L)
    {c : C _⦋0⦌} (hc : ¬ IsZeroVertex C c) (n : ℕ) :
    ¬ IsZeroVertex C ((fun x ↦ S.app _ x)^[n] c) ∧
      ¬ IsZeroVertex C ((fun x ↦ L.app _ x)^[n] c) := by
  have := hC.quasicategory
  induction n with
  | zero => exact ⟨hc, hc⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨fun h₁ ↦ ih.1 ((InfinityCat.isZeroVertex_suspension_iff hC h _).1 h₁), fun h₂ ↦
      ih.2 (InfinityCat.isZeroVertex_of_iso
        (InfinityCat.nonempty_iso_suspension_loop hC h _).some
        ((InfinityCat.isZeroVertex_suspension_iff hC h _).2 h₂))⟩

/-- A stable example without hypotheses: on the point the identity is both shifts. -/
theorem areShiftFunctors_point :
    IsStableCategory (Δ[0] : SSet.{u}) ∧ AreShiftFunctors (Δ[0] : SSet.{u}) (𝟙 _) (𝟙 _) := by
  have hC := isStableCategory_terminal.{u} SSet.stdSimplex.isTerminalObj₀
  obtain ⟨S, L, h⟩ := shiftFunctors_exist hC
  refine ⟨hC, ?_⟩
  obtain rfl := SSet.stdSimplex.isTerminalObj₀.hom_ext S (𝟙 _)
  obtain rfl := SSet.stdSimplex.isTerminalObj₀.hom_ext L (𝟙 _)
  exact h

/-- In the source's setting, a pointed ∞-category with pushouts, a square of `C_Σ` is determined
by the object where it starts: evaluation at `(0, 0)` is an equivalence. -/
theorem isEquivalence_evalFirst [Quasicategory C] (hz : ∃ z, IsZeroVertex C z)
    (hp : InfinityCat.HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) :
    InfinityCat.IsEquivalence ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)) :=
  InfinityCat.isEquivalence_suspensionFirstCorner hz hp

/-- Dually, in a stable ∞-category a square of `C_Ω` is determined by the object where it ends:
evaluation at `(1, 1)` is an equivalence. -/
theorem isEquivalence_evalLast (hC : IsStableCategory C) :
    InfinityCat.IsEquivalence ((loopDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)) := by
  rw [← suspensionDiagrams_eq_loopDiagrams hC]
  exact InfinityCat.isEquivalence_suspensionLastCorner hC

/-- Both `C_Σ` and `C_Ω` are ∞-categories when `C` is one. -/
theorem quasicategory_diagrams [Quasicategory C] :
    Quasicategory (suspensionDiagrams C : SSet.{u}) ∧ Quasicategory (loopDiagrams C : SSet.{u}) :=
  ⟨InfinityCat.quasicategory_fullSubcomplex
      {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)},
    InfinityCat.quasicategory_fullSubcomplex
      {F | IsExactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}⟩

/-- `C_Ω` is dual to `C_Σ`: a square is a loop square exactly when the reversed square is a
suspension square of the opposite ∞-category. -/
theorem loopDiagrams_dual [Quasicategory C] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    diagramVertex z ∈ (loopDiagrams C).obj (op ⦋0⦌) ↔
      diagramVertex (InfinityCat.opSquare z) ∈ (suspensionDiagrams C.op).obj (op ⦋0⦌) :=
  (InfinityCat.mem_suspensionDiagrams_opSquare_iff z).symm

/-- Both shifts send zero objects to zero objects, and a nonempty ∞-category without a zero
object has no shift functors. -/
theorem shift_zero :
    (∀ (_ : IsStableCategory C) {S L : C ⟶ C}, AreShiftFunctors C S L → ∀ z : C _⦋0⦌,
      IsZeroVertex C z → IsZeroVertex C (S.app _ z) ∧ IsZeroVertex C (L.app _ z)) ∧
    ∀ (S L : C ⟶ C) (_ : C _⦋0⦌), (∀ z : C _⦋0⦌, ¬ IsZeroVertex C z) →
      ¬ AreShiftFunctors C S L := by
  refine ⟨fun hC S L h z hz ↦
    have := hC.quasicategory
    ⟨(InfinityCat.isZeroVertex_suspension_iff hC h z).2 hz,
      (InfinityCat.isZeroVertex_suspension_iff hC h _).1 (InfinityCat.isZeroVertex_of_iso
        (InfinityCat.nonempty_iso_suspension_loop hC h z).some.symm hz)⟩, fun S L c hn h ↦ ?_⟩
  obtain ⟨F, hF, -, -⟩ := exists_suspensionSquare h c
  exact hn _ ((mem_suspensionDiagrams_vertex_iff F).1 hF).2

/-- `C_Ω` puts no condition on its first corner: in pointed spaces the loops of `K(ℤ/2, 1)` are
not a point. -/
theorem exists_mem_loopDiagrams_corner_ne_zero :
    ∃ (C : SSet.{u + 1}) (_ : C.Quasicategory) (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌),
      F ∈ (loopDiagrams C).obj (op ⦋0⦌) ∧ ¬ IsZeroVertex C (squareCorner C F 0 0) := by
  obtain ⟨C, hC, s, hs, hn⟩ :=
    FoundationalLemmas.SuspensionSquare.exists_mem_loopDiagrams_not_isZeroVertex.{u}
  exact ⟨C, hC, diagramVertex s, hs, by rwa [squareCorner, homOfVertex_diagramVertex_eq]⟩

/-- `C_Σ` puts no condition on its last corner: in the opposite of pointed spaces a suspension is
not zero. -/
theorem exists_mem_suspensionDiagrams_corner_ne_zero :
    ∃ (C : SSet.{u + 1}) (_ : C.Quasicategory) (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌),
      F ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧ ¬ IsZeroVertex C (squareCorner C F 1 1) := by
  obtain ⟨C, hC, s, hs, hn⟩ :=
    FoundationalLemmas.SuspensionSquare.exists_mem_suspensionDiagrams_not_isZeroVertex.{u}
  exact ⟨C, hC, diagramVertex s, hs, by rwa [squareCorner, homOfVertex_diagramVertex_eq]⟩

/-! ### Nerves -/

section Nerve

variable {D : Type u} [SmallCategory D] {X U V Y : D} {t : X ⟶ U} {l : X ⟶ V} {r : U ⟶ Y}
  {b : V ⟶ Y} (w : t ≫ r = l ≫ b)

/-- The corners of `square`. -/
theorem squareCorner_square :
    squareCorner _ (square t l r b w) 0 0 = nerveEquiv.symm X ∧
      squareCorner _ (square t l r b w) 1 0 = nerveEquiv.symm U ∧
      squareCorner _ (square t l r b w) 0 1 = nerveEquiv.symm V ∧
      squareCorner _ (square t l r b w) 1 1 = nerveEquiv.symm Y := by
  simp only [squareCorner, square, homOfVertex_diagramVertex_eq]
  exact squareMap_app_unitSquareVertex w

/-- A commutative square is a coexact triangle of the nerve exactly when it is a pushout with
zero lower left corner. -/
theorem isCoexactTriangle_square_iff :
    IsCoexactTriangle (nerve D) (square t l r b w) ↔ IsZero V ∧ IsPushout t l r b := by
  rw [IsCoexactTriangle, squareCorner, square, homOfVertex_diagramVertex_eq,
    isPushoutSquare_squareMap_iff, (squareMap_app_unitSquareVertex w).2.2.1,
    isZeroVertex_nerve_iff_isZero]

/-- A commutative square is an exact triangle of the nerve exactly when it is a pullback with
zero lower left corner. -/
theorem isExactTriangle_square_iff :
    IsExactTriangle (nerve D) (square t l r b w) ↔ IsZero V ∧ IsPullback t l r b := by
  rw [IsExactTriangle, squareCorner, square, homOfVertex_diagramVertex_eq,
    isPullbackSquare_squareMap_iff, (squareMap_app_unitSquareVertex w).2.2.1,
    isZeroVertex_nerve_iff_isZero]

/-- Membership of a commutative square in `C_Σ` of the nerve. -/
theorem square_mem_suspensionDiagrams_iff :
    square t l r b w ∈ (suspensionDiagrams (nerve D)).obj (op ⦋0⦌) ↔
      IsZero U ∧ IsZero V ∧ IsPushout t l r b := by
  rw [mem_suspensionDiagrams_vertex_iff, isCoexactTriangle_square_iff,
    (squareCorner_square w).2.1, isZeroVertex_nerve_iff_isZero]
  tauto

/-- Membership of a commutative square in `C_Ω` of the nerve. -/
theorem square_mem_loopDiagrams_iff :
    square t l r b w ∈ (loopDiagrams (nerve D)).obj (op ⦋0⦌) ↔
      IsZero U ∧ IsZero V ∧ IsPullback t l r b := by
  rw [mem_loopDiagrams_vertex_iff, isExactTriangle_square_iff,
    (squareCorner_square w).2.1, isZeroVertex_nerve_iff_isZero]
  tauto

/-- In the nerve of a category, a square of `C_Σ` ends at a zero object. -/
theorem isZero_of_mem_suspensionDiagrams {F : ((ihom (Δ[1] ⊗ Δ[1])).obj (nerve D)) _⦋0⦌}
    (hF : F ∈ (suspensionDiagrams (nerve D)).obj (op ⦋0⦌)) {x y : D}
    (hx : squareCorner _ F 0 0 = nerveEquiv.symm x) (hy : squareCorner _ F 1 1 = nerveEquiv.symm y) :
    IsZero y := by
  obtain ⟨z, z', a, b, a', b', d, τ₁, τ₂, hz, hz', hP⟩ :
      ∃ (z z' : (nerve D) _⦋0⦌) (a : Edge (nerveEquiv.symm x) z) (b : Edge z (nerveEquiv.symm y))
        (a' : Edge (nerveEquiv.symm x) z') (b' : Edge z' (nerveEquiv.symm y))
        (d : Edge _ _) (τ₁ : Edge.CompStruct a b d) (τ₂ : Edge.CompStruct a' b' d),
        IsZeroVertex _ z ∧ IsZeroVertex _ z' ∧ IsPushoutSquare τ₁ τ₂ := by
    rw [← hx, ← hy]
    obtain ⟨⟨hV, hP⟩, hU⟩ := (mem_suspensionDiagrams_vertex_iff F).1 hF
    exact ⟨_, _, _, _, _, _, _, _, _, hV, hU, hP⟩
  obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨Z', rfl⟩ := nerveEquiv.symm.surjective z'
  obtain ⟨l, rfl⟩ := nerve.edgeMk_surjective a
  obtain ⟨b, rfl⟩ := nerve.edgeMk_surjective b
  obtain ⟨t, rfl⟩ := nerve.edgeMk_surjective a'
  obtain ⟨r, rfl⟩ := nerve.edgeMk_surjective b'
  rw [isZeroVertex_nerve_iff_isZero] at hz hz'
  have w : t ≫ r = l ≫ b := by
    have e₁ := nerve.homEquiv_comp τ₁
    have e₂ := nerve.homEquiv_comp τ₂
    have e := e₂.trans e₁.symm
    simp only [nerve.homEquiv_edgeMk] at e
    exact e
  have h' := (isPushoutSquare_congr (σ₁ := sqτ₁ (PushoutCocone.mk r b w))
    (σ₂ := sqτ₂ (PushoutCocone.mk r b w))
    (nerve_eq_of_δ (τ₁.d₂.trans (nerve.δ₂_mk₂_eq _ _).symm)
      (τ₁.d₀.trans (nerve.δ₀_mk₂_eq _ _).symm))
    (nerve_eq_of_δ (τ₂.d₂.trans (nerve.δ₂_mk₂_eq _ _).symm)
      (τ₂.d₀.trans (nerve.δ₀_mk₂_eq _ _).symm))).2.2.1 hP
  obtain ⟨hc⟩ := nonempty_isColimit_of_isPushoutSquare _ h'
  exact (IsPushout.of_isColimit hc).isZero_of_isZero hz' hz

/-- In the nerve of a category, a square of `C_Ω` starts at a zero object. -/
theorem isZero_of_mem_loopDiagrams {F : ((ihom (Δ[1] ⊗ Δ[1])).obj (nerve D)) _⦋0⦌}
    (hF : F ∈ (loopDiagrams (nerve D)).obj (op ⦋0⦌)) {x y : D}
    (hx : squareCorner _ F 1 1 = nerveEquiv.symm x) (hy : squareCorner _ F 0 0 = nerveEquiv.symm y) :
    IsZero y := by
  obtain ⟨z, z', a, b, a', b', d, τ₁, τ₂, hz, hz', hP⟩ :
      ∃ (z z' : (nerve D) _⦋0⦌) (a : Edge (nerveEquiv.symm y) z) (b : Edge z (nerveEquiv.symm x))
        (a' : Edge (nerveEquiv.symm y) z') (b' : Edge z' (nerveEquiv.symm x))
        (d : Edge _ _) (τ₁ : Edge.CompStruct a b d) (τ₂ : Edge.CompStruct a' b' d),
        IsZeroVertex _ z ∧ IsZeroVertex _ z' ∧ IsPullbackSquare τ₁ τ₂ := by
    rw [← hx, ← hy]
    obtain ⟨⟨hV, hP⟩, hU⟩ := (mem_loopDiagrams_vertex_iff F).1 hF
    exact ⟨_, _, _, _, _, _, _, _, _, hV, hU, hP⟩
  obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨Z', rfl⟩ := nerveEquiv.symm.surjective z'
  obtain ⟨l, rfl⟩ := nerve.edgeMk_surjective a
  obtain ⟨b, rfl⟩ := nerve.edgeMk_surjective b
  obtain ⟨t, rfl⟩ := nerve.edgeMk_surjective a'
  obtain ⟨r, rfl⟩ := nerve.edgeMk_surjective b'
  rw [isZeroVertex_nerve_iff_isZero] at hz hz'
  have w : t ≫ r = l ≫ b := by
    have e₁ := nerve.homEquiv_comp τ₁
    have e₂ := nerve.homEquiv_comp τ₂
    have e := e₂.trans e₁.symm
    simp only [nerve.homEquiv_edgeMk] at e
    exact e
  have h' := (isPullbackSquare_congr (σ₁ := pbτ₁ (PullbackCone.mk t l w))
    (σ₂ := pbτ₂ (PullbackCone.mk t l w))
    (nerve_eq_of_δ (τ₁.d₂.trans (nerve.δ₂_mk₂_eq _ _).symm)
      (τ₁.d₀.trans (nerve.δ₀_mk₂_eq _ _).symm))
    (nerve_eq_of_δ (τ₂.d₂.trans (nerve.δ₂_mk₂_eq _ _).symm)
      (τ₂.d₀.trans (nerve.δ₀_mk₂_eq _ _).symm))).1 hP
  have hb := (isPullbackSquare_nerve_iff t l w).1 h'
  exact IsZero.of_iso hz'
    { hom := t
      inv := hz'.to_ y
      hom_inv_id := hb.hom_ext (hz'.eq_of_tgt _ _) (hz.eq_of_tgt _ _)
      inv_hom_id := hz'.eq_of_src _ _ }

end Nerve

/-- In `{0 ≤ 1}` the constant square at the final object `1` is a pushout, and is not in `C_Σ`,
since `1` is no zero object: the corners must be zero, not merely final. -/
theorem const_top_not_mem_suspensionDiagrams :
    IsPushout (𝟙 (1 : Fin 2)) (𝟙 (1 : Fin 2)) (𝟙 _) (𝟙 _) ∧
      square (𝟙 (1 : Fin 2)) (𝟙 _) (𝟙 _) (𝟙 _) rfl ∉
        (suspensionDiagrams (nerve (Fin 2))).obj (op ⦋0⦌) := by
  refine ⟨IsPushout.of_horiz_isIso ⟨rfl⟩, fun h ↦ ?_⟩
  have hU := ((square_mem_suspensionDiagrams_iff rfl).1 h).1
  exact absurd (leOfHom (hU.to_ (0 : Fin 2))) (by decide)

/-! ### Abelian groups -/

/-- `ℤ → 0, 0 → 0` is a suspension square of abelian groups and not a loop square. -/
theorem toZero_mem_suspensionDiagrams_not_mem_loopDiagrams :
    square _ _ _ _ toZero_comm ∈ (suspensionDiagrams (nerve AbCat)).obj (op ⦋0⦌) ∧
      square _ _ _ _ toZero_comm ∉ (loopDiagrams (nerve AbCat)).obj (op ⦋0⦌) := by
  rw [square_mem_suspensionDiagrams_iff, square_mem_loopDiagrams_iff]
  refine ⟨⟨isZero_zeroObj, isZero_zeroObj, ?_⟩, fun ⟨_, _, h⟩ ↦ not_isZero_Z1 (IsZero.of_iso isZero_zeroObj
    { hom := intToZero
      inv := zeroToInt
      hom_inv_id := h.hom_ext (isZero_zeroObj.eq_of_tgt _ _) (isZero_zeroObj.eq_of_tgt _ _)
      inv_hom_id := isZero_zeroObj.eq_of_src _ _ })⟩
  rw [isZero_zeroObj.eq_of_tgt intToZero (isZero_zeroObj.from_ intObj)]
  exact IsPushout.of_isZero isZero_zeroObj intObj

/-- `0 → 0, 0 → ℤ` is a loop square of abelian groups and not a suspension square. -/
theorem fromZero_mem_loopDiagrams_not_mem_suspensionDiagrams :
    square _ _ _ _ fromZero_comm ∈ (loopDiagrams (nerve AbCat)).obj (op ⦋0⦌) ∧
      square _ _ _ _ fromZero_comm ∉ (suspensionDiagrams (nerve AbCat)).obj (op ⦋0⦌) := by
  rw [square_mem_suspensionDiagrams_iff, square_mem_loopDiagrams_iff]
  have : Mono zeroToInt := isZero_zeroObj.mono _
  exact ⟨⟨isZero_zeroObj, isZero_zeroObj, IsPullback.of_isLimit (PullbackCone.isLimitMkIdId zeroToInt)⟩,
    fun ⟨_, _, h⟩ ↦ not_isZero_Z1 (h.isZero_of_isZero isZero_zeroObj isZero_zeroObj)⟩

/-- `ℤ = ℤ` over `0 = 0` is an exact and coexact triangle outside `C_Σ` and `C_Ω`: its upper
right corner is not zero. -/
theorem id_top_triangle :
    (IsCoexactTriangle (nerve AbCat) (square _ _ _ _ id_top_comm) ∧
      IsExactTriangle (nerve AbCat) (square _ _ _ _ id_top_comm)) ∧
    square _ _ _ _ id_top_comm ∉ (suspensionDiagrams (nerve AbCat)).obj (op ⦋0⦌) ∧
      square _ _ _ _ id_top_comm ∉ (loopDiagrams (nerve AbCat)).obj (op ⦋0⦌) := by
  rw [square_mem_suspensionDiagrams_iff, square_mem_loopDiagrams_iff,
    isCoexactTriangle_square_iff, isExactTriangle_square_iff]
  exact ⟨⟨⟨isZero_zeroObj, IsPushout.of_horiz_isIso ⟨id_top_comm⟩⟩,
    isZero_zeroObj, IsPullback.of_horiz_isIso ⟨id_top_comm⟩⟩,
    fun h ↦ not_isZero_Z1 h.1, fun h ↦ not_isZero_Z1 h.1⟩

/-- The transpose, a pushout and a pullback with zero upper right corner, is no coexact or exact
triangle: its lower left corner is not zero. -/
theorem id_left_not_triangle :
    (IsPushoutSquare
        ((unitSquareTriangle 0 1).map (homOfVertex (square _ _ _ _ id_left_comm)))
        ((unitSquareTriangle 1 0).map (homOfVertex (square _ _ _ _ id_left_comm))) ∧
      IsPullbackSquare
        ((unitSquareTriangle 0 1).map (homOfVertex (square _ _ _ _ id_left_comm)))
        ((unitSquareTriangle 1 0).map (homOfVertex (square _ _ _ _ id_left_comm)))) ∧
    ¬ IsCoexactTriangle (nerve AbCat) (square _ _ _ _ id_left_comm) ∧
      ¬ IsExactTriangle (nerve AbCat) (square _ _ _ _ id_left_comm) := by
  rw [isCoexactTriangle_square_iff, isExactTriangle_square_iff]
  rw [square, homOfVertex_diagramVertex_eq, isPushoutSquare_squareMap_iff,
    isPullbackSquare_squareMap_iff]
  exact ⟨⟨IsPushout.of_vert_isIso ⟨id_left_comm⟩, IsPullback.of_vert_isIso ⟨id_left_comm⟩⟩,
    fun h ↦ not_isZero_Z1 h.1, fun h ↦ not_isZero_Z1 h.1⟩

/-- The square `ℤ → 0` beside `ℤ = ℤ`, with `ℤ` at the lower left. -/
def idLeftSquare : ((ihom (Δ[1] ⊗ Δ[1])).obj (nerve AbCat)) _⦋0⦌ :=
  square _ _ _ _ id_left_comm

/-- `idLeftSquare` is a pushout and a pullback in neither `C_Σ` nor `C_Ω`, not even a coexact or
exact triangle: a square needs a zero object at the lower left. -/
theorem idLeftSquare_outside :
    (IsPushoutSquare ((unitSquareTriangle 0 1).map (homOfVertex idLeftSquare))
        ((unitSquareTriangle 1 0).map (homOfVertex idLeftSquare)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map (homOfVertex idLeftSquare))
        ((unitSquareTriangle 1 0).map (homOfVertex idLeftSquare))) ∧
    ¬ IsCoexactTriangle (nerve AbCat) idLeftSquare ∧ ¬ IsExactTriangle (nerve AbCat) idLeftSquare ∧
      idLeftSquare ∉ (suspensionDiagrams (nerve AbCat)).obj (op ⦋0⦌) ∧
      idLeftSquare ∉ (loopDiagrams (nerve AbCat)).obj (op ⦋0⦌) :=
  ⟨id_left_not_triangle.1, id_left_not_triangle.2.1, id_left_not_triangle.2.2,
    fun h ↦ id_left_not_triangle.2.1 ((mem_suspensionDiagrams_vertex_iff _).1 h).1,
    fun h ↦ id_left_not_triangle.2.2 ((mem_loopDiagrams_vertex_iff _).1 h).1⟩

/-- The zero endofunctor of the category of abelian groups. -/
abbrev zeroFunctor : AbCat ⥤ AbCat := (CategoryTheory.Functor.const _).obj zeroObj

/-- The natural map from the identity to zero. -/
def toZeroFunctor : 𝟭 AbCat ⟶ zeroFunctor where
  app c := isZero_zeroObj.from_ c
  naturality _ _ _ := isZero_zeroObj.eq_of_tgt _ _

/-- The natural map from zero to the identity. -/
def fromZeroFunctor : zeroFunctor ⟶ 𝟭 AbCat where
  app c := isZero_zeroObj.to_ c
  naturality _ _ _ := isZero_zeroObj.eq_of_src _ _

/-- A vertex map `f : N D ⟶ Fun(Δ¹ × Δ¹, N D)` with values in a full simplicial subset factors
through it. -/
theorem exists_lift_family {D : Type u} [SmallCategory D]
    {P : ((ihom (Δ[1] ⊗ Δ[1])).obj (nerve D)) _⦋0⦌ → Prop}
    (f : nerve D ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj (nerve D))
    (h : ∀ c : (nerve D) _⦋0⦌, P (f.app _ c)) :
    ∃ g : nerve D ⟶ (fullSubcomplex _ P : SSet.{u}), g ≫ (fullSubcomplex _ P).ι = f :=
  ⟨Subcomplex.lift f (by
    rintro n _ ⟨x, rfl⟩
    intro v
    rw [← NatTrans.naturality_apply f v.op x]
    exact h _), Subcomplex.lift_ι _ _⟩

/-- In the nerve of abelian groups the zero functor is a suspension and a loop functor. -/
theorem zero_areShiftFunctors :
    AreShiftFunctors (nerve AbCat) (nerveMap zeroFunctor) (nerveMap zeroFunctor) := by
  have w : toZeroFunctor ≫ 𝟙 zeroFunctor = toZeroFunctor ≫ 𝟙 zeroFunctor := rfl
  have w' : 𝟙 zeroFunctor ≫ fromZeroFunctor = 𝟙 zeroFunctor ≫ fromZeroFunctor := rfl
  constructor
  · obtain ⟨g, hg⟩ := exists_lift_family
      (P := fun F ↦ IsCoexactTriangle _ F ∧ IsZeroVertex _ (squareCorner _ F 1 0))
      (family _ _ _ _ w) (fun c ↦ by
        obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
        rw [family_app_vertex w c]
        exact (mem_suspensionDiagrams_vertex_iff _).1 <| (square_mem_suspensionDiagrams_iff
          (NatTrans.congr_app w c)).2 ⟨isZero_zeroObj, isZero_zeroObj, IsPushout.of_isZero isZero_zeroObj c⟩)
    exact ⟨g, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg)).trans (family_comp_evalAt w).1,
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg)).trans (family_comp_evalAt w).2⟩
  · obtain ⟨g, hg⟩ := exists_lift_family
      (P := fun F ↦ IsExactTriangle _ F ∧ IsZeroVertex _ (squareCorner _ F 1 0))
      (family _ _ _ _ w') (fun c ↦ by
        obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
        rw [family_app_vertex w' c]
        have : Mono (isZero_zeroObj.to_ c) := isZero_zeroObj.mono _
        exact (mem_loopDiagrams_vertex_iff _).1 <| (square_mem_loopDiagrams_iff
          (NatTrans.congr_app w' c)).2 ⟨isZero_zeroObj, isZero_zeroObj,
          IsPullback.of_isLimit (PullbackCone.isLimitMkIdId (isZero_zeroObj.to_ c))⟩)
    exact ⟨g, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg)).trans (family_comp_evalAt w').2,
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg)).trans (family_comp_evalAt w').1⟩

/-- In the nerve of abelian groups the zero functor is the shift in both directions, and the
identity is neither a suspension nor a loop functor. -/
theorem shift_functors_of_ab :
    AreShiftFunctors (nerve AbCat) (nerveMap zeroFunctor) (nerveMap zeroFunctor) ∧
      ¬ AreShiftFunctors (nerve AbCat) (𝟙 _) (nerveMap zeroFunctor) ∧
        ¬ AreShiftFunctors (nerve AbCat) (nerveMap zeroFunctor) (𝟙 _) := by
  refine ⟨zero_areShiftFunctors, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨F, hF, h₀, h₁⟩ := exists_suspensionSquare h (nerveEquiv.symm intObj)
    exact not_isZero_Z1 (isZero_of_mem_suspensionDiagrams hF h₀ h₁)
  · obtain ⟨F, hF, h₁, h₀⟩ := exists_loopSquare h (nerveEquiv.symm intObj)
    exact not_isZero_Z1 (isZero_of_mem_loopDiagrams hF h₁ h₀)

/-- The nerve of abelian groups is not stable: its suspension kills `ℤ`. -/
theorem not_isStableCategory_ab : ¬ IsStableCategory (nerve AbCat) := fun hC ↦
  not_isZero_Z1 ((isZeroVertex_nerve_iff_isZero _).1
    ((InfinityCat.isZeroVertex_suspension_iff hC zero_areShiftFunctors (nerveEquiv.symm intObj)).1
      ((isZeroVertex_nerve_iff_isZero zeroObj).2 isZero_zeroObj)))

end

end SSet.SuspensionSquareSanity
