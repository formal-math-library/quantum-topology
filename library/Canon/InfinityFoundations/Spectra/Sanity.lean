import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare.Sanity
import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.EilenbergMacLaneSquares
import Canon.Lemmas.InfinityCat.PointedSquareLift
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits
import Canon.Lemmas.InfinityCat.StaircaseSquares
import Canon.Lemmas.InfinityCat.TerminalSquare
import Canon.Lemmas.InfinityCat.ZeroSpectrum
import Canon.Models.FinalPoint.Vertex

/-!
# Tests: spectra as the limit of the tower of loop functors

* The staircase has the vertices `(i, j)` with `|i - j| ≤ 1`; a diagram on it is a sequence of
  squares, each starting where the previous one ends, so an object of `spectra.objects C` is a
  sequence of loop squares meeting at their ends, a point of the limit of the tower.
* In a stable `C` every object is the last term of such a sequence, of its iterated suspensions.
* In the nerve of a category all the terms are zero objects; so the suspension squares of `ℤ`
  form none, and one loop square followed by constant squares forms none.
* The Eilenberg–MacLane spectrum of a group with two elements, with `K(A, n)` at `(n, n)`, is an
  object of `Sp` that is not zero, and its value under `Ω^∞` is not contractible.
* The zero spectrum is an object of `Sp`, and its value under `Ω^∞` is the point; the constant
  diagram at two points, pointed at one of them, is no spectrum.
* `Sp` is a quasicategory, the zero spectrum is a zero object of it, and the values of `Ω^∞` have
  base points.
* A spectrum on the grid, of `SSet.infinityCategoryOfSpectra`, gives one on the staircase.
* The last term is the value at `(0, 0)`, not at `(1, 1)`.
* Exact triangles with a nonzero upper right corner do not make spectrum objects.
* A spectrum object on the grid `ℤ × ℤ`, of `SSet.stabilization C`, restricts to one on the
  staircase with the same `Ω^∞`, when final objects are zero objects, as in a pointed category.
-/

namespace InfinityFoundations.SpectraSanity

universe w u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet Limits

variable {C : SSet.{u}}

/-! ### The staircase -/

/-- The vertices of the staircase are the `(i, j)` with `|i - j| ≤ 1`. -/
theorem mem_staircase_vertex_iff (i j : ℕ) :
    (nerveEquiv.symm ⟨(i, j)⟩ : (nerve (ULift.{u} (ℕ × ℕ))) _⦋0⦌) ∈
        staircase.{u}.obj (op ⦋0⦌) ↔ i ≤ j + 1 ∧ j ≤ i + 1 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨min i j, fun _ ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hn 0
    change n ≤ i at h₁; change i ≤ n + 1 at h₂; change n ≤ j at h₃; change j ≤ n + 1 at h₄
    omega
  · change min i j ≤ i ∧ i ≤ min i j + 1 ∧ min i j ≤ j ∧ j ≤ min i j + 1
    omega

/-- The corner `(a, b)` of the `n`-th square is the vertex `(n + a, n + b)`. -/
theorem staircaseSquare_vertex (n : ℕ) (a b : Fin 2) :
    ((staircaseSquare.{u} n).app _ (unitSquareVertex a b)).1 =
      nerveEquiv.symm ⟨(n + a.val, n + b.val)⟩ :=
  ComposableArrows.ext₀ rfl

/-- The first corner of the `n`-th square is `(n, n)`. -/
theorem staircaseSquare_vertex_zero (n : ℕ) :
    (staircaseSquare.{u} n).app _ (unitSquareVertex 0 0) = staircaseVertex n :=
  Subtype.ext (staircaseSquare_vertex n 0 0)

/-- The last corner of the `n`-th square is `(n + 1, n + 1)`. -/
theorem staircaseSquare_vertex_one (n : ℕ) :
    (staircaseSquare.{u} n).app _ (unitSquareVertex 1 1) = staircaseVertex (n + 1) :=
  Subtype.ext (staircaseSquare_vertex n 1 1)

/-- Simplices of a nerve of a preorder with the same vertices are equal. -/
theorem nerve_preorder_ext {I : Type u} [Preorder I] {m : SimplexCategoryᵒᵖ}
    {σ τ : (nerve I).obj m} (h : ∀ i, σ.obj i = τ.obj i) : σ = τ :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- Each simplex of the staircase lies in one of the squares. -/
theorem exists_staircaseSquare_eq {m : SimplexCategoryᵒᵖ}
    (σ : (staircase.{u} : SSet.{u}).obj m) :
    ∃ (n : ℕ) (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m), (staircaseSquare n).app m x = σ := by
  obtain ⟨σ, n, hn⟩ := σ
  refine ⟨n, (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun i := ⟨(σ.obj i).down.1 - n, by have := hn i; omega⟩
      monotone' i j hij := ?_ }),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun i := ⟨(σ.obj i).down.2 - n, by have := hn i; omega⟩
      monotone' i j hij := ?_ })), Subtype.ext (nerve_preorder_ext fun i ↦ ?_)⟩
  · exact Nat.sub_le_sub_right (leOfHom (σ.map (homOfLE hij))).1 n
  · exact Nat.sub_le_sub_right (leOfHom (σ.map (homOfLE hij))).2 n
  · refine ULift.ext _ _ (Prod.ext ?_ ?_)
    · exact Nat.add_sub_cancel' (hn i).1
    · exact Nat.add_sub_cancel' (hn i).2.2.1

/-- The values at the `i`-th vertex of a simplex in a square. -/
theorem staircaseSquare_obj (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m) (i : Fin (m.unop.len + 1)) :
    (((staircaseSquare n).app m x).1.obj i).down =
      (n + (SSet.stdSimplex.asOrderHom x.1 i).val, n + (SSet.stdSimplex.asOrderHom x.2 i).val) :=
  rfl

/-- Compatible squares agree on the simplices where they meet. -/
theorem eq_of_staircaseSquare_eq (s : ℕ → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))
    (hs : ∀ n, (s n).app _ (unitSquareVertex 1 1) = (s (n + 1)).app _ (unitSquareVertex 0 0))
    {n n' : ℕ} (hle : n ≤ n') {m : SimplexCategoryᵒᵖ} {x y : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m}
    (h : (staircaseSquare n).app m x = (staircaseSquare n').app m y) :
    (s n).app m x = (s n').app m y := by
  have e : ∀ i, _ := fun i ↦
    (staircaseSquare_obj n x i).symm.trans
      ((congrArg (fun σ : (staircase.{u} : SSet.{u}).obj m ↦ (σ.1.obj i).down) h).trans
        (staircaseSquare_obj n' y i))
  simp only [Prod.mk.injEq] at e
  have e0 := e 0
  have b := (SSet.stdSimplex.asOrderHom x.1 0).2
  obtain rfl | rfl : n' = n ∨ n' = n + 1 := by omega
  · exact congrArg ((s n').app m) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext (Nat.add_left_cancel (e i).1))
      (SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext (Nat.add_left_cancel (e i).2)))
  · have hx : x = ((Δ[1] : SSet.{u}) ⊗ Δ[1]).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (unitSquareVertex 1 1) := by
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_)
        (SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_) <;>
      · have := e i
        have := (SSet.stdSimplex.asOrderHom x.1 i).2
        have := (SSet.stdSimplex.asOrderHom x.2 i).2
        first
          | exact show (SSet.stdSimplex.asOrderHom x.1 i).val = 1 by omega
          | exact show (SSet.stdSimplex.asOrderHom x.2 i).val = 1 by omega
    have hy : y = ((Δ[1] : SSet.{u}) ⊗ Δ[1]).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (unitSquareVertex 0 0) := by
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_)
        (SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_) <;>
      · have := e i
        have := (SSet.stdSimplex.asOrderHom x.1 i).2
        have := (SSet.stdSimplex.asOrderHom x.2 i).2
        first
          | exact show (SSet.stdSimplex.asOrderHom y.1 i).val = 0 by omega
          | exact show (SSet.stdSimplex.asOrderHom y.2 i).val = 0 by omega
    rw [hx, hy, NatTrans.naturality_apply, NatTrans.naturality_apply, hs]

/-- **A diagram on the staircase is a sequence of squares meeting at their ends.** -/
theorem existsUnique_glue (s : ℕ → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))
    (hs : ∀ n, (s n).app _ (unitSquareVertex 1 1) = (s (n + 1)).app _ (unitSquareVertex 0 0)) :
    ∃! F : (staircase.{u} : SSet.{u}) ⟶ C, ∀ n, staircaseSquare n ≫ F = s n := by
  choose N X hX using fun (m : SimplexCategoryᵒᵖ) (σ : (staircase.{u} : SSet.{u}).obj m) ↦
    exists_staircaseSquare_eq σ
  have key : ∀ (m : SimplexCategoryᵒᵖ) (σ : (staircase.{u} : SSet.{u}).obj m) (n : ℕ)
      (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m), (staircaseSquare n).app m x = σ →
        (s (N m σ)).app m (X m σ) = (s n).app m x := fun m σ n x h ↦ by
    rcases le_total (N m σ) n with hle | hle
    · exact eq_of_staircaseSquare_eq s hs hle ((hX m σ).trans h.symm)
    · exact (eq_of_staircaseSquare_eq s hs hle (h.trans (hX m σ).symm)).symm
  let F : (staircase.{u} : SSet.{u}) ⟶ C :=
    { app := fun m ↦ ↾fun σ ↦ (s (N m σ)).app m (X m σ)
      naturality := fun m m' φ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (key m' _ (N m σ) (((Δ[1] : SSet.{u}) ⊗ Δ[1]).map φ (X m σ))
          ((NatTrans.naturality_apply (staircaseSquare (N m σ)) φ (X m σ)).trans
            (congrArg ((staircase.{u} : SSet.{u}).map φ) (hX m σ)))).trans
          (NatTrans.naturality_apply (s (N m σ)) φ (X m σ)) }
  refine ⟨F, fun n ↦ ?_, fun G hG ↦ ?_⟩
  · ext m x
    exact key m _ n x rfl
  · ext m σ
    refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app m (X m σ)) (hG (N m σ)))
    exact congrArg (G.app m) (hX m σ).symm

/-! ### The objects of the limit -/

/-- An object of `spectra.objects C` is a diagram all whose squares are loop squares. -/
theorem diagramVertex_mem_iff (F : (staircase.{u} : SSet.{u}) ⟶ C) :
    diagramVertex F ∈ (spectra.objects C).obj (op ⦋0⦌) ↔
      ∀ n, diagramVertex (staircaseSquare n ≫ F) ∈ (loopDiagrams C).obj (op ⦋0⦌) := by
  have e : ∀ n, ((MonoidalClosed.pre (staircaseSquare.{u} n)).app C).app _ (diagramVertex F) =
      diagramVertex (staircaseSquare n ≫ F) := fun n ↦ pre_app_diagramVertex _ _
  constructor
  · intro h n
    have := h (𝟙 _) n
    rwa [op_id, Functor.map_id_apply, e] at this
  · intro h v n
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply, e]
    exact h n

/-- **The limit of the tower:** a sequence of loop squares, each starting where the previous one
ends, is the same as an object of `spectra.objects C`. -/
theorem existsUnique_spectrumObject (s : ℕ → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))
    (hl : ∀ n, diagramVertex (s n) ∈ (loopDiagrams C).obj (op ⦋0⦌))
    (hs : ∀ n, (s n).app _ (unitSquareVertex 1 1) = (s (n + 1)).app _ (unitSquareVertex 0 0)) :
    ∃! E : (spectra.objects C : SSet.{u}) _⦋0⦌, ∀ n, staircaseSquare n ≫ homOfVertex E.1 = s n := by
  obtain ⟨F, hF, huniq⟩ := existsUnique_glue s hs
  refine ⟨⟨diagramVertex F, (diagramVertex_mem_iff F).2 fun n ↦ (hF n).symm ▸ hl n⟩, fun n ↦ ?_,
    fun E hE ↦ Subtype.ext ?_⟩
  · rw [homOfVertex_diagramVertex_eq]
    exact hF n
  · rw [← diagramVertex_homOfVertex_eq E.1, huniq _ hE]

/-- The last term of a sequence is the first corner of its first square. -/
theorem omegaInfinity_app_eq (s : ℕ → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))
    (E : (spectra.objects C : SSet.{u}) _⦋0⦌)
    (hE : ∀ n, staircaseSquare n ≫ homOfVertex E.1 = s n) :
    (spectrumObjectsOmegaInfinity C).app _ E = (s 0).app _ (unitSquareVertex 0 0) := by
  refine (evalAt_app_eq_homOfVertex_app E.1 _).trans ?_
  rw [← staircaseSquare_vertex_zero, ← hE 0]
  rfl

/-! ### The grid -/

/-- The staircase in the grid `ℤ × ℤ`. -/
def staircaseToGrid : (staircase.{u} : SSet.{u}) ⟶ nerve (ULift.{u} (ℤ × ℤ)) :=
  staircase.ι ≫ nerveMap (Monotone.functor
    (f := fun p : ULift.{u} (ℕ × ℕ) ↦ ULift.up.{u} ((p.down.1 : ℤ), (p.down.2 : ℤ)))
    fun _ _ h ↦ ⟨Int.ofNat_le.2 h.1, Int.ofNat_le.2 h.2⟩)

/-- **The two models of spectrum objects:** when final objects are zero objects, an object of
`SSet.stabilization C` restricts along the staircase to an object of `spectra.objects C`, and the
two values at `(0, 0)` agree. -/
theorem stabilization_restrict (hz : ∀ y, IsHomTerminal C y → IsZeroVertex C y)
    (E : (stabilization C : SSet.{u}) _⦋0⦌) :
    ∃ h : diagramVertex (staircaseToGrid ≫ homOfVertex E.1) ∈
        (spectra.objects C).obj (op ⦋0⦌),
      (spectrumObjectsOmegaInfinity C).app _ ⟨_, h⟩ = (stabilizationOmegaInfty C).app _ E := by
  obtain ⟨hoff, hsq⟩ := (vertex_mem_fullSubcomplex_iff_pred _ E.1).1 E.2
  refine ⟨(diagramVertex_mem_iff _).2 fun n ↦ ?_, ?_⟩
  · have hv : ∀ a b : Fin 2, ((staircaseSquare.{u} n ≫ staircaseToGrid).app _
        (unitSquareVertex a b)) = nerveEquiv.symm ⟨((n : ℤ) + a.val, (n : ℤ) + b.val)⟩ :=
      fun a b ↦ nerve_preorder_ext fun i ↦ by
        fin_cases i
        exact ULift.ext _ _ (Prod.ext (Nat.cast_add n a.val) (Nat.cast_add n b.val))
    obtain ⟨_, _, _, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hP⟩ := hsq n
    rw [SuspensionSquareSanity.mem_loopDiagrams_vertex_iff, IsExactTriangle, squareCorner,
      squareCorner, homOfVertex_diagramVertex_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change IsZeroVertex C ((homOfVertex E.1).app _
        ((staircaseSquare n ≫ staircaseToGrid).app _ (unitSquareVertex 0 1)))
      rw [hv]
      exact hz _ (hoff _ _ (by simp))
    · refine (NerveSquare.isPullbackSquare_congr (h₁.trans ?_) (h₂.trans ?_)).1 hP <;>
      · refine congrArg ((homOfVertex E.1).app _) (nerve_preorder_ext fun i ↦ ?_)
        fin_cases i <;> exact ULift.ext _ _ (Prod.ext rfl rfl)
    · change IsZeroVertex C ((homOfVertex E.1).app _
        ((staircaseSquare n ≫ staircaseToGrid).app _ (unitSquareVertex 1 0)))
      rw [hv]
      exact hz _ (hoff _ _ (by simp))
  · exact (evalAt_app_diagramVertex (staircaseToGrid ≫ homOfVertex E.1) (staircaseVertex 0)).trans
      ((congrArg ((homOfVertex E.1).app _) (nerve_preorder_ext fun i ↦ by
        fin_cases i
        rfl)).trans (evalAt_app_eq_homOfVertex_app E.1 _).symm)

/-! ### Stable ∞-categories -/

/-- In a stable ∞-category with suspension functor every object is the last term of a spectrum
object, the sequence of its suspensions. -/
theorem exists_spectrumObject_of_stable (hC : IsStableCategory C) {S L : C ⟶ C}
    (h : AreShiftFunctors C S L) (c : C _⦋0⦌) :
    ∃ E : (spectra.objects C : SSet.{u}) _⦋0⦌, (spectrumObjectsOmegaInfinity C).app _ E = c ∧
      (homOfVertex E.1).app _ (staircaseVertex 1) = S.app _ c := by
  choose F hF h₁ h₀ using fun d ↦ SuspensionSquareSanity.exists_loopSquare_suspension hC h d
  let c' : ℕ → C _⦋0⦌ := fun n ↦ (fun d ↦ S.app _ d)^[n] c
  obtain ⟨E, hE, -⟩ := existsUnique_spectrumObject (fun n ↦ homOfVertex (F (c' n)))
    (fun n ↦ by rw [diagramVertex_homOfVertex_eq]; exact hF _) fun n ↦ by
      refine (h₁ (c' n)).trans (Eq.trans ?_ (h₀ (c' (n + 1))).symm)
      exact (Function.iterate_succ_apply' (fun d ↦ S.app _ d) n c).symm
  refine ⟨E, (omegaInfinity_app_eq _ E hE).trans (h₀ c), ?_⟩
  rw [← staircaseSquare_vertex_one 0]
  exact (congrArg (fun φ ↦ φ.app _ (unitSquareVertex 1 1)) (hE 0)).trans (h₁ c)

/-! ### Nerves -/

/-- In the nerve of a category every term of a spectrum object is a zero object. -/
theorem isZero_of_nerve {D : Type u} [SmallCategory D]
    (E : (spectra.objects (nerve D) : SSet.{u}) _⦋0⦌) (n : ℕ) (y : D)
    (hy : (homOfVertex E.1).app _ (staircaseVertex n) = nerveEquiv.symm y) : IsZero y := by
  have hE : ∀ m, diagramVertex (staircaseSquare m ≫ homOfVertex E.1) ∈
      (loopDiagrams (nerve D)).obj (op ⦋0⦌) :=
    (diagramVertex_mem_iff _).1 (by rw [diagramVertex_homOfVertex_eq]; exact E.2)
  refine SuspensionSquareSanity.isZero_of_mem_loopDiagrams (hE n)
    (x := nerveEquiv (squareCorner _ (diagramVertex (staircaseSquare n ≫ homOfVertex E.1)) 1 1))
    (Equiv.symm_apply_apply _ _).symm ?_
  rw [squareCorner, homOfVertex_diagramVertex_eq, ← hy, ← staircaseSquare_vertex_zero]
  rfl

/-- The squares `ℤ ⟶ 0, 0 ⟶ 0`, then constant ones, are suspension squares only; no spectrum
object restricts to them. -/
theorem not_exists_toZero :
    ¬ ∃ E : (spectra.objects (nerve NerveSquare.AbCat) : SSet) _⦋0⦌,
      (spectrumObjectsOmegaInfinity _).app _ E = nerveEquiv.symm NerveSquare.intObj := by
  rintro ⟨E, hE⟩
  exact NerveCofiberAb.not_isZero_Z1 (isZero_of_nerve E 0 _
    ((evalAt_app_eq_homOfVertex_app E.1 _).symm.trans hE))

/-- A loop square of zeros followed by a square ending at `ℤ` is no spectrum object: every square
must be a loop square. -/
theorem not_exists_fromZero :
    ¬ ∃ E : (spectra.objects (nerve NerveSquare.AbCat) : SSet) _⦋0⦌,
      (homOfVertex E.1).app _ (staircaseVertex 2) = nerveEquiv.symm NerveSquare.intObj :=
  fun ⟨E, hE⟩ ↦ NerveCofiberAb.not_isZero_Z1 (isZero_of_nerve E 2 _ hE)

/-! ### Spectra -/

/-- The squares constant at a zero object of a quasicategory are loop squares. -/
theorem const_mem_loopDiagrams [Quasicategory C] {z : C _⦋0⦌} (hz : IsZeroVertex C z) :
    diagramVertex (SSet.const z : Δ[1] ⊗ Δ[1] ⟶ C) ∈ (loopDiagrams C).obj (op ⦋0⦌) := by
  have hv : ∀ v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌,
      IsZeroVertex C ((SSet.const z : Δ[1] ⊗ Δ[1] ⟶ C).app _ v) := fun v ↦ by
    rw [SSet.const_app_vertex]
    exact hz
  rw [SuspensionSquareSanity.mem_loopDiagrams_vertex_iff, IsExactTriangle, squareCorner,
    squareCorner, homOfVertex_diagramVertex_eq]
  exact ⟨⟨hv _, InfinityCat.isPullbackSquare_map_of_isHomTerminal _ fun i j ↦ (hv _).2⟩, hv _⟩

/-- The zero spectrum: `Sp` has an object, whose value under `Ω^∞` is the point. -/
theorem exists_zero_spectrum :
    ∃ E : spectra.{w} _⦋0⦌,
      omegaInfinity.app _ E = (kanComplexNerve.point.{w} : infinityCategoryOfSpaces.{w} _⦋0⦌) := by
  have ht : IsHomTerminal infinityCategoryOfSpaces.{w} kanComplexNerve.point.{w} := isHomTerminal_pt
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory
      (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  let z := InfinityCat.constPointedObject ht
  obtain ⟨E, hE, -⟩ := existsUnique_spectrumObject (fun _ ↦ SSet.const z)
    (fun _ ↦ const_mem_loopDiagrams (InfinityCat.isZeroVertex_constPointedObject ht))
    fun _ ↦ (SSet.const_app_vertex _ _).trans (SSet.const_app_vertex _ _).symm
  refine ⟨E, ?_⟩
  refine (congrArg ((pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _)
    ((omegaInfinity_app_eq _ E hE).trans (SSet.const_app_vertex z _))).trans ?_
  exact (evalAt_app_diagramVertex
    (SSet.const kanComplexNerve.point.{w} : Δ[1] ⟶ infinityCategoryOfSpaces.{w})
    (SSet.stdSimplex.obj₀Equiv.symm 1)).trans (SSet.const_app_vertex _ _)

open InfinityCat.EilenbergMacLaneSquares in
/-- **A nonzero spectrum:** the Eilenberg–MacLane spectrum of a group with two elements, each of
whose squares is the loop square of `K(A, n + 1)`, has a value under `Ω^∞` that is not
contractible, and is no zero object of `Sp`. -/
theorem exists_nonzero_spectrum :
    ∃ E : spectra.{w} _⦋0⦌,
      omegaInfinity.app _ E = CoherentNerve.vertexOf (stage (ULift.{w} (ZMod 2)) 0) ∧
        ¬ IsHomTerminal infinityCategoryOfSpaces.{w} (omegaInfinity.app _ E) ∧
        ¬ IsZeroVertex spectra.{w} E := by
  let A := ULift.{w} (ZMod 2)
  let P : SSet.{w + 1} := pointedObjectCategory infinityCategoryOfSpaces.{w}
  let π : P ⟶ infinityCategoryOfSpaces.{w} := pointedObjectCategory.forget _
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have ht : IsHomTerminal infinityCategoryOfSpaces.{w} kanComplexNerve.point.{w} := isHomTerminal_pt
  obtain ⟨e⟩ := nonempty_edge_point_stage.{w} A 0
  let x₀ : P _⦋0⦌ := ⟨diagramVertex (yonedaEquiv.symm e.edge),
    (InfinityCat.mem_pointedObjectCategory_iff _).2 ((congrArg (IsHomTerminal _)
      ((congrArg (fun φ : Δ[1] ⟶ infinityCategoryOfSpaces.{w} ↦
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (homOfVertex_diagramVertex_eq _)).trans
          ((yonedaEquiv_symm_app_vertex_zero _).trans e.src_eq))).mpr ht)⟩
  have hx₀ : π.app _ x₀ = CoherentNerve.vertexOf (stage A 0) :=
    (evalAt_app_diagramVertex _ _).trans ((yonedaEquiv_symm_app_vertex_one _).trans e.tgt_eq)
  have step : ∀ n (x : {x : P _⦋0⦌ // π.app _ x = CoherentNerve.vertexOf (stage A n)}),
      ∃ s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ P,
        diagramVertex s ∈ (loopDiagrams P).obj (op ⦋0⦌) ∧ s.app _ (unitSquareVertex 0 0) = x.1 ∧
          π.app _ (s.app _ (unitSquareVertex 1 1)) = CoherentNerve.vertexOf (stage A (n + 1)) := by
    intro n x
    obtain ⟨s, hs, h₁₀, h₀₁, h₀₀, h₁₁⟩ := exists_loopSquare A n
    obtain ⟨s', hs', hz₁₀, hz₀₁, h', h''⟩ := InfinityCat.exists_pointedSquare_of_isPullbackSquare
      s hs h₁₀ h₀₁ x.1 (x.2.trans h₀₀.symm)
    refine ⟨s', ?_, h', h''.trans h₁₁⟩
    rw [SuspensionSquareSanity.mem_loopDiagrams_vertex_iff, IsExactTriangle, squareCorner,
      squareCorner, homOfVertex_diagramVertex_eq]
    exact ⟨⟨hz₀₁, hs'⟩, hz₁₀⟩
  choose sq hl h₀ h₁ using step
  let x : (n : ℕ) → {x : P _⦋0⦌ // π.app _ x = CoherentNerve.vertexOf (stage A n)} :=
    Nat.rec ⟨x₀, hx₀⟩ fun n x ↦ ⟨_, h₁ n x⟩
  obtain ⟨E, hE, -⟩ := existsUnique_spectrumObject (fun n ↦ sq n (x n)) (fun n ↦ hl n (x n))
    fun n ↦ (h₀ (n + 1) (x (n + 1))).symm
  have hΩ : omegaInfinity.app _ E = CoherentNerve.vertexOf (stage A 0) :=
    (congrArg (π.app _) ((omegaInfinity_app_eq _ E hE).trans (h₀ 0 (x 0)))).trans hx₀
  have hne : ¬ IsHomTerminal infinityCategoryOfSpaces.{w} (omegaInfinity.app _ E) := fun h ↦
    not_isHomTerminal_stage_zero.{w} ((congrArg (IsHomTerminal _) hΩ).mp h)
  refine ⟨E, hΩ, hne, fun hEz ↦ hne ?_⟩
  obtain ⟨Z, hZ, hΩZ⟩ := exists_isZeroVertex_spectra.{w}
  have : Quasicategory spectra.{w} := quasicategory_spectra
  have hfE := (InfinityCat.isStronglyFinal_iff_isHomTerminal (Y := spectra.{w}) E).2 hEz.2
  have hfZ := (InfinityCat.isStronglyFinal_iff_isHomTerminal Z).2 hZ.2
  obtain ⟨d⟩ := hfZ.nonempty_edge E
  exact (InfinityCat.isStronglyFinal_iff_isHomTerminal _).1
    (((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2
      ((congrArg (IsHomTerminal _) hΩZ).mpr ht)).of_edge_to (e := d.map omegaInfinity.{w})
        ((hfE.isInvertibleEdge hfZ d).map omegaInfinity))

/-- Two edges into a final vertex have one class in the homotopy category. -/
theorem homMk_eq_of_final [Quasicategory C] {x o : C _⦋0⦌} (ho : InfinityCat.IsStronglyFinal o)
    (f g : Edge x o) :
    Truncated.HomotopyCategory.homMk f.toTruncated =
      Truncated.HomotopyCategory.homMk g.toTruncated := by
  obtain ⟨τ⟩ := ho.nonempty_compStruct f (Edge.id o) g
  have h := Truncated.HomotopyCategory.homMk_comp_homMk τ.toTruncated
  rw [Edge.toTruncated_id] at h
  erw [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at h
  exact h

open InfinityCat.SpacesPoint in
/-- Two points, pointed at one of them, make no constant spectrum: they are no zero object of the
pointed spaces, having two homotopy classes of points. -/
theorem exists_const_not_mem_spectrumObjects :
    ∃ x : (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) _⦋0⦌,
      (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _ x = twoPoints.{w} ∧
        diagramVertex (SSet.const x : (staircase.{w + 1} : SSet.{w + 1}) ⟶ _) ∉
          (spectra.objects (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1})).obj
            (op ⦋0⦌) := by
  have ht : IsHomTerminal infinityCategoryOfSpaces.{w} kanComplexNerve.point.{w} := isHomTerminal_pt
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory
      (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  obtain ⟨e₀, e₁, he⟩ := exists_edges_ne.{w}
  have hmem : diagramVertex (yonedaEquiv.symm e₀.edge) ∈
      (pointedObjectCategory infinityCategoryOfSpaces.{w}).obj (op ⦋0⦌) :=
    (InfinityCat.mem_pointedObjectCategory_iff _).2 ((congrArg (IsHomTerminal _)
      ((congrArg (fun φ : Δ[1] ⟶ infinityCategoryOfSpaces.{w} ↦
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (homOfVertex_diagramVertex_eq _)).trans
          ((yonedaEquiv_symm_app_vertex_zero _).trans e₀.src_eq))).mpr ht)
  let x : (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) _⦋0⦌ := ⟨_, hmem⟩
  let z := InfinityCat.constPointedObject ht
  have hx : (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _ x = twoPoints := by
    change (evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
      (diagramVertex (yonedaEquiv.symm e₀.edge)) = _
    exact (evalAt_app_diagramVertex _ _).trans
      ((yonedaEquiv_symm_app_vertex_one _).trans e₀.tgt_eq)
  have hz : (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _ z =
      kanComplexNerve.point := by
    change (evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
      (diagramVertex (SSet.const kanComplexNerve.point : Δ[1] ⟶ infinityCategoryOfSpaces.{w})) = _
    exact (evalAt_app_diagramVertex _ _).trans (SSet.const_app_vertex _ _)
  refine ⟨x, hx, fun h ↦ he.false (Classical.choice ?_)⟩
  have h0 := (diagramVertex_mem_iff _).1 h 0
  rw [SuspensionSquareSanity.mem_loopDiagrams_vertex_iff, squareCorner,
    homOfVertex_diagramVertex_eq, SSet.comp_const, SSet.const_app_vertex] at h0
  have hfx := (InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 h0.2.2
  have hfz := (InfinityCat.isStronglyFinal_iff_isHomTerminal _).2
    (InfinityCat.isZeroVertex_constPointedObject ht).2
  obtain ⟨f⟩ := hfz.nonempty_edge x
  obtain ⟨g⟩ := hfx.nonempty_edge z
  let f' : hoObj x ⟶ hoObj z := Truncated.HomotopyCategory.homMk f.toTruncated
  let g' : hoObj z ⟶ hoObj x := Truncated.HomotopyCategory.homMk g.toTruncated
  let i : hoObj x ≅ hoObj z :=
    { hom := f'
      inv := g'
      hom_inv_id := by
        obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq (f' ≫ g')
        exact hc.symm.trans ((homMk_eq_of_final hfx c (Edge.id x)).trans
          (Truncated.HomotopyCategory.homMk_id _))
      inv_hom_id := by
        obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq (g' ≫ f')
        exact hc.symm.trans ((homMk_eq_of_final hfz c (Edge.id z)).trans
          (Truncated.HomotopyCategory.homMk_id _)) }
  let j : hoObj twoPoints.{w} ≅ hoObj kanComplexNerve.point.{w} :=
    eqToIso (congrArg hoObj hx.symm) ≪≫
      (hoFunctor.map (pointedObjectCategory.forget infinityCategoryOfSpaces.{w})).toFunctor.mapIso i ≪≫
        eqToIso (congrArg hoObj hz)
  refine (InfinityCat.TwoCells.nonempty_compStruct_iff e₀ (Edge.id _) e₁).2
    ((congrArg (Truncated.HomotopyCategory.homMk e₀.toTruncated ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans ?_))
  refine (cancel_mono j.hom).1 ?_
  obtain ⟨c₀, hc₀⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk e₀.toTruncated ≫ j.hom)
  obtain ⟨c₁, hc₁⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk e₁.toTruncated ≫ j.hom)
  exact hc₀.symm.trans ((homMk_eq_of_final
    ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 ht) c₀ c₁).trans hc₁)

/-! ### The last term -/

/-- The last term is the value at `(0, 0)`: in the nerve of two uniquely isomorphic objects some
spectrum object is `false` there and `true` at `(1, 1)`. -/
theorem exists_omegaInfinity_ne :
    ∃ E : (spectra.objects (nerve (Codiscrete Bool)) : SSet) _⦋0⦌,
      (spectrumObjectsOmegaInfinity _).app _ E = nerveEquiv.symm (⟨false⟩ : Codiscrete Bool) ∧
        (homOfVertex E.1).app _ (staircaseVertex 1) = nerveEquiv.symm (⟨true⟩ : Codiscrete Bool) := by
  have hz : ∀ x : Codiscrete Bool, IsZero x := fun x ↦
    ⟨fun _ ↦ ⟨⟨⟨⟨⟩⟩, fun _ ↦ rfl⟩⟩, fun _ ↦ ⟨⟨⟨⟨⟩⟩, fun _ ↦ rfl⟩⟩⟩
  have hi : ∀ {x y : Codiscrete Bool} (f : x ⟶ y), IsIso f := fun f ↦ ⟨⟨⟨⟩, rfl, rfl⟩⟩
  let q : ℕ → ((Δ[1] : SSet) ⊗ Δ[1] ⟶ nerve (Codiscrete Bool)) := fun n ↦ if n = 0 then
    NerveSquare.squareMap (X := ⟨false⟩) (U := ⟨true⟩) (V := ⟨true⟩) (Y := ⟨true⟩) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ rfl
    else NerveSquare.squareMap (X := ⟨true⟩) (U := ⟨true⟩) (V := ⟨true⟩) (Y := ⟨true⟩) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ rfl
  have hq₁ : ∀ n, (q n).app _ (unitSquareVertex 1 1) = nerveEquiv.symm (⟨true⟩ : Codiscrete Bool) :=
    fun n ↦ by cases n <;> exact (NerveSquare.squareMap_app_unitSquareVertex _).2.2.2
  obtain ⟨E, hE, -⟩ := existsUnique_spectrumObject q (fun n ↦ by
    cases n <;>
    · refine (SuspensionSquareSanity.square_mem_loopDiagrams_iff _).2 ⟨hz _, hz _, ?_⟩
      exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (hi _) (hi _) ⟨rfl⟩) fun n ↦
      (hq₁ n).trans (NerveSquare.squareMap_app_unitSquareVertex _).1.symm
  refine ⟨E, (omegaInfinity_app_eq q E hE).trans
    (NerveSquare.squareMap_app_unitSquareVertex _).1, ?_⟩
  rw [← staircaseSquare_vertex_one 0]
  exact (congrArg (fun φ ↦ φ.app _ (unitSquareVertex 1 1)) (hE 0)).trans (hq₁ 0)

/-! ### Exact triangles are not enough -/

open NerveSquare in
/-- `ℤ = ℤ` over `0 = 0`, followed by constant squares: all the squares are exact triangles, but
this is no spectrum object, as `ℤ` stands at `(1, 0)`. -/
theorem exactTriangles_not_mem :
    (∀ n, IsExactTriangle (nerve AbCat) (diagramVertex (staircaseSquare n ≫
        staircase.{1}.ι ≫ StaircaseSquares.collapse 0 ≫ squareMap _ _ _ _ id_top_comm))) ∧
      diagramVertex (staircase.{1}.ι ≫ StaircaseSquares.collapse 0 ≫
        squareMap _ _ _ _ id_top_comm) ∉ (spectra.objects (nerve AbCat)).obj (op ⦋0⦌) := by
  have hs : ∀ n, StaircaseSquares.IsSquareAt n (staircaseSquare.{1} n ≫ staircase.{1}.ι) :=
    fun _ _ _ _ ↦ rfl
  refine ⟨fun n ↦ ?_, fun h ↦ ?_⟩
  · rw [← Category.assoc, ← Category.assoc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [StaircaseSquares.comp_collapse_self (hs 0), Category.id_comp]
      exact SuspensionSquareSanity.id_top_triangle.1.2
    · rw [StaircaseSquares.comp_collapse_of_lt (hs n) hn, IsExactTriangle, squareCorner,
        homOfVertex_diagramVertex_eq]
      have hv : ∀ v, IsZeroVertex (nerve AbCat) ((SSet.const (unitSquareVertex 1 1) ≫
          squareMap _ _ _ _ id_top_comm : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ nerve AbCat).app _ v) :=
        fun v ↦ by
          rw [SSet.const_comp, SSet.const_app_vertex, (squareMap_app_unitSquareVertex _).2.2.2,
            isZeroVertex_nerve_iff_isZero]
          exact isZero_zeroObj
      exact ⟨hv _, InfinityCat.isPullbackSquare_map_of_isHomTerminal _ fun i j ↦ (hv _).2⟩
  · have h' := (diagramVertex_mem_iff _).1 h 0
    rw [← Category.assoc, ← Category.assoc, StaircaseSquares.comp_collapse_self (hs 0),
      Category.id_comp] at h'
    exact SuspensionSquareSanity.id_top_triangle.2.2 h'

/-- `Sp` is pointed, and its zero object lies over the point. -/
theorem exists_zero_object :
    ∃ E : spectra.{w} _⦋0⦌, IsZeroVertex spectra.{w} E ∧
      omegaInfinity.app _ E = (kanComplexNerve.point.{w} : infinityCategoryOfSpaces.{w} _⦋0⦌) :=
  exists_isZeroVertex_spectra

/-- `Sp` is a quasicategory. -/
theorem quasicategory : Quasicategory spectra.{w} :=
  quasicategory_spectra

/-- Every value of `Ω^∞` is a pointed space. -/
theorem nonempty_point (E : spectra.{w} _⦋0⦌) :
    Nonempty (Edge (kanComplexNerve.point.{w} : infinityCategoryOfSpaces.{w} _⦋0⦌)
      (omegaInfinity.app _ E)) :=
  nonempty_edge_point_omegaInfinity E

/-- A spectrum on the grid `ℤ × ℤ`, of `SSet.infinityCategoryOfSpectra`, restricts to an object of
`Sp` with the same underlying space. -/
theorem exists_of_infinityCategoryOfSpectra (E : infinityCategoryOfSpectra.{w} _⦋0⦌) :
    ∃ X : spectra.{w} _⦋0⦌, omegaInfinity.app _ X =
      (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _
        ((stabilizationOmegaInfty infinityCategoryOfPointedSpaces.{w}).app _ E) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory infinityCategoryOfPointedSpaces.{w} := fullSubcomplex_isQuasicategory _
  obtain ⟨h, e⟩ := stabilization_restrict (fun y hy ↦ InfinityCat.isZeroVertex_of_isStronglyFinal
    ⟨_, InfinityCat.isZeroVertex_constPointedObject (C := infinityCategoryOfSpaces.{w})
      isHomTerminal_pt⟩ ((InfinityCat.isStronglyFinal_iff_isHomTerminal y).2 hy)) E
  exact ⟨⟨_, h⟩, congrArg ((pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _) e⟩

/-- `Ω^∞` of a spectrum whose term `0` is the trivially pointed terminal space `t` is `t`,
whatever the values off the diagonal and the later terms are. -/
theorem omegaInfinity_of_term_zero {t : infinityCategoryOfSpaces.{w} _⦋0⦌}
    (ht : IsHomTerminal infinityCategoryOfSpaces.{w} t) (X : spectra.{w} _⦋0⦌)
    (hX : (homOfVertex X.1).app _ (staircaseVertex 0) = InfinityCat.constPointedObject ht) :
    omegaInfinity.app _ X = t := by
  change (pointedObjectCategory.forget _).app _ ((evalAt _ _).app _ X.1) = _
  rw [evalAt_app_eq_homOfVertex_app, hX]
  change (evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
    (diagramVertex (SSet.const t : Δ[1] ⟶ infinityCategoryOfSpaces.{w})) = t
  rw [evalAt_app_diagramVertex, SSet.const_app_vertex]

end

end InfinityFoundations.SpectraSanity
