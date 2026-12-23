import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Object
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderCartesian
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.SegalLevels

/-!
# Cartesian targets from their unit squares

In a bisimplicial space with the Segal condition in both directions a rectangle is cut into unit
squares, so it is determined by its first column and its last row as soon as each unit square is.
In a simplicial family of targets whose cells are Segal in the index of the family, the unit
squares are cartesian at every index as soon as they are at the indices zero and one, and at the
index zero they are when that member is essentially constant.

## Main results

* `FusionFieldTheory.CosliceTwo.isCartesian_of_unitSquare`
* `FusionFieldTheory.CosliceTwo.isCartesian_of_isSegalSpace_cells`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index IsTarget vertexIndex uncurry_map_vertexIndex)
open FusionFieldTheory.Codiagonal (IsCartesian pairIndex pairHom pairHom_comp pairHom_id
  vertexHom colVertices rowVertices pointColVertices pointRowVertices)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The rectangles with a given second entry. -/
def withSecond (b : SimplexCategory) : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj a := pairIndex a b
  map f := pairHom f (𝟙 b)
  map_id a := pairHom_id a b
  map_comp f g := ((pairHom_comp f (𝟙 b) g (𝟙 b)).trans (by rw [Category.id_comp])).symm

/-- The rectangles with a given first entry. -/
def withFirst (a : SimplexCategory) : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj b := pairIndex a b
  map g := pairHom (𝟙 a) g
  map_id b := pairHom_id a b
  map_comp f g := ((pairHom_comp (𝟙 a) f (𝟙 a) g).trans (by rw [Category.id_comp])).symm

/-- The first vertex. -/
abbrev first (a : SimplexCategory) : ⦋0⦌ ⟶ a :=
  SimplexCategory.const ⦋0⦌ a 0

/-- The last vertex. -/
abbrev final (a : SimplexCategory) : ⦋0⦌ ⟶ a :=
  SimplexCategory.const ⦋0⦌ a (Fin.last _)

/-- The squares whose members determine the rectangle `(a, b)` by its first column and its last
row. -/
def IsCornerPullback (X : NUpleSimplicialSpace.{0} 2) (a b : SimplexCategory) : Prop :=
  IsHomotopyPullback (X.map (pairHom (first a) (𝟙 b)).op) (X.map (pairHom (𝟙 a) (final b)).op)
    (X.map (pairHom (𝟙 ⦋0⦌) (final b)).op) (X.map (pairHom (first a) (𝟙 ⦋0⦌)).op)

variable {X : NUpleSimplicialSpace.{0} 2}

/-- Two composites of restrictions agree when their maps of indices do. -/
theorem map_pairHom_comm {a b a₁ b₁ a₂ b₂ c d : SimplexCategory} {f₁ : a₁ ⟶ a} {g₁ : b₁ ⟶ b}
    {f₁' : c ⟶ a₁} {g₁' : d ⟶ b₁} {f₂ : a₂ ⟶ a} {g₂ : b₂ ⟶ b} {f₂' : c ⟶ a₂} {g₂' : d ⟶ b₂}
    (hf : f₁' ≫ f₁ = f₂' ≫ f₂) (hg : g₁' ≫ g₁ = g₂' ≫ g₂) :
    X.map (pairHom f₁ g₁).op ≫ X.map (pairHom f₁' g₁').op =
      X.map (pairHom f₂ g₂).op ≫ X.map (pairHom f₂' g₂').op := by
  simp only [← Functor.map_comp, ← op_comp, pairHom_comp, hf, hg]

/-- The lines along the first direction. -/
theorem isSegalSpace_withSecond (hX : IsNUpleSegal X) (b : SimplexCategory) :
    IsSegalSpace ((withSecond b).op ⋙ X) :=
  IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op (NatIso.ofComponents
    (fun a ↦ Pi.isoMk fun
      | 0 => Iso.refl a
      | 1 => Iso.refl b)
    fun {a a'} f ↦ by funext i; fin_cases i <;> rfl :
      withSecond b ≅ sliceFunctor (0 : Fin 2) (pairIndex ⦋0⦌ b))) X) (hX 0 (pairIndex ⦋0⦌ b))

/-- The lines along the second direction. -/
theorem isSegalSpace_withFirst (hX : IsNUpleSegal X) (a : SimplexCategory) :
    IsSegalSpace ((withFirst a).op ⋙ X) :=
  IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op (NatIso.ofComponents
    (fun b ↦ Pi.isoMk fun
      | 0 => Iso.refl a
      | 1 => Iso.refl b)
    fun {b b'} f ↦ by funext i; fin_cases i <;> rfl :
      withFirst a ≅ sliceFunctor (1 : Fin 2) (pairIndex a ⦋0⦌))) X) (hX 1 (pairIndex a ⦋0⦌))

/-- A rectangle with one more column, from the one before and the unit column. -/
theorem isCornerPullback_succ_left (hX : IsNUpleSegal X)
    (hK : ∀ q, SSet.KanComplex (X.obj q)) (a b : ℕ) (h1 : IsCornerPullback X ⦋1⦌ ⦋b⦌)
    (ha : IsCornerPullback X ⦋a⦌ ⦋b⦌) : IsCornerPullback X ⦋a + 1⦌ ⦋b⦌ := by
  have := hK (op (pairIndex ⦋0⦌ ⦋b⦌)); have := hK (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := hK (op (pairIndex ⦋1⦌ ⦋b⦌)); have := hK (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := hK (op (pairIndex ⦋a⦌ ⦋b⦌)); have := hK (op (pairIndex ⦋a⦌ ⦋0⦌))
  have := hK (op (pairIndex ⦋a + 1⦌ ⦋0⦌))
  let front : (⦋a⦌ : SimplexCategory) ⟶ ⦋a + 1⦌ := SimplexCategory.subinterval 0 a (by omega)
  let back : (⦋1⦌ : SimplexCategory) ⟶ ⦋a + 1⦌ := SimplexCategory.subinterval a 1 le_rfl
  have hb : IsHomotopyPullback (X.map (pairHom front (𝟙 ⦋b⦌)).op)
      (X.map (pairHom back (𝟙 ⦋b⦌)).op) (X.map (pairHom (final ⦋a⦌) (𝟙 ⦋b⦌)).op)
      (X.map (pairHom (first ⦋1⦌) (𝟙 ⦋b⦌)).op) :=
    (isSegalSpace_withSecond hX ⦋b⦌).2 a 1
  have h0 : IsHomotopyPullback (X.map (pairHom front (𝟙 ⦋0⦌)).op)
      (X.map (pairHom back (𝟙 ⦋0⦌)).op) (X.map (pairHom (final ⦋a⦌) (𝟙 ⦋0⦌)).op)
      (X.map (pairHom (first ⦋1⦌) (𝟙 ⦋0⦌)).op) :=
    (isSegalSpace_withSecond hX ⦋0⦌).2 a 1
  have e₁ := (IsHomotopyPullback.paste_iff h1 hb.w).2 hb
  have e₂ : X.map (pairHom back (𝟙 ⦋b⦌)).op ≫ X.map (pairHom (𝟙 ⦋1⦌) (final ⦋b⦌)).op =
      X.map (pairHom (𝟙 ⦋a + 1⦌) (final ⦋b⦌)).op ≫ X.map (pairHom back (𝟙 ⦋0⦌)).op :=
    map_pairHom_comm (by simp) (by simp)
  have e₃ : X.map (pairHom (final ⦋a⦌) (𝟙 ⦋b⦌)).op ≫ X.map (pairHom (𝟙 ⦋0⦌) (final ⦋b⦌)).op =
      X.map (pairHom (𝟙 ⦋a⦌) (final ⦋b⦌)).op ≫ X.map (pairHom (final ⦋a⦌) (𝟙 ⦋0⦌)).op :=
    map_pairHom_comm (by simp) (by simp)
  rw [e₂, e₃] at e₁
  have e₄ := (IsHomotopyPullback.paste_iff h0
    (map_pairHom_comm (by simp) (by simp))).1 e₁
  have e₅ := (IsHomotopyPullback.paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 ha)
    (map_pairHom_comm (by simp) (by simp))).2 ((isHomotopyPullback_flip_iff _ _ _ _).1 e₄)
  simp only [← Functor.map_comp, ← op_comp, pairHom_comp, Category.id_comp] at e₅
  have ev : first ⦋a⦌ ≫ front = first ⦋a + 1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.ext rfl))
  rw [ev] at e₅
  exact (isHomotopyPullback_flip_iff _ _ _ _).1 e₅

/-- A column of one more step, from the one before and the unit square. -/
theorem isCornerPullback_succ_right (hX : IsNUpleSegal X)
    (hK : ∀ q, SSet.KanComplex (X.obj q)) (b : ℕ) (h1 : IsCornerPullback X ⦋1⦌ ⦋1⦌)
    (hb : IsCornerPullback X ⦋1⦌ ⦋b⦌) : IsCornerPullback X ⦋1⦌ ⦋b + 1⦌ := by
  have := hK (op (pairIndex ⦋0⦌ ⦋b⦌)); have := hK (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := hK (op (pairIndex ⦋1⦌ ⦋b⦌)); have := hK (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := hK (op (pairIndex ⦋0⦌ ⦋1⦌)); have := hK (op (pairIndex ⦋1⦌ ⦋1⦌))
  have := hK (op (pairIndex ⦋0⦌ ⦋b + 1⦌))
  let front : (⦋b⦌ : SimplexCategory) ⟶ ⦋b + 1⦌ := SimplexCategory.subinterval 0 b (by omega)
  let back : (⦋1⦌ : SimplexCategory) ⟶ ⦋b + 1⦌ := SimplexCategory.subinterval b 1 le_rfl
  have hs1 : IsHomotopyPullback (X.map (pairHom (𝟙 ⦋1⦌) front).op)
      (X.map (pairHom (𝟙 ⦋1⦌) back).op) (X.map (pairHom (𝟙 ⦋1⦌) (final ⦋b⦌)).op)
      (X.map (pairHom (𝟙 ⦋1⦌) (first ⦋1⦌)).op) :=
    (isSegalSpace_withFirst hX ⦋1⦌).2 b 1
  have hs0 : IsHomotopyPullback (X.map (pairHom (𝟙 ⦋0⦌) front).op)
      (X.map (pairHom (𝟙 ⦋0⦌) back).op) (X.map (pairHom (𝟙 ⦋0⦌) (final ⦋b⦌)).op)
      (X.map (pairHom (𝟙 ⦋0⦌) (first ⦋1⦌)).op) :=
    (isSegalSpace_withFirst hX ⦋0⦌).2 b 1
  have hs1' := (isHomotopyPullback_flip_iff _ _ _ _).1 hs1
  have e₁ := (IsHomotopyPullback.paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 hb)
    hs1'.w).2 hs1'
  have e₂ : X.map (pairHom (𝟙 ⦋1⦌) front).op ≫ X.map (pairHom (first ⦋1⦌) (𝟙 ⦋b⦌)).op =
      X.map (pairHom (first ⦋1⦌) (𝟙 ⦋b + 1⦌)).op ≫ X.map (pairHom (𝟙 ⦋0⦌) front).op :=
    map_pairHom_comm (by simp) (by simp)
  have e₃ : X.map (pairHom (𝟙 ⦋1⦌) (first ⦋1⦌)).op ≫ X.map (pairHom (first ⦋1⦌) (𝟙 ⦋0⦌)).op =
      X.map (pairHom (first ⦋1⦌) (𝟙 ⦋1⦌)).op ≫ X.map (pairHom (𝟙 ⦋0⦌) (first ⦋1⦌)).op :=
    map_pairHom_comm (by simp) (by simp)
  rw [e₂, e₃] at e₁
  have e₄ := (IsHomotopyPullback.paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 hs0)
    (map_pairHom_comm (by simp) (by simp))).1 e₁
  have e₅ := (IsHomotopyPullback.paste_iff h1
    (map_pairHom_comm (by simp) (by simp))).2 ((isHomotopyPullback_flip_iff _ _ _ _).1 e₄)
  simp only [← Functor.map_comp, ← op_comp, pairHom_comp, Category.id_comp] at e₅
  have ev : final ⦋1⦌ ≫ back = final ⦋b + 1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.ext (Nat.add_comm 1 b)))
  rw [ev] at e₅
  exact e₅

/-- In a bisimplicial space with the Segal conditions a rectangle is cartesian when the unit
square is. -/
theorem isCornerPullback_of_one (hX : IsNUpleSegal X) (hK : ∀ q, SSet.KanComplex (X.obj q))
    (h : IsCornerPullback X ⦋1⦌ ⦋1⦌) (a b : ℕ) : IsCornerPullback X ⦋a⦌ ⦋b⦌ := by
  have base : IsCornerPullback X ⦋1⦌ ⦋b⦌ := by
    induction b with
    | zero =>
      have := hK (op (pairIndex ⦋1⦌ ⦋0⦌)); have := hK (op (pairIndex ⦋0⦌ ⦋0⦌))
      rw [IsCornerPullback, SimplexCategory.isTerminalZero.hom_ext (final ⦋0⦌) (𝟙 _), pairHom_id,
        pairHom_id, op_id, op_id, X.map_id, X.map_id, isHomotopyPullback_flip_iff]
      exact isHomotopyPullback_id_left _
    | succ b ih => exact isCornerPullback_succ_right hX hK b h ih
  induction a with
  | zero =>
    have := hK (op (pairIndex ⦋0⦌ ⦋b⦌)); have := hK (op (pairIndex ⦋0⦌ ⦋0⦌))
    rw [IsCornerPullback, SimplexCategory.isTerminalZero.hom_ext (first ⦋0⦌) (𝟙 _), pairHom_id,
      pairHom_id, op_id, op_id, X.map_id, X.map_id]
    exact isHomotopyPullback_id_left _
  | succ a ih => exact isCornerPullback_succ_left hX hK a b base ih

/-- **A target is cartesian when its unit squares are.** -/
theorem isCartesian_of_unitSquare {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsTarget C)
    (h : ∀ r : ℕ, IsCornerPullback (C.obj (r : SegalGamma)) ⦋1⦌ ⦋1⦌) : IsCartesian C := by
  intro r q
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, q = pairIndex ⦋a⦌ ⦋b⦌ :=
    ⟨(q 0).len, (q 1).len, funext fun i ↦ by fin_cases i <;> rfl⟩
  have h1 : vertexHom (colVertices (pairIndex ⦋a⦌ ⦋b⦌)) = pairHom (first ⦋a⦌) (𝟙 ⦋b⦌) := by
    funext i; fin_cases i <;> rfl
  have h2 : vertexHom (rowVertices (pairIndex ⦋a⦌ ⦋b⦌)) = pairHom (𝟙 ⦋a⦌) (final ⦋b⦌) := by
    funext i; fin_cases i <;> rfl
  have h3 : vertexHom (pointColVertices (pairIndex ⦋a⦌ ⦋b⦌)) =
      pairHom (𝟙 ⦋0⦌) (final ⦋b⦌) := by
    funext i
    fin_cases i
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · rfl
  have h4 : vertexHom (pointRowVertices (pairIndex ⦋a⦌ ⦋b⦌)) =
      pairHom (first ⦋a⦌) (𝟙 ⦋0⦌) := by
    funext i
    fin_cases i
    · rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  simp only [uncurry_map_vertexIndex]
  rw [h1, h2, h3, h4]
  exact isCornerPullback_of_one (hC.segal r) (fun k ↦ hC.kan ((r : SegalGamma), k)) (h r) a b

section Family

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- Cartesian squares of an essentially constant bisimplicial space. -/
theorem isCornerPullback_of_isEssentiallyConstant (hK : ∀ q, SSet.KanComplex (X.obj q))
    (hX : IsEssentiallyConstant X) (a b : SimplexCategory) : IsCornerPullback X a b := by
  have := hK (op (pairIndex ⦋0⦌ ⦋0⦌))
  have hw : ∀ {c d c' d' : SimplexCategory} (f : c ⟶ c') (g : d ⟶ d'),
      IsWeakEquivalence (X.map (pairHom f g).op) := fun {c d c' d'} f g ↦ by
    refine IsWeakEquivalence.of_comp_left (hX (pairIndex c' d')) ?_
    rw [← X.map_comp, ← op_comp]
    exact hX (pairIndex c d)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (a' := 𝟙 _) (b' := 𝟙 _) (f' := 𝟙 _)
    (g' := 𝟙 _) (hw (first a) (final b)) (hw (𝟙 _) (final b))
    (hw (first a) (𝟙 _)) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ (by simp)).2
    (isHomotopyPullback_id_left _)
  · simp [← Functor.map_comp, ← op_comp, pairHom_comp]
  · simp [← Functor.map_comp, ← op_comp, pairHom_comp]
  · simp
  · simp
  · exact map_pairHom_comm (by simp) (by simp)

/-- **A family of targets, Segal in its index, is cartesian everywhere when the first member is
essentially constant and the unit squares of the second are cartesian.** -/
theorem isCartesian_of_isSegalSpace_cells (hT : ∀ n, IsTarget (T.obj n))
    (hsegal : ∀ d, IsSegalSpace (cells T d))
    (hconst : ∀ r : ℕ, IsEssentiallyConstant ((T.obj (op ⦋0⦌)).obj (r : SegalGamma)))
    (hone : ∀ r : ℕ, IsCornerPullback ((T.obj (op ⦋1⦌)).obj (r : SegalGamma)) ⦋1⦌ ⦋1⦌)
    (n : SimplexCategoryᵒᵖ) : IsCartesian (T.obj n) := by
  refine isCartesian_of_unitSquare (hT n) fun r ↦ ?_
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  let line : ∀ {k k' : Fin 2 → SimplexCategory}, (k' ⟶ k) →
      (cells T (Index.mk r k) ⟶ cells T (Index.mk r k')) :=
    fun g ↦ (T ⋙ Functor.uncurry).flip.map (vertexIndex r g)
  let cA := line (pairHom (first ⦋1⦌) (𝟙 ⦋1⦌))
  let cB := line (pairHom (𝟙 ⦋1⦌) (final ⦋1⦌))
  let cF := line (pairHom (𝟙 ⦋0⦌) (final ⦋1⦌))
  let cG := line (pairHom (first ⦋1⦌) (𝟙 ⦋0⦌))
  have hl : ∀ {k k' : Fin 2 → SimplexCategory} (g : k' ⟶ k) (j : SimplexCategoryᵒᵖ),
      (line g).app j = ((T.obj j).obj (r : SegalGamma)).map g.op :=
    fun g j ↦ uncurry_map_vertexIndex (T.obj j) r g
  have w : cA ≫ cF = cB ≫ cG := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    simp only [NatTrans.comp_app, cA, cB, cF, cG, hl]
    exact map_pairHom_comm (by simp) (by simp)
  let φ := hoPullbackFunctor.lift w
  have square : ∀ j, IsCornerPullback ((T.obj j).obj (r : SegalGamma)) ⦋1⦌ ⦋1⦌ ↔
      IsWeakEquivalence (φ.app j) := fun j ↦ by
    have : ∀ d, SSet.KanComplex ((cells T d).obj j) := fun d ↦ (hT j).kan d
    have : ∀ q, SSet.KanComplex (((T.obj j).obj (r : SegalGamma)).obj q) :=
      fun q ↦ (hT j).kan ((r : SegalGamma), q)
    have hφ : φ.app j = hoPullback.lift (congrArg (fun t ↦ t.app j) w) := rfl
    rw [IsCornerPullback, ← hl, ← hl, ← hl, ← hl, hφ]
    exact ⟨fun h ↦ h.isWeakEquivalence_lift, fun h ↦ .of_isWeakEquivalence_lift _ h⟩
  refine (square _).2 (isWeakEquivalence_app_of_isSegalSpace φ (hsegal _)
    (isSegalSpace_hoPullbackFunctor cF cG (hsegal _) (hsegal _) (hsegal _))
    ((square _).1 ?_) ((square _).1 (hone r)) n)
  exact isCornerPullback_of_isEssentiallyConstant (fun k ↦ (hT _).kan ((r : SegalGamma), k))
    (hconst r) _ _

end Family

end FusionFieldTheory.CosliceTwo
