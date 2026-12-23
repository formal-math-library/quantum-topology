/-
Vertices, edges and triangles of the Duskin nerve.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Simplex

/-!
# Vertices, edges and triangles of the Duskin nerve

* `ComparisonTheorems.TCPresentation.ext_of_lt`: a simplex is determined by its vertices, its
  nondegenerate edges and its nondegenerate triangles.
* `ComparisonTheorems.TCPresentation.SimplexData.one`, `SimplexData.two`: the simplices given by a
  1-cell and by a 2-cell.
* `ComparisonTheorems.TCPresentation.toHom_comap`: restriction of diagrams is composition of maps.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B]

section Ext

/-- 2-cells that are left unitors agree for equal 1-cells. -/
theorem heq_of_eq_leftUnitor {a b a' b' : B} (ha : a = a') (hb : b = b') {i : a ⟶ a} {i' : a' ⟶ a'}
    {f : a ⟶ b} {f' : a' ⟶ b'} (hi : i ≍ i') (hf : f ≍ f') {α : i ≫ f ≅ f} {α' : i' ≫ f' ≅ f'}
    {h : i ≫ f = 𝟙 _ ≫ f} {h' : i' ≫ f' = 𝟙 _ ≫ f'} (H : α.hom = eqToHom h ≫ (λ_ f).hom)
    (H' : α'.hom = eqToHom h' ≫ (λ_ f').hom) : α ≍ α' := by
  subst ha hb hi hf
  exact heq_of_eq (Iso.ext (H.trans H'.symm))

/-- 2-cells that are right unitors agree for equal 1-cells. -/
theorem heq_of_eq_rightUnitor {a b a' b' : B} (ha : a = a') (hb : b = b') {i : b ⟶ b}
    {i' : b' ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'} (hi : i ≍ i') (hf : f ≍ f') {α : f ≫ i ≅ f}
    {α' : f' ≫ i' ≅ f'} {h : f ≫ i = f ≫ 𝟙 _} {h' : f' ≫ i' = f' ≫ 𝟙 _}
    (H : α.hom = eqToHom h ≫ (ρ_ f).hom) (H' : α'.hom = eqToHom h' ≫ (ρ_ f').hom) : α ≍ α' := by
  subst ha hb hi hf
  exact heq_of_eq (Iso.ext (H.trans H'.symm))

variable {n : ℕ} (X : Diagram (Δ[n] : SSet.{u}) B)

/-- The 1-cell on the edge from a vertex to itself is an identity. -/
theorem map_stdEdge_refl (i : Fin (n + 1)) : X.map (stdEdge (le_refl i)) = 𝟙 _ := by
  rw [stdEdge_refl, X.map_id]

/-- The 2-cell on a triangle that is degenerate at its first edge. -/
theorem comp_stdTriangle_refl_left {i j : Fin (n + 1)} (h : i ≤ j) :
    (X.comp (stdTriangle (le_refl i) h)).hom =
      eqToHom (by rw [map_stdEdge_refl]) ≫ (λ_ (X.map (stdEdge h))).hom :=
  X.comp_of_eq_idComp _ (stdEdge_refl i) (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl) _

/-- The 2-cell on a triangle that is degenerate at its second edge. -/
theorem comp_stdTriangle_refl_right {i j : Fin (n + 1)} (h : i ≤ j) :
    (X.comp (stdTriangle h (le_refl j))).hom =
      eqToHom (by rw [map_stdEdge_refl]) ≫ (ρ_ (X.map (stdEdge h))).hom :=
  X.comp_of_eq_compId _ (stdEdge_refl j) (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl) _

variable {X} {Y : Diagram (Δ[n] : SSet.{u}) B}

/-- A simplex of the Duskin nerve is determined by its vertices, its nondegenerate edges and its
nondegenerate triangles. -/
theorem ext_of_lt (h₀ : ∀ i, X.obj (obj₀Equiv.symm i) = Y.obj (obj₀Equiv.symm i))
    (h₁ : ∀ {i j : Fin (n + 1)} (h : i ≤ j), i < j → X.map (stdEdge h) ≍ Y.map (stdEdge h))
    (h₂ : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l), i < j → j < l →
      X.comp (stdTriangle h h') ≍ Y.comp (stdTriangle h h')) : X = Y := by
  have m : ∀ {i j : Fin (n + 1)} (h : i ≤ j), X.map (stdEdge h) ≍ Y.map (stdEdge h) :=
    fun {i j} h => by
      rcases h.eq_or_lt with rfl | h'
      · rw [map_stdEdge_refl, map_stdEdge_refl, h₀]
      · exact h₁ h h'
  refine Diagram.ext_heq (fun x => ?_) (fun e => ?_) fun {x y z e f g} t => ?_
  · rw [← obj₀Equiv.symm_apply_apply x]
    exact h₀ _
  · exact (X.map_heq (stdEdge_edge e)).symm.trans ((m (le_of_edge e)).trans
      (Y.map_heq (stdEdge_edge e)))
  · refine (X.comp_heq (stdTriangle_simplex t)).symm.trans (HEq.trans ?_
      (Y.comp_heq (stdTriangle_simplex t)))
    generalize le_of_edge e = h
    generalize le_of_edge f = h'
    generalize x 0 = i at h
    generalize y 0 = j at h h'
    generalize z 0 = l at h'
    rcases h.eq_or_lt with rfl | hij
    · exact heq_of_eq_leftUnitor (h₀ _) (h₀ _) (m _) (m _) (comp_stdTriangle_refl_left X h')
        (comp_stdTriangle_refl_left Y h')
    rcases h'.eq_or_lt with rfl | hjl
    · exact heq_of_eq_rightUnitor (h₀ _) (h₀ _) (m _) (m _) (comp_stdTriangle_refl_right X h)
        (comp_stdTriangle_refl_right Y h)
    exact h₂ h h' hij hjl

end Ext

namespace SimplexData

/-- The 1-cells of the simplex of a 1-cell. -/
def oneMap {X : Fin 2 → B} (f : X 0 ⟶ X 1) {i j : Fin 2} (h : i ≤ j) : X i ⟶ X j :=
  match i, j, h with
  | 0, 0, _ => 𝟙 _
  | 0, 1, _ => f
  | 1, 1, _ => 𝟙 _
  | 1, 0, h => absurd h (by decide)

/-- The 2-cells of the simplex of a 1-cell. -/
def oneComp {X : Fin 2 → B} (f : X 0 ⟶ X 1) {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) :
    oneMap f h ≫ oneMap f h' ≅ oneMap f (h.trans h') :=
  match i, j, l, h, h' with
  | 0, 0, 0, _, _ => λ_ _
  | 0, 0, 1, _, _ => λ_ _
  | 1, 1, 1, _, _ => λ_ _
  | 0, 1, 1, _, _ => ρ_ _
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)

/-- The edge of the Duskin nerve given by a 1-cell. -/
def one {X : Fin 2 → B} (f : X 0 ⟶ X 1) : SimplexData 1 B where
  obj := X
  map h := oneMap f h
  comp h h' := oneComp f h h'
  map_refl i := by fin_cases i <;> rfl
  comp_refl_left {i j} h := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact (Category.id_comp _).symm
  comp_refl_right {i j} h := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact (Category.id_comp _).symm |
        exact (unitors_equal).trans (Category.id_comp _).symm
  assoc {i j l m} _ _ _ h₁ h₂ h₃ := by omega

/-- The 1-cells of the simplex of a 2-cell. -/
def twoMap {X : Fin 3 → B} (f : X 0 ⟶ X 1) (g : X 1 ⟶ X 2) (h : X 0 ⟶ X 2) {i j : Fin 3}
    (hij : i ≤ j) : X i ⟶ X j :=
  match i, j, hij with
  | 0, 0, _ => 𝟙 _
  | 0, 1, _ => f
  | 0, 2, _ => h
  | 1, 1, _ => 𝟙 _
  | 1, 2, _ => g
  | 2, 2, _ => 𝟙 _
  | 1, 0, h => absurd h (by decide)
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)

/-- The 2-cells of the simplex of a 2-cell. -/
def twoComp {X : Fin 3 → B} {f : X 0 ⟶ X 1} {g : X 1 ⟶ X 2} {h : X 0 ⟶ X 2} (θ : f ≫ g ≅ h)
    {i j l : Fin 3} (hij : i ≤ j) (hjl : j ≤ l) :
    twoMap f g h hij ≫ twoMap f g h hjl ≅ twoMap f g h (hij.trans hjl) :=
  match i, j, l, hij, hjl with
  | 0, 1, 2, _, _ => θ
  | 0, 0, 0, _, _ => λ_ _
  | 0, 0, 1, _, _ => λ_ _
  | 0, 0, 2, _, _ => λ_ _
  | 1, 1, 1, _, _ => λ_ _
  | 1, 1, 2, _, _ => λ_ _
  | 2, 2, 2, _, _ => λ_ _
  | 0, 1, 1, _, _ => ρ_ _
  | 0, 2, 2, _, _ => ρ_ _
  | 1, 2, 2, _, _ => ρ_ _
  | 0, 1, 0, _, h => absurd h (by decide)
  | 0, 2, 0, _, h => absurd h (by decide)
  | 0, 2, 1, _, h => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)
  | 1, 2, 0, _, h => absurd h (by decide)
  | 1, 2, 1, _, h => absurd h (by decide)
  | 2, 2, 0, _, h => absurd h (by decide)
  | 2, 2, 1, _, h => absurd h (by decide)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 2, 0, _, h, _ => absurd h (by decide)
  | 2, 1, _, h, _ => absurd h (by decide)

/-- The triangle of the Duskin nerve given by a 2-cell. -/
def two {X : Fin 3 → B} {f : X 0 ⟶ X 1} {g : X 1 ⟶ X 2} {h : X 0 ⟶ X 2} (θ : f ≫ g ≅ h) :
    SimplexData 2 B where
  obj := X
  map hij := twoMap f g h hij
  comp hij hjl := twoComp θ hij hjl
  map_refl i := by fin_cases i <;> rfl
  comp_refl_left {i j} h := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact (Category.id_comp _).symm
  comp_refl_right {i j} h := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | exact (Category.id_comp _).symm |
        exact (unitors_equal).trans (Category.id_comp _).symm
  assoc {i j l m} _ _ _ h₁ h₂ h₃ := by omega

end SimplexData

/-- Restriction of diagrams is composition of maps. -/
theorem toHom_comap {K L : SSet.{max v w w'}} (φ : K ⟶ L) (X : Diagram L B) :
    (X.comap φ).toHom = φ ≫ X.toHom := by
  ext n s
  exact congrArg X.comap (SSet.yonedaEquiv_symm_comp s φ)

end ComparisonTheorems.TCPresentation
