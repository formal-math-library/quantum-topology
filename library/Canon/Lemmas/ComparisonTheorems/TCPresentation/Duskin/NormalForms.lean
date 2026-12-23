/-
The simplices of the Duskin nerve of dimension at most three.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Edges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Quasicategory
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite

/-!
# Low simplices of the Duskin nerve

The vertices of the Duskin nerve are the objects of the bicategory, an edge between two vertices is
a 1-cell, a triangle with given edges is an invertible 2-cell, and four triangles are the faces of a
tetrahedron if and only if they satisfy its equation.

* `ComparisonTheorems.TCPresentation.cellVertex`: the vertex of an object.
* `ComparisonTheorems.TCPresentation.exists_cellEdge_eq`: edges are 1-cells.
* `ComparisonTheorems.TCPresentation.exists_cellTriangle_eq`: triangles are 2-cells.
* `ComparisonTheorems.TCPresentation.isTetrahedron_of_faces`, `IsTetrahedron.exists_simplex`: tetrahedra
  are equations.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B]

/-- The vertex of the Duskin nerve given by an object. -/
def cellVertex (x : B) : (duskinNerve B) _⦋0⦌ :=
  (duskinNerve B).δ 1 (cellEdge (𝟙 x))

/-- Vertices of the Duskin nerve with the same object are equal. -/
theorem vertex_ext {X Y : Diagram (Δ[0] : SSet.{max v w w'}) B}
    (h : X.obj (obj₀Equiv.symm 0) = Y.obj (obj₀Equiv.symm 0)) : X = Y := by
  refine ext_of_lt (fun i => ?_) (fun {i j} _ h' => by omega) fun {i j l} _ _ h' _ => by omega
  fin_cases i
  exact h

/-- Every vertex of the Duskin nerve is an object. -/
theorem exists_cellVertex_eq (X : (duskinNerve B) _⦋0⦌) : ∃ x : B, cellVertex x = X :=
  ⟨Diagram.obj X (obj₀Equiv.symm 0), vertex_ext rfl⟩

/-- An object is determined by its vertex. -/
theorem cellVertex_injective : Function.Injective (cellVertex : B → (duskinNerve B) _⦋0⦌) :=
  fun _ _ h => congrArg (fun X : Diagram (Δ[0] : SSet.{max v w w'}) B => X.obj (obj₀Equiv.symm 0)) h

variable {x y z : B}

/-- The source of the edge of a 1-cell. -/
theorem δ_one_cellEdge (f : x ⟶ y) : (duskinNerve B).δ 1 (cellEdge f) = cellVertex x :=
  vertex_ext rfl

/-- The target of the edge of a 1-cell. -/
theorem δ_zero_cellEdge (f : x ⟶ y) : (duskinNerve B).δ 0 (cellEdge f) = cellVertex y :=
  vertex_ext rfl

/-- Every edge of the Duskin nerve is the edge of a 1-cell. -/
theorem cellEdge_map (E : Diagram (Δ[1] : SSet.{max v w w'}) B) : cellEdge (E.map edge₁) = E := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

/-- An edge of the Duskin nerve between the vertices of two objects is a 1-cell. -/
theorem exists_cellEdge_eq {E : (duskinNerve B) _⦋1⦌} (h₁ : (duskinNerve B).δ 1 E = cellVertex x)
    (h₀ : (duskinNerve B).δ 0 E = cellVertex y) : ∃ f : x ⟶ y, cellEdge f = E := by
  obtain ⟨x', y', f, rfl⟩ : ∃ (x' y' : B) (f : x' ⟶ y'), cellEdge f = E := ⟨_, _, _, cellEdge_map E⟩
  obtain rfl := cellVertex_injective ((δ_one_cellEdge f).symm.trans h₁)
  obtain rfl := cellVertex_injective ((δ_zero_cellEdge f).symm.trans h₀)
  exact ⟨f, rfl⟩

/-- Three vertices of a triangle in ascending order. -/
theorem eq_zero_one_two_of_lt : ∀ {i j l : Fin 3}, i < j → j < l → i = 0 ∧ j = 1 ∧ l = 2 := by
  decide

/-- Every triangle of the Duskin nerve is the triangle of a 2-cell. -/
theorem cellTriangle_comp (T : Diagram (Δ[2] : SSet.{max v w w'}) B) :
    cellTriangle (T.comp triangle₂) = T := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} h₁ h₂ h h' => ?_
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> first | exact absurd h' (by decide) | rfl
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first | exact absurd h (by decide) | exact absurd h' (by decide) | rfl

/-- A triangle of the Duskin nerve whose edges are those of given 1-cells is a 2-cell. -/
theorem exists_cellTriangle_eq {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {T : (duskinNerve B) _⦋2⦌}
    (h₂ : (duskinNerve B).δ 2 T = cellEdge f) (h₀ : (duskinNerve B).δ 0 T = cellEdge g)
    (h₁ : (duskinNerve B).δ 1 T = cellEdge h) : ∃ θ : f ≫ g ≅ h, cellTriangle θ = T := by
  obtain ⟨x', y', z', f', g', h', θ, rfl⟩ : ∃ (x' y' z' : B) (f' : x' ⟶ y') (g' : y' ⟶ z')
      (h' : x' ⟶ z') (θ : f' ≫ g' ≅ h'), cellTriangle θ = T :=
    ⟨_, _, _, _, _, _, _, cellTriangle_comp T⟩
  obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
  obtain ⟨rfl, rfl, hf⟩ := heq_of_cellEdge_eq (k₂.symm.trans h₂)
  obtain ⟨-, rfl, hg⟩ := heq_of_cellEdge_eq (k₀.symm.trans h₀)
  obtain ⟨-, -, hh⟩ := heq_of_cellEdge_eq (k₁.symm.trans h₁)
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  exact ⟨θ, rfl⟩

/-- A 2-cell is determined by its triangle. -/
theorem heq_of_cellTriangle_eq {x' y' z' : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {f' : x' ⟶ y'}
    {g' : y' ⟶ z'} {h' : x' ⟶ z'} {θ : f ≫ g ≅ h} {θ' : f' ≫ g' ≅ h'}
    (H : cellTriangle θ = cellTriangle θ') :
    x = x' ∧ y = y' ∧ z = z' ∧ f ≍ f' ∧ g ≍ g' ∧ h ≍ h' ∧ θ ≍ θ' := by
  obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle θ
  obtain ⟨k₂', k₀', k₁'⟩ := δ_cellTriangle θ'
  obtain ⟨hx, hy, hf⟩ := heq_of_cellEdge_eq
    (k₂.symm.trans ((congrArg ((duskinNerve B).δ 2) H).trans k₂'))
  obtain ⟨-, hz, hg⟩ := heq_of_cellEdge_eq
    (k₀.symm.trans ((congrArg ((duskinNerve B).δ 0) H).trans k₀'))
  obtain ⟨-, -, hh⟩ := heq_of_cellEdge_eq
    (k₁.symm.trans ((congrArg ((duskinNerve B).δ 1) H).trans k₁'))
  refine ⟨hx, hy, hz, hf, hg, hh, ?_⟩
  have key : ∀ {X Y : Diagram (Δ[2] : SSet.{max v w w'}) B}, X = Y →
      X.comp triangle₂ ≍ Y.comp triangle₂ := fun h => by rw [h]
  exact key H

variable {a b c d : B} {ab : a ⟶ b} {bc : b ⟶ c} {cd : c ⟶ d} {ac : a ⟶ c} {bd : b ⟶ d}
  {ad : a ⟶ d} {t₃ : ab ≫ bc ≅ ac} {t₁ : ac ≫ cd ≅ ad} {t₀ : bc ≫ cd ≅ bd} {t₂ : ab ≫ bd ≅ ad}

/-- The value of the map of a diagram on a triangle is the triangle of the 2-cell. -/
theorem toHom_app_triangle {K : SSet.{max v w w'}} (X : Diagram K B) {a b c : K _⦋0⦌} {e : Edge a b}
    {f : Edge b c} {g : Edge a c} (t : Edge.CompStruct e f g) :
    X.toHom.app _ t.simplex = cellTriangle (X.comp t) := by
  have ht := map_triangle₂ t
  have h : ∀ {i : Fin 3},
      (SSet.yonedaEquiv.symm t.simplex).app _ (obj₀Equiv.symm i) = ![a, b, c] i := fun {i} => by
    fin_cases i
    · exact src_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq ht)
    · exact tgt_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq ht)
    · exact tgt_eq_of_edge_eq (edge₁₂_eq_of_simplex_eq ht)
  refine ext_of_lt (fun i => (congrArg X.obj h).trans ?_) (fun {i j} h h' => ?_)
    fun {i j l} h₁ h₂ h h' => ?_
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · exact absurd h' (by decide)
    · exact X.map_heq (edge₀₁_eq_of_simplex_eq ht)
    · exact X.map_heq (edge₀₂_eq_of_simplex_eq ht)
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact X.map_heq (edge₁₂_eq_of_simplex_eq ht)
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := eq_zero_one_two_of_lt h h'
    exact X.comp_heq ht

/-- A diagram on a simplex is the value of its map on the simplex itself. -/
theorem toHom_app_id {n : ℕ} (S : Diagram (Δ[n] : SSet.{max v w w'}) B) :
    S.toHom.app _ (SSet.yonedaEquiv (𝟙 Δ[n])) = S :=
  congrArg S.comap (SSet.yonedaEquiv.symm_apply_apply (𝟙 Δ[n]))

/-- The faces of a tetrahedron of the Duskin nerve. -/
theorem δ_eq_cellTriangle (S : Diagram (Δ[3] : SSet.{max v w w'}) B) {i j l : Fin 4} (h : i ≤ j)
    (h' : j ≤ l) (q : Fin 4) (hq : (Δ[3] : SSet.{max v w w'}).δ q (SSet.yonedaEquiv (𝟙 _)) =
      (stdTriangle.{max v w w'} h h').simplex) :
    (duskinNerve B).δ q S = cellTriangle (S.comp (stdTriangle h h')) :=
  (congrArg ((duskinNerve B).δ q) (toHom_app_id S)).symm.trans
    ((SSet.δ_naturality_apply S.toHom q _).symm.trans
      ((congrArg (S.toHom.app _) hq).trans (toHom_app_triangle S (stdTriangle h h'))))

/-- The 2-cells on the faces of a tetrahedron of the Duskin nerve satisfy its equation. -/
theorem isTetrahedron_of_faces {S : (duskinNerve B) _⦋3⦌}
    (h₃ : (duskinNerve B).δ 3 S = cellTriangle t₃) (h₁ : (duskinNerve B).δ 1 S = cellTriangle t₁)
    (h₀ : (duskinNerve B).δ 0 S = cellTriangle t₀) (h₂ : (duskinNerve B).δ 2 S = cellTriangle t₂) :
    IsTetrahedron t₃ t₁ t₀ t₂ := by
  have h01 : (0 : Fin 4) ≤ 1 := by decide
  have h12 : (1 : Fin 4) ≤ 2 := by decide
  have h23 : (2 : Fin 4) ≤ 3 := by decide
  obtain ⟨S, rfl⟩ : ∃ S' : Diagram (Δ[3] : SSet.{max v w w'}) B, S' = S := ⟨S, rfl⟩
  have k₃ := δ_eq_cellTriangle S h01 h12 3 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have k₁ := δ_eq_cellTriangle S (h01.trans h12) h23 1
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have k₀ := δ_eq_cellTriangle S h12 h23 0 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have k₂ := δ_eq_cellTriangle S h01 (h12.trans h23) 2
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have hS := S.comp_assoc (stdTriangle h12 h23) (stdTriangle (h01.trans h12) h23)
    (stdTriangle h01 (h12.trans h23)) (stdTriangle h01 h12) (SSet.yonedaEquiv (𝟙 _))
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  obtain ⟨ha, hb, hc, hab, hbc, hac, e₃⟩ := heq_of_cellTriangle_eq (h₃.symm.trans k₃)
  obtain ⟨-, -, hd, -, hcd, had, e₁⟩ := heq_of_cellTriangle_eq (h₁.symm.trans k₁)
  obtain ⟨-, -, -, -, -, hbd, e₀⟩ := heq_of_cellTriangle_eq (h₀.symm.trans k₀)
  obtain ⟨-, -, -, -, -, -, e₂⟩ := heq_of_cellTriangle_eq (h₂.symm.trans k₂)
  exact comp_assoc_of_heq ha hb hc hd hab hbc hcd hac hbd had e₀ e₁ e₂ e₃ hS

/-- Four 2-cells that satisfy the equation of a tetrahedron are its faces. -/
theorem IsTetrahedron.exists_simplex (h : IsTetrahedron t₃ t₁ t₀ t₂) :
    ∃ S : (duskinNerve B) _⦋3⦌, (duskinNerve B).δ 3 S = cellTriangle t₃ ∧
      (duskinNerve B).δ 1 S = cellTriangle t₁ ∧ (duskinNerve B).δ 0 S = cellTriangle t₀ ∧
        (duskinNerve B).δ 2 S = cellTriangle t₂ := by
  obtain ⟨p₃₂, p₃₀, p₃₁⟩ := δ_cellTriangle t₃
  obtain ⟨p₁₂, p₁₀, p₁₁⟩ := δ_cellTriangle t₁
  obtain ⟨p₀₂, p₀₀, p₀₁⟩ := δ_cellTriangle t₀
  obtain ⟨p₂₂, p₂₀, p₂₁⟩ := δ_cellTriangle t₂
  obtain ⟨σ₀, hσ₀⟩ := InfinityCat.exists_hornMap (X := duskinNerve B) (m := 1) 1
    ![cellTriangle t₀, cellTriangle t₁, cellTriangle t₂, cellTriangle t₃] (by
      intro a b hab ha hb
      fin_cases a <;> fin_cases b <;>
        first
          | exact absurd hab (by decide)
          | exact absurd rfl ha
          | exact absurd rfl hb
          | exact p₂₀.trans p₀₁.symm
          | exact p₃₀.trans p₀₂.symm
          | exact p₃₂.trans p₂₂.symm)
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' σ₀ (by decide) (by decide)
  have hS : ∀ (j : Fin 4) (hj : j ≠ 1), (duskinNerve B).δ j (SSet.yonedaEquiv σ) =
      (![cellTriangle t₀, cellTriangle t₁, cellTriangle t₂, cellTriangle t₃] :
        Fin 4 → (duskinNerve B) _⦋2⦌) j := fun j hj => by
    rw [← InfinityCat.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 1 j hj, ← hσ, hσ₀]
    exact Equiv.apply_symm_apply _ _
  have k₀ := hS 0 (by decide)
  have k₂ := hS 2 (by decide)
  have k₃ := hS 3 (by decide)
  obtain ⟨t₁', h₁'⟩ : ∃ t₁' : ac ≫ cd ≅ ad,
      cellTriangle t₁' = (duskinNerve B).δ 1 (SSet.yonedaEquiv σ) := by
    refine exists_cellTriangle_eq ?_ ?_ ?_
    · exact (SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) _).symm.trans
        ((congrArg ((duskinNerve B).δ 1) k₃).trans p₃₁)
    · exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl _).trans
        ((congrArg ((duskinNerve B).δ 0) k₀).trans p₀₀)
    · exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl _).symm.trans
        ((congrArg ((duskinNerve B).δ 1) k₂).trans p₂₁)
  have h' := isTetrahedron_of_faces k₃ h₁'.symm k₀ k₂
  obtain rfl : t₁' = t₁ := Iso.ext ((cancel_epi (t₃.hom ▷ cd)).1 (h'.trans h.symm))
  exact ⟨_, k₃, h₁'.symm, k₀, k₂⟩

end ComparisonTheorems.TCPresentation
