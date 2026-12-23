import Canon.Lemmas.ComplementaryLemmas.Operad.Retract
import Canon.AlgebraicTopology.SimplicialSet.Cone
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Maps to the nerve of an object with a retract, from labels

The vertices of a simplicial set are labelled with numbers that grow along the edges. Even labels
go to `X` and odd labels to the zero object, and vertices with different labels are joined by zero
morphisms.

## Main definition and results

* `ComplementaryLemmas.Retract.ofLabel`: the map of a labelling.
* `ComplementaryLemmas.Retract.comp_ofLabel`, `ComplementaryLemmas.Retract.ofLabel_congr`: its laws.
* `ComplementaryLemmas.Retract.genLabel`: the maps from `X` to the corners of the square with the edges
  `X = X`, `X ⟶ 0 ⟶ X` and twice `X ⟶ 0`.
* `ComplementaryLemmas.Retract.cornerLabel`: the same for the square with twice the edges `X = X` and
  `X ⟶ 0`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace ComplementaryLemmas.Retract

variable {D : SSet.{0}}

/-- The objects of the category as vertices of its nerve: `X` for `true` and `0` for `false`. -/
abbrev vertex (b : Bool) : (nerve Obj) _⦋0⦌ := nerveEquiv.symm ⟨b⟩

/-- A vertex of a simplex. -/
def vertexOf {n : SimplexCategoryᵒᵖ} (x : D.obj n) (i : Fin (n.unop.len + 1)) : D _⦋0⦌ :=
  D.map (SimplexCategory.const ⦋0⦌ n.unop i).op x

/-- The vertices of a face of a simplex. -/
theorem vertexOf_map {n k : SimplexCategoryᵒᵖ} (x : D.obj n) (f : n ⟶ k)
    (i : Fin (k.unop.len + 1)) :
    vertexOf (D.map f x) i = vertexOf x (f.unop.toOrderHom i) := by
  unfold vertexOf
  rw [← Functor.map_comp_apply]
  rfl

/-- The labels of the vertices of a simplex grow. -/
theorem label_mono (φ : D _⦋0⦌ → ℕ) (hφ : ∀ e : D _⦋1⦌, φ (D.δ 1 e) ≤ φ (D.δ 0 e))
    {n : SimplexCategoryᵒᵖ} (x : D.obj n) {i j : Fin (n.unop.len + 1)} (h : i ≤ j) :
    φ (vertexOf x i) ≤ φ (vertexOf x j) := by
  have e := hφ (D.map (SimplexCategory.mkOfLe i j h).op x)
  have h₁ : D.δ 1 (D.map (SimplexCategory.mkOfLe i j h).op x) = vertexOf x i := by
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, vertexOf, ← op_comp]
    exact congrArg (fun f => D.map (Quiver.Hom.op f) x)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl)))
  have h₀ : D.δ 0 (D.map (SimplexCategory.mkOfLe i j h).op x) = vertexOf x j := by
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, vertexOf, ← op_comp]
    exact congrArg (fun f => D.map (Quiver.Hom.op f) x)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl)))
  rwa [h₁, h₀] at e

/-- The map to the nerve of a labelling of the vertices that grows along the edges. -/
def ofLabel (φ : D _⦋0⦌ → ℕ) (hφ : ∀ e : D _⦋1⦌, φ (D.δ 1 e) ≤ φ (D.δ 0 e)) : D ⟶ nerve Obj where
  app n := ↾fun x => functorOf (J := Fin (n.unop.len + 1))
    (fun {i j} _ => decide (φ (vertexOf x i) = φ (vertexOf x j) ∧ φ (vertexOf x i) % 2 = 0))
    fun {i j k} f g => by
      have h₁ := label_mono φ hφ x (leOfHom f)
      have h₂ := label_mono φ hφ x (leOfHom g)
      rw [← Bool.decide_and, decide_eq_decide]
      omega
  naturality n k f := by
    refine ConcreteCategory.hom_ext _ _ fun x => functor_ext fun {i j} _ => ?_
    change decide (φ (vertexOf (D.map f x) i) = φ (vertexOf (D.map f x) j) ∧
      φ (vertexOf (D.map f x) i) % 2 = 0) = _
    rw [vertexOf_map, vertexOf_map]
    rfl

/-- An edge goes to the identity of `X` when its ends have the same even label. -/
theorem value_ofLabel (φ : D _⦋0⦌ → ℕ) (hφ : ∀ e : D _⦋1⦌, φ (D.δ 1 e) ≤ φ (D.δ 0 e))
    (e : D _⦋1⦌) : value ((ofLabel φ hφ).app _ e) =
      decide (φ (D.δ 1 e) = φ (D.δ 0 e) ∧ φ (D.δ 1 e) % 2 = 0) := by
  have h (i j : Fin 2) (h₁ : D.δ 1 e = vertexOf e i) (h₀ : D.δ 0 e = vertexOf e j) (f : i ⟶ j) :
      (((ofLabel φ hφ).app _ e).map f).1 =
        decide (φ (D.δ 1 e) = φ (D.δ 0 e) ∧ φ (D.δ 1 e) % 2 = 0) := by
    rw [h₁, h₀]
    rfl
  refine h 0 1 ?_ ?_ _
  · exact congrArg (fun f => D.map (Quiver.Hom.op f) e)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl)))
  · exact congrArg (fun f => D.map (Quiver.Hom.op f) e)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl)))

/-- The labelling of a composite. -/
theorem comp_ofLabel {E : SSet.{0}} (g : E ⟶ D) (φ : D _⦋0⦌ → ℕ)
    (hφ : ∀ e : D _⦋1⦌, φ (D.δ 1 e) ≤ φ (D.δ 0 e)) :
    g ≫ ofLabel φ hφ = ofLabel (fun x => φ (g.app _ x)) (fun e => by
      rw [δ_naturality_apply, δ_naturality_apply]; exact hφ _) := by
  refine hom_ext_value fun e => ?_
  rw [value_ofLabel, NatTrans.comp_app_apply, value_ofLabel, ← δ_naturality_apply,
    ← δ_naturality_apply]

/-- Two labellings give the same map when the same pairs of vertices have the same even label. -/
theorem ofLabel_congr {φ ψ : D _⦋0⦌ → ℕ} {hφ : ∀ e : D _⦋1⦌, φ (D.δ 1 e) ≤ φ (D.δ 0 e)}
    {hψ : ∀ e : D _⦋1⦌, ψ (D.δ 1 e) ≤ ψ (D.δ 0 e)}
    (h : ∀ x y, (φ x = φ y ∧ φ x % 2 = 0) ↔ (ψ x = ψ y ∧ ψ x % 2 = 0)) :
    ofLabel φ hφ = ofLabel ψ hψ :=
  hom_ext_value fun e => by
    rw [value_ofLabel, value_ofLabel, decide_eq_decide]
    exact h _ _

/-- A constant map is that of a constant labelling. -/
theorem const_eq_ofLabel (b : Bool) : (const (vertex b) : D ⟶ nerve Obj) =
    ofLabel (fun _ => if b then 0 else 1) fun _ => le_rfl :=
  hom_ext_value fun e => by
    rw [value_ofLabel]
    cases b <;> rfl

/-- Two labellings give the same map when they are functions of the same numbers, and the same pairs
of numbers have the same even label. -/
theorem ofLabel_congr_of {D : SSet.{0}} {φ ψ : D _⦋0⦌ → ℕ}
    {hφ : ∀ e : D _⦋1⦌, φ (D.δ 1 e) ≤ φ (D.δ 0 e)} {hψ : ∀ e : D _⦋1⦌, ψ (D.δ 1 e) ≤ ψ (D.δ 0 e)}
    {J : Type} (c : D _⦋0⦌ → J) (F G : J → ℕ) (hF : φ = fun x => F (c x))
    (hG : ψ = fun x => G (c x))
    (h : ∀ a b, (F a = F b ∧ F a % 2 = 0) ↔ (G a = G b ∧ G a % 2 = 0)) :
    ofLabel φ hφ = ofLabel ψ hψ := by
  subst hF hG
  exact ofLabel_congr fun x y => h (c x) (c y)

/-- The number of a vertex of a simplex. -/
def num {n : ℕ} (x : (Δ[n] : SSet.{0}) _⦋0⦌) : Fin (n + 1) := stdSimplex.obj₀Equiv x

/-- The numbers grow along the edges. -/
theorem num_le {n : ℕ} (e : (Δ[n] : SSet.{0}) _⦋1⦌) : num ((Δ[n] : SSet.{0}).δ 1 e) ≤
    num ((Δ[n] : SSet.{0}).δ 0 e) := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective e
  exact f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)

/-- The numbers of a vertex of a square. -/
def num₂ {m n : ℕ} (x : (Δ[m] ⊗ Δ[n] : SSet.{0}) _⦋0⦌) : Fin (m + 1) × Fin (n + 1) :=
  (num x.1, num x.2)

/-- The morphism `X ⟶ 0`. -/
def arrow : Δ[1] ⟶ nerve Obj := ofLabel (fun x => num x) num_le

/-- The square with the edges `X = X` and `X ⟶ 0`. -/
def extLabel : Δ[1] ⊗ Δ[1] ⟶ nerve Obj :=
  ofLabel (fun x => num x.1 * num x.2 : _ → ℕ) fun e => Nat.mul_le_mul (num_le e.1) (num_le e.2)

/-- The prism of `X ⟶ 0 ⟶ X`. -/
def thruLabel : Δ[1] ⊗ Δ[2] ⟶ nerve Obj :=
  ofLabel (fun x => num x.2 + num x.1 * (num x.2 / 2) : _ → ℕ) fun e => Nat.add_le_add (num_le e.2)
    (Nat.mul_le_mul (num_le e.1) (Nat.div_le_div_right (num_le e.2)))

/-- The maps from `X` to the corners of the square. -/
def genLabel : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve Obj :=
  ofLabel (fun x => num x.1.1 * num x.2 * (2 + num x.1.2) : _ → ℕ) fun e =>
    Nat.mul_le_mul (Nat.mul_le_mul (num_le e.1.1) (num_le e.2))
      (Nat.add_le_add_left (num_le e.1.2) _)

/-- The edge `X = X` of the square. -/
theorem ι₀_comp_extLabel : ι₀ ≫ extLabel = const (vertex true) := by
  rw [extLabel, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num (fun a => a * 0) (fun _ => 0) rfl rfl (by decide)

/-- The edge `X ⟶ 0` of the square. -/
theorem ι₁_comp_extLabel : ι₁ ≫ extLabel = arrow := by
  rw [extLabel, comp_ofLabel, arrow]
  exact ofLabel_congr_of num (fun a => a * 1) (fun a => a) rfl rfl (by decide)

/-- The other edge `X = X` of the square. -/
theorem src_comp_extLabel : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ extLabel =
    const (vertex true) := by
  rw [extLabel, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num (fun a => 0 * a) (fun _ => 0) rfl rfl (by decide)

/-- The other edge `X ⟶ 0` of the square. -/
theorem tgt_comp_extLabel :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ extLabel = arrow := by
  rw [extLabel, comp_ofLabel, arrow]
  exact ofLabel_congr_of num (fun a => 1 * a) (fun a => a) rfl rfl (by decide)

/-- The face of the prism that is constant in the first direction. -/
theorem δ_comp_thruLabel : (Δ[1] ◁ stdSimplex.δ 2) ≫ thruLabel = snd _ _ ≫ arrow := by
  rw [thruLabel, comp_ofLabel, arrow, comp_ofLabel]
  exact ofLabel_congr_of num₂
    (fun a => (2 : Fin 3).succAbove a.2 + a.1 * ((2 : Fin 3).succAbove a.2 / 2)) (fun a => a.2) rfl
    rfl (by decide)

/-- The edge of the prism over the last vertex. -/
theorem last_comp_thruLabel :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 2)) ≫ thruLabel = arrow := by
  rw [thruLabel, comp_ofLabel, arrow]
  exact ofLabel_congr_of num (fun a => 2 + a * (2 / 2)) (fun a => a) rfl rfl (by decide)

/-- The triangle of the prism with the identity of `0`. -/
theorem tgt_comp_thruLabel : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[2]) ≫ thruLabel =
    stdSimplex.σ 1 ≫ arrow := by
  rw [thruLabel, comp_ofLabel, arrow, comp_ofLabel]
  exact ofLabel_congr_of num (fun a => a + 1 * (a / 2)) (fun a => (1 : Fin 2).predAbove a) rfl rfl
    (by decide)

/-- The maps start at `X`. -/
theorem ι₀_comp_genLabel : ι₀ ≫ genLabel = const (vertex true) := by
  rw [genLabel, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num₂ (fun a => a.1 * 0 * (2 + a.2)) (fun _ => 0) rfl rfl (by decide)

/-- The map to the corner `(0, 0)` is the identity of `X`. -/
theorem corner_comp_genLabel : lift (const (X := Δ[1])
    (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ genLabel =
      const (vertex true) := by
  rw [genLabel, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num (fun a => 0 * a * (2 + 0)) (fun _ => 0) rfl rfl (by decide)

/-- The maps to the corners `(0, 1)` and `(1, 1)`. -/
theorem ι₁_comp_genLabel : (ι₁ ▷ Δ[1]) ≫ genLabel = extLabel := by
  rw [genLabel, comp_ofLabel, extLabel]
  exact ofLabel_congr_of num₂ (fun a => a.1 * a.2 * (2 + 1)) (fun a => a.1 * a.2) rfl rfl
    (by decide)

/-- The maps to the corners `(1, 0)` and `(1, 1)` go through `X ⟶ 0`. -/
theorem tgt_comp_genLabel :
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ▷ Δ[1]) ≫ genLabel =
      (Δ[1] ◁ stdSimplex.δ 1) ≫ thruLabel := by
  rw [genLabel, comp_ofLabel, thruLabel, comp_ofLabel]
  exact ofLabel_congr_of num₂ (fun a => 1 * a.2 * (2 + a.1))
    (fun a => (1 : Fin 3).succAbove a.2 + a.1 * ((1 : Fin 3).succAbove a.2 / 2)) rfl rfl (by decide)

/-- The edge of the square between the corners `(0, 1)` and `(1, 1)`. -/
theorem ι₁_comp_ι₁_comp_genLabel : ι₁ ≫ ι₁ ≫ genLabel = arrow := by
  rw [genLabel, comp_ofLabel, comp_ofLabel, arrow]
  exact ofLabel_congr_of num (fun a => a * 1 * (2 + 1)) (fun a => a) rfl rfl (by decide)

/-- The edge of the square between the corners `(1, 0)` and `(1, 1)`. -/
theorem tgt_comp_ι₁_comp_genLabel :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ ι₁ ≫ genLabel = arrow := by
  rw [genLabel, comp_ofLabel, comp_ofLabel, arrow]
  exact ofLabel_congr_of num (fun a => 1 * 1 * (2 + a)) (fun a => a) rfl rfl (by decide)

/-- The maps from `X` to the corners of the square with twice the edges `X = X` and `X ⟶ 0`. -/
def cornerLabel : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve Obj :=
  ofLabel (fun x => num x.1.1 * num x.2 * num x.1.2 : _ → ℕ) fun e =>
    Nat.mul_le_mul (Nat.mul_le_mul (num_le e.1.1) (num_le e.2)) (num_le e.1.2)

/-- The maps start at `X`. -/
theorem ι₀_comp_cornerLabel : ι₀ ≫ cornerLabel = const (vertex true) := by
  rw [cornerLabel, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num₂ (fun a => a.1 * 0 * a.2) (fun _ => 0) rfl rfl (by decide)

/-- The maps to the corners `(0, 0)` and `(1, 0)` are the identity of `X`. -/
theorem corner_comp_cornerLabel (i : Fin 2) : lift (const (X := Δ[1])
    (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ cornerLabel =
      const (vertex true) := by
  rw [cornerLabel, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num (fun a => i * a * 0) (fun _ => 0) rfl rfl (by decide +revert)

/-- The maps to the corners `(0, 1)` and `(1, 1)`. -/
theorem ι₁_comp_cornerLabel : (ι₁ ▷ Δ[1]) ≫ cornerLabel = extLabel := by
  rw [cornerLabel, comp_ofLabel, extLabel]
  exact ofLabel_congr_of num₂ (fun a => a.1 * a.2 * 1) (fun a => a.1 * a.2) rfl rfl (by decide)

/-- The maps to the corners `(1, 0)` and `(1, 1)`. -/
theorem tgt_comp_cornerLabel : (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ▷ Δ[1]) ≫
    cornerLabel = extLabel := by
  rw [cornerLabel, comp_ofLabel, extLabel]
  exact ofLabel_congr_of num₂ (fun a => 1 * a.2 * a.1) (fun a => a.1 * a.2) rfl rfl (by decide)

/-- The edge of the square between the corners `(0, 1)` and `(1, 1)`. -/
theorem ι₁_comp_ι₁_comp_cornerLabel : ι₁ ≫ ι₁ ≫ cornerLabel = arrow := by
  rw [cornerLabel, comp_ofLabel, comp_ofLabel, arrow]
  exact ofLabel_congr_of num (fun a => a * 1 * 1) (fun a => a) rfl rfl (by decide)

/-- The edge of the square between the corners `(1, 0)` and `(1, 1)`. -/
theorem tgt_comp_ι₁_comp_cornerLabel :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ ι₁ ≫ cornerLabel = arrow := by
  rw [cornerLabel, comp_ofLabel, comp_ofLabel, arrow]
  exact ofLabel_congr_of num (fun a => 1 * 1 * a) (fun a => a) rfl rfl (by decide)

/-- The edge of `X ⟶ 0`. -/
def zeroEdge : (nerve Obj) _⦋1⦌ := SSet.yonedaEquiv arrow

/-- The source of `X ⟶ 0`. -/
theorem δ_one_zeroEdge : (nerve Obj).δ 1 zeroEdge = vertex true := by
  refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
    (SSet.yonedaEquiv_const (vertex true)))
  rw [arrow, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num (fun a => (1 : Fin 2).succAbove a) (fun _ => 0) rfl rfl (by decide)

/-- The target of `X ⟶ 0`. -/
theorem δ_zero_zeroEdge : (nerve Obj).δ 0 zeroEdge = vertex false := by
  refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
    (SSet.yonedaEquiv_const (vertex false)))
  rw [arrow, comp_ofLabel, const_eq_ofLabel]
  exact ofLabel_congr_of num (fun a => (0 : Fin 2).succAbove a) (fun _ => 1) rfl rfl (by decide)

end ComplementaryLemmas.Retract
