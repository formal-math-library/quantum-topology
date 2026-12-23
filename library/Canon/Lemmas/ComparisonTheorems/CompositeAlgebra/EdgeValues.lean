import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.StructuredArrowDescent

/-!
# Values of the edges of the nerve of the simplex category

An edge of `N(Δᵒᵖ)` is given by a map of finite ordinals.  We record the values of this map as a
relation between natural numbers, so that edges with different ends can be compared.  Diagrams of
active edges have homotopies to constant diagrams with prescribed values.

## Main results

* `ComparisonTheorems.CompositeAlgebra.Sends`
* `ComparisonTheorems.CompositeAlgebra.edge_ext`
* `ComparisonTheorems.CompositeAlgebra.exists_active_cylinder`
* `ComparisonTheorems.CompositeAlgebra.exists_cut_cylinder`
-/

universe v w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

/-! ### Homotopies to constant diagrams -/

/-- A cocone of a diagram in the nerve of a category, given by morphisms that are natural along the
edges, is a homotopy to a constant diagram. -/
theorem exists_cylinder_const {D : Type (max v w)} [Category.{v} D] {L : SSet.{max v w}}
    (f : L ⟶ nerve D) (x : D) (θ : ∀ l : L _⦋0⦌, nerveEquiv (f.app _ l) ⟶ x)
    (hθ : ∀ {l l' : L _⦋0⦌} (y : Edge l l'), nerve.homEquiv (y.map f) ≫ θ l' = θ l) :
    ∃ c : L ⊗ Δ[1] ⟶ nerve D, ι₀ ≫ c = f ∧ ι₁ ≫ c = const (nerveEquiv.symm x) ∧
      ∀ l, SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c) = ComposableArrows.mk₁ (θ l) := by
  obtain ⟨c, h₀, h₁, hc⟩ := exists_cylinder_of_natural f (const (nerveEquiv.symm x)) θ
    fun {l l'} y => by
      have hc : nerve.homEquiv (y.map (const (nerveEquiv.symm x) : L ⟶ nerve D)) = 𝟙 x := by
        refine Eq.trans (congrArg nerve.homEquiv (Edge.ext ?_)) (nerve.homEquiv_id _)
        exact (const_app_one (A := L) (K := nerve D) (nerveEquiv.symm x) _).trans
          (Edge.id_edge _).symm
      exact (hθ y).trans ((Category.comp_id _).symm.trans (congrArg (θ l ≫ ·) hc.symm))
  refine ⟨c, h₀, h₁, fun l => ?_⟩
  rw [component_eq_app_σ]
  refine Eq.trans ?_ (congrArg ComposableArrows.mk₁ (hc l))
  exact ((nerve.mk₁_homEquiv_apply (componentEdge c h₀ h₁ l)).trans
    (ComposableArrows.mk₁_hom _)).symm

variable {n : ℕ} {L : SSet.{u}}

/-- An edge of `N((Δⁿ)ᵒᵖ)` is given by its morphism. -/
theorem edge_eq_mk₁ {x y : (NDelta.{u} n) _⦋0⦌} (e : Edge x y) :
    e.edge = ComposableArrows.mk₁ (nerve.homEquiv (C := (DeltaN.{u} n)ᵒᵖ) e) :=
  (congrArg Edge.edge ((nerve.homEquiv (C := (DeltaN.{u} n)ᵒᵖ)).symm_apply_apply e)).symm

/-- The morphism of an active edge is active. -/
theorem isActive_homEquiv {x y : (NDelta.{u} n) _⦋0⦌} (e : Edge x y)
    (he : NDelta.IsActiveEdge e.edge) :
    DeltaN.IsActive (nerve.homEquiv (C := (DeltaN.{u} n)ᵒᵖ) e).unop := by
  rw [edge_eq_mk₁ e] at he
  exact he

/-- A diagram of active edges has an active homotopy to the corolla. -/
theorem exists_active_cylinder (f : L ⟶ NDelta.{u} n)
    (hf : ∀ y : L _⦋1⦌, NDelta.IsActiveEdge (f.app _ y)) :
    ∃ c : L ⊗ Δ[1] ⟶ NDelta.{u} n, ι₀ ≫ c = f ∧ ι₁ ≫ c = const (NDelta.corolla n) ∧
      ∀ l, NDelta.IsActiveEdge (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) := by
  obtain ⟨c, h₀, h₁, hc⟩ := exists_cylinder_const (D := (DeltaN.{u} n)ᵒᵖ) f
    (op (DeltaN.corolla n)) (fun l => Quiver.Hom.op
      (fun k => SimplexCategory.mkOfLe 0 (Fin.last _) (Fin.zero_le _) :
        DeltaN.corolla n ⟶ (nerveEquiv (f.app _ l)).unop)) fun {l l'} y => by
      have h := isActive_homEquiv (y.map f) (hf y.edge)
      refine Quiver.Hom.unop_inj (funext fun k => ?_)
      ext i
      fin_cases i
      · exact congrArg Fin.val (h k).1
      · exact congrArg Fin.val (h k).2
  exact ⟨c, h₀, h₁, fun l => (congrArg NDelta.IsActiveEdge (hc l)).mpr fun k => ⟨rfl, rfl⟩⟩

/-! ### Values -/

/-- The largest element of the finite ordinal that a vertex of `N(Δᵒᵖ)` is given by. -/
def size (v : (NDelta.{u} 1) _⦋0⦌) : ℕ :=
  ((nerveEquiv v).unop.shape 0).len

/-- The map of finite ordinals that an edge of `N(Δᵒᵖ)` is given by sends `i` to `j`. -/
def Sends (e : (NDelta.{u} 1) _⦋1⦌) (i j : ℕ) : Prop :=
  ∃ x : Fin (((ComposableArrows.right e).unop.shape 0).len + 1),
    (x : ℕ) = i ∧ (((ComposableArrows.hom e).unop 0).toOrderHom x : ℕ) = j

/-- The map of an edge has a value at each element of its source. -/
theorem exists_sends {e : (NDelta.{u} 1) _⦋1⦌} {i : ℕ} (hi : i ≤ size ((NDelta.{u} 1).δ 0 e)) :
    ∃ j, Sends e i j :=
  ⟨_, ⟨i, Nat.lt_succ_of_le hi⟩, rfl, rfl⟩

/-- The value of the map of an edge is an element of its target. -/
theorem Sends.le {e : (NDelta.{u} 1) _⦋1⦌} {i j : ℕ} (h : Sends e i j) :
    j ≤ size ((NDelta.{u} 1).δ 1 e) := by
  obtain ⟨x, -, rfl⟩ := h
  exact Nat.le_of_lt_succ (Fin.is_lt _)

/-- The value of the map of an edge is unique. -/
theorem Sends.unique {e : (NDelta.{u} 1) _⦋1⦌} {i j j' : ℕ} (h : Sends e i j)
    (h' : Sends e i j') : j = j' := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  rw [Fin.ext hy]

/-- The values of the long edge of a triangle are the composites of the values of the other two. -/
theorem Sends.comp {σ : (NDelta.{u} 1) _⦋2⦌} {i j m : ℕ} (h₀ : Sends ((NDelta.{u} 1).δ 0 σ) i j)
    (h₂ : Sends ((NDelta.{u} 1).δ 2 σ) j m) : Sends ((NDelta.{u} 1).δ 1 σ) i m := by
  obtain ⟨X, Y, Z, f, g, rfl⟩ := ComposableArrows.mk₂_surjective σ
  obtain ⟨x, rfl, rfl⟩ := h₀
  obtain ⟨y, hy, rfl⟩ := h₂
  refine ⟨x, rfl, ?_⟩
  obtain rfl := Fin.ext hy
  rfl

/-- The map of an active edge keeps the first element. -/
theorem sends_zero {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsActiveEdge e) : Sends e 0 0 :=
  ⟨0, rfl, congrArg Fin.val (he 0).1⟩

/-- The map of an active edge keeps the last element. -/
theorem sends_size {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsActiveEdge e) :
    Sends e (size ((NDelta.{u} 1).δ 0 e)) (size ((NDelta.{u} 1).δ 1 e)) :=
  ⟨Fin.last _, rfl, congrArg Fin.val (he 0).2⟩

/-- Edges into the corolla are equal if their maps have the same values. -/
theorem edge_ext {e e' : (NDelta.{u} 1) _⦋1⦌} (h₁ : (NDelta.{u} 1).δ 1 e = (NDelta.{u} 1).δ 1 e')
    (h : (NDelta.{u} 1).δ 0 e = NDelta.corolla 1) (h' : (NDelta.{u} 1).δ 0 e' = NDelta.corolla 1)
    {i j : ℕ} (hi : Sends e 0 i) (hi' : Sends e' 0 i) (hj : Sends e 1 j) (hj' : Sends e' 1 j) :
    e = e' := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨X', Y', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : X = X' := congrArg (fun z : (NDelta.{u} 1) _⦋0⦌ => z.left) h₁
  obtain rfl : Y = op (DeltaN.corolla 1) := congrArg (fun z : (NDelta.{u} 1) _⦋0⦌ => z.left) h
  obtain rfl : Y' = op (DeltaN.corolla 1) := congrArg (fun z : (NDelta.{u} 1) _⦋0⦌ => z.left) h'
  suffices f = f' by rw [this]
  have key : ∀ (x : Fin 2) (m : ℕ), Sends (ComposableArrows.mk₁ f) x m →
      Sends (ComposableArrows.mk₁ f') x m →
        ((f.unop 0).toOrderHom x : ℕ) = (f'.unop 0).toOrderHom x := by
    rintro x m ⟨y, hy, hm⟩ ⟨y', hy', hm'⟩
    obtain rfl : y = x := Fin.ext hy
    obtain rfl : y' = y := Fin.ext hy'
    exact hm.trans hm'.symm
  apply Quiver.Hom.unop_inj
  funext k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  ext x
  fin_cases x
  · exact key 0 i hi hi'
  · exact key 1 j hj hj'

/-- A diagram of active edges with a chosen value in each ordinal, which the edges keep, has a
homotopy to `[2]` that sends the middle element to the chosen value and keeps the ends. -/
theorem exists_cut_cylinder (f : L ⟶ NDelta.{u} 1)
    (hf : ∀ y : L _⦋1⦌, NDelta.IsActiveEdge (f.app _ y)) (i : L _⦋0⦌ → ℕ)
    (hi : ∀ l, i l ≤ size (f.app _ l))
    (hy : ∀ y : L _⦋1⦌, Sends (f.app _ y) (i (L.δ 0 y)) (i (L.δ 1 y))) :
    ∃ c : L ⊗ Δ[1] ⟶ NDelta.{u} 1, ι₀ ≫ c = f ∧ ι₁ ≫ c = const (NDelta.pt DeltaN.two) ∧
      ∀ l, Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) 0 0 ∧
        Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) 1 (i l) ∧
          Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) 2 (size (f.app _ l)) := by
  let x : ∀ (l : L _⦋0⦌) (k : Fin 1), Fin (((nerveEquiv (f.app _ l)).unop.shape k).len + 1) :=
    fun l k => ⟨i l, Nat.lt_succ_of_le (Subsingleton.elim 0 k ▸ hi l)⟩
  obtain ⟨c, h₀, h₁, hc⟩ := exists_cylinder_const (D := (DeltaN.{u} 1)ᵒᵖ) f
    (op (DeltaN.of DeltaN.two)) (fun l => Quiver.Hom.op
      (fun k => SimplexCategory.mkOfLeComp 0 (x l k) (Fin.last _) (Fin.zero_le _) (Fin.le_last _) :
        DeltaN.of DeltaN.two ⟶ (nerveEquiv (f.app _ l)).unop)) fun {l l'} y => by
      have h := isActive_homEquiv (y.map f) (hf y.edge)
      refine Quiver.Hom.unop_inj (funext fun k => ?_)
      obtain rfl : k = 0 := Subsingleton.elim _ _
      ext j
      fin_cases j
      · exact congrArg Fin.val (h 0).1
      · have hk := hy y.edge
        rw [show f.app _ y.edge = _ from edge_eq_mk₁ (y.map f)] at hk
        obtain ⟨z, hz, hz'⟩ := hk
        obtain rfl : z = x l' 0 := Fin.ext (hz.trans (congrArg i y.tgt_eq))
        exact hz'.trans (congrArg i y.src_eq)
      · exact congrArg Fin.val (h 0).2
  have key : ∀ l i j, Sends (ComposableArrows.mk₁ _) i j →
      Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) i j := fun l i j h =>
    (congrArg (fun e => Sends e i j) (hc l)).mpr h
  exact ⟨c, h₀, h₁, fun l => ⟨key l _ _ ⟨(0 : Fin 3), rfl, rfl⟩,
    key l _ _ ⟨(1 : Fin 3), rfl, rfl⟩, key l _ _ ⟨(2 : Fin 3), rfl, rfl⟩⟩⟩

end ComparisonTheorems.CompositeAlgebra
