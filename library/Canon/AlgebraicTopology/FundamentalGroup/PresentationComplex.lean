import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.PresentedGroup


open Real unitInterval

variable {G α β : Type*} [Group G]

abbrev CayleyGraph.Pre (G α : Type*) : Type _ := (Σ _ : G, Unit) ⊕ (Σ _ : G × α, I)

inductive CayleyGraph.Rel (s : α → G) : Pre G α → Pre G α → Prop
  | source (g : G) (a : α) : Rel s (.inr ⟨(g, a), 0⟩) (.inl ⟨g, ()⟩)
  | target (g : G) (a : α) : Rel s (.inr ⟨(g, a), 1⟩) (.inl ⟨g * s a, ()⟩)

def CayleyGraph (G : Type*) {α : Type*} [Group G] (s : α → G) : Type _ :=
  Quot (CayleyGraph.Rel s)

namespace CayleyGraph

variable (s : α → G)

instance : TopologicalSpace (CayleyGraph G s) := inferInstanceAs (TopologicalSpace (Quot _))

def vertex (g : G) : CayleyGraph G s := Quot.mk _ (.inl ⟨g, ()⟩)

def edgePoint (g : G) (a : α) (t : I) : CayleyGraph G s := Quot.mk _ (.inr ⟨(g, a), t⟩)

def preSMul (g : G) : Pre G α → Pre G α :=
  Sum.map (Sigma.map (g * ·) fun _ ↦ id) (Sigma.map (fun p ↦ (g * p.1, p.2)) fun _ ↦ id)

instance : MulAction G (CayleyGraph G s) where
  smul g := Quot.map (preSMul g) fun _ _ h ↦ by
    cases h with
    | source h a => exact .source _ _
    | target h a => have := Rel.target (s := s) (g * h) a; rw [mul_assoc] at this; exact this
  one_smul x := by
    induction x using Quot.ind; rename_i x
    exact congrArg (Quot.mk _) <| by
      rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp only [preSMul, one_mul, Prod.mk.eta, Sum.map_inl, Sum.map_inr, Sigma.map, id_eq]
  mul_smul g h x := by
    induction x using Quot.ind; rename_i x
    exact congrArg (Quot.mk _) <| by
      rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp only [preSMul, mul_assoc, Sum.map_inl, Sum.map_inr, Sigma.map, id_eq]

abbrev CellPre (β : Type*) : Type _ := CayleyGraph G s ⊕ (Σ _ : G × β, Metric.closedBall (0 : ℂ) 1)

inductive CellRel (r : β → List (α × Bool)) : CellPre s β → CellPre s β → Prop
  | fwd (g : G) (b : β) (i : Fin (r b).length) (a : α) (hi : (r b).get i = (a, true)) (t : I)
      (x : Metric.closedBall (0 : ℂ) 1)
      (hx : (x : ℂ) = Complex.exp (↑(2 * π * (((i : ℕ) + (t : ℝ)) / (r b).length)) * Complex.I)) :
      CellRel r (.inr ⟨(g, b), x⟩)
        (.inl (edgePoint s (g * FreeGroup.lift s (FreeGroup.mk ((r b).take i))) a t))
  | bwd (g : G) (b : β) (i : Fin (r b).length) (a : α) (hi : (r b).get i = (a, false)) (t : I)
      (x : Metric.closedBall (0 : ℂ) 1)
      (hx : (x : ℂ) = Complex.exp (↑(2 * π * (((i : ℕ) + (t : ℝ)) / (r b).length)) * Complex.I)) :
      CellRel r (.inr ⟨(g, b), x⟩)
        (.inl (edgePoint s (g * FreeGroup.lift s (FreeGroup.mk ((r b).take i)) * (s a)⁻¹) a (σ t)))
  | nil (g : G) (b : β) (hb : r b = []) (x : Metric.closedBall (0 : ℂ) 1) (hx : ‖(x : ℂ)‖ = 1) :
      CellRel r (.inr ⟨(g, b), x⟩) (.inl (vertex s g))

variable (r : β → List (α × Bool))

def WithCells : Type _ := Quot (CellRel s r)

instance : TopologicalSpace (WithCells s r) := inferInstanceAs (TopologicalSpace (Quot _))

def cellPreSMul (g : G) : CellPre s β → CellPre s β :=
  Sum.map (g • ·) (Sigma.map (fun p ↦ (g * p.1, p.2)) fun _ ↦ id)

instance : MulAction G (WithCells s r) where
  smul g := Quot.map (cellPreSMul s g) fun _ _ h ↦ by
    cases h with
    | fwd h b i a hi t x hx =>
      have := CellRel.fwd (s := s) (r := r) (g * h) b i a hi t x hx; rw [mul_assoc] at this
      exact this
    | bwd h b i a hi t x hx =>
      have := CellRel.bwd (s := s) (r := r) (g * h) b i a hi t x hx
      rw [mul_assoc g h, mul_assoc g] at this; exact this
    | nil h b hb x hx => exact CellRel.nil (g * h) b hb x hx
  one_smul x := by
    induction x using Quot.ind; rename_i x
    exact congrArg (Quot.mk _) <| by
      rcases x with x | ⟨_, _⟩ <;>
        simp only [cellPreSMul, one_smul, one_mul, Prod.mk.eta, Sum.map_inl, Sum.map_inr,
          Sigma.map, id_eq]
  mul_smul g h x := by
    induction x using Quot.ind; rename_i x
    exact congrArg (Quot.mk _) <| by
      rcases x with x | ⟨_, _⟩ <;>
        simp only [cellPreSMul, mul_smul, mul_assoc, Sum.map_inl, Sum.map_inr, Sigma.map, id_eq]

end CayleyGraph

abbrev PresentationComplex (r : β → List (α × Bool)) : Type _ :=
  CayleyGraph.WithCells (G := Unit) (fun _ : α ↦ ()) r

abbrev CayleyComplex (r : β → List (α × Bool)) : Type _ :=
  CayleyGraph.WithCells (PresentedGroup.of (rels := Set.range (FreeGroup.mk ∘ r))) r

noncomputable def standardTorusEmbedding (p : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + (p.2 : ℂ).re) * (p.1 : ℂ).re, (2 + (p.2 : ℂ).re) * (p.1 : ℂ).im, (p.2 : ℂ).im]

noncomputable def torusKnot (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n) (_hmn : m.Coprime n) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range fun z : Circle ↦ standardTorusEmbedding (z ^ m, z ^ n)

inductive TorusKnotSpine.Rel (m n : ℕ) : Circle × I → Circle × I → Prop
  | zero (z : Circle) : Rel m n (z, 0) (Circle.exp (2 * π / m) * z, 0)
  | one (z : Circle) : Rel m n (z, 1) (Circle.exp (2 * π / n) * z, 1)

def TorusKnotSpine (m n : ℕ) : Type := Quot (TorusKnotSpine.Rel m n)

instance (m n : ℕ) : TopologicalSpace (TorusKnotSpine m n) :=
  inferInstanceAs (TopologicalSpace (Quot _))
