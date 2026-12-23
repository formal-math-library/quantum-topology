import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode


open Complex

noncomputable section

namespace HoneycombLattice

abbrev Vertex (L M : ℕ) : Type := (ZMod L × ZMod M) × Fin 2

abbrev Link (L M : ℕ) : Type := (ZMod L × ZMod M) × Fin 3

variable {L M : ℕ}

def linkShift (α : Fin 3) : ZMod L × ZMod M := ![-(1, 0), -(0, 1), 0] α

def evenEnd (e : Link L M) : Vertex L M := (e.1, 0)

def oddEnd (e : Link L M) : Vertex L M := (e.1 + linkShift e.2, 1)

def linkEnds (e : Link L M) : Sym2 (Vertex L M) := s(evenEnd e, oddEnd e)

def plaquetteVertex (p : ZMod L × ZMod M) : Fin 6 → Vertex L M :=
  ![(p, 0), (p, 1), (p + (1, 0), 0), (p + (1, 0) - (0, 1), 1), (p + (1, 0) - (0, 1), 0),
    (p - (0, 1), 1)]

def plaquetteLink (p : ZMod L × ZMod M) : Fin 6 → Link L M :=
  ![(p, 2), (p + (1, 0), 0), (p + (1, 0), 1), (p + (1, 0) - (0, 1), 2), (p + (1, 0) - (0, 1), 0),
    (p, 1)]

def plaquetteBoundary (p : ZMod L × ZMod M) : Multiset (Link L M) := ↑(List.ofFn (plaquetteLink p))

def flux (u : Z2GaugeField (Link L M)) (p : ZMod L × ZMod M) : ℤˣ :=
  ((plaquetteBoundary p).map u).prod

def bondPoly (e : Link L M) : FreeAlgebra ℂ (Vertex L M × Fin 3) :=
  FreeAlgebra.ι ℂ (evenEnd e, e.2) * FreeAlgebra.ι ℂ (oddEnd e, e.2)

variable [NeZero L] [NeZero M]

def hamiltonianPoly (J : Fin 3 → ℝ) : FreeAlgebra ℂ (Vertex L M × Fin 3) :=
  -∑ e : Link L M, ((J e.2 : ℝ) : ℂ) • bondPoly e

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (S : MajoranaSpinRep (Vertex L M) κ)

def bondVariable (j k : Vertex L M) (α : Fin 3) : Matrix κ κ ℂ := I • (S.b j α * S.b k α)

def linkVariable (e : Link L M) : Matrix κ κ ℂ := bondVariable S (evenEnd e) (oddEnd e) e.2

def fluxOperator (p : ZMod L × ZMod M) : Matrix κ κ ℂ :=
  (List.ofFn fun i => linkVariable S (plaquetteLink p i)).prod

end HoneycombLattice

end
