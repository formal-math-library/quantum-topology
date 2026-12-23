import Canon.AlgebraicTopology.InstantonFloer.Cube.Moduli
import Canon.AlgebraicTopology.InstantonFloer.Cube.SignFunction
import Mathlib.Algebra.Ring.NegOnePow


open Set DirectSum

namespace InstantonFloer

variable {M : OrientedThreeManifold} {N n : ℕ}

/-- The sign-adjusted maps `f_vu = (-1)^{s(v,u)} m_vu` of a family of homomorphisms
`m_vu : C_v → C_u` between abelian groups indexed by the points of `ℤ^N`, where `s(v, u)` is the
sign function `InstantonFloer.signFunction`.  In the source the `m_vu` are the maps `m̆_vu` that
count the points of the zero-dimensional moduli spaces over the cube of resolutions; for
`v = u` the sign is `(-1)^{∑ v_i}`.

See more: kronheimer-mrowka-unknot-detector p.89
See more: kronheimer-mrowka-unknot-detector p.89
Convention: the source defines `f_vu` for the pairs with `v ≥ u` and all `v_i - u_i` in `{0, 1}`, from the maps `m̆_vu` of the moduli spaces; here the same formula is applied to any family of homomorphisms and to every pair `(v, u)`. -/
def signAdjustedCubeMap {Cc : (Fin N → ℤ) → Type} [∀ w, AddCommGroup (Cc w)]
    (m : ∀ v u, Cc v →+ Cc u) (v u : Fin N → ℤ) : Cc v →+ Cc u :=
  ((signFunction v u).negOnePow : ℤ) • m v u

abbrev FullCubeComplexGroup (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] : Type :=
  CubeComplexGroup Cc 1 0

noncomputable def fullCubeDifferential (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (m : ∀ v u, Cc v →+ Cc u) : FullCubeComplexGroup Cc →+ FullCubeComplexGroup Cc :=
  cubeComplexMap Cc (signAdjustedCubeMap m) 1 0

abbrev CubeBlock (Cc : (Fin (n + 1) → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] (i : ℤ) : Type :=
  CubeComplexGroup (fun v'' => Cc (Fin.snoc (α := fun _ => ℤ) v'' i)) 1 0

noncomputable def cubeBlockMap (Cc : (Fin (n + 1) → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (f : ∀ v u, Cc v →+ Cc u) (i j : ℤ) : CubeBlock Cc i →+ CubeBlock Cc j :=
  toAddMonoid fun v'' => ∑ u'' ∈ Finset.univ.filter (fun u'' : Finset.Icc (0 : Fin n → ℤ) 1 =>
      (∀ k, u''.1 k ≤ v''.1 k) ∧ j ≤ i),
    (of (fun w : Finset.Icc (0 : Fin n → ℤ) 1 => Cc (Fin.snoc (α := fun _ => ℤ) w.1 j)) u'').comp
      (f _ _)

def cubeChain (v u : Fin N → ℤ) (k : ℕ) : Fin N → ℤ := fun i => max (u i) (v i - k)

def CubeSaddleData.composedSurface {C : CubeOfResolutions M N} (D : CubeSaddleData C)
    (v u : Fin N → ℤ) : Set (ℝ × M.Y) :=
  ⋃ k ∈ Finset.range (max (Finset.univ.sup fun i => (v i - u i).toNat) 1),
    (fun x : ℝ × M.Y => ((k : ℝ) + x.1, x.2)) ''
      D.edgeSurface (cubeChain v u k) (cubeChain v u (k + 1))

def orderedCubeParameters (v u : Fin N → ℤ) : Set ((Σ i, Fin (v i - u i).toNat) → ℝ) :=
  {τ | ∀ i (m m' : Fin (v i - u i).toNat), m.1 + 1 = m'.1 → 1 + τ ⟨i, m⟩ ≤ τ ⟨i, m'⟩}

def extendedCubeParameters (v u : Fin (n + 1) → ℤ) :
    Set (((Σ i, Fin (v i - u i).toNat) → ℝ) × ℝ) :=
  {p | p.1 ∈ orderedCubeParameters v u ∧ (p.2 = 0 ∨ p.2 < 0 ∧
    ∃ h : v (Fin.last n) - u (Fin.last n) = 2,
      p.1 ⟨Fin.last n, ⟨1, by omega⟩⟩ = 1 + p.1 ⟨Fin.last n, ⟨0, by omega⟩⟩)}

def normalizedExtendedCubeParameters (v u : Fin (n + 1) → ℤ) :
    Set (((Σ i, Fin (v i - u i).toNat) → ℝ) × ℝ) :=
  {p | p ∈ extendedCubeParameters v u ∧ ∑ k, p.1 k = 0}

def sphereFaceParameters (w u : Fin (n + 1) → ℤ) : Set ((Σ i, Fin (w i - u i).toNat) → ℝ) :=
  {τ | τ ∈ orderedCubeParameters w u ∧ ∑ k, τ k = 0 ∧ ∃ h : w (Fin.last n) - u (Fin.last n) = 2,
    τ ⟨Fin.last n, ⟨1, by omega⟩⟩ = 1 + τ ⟨Fin.last n, ⟨0, by omega⟩⟩}

def CubeBoundaryFace (w u : Fin (n + 1) → ℤ) : Type :=
  (Σ v : {v // u < v ∧ v < w}, normalizedExtendedCubeParameters w v.1 ×
    normalizedExtendedCubeParameters v.1 u) ⊕ sphereFaceParameters w u

noncomputable def extendedBrokenCoordinates {k : ℕ} (w u : Fin N → ℤ)
    (σ : Fin (k + 1) → Fin N → ℤ)
    (τ : ∀ j : Fin k, (Σ i, Fin (σ j.castSucc i - σ j.succ i).toNat) → ℝ)
    (a b : Σ i, Fin (w i - u i).toNat) : EReal :=
  let blk := fun a : Σ i, Fin (w i - u i).toNat =>
    (Finset.univ.filter fun j : Fin k => w a.1 - σ j.succ a.1 ≤ ((a.2 : ℕ) : ℤ)).card
  let flat := fun a : Σ i, Fin (w i - u i).toNat => ∑ j : Fin k,
    if h : w a.1 - σ j.castSucc a.1 ≤ ((a.2 : ℕ) : ℤ) ∧ ((a.2 : ℕ) : ℤ) < w a.1 - σ j.succ a.1
    then τ j ⟨a.1, ⟨(((a.2 : ℕ) : ℤ) - (w a.1 - σ j.castSucc a.1)).toNat, by omega⟩⟩ else 0
  if blk a = blk b then ((flat a - flat b : ℝ) : EReal) else if blk a < blk b then ⊥ else ⊤

def compactExtendedCubeParameters (w u : Fin (n + 1) → ℤ) :
    Set (((Σ i, Fin (w i - u i).toNat) → (Σ i, Fin (w i - u i).toNat) → EReal) × EReal) :=
  {d | ∃ (k : ℕ) (σ : Fin (k + 2) → Fin (n + 1) → ℤ)
    (p : ∀ j : Fin (k + 1), ((Σ i, Fin (σ j.castSucc i - σ j.succ i).toNat) → ℝ) × ℝ),
    σ 0 = w ∧ σ (Fin.last _) = u ∧ (∀ j : Fin (k + 1), σ j.succ ≤ σ j.castSucc) ∧
    (∀ j, p j ∈ normalizedExtendedCubeParameters (σ j.castSucc) (σ j.succ)) ∧
    d.1 = extendedBrokenCoordinates w u σ (fun j => (p j).1) ∧
    (d.2 = ((∑ j, (p j).2 : ℝ) : EReal) ∨ d.2 = ⊥ ∧ (∀ j, (p j).2 = 0) ∧
      ∃ j, (p j).1 ∈ sphereFaceParameters (σ j.castSucc) (σ j.succ))}

noncomputable def cubeBoundaryFaceMap (w u : Fin (n + 1) → ℤ) (h : u ≤ w) :
    CubeBoundaryFace w u → compactExtendedCubeParameters w u
  | .inl ⟨v, x, y⟩ =>
    ⟨(_, ((x.1.2 + y.1.2 : ℝ) : EReal)),
      1, ![w, v.1, u], Fin.cons x.1 (Fin.cons y.1 finZeroElim), rfl, rfl,
      fun j => by
        fin_cases j <;> first | exact v.2.2.le | exact v.2.1.le | exact v.2.2 | exact v.2.1,
      fun j => by fin_cases j; exacts [x.2, y.2], rfl,
      Or.inl (by rw [Fin.sum_univ_two]; rfl)⟩
  | .inr τ =>
    ⟨(_, ⊥), 0, ![w, u], Fin.cons (τ.1, 0) finZeroElim, rfl, rfl,
      fun j => by fin_cases j; exact h,
      fun j => by
        fin_cases j
        obtain ⟨h₁, h₂, -⟩ := τ.2 <;>
          first | exact ⟨⟨h₁, Or.inl rfl⟩, h₂⟩ | exact ⟨h₁, Or.inl rfl⟩, rfl,
      Or.inr ⟨rfl, fun j => by fin_cases j; rfl, 0, τ.2⟩⟩

def mobiusRel (p q : ℝ × Icc (-1 : ℝ) 1) : Prop := q.1 = p.1 + 1 ∧ (q.2 : ℝ) = -p.2

abbrev MobiusBand : Type := Quot mobiusRel

def CubeSaddleData.twistedRectangle {C : CubeOfResolutions M 1} (D : CubeSaddleData C)
    (v u : Fin 1 → ℤ) : Set M.Y :=
  Prod.snd '' (D.edgeSurface v u ∩ univ ×ˢ (C.ball 0 '' Metric.ball 0 1))

def CubeSaddleData.mobiusArc {C : CubeOfResolutions M 1} (D : CubeSaddleData C) : Set M.Y :=
  closure ((D.twistedRectangle ![2] ![1] ∩ D.twistedRectangle ![1] ![0]) \ C.linkAt ![1])

noncomputable def cubeHomotopy (Cc : (Fin (n + 1) → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (j : ∀ v u, Cc v →+ Cc u) (i : ℤ) : CubeBlock Cc i →+ CubeBlock Cc (i - 2) :=
  cubeBlockMap Cc j i (i - 2)

def cubeHomotopyComponent (v u : Fin N → ℤ) {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀]
    {Λ₁ : Cr₁ → Type} {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ α, InvolutiveNeg (Λ₀ α)]
    (pts : Cr₁ → Cr₀ → Type) [Fintype (Σ β α, pts β α)] (e : ∀ β α, pts β α → Λ₁ β ≃ Λ₀ α)
    (he : ∀ β α p o, e β α p (-o) = -e β α p o) : FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  ((signFunction v u).negOnePow : ℤ) • cubeMap pts e he

end InstantonFloer
