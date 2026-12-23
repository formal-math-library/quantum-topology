import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian

open Matrix

namespace LocalHamiltonianFurtherChecks

variable {V P E : Type*} [Fintype E] [DecidableEq E]

/-- The flip pattern of the star operator `A_v = ∏_{j ∈ star(v)} σ^x_j` for stars
`star : V → Multiset E`: the product over the star of `v`, with multiplicity, of the fields that are
`-1` on one edge and `1` elsewhere.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
def starFieldOf (star : V → Multiset E) (v : V) : Z2GaugeField E :=
  ((star v).map fun j => Pi.mulSingle j (-1)).prod

/-- The star operator `A_v = ∏_{j ∈ star(v)} σ^x_j` for stars `star : V → Multiset E`:
`A_v |s⟩ = |s · starFieldOf star v⟩`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
def starOperatorOf (star : V → Multiset E) (v : V) :
    Matrix (Z2GaugeField E) (Z2GaugeField E) ℂ :=
  Matrix.of fun σ τ => if σ = τ * starFieldOf star v then 1 else 0

/-- The plaquette operator `B_p = ∏_{j ∈ ∂p} σ^z_j` for plaquette boundaries
`bd : P → Multiset E`, diagonal: `B_p |s⟩ = w_p(s) |s⟩` with `w_p` the product
of the signs of `s` on `bd p`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
def plaquetteOperatorOf (bd : P → Multiset E) (p : P) :
    Matrix (Z2GaugeField E) (Z2GaugeField E) ℂ :=
  Matrix.diagonal fun s => (((((bd p).map s).prod : ℤˣ) : ℤ) : ℂ)

/-- The e-particles (electric charges) of a state `ψ ≠ 0` for stars `star : V → Multiset E`: the
vertices `v` with `A_v ψ = -ψ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
def chargesOf (star : V → Multiset E) (ψ : Z2GaugeField E → ℂ) : Set V :=
  {v | ψ ≠ 0 ∧ starOperatorOf star v *ᵥ ψ = -ψ}

/-- The m-particles (magnetic vortices) of a state `ψ ≠ 0` for plaquette boundaries
`bd : P → Multiset E`: the plaquettes `p` with `B_p ψ = -ψ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
def vorticesOf (bd : P → Multiset E) (ψ : Z2GaugeField E → ℂ) : Set P :=
  {p | ψ ≠ 0 ∧ plaquetteOperatorOf bd p *ᵥ ψ = -ψ}

/-- The star of the vertex `v` of the `L × M` torus: its right, up, left and down edges, with
multiplicity, in the order of `SquareLattice.starField`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
def torusStar {L M : ℕ} (v : ZMod L × ZMod M) : Multiset (SquareLattice.Edge L M) :=
  {(v, 0), (v, 1), (v - (1, 0), 0), (v - (0, 1), 1)}

/-- On the torus the general flip pattern at `torusStar` is `SquareLattice.starField`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem starFieldOf_torusStar {L M : ℕ} (v : ZMod L × ZMod M) :
    starFieldOf torusStar v = SquareLattice.starField v := by
  simp only [starFieldOf, torusStar, Fin.isValue, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, SquareLattice.starField,
    mul_assoc]

/-- On the torus the general star operator at `torusStar` is `SquareLattice.starOperator`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem starOperatorOf_torusStar {L M : ℕ} [NeZero L] [NeZero M] (v : ZMod L × ZMod M) :
    starOperatorOf torusStar v = SquareLattice.starOperator v := by
  rw [starOperatorOf, starFieldOf_torusStar]
  rfl

/-- On the torus the general plaquette operator at `plaquetteBoundary` is
`SquareLattice.plaquetteOperator`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem plaquetteOperatorOf_plaquetteBoundary {L M : ℕ} [NeZero L] [NeZero M]
    (p : ZMod L × ZMod M) :
    plaquetteOperatorOf SquareLattice.plaquetteBoundary p = SquareLattice.plaquetteOperator p :=
  rfl

/-- The torus as an instance: `SquareLattice.electricCharges ψ` are the general charges
`chargesOf` at the torus stars `torusStar`, for every state `ψ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem electricCharges_eq_chargesOf_torusStar {L M : ℕ} [NeZero L] [NeZero M]
    (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ) :
    SquareLattice.electricCharges ψ = chargesOf torusStar ψ := by
  ext v
  simp only [SquareLattice.electricCharges, chargesOf, starOperatorOf_torusStar, Set.mem_ofPred_eq]

/-- The torus as an instance: `SquareLattice.magneticVortices ψ` are the general vortices
`vorticesOf` at the torus plaquette boundaries `SquareLattice.plaquetteBoundary`, for every state
`ψ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem magneticVortices_eq_vorticesOf_plaquetteBoundary {L M : ℕ} [NeZero L] [NeZero M]
    (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ) :
    SquareLattice.magneticVortices ψ = vorticesOf SquareLattice.plaquetteBoundary ψ := by
  ext p
  simp only [SquareLattice.magneticVortices, vorticesOf, plaquetteOperatorOf_plaquetteBoundary,
    Set.mem_ofPred_eq]

/-- The general star operator acts on a state by translating its argument:
`(A_v φ)(σ) = φ(σ · (starFieldOf star v)⁻¹)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem starOperatorOf_mulVec (star : V → Multiset E) (v : V) (φ : Z2GaugeField E → ℂ) :
    starOperatorOf star v *ᵥ φ = fun σ => φ (σ * (starFieldOf star v)⁻¹) := by
  ext σ
  have h : ∀ τ : Z2GaugeField E,
      (σ = τ * starFieldOf star v) ↔ (σ * (starFieldOf star v)⁻¹ = τ) :=
    fun τ => mul_inv_eq_iff_eq_mul.symm
  simp only [starOperatorOf, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul, h,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Off the torus: one vertex whose star is one edge (`V = E = Unit`). The state
`ψ(s) = s_()` is an electric charge there: `A_() ψ = -ψ`, so the general charges are not empty
off the torus.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem unit_mem_chargesOf :
    () ∈ chargesOf (fun _ : Unit => ({()} : Multiset Unit))
      (fun s : Z2GaugeField Unit => ((s () : ℤ) : ℂ)) := by
  refine ⟨fun h => by
    simpa only [Pi.one_apply, Units.val_one, Int.cast_one, Pi.zero_apply, one_ne_zero] using
      congrFun h 1, ?_⟩
  rw [starOperatorOf_mulVec]
  ext σ
  simp only [starFieldOf, Multiset.map_singleton, Multiset.prod_singleton, Pi.mul_apply,
    Pi.inv_apply, Pi.mulSingle_eq_same, inv_neg, inv_one, mul_neg, mul_one, Units.val_neg,
    Int.cast_neg, Pi.neg_apply]

/-- Off the torus: one plaquette whose boundary is one edge (`P = E = Unit`). The basis state at
the configuration `s_() = -1` is a magnetic vortex there: `B_() ψ = -ψ`, so the general vortices
are not empty off the torus.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-toric-code-anyons-e-and-m-particles. -/
theorem unit_mem_vorticesOf :
    () ∈ vorticesOf (fun _ : Unit => ({()} : Multiset Unit))
      (Pi.single (fun _ : Unit => (-1 : ℤˣ)) (1 : ℂ)) := by
  refine ⟨fun h => by
    simpa only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using congrFun h (fun _ => -1), ?_⟩
  ext σ
  by_cases hσ : σ = fun _ => -1
  · subst hσ
    simp only [plaquetteOperatorOf, Multiset.map_singleton,
      Multiset.prod_singleton, mulVec_single, MulOpposite.op_one, col_diagonal, Units.val_neg,
      Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, Pi.smul_apply, Pi.single_eq_same,
      smul_neg, one_smul, Pi.neg_apply]
  · simp only [plaquetteOperatorOf, mulVec_single, MulOpposite.op_one, col_diagonal,
      Pi.smul_apply, ne_eq, hσ, not_false_eq_true, Pi.single_eq_of_ne, smul_zero, Pi.neg_apply,
      neg_zero]

end LocalHamiltonianFurtherChecks
