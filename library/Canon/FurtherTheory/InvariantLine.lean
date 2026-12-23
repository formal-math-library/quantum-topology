/-
The lines of invariant sections of connections on surfaces with boundary.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.FurtherTheory.WessZuminoWitten
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Lines of invariant sections

Let `η` be a connection on a principal bundle `Q` over an oriented surface `Y`, with a section `r`
over the boundary, for a compact simply connected group. The sections `q` of `Q` over `Y` give lines
`K_{r⁻¹∂q}`, which multiplication by the cocycle `c_Y` identifies with each other; the line `L_{η, r}`
consists of the invariant sections.

## Main definitions

* `FurtherTheory.BorderedField.Section`: the sections `q`, with the maps `r⁻¹∂q`.
* `FurtherTheory.BorderedField.invariantLine`: the line `L_{η, r}`.
* `FurtherTheory.BorderedField.BoundarySection`, `FurtherTheory.BorderedField.withData`: the sections
  over the boundary, and the field of a connection and such a section.
-/

open Bundle MulOpposite Manifold ChernSimons
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (W : BorderedField I G)

/-- A smooth section `q` of the bundle over the whole surface, with the map `r⁻¹∂q` from the boundary
to the group that takes the given section `r` over the boundary to the restriction of `q`.

See more: freed-classical-chern-simons p.28 -/
structure Section where
  /-- The section `q`. -/
  toFun : W.carrier → W.bundle.E
  /-- It is smooth. -/
  contMDiff_toFun : ContMDiff W.IY W.IQ ∞ toFun
  /-- It is a section. -/
  proj_toFun : ∀ y, W.bundle.proj (toFun y) = y
  /-- The map `r⁻¹∂q`. -/
  quotient : W.circles.carrier → G
  /-- The restriction of `q` is `r · (r⁻¹∂q)`. -/
  toFun_incl : ∀ x, toFun (W.incl x) = op (quotient x) • W.boundarySection x

namespace Section

variable {W}

instance : CoeFun (Section W) fun _ => W.carrier → W.bundle.E :=
  ⟨toFun⟩

/-- The one-form `q^*η` on the surface. -/
def form (q : Section W) (y : W.carrier) : TangentSpace W.IY y [⋀^Fin 1]→L[ℝ] E :=
  ContinuousAlternatingMap.ofSubsingleton ℝ W.EY E (0 : Fin 1)
    (W.connection (q y) ∘L mfderiv W.IY W.IQ q y)

/-- The extensions of `r⁻¹∂q` to the surface. -/
abbrev Extension (q : Section W) : Type :=
  WessZuminoWitten.Extension I W.IY W.incl q.quotient

/-- The maps `r⁻¹∂q` of sections `q` and `q · g` differ by `∂g`. -/
theorem quotient_mul {q q' : Section W} {g : W.carrier → G} (h : ∀ y, q' y = op (g y) • q y) :
    q'.quotient = q.quotient * (g ∘ W.incl) := by
  funext x
  have h1 := (q'.toFun_incl x).symm.trans (h (W.incl x))
  rw [q.toFun_incl, smul_smul, ← op_mul] at h1
  refine mul_inv_eq_one.1 (W.bundle.eq_one_of_smul_eq (p := W.boundarySection x) ?_)
  rw [op_mul, mul_smul, h1, smul_smul, ← op_mul]
  simp

end Section

variable [FiniteDimensional ℝ E] (P : LieGroup.InvariantQuadraticForm I G)

open WessZuminoWitten in
/-- The line `L_{η, r}` of invariant sections: the functions `v` that assign to each section `q` of
the bundle an element `v(q)` of the Wess–Zumino–Witten line `K_{r⁻¹∂q}`, such that
`v(q') = v(q) c_Y(q^*η, g)` whenever `q' = q · g`.

See more: freed-classical-chern-simons p.28
Convention: the lines `K_γ` are taken with the surface `Y` itself as the surface bounded by `∂Y`; the norm of `v` is the supremum of the norms of the `v(q)`, which are equal. -/
def invariantLine : Submodule ℂ
    (lp (fun q : Section W => line P W.orientation W.incl q.quotient) ∞) where
  carrier := {v | ∀ (q q' : Section W) (g : W.carrier → G) (hg : ContMDiff W.IY I ∞ g),
    (∀ y, q' y = op (g y) • q y) → ∀ κ : line P W.orientation W.incl (g ∘ W.incl),
      IsCocycle P q.form hg κ → IsProduct P (v q) κ (v q')}
  zero_mem' q q' g hg h κ hκ := ⟨Section.quotient_mul h, fun Γ₁ Γ₂ Γ y hΓ => by simp⟩
  add_mem' {a b} ha hb q q' g hg h κ hκ := ⟨Section.quotient_mul h, fun Γ₁ Γ₂ Γ y hΓ => by
    have h1 := (ha q q' g hg h κ hκ).2 Γ₁ Γ₂ Γ y hΓ
    have h2 := (hb q q' g hg h κ hκ).2 Γ₁ Γ₂ Γ y hΓ
    simp [add_mul, mul_add, h1, h2]⟩
  smul_mem' z a ha q q' g hg h κ hκ := ⟨Section.quotient_mul h, fun Γ₁ Γ₂ Γ y hΓ => by
    have h1 := (ha q q' g hg h κ hκ).2 Γ₁ Γ₂ Γ y hΓ
    simp [mul_assoc, h1]
    ring⟩

/-- The line of invariant sections as a type. -/
def InvariantLine : Type := invariantLine W P

namespace InvariantLine

instance : NormedAddCommGroup (InvariantLine W P) :=
  (invariantLine W P).normedAddCommGroup

instance : NormedSpace ℂ (InvariantLine W P) :=
  (invariantLine W P).normedSpace

variable {W P}

/-- The element `v(q)` of the Wess–Zumino–Witten line of `r⁻¹∂q`. -/
def eval (v : InvariantLine W P) (q : Section W) :
    WessZuminoWitten.line P W.orientation W.incl q.quotient :=
  (show invariantLine W P from v).1 q

/-- The value of `v(q)` at an extension of `r⁻¹∂q`. -/
def value (v : InvariantLine W P) (q : Section W) (Γ : q.Extension) : ℂ :=
  (v.eval q).1 Γ

end InvariantLine

/-- The sections of the bundle over the boundary. -/
abbrev BoundarySection : Type :=
  {r : W.circles.carrier → W.bundle.E //
    ContMDiff (𝓡 1) W.IQ ∞ r ∧ ∀ x, W.bundle.proj (r x) = W.incl x}

/-- The bordered field of a connection `η` on the bundle of `W` and a section `r` over the
boundary. -/
@[reducible] def withData (η : W.bundle.connections I W.IQ W.isSmooth) (r : BoundarySection W) :
    BorderedField I G :=
  { W with
    connection := η.1
    isConnection := η.2
    boundarySection := r.1
    contMDiff_boundarySection := r.2.1
    proj_boundarySection := r.2.2 }

variable {W P} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of connections on the bundle of `W` and of sections over the boundary depends smoothly
on parameters in a vector space. -/
def IsSmoothFamily (η : V → W.bundle.connections I W.IQ W.isSmooth) (r : V → BoundarySection W) :
    Prop :=
  ContMDiff (𝓘(ℝ, V).prod W.IQ.tangent) 𝓘(ℝ, E) ∞
      (fun z : V × TangentBundle W.IQ W.bundle.E => @id E ((η z.1).1 z.2.1 z.2.2)) ∧
    ContMDiff (𝓘(ℝ, V).prod (𝓡 1)) W.IQ ∞ fun z : V × W.circles.carrier => (r z.1).1 z.2

/-- A family of vectors of the lines `L_{η, r}` of a family of connections and sections depends
smoothly on the parameters: its values at smooth families of sections `q` and extensions of `r⁻¹∂q`
are smooth. -/
def InvariantLine.IsSmoothFamily {η : V → W.bundle.connections I W.IQ W.isSmooth}
    {r : V → BoundarySection W} (x : ∀ v, InvariantLine (withData W (η v) (r v)) P) : Prop :=
  ∀ (q : ∀ v, Section (withData W (η v) (r v))) (Γ : ∀ v, (q v).Extension),
    ContMDiff (𝓘(ℝ, V).prod W.IY) W.IQ ∞ (fun z : V × W.carrier => @id W.bundle.E (q z.1 z.2)) →
    ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ (fun z : V × W.carrier => (Γ z.1).1 z.2) →
      ContDiff ℝ ∞ fun v => (x v).value (q v) (Γ v)

end FurtherTheory.BorderedField
