import Canon.LanglandsStatement.Satake.Torus

/-!
# The convolution Grassmannian of a torus

The points of the convolution Grassmannian `LT ×^{L⁺T} Gr_T` in an algebra are the pairs of a loop
`g` and a point `y` of `Gr_T` modulo the relation `(g h, y) ~ (g, h y)` for an arc `h`.

## Main definitions

* `LanglandsSatake.Torus.TwistedPoints`: the points of `LT ×^{L⁺T} Gr_T`.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

variable (k M) in
/-- The loop group `T(k((t)))` of the torus with character lattice `M`. -/
abbrev Loop : Type u :=
  LoopGroup k (AddMonoidAlgebra k M) k

variable (k M) in
/-- The arcs `T(k⟦t⟧)` inside the loop group. -/
abbrev arcs : Subgroup (Loop k M) :=
  (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k).range

/-- The class `g T(k⟦t⟧)` of a loop in the affine Grassmannian. -/
abbrev loopClass (g : Loop k M) : TorusGrassmannianPoints k M :=
  Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k g)

/-- The translate `g y` of a point of the affine Grassmannian by a loop. -/
abbrev translate (g : Loop k M) (y : TorusGrassmannianPoints k M) : TorusGrassmannianPoints k M :=
  Additive.ofMul (g • Additive.toMul y)

theorem loopClass_mul_of_mem {h : Loop k M} (hh : h ∈ arcs k M) (g : Loop k M) :
    loopClass (g * h) = loopClass g :=
  congrArg Additive.ofMul (QuotientGroup.mk_mul_of_mem g hh)

theorem translate_of_mem {h : Loop k M} (hh : h ∈ arcs k M) (y : TorusGrassmannianPoints k M) :
    translate h y = y := by
  obtain ⟨a, rfl⟩ := hh
  exact congrArg Additive.ofMul (arc_smul_eq a y)

theorem translate_translate (g g' : Loop k M) (y : TorusGrassmannianPoints k M) :
    translate g (translate g' y) = translate (g * g') y :=
  congrArg Additive.ofMul (smul_smul g g' _)

/-- Translating by a loop is adding its class. -/
theorem translate_eq_add (g : Loop k M) (y : TorusGrassmannianPoints k M) :
    translate g y = loopClass g + y := by
  induction y using Additive.rec with
  | ofMul y =>
    induction y using QuotientGroup.induction_on with
    | H h => rfl

variable (k M) in
/-- The convolution Grassmannian `LT ×^{L⁺T} Gr_T` of the torus, by its points in every algebra `R`:
pairs of a loop `g` and a point `y` of `Gr_T`, with `(g h, y)` and `(g, h y)` the same point for an
arc `h`.  They are the points of the twisted product `AlgebraicGeometry.twistedSquare`.  The
rational points, with `R = k`, index the stalks of the sheaves on it.

See more: zhu-intro-affine-grassmannians p.14
Convention: a space is its points in every `k`-algebra `R`; the classes form a sheaf. By default only the rational points, `R = k`: for a torus, split over `k`, the reduced ind-scheme is over every field the discrete set of them and stands for the whole (p. 64). `M` is any abelian group, a lattice for a torus. -/
def TwistedPoints (R : Type u := k) [CommRing R] [Algebra k R] : Type u :=
  Quotient (α := LoopGroup k (AddMonoidAlgebra k M) R ×
      AffineGrassmannian k (AddMonoidAlgebra k M) R)
    { r p q := ∃ h ∈ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) R).range,
        q.1 = p.1 * h ∧ q.2 = h⁻¹ • p.2
      iseqv :=
        ⟨fun _ => ⟨1, one_mem _, by simp⟩, fun ⟨h, hh, e⟩ => ⟨h⁻¹, inv_mem hh, by simp [e]⟩,
          fun ⟨h, hh, e⟩ ⟨h', hh', e'⟩ =>
            ⟨h * h', mul_mem hh hh', by simp [e, e', mul_assoc, mul_smul]⟩⟩ }

namespace TwistedPoints

/-- The class of a pair of a loop and a rational point. -/
def mk (g : Loop k M) (y : TorusGrassmannianPoints k M) : TwistedPoints k M :=
  Quotient.mk _ (g, y)

/-- The map of rational classes given by a map of pairs through which arcs pass. -/
protected def Quotient.lift {Z : Type*} (f : Loop k M × TorusGrassmannianPoints k M → Z)
    (hf : ∀ p q, (∃ h ∈ arcs k M, q.1 = p.1 * h ∧ q.2 = translate h⁻¹ p.2) → f p = f q) :
    TwistedPoints k M → Z :=
  _root_.Quotient.lift f hf

theorem mk_mul_arc {h : Loop k M} (hh : h ∈ arcs k M) (g : Loop k M)
    (y : TorusGrassmannianPoints k M) :
    (mk (g * h) y : TwistedPoints k M) = mk g (translate h y) :=
  Eq.symm (Quotient.sound (by exact ⟨h, hh, rfl, (inv_smul_smul h y.toMul).symm⟩))

theorem induction {motive : TwistedPoints k M → Prop} (h : ∀ g y, motive (mk g y))
    (q : TwistedPoints k M) : motive q :=
  Quotient.ind (fun p => h p.1 (.ofMul p.2)) q

end TwistedPoints

end LanglandsSatake.Torus

end
