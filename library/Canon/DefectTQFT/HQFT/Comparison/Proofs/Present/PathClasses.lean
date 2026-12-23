/-
The classes of paths of a pointed space, and potentials of degrees of paths.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Degree
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Classes of paths and potentials

With a choice of paths from the base point every path of a pointed space has a class in `G`, and
the degree of a path of a space with a map is the class of its image.  On a simply connected
space degrees of paths are differences of a potential, so a family of loops over such a space has
one degree up to conjugation by the potential.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.pathClass`: the class of a path.
* `FieldTheoryResults.SurgeryHQFT.potential`: a potential of degrees of paths.

## Main results

* `FieldTheoryResults.SurgeryHQFT.mapDegree_mul_evalAt`: degrees under homotopic maps.
* `FieldTheoryResults.SurgeryHQFT.deg_eq_potential`: a path is the difference of the potential at its ends.
* `FieldTheoryResults.SurgeryHQFT.conj_potential_eq`: the degree of a family of loops.
-/

open Set
open DefectTQFT.SurgeryHQFT (PathDegree closeUp closeUp_trans mapDegree)
open scoped unitInterval

universe w' v'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) (γ : ∀ z, Path x z)

/-- The class of a path: that of the loop out along the chosen paths and along it. -/
def pathClass {a b : X} (p : Path a b) : G :=
  φ (FundamentalGroup.Concat.mk (closeUp γ p))

/-- Homotopic paths have one class. -/
theorem pathClass_congr {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    pathClass φ γ p = pathClass φ γ q :=
  congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e))
    (Quotient.sound ((Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _)))))

/-- The class of a composite is the product of the classes. -/
theorem pathClass_trans {a b c : X} (p : Path a b) (q : Path b c) :
    pathClass φ γ (p.trans q) = pathClass φ γ p * pathClass φ γ q := by
  rw [pathClass, pathClass, pathClass, ← map_mul, FundamentalGroup.Concat.mk_mul_mk]
  exact congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e))
    (Quotient.sound (closeUp_trans γ p q).symm))

/-- Paths with the same points have one class. -/
theorem pathClass_eq_of_apply_eq {a b a' b' : X} (p : Path a b) (q : Path a' b')
    (h : ∀ t, p t = q t) : pathClass φ γ p = pathClass φ γ q := by
  obtain rfl : a = a' := p.source.symm.trans ((h 0).trans q.source)
  obtain rfl : b = b' := p.target.symm.trans ((h 1).trans q.target)
  exact congrArg _ (Path.ext (funext h))

/-- A constant path has the class one. -/
theorem pathClass_eq_one_of_const {a b : X} (p : Path a b) (h : ∀ t, p t = a) :
    pathClass φ γ p = 1 := by
  rw [pathClass_eq_of_apply_eq φ γ p (Path.refl a) h]
  have e := pathClass_trans φ γ (Path.refl a) (Path.refl a)
  rw [pathClass_eq_of_apply_eq φ γ ((Path.refl a).trans (Path.refl a)) (Path.refl a)
    fun t => by simp] at e
  exact left_eq_mul.1 e

/-- The reversed path has the inverse class. -/
theorem pathClass_symm {a b : X} (p : Path a b) :
    pathClass φ γ p.symm = (pathClass φ γ p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← pathClass_trans, pathClass_congr φ γ
    (p := p.trans p.symm) (q := Path.refl a) ⟨(Path.Homotopy.reflTransSymm p).symm⟩]
  exact pathClass_eq_one_of_const φ γ _ fun _ => rfl

/-- A loop at the base point has the class of its homotopy class. -/
theorem pathClass_of_loop (hγ : γ x = Path.refl x) (p : Path x x) :
    φ (FundamentalGroup.Concat.mk p) = pathClass φ γ p := by
  refine congrArg φ (congrArg (fun e => MulOpposite.op (FundamentalGroup.fromPath e)) ?_)
  rw [closeUp, hγ]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl]

variable {W : Type} [TopologicalSpace W]

/-- A path along an image has the degree as its class. -/
theorem pathClass_eq_mapDegree (f : C(W, X)) {a b : X} (p : Path a b) {u v : W} (q : Path u v)
    (h : ∀ t, p t = f (q t)) : pathClass φ γ p = (mapDegree φ γ f).deg q :=
  pathClass_eq_of_apply_eq φ γ p (q.map f.continuous) h

/-- A path that lies along a curve of the complement has the degree of the curve as its class. -/
theorem pathClass_eq_deg_of_liesAlong {M : Type} [TopologicalSpace M] {Ω : Set M}
    {f : C(↥Ωᶜ, X)} {c : ℝ → M} {a b : X} {p : Path a b} (hp : LiesAlong f c p) {u v : ↥Ωᶜ}
    (q : Path u v) (hq : ∀ s : I, (q s : M) = c s) :
    pathClass φ γ p = (mapDegree φ γ f).deg q :=
  pathClass_eq_mapDegree φ γ f p q fun s => by
    obtain ⟨h, e⟩ := hp s
    exact e.trans (congrArg f (Subtype.ext (hq s).symm))

/-- A path on which the map is constant has the degree one. -/
theorem mapDegree_eq_one_of_const (f : C(W, X)) {u v : W} (q : Path u v) {z : X}
    (h : ∀ t, f (q t) = z) : (mapDegree φ γ f).deg q = 1 :=
  (pathClass_eq_mapDegree φ γ f (q.map f.continuous) q fun _ => rfl).symm.trans
    (pathClass_eq_one_of_const φ γ _ fun t => (h t).trans (by
      rw [← h 0, q.source]))

/-- **Degrees under homotopic maps** differ by the classes of the traces of the ends. -/
theorem mapDegree_mul_evalAt {f g : C(W, X)} (H : f.Homotopy g) {a b : W} (p : Path a b) :
    (mapDegree φ γ f).deg p * pathClass φ γ (H.evalAt b) =
      pathClass φ γ (H.evalAt a) * (mapDegree φ γ g).deg p := by
  let F : C(W × I, X) := ⟨fun y => H (y.2, y.1), by fun_prop⟩
  let bot : Path (a, (0 : I)) (b, 0) := p.prod (Path.refl 0)
  let top : Path (a, (1 : I)) (b, 1) := p.prod (Path.refl 1)
  let col : ∀ z : W, Path (z, (0 : I)) (z, 1) := fun z =>
    ⟨⟨fun t => (z, t), by fun_prop⟩, rfl, rfl⟩
  have key := (mapDegree φ γ F).deg_square ⟨fun y => (p y.1, y.2), by fun_prop⟩ bot (col b) (col a)
    top (fun _ => rfl) (fun t => Prod.ext p.target.symm rfl)
    (fun t => Prod.ext p.source.symm rfl) fun _ => rfl
  rw [← pathClass_eq_mapDegree φ γ F (p.map f.continuous) bot fun t => by
      simp [F, bot],
    ← pathClass_eq_mapDegree φ γ F (H.evalAt b) (col b) fun t => rfl,
    ← pathClass_eq_mapDegree φ γ F (H.evalAt a) (col a) fun t => rfl,
    ← pathClass_eq_mapDegree φ γ F (p.map g.continuous) top fun t => by
      simp [F, top]] at key
  exact key

/-! ### Potentials -/

variable (ρ : PathDegree W G) {V : Type} [TopologicalSpace V] [SimplyConnectedSpace V]

/-- The potential of degrees of paths on a simply connected space: the degree of a path from
`v₀`. -/
def potential (f : C(V, W)) (v₀ v : V) : G :=
  (ρ.comap f).deg (PathConnectedSpace.somePath v₀ v)

/-- The potential vanishes at its base point. -/
theorem potential_self (f : C(V, W)) (v₀ : V) : potential ρ f v₀ v₀ = 1 :=
  ((ρ.comap f).deg_congr (SimplyConnectedSpace.paths_homotopic _ (Path.refl v₀))).trans
    ((ρ.comap f).deg_refl v₀)

/-- **A path is the difference of the potential at its ends.** -/
theorem deg_comap_eq_potential (f : C(V, W)) (v₀ : V) {a b : V} (p : Path a b) :
    (ρ.comap f).deg p = (potential ρ f v₀ a)⁻¹ * potential ρ f v₀ b := by
  rw [eq_inv_mul_iff_mul_eq, potential, potential, ← (ρ.comap f).deg_trans]
  exact (ρ.comap f).deg_congr (SimplyConnectedSpace.paths_homotopic _ _)

/-- A path that is the image of a path is the difference of the potential. -/
theorem deg_eq_potential (f : C(V, W)) (v₀ : V) {u v : W} (q : Path u v) {a b : V} (p : Path a b)
    (h : ∀ t, q t = f (p t)) : ρ.deg q = (potential ρ f v₀ a)⁻¹ * potential ρ f v₀ b := by
  rw [← deg_comap_eq_potential ρ f v₀ p]
  exact ρ.deg_eq_of_apply_eq q (p.map f.continuous) h

/-- The image of a loop is null. -/
theorem deg_eq_one_of_loop (f : C(V, W)) {u v : W} (q : Path u v) {a : V} (p : Path a a)
    (h : ∀ t, q t = f (p t)) : ρ.deg q = 1 := by
  rw [deg_eq_potential ρ f a q p h, inv_mul_cancel]

/-- **The degree of a family of loops** over a simply connected space, based along `f`. -/
theorem conj_potential_eq (f : C(V, W)) (v₀ : V) (F : C(V × I, W))
    (ℓ : ∀ v, Path (f v) (f v)) (hℓ : ∀ v t, ℓ v t = F (v, t)) (a b : V) :
    potential ρ f v₀ a * ρ.deg (ℓ a) * (potential ρ f v₀ a)⁻¹ =
      potential ρ f v₀ b * ρ.deg (ℓ b) * (potential ρ f v₀ b)⁻¹ := by
  set p := PathConnectedSpace.somePath a b
  have key := ρ.deg_square ⟨fun y => F (p y.2, y.1), by fun_prop⟩ (ℓ a) (p.map f.continuous)
    (p.map f.continuous) (ℓ b) (fun t => by simp [hℓ])
    (fun t => by
      have := (hℓ (p t) 1).symm
      rw [Path.target] at this
      simp [this])
    (fun t => by
      have := (hℓ (p t) 0).symm
      rw [Path.source] at this
      simp [this])
    fun t => by simp [hℓ]
  rw [← PathDegree.comap_deg, deg_comap_eq_potential ρ f v₀] at key
  rw [show ρ.deg (ℓ a) = (potential ρ f v₀ a)⁻¹ * potential ρ f v₀ b * ρ.deg (ℓ b) *
    ((potential ρ f v₀ a)⁻¹ * potential ρ f v₀ b)⁻¹ by rw [← key]; group]
  group

end FieldTheoryResults.SurgeryHQFT

end
