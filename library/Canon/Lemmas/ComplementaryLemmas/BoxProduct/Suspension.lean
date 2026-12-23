/-
The coordinate-free suspension spectra of spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Embedding
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Suspension

/-!
# Coordinate-free suspension spectra

The suspension spectrum of a space `A` has the level `S^V ∧ A₊` at an inner product space `V`; a
point `(φ, w)` of `O(V, W)` sends `v ∧ a` to `(φ v + w) ∧ a`.

## Main definitions

* `sphereAct`: the action of `O(V, W)` on spheres.
* `suspension`: the coordinate-free suspension spectrum of a space.
-/

open CategoryTheory KTop OnePoint Topology
open ComplementaryLemmas.OrthogonalSmash (smash_sound)

noncomputable section

namespace ComplementaryLemmas.BoxProduct

section SphereAct

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The action `(v, (φ, w)) ↦ φ v + w` of `O(V, W)` on spheres, `S^V → S^W`. -/
def sphereAct : OnePoint V → OrthogonalEmbeddingSpace V W → OnePoint W
  | OnePoint.some v, OnePoint.some p => OnePoint.some (p.1.1 v + p.1.2)
  | _, _ => ∞

theorem sphereAct_infty (v : OnePoint V) :
    sphereAct v (∞ : OrthogonalEmbeddingSpace V W) = ∞ := by
  cases v <;> rfl

theorem sphereAct_id (v : OnePoint V) : sphereAct v (OrthogonalEmbeddingSpace.id V) = v := by
  cases v
  · rfl
  · exact congrArg OnePoint.some (add_zero _)

theorem sphereAct_comp (v : OnePoint V) (f : OrthogonalEmbeddingSpace V W)
    (g : OrthogonalEmbeddingSpace W U) : sphereAct (sphereAct v f) g = sphereAct v (f.comp g) := by
  cases v <;> cases f <;> cases g
  case coe.some.some v p q =>
    refine congrArg OnePoint.some ((congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _))
  all_goals rfl

theorem continuous_sphereAct [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    Continuous fun q : OnePoint V × OrthogonalEmbeddingSpace V W => sphereAct q.1 q.2 :=
  continuous_onePoint_apply_add (fun _ _ => rfl) (fun _ => rfl) sphereAct_infty

end SphereAct

/-- The coordinate-free suspension spectrum `Σ^∞ A₊`: its level at `V` is `S^V ∧ A₊`. -/
def suspension (A : Type) [TopologicalSpace A] : CoordinateFreeOrthogonalSpectrum.{0} where
  X V := SmashProduct (∞ : OnePoint V.carrier) (.inr () : A ⊕ Unit)
  base _ := SmashProduct.base _ _
  act _ _ x f := Quot.map (Prod.map (sphereAct · f) id) (fun _ _ h =>
    ⟨h.1.imp_left (congrArg (sphereAct · f)), h.2.imp_left (congrArg (sphereAct · f))⟩) x
  continuous_act V W :=
    have := locallyCompactSpace_orthogonalEmbeddingSpace V.carrier W.carrier
    isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_quot_mk.comp
      ((continuous_sphereAct.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
        continuous_fst.snd))
  act_base _ _ _ := rfl
  act_infty _ _ := Quot.ind fun q => smash_sound (Or.inl (sphereAct_infty q.1)) (Or.inl rfl)
  act_id _ := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (sphereAct_id q.1) rfl)
  act_comp _ _ _ := Quot.ind fun q f g =>
    congrArg (Quot.mk _) (Prod.ext (sphereAct_comp q.1 f g) rfl)

/-- The inner product space `ℝᵈ`. -/
abbrev real (d : ℕ) : LinearIsometryEquivCat.{0} :=
  ⟨EuclideanSpace ℝ (Fin d)⟩

/-- The inner product space `ℝᵈ ⊕ ℝᵉ`. -/
abbrev realSum (d e : ℕ) : LinearIsometryEquivCat.{0} :=
  ⟨WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e))⟩

variable {A : Type} [TopologicalSpace A]

/-- The point `v ∧ a` of `S^V ∧ A₊`. -/
def point {V : LinearIsometryEquivCat.{0}} (v : OnePoint V.carrier) (a : A) : (suspension A).X V :=
  SmashProduct.mk _ _ v (.inl a)

theorem point_infty (V : LinearIsometryEquivCat.{0}) (a : A) :
    point (∞ : OnePoint V.carrier) a = (suspension A).base V :=
  smash_sound (Or.inl rfl) (Or.inl rfl)

theorem continuous_point {V : LinearIsometryEquivCat.{0}} :
    Continuous fun q : OnePoint V.carrier × A => (point q.1 q.2 : (suspension A).X V) :=
  continuous_quot_mk.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))

/-- A point of `S^V ∧ A₊` is `v ∧ a` or the basepoint. -/
theorem suspension_cases {V : LinearIsometryEquivCat.{0}} (x : (suspension A).X V) :
    x = (suspension A).base V ∨ ∃ (v : OnePoint V.carrier) (a : A), x = point v a := by
  induction x using Quot.ind with | mk q => ?_
  obtain ⟨v, a | a⟩ := q
  · exact Or.inr ⟨v, a, rfl⟩
  · exact Or.inl (smash_sound (Or.inr rfl) (Or.inl rfl))

/-- The levels `S^V ∧ A₊` are compactly generated if `A` is. -/
instance compactlyGeneratedSpace_suspension [IsGeneratedBy KTest.{0} A]
    (V : LinearIsometryEquivCat.{0}) : CompactlyGeneratedSpace ((suspension A).X V) :=
  OrthogonalSmash.compactlyGeneratedSpace_smash_plus (∞ : OnePoint V.carrier) A

/-- The levels `S^V ∧ A₊` are weak Hausdorff if `A` is compactly generated and weak Hausdorff. -/
instance weakHausdorffSpace_suspension [IsGeneratedBy KTest.{0} A] [WeakHausdorffSpace.{0} A]
    (V : LinearIsometryEquivCat.{0}) : WeakHausdorffSpace.{0} ((suspension A).X V) :=
  OrthogonalSmash.weakHausdorffSpace_smash_plus (∞ : OnePoint V.carrier) A

end ComplementaryLemmas.BoxProduct
