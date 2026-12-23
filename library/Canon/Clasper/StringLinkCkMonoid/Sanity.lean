import Canon.Clasper.StringLinkCkMonoid
import Canon.Clasper.StringLinkFiltration.Sanity

/-!
# Tests for the monoid of string links modulo `C_l`-moves

Values of `≈_l` and of `L_k(S, n)/C_l`: the bottom term is trivial, a clasp of two strands is
killed by `C_1`-moves and kept by none of degree zero, and on the torus a strand that winds
survives in every quotient and lies in no term of the filtration.
-/

namespace Clasper

namespace StringLinkClass

open VerticalStringLink Link
open scoped Manifold ContDiff

attribute [local instance] fact_finrank_torus fact_finrank_plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} [Fact (Module.finrank ℝ E = 2)]
  (o : Manifold.Orientation I S) (x : Fin n ↪ I.interior S)

/-- A simple `C_l`-move does not change the class in `L(S, n)/C_l`. -/
theorem mk'_eq_of_isSimpleCStep {l : ℕ} {a b : StringLinkClass I x}
    (h : IsSimpleCStep o l a b) : (cEquiv o x l).mk' a = (cEquiv o x l).mk' b :=
  (Con.eq _).2 (.rel _ _ h)

/-- The kernel of `L(S, n) → L(S, n)/C_l` is `L_l(S, n)`. -/
theorem mk'_eq_one_iff {l : ℕ} {a : StringLinkClass I x} :
    (cEquiv o x l).mk' a = 1 ↔ a ∈ cFiltration o x l :=
  Con.eq _

/-- The final term `L_l(S, n)/C_l` consists of the unit alone. -/
theorem cFiltrationQuot_self (l : ℕ) : cFiltrationQuot o x l l = ⊥ := by
  refine (Submonoid.eq_bot_iff_forall _).2 fun q hq => ?_
  obtain ⟨a, ha, rfl⟩ := hq
  exact (mk'_eq_one_iff o x).2 ha

/-- Since there are no moves of degree zero, `L(S, n)/C_0` is `L(S, n)`. -/
theorem cEquiv_zero_iff {a b : StringLinkClass I x} : cEquiv o x 0 a b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ (cEquiv o x 0).refl a⟩
  change Relation.EqvGen (IsSimpleCStep o 0) a b at h
  induction h with
  | rel _ _ h => exact absurd h (not_isSimpleCStep_zero o x _ _)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- In particular, over two points of the plane the relation `≈_0` is equality. -/
theorem cEquiv_zero_iff_plane (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2))) {a b : StringLinkClass (𝓡 2) x} :
    cEquiv o x 0 a b ↔ a = b :=
  cEquiv_zero_iff o x

/-- In particular, over two points of the plane every `L_l/C_l` is trivial. -/
theorem cFiltrationQuot_self_plane (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2))) (l : ℕ) :
    cFiltrationQuot o x l l = ⊥ :=
  cFiltrationQuot_self o x l

/-- The class of a stacking modulo `C_l` is the product of the classes. -/
theorem mk'_mul_mem {k l : ℕ} {a b : StringLinkClass I x} (ha : a ∈ cFiltration o x k)
    (hb : b ∈ cFiltration o x k) :
    (cEquiv o x l).mk' a * (cEquiv o x l).mk' b ∈ cFiltrationQuot o x k l :=
  ⟨a * b, mul_mem ha hb, map_mul _ a b⟩

/-- Example: the clasp of two strands in the thickened plane is a non-unit of `L_1/C_0 = L_1` and
becomes the unit in `L/C_1`, so that `≈_1` is larger than `≈_0`. -/
theorem exists_clasp_cFiltrationQuot :
    ∃ (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (x : Fin 2 ↪ (𝓡 2).interior (EuclideanSpace ℝ (Fin 2))) (a : StringLinkClass (𝓡 2) x),
      a ≠ 1 ∧ (cEquiv o x 0).mk' a ∈ cFiltrationQuot o x 1 0 ∧ (cEquiv o x 0).mk' a ≠ 1 ∧
        (cEquiv o x 1).mk' a = 1 ∧ cFiltrationQuot o x 1 0 ≠ ⊥ := by
  obtain ⟨o, x, a, ha, h1, -⟩ := exists_mem_cFiltration_one_ne_one
  have h0 : (cEquiv o x 0).mk' a ≠ 1 := fun h => h1 ((cEquiv_zero_iff o x).1 ((Con.eq _).1 h))
  exact ⟨o, x, a, h1, ⟨a, ha, rfl⟩, h0, (mk'_eq_one_iff o x).2 ha,
    fun h => h0 ((Submonoid.eq_bot_iff_forall _).1 h _ ⟨a, ha, rfl⟩)⟩

/-- On the torus the strand turning once around the first circle is not the unit of any
`L/C_l`. -/
theorem mk'_aroundTorus_ne_one
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) (l : ℕ) :
    (cEquiv o x l).mk' (mk (VerticalStringLink.aroundTorus x)) ≠ 1 :=
  fun h => mk_aroundTorus_notMem_cFiltration o x l ((mk'_eq_one_iff o x).1 h)

/-- The winding of a strand along a map of the surface to the circle is an invariant of
`≈_l`. -/
theorem angle_sub_eq_of_cEquiv {l : ℕ} {γ γ' : VerticalStringLink I x}
    (h : cEquiv o x l (mk γ) (mk γ')) {w : S → Circle} (hw : Continuous w) (i : Fin n)
    {β β' : ℝ → ℝ} (hβ : Continuous β) (hβ' : Continuous β')
    (hγ : ∀ s : unitInterval, w (γ.strand i s) = Circle.exp (β s))
    (hγ' : ∀ s : unitInterval, w (γ'.strand i s) = Circle.exp (β' s)) :
    β 1 - β 0 = β' 1 - β' 0 :=
  angle_sub_eq_of_eqvGen o x hw i h γ γ' rfl rfl β β' hβ hβ' hγ hγ'

/-- On the torus the winding strand modulo `C_l` lies in no `L_k/C_l`: the filtration of each
quotient is by proper submonoids. -/
theorem mk'_aroundTorus_notMem_cFiltrationQuot
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) (k l : ℕ) :
    (cEquiv o x l).mk' (mk (VerticalStringLink.aroundTorus x)) ∉ cFiltrationQuot o x k l := by
  rintro ⟨b, hb, e⟩
  obtain ⟨γ, rfl⟩ := exists_mk_eq b
  obtain ⟨a, ha⟩ := Circle.exp_surjective (x 0 : Circle × Circle).1
  obtain ⟨β, hβ, hwγ⟩ := exists_angle_of_continuous
    (c := fun s : unitInterval => (γ.strand 0 s).1)
    (continuous_fst.comp ((γ.contMDiff_strand 0).continuous.comp continuous_subtype_val))
  have h0 := angle_eq_of_mk_mem_cFiltration o x hb (w := Prod.fst) continuous_fst 0 hβ hwγ
  have key := angle_sub_eq_of_cEquiv o x ((Con.eq _).1 e) (w := Prod.fst) continuous_fst 0 hβ
    (β' := fun t => a + 2 * Real.pi * TorusStrand.ramp t)
    (continuous_const.add (continuous_const.mul TorusStrand.contDiff_ramp.continuous)) hwγ
    fun s => by
      show TorusStrand.turn (x 0 : Circle × Circle).1 s = _
      rw [← ha, TorusStrand.turn_exp]
  rw [TorusStrand.ramp_of_ge (by norm_num), TorusStrand.ramp_of_le (by norm_num)] at key
  linarith [Real.two_pi_pos]

end StringLinkClass

end Clasper
