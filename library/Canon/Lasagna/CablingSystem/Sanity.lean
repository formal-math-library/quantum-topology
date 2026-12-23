/-
Tests for cabling directed systems.
-/
import Canon.Lasagna.CabledHomology.Sanity
import Canon.Lasagna.CablingSystem
import Canon.Lemmas.Lasagna.CablingSystem.Composite
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.DottedAnnulus
import Canon.Lemmas.Lasagna.CablingSystem.Homogeneous
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.EmptyBraid
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Models.FurtherNotions.ColouringSystem
import Canon.Models.StraightBraid
import Canon.StatementNotions.PairInsertion.Sanity

/-!
# Tests for cabling directed systems

* For the rank-one theory no symmetrised group vanishes, every framed link has exactly one system at
  each class, and its arrows are the maps that take the unit to the unit; the zero map is none.
* A class equals its image under every braid cobordism, and for a cable without copies there is
  such a cobordism.
* Over a field of characteristic zero, where braids act through the symmetric groups, the
  symmetrised group is the subspace fixed by all braid cobordisms, as in the source.
* The arrows of a system are compatible with the maps to the cabled homology.  The order in which an
  annulus takes the dot ball and the ball of the cable does not matter.
* With the quantum degree of a cable shifted by its parallels the bidegrees are independent and
  span, the arrows of a system keep them and so do the maps to the cabled homology; for `N = 2`, in
  the theory with rank one in every bidegree, the unit of bidegree `d` lies in
  `d - (0, 2|r| + |α|)` and in no other.
* In the theory of colourings, where braids exchange colours, the dimension of every symmetrised
  group is computed: braids exchange parallels of one direction only.  A generating arrow of a
  system gives the two new parallels one colour, and every colour gives a system.
* Where a cable has at most one parallel of each direction of each component nothing is identified:
  parallels of opposite directions are not interchanged.
* In `gl₂` Khovanov–Rozansky homology the choices of the annulus and of the dot are harmless: all of
  them induce one map, and a framed link has at most one system at each class.
* For the Hopf link with framings `0`, from which `S² × S²` is made: the first maps of its system,
  and the values at `n` strands with `j` belts.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff DirectSum
open Metric

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{v} R N} {T : Knot.Tube L}

/-- A class and its image under a braid cobordism agree in the symmetrised group. -/
theorem symmetrizedCable_mk_braid (k : (Fin m → ℕ) × (Fin m → ℕ)) (b : CableBraid k)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p)
        (E.surface.degree N fun _ => d) (A.evaluate E (fun _ => d) fun _ => v)) =
      SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d v) :=
  ((Submodule.Quotient.eq (Submodule.span R (cableBraidRelators A T k))).2
    (Submodule.subset_span ⟨b, E, d, v, hE, rfl⟩)).symm

/-- The projection to the symmetrised group is onto. -/
theorem symmetrizedCable_mk_surjective (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Function.Surjective (SymmetrizedCable.mk A T k) :=
  Submodule.mkQ_surjective _

variable (T) in
/-- For a cable without copies there is a cobordism of every braid. -/
theorem exists_isBraid_zero :
    ∃ E : Diagram (fun _ : Unit => cable T (0, 0)) (cable T (0, 0)), ∀ b, E.IsBraid T b :=
  EmptyBraid.exists_isBraid_zero T

/-- **Example.**  In the rank-one theory no symmetrised group vanishes. -/
theorem symmetrizedCable_constantTheory_nontrivial :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ)),
      Nontrivial (SymmetrizedCable (ConstantTheory.constantTheory ℚ) S k) := by
  intro n M S k
  refine ⟨SymmetrizedCable.mk _ S k (DirectSum.of
    (fun p => (ConstantTheory.constantTheory ℚ).space (cable S k) p) 0
      (ConstantTheory.scalar ℚ 0 1)), 0, fun h => ?_⟩
  let A₁ : Theory.{0} ℚ 1 := ConstantTheory.constantTheory ℚ
  let φ : (⨁ d, A₁.space (cable S k) d) →ₗ[ℚ] ℚ :=
    DirectSum.toModule ℚ (ℤ × ℤ) ℚ fun d => ConstantTheory.coefficient ℚ d
  have hφ : ∀ d (v : A₁.space (cable S k) d),
      φ (DirectSum.of (fun p => A₁.space (cable S k) p) d v) =
        ConstantTheory.coefficient ℚ d v := fun d v =>
    (congrArg φ (DirectSum.lof_eq_of ℚ _ _ _ _).symm).trans (DirectSum.toModule_lof ℚ _ _)
  have hspan : Submodule.span ℚ (cableBraidRelators A₁ S k) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨σ, E, d, v, -, rfl⟩
    refine (map_sub φ _ _).trans (sub_eq_zero.2 ((hφ d v).trans ?_))
    refine Eq.trans ?_ (hφ _ _).symm
    refine Eq.trans ?_ (ConstantTheory.coefficient_scalar_prod
      (ConstantTheory.degree_one _ _) fun _ : Unit => v).symm
    simp
  have h0 := hspan ((Submodule.Quotient.mk_eq_zero
    (Submodule.span ℚ (cableBraidRelators A₁ S k))).1 h)
  exact one_ne_zero ((ConstantTheory.coefficient_scalar ℚ 1).symm.trans
    ((hφ 0 _).symm.trans h0))

/-- The natural map of a symmetrised group to the cabled homology. -/
theorem exists_toCabledHomology {α : Fin m → ℤ} (k : Multiplicity α) :
    ∃ p : SymmetrizedCable A T k.1 →ₗ[R] CabledHomology A T α,
      ∀ d v, p (SymmetrizedCable.mk A T k.1 (DirectSum.of _ d v)) =
        CabledHomology.mk k.1 k.2 d v := by
  let q : (⨁ d, A.space (cable T k.1) d) →ₗ[R] CabledHomology A T α :=
    (Submodule.mkQ _).comp (DirectSum.toModule R (ℤ × ℤ) _ fun d =>
      DirectSum.lof R _ (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d))
  have hq : ∀ d v, q (DirectSum.of _ d v) = CabledHomology.mk k.1 k.2 d v := fun d v =>
    congrArg (Submodule.mkQ _) ((congrArg _ (DirectSum.lof_eq_of R _ _ _ _).symm).trans
      ((DirectSum.toModule_lof R _ _).trans (DirectSum.lof_eq_of R _ _ _ _)))
  refine ⟨Submodule.liftQ _ q (Submodule.span_le.2 ?_), fun d v => hq d v⟩
  rintro r ⟨b, E, d, v, hE, rfl⟩
  refine LinearMap.mem_ker.2 ?_
  rw [map_sub, hq, hq]
  exact sub_eq_zero.2 ((Submodule.Quotient.eq
    (Submodule.span R (cabledRelators A T α))).2
    (Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hE, rfl⟩)))

/-- An annulus map commutes with the natural maps to the cabled homology. -/
theorem IsAnnulusMap.cabledHomology {α : Fin m → ℤ} (k : Multiplicity α) (i : Fin m)
    {f : SymmetrizedCable A T k.1 →ₗ[R] SymmetrizedCable A T (addPair k.1 i)}
    (h : IsAnnulusMap i f) (p : SymmetrizedCable A T k.1 →ₗ[R] CabledHomology A T α)
    (p' : SymmetrizedCable A T (addPair k.1 i) →ₗ[R] CabledHomology A T α)
    (hp : ∀ d v, p (SymmetrizedCable.mk A T k.1 (DirectSum.of _ d v)) =
        CabledHomology.mk k.1 k.2 d v)
    (hp' : ∀ d v, p' (SymmetrizedCable.mk A T _ (DirectSum.of _ d v)) =
        CabledHomology.mk (addPair k.1 i) (k.addPair i).2 d v) :
    p'.comp f = p := by
  obtain ⟨E, x, hx, hE, hf⟩ := h
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_)
  have e : p' (f (SymmetrizedCable.mk A T k.1 (DirectSum.of _ d v))) =
      p (SymmetrizedCable.mk A T k.1 (DirectSum.of _ d v)) := by
    rw [hf, hp, hp']
    exact ((Submodule.Quotient.eq
      (Submodule.span R (cabledRelators A T α))).2
      (Submodule.subset_span (Or.inr (Or.inl ⟨k, i, E, x, d, v, hx, hE, rfl⟩)))).symm
  rw [← DirectSum.lof_eq_of R] at e
  exact e

/-- **The order of the two balls is harmless.**  The dot has homological degree `0`, so an annulus
map is given by the same formula when the balls of the diagram come in any other order. -/
theorem IsAnnulusMap.exists_of_order {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i)} (h : IsAnnulusMap i f)
    (o : LinearOrder (Option Unit)) :
    ∃ (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
        (cable T (addPair k i))) (x : A.space roundUnknot (0, (N : ℤ) - 1)),
      A.IsDot x ∧ E.IsDottedAnnulus T i ∧ ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
        f (SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d v)) =
          SymmetrizedCable.mk A T (addPair k i)
            (DirectSum.of (fun p => A.space (cable T (addPair k i)) p) _
              (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
                fun b => match b with
                | none => x
                | some () => v)) := by
  obtain ⟨E, x, hx, hE, hf⟩ := h
  refine ⟨E, x, hx, hE, fun d v => (hf d v).trans (congrArg _ ?_)⟩
  have hs : @koszulSign _ _ _ o (optionOrder Unit) (Equiv.refl (Option Unit))
      (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) = 1 :=
    @koszulSign_eq_one _ _ _ o (optionOrder Unit) _ _ fun a b hab _ => by
      rcases a with _ | a <;> rcases b with _ | b <;> first | exact absurd rfl hab.ne | simp
  exact (@Theory.of_evaluate_eq_reindex _ _ _ _ _ _ N A _ _ (optionOrder Unit) o E
    (Equiv.refl _) _ _).trans ((congrArg (fun s : ℤˣ => (s : ℤ) • _) hs).trans (one_smul ℤ _))

/-- **The colimit of the source.**  The arrows of a cabling directed system are compatible with the
natural maps to the cabled homology. -/
theorem CablingSystem.cabledHomology {α : Fin m → ℤ} (S : CablingSystem A T α)
    (p : ∀ c : Multiplicity α, SymmetrizedCable A T c.1 →ₗ[R] CabledHomology A T α)
    (hp : ∀ c d v, p c (SymmetrizedCable.mk A T c.1 (DirectSum.of _ d v)) =
      CabledHomology.mk c.1 c.2 d v) {c c' : Multiplicity α} (h : c ≤ c') :
    p c' ∘ₗ S.map c c' h = p c := by
  refine Multiplicity.induction_addPair (P := fun c' h => p c' ∘ₗ S.map c c' h = p c) ?_
    (fun b i h hb => ?_) h
  · exact LinearMap.ext fun v => congrArg (p c) (S.directed.map_self v)
  · obtain ⟨E, x, hf, hx, hE, e⟩ := S.exists_annulus b i (b.le_addPair i)
    have hbi := (isAnnulusMap_iff.2 ⟨E, x, hf, hx, hE, e⟩).cabledHomology b i (p b)
      (p (b.addPair i)) (hp b) (hp (b.addPair i))
    refine LinearMap.ext fun v => Eq.trans ?_ (LinearMap.congr_fun hb v)
    refine (congrArg (p (b.addPair i)) (S.directed.map_map h (b.le_addPair i) v).symm).trans ?_
    exact LinearMap.congr_fun hbi (S.map c b h v)

/-- In the rank-one theory an annulus map keeps the coefficient, so it is not zero. -/
theorem isAnnulusMap_coefficient_constantTheory :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n)
      (f : SymmetrizedCable (ConstantTheory.constantTheory ℚ) S k →ₗ[ℚ]
        SymmetrizedCable (ConstantTheory.constantTheory ℚ) S (addPair k i)),
      IsAnnulusMap i f →
      f (SymmetrizedCable.mk _ S k (DirectSum.of (ConstantTheory.Line ℚ) 0
          (ConstantTheory.scalar ℚ 0 1))) =
        SymmetrizedCable.mk _ S (addPair k i) (DirectSum.of (ConstantTheory.Line ℚ) 0
          (ConstantTheory.scalar ℚ 0 1)) := by
  intro n M S k i f hf
  obtain ⟨E, x, hx, -, he⟩ := hf
  let u : (ConstantTheory.constantTheory ℚ).space (cable S k) 0 := ConstantTheory.scalar ℚ 0 1
  refine (he 0 u).trans
    (congrArg (SymmetrizedCable.mk (ConstantTheory.constantTheory ℚ) S (addPair k i)) ?_)
  refine (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one E.surface
    fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => 0)
    (fun b : Option Unit => match b with
      | none => x
      | some () => u)).trans ?_
  refine congrArg _ (congrArg _ ?_)
  rw [Fintype.prod_option, Fintype.prod_unique]
  exact ((congrArg₂ (· * ·) ((isDot_constantTheory_iff x).1 hx)
    (ConstantTheory.coefficient_scalar ℚ 1))).trans (one_mul 1)

/-- In the rank-one theory every dotted annulus has a symmetrised map. -/
theorem exists_isAnnulusMap_constantTheory :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n),
      ∃ f : SymmetrizedCable (ConstantTheory.constantTheory ℚ) S k →ₗ[ℚ]
        SymmetrizedCable (ConstantTheory.constantTheory ℚ) S (addPair k i), IsAnnulusMap i f := by
  intro n M S k i
  let A₁ : Theory.{0} ℚ 1 := ConstantTheory.constantTheory ℚ
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus S k i
  let φ : (⨁ d, A₁.space (cable S k) d) →ₗ[ℚ] ℚ :=
    DirectSum.toModule ℚ (ℤ × ℤ) ℚ fun d => ConstantTheory.coefficient ℚ d
  have hφ : ∀ d (v : A₁.space (cable S k) d),
      φ (DirectSum.of (fun p => A₁.space (cable S k) p) d v) =
        ConstantTheory.coefficient ℚ d v := fun d v =>
    (congrArg φ (DirectSum.lof_eq_of ℚ _ _ _ _).symm).trans (DirectSum.toModule_lof ℚ _ _)
  have hspan : Submodule.span ℚ (cableBraidRelators A₁ S k) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨b, D, d, v, -, rfl⟩
    refine (map_sub φ _ _).trans (sub_eq_zero.2 ((hφ d v).trans ?_))
    refine Eq.trans ?_ (hφ _ _).symm
    refine Eq.trans ?_ (ConstantTheory.coefficient_scalar_prod
      (ConstantTheory.degree_one _ _) fun _ : Unit => v).symm
    simp
  let w : SymmetrizedCable A₁ S (addPair k i) := SymmetrizedCable.mk A₁ S (addPair k i)
    (DirectSum.of (ConstantTheory.Line ℚ) 0 (ConstantTheory.scalar ℚ 0 1))
  let f : SymmetrizedCable A₁ S k →ₗ[ℚ] SymmetrizedCable A₁ S (addPair k i) :=
    (LinearMap.toSpanSingleton ℚ _ w).comp (Submodule.liftQ _ φ hspan)
  refine ⟨f, E, ConstantTheory.scalar ℚ _ 1,
    (isDot_constantTheory_iff _).2 (ConstantTheory.coefficient_scalar ℚ 1), hE, fun d v => ?_⟩
  have hg : ∀ d (v : A₁.space (cable S k) d),
      f (SymmetrizedCable.mk A₁ S k (DirectSum.of (fun p => A₁.space (cable S k) p) d v)) =
        ConstantTheory.coefficient ℚ d v • w := fun d v => congrArg (· • w) (hφ d v)
  refine (hg d v).trans ((map_smul (SymmetrizedCable.mk A₁ S (addPair k i)) _ _).symm.trans
    (congrArg _ ?_))
  refine Eq.trans ?_ (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one E.surface
    fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
    (fun b : Option Unit => match b with
      | none => ConstantTheory.scalar ℚ _ 1
      | some () => v)).symm
  refine ((DirectSum.lof ℚ (ℤ × ℤ) (ConstantTheory.Line ℚ) 0).map_smul _ _).symm.trans
    (congrArg _ (((ConstantTheory.scalar ℚ 0).map_smul _ _).symm.trans (congrArg _ ?_)))
  rw [Fintype.prod_option, Fintype.prod_unique, smul_eq_mul, mul_one]
  exact ((congrArg (· * _) (ConstantTheory.coefficient_scalar ℚ 1)).trans (one_mul _)).symm

/-- In the rank-one theory a composite of annulus maps takes the unit to the unit. -/
theorem IsAnnulusComposite.unit {n : ℕ}
    {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {S : Knot.Tube M}
    {k k' : (Fin n → ℕ) × (Fin n → ℕ)}
    {f : SymmetrizedCable (ConstantTheory.constantTheory ℚ) S k →ₗ[ℚ]
      SymmetrizedCable (ConstantTheory.constantTheory ℚ) S k'} (h : IsAnnulusComposite f) :
    f (SymmetrizedCable.mk _ S k (DirectSum.of (ConstantTheory.Line ℚ) 0
        (ConstantTheory.scalar ℚ 0 1))) =
      SymmetrizedCable.mk _ S k' (DirectSum.of (ConstantTheory.Line ℚ) 0
        (ConstantTheory.scalar ℚ 0 1)) := by
  induction h with
  | refl => rfl
  | annulus _ hg ih =>
    exact (congrArg _ ih).trans (isAnnulusMap_coefficient_constantTheory S _ _ _ hg)

/-- In the rank-one theory a linear map is determined by the image of the unit. -/
theorem symmetrizedCable_constantTheory_ext {n : ℕ}
    {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {S : Knot.Tube M}
    {k : (Fin n → ℕ) × (Fin n → ℕ)} {W : Type} [AddCommGroup W] [Module ℚ W]
    {f g : SymmetrizedCable (ConstantTheory.constantTheory ℚ) S k →ₗ[ℚ] W}
    (h : f (SymmetrizedCable.mk _ S k (DirectSum.of (ConstantTheory.Line ℚ) 0
        (ConstantTheory.scalar ℚ 0 1))) =
      g (SymmetrizedCable.mk _ S k (DirectSum.of (ConstantTheory.Line ℚ) 0
        (ConstantTheory.scalar ℚ 0 1)))) : f = g := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext ℚ fun d => LinearMap.ext fun v => ?_)
  show f (SymmetrizedCable.mk _ S k (DirectSum.lof ℚ _ (ConstantTheory.Line ℚ) d v)) =
    g (SymmetrizedCable.mk _ S k (DirectSum.lof ℚ _ (ConstantTheory.Line ℚ) d v))
  let π := SymmetrizedCable.mk (ConstantTheory.constantTheory ℚ) S k
  rcases eq_or_ne d 0 with rfl | hd
  · let u := DirectSum.of (ConstantTheory.Line ℚ) 0 (ConstantTheory.scalar ℚ 0 1)
    let c := ConstantTheory.coefficient ℚ 0 v
    have hv : DirectSum.lof ℚ _ (ConstantTheory.Line ℚ) 0 v = c • u := by
      refine (congrArg _ (ConstantTheory.scalar_coefficient ℚ 0 v).symm).trans ?_
      refine (congrArg _ ((congrArg _ (mul_one c).symm).trans
        ((ConstantTheory.scalar ℚ 0).map_smul c 1))).trans ?_
      exact ((DirectSum.lof ℚ _ (ConstantTheory.Line ℚ) 0).map_smul c _).trans
        (congrArg (c • ·) (DirectSum.lof_eq_of ℚ _ _ _ _))
    refine (congrArg (fun z => f (π z)) hv).trans
      (Eq.trans ?_ (congrArg (fun z => g (π z)) hv).symm)
    exact ((congrArg f (π.map_smul c u)).trans (f.map_smul c _)).trans
      (Eq.trans (congrArg (c • ·) h) ((congrArg g (π.map_smul c u)).trans (g.map_smul c _)).symm)
  · have hv : v = 0 := (ConstantTheory.scalar_coefficient ℚ d v).symm.trans
      ((congrArg _ (ConstantTheory.coefficient_of_ne ℚ hd v)).trans (map_zero _))
    subst hv
    exact (congrArg (fun z => f (π z)) (map_zero _)).trans (Eq.trans
      (by simp only [map_zero]) (congrArg (fun z => g (π z)) (map_zero _)).symm)

/-- **Example.**  In the rank-one theory every framed link has exactly one cabling directed system
at each class. -/
theorem nonempty_unique_cablingSystem_constantTheory :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (β : Fin n → ℤ),
      Nonempty (Unique (CablingSystem (ConstantTheory.constantTheory ℚ) S β)) :=
  fun S β => nonempty_unique_cablingSystem (exists_isAnnulusMap_constantTheory S)
    (fun _ _ _ _ hf hg => symmetrizedCable_constantTheory_ext (hf.unit.trans hg.unit.symm)) β

/-- **A value.**  In it the arrows take the unit to the unit. -/
theorem isCablingMap_constantTheory_iff :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (β : Fin n → ℤ) (c c' : Multiplicity β) (_ : c ≤ c')
      (f : SymmetrizedCable (ConstantTheory.constantTheory ℚ) S c.1 →ₗ[ℚ]
        SymmetrizedCable (ConstantTheory.constantTheory ℚ) S c'.1),
      IsCablingMap f ↔
        f (SymmetrizedCable.mk _ S c.1 (DirectSum.of (ConstantTheory.Line ℚ) 0
            (ConstantTheory.scalar ℚ 0 1))) =
          SymmetrizedCable.mk _ S c'.1 (DirectSum.of (ConstantTheory.Line ℚ) 0
            (ConstantTheory.scalar ℚ 0 1)) := by
  intro n M S β c c' h f
  obtain ⟨U⟩ := nonempty_unique_cablingSystem_constantTheory S β
  refine ⟨?_, fun hf => ⟨U.default, h, symmetrizedCable_constantTheory_ext
    (hf.trans (U.default.isAnnulusComposite_map h).unit.symm)⟩⟩
  rintro ⟨S', h', rfl⟩
  exact (S'.isAnnulusComposite_map h').unit

/-- **Non-example.**  In it the zero map is no arrow. -/
theorem not_isCablingMap_zero :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (β : Fin n → ℤ) (c c' : Multiplicity β),
      ¬ IsCablingMap (0 : SymmetrizedCable (ConstantTheory.constantTheory ℚ) S c.1 →ₗ[ℚ]
        SymmetrizedCable (ConstantTheory.constantTheory ℚ) S c'.1) := by
  intro n M S β c c' h
  obtain ⟨-, hle, -⟩ := id h
  have h0 := (isCablingMap_constantTheory_iff S β c c' hle 0).1 h
  have := symmetrizedCable_constantTheory_nontrivial S c'.1
  refine zero_ne_one' ℚ (one_smul ℚ (0 : ℚ) ▸ ?_)
  have key : (LinearMap.id :
      SymmetrizedCable (ConstantTheory.constantTheory ℚ) S c'.1 →ₗ[ℚ] _) = 0 :=
    symmetrizedCable_constantTheory_ext (h0.symm.trans (LinearMap.zero_apply _).symm)
  obtain ⟨x, hx⟩ := exists_ne (0 : SymmetrizedCable (ConstantTheory.constantTheory ℚ) S c'.1)
  exact absurd (LinearMap.congr_fun key x) hx

section bidegree

/-- For `N = 2` the shift at the cable `L(r + α⁺, r + α⁻)` is `-2|r| - |α|`. -/
theorem symmetrizedCable_mk_mem_gradedPiece_two :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (B : Theory.{0} ℚ 2) (S : Knot.Tube M) (β : Fin n → ℤ) (r : Fin n → ℕ) (d : ℤ × ℤ)
      (v : B.space (cable S (fun i => r i + (β i).toNat, fun i => r i + (-β i).toNat)) d),
      SymmetrizedCable.mk B S _ (DirectSum.of
          (fun q => B.space (cable S (fun i => r i + (β i).toNat, fun i => r i + (-β i).toNat)) q)
          d v) ∈
        SymmetrizedCable.gradedPiece B S _ (d.1, d.2 - 2 * ∑ i, (r i : ℤ) - ∑ i, |β i|) := by
  intro n M B S β r d v
  refine SymmetrizedCable.mk_of_mem_gradedPiece _ v ?_
  have h : ∀ i, ((r i + (β i).toNat : ℕ) : ℤ) + (r i + (-β i).toNat : ℕ) = 2 * r i + |β i| := by
    intro i; rcases abs_cases (β i) with h | h <;> push_cast <;> omega
  refine Prod.ext (add_zero _) ?_
  simp only [Prod.snd_add, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  ring

/-- The shifted bidegrees span the symmetrised group. -/
theorem symmetrizedCable_iSup_gradedPiece (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    ⨆ p, SymmetrizedCable.gradedPiece A T k p = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := symmetrizedCable_mk_surjective (A := A) (T := T) k y
  induction x using DirectSum.induction_on with
  | zero => simp
  | of d v => exact Submodule.mem_iSup_of_mem _ (SymmetrizedCable.mk_of_mem_gradedPiece k v rfl)
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)

/-- The shifted bidegrees are independent: braid cobordisms keep the bidegree. -/
theorem symmetrizedCable_iSupIndep_gradedPiece (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    iSupIndep (SymmetrizedCable.gradedPiece A T k) := by
  let V : ℤ × ℤ → Type v := fun d => A.space (cable T k) d
  let S : Submodule R (⨁ d, V d) := Submodule.span R (cableBraidRelators A T k)
  let π (q : ℤ × ℤ) : (⨁ d, V d) →ₗ[R] ⨁ d, V d :=
    (DirectSum.lof R (ℤ × ℤ) V q).comp (DirectSum.component R (ℤ × ℤ) V q)
  have hπ : ∀ q d (v : V d), π q (DirectSum.lof R (ℤ × ℤ) V d v) =
      if d = q then DirectSum.lof R (ℤ × ℤ) V d v else 0 := by
    intro q d v
    change DirectSum.lof R _ _ q (DirectSum.component R _ _ q _) = _
    split_ifs with h
    · subst h
      rw [DirectSum.component.lof_self]
    · rw [DirectSum.component.of, dif_neg h, map_zero]
  have hS : ∀ q, S ≤ S.comap (π q) := by
    refine fun q => Submodule.span_le.2 ?_
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    have hd : (E.surface.degree N fun _ : Unit => d) = d := by
      simp [Surface.degree, hE.eulerCharacteristic_eq, Prod.mk_zero_zero]
    change π q _ ∈ S
    rw [map_sub, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, hπ, hπ]
    by_cases h : d = q
    · rw [if_pos h, if_pos (hd.trans h), DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      exact Submodule.subset_span ⟨b, E, d, v, hE, rfl⟩
    · rw [if_neg h, if_neg fun e => h (hd.symm.trans e), sub_zero]
      exact zero_mem S
  let s : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, p.2 + ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i))
  have hs : ∀ {p q}, s p = s q → p = q := fun h =>
    Prod.ext (Prod.ext_iff.1 h).1 (add_right_cancel (Prod.ext_iff.1 h).2)
  refine fun p => Submodule.disjoint_def.2 fun x hx hx' => ?_
  have h1 : S.mapQ S (π (s p)) (hS _) x = x := by
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hx
    exact congrArg S.mkQ ((hπ _ _ v).trans (if_pos rfl))
  refine h1.symm.trans (LinearMap.mem_ker.1 ((iSup₂_le fun q hq => ?_ :
    ⨆ (q) (_ : q ≠ p), SymmetrizedCable.gradedPiece A T k q ≤
      LinearMap.ker (S.mapQ S (π (s p)) (hS _))) hx'))
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact congrArg S.mkQ ((hπ _ _ v).trans (if_neg fun e => hq (hs e)))

/-- The arrows of a system keep the shifted bidegree, so it is a system of graded modules. -/
theorem IsCablingMap.map_gradedPiece_le {α : Fin m → ℤ} {c c' : Multiplicity α}
    {f : SymmetrizedCable A T c.1 →ₗ[R] SymmetrizedCable A T c'.1} (hf : IsCablingMap f)
    (p : ℤ × ℤ) : (SymmetrizedCable.gradedPiece A T c.1 p).map f ≤
      SymmetrizedCable.gradedPiece A T c'.1 p := by
  obtain ⟨S, h, rfl⟩ := hf
  exact (S.isAnnulusComposite_map h).map_gradedPiece_le p

/-- The natural map to the cabled homology keeps the bidegree. -/
theorem symmetrizedCable_gradedPiece_toCabledHomology {α : Fin m → ℤ} (k : Multiplicity α)
    (f : SymmetrizedCable A T k.1 →ₗ[R] CabledHomology A T α)
    (hf : ∀ d v, f (SymmetrizedCable.mk A T k.1 (DirectSum.of _ d v)) =
      CabledHomology.mk k.1 k.2 d v) (p : ℤ × ℤ) :
    (SymmetrizedCable.gradedPiece A T k.1 p).map f ≤ CabledHomology.gradedPiece A T α p := by
  rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
  rw [DirectSum.lof_eq_of, hf]
  refine Submodule.subset_span ⟨k.1, k.2, _, v, ?_, rfl⟩
  refine Prod.ext (add_zero _) ?_
  simp only [Prod.snd_add]
  ring

/-- **A value.**  For `N = 2`, in the theory with rank one in every bidegree, the unit of bidegree
`d` of a cable has the quantum degree lowered by the number of parallels, and no other. -/
theorem shiftedTheory_mem_gradedPiece_iff :
    ∀ {n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (S : Knot.Tube M) (k : (Fin n → ℕ) × (Fin n → ℕ)) (d p : ℤ × ℤ),
      SymmetrizedCable.mk (ShiftedTheory.shiftedTheory ℚ 2) S k
          (DirectSum.of (fun _ : ℤ × ℤ => ℚ) d 1) ∈
        SymmetrizedCable.gradedPiece (ShiftedTheory.shiftedTheory ℚ 2) S k p ↔
      p = (d.1, d.2 - ∑ i, ((k.1 i : ℤ) + k.2 i)) := by
  intro n M S k d p
  let B := ShiftedTheory.shiftedTheory ℚ 2
  have hrel : Submodule.span ℚ (cableBraidRelators B S k) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    have hd : (E.surface.degree 2 fun _ : Unit => d) = d := by
      simp [Surface.degree, hE.eulerCharacteristic_eq, Prod.mk_zero_zero]
    have hv : (show ℚ from B.evaluate E (fun _ => d) (fun _ => v)) = (show ℚ from v) :=
      (ShiftedTheory.oddFreeProduct_apply _ _ _).trans
        ((if_pos fun _ _ _ _ => Subsingleton.elim _ _).trans
          (Fintype.prod_unique fun _ : Unit => (show ℚ from v)))
    exact sub_eq_zero.2 ((congrArg (fun q => DirectSum.of (fun _ : ℤ × ℤ => ℚ) q
      (show ℚ from v)) hd).symm.trans
        (congrArg (DirectSum.of (fun _ : ℤ × ℤ => ℚ) _) hv.symm))
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, h⟩
    have h' := (Submodule.Quotient.eq _).1 h
    rw [hrel, Submodule.mem_bot] at h'
    have he := (ShiftedTheory.eq_of_of_eq ℚ
      ((DirectSum.lof_eq_of ℚ _ (fun _ : ℤ × ℤ => ℚ) _ _).symm.trans (sub_eq_zero.1 h'))).2
        one_ne_zero
    rw [← he]
    ext
    · rfl
    · simp only
      push_cast
      ring
  · rintro rfl
    refine SymmetrizedCable.mk_of_mem_gradedPiece (A := B) k _ ?_
    refine Prod.ext (add_zero _) ?_
    simp only [Prod.snd_add]
    push_cast
    ring

end bidegree

/-- The map of a braid cobordism on the homology of the cable, of all bidegrees. -/
def cableBraidMap (A : Theory.{v} R N) {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) :
    (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T k) d :=
  DirectSum.toModule R (ℤ × ℤ) _ fun d =>
    (DirectSum.lof R (ℤ × ℤ) (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)).comp
      ((A.evaluate E fun _ => d).toLinearMap (fun _ => 0) ())

/-- **The symmetrisation of the source.**  Over a field of characteristic zero, where the braid
cobordisms act through the symmetric groups, the symmetrised group is the subspace of the classes
fixed by all braid cobordisms: the projection restricts to an isomorphism of it. -/
theorem symmetrizedCable_fixed_bijective {F : Type w} [Field F] [CharZero F]
    (A : Theory.{v} F N) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (h : A.FactorsThroughSymmetricGroups T k) :
    ∃ S : Submodule F (⨁ d, A.space (cable T k) d),
      (∀ x, x ∈ S ↔ ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
        E.IsBraid T b → cableBraidMap A E x = x) ∧
      Function.Bijective ((SymmetrizedCable.mk A T k).comp S.subtype) := by
  classical
  obtain ⟨act, hact⟩ := h
  let V := ⨁ d, A.space (cable T k) d
  let ρ : CablePerm k → V →ₗ[F] V := fun σ =>
    DirectSum.toModule F (ℤ × ℤ) V fun d =>
      (DirectSum.lof F (ℤ × ℤ) (fun p => A.space (cable T k) p) d).comp (act σ d).toLinearMap
  have hρ : ∀ σ d v, ρ σ (DirectSum.lof F (ℤ × ℤ) (fun p => A.space (cable T k) p) d v) =
      DirectSum.lof F (ℤ × ℤ) (fun p => A.space (cable T k) p) d (act σ d v) :=
    fun σ d v => DirectSum.toModule_lof F _ _
  have hb : ∀ (b : CableBraid k) E, E.IsBraid T b → cableBraidMap A E = ρ b.perm := fun b E hE => by
    refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, cableBraidMap]
    rw [DirectSum.toModule_lof, hρ]
    simp only [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, DirectSum.lof_eq_of]
    refine Eq.trans (congrArg _ (congrArg _ (funext fun u => ?_))) (hact b E hE d v)
    simp
  have hσ : ∀ σ, ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      E.IsBraid T b ∧ b.perm = σ := fun σ => by
    obtain ⟨b, rfl⟩ := exists_cableBraid_perm σ
    obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
    exact ⟨b, E, hE, rfl⟩
  have hmul : ∀ σ τ x, ρ σ (ρ τ x) = ρ (σ * τ) x := fun σ τ x => by
    refine LinearMap.congr_fun (f := (ρ σ).comp (ρ τ)) ?_ x
    refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, hρ, map_mul]
    rfl
  let S : Submodule F V := ⨅ σ, LinearMap.ker (ρ σ - LinearMap.id)
  have hS : ∀ x, x ∈ S ↔ ∀ σ, ρ σ x = x := fun x => by simp [S, sub_eq_zero]
  refine ⟨S, fun x => ?_, ?_⟩
  · refine (hS x).trans ⟨fun hx b E hE => ?_, fun hx σ => ?_⟩
    · rw [hb b E hE]; exact hx _
    · obtain ⟨b, E, hE, rfl⟩ := hσ σ
      rw [← hb b E hE]; exact hx b E hE
  let P : V →ₗ[F] V := ∑ σ, ρ σ
  have hP : ∀ τ x, P (ρ τ x) = P x := fun τ x => by
    simp only [P, LinearMap.coe_sum, Finset.sum_apply, hmul]
    exact Fintype.sum_bijective (· * τ) (Group.mulRight_bijective τ) _ _ fun _ => rfl
  have hPS : ∀ x, P x ∈ S := fun x => (hS _).2 fun τ => by
    simp only [P, LinearMap.coe_sum, Finset.sum_apply, map_sum, hmul]
    exact Fintype.sum_bijective (τ * ·) (Group.mulLeft_bijective τ) _ _ fun _ => rfl
  have hc : (Fintype.card (CablePerm k) : F) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hfix : ∀ x ∈ S, P x = (Fintype.card (CablePerm k) : F) • x := fun x hx => by
    simp only [P, LinearMap.coe_sum, Finset.sum_apply, (hS x).1 hx, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hker : Submodule.span F (cableBraidRelators A T k) ≤ LinearMap.ker P := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hact b E hE d v]
    rw [map_sub, ← DirectSum.lof_eq_of F, ← DirectSum.lof_eq_of F, ← hρ, hP, sub_self]
  have hmk : ∀ σ x, SymmetrizedCable.mk A T k (ρ σ x) = SymmetrizedCable.mk A T k x := fun σ x => by
    obtain ⟨b, E, hE, rfl⟩ := hσ σ
    refine LinearMap.congr_fun (f := (SymmetrizedCable.mk A T k).comp (ρ b.perm)) ?_ x
    refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply]
    rw [hρ]
    simp only [DirectSum.lof_eq_of]
    rw [← hact b E hE d v]
    exact symmetrizedCable_mk_braid k b E hE d v
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · have h0 : P x = 0 := hker ((Submodule.Quotient.mk_eq_zero _).1 hx)
    rw [hfix x x.2] at h0
    exact Subtype.ext ((smul_eq_zero.1 h0).resolve_left hc)
  · obtain ⟨y, rfl⟩ := symmetrizedCable_mk_surjective (A := A) k y
    refine ⟨⟨(Fintype.card (CablePerm k) : F)⁻¹ • P y, S.smul_mem _ (hPS y)⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_smul, P, LinearMap.coe_sum,
      Finset.sum_apply, map_sum, hmk, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hc, one_smul]

section colours

open FloerLinks.ColouringTheory (colouringTheory)
open FurtherNotions.StrandValues (strandValues strandValuesEquiv)

/-- **A value with an action that is not trivial.**  In the theory of colourings of components the
dimension of the symmetrised group of `L(k⁺, k⁻)` is the number of multisets of colours, one of as
many colours as there are parallels for each component and direction. -/
theorem finrank_symmetrizedCable_colouringTheory :
    ∀ {C : Type} [Finite C] {n : ℕ}
      {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (S : Knot.Tube M)
      (k : (Fin n → ℕ) × (Fin n → ℕ)),
      Module.finrank ℚ (SymmetrizedCable (colouringTheory C ℚ) S k) =
        ∏ i, (Nat.card C).multichoose (k.1 i) * (Nat.card C).multichoose (k.2 i) :=
  fun S k => FurtherNotions.StrandValues.finrank_symmetrizedCable S k ℚ

/-- **Which parallels are exchanged.**  With two colours, two parallels of one direction leave `3`
of the `4` dimensions, and two of opposite directions leave all `4`: braids exchange parallels of
the same direction only. -/
theorem finrank_symmetrizedCable_twoColours :
    ∀ {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (S : Knot.Tube M),
      Module.finrank ℚ (SymmetrizedCable (colouringTheory (Fin 2) ℚ) S
        (fun _ => 2, fun _ => 0)) = 3 ∧
      Module.finrank ℚ (SymmetrizedCable (colouringTheory (Fin 2) ℚ) S
        (fun _ => 1, fun _ => 1)) = 4 := by
  intro M S
  constructor <;> rw [finrank_symmetrizedCable_colouringTheory] <;> simp

/-- **The geometry of the dotted annulus.**  In the theory of colourings the maps of dotted annuli
are these, one for all weights `x` with the sum `1`: a class with the values `u` at the colourings
of the parallels goes to one that vanishes unless the two new parallels have one colour `y`, and is
`x y` times the value of `u` at the colours of the old parallels if they have. -/
theorem isAnnulusMap_colouringTheory_iff {C : Type} [Fintype C] [DecidableEq C]
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {f : SymmetrizedCable (colouringTheory C ℚ) T k →ₗ[ℚ]
      SymmetrizedCable (colouringTheory C ℚ) T (addPair k i)} :
    IsAnnulusMap i f ↔ ∃ x : C → ℚ, ∑ y, x y = 1 ∧ ∀ v w,
      (∀ c : Strand (addPair k i) → C, strandValues C ℚ T (addPair k i) w c =
          if c (Strand.born k i true) = c (Strand.born k i false) then
            x (c (Strand.born k i true)) * strandValues C ℚ T k v (c ∘ Strand.old i) else 0) →
        f (SymmetrizedCable.mk _ T k v) = SymmetrizedCable.mk _ T (addPair k i) w := by
  refine (FurtherNotions.StrandValues.isAnnulusMap_iff T).trans (exists_congr fun x =>
    and_congr_right fun _ => ⟨fun h v w hw => ?_, fun h u => h _ _ fun c => ?_⟩)
  · have e := h (strandValuesEquiv C ℚ T k v)
    rw [LinearEquiv.symm_apply_apply] at e
    exact e.trans (congrArg _ ((LinearEquiv.symm_apply_eq _).2 (funext fun c => (hw c).symm)))
  · refine (congrFun ((strandValuesEquiv C ℚ T (addPair k i)).apply_symm_apply _) c).trans ?_
    exact if_congr Iff.rfl (congrArg _
      (congrFun ((strandValuesEquiv C ℚ T k).apply_symm_apply u) _).symm) rfl

/-- **The geometry of the system.**  In the theory of colourings the arrow of a cabling directed
system to the cable with a further pair gives the two new parallels one colour `y`, with weights
`x y` of sum `1`. -/
theorem cablingSystem_colouringTheory {C : Type} [Fintype C] [DecidableEq C] {α : Fin m → ℤ}
    (S : CablingSystem (colouringTheory C ℚ) T α) (c : Multiplicity α) (i : Fin m) :
    ∃ x : C → ℚ, ∑ y, x y = 1 ∧ ∀ v w,
      (∀ b : Strand (addPair c.1 i) → C, strandValues C ℚ T (addPair c.1 i) w b =
          if b (Strand.born c.1 i true) = b (Strand.born c.1 i false) then
            x (b (Strand.born c.1 i true)) * strandValues C ℚ T c.1 v (b ∘ Strand.old i) else 0) →
        S.map c (c.addPair i) (c.le_addPair i) (SymmetrizedCable.mk _ T c.1 v) =
          SymmetrizedCable.mk _ T (addPair c.1 i) w :=
  isAnnulusMap_colouringTheory_iff.1 (isAnnulusMap_iff.2 (S.exists_annulus c i _))

/-- **Systems with groups of many dimensions.**  In the theory of colourings each colour `y` gives a
cabling directed system of every framed link at every class: the one whose arrows give the further
parallels the colour `y`. -/
theorem exists_cablingSystem_colouringTheory :
    ∀ {C : Type} [Fintype C] [DecidableEq C] (y : C) {n : ℕ}
      {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (S : Knot.Tube M)
      (β : Fin n → ℤ), ∃ Φ : CablingSystem (colouringTheory C ℚ) S β,
        ∀ (c : Multiplicity β) (i : Fin n) v w,
          (∀ b : Strand (addPair c.1 i) → C, strandValues C ℚ S (addPair c.1 i) w b =
              if b (Strand.born c.1 i true) = y ∧ b (Strand.born c.1 i false) = y then
                strandValues C ℚ S c.1 v (b ∘ Strand.old i) else 0) →
            Φ.map c (c.addPair i) (c.le_addPair i) (SymmetrizedCable.mk _ S c.1 v) =
              SymmetrizedCable.mk _ S (addPair c.1 i) w := by
  intro C _ _ y n M S β
  obtain ⟨Φ, hΦ⟩ := FurtherNotions.StrandValues.exists_cablingSystem S (R := ℚ) y β
  refine ⟨Φ, fun c i v w hw => ?_⟩
  have e := hΦ c i (strandValuesEquiv C ℚ S c.1 v)
  rw [LinearEquiv.symm_apply_apply] at e
  refine e.trans (congrArg _ ((LinearEquiv.symm_apply_eq _).2 (funext fun b => ?_)))
  refine Eq.trans ?_ (hw b).symm
  change (if b (Strand.born c.1 i true) = b (Strand.born c.1 i false) then
    (Pi.single y 1 : C → ℚ) (b (Strand.born c.1 i true)) *
      strandValues C ℚ S c.1 v (b ∘ Strand.old i) else 0) = _
  by_cases h1 : b (Strand.born c.1 i true) = y
  · by_cases h2 : b (Strand.born c.1 i false) = y
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
  · simp [h1]

end colours

section fewParallels

/-- **Opposite parallels are not interchanged.**  If the braids act through the symmetric groups, as
on `gl₂` homology, and a cable has at most one parallel of each direction of each component, nothing
is identified: the symmetrised group is the homology of the cable. -/
theorem symmetrizedCable_mk_bijective_of_factors {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (h : A.FactorsThroughSymmetricGroups T k) (hk : ∀ i, k.1 i ≤ 1 ∧ k.2 i ≤ 1) :
    Function.Bijective (SymmetrizedCable.mk A T k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, symmetrizedCable_mk_surjective k⟩
  obtain ⟨act, hact⟩ := h
  have hperm : ∀ σ : CablePerm k, σ = 1 := fun σ => funext fun i => by
    have h1 : Subsingleton (Fin (k.1 i)) := Fin.subsingleton_iff_le_one.2 (hk i).1
    have h2 : Subsingleton (Fin (k.2 i)) := Fin.subsingleton_iff_le_one.2 (hk i).2
    exact Subsingleton.elim _ _
  have hspan : Submodule.span R (cableBraidRelators A T k) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    rw [hact b E hE d v, hperm b.perm, map_one]
    exact sub_self _
  have hx' := (Submodule.Quotient.mk_eq_zero _).1 hx
  rwa [hspan, Submodule.mem_bot] at hx'

/-- **Where nothing is identified.**  If a cable has at most one parallel of each component, the
symmetrised group is the homology of the cable. -/
theorem symmetrizedCable_mk_bijective (A : Theory.{v} R N) (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (hk : ∀ i, k.1 i + k.2 i ≤ 1) :
    Function.Bijective (SymmetrizedCable.mk A T k) :=
  symmetrizedCable_mk_bijective_of_factors
    (Theory.factorsThroughSymmetricGroups_of_neighbourTwist fun l i => by
      have := hk l
      exact absurd i.2 (by omega))
    fun i => by
      have := hk i
      omega

/-- Out of such a cable the maps of dotted annuli exist as soon as there is a dot. -/
theorem exists_isAnnulusMap_of_le_one {x : A.space roundUnknot (0, (N : ℤ) - 1)} (hx : A.IsDot x)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (hk : ∀ i, k.1 i + k.2 i ≤ 1) (i : Fin m) :
    ∃ f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i), IsAnnulusMap i f := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
  obtain ⟨φ, -, hφ⟩ := StatementNotions.IsPairInsertion.exists_inTheory (A := A) ⟨hx, hE⟩
  let e := LinearEquiv.ofBijective _ (symmetrizedCable_mk_bijective A T hk)
  let Φ : (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T (addPair k i)) d :=
    DirectSum.toModule R (ℤ × ℤ) _ fun d =>
      (DirectSum.lof R (ℤ × ℤ) (fun p => A.space (cable T (addPair k i)) p) _).comp (φ d)
  refine ⟨(SymmetrizedCable.mk A T (addPair k i)).comp (Φ.comp e.symm.toLinearMap), E, x, hx, hE,
    fun d v => congrArg (SymmetrizedCable.mk A T (addPair k i)) ?_⟩
  refine Eq.trans ?_ (hφ d v).symm
  refine (congrArg Φ (e.symm_apply_apply _)).trans ?_
  rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

end fewParallels

section khRTwo

variable {F : Type} [Field F] [CharZero F] {B : Theory.{0} F 2}

/-- **A value of `gl₂` homology**: the empty cable has a line. -/
theorem finrank_symmetrizedCable_zero_khRTwo (hB : B.IsKhRTwo) (T : Knot.Tube L) :
    Module.finrank F (SymmetrizedCable B T (0, 0)) = 1 := by
  rw [← (LinearEquiv.ofBijective _
    (symmetrizedCable_mk_bijective B T (k := (0, 0)) fun _ => zero_le_one)).finrank_eq]
  have hS : IsEmpty (Strand ((0, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :=
    ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩
  have hc : cable T (0, 0) = emptySphereLink := OrientedFramedLink.ext
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
  rw [hc]
  obtain ⟨e⟩ := KhovanovTheorySanity.space_empty hB
  refine Eq.trans (LinearEquiv.ofBijective
    (DirectSum.lof F (ℤ × ℤ) (fun d => B.space emptySphereLink d) (0, 0))
    ⟨DirectSum.of_injective _, fun x => ?_⟩).finrank_eq.symm
    (e.finrank_eq.trans (Module.finrank_self F))
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v + w, map_add _ _ _⟩
  | of d v =>
    by_cases hd : d = (0, 0)
    · subst hd
      exact ⟨v, rfl⟩
    · refine ⟨0, ?_⟩
      rw [KhovanovTheorySanity.space_empty_eq_zero hB d v hd, map_zero, map_zero]

/-- **The choices of the annulus and the dot are harmless.**  In `gl₂` Khovanov–Rozansky homology
all dotted annuli born along a component induce one map of the symmetrised groups. -/
theorem isAnnulusMap_unique_khRTwo (hB : B.IsKhRTwo) {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {f g : SymmetrizedCable B T k →ₗ[F] SymmetrizedCable B T (addPair k i)}
    (hf : IsAnnulusMap i f) (hg : IsAnnulusMap i g) : f = g := by
  obtain ⟨E, x, hx, hE, hf⟩ := hf
  obtain ⟨E', y, hy, hE', hg⟩ := hg
  obtain ⟨φ, h, hφ⟩ := StatementNotions.IsPairInsertion.exists_inTheory (A := B) ⟨hx, hE⟩
  obtain ⟨ψ, h', hψ⟩ := StatementNotions.IsPairInsertion.exists_inTheory (A := B) ⟨hy, hE'⟩
  obtain rfl : φ = ψ := (StatementNotions.PairInsertionSanity.existsUnique_inTheory
    ⟨x, hx, fun y hy => Theory.isDot_unique hB.hasUnlinkValues hy hx⟩ T k i).unique h h'
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_)
  have e := ((hf d v).trans (congrArg (SymmetrizedCable.mk B T (addPair k i))
    ((hφ d v).trans (hψ d v).symm))).trans (hg d v).symm
  rw [← DirectSum.lof_eq_of F] at e
  exact e

/-- **The first maps of the system.**  In `gl₂` homology exactly one map of dotted annuli along a
component starts at a cable with at most one parallel of each component. -/
theorem existsUnique_isAnnulusMap_khRTwo (hB : B.IsKhRTwo) (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (hk : ∀ i, k.1 i + k.2 i ≤ 1) (i : Fin m) :
    ∃! f : SymmetrizedCable B T k →ₗ[F] SymmetrizedCable B T (addPair k i), IsAnnulusMap i f := by
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hB
  exact existsUnique_of_exists_of_unique (exists_isAnnulusMap_of_le_one hx hk i) fun _ _ =>
    isAnnulusMap_unique_khRTwo hB

/-- **The system of a framed link is unique** in `gl₂` homology. -/
theorem subsingleton_cablingSystem_khRTwo (hB : B.IsKhRTwo) (T : Knot.Tube L) (α : Fin m → ℤ) :
    Subsingleton (CablingSystem B T α) := by
  refine ⟨fun S S' => ?_⟩
  have hid : ∀ (S : CablingSystem B T α) (c : Multiplicity α), S.map c c le_rfl = LinearMap.id :=
    fun S c => LinearMap.ext fun v => S.directed.map_self v
  have hstep : ∀ (S : CablingSystem B T α) (c b : Multiplicity α) (h : c ≤ b) (i : Fin m),
      S.map c (b.addPair i) (h.trans (b.le_addPair i)) =
        S.map b (b.addPair i) (b.le_addPair i) ∘ₗ S.map c b h := fun S c b h i =>
    LinearMap.ext fun v => (S.directed.map_map h (b.le_addPair i) v).symm
  have e : S.map = S'.map := funext fun c => funext fun c' => funext fun h => by
    refine Multiplicity.induction_addPair (P := fun c' h => S.map c c' h = S'.map c c' h)
      ((hid S c).trans (hid S' c).symm) (fun b i h hb => ?_) h
    rw [hstep S c b h i, hstep S' c b h i, hb, isAnnulusMap_unique_khRTwo hB
      (isAnnulusMap_iff.2 (S.exists_annulus b i _)) (isAnnulusMap_iff.2 (S'.exists_annulus b i _))]
  obtain ⟨φ, _, _⟩ := S
  obtain ⟨φ', _, _⟩ := S'
  obtain rfl : φ = φ' := e
  rfl

end khRTwo

section hopfLink

/-- **The cabling system of `S² × S²`.**  The Hopf link has tubes with framings `0`.  In `gl₂`
homology exactly one map of dotted annuli along each component starts at the Hopf link itself, one
strand with one belt. -/
theorem exists_tube_hopfLink :
    ∃ T : Knot.Tube Knot.hopfLink.toSphere, T.IsZeroFramed ∧ ∀ B : Theory.{0} ℚ 2, B.IsKhRTwo →
      ∀ i, ∃! f : SymmetrizedCable B T (fun _ => 1, fun _ => 0) →ₗ[ℚ]
        SymmetrizedCable B T (addPair (fun _ => 1, fun _ => 0) i), IsAnnulusMap i f := by
  obtain ⟨T, hT⟩ := Knot.Tube.exists_isZeroFramed_sphere Knot.hopfLink.toSphere
  exact ⟨T, hT, fun B hB i => existsUnique_isAnnulusMap_khRTwo hB T (fun _ => le_rfl) i⟩

/-- **Belts around strands.**  With two colours, `n` strands of the first component of the Hopf link
with `j` belts of the second, all directed alike, have `(n + 1) (j + 1)` dimensions. -/
theorem finrank_symmetrizedCable_hopfLink (T : Knot.Tube Knot.hopfLink.toSphere) (n j : ℕ) :
    Module.finrank ℚ (SymmetrizedCable
      (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ) T (![n, j], 0)) =
        (n + 1) * (j + 1) := by
  rw [finrank_symmetrizedCable_colouringTheory]
  simp [Fin.prod_univ_two, Nat.multichoose_two]

end hopfLink

end Lasagna

end
