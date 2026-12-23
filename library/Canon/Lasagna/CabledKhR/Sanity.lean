/-
Tests for cabled Khovanov–Rozansky homology.
-/
import Canon.Lasagna.CabledHomology.Sanity
import Canon.Lasagna.CabledKhR
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Lasagna.WeightedColouring.ThirdRoots
import Canon.Lemmas.StatementNotions.Lasagna.BraidClasses
import Canon.Lemmas.StatementNotions.Lasagna.CabledKhR
import Canon.Lemmas.StatementNotions.PairInsertion.Colours
import Canon.Models.FurtherNotions.CableSystem
import Canon.Models.StatementNotions.StrandAction
import Canon.StatementNotions.PairInsertion.Sanity

/-!
# Tests for cabled Khovanov–Rozansky homology

* The dotted annulus cobordism is an annulus with a dot for the label of its ball.  From every cable
  of a framed link there is one along each component, for every `N`; the label `0` gives none.
  Functorial `gl_N` homology has one dot, and the annulus raises the quantum degree by `2 (N - 1)`.
  In the theory of colourings it gives its two new parallels one colour.
* On `gl₂` homology all dotted annuli born along a component have one map.  For the Hopf link with
  framings `0`, from which `S² × S²` is made, these maps belong to a directed system.
* The permutations of parallels act in at most one way; pure braids act as the identity and braids
  run one after the other act by the product.  In the theory of colourings the action moves colours
  and is not trivial.
* In the cabled homology a class equals its images under permutations and dotted annuli, annuli with
  fewer dots vanish, and the quotient is universal with these properties: it is the colimit.
* It is the cabled homology of the lasagna algebra; with the shifted bidegrees it is graded.
* For a link without components it is one line, that of the unit of the empty link.
* In the rank-one theory the relators do not contain the unit, and with three colours they do not
  for any `N`; for `N = 3` the annuli without dots kill a pair of parallels of the great circle.
  In the theory of colourings a class and its image under a permutation of parallels differ by
  relators.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric StatementNotions FoamCat Lasagna
open FloerLinks.ColouringTheory (colouringTheory colours values)

namespace FurtherTheory

attribute [local instance] optionOrder

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {α : Fin m → ℤ}

section General

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}

/-! ### The dotted annulus -/

/-- The dotted annulus cobordism is the annulus with a ball whose label is a dot. -/
theorem isDottedAnnulusCobordism_iff {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1))}
    {x : A.space roundUnknot (0, (N : ℤ) - 1)} :
    IsDottedAnnulusCobordism A T i E x ↔ E.IsDottedAnnulus T i ∧ A.IsDot x :=
  and_comm

/-- **The degree of the annulus.**  The map of the annulus with `N - 1` dots raises the quantum
degree by `2 (N - 1)`, which is what a further pair of parallels lowers the shift by. -/
theorem degree_isDottedAnnulusCobordism {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1))}
    {x : A.space roundUnknot (0, (N : ℤ) - 1)} (h : IsDottedAnnulusCobordism A T i E x)
    (d : ℤ × ℤ) :
    (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) =
      (d.1, d.2 + 2 * ((N : ℤ) - 1)) := by
  have hE : E.IsDottedAnnulus T i := h.2
  simp only [Surface.degree, hE.eulerCharacteristic_eq, Fintype.sum_option, Finset.univ_unique,
    Finset.sum_singleton, Option.elim]
  refine Prod.ext (by simp) ?_
  simp
  ring

/-- **Every framed link has its annuli.**  From each cable an annulus is born along each component.
In the theory with rank one in every bidegree it is a dotted annulus for the label `1` and for no
other. -/
theorem exists_isDottedAnnulusCobordism_cable : ∀ (N : ℕ) {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m),
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
        (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)),
      ∀ x, IsDottedAnnulusCobordism (ShiftedTheory.shiftedTheory ℚ N) T i E x ↔
        (show ℚ from x) = 1 := by
  intro N m L T k i
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
  exact ⟨E, fun x => ⟨fun h => (isDot_shiftedTheory_iff N x).1 h.1,
    fun h => ⟨(isDot_shiftedTheory_iff N x).2 h, hE⟩⟩⟩

/-- **The new parallels belong together.**  In the theory of colourings of the components of links a
dotted annulus gives its two new parallels one colour `y` and leaves the colours of the old ones.
The values of its label at the colours `y` are the weights; their sum is `1`. -/
theorem values_isDottedAnnulusCobordism {C R : Type} [Fintype C] [DecidableEq C] [CommRing R]
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1))}
    {x : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)}
    (h : IsDottedAnnulusCobordism (colouringTheory C R) T i E x) :
    ∑ y, values C R roundUnknot _ x (LocallyConstant.const _ y) = 1 ∧
      ∀ (d : ℤ × ℤ) (v : (colouringTheory C R).space (cable T k) d)
        (e : LocallyConstant (cable T (addPair k i)).carrier C),
        values C R (cable T (addPair k i)) _ ((colouringTheory C R).evaluate E
            (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d) fun b => match b with
              | none => x
              | some () => v) e =
          if colours T e (Strand.born k i true) = colours T e (Strand.born k i false) then
            values C R roundUnknot _ x
                (LocallyConstant.const _ (colours T e (Strand.born k i true))) *
              values C R _ d v ((colours T).symm fun a => colours T e (Strand.old i a))
          else 0 :=
  ⟨FloerLinks.ColouringTheory.isDot_iff.1 h.1, fun _ _ e => values_dottedAnnulus h.2 rfl e⟩

/-- **The choice of the annulus and of its dot is harmless**: on `gl₂` homology all dotted annuli
born along one component have the same map. -/
theorem evaluate_isDottedAnnulusCobordism_eq {F : Type} [Field F] [CharZero F]
    (K : {A : Theory.{0} F 2 // A.IsKhRTwo}) {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {E E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1))}
    {x x' : K.1.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
    (h : IsDottedAnnulusCobordism K.1 T i E x) (h' : IsDottedAnnulusCobordism K.1 T i E' x')
    (d : ℤ × ℤ) (v : K.1.space (cable T k) d) :
    DirectSum.of (fun p => K.1.space (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)) p)
        (E.surface.degree 2 fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
        (K.1.evaluate E (fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) =
      DirectSum.of (fun p => K.1.space (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)) p)
        (E'.surface.degree 2 fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
        (K.1.evaluate E' (fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x'
          | some () => v) := by
  obtain ⟨φ, hφ, hE⟩ := IsPairInsertion.exists_inTheory h
  obtain ⟨ψ, hψ, hE'⟩ := IsPairInsertion.exists_inTheory h'
  obtain rfl : φ = ψ := (PairInsertionSanity.existsUnique_inTheory
    ⟨x, h.1, fun y hy => Theory.isDot_unique K.2.hasUnlinkValues hy h.1⟩ T k i).unique hφ hψ
  exact (hE d v).trans (hE' d v).symm

/-- **The directed system of `S² × S²`.**  The Hopf link has tubes with framings `0`.  From each of
its cables there are dotted annuli along both components.  On `gl₂` homology their maps are the
first maps of a directed system on the cables of one class. -/
theorem exists_directedSystem_hopfLink :
    ∃ T : Knot.Tube Knot.hopfLink.toSphere, T.IsZeroFramed ∧
      ∀ (K : {A : Theory.{0} ℚ 2 // A.IsKhRTwo}) (α : Fin 2 → ℤ),
        (∀ (c : Multiplicity α) i, ∃ E x, IsDottedAnnulusCobordism K.1 T (k := c.1) i E x) ∧
        ∃ φ : ∀ c c' : Multiplicity α, c ≤ c' →
            (⨁ d, K.1.space (cable T c.1) d) →ₗ[ℚ] ⨁ d, K.1.space (cable T c'.1) d,
          DirectedSystem (fun c : Multiplicity α => ⨁ d, K.1.space (cable T c.1) d)
            (fun c c' h => φ c c' h) ∧
          ∀ (c : Multiplicity α) i h E x, IsDottedAnnulusCobordism K.1 T (k := c.1) i E x →
            ∀ d (v : K.1.space (cable T c.1) d),
              φ c (c.addPair i) h (DirectSum.of (fun p => K.1.space (cable T c.1) p) d v) =
                DirectSum.of (fun p => K.1.space (cable T (c.addPair i).1) p)
                  (E.surface.degree 2 fun b : Option Unit =>
                    b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
                  (K.1.evaluate E (fun b : Option Unit =>
                    b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d) fun b => match b with
                    | none => x
                    | some () => v) := by
  obtain ⟨T, hT⟩ := Knot.Tube.exists_isZeroFramed_sphere Knot.hopfLink.toSphere
  refine ⟨T, hT, fun K α => ⟨fun c i => ?_, FurtherNotions.exists_directedSystem_dottedAnnulus K T α⟩⟩
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T c.1 i
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo K.2
  exact ⟨E, x, hx, hE⟩

/-! ### The action of the permutations -/

/-- There is an action exactly when the braid action factors through the symmetric groups. -/
theorem exists_braidsActBy_iff {k : (Fin m → ℕ) × (Fin m → ℕ)} :
    (∃! ρ, BraidsActBy A T k ρ) ↔ A.FactorsThroughSymmetricGroups T k :=
  CabledKhR.factorsThroughSymmetricGroups_iff.symm

/-- **Example.**  In the theory of colourings of the components of links, the two-dimensional field
theory of a product of copies of `ℚ`, the permutations act by moving colours. -/
theorem braidsActBy_colouringTheory {C : Type} [Finite C]
    (S : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    BraidsActBy (FloerLinks.ColouringTheory.colouringTheory C ℚ) S k
      (FloerLinks.ColouringTheory.permute C ℚ S k) :=
  fun _ _ hE d v => FloerLinks.ColouringTheory.of_evaluate_braid hE d v

end General

section Functorial

variable {R : Type} [CommRing R] {N : ℕ} {K : {A : Theory.{0} R N // IsFoamKhRAlgebra A}}

/-- **The choice of the action is harmless**: the permutations act in at most one way. -/
theorem isStrandAction_unique {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {ρ ρ' : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}
    (h : IsStrandAction K T k ρ) (h' : IsStrandAction K T k ρ') : ρ = ρ' :=
  CabledKhR.braidsActBy_unique h h'

/-- A braid that leads every parallel back to its place acts as the identity, however the parallels
wind about each other. -/
theorem isStrandAction_pure {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}
    (h : IsStrandAction K T k ρ) (b : CableBraid k) (hb : ∀ a, b.path a 1 = b.path a (1 / 2))
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : K.1.space (cable T k) d) :
    DirectSum.of (fun p => K.1.space (cable T k) p) (E.surface.degree N fun _ => d)
        (K.1.evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => K.1.space (cable T k) p) d v := by
  have hp : b.perm = 1 := BraidClasses.onStrands_injective fun a => by
    rw [← (b.isBraidPath.2.1 a).2, hb, (b.isBraidPath.2.1 a).1]
    exact (congrArg Strand.point (CablePerm.onStrands_one a)).symm
  rw [h b E hE d v, hp, map_one]
  rfl

/-- **Products.**  A braid that runs through `b` and then through `b'` acts by the map of `b`
followed by that of `b'`. -/
theorem isStrandAction_run {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}
    (h : IsStrandAction K T k ρ) (b b' c : CableBraid k)
    (hc : ∀ a a' : Strand k, b.path a 1 = a'.point → a'.1 = a.1 → c.path a 1 = b'.path a' 1)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (hE : E.IsBraid T c) (d : ℤ × ℤ)
    (v : K.1.space (cable T k) d) :
    DirectSum.of (fun p => K.1.space (cable T k) p) (E.surface.degree N fun _ => d)
        (K.1.evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => K.1.space (cable T k) p) d (ρ b'.perm d (ρ b.perm d v)) := by
  have hp : c.perm = b'.perm * b.perm := BraidClasses.onStrands_injective fun a => by
    rw [← (c.isBraidPath.2.1 a).2, hc a (b.perm.onStrands a) (b.isBraidPath.2.1 a).2
      (BraidClasses.fst_onStrands _ a), (b'.isBraidPath.2.1 _).2, CablePerm.onStrands_mul]
  rw [h c E hE d v, hp, map_mul]
  rfl

namespace CabledKhR

/-- A class and its image under a braid cobordism agree. -/
theorem mk_braid {k : (Fin m → ℕ) × (Fin m → ℕ)} (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i)
    (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (hE : E.IsBraid T b)
    (d : ℤ × ℤ) (v : K.1.space (cable T k) d) :
    mk k hk (E.surface.degree N fun _ => d) (K.1.evaluate E (fun _ => d) fun _ => v) =
      (mk k hk d v : CabledKhR K T α) :=
  ((Submodule.Quotient.eq (Submodule.span R (cablingRelators K.1 T α))).2
    (Submodule.subset_span (Or.inl ⟨⟨k, hk⟩, b, E, d, v, hE, rfl⟩))).symm

/-- **Coinvariants.**  A class and its image under a permutation of equally directed parallels
agree. -/
theorem mk_strandAction {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}
    (h : IsStrandAction K T k ρ) (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i)
    (σ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) (d : ℤ × ℤ)
    (v : K.1.space (cable T k) d) :
    (mk k hk d (ρ σ d v) : CabledKhR K T α) = mk k hk d v := by
  obtain ⟨b, rfl⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  let F : (⨁ p, K.1.space (cable T k) p) →ₗ[R] CabledKhR K T α :=
    DirectSum.toModule R _ _ fun p => (Submodule.mkQ _).comp
      (DirectSum.lof R (Multiplicity α × (ℤ × ℤ)) (fun q => K.1.space (cable T q.1.1) q.2)
        (⟨k, hk⟩, p))
  have hF : ∀ p w, F (DirectSum.of (fun p => K.1.space (cable T k) p) p w) = mk k hk p w :=
    fun p w => DirectSum.toModule_lof R _ _
  rw [← hF, ← h b E hE d v, hF]
  exact mk_braid hk b E hE d v

/-- A class and its image under the annulus with `N - 1` dots agree. -/
theorem mk_dottedAnnulus {k : (Fin m → ℕ) × (Fin m → ℕ)} (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i)
    {i : Fin m} {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1))}
    {x : K.1.space roundUnknot (0, (N : ℤ) - 1)} (hE : IsDottedAnnulusCobordism K.1 T i E x)
    (d : ℤ × ℤ) (v : K.1.space (cable T k) d)
    (hk' : ∀ j, (((k.1 + Pi.single i 1 : Fin m → ℕ) j : ℕ) : ℤ) -
      (k.2 + Pi.single i 1 : Fin m → ℕ) j = α j) :
    mk (k.1 + Pi.single i 1, k.2 + Pi.single i 1) hk'
        (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
        (K.1.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) =
      (mk k hk d v : CabledKhR K T α) :=
  ((Submodule.Quotient.eq (Submodule.span R (cablingRelators K.1 T α))).2
    (Submodule.subset_span (Or.inr ⟨⟨k, hk⟩, i, E, x, d, v, hE, Or.inl rfl⟩))).symm

/-- The image of a class under the annulus with fewer than `N - 1` dots is zero. -/
theorem mk_fewerDots {k : (Fin m → ℕ) × (Fin m → ℕ)} (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i)
    {i : Fin m} {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1))}
    {x : K.1.space roundUnknot (0, (N : ℤ) - 1)} (hE : IsDottedAnnulusCobordism K.1 T i E x)
    {n : ℕ} (hn : n + 1 < N) (y : K.1.space roundUnknot (0, 2 * n + 1 - N))
    (d : ℤ × ℤ) (v : K.1.space (cable T k) d)
    (hk' : ∀ j, (((k.1 + Pi.single i 1 : Fin m → ℕ) j : ℕ) : ℤ) -
      (k.2 + Pi.single i 1 : Fin m → ℕ) j = α j) :
    (mk (k.1 + Pi.single i 1, k.2 + Pi.single i 1) hk'
        (E.surface.degree N fun b : Option Unit => b.elim (0, 2 * n + 1 - N) fun _ => d)
        (K.1.evaluate E (fun b : Option Unit => b.elim (0, 2 * n + 1 - N) fun _ => d)
          fun b => match b with
          | none => y
          | some () => v) : CabledKhR K T α) = 0 :=
  (Submodule.Quotient.mk_eq_zero (Submodule.span R (cablingRelators K.1 T α))).2
    (Submodule.subset_span (Or.inr ⟨⟨k, hk⟩, i, E, x, d, v, hE, Or.inr ⟨n, y, hn, rfl⟩⟩))

/-- **The universal property.**  Linear maps on the homologies of the cables of class `α` that
are invariant under the permutations, agree on a class and its image under a dotted annulus, and
vanish on the images under annuli with fewer dots are those of exactly one linear map on the cabled
homology: it is the colimit of the cables. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M] [Module R M]
    {ρ : ∀ k : (Fin m → ℕ) × (Fin m → ℕ),
      (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
        ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}
    (hρ : ∀ k, IsStrandAction K T k (ρ k))
    (f : ∀ k : (Fin m → ℕ) × (Fin m → ℕ), (∀ i, (k.1 i : ℤ) - k.2 i = α i) →
      ∀ d, K.1.space (cable T k) d →ₗ[R] M)
    (hσ : ∀ k hk σ d v, f k hk d (ρ k σ d v) = f k hk d v)
    (hψ : ∀ k hk i E x, IsDottedAnnulusCobordism K.1 T i E x → ∀ d v hk',
      f (k.1 + Pi.single i 1, k.2 + Pi.single i 1) hk'
        (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
        (K.1.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) = f k hk d v)
    (h0 : ∀ k i E x, IsDottedAnnulusCobordism K.1 T i E x → ∀ n : ℕ, n + 1 < N →
      ∀ (y : K.1.space roundUnknot (0, 2 * n + 1 - N)) d (v : K.1.space (cable T k) d) hk',
      f (k.1 + Pi.single i 1, k.2 + Pi.single i 1) hk'
        (E.surface.degree N fun b : Option Unit => b.elim (0, 2 * n + 1 - N) fun _ => d)
        (K.1.evaluate E (fun b : Option Unit => b.elim (0, 2 * n + 1 - N) fun _ => d)
          fun b => match b with
          | none => y
          | some () => v) = 0) :
    ∃! φ : CabledKhR K T α →ₗ[R] M, ∀ k hk d v, φ (mk k hk d v) = f k hk d v := by
  let g : CableSum K.1 T α →ₗ[R] M := DirectSum.toModule R _ M fun q => f q.1.1 q.1.2 q.2
  have hg : ∀ (q : Multiplicity α × (ℤ × ℤ)) (v : K.1.space (cable T q.1.1) q.2),
      g (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2) q v) =
        f q.1.1 q.1.2 q.2 v := fun q v =>
    (congrArg g (DirectSum.lof_eq_of R _ _ _ _).symm).trans (DirectSum.toModule_lof R _ _)
  refine ⟨Submodule.liftQ _ g (Submodule.span_le.2 ?_), fun k hk d v => hg (⟨k, hk⟩, d) v,
    fun φ hφ => Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun q => LinearMap.ext
      fun v => (hφ q.1.1 q.1.2 q.2 v).trans (hg q v).symm)⟩
  rintro r (⟨k, b, E, d, v, hE, rfl⟩ | ⟨k, i, E, x, d, v, hE, rfl | ⟨n, y, hn, rfl⟩⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    let F : (⨁ p, K.1.space (cable T k.1) p) →ₗ[R] M :=
      DirectSum.toModule R _ _ fun p => f k.1 k.2 p
    have hF : ∀ p w, F (DirectSum.of (fun p => K.1.space (cable T k.1) p) p w) = f k.1 k.2 p w :=
      fun p w => DirectSum.toModule_lof R _ _
    refine (hg (k, d) v).trans (Eq.trans ?_ (hg (k, E.surface.degree N fun _ => d) _).symm)
    refine ((hσ k.1 k.2 b.perm d v).symm.trans (hF d _).symm).trans
      ((congrArg F (hρ k.1 b E hE d v).symm).trans (hF _ _))
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (hg (k, d) v).trans ((hψ k.1 k.2 i E x hE d v (k.addPair i).2).symm.trans
      (hg (k.addPair i, _) _).symm)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (hg (k.addPair i, _) _).trans (h0 k.1 i E x hE n hn y d v (k.addPair i).2)

end CabledKhR

end Functorial

section Field

variable {F : Type} [Field F] {N : ℕ} (hN : 0 < N) (K : {A : Theory.{0} F N // IsFoamKhRAlgebra A})

include hN

/-- **The dots are determined**: functorial `gl_N` homology over a field has exactly one class of
`N - 1` dots on the unknot. -/
theorem existsUnique_isDot : ∃! x, K.1.IsDot x := by
  obtain ⟨⟨x, hx, hspan⟩, -⟩ := Theory.exists_isDot_and_spans_of_isFoamKhRAlgebra hN K.2
  refine ⟨x, hx, fun y hy => ?_⟩
  obtain ⟨c, hc⟩ := (hspan _ y).resolve_left fun h => lt_irrefl _ h.2
  have hyx : y = c • x := DirectSum.of_injective (β := fun q => K.1.space roundUnknot q) _
    (hc.trans (DirectSum.of_smul F (M := fun q => K.1.space roundUnknot q) _ c x).symm)
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  have hu : K.1.unitClass ≠ 0 := by
    have h := KhovanovStudies.EmptyLink.finrank_space K.2 (0, 0)
    rw [if_pos rfl] at h
    have := Module.nontrivial_of_finrank_pos (R := F) (h.symm ▸ one_pos)
    obtain ⟨z, hz⟩ := exists_ne (0 : K.1.space emptySphereLink (0, 0))
    exact K.1.unitClass_ne_zero hz
  have hx' : DirectSum.of (fun p => K.1.space emptySphereLink p) _ (K.1.evaluate E (fun _ => _)
      fun _ => x) = K.1.unitClass := hx E hE Diagram.noBalls Diagram.noBalls_carrier
  have hy' : DirectSum.of (fun p => K.1.space emptySphereLink p) _ (K.1.evaluate E (fun _ => _)
      fun _ => y) = K.1.unitClass := hy E hE Diagram.noBalls Diagram.noBalls_carrier
  have hlin := (K.1.evaluate E fun _ => (0, (N : ℤ) - 1)).map_smul_univ (fun _ => c) fun _ => x
  rw [Fintype.prod_unique] at hlin
  rw [hyx, hlin, DirectSum.of_smul, hx'] at hy'
  obtain rfl : c = 1 := smul_left_injective F hu (hy'.trans (one_smul F _).symm)
  rw [hyx, one_smul]

namespace CabledKhR

/-- The cabled Khovanov–Rozansky homology is the cabled homology of the lasagna algebra. -/
theorem exists_equiv_cabledHomology (S : Knot.Tube L) (β : Fin m → ℤ) :
    ∃ e : CabledKhR K S β ≃ₗ[F] CabledHomology K.1 S β,
      ∀ k hk d v, e (mk k hk d v) = CabledHomology.mk k hk d v :=
  ⟨StatementNotions.CabledKhR.equivCabledHomology hN K S β, fun _ _ _ _ => rfl⟩

/-- **The bigrading.**  With the bidegree `d + (0, (1 - N)(|k⁺| + |k⁻|))` for the classes of
bidegree `d` of `L(k⁺, k⁻)` the cabled homology is bigraded: the relations are homogeneous. -/
theorem isInternal_bigrading (S : Knot.Tube L) (β : Fin m → ℤ) :
    DirectSum.IsInternal fun p : ℤ × ℤ => Submodule.span F {y : CabledKhR K S β |
      ∃ k hk d v, d + (0, (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i)) = p ∧ y = mk k hk d v} := by
  obtain ⟨e, he⟩ := exists_equiv_cabledHomology hN K S β
  have key : ∀ p, Submodule.span F {y : CabledKhR K S β | ∃ k hk d v,
      d + (0, (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i)) = p ∧ y = mk k hk d v} =
        (CabledHomology.gradedPiece K.1 S β p).map e.symm.toLinearMap := fun p => by
    rw [CabledHomology.gradedPiece, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨k, hk, d, v, hd, rfl⟩
      exact ⟨_, ⟨k, hk, d, v, hd, rfl⟩, e.symm_apply_eq.2 (he k hk d v).symm⟩
    · rintro ⟨_, ⟨k, hk, d, v, hd, rfl⟩, rfl⟩
      exact ⟨k, hk, d, v, hd, e.symm_apply_eq.2 (he k hk d v).symm⟩
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · simp only [key]
    exact (CabledHomology.iSupIndep_gradedPiece (A := K.1) (T := S) (α := β)).map_orderIso
      (Submodule.orderIsoMapComap e.symm)
  · simp only [key]
    rw [← Submodule.map_iSup, CabledHomology.iSup_gradedPiece, Submodule.map_top,
      LinearMap.range_eq_top]
    exact e.symm.surjective

/-- **The 4-ball.**  For a link without components the cabled homology is one line, the homology of
the empty link. -/
theorem finrank_noComponent {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    (S : Knot.Tube M) (β : Fin 0 → ℤ) : Module.finrank F (CabledKhR K S β) = 1 := by
  obtain ⟨e, -⟩ := exists_equiv_cabledHomology hN K S β
  have hf : ∀ p : ℤ × ℤ, Module.finrank F (CabledHomology.gradedPiece K.1 S β p) =
      if p = (0, 0) then 1 else 0 := fun p => by
    obtain ⟨g⟩ := CabledHomology.nonempty_gradedPiece_noComponent_equiv K.1 S β p
    rw [← g.finrank_eq]
    exact KhovanovStudies.EmptyLink.finrank_space K.2 p
  have hz : ∀ p : ℤ × ℤ, p ≠ (0, 0) → CabledHomology.gradedPiece K.1 S β p = ⊥ := fun p hp => by
    obtain ⟨g⟩ := CabledHomology.nonempty_gradedPiece_noComponent_equiv K.1 S β p
    have := KhovanovStudies.EmptyLink.subsingleton_space K.2 hp
    exact (Submodule.subsingleton_iff_eq_bot).1 g.symm.toEquiv.subsingleton
  have ht : CabledHomology.gradedPiece K.1 S β (0, 0) = ⊤ := by
    refine eq_top_iff.2 (CabledHomology.iSup_gradedPiece.symm.trans_le (iSup_le fun p => ?_))
    by_cases hp : p = (0, 0)
    · rw [hp]
    · rw [hz p hp]
      exact bot_le
  rw [e.finrank_eq, ← finrank_top, ← ht, hf, if_pos rfl]

end CabledKhR

end Field

/-! ### The relators in product theories -/

/-- **Example.**  In the rank-one theory, at `N = 1`, the relators do not give the unit of the cable
without copies. -/
theorem constantTheory_unit_notMem (S : Knot.Tube L) :
    DirectSum.of (fun q : Multiplicity (0 : Fin m → ℤ) × (ℤ × ℤ) =>
        (ConstantTheory.constantTheory ℚ).space (cable S q.1.1) q.2)
        (⟨(0, 0), fun _ => by simp⟩, 0) (ConstantTheory.scalar ℚ 0 1) ∉
      Submodule.span ℚ (cablingRelators (ConstantTheory.constantTheory ℚ) S 0) := by
  intro h
  refine CabledHomology.mk_zero_ne_zero S ((Submodule.Quotient.mk_eq_zero _).2
    (Submodule.span_mono ?_ h))
  rintro r (hr | ⟨q, i, E, x, d, v, hE, rfl | ⟨n, y, hn, rfl⟩⟩)
  · exact Or.inl hr
  · exact Or.inr (Or.inl ⟨q, i, E, x, d, v, hE.1, hE.2, rfl⟩)
  · omega

/-- **Example.**  In the theory of colourings, at `N = 1`, the relators identify a class of a cable
with the class whose colours are moved by a permutation of equally directed parallels. -/
theorem colouringTheory_sub_permute_mem {C : Type} [Finite C] (S : Knot.Tube L)
    (k : Multiplicity α) (σ : ∀ i, Equiv.Perm (Fin (k.1.1 i)) × Equiv.Perm (Fin (k.1.2 i)))
    (d : ℤ × ℤ) (v : (colouringTheory C ℚ).space (cable S k.1) d) :
    DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
        (colouringTheory C ℚ).space (cable S q.1.1) q.2) (k, d) v -
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
        (colouringTheory C ℚ).space (cable S q.1.1) q.2) (k, d)
          (FloerLinks.ColouringTheory.permute C ℚ S k.1 σ d v) ∈
      Submodule.span ℚ (cablingRelators (colouringTheory C ℚ) S α) := by
  obtain ⟨b, rfl⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid S b
  let A := colouringTheory C ℚ
  let F : (⨁ p, A.space (cable S k.1) p) →ₗ[ℚ] CableSum A S α := DirectSum.toModule ℚ _ _ fun p =>
    DirectSum.lof ℚ (Multiplicity α × (ℤ × ℤ)) (fun q => A.space (cable S q.1.1) q.2) (k, p)
  have hF : ∀ p w, F (DirectSum.of (fun p => A.space (cable S k.1) p) p w) =
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable S q.1.1) q.2) (k, p) w :=
    fun p w => DirectSum.toModule_lof ℚ _ _
  rw [← hF d (FloerLinks.ColouringTheory.permute C ℚ S k.1 b.perm d v),
    ← FloerLinks.ColouringTheory.of_evaluate_braid hE d v, hF]
  exact Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hE, rfl⟩)

/-- **Example.**  In the theory of three colours whose discs have the third roots of unity as
weights, for every `N`, the relators do not give the class of the cable without copies. -/
theorem thirdRoots_noCopies_notMem (N : ℕ) (S : Knot.Tube L) :
    DirectSum.of (fun q : Multiplicity (0 : Fin m → ℤ) × (ℤ × ℤ) =>
        (ColourWeights.thirdRoots N).theory.space (cable S q.1.1) q.2)
        (⟨(0, 0), fun _ => by simp⟩, 0) ((ColourWeights.thirdRoots N).noCopies S) ∉
      Submodule.span ℂ (cablingRelators (ColourWeights.thirdRoots N).theory S 0) := by
  let w := ColourWeights.thirdRoots N
  refine w.noCopies_notMem_span ?_
  rintro r (hr | ⟨k, i, E, x, d, v, hE, rfl | ⟨n, y, hn, rfl⟩⟩)
  · exact w.capValue_braidRelators hr
  · rw [map_sub, sub_eq_zero]
    refine (w.capValue_of k d v).trans (Eq.trans ?_ (w.capValue_dottedAnnulus hE.2 x v).symm)
    rw [w.isDot_iff.1 hE.1, one_mul]
  · refine (w.capValue_dottedAnnulus hE.2 y v).trans ?_
    rw [ColourWeights.sphereValue_thirdRoots hn y, zero_mul]

/-- **Two dots fewer.**  In the product theory in even bidegrees, at `N = 3`, every class of the
great circle with one pair of parallels is a relator: it comes from the annulus without dots. -/
theorem evenTheory_pair_mem (d : ℤ × ℤ) (v : (KhovanovStudies.EvenTheory.evenTheory ℚ).space
    (cable DottedAnnulus.T DottedAnnulus.onePair) d) :
    DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
        (KhovanovStudies.EvenTheory.evenTheory ℚ).space (cable DottedAnnulus.T q.1.1) q.2)
        (KhovanovStudies.EvenTheory.pairCopy, d) v ∈
      Submodule.span ℚ
        (cablingRelators (KhovanovStudies.EvenTheory.evenTheory ℚ) DottedAnnulus.T 0) := by
  let A₃ := KhovanovStudies.EvenTheory.evenTheory ℚ
  by_cases hd : Even d.1 ∧ Even d.2
  swap
  · rw [show v = 0 from Subtype.ext (KhovanovStudies.EvenTheory.eq_zero_of_not hd v), map_zero]
    exact Submodule.zero_mem _
  obtain ⟨E, hE, -⟩ := DottedAnnulus.exists_isDottedAnnulus
  let k₀ : Multiplicity (0 : Fin 1 → ℤ) := ⟨DottedAnnulus.noCopy, fun i => by simp⟩
  let x : A₃.space roundUnknot (0, ((3 : ℕ) : ℤ) - 1) :=
    ⟨1, KhovanovStudies.EvenTheory.mem_part_of_even Even.zero (by decide) 1⟩
  let y : A₃.space roundUnknot (0, 2 * ((0 : ℕ) : ℤ) + 1 - ((3 : ℕ) : ℤ)) :=
    ⟨1, KhovanovStudies.EvenTheory.mem_part_of_even Even.zero (by decide) 1⟩
  have hx : A₃.IsDot x := fun C hC Z hZ => by
    have := Set.isEmpty_coe_sort.2 hZ
    have he : AlgebraicTopology.eulerCharacteristic Z.surface.carrier = 0 :=
      (AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
        (Homeomorph.empty : Z.surface.carrier ≃ₜ Empty)).trans
        AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_empty
    refine KhovanovStudies.EvenTheory.of_eq_of_coe_eq ?_ fun _ => ?_
    · exact ((KhovanovStudies.EvenTheory.coe_product ℚ C.surface _).trans
        (Fintype.prod_unique _)).trans ((KhovanovStudies.EvenTheory.coe_product ℚ Z.surface _).trans
          (Fintype.prod_empty _)).symm
    · simp [Surface.degree, hC.eulerCharacteristic_eq_one, he]
  let d₀ : ℤ × ℤ := (d.1, d.2)
  let w : A₃.space (cable DottedAnnulus.T DottedAnnulus.noCopy) d₀ :=
    ⟨(v : KhovanovStudies.EvenTheory.part ℚ d).1,
      KhovanovStudies.EvenTheory.mem_part_of_even (p := d₀) hd.1 hd.2 _⟩
  refine Submodule.subset_span (Or.inr ⟨k₀, 0, E, x, d₀, w, ⟨hx, hE⟩,
    Or.inr ⟨0, y, by norm_num, ?_⟩⟩)
  have he : (E.surface.degree 3 fun b : Option Unit =>
      b.elim (0, 2 * ((0 : ℕ) : ℤ) + 1 - ((3 : ℕ) : ℤ)) fun _ => d₀) = d := by
    refine Prod.ext ?_ ?_ <;>
      simp [Surface.degree, Fintype.sum_option, d₀, hE.eulerCharacteristic_eq]
  have key : ∀ (q₁ q₂ : ℤ × ℤ) (a : A₃.space (cable DottedAnnulus.T DottedAnnulus.onePair) q₁)
      (b : A₃.space (cable DottedAnnulus.T DottedAnnulus.onePair) q₂), q₁ = q₂ →
      (a : KhovanovStudies.EvenTheory.part ℚ q₁).1 = (b : KhovanovStudies.EvenTheory.part ℚ q₂).1 →
      DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
          A₃.space (cable DottedAnnulus.T q.1.1) q.2) (KhovanovStudies.EvenTheory.pairCopy, q₁) a =
        DirectSum.of (fun q : Multiplicity (0 : Fin 1 → ℤ) × (ℤ × ℤ) =>
          A₃.space (cable DottedAnnulus.T q.1.1) q.2) (KhovanovStudies.EvenTheory.pairCopy, q₂) b := by
    rintro q₁ q₂ a b rfl hab
    exact congrArg _ (Subtype.ext hab)
  refine key _ _ _ _ he.symm ?_
  refine Eq.trans ?_ (KhovanovStudies.EvenTheory.coe_product ℚ E.surface _).symm
  rw [Fintype.prod_option, Fintype.prod_unique]
  exact (one_mul _).symm

end FurtherTheory

end
