import Canon.AlgebraicTopology.GeneralizedCohomology.EilenbergSteenrod
import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.EuclideanSpheres
import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.HalfOpenSegment
import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.Pretheory
import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.TwistedConnecting
import Canon.Models.SingularCohomologyHomotopy
import Canon.Models.SingularCohomologyPoint

/-!
# Examples and properties of cohomology theories in the sense of Eilenberg and Steenrod

Singular cohomology with coefficients in a module is a theory with `H⁰(pt)` the module, and the
zero theory shows that nothing fixes `H⁰(pt)`. From the axioms alone follow the values on one
point, on two points, on the interval relative to a half-open part and on the spheres, homotopy
invariance, finite additivity and the five lemma for maps of pairs. The last section compares
`TopPair` with the pairs of a space and a subset.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace TopPair.EilenbergSteenrodCohomology

open GeneralizedCohomologyTheory (excisionMap)
open FoundationalLemmas.EilenbergSteenrod
open FoundationalLemmas.EilenbergSteenrod.HalfOpen (intervalSpace halfOpen isOpen_halfOpen ptSpace
  halfOpenPair contractionHomotopy excisedPair excisedIso)

variable {R : Type u} [Ring R]

/-- A homotopy `F : I × X → Y` with `F(t, A) ⊆ B` restricts to one from `A` to `B`, because
`B → Y` is an embedding; so it is a homotopy of maps of pairs. -/
theorem homotopic_of_mem_range {P Q : TopPair.{u}} {f g : P ⟶ Q}
    (F : ContinuousMap.Homotopy (Hom.fst f).hom (Hom.fst g).hom)
    (hF : ∀ (t : unitInterval) (a : P.snd), F (t, P.map a) ∈ Set.range Q.map) :
    TopPair.Homotopic f g :=
  ⟨{ fst := F
     snd :=
      { toFun := fun p => Q.isEmbedding_map.toHomeomorph.symm ⟨F (p.1, P.map p.2), hF p.1 p.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun a => Q.isEmbedding_map.toHomeomorph.injective (Subtype.ext (by
          simpa using (Hom.w_apply f a).symm))
        map_one_left := fun a => Q.isEmbedding_map.toHomeomorph.injective (Subtype.ext (by
          simpa using (Hom.w_apply g a).symm)) }
     w := by
       ext ⟨a, t⟩
       exact (congrArg Subtype.val (Q.isEmbedding_map.toHomeomorph.apply_symm_apply
         ⟨F (TopCat.I.homeomorph t, P.map a), hF (TopCat.I.homeomorph t) a⟩)).symm }⟩

/-- Maps that are homotopic in Mathlib's sense of maps of pairs induce the same map: the homotopy
axiom applies to every such homotopy. -/
theorem map_eq_of_homotopic (T : EilenbergSteenrodCohomology R) (q : ℕ) {P Q : TopPair.{u}}
    {f g : P ⟶ Q} (h : TopPair.Homotopic f g) : (T.H q).map f.op = (T.H q).map g.op := by
  obtain ⟨F⟩ := h
  exact T.homotopy q (hi := P.isEmbedding_map) (hk := Q.isEmbedding_map) (f := f) (g := g) F.fst
    fun t a => ⟨F.snd (t, a), (Homotopy.w_apply' F a t).symm⟩

/-- The zero theory: every `H^q(X, A)` is the zero module and every `δ` is zero. It satisfies
all the axioms, so they do not fix the value of `H⁰` at a point.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Friedl, Algebraic topology I-VI, §57.8. -/
def zero (R : Type u) [Ring R] : EilenbergSteenrodCohomology R where
  H _ := (Functor.const _).obj (ModuleCat.of R PUnit.{u + 1})
  δ _ _ _ _ _ := 0
  δ_naturality _ _ _ _ _ _ _ _ _ _ _ _ := by simp
  exact_zero _ _ := fun _ _ _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _
  exact_left _ _ _ _ _ := fun _ => ⟨fun _ => ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩,
    fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩
  exact_mid _ _ _ _ _ := fun _ => ⟨fun _ => ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩,
    fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩
  exact_right _ _ _ _ _ := fun _ => ⟨fun _ => ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩,
    fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩
  homotopy _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  excision _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (ModuleCat.of R PUnit.{u + 1})))
  dimension _ _ := ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1})

/-- In the zero theory `H⁰(pt)` is trivial: it is not a theory with `H⁰(pt) = M` for `M ≠ 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 1.30.
See more: Friedl, Algebraic topology I-VI, Lemma 73.12. -/
theorem zero_subsingleton_H_zero_pt :
    Subsingleton (((zero R).H 0).obj (op (incl.obj (TopCat.of PUnit.{u + 1})))) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Singular cohomology `H^q(X, A; M)` with coefficients in an `R`-module `M`: the `q`-th
cohomology of the relative singular cochain complex `Hom_R(S_*(X, A; R), M)`, with the connecting
maps of the short exact sequence `0 → S^*(X, A; M) → S^*(X; M) → S^*(A; M) → 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 1.30.
See more: Miller, Lectures on Algebraic Topology (18.905/906, 2021), Definition 26.8 and the exact
sequence after it; Anschütz, Lecture notes on étale cohomology, Definition 2.14. -/
noncomputable def singular (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    EilenbergSteenrodCohomology R where
  H q := SingularExcision.cochainFunctor R M ⋙ HomologicalComplex.homologyFunctor _ _ q
  δ q _ _ i hi := (SingularCohomology.pairCoseq_shortExact R M (TopPair.of i hi)).δ q (q + 1) rfl
  δ_naturality q _ _ _ _ i k hi hk g f w :=
    (HomologicalComplex.HomologySequence.δ_naturality
      (SingularCohomology.pairCoseqMap R M
        (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of k hk) f g w))
      (SingularCohomology.pairCoseq_shortExact R M (TopPair.of k hk))
      (SingularCohomology.pairCoseq_shortExact R M (TopPair.of i hi)) q (q + 1) rfl).symm
  exact_zero i hi := by
    let P := TopPair.of i hi
    have := (SingularCohomology.pairCoseq_shortExact R M P).mono_f
    have : Mono ((SingularCohomology.pairCoseq R M P).f.f 0) := inferInstance
    exact (ModuleCat.mono_iff_injective _).1
      (SingularCohomology.mono_homologyMap_zero R (SingularCohomology.pairCoseq R M P).f)
  exact_left q _ _ i hi := SingularCohomology.function_exact_of_exact R _
    ((SingularCohomology.pairCoseq_shortExact R M (TopPair.of i hi)).homology_exact₂ q)
  exact_mid q _ _ i hi := SingularCohomology.function_exact_of_exact R _
    ((SingularCohomology.pairCoseq_shortExact R M (TopPair.of i hi)).homology_exact₃ q (q + 1) rfl)
  exact_right q _ _ i hi := SingularCohomology.function_exact_of_exact R _
    ((SingularCohomology.pairCoseq_shortExact R M (TopPair.of i hi)).homology_exact₁ q (q + 1) rfl)
  homotopy q _ _ _ _ _ _ _ _ _ _ F hF := (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map_injective
    (SingularCohomology.homotopy R M (Int.ofNat q) (homotopic_of_mem_range F hF))
  excision q X A U h := by
    have := SingularExcision.quasiIso_cochainFunctor_map_pairIncl_compl R M X A U h
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap
      ((SingularExcision.cochainFunctor R M).map (SingularExcision.pairIncl X A Uᶜ).op) q))
  dimension q hq := by
    have : Subsingleton ((SingularExcision.cochainFunctor R M ⋙
        HomologicalComplex.homologyFunctor _ _ q).obj (op (incl.obj (TopCat.of PUnit.{u + 1})))) :=
      SingularCohomology.subsingleton_coeff R M (Int.ofNat q) fun h => hq (Int.ofNat.inj h)
    exact ModuleCat.isZero_of_subsingleton _

/-- Integral singular cohomology `H^*(-, -; ℤ)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 1.30.
See more: Friedl, Algebraic Topology I–VI, Lemma 73.12; Rognes, Lecture Notes on Algebraic Topology II
(2012). -/
noncomputable def singularInt : EilenbergSteenrodCohomology.{0} ℤ :=
  singular ℤ (ModuleCat.of ℤ ℤ)

/-- Theorem 1.30 for singular cohomology: `H⁰(pt; M) ≅ M`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 1.30.
See more: Friedl, Algebraic topology I-VI, Lemma 73.12. -/
noncomputable def singularCoeffEquiv (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    ((singular R M).H 0).obj (op (incl.obj (TopCat.of PUnit.{u + 1}))) ≃+ M :=
  SingularCohomology.coeffEquiv R M

/-- Integral singular cohomology is not degenerate: `H⁰(pt; ℤ)` has two distinct elements.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 1.30.
See more: Friedl, Algebraic Topology I–VI, Lemma 73.12; Rognes, Lecture Notes on Algebraic Topology II
(2012). -/
theorem singularInt_nontrivial_H_zero_pt :
    Nontrivial ((singularInt.H 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) :=
  (singularCoeffEquiv ℤ (ModuleCat.of ℤ ℤ)).toEquiv.nontrivial

/-- `H⁰(pt; ℤ)` of singular cohomology is not trivial, unlike that of the zero theory.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 1.30.
See more: Friedl, Algebraic Topology I–VI, Lemma 73.12; Rognes, Lecture Notes on Algebraic Topology II
(2012). -/
theorem singularInt_ne_zero_H_zero_pt :
    ¬ Subsingleton ((singularInt.H 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) := by
  intro h
  have := singularInt_nontrivial_H_zero_pt
  exact not_subsingleton _ h

/-- The restriction `H^q(X) → H^q(A)` along the pair `(X, X)` is the identity.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Friedl, Algebraic topology I-VI, §57.8. -/
theorem H_map_incl_diag_apply (T : EilenbergSteenrodCohomology R) (q : ℕ) (X : TopCat.{u})
    (y : (T.H q).obj (op (incl.obj X))) :
    ((T.H q).map (incl.map (diag.obj X).map).op).hom y = y := by
  have h : (T.H q).map (incl.map (diag.obj X).map).op = 𝟙 _ := by
    rw [show incl.map (diag.obj X).map = 𝟙 (incl.obj X) from incl.map_id X]
    exact (T.H q).map_id _
  rw [h]
  rfl

/-- `H^q(X, X) = 0` for every `q`, from the exactness clauses alone. In degree `0` this uses the
leading `0 → H⁰(X, A)` of the sequence (`exact_zero`); this proof uses it.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Corollary 1.26.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), Theorem 2.11.1. -/
theorem subsingleton_H_diag (T : EilenbergSteenrodCohomology R) (q : ℕ) (X : TopCat.{u}) :
    Subsingleton ((T.H q).obj (op (diag.obj X))) := by
  have hj : ∀ x, ((T.H q).map (j (diag.obj X)).op).hom x = 0 := fun x => by
    have h0 := (T.exact_left q _ (diag.obj X).isEmbedding_map).apply_apply_eq_zero x
    exact (H_map_incl_diag_apply T q X _).symm.trans h0
  suffices h : ∀ x : (T.H q).obj (op (diag.obj X)), x = 0 from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro x
  cases q with
  | zero => exact T.exact_zero _ (diag.obj X).isEmbedding_map ((hj x).trans (map_zero _).symm)
  | succ n =>
    obtain ⟨z, hz⟩ := ((T.exact_right n _ (diag.obj X).isEmbedding_map) x).1 (hj x)
    rw [← hz]
    have h0 := (T.exact_mid n _ (diag.obj X).isEmbedding_map).apply_apply_eq_zero z
    have e := H_map_incl_diag_apply T n X z
    exact (congrArg (fun w => (T.δ n _ (diag.obj X).isEmbedding_map).hom w) e).symm.trans h0

/-- The dimension clause at any one-point space `X`: `H^q(X) = 0` for `q ≠ 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), Theorem 2.11.1 (Excision, Dimension);
May, A Concise Course in Algebraic Topology. -/
theorem isZero_H_of_unique (T : EilenbergSteenrodCohomology R) (q : ℕ) (hq : q ≠ 0)
    (X : TopCat.{u}) [Unique X] : IsZero ((T.H q).obj (op (incl.obj X))) := by
  let e : X ≅ TopCat.of PUnit.{u + 1} :=
    TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique X PUnit.{u + 1})
  exact (T.dimension q hq).of_iso ((T.H q).mapIso (incl.mapIso e).op.symm)

/-- An injective restriction: if `H⁰(X) = 0` then `H⁰(X, A) = 0` (the leading `0 →`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Corollary 1.26.
See more: Miller, Lectures on Algebraic Topology (18.905/906, 2021), Definition 26.8 and the exact
sequence after it; Anschütz, Lecture notes on étale cohomology, Definition 2.14. -/
theorem subsingleton_H_zero_of_absolute (T : EilenbergSteenrodCohomology R) (P : TopPair.{u})
    (h : Subsingleton ((T.H 0).obj (op (incl.obj P.fst)))) :
    Subsingleton ((T.H 0).obj (op P)) :=
  ⟨fun _ _ => T.exact_zero P.map P.isEmbedding_map (h.elim _ _)⟩

/-- Excision as an isomorphism `H^q(X, A) ≅ H^q(X - U, A - U)` when `closure U ⊆ interior A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), Theorem 2.11.1 (Excision, Dimension);
May, A Concise Course in Algebraic Topology. -/
noncomputable def excisionIso (T : EilenbergSteenrodCohomology R) (q : ℕ) (X : TopCat.{u})
    (A U : Set X) (h : closure U ⊆ interior A) :
    (T.H q).obj (op (ofSubset A)) ≅
      (T.H q).obj (op (ofSubset (X := TopCat.of ↥Uᶜ) {x | x.1 ∈ A})) :=
  have := T.excision q X A U h
  asIso ((T.H q).map (excisionMap X A U).op)

/-- In every theory `H^q([0, 1], (0, 1]) = 0`: by homotopy invariance the identity acts on it
through `H^q(pt, pt)`, which vanishes by exactness.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Friedl, Algebraic topology I-VI, §57.8. -/
theorem subsingleton_H_halfOpenPair {S : Type} [CommRing S]
    (T : EilenbergSteenrodCohomology.{0} S) (q : ℕ) :
    Subsingleton ((T.H q).obj (op halfOpenPair)) :=
  HalfOpen.subsingleton_halfOpenPair (T.H q) (subsingleton_H_diag T q ptSpace)
    (map_eq_of_homotopic T q ⟨contractionHomotopy⟩)

/-- The example in singular cohomology: `H⁰([0, 1], (0, 1]; M) = 0`, while the excised pair
`([0, 1] - (0, 1], (0, 1] - (0, 1]) = ({0}, ∅)` has `H⁰({0}, ∅; M) ≅ M`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Anschütz, Lecture notes on étale cohomology, 4.7; Rognes, Lecture Notes on Algebraic
Topology II (2012), Theorem 2.11.1 (Excision, Dimension). -/
theorem singular_halfOpen_example {S : Type} [CommRing S] (M : ModuleCat.{0} S) :
    Subsingleton (((singular S M).H 0).obj (op halfOpenPair)) ∧
      Nonempty (((singular S M).H 0).obj (op excisedPair) ≃+ M) :=
  ⟨subsingleton_H_halfOpenPair (singular S M) 0,
    ⟨(((singular S M).H 0).mapIso excisedIso.op).symm.toLinearEquiv.toAddEquiv.trans
      (singularCoeffEquiv S M)⟩⟩

/-- If excision were asked whenever `U ⊆ interior A`, in place of
`closure U ⊆ interior A`, every `H^q(pt)` would vanish, in degree `0` too.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Friedl, Algebraic topology I-VI, §57.8. -/
theorem subsingleton_H_pt_of_literal {S : Type} [CommRing S]
    (T : EilenbergSteenrodCohomology.{0} S)
    (hU : ∀ (q : ℕ) (X : TopCat.{0}) (A U : Set X), U ⊆ interior A →
      IsIso ((T.H q).map (excisionMap X A U).op)) (q : ℕ) :
    Subsingleton ((T.H q).obj (op (incl.obj ptSpace))) :=
  HalfOpen.subsingleton_point (T.H q) (subsingleton_H_halfOpenPair T q)
    (hU q intervalSpace halfOpen halfOpen (interior_maximal subset_rfl isOpen_halfOpen))

/-- Integral singular cohomology does not satisfy excision for every `U ⊆ interior A`: the
closure of `U` has to lie in the interior of `A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.29.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), Theorem 2.11.1 (Excision, Dimension);
May, A Concise Course in Algebraic Topology. -/
theorem singularInt_not_literal :
    ¬ ∀ (q : ℕ) (X : TopCat.{0}) (A U : Set X), U ⊆ interior A →
      IsIso ((singularInt.H q).map (excisionMap X A U).op) := fun h =>
  singularInt_ne_zero_H_zero_pt (subsingleton_H_pt_of_literal singularInt h 0)

end TopPair.EilenbergSteenrodCohomology

namespace TopPair.EilenbergSteenrodSanity

open EilenbergSteenrodCohomology

/-- The ring of coefficients need not be commutative: there are theories with coefficients in the
ring of `2 × 2` integer matrices. -/
theorem nonempty_matrix : Nonempty (EilenbergSteenrodCohomology.{0} (Matrix (Fin 2) (Fin 2) ℤ)) :=
  ⟨zero _⟩

/-- Example: there is a theory with integer coefficients in which `H⁰` of a point is not zero,
namely integral singular cohomology. The dimension axiom says nothing in degree `0`, and excision
is only asked when the closure of `U` lies in the interior of `A`. -/
theorem exists_nontrivial_H_zero_pt :
    ∃ T : EilenbergSteenrodCohomology.{0} ℤ,
      Nontrivial ((T.H 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) :=
  ⟨singularInt, singularInt_nontrivial_H_zero_pt⟩

/-- Example: in integral singular cohomology twice the unit of `H⁰(pt)` is not zero; so the
connecting homomorphism cannot anticommute with the identity of a pair. -/
theorem exists_two_torsion_free_H_zero_pt :
    ∃ (T : EilenbergSteenrodCohomology.{0} ℤ)
      (y : (T.H 0).obj (op (incl.obj (TopCat.of PUnit.{1})))), y + y ≠ 0 := by
  let e := singularCoeffEquiv ℤ (ModuleCat.of ℤ ℤ)
  refine ⟨singularInt, e.symm (1 : ℤ), fun h => ?_⟩
  have h2 : (1 : ℤ) + 1 = 0 := by
    have := (e.map_add _ _).symm.trans ((congrArg e h).trans e.map_zero)
    simp only [AddEquiv.apply_symm_apply] at this
    exact this
  exact absurd h2 (by decide)

/-- In a theory with `H⁰(pt) = M`, the groups of a point are `M` in degree `0` and zero in every
other degree: the values that the dimension axiom prescribes. -/
theorem singular_pt {S : Type} [CommRing S] (M : ModuleCat.{0} S) (q : ℕ) (hq : q ≠ 0) :
    Nonempty (((singular S M).H 0).obj (op (incl.obj (TopCat.of PUnit.{1}))) ≃+ M) ∧
      Subsingleton (((singular S M).H q).obj (op (incl.obj (TopCat.of PUnit.{1})))) :=
  ⟨⟨singularCoeffEquiv S M⟩, ModuleCat.subsingleton_of_isZero ((singular S M).dimension q hq)⟩

/-- Every pair is the pair of a space and a subspace: a pair with the embedding `i : A ⟶ X` is
isomorphic to `(X, i A)`. -/
theorem exists_iso_ofSubset (P : TopPair.{u}) :
    Nonempty (P ≅ ofSubset (Set.range P.map)) :=
  ⟨{ hom := TopPair.ofHom (𝟙 _)
        (TopCat.ofHom ⟨Set.rangeFactorization P.map,
          P.map.hom.continuous.rangeFactorization⟩) (by ext; rfl)
     inv := TopPair.ofHom (𝟙 _)
        (TopCat.ofHom ⟨P.isEmbedding_map.toHomeomorph.symm, Homeomorph.continuous _⟩) (by
          ext x
          exact congrArg Subtype.val (P.isEmbedding_map.toHomeomorph.apply_symm_apply x))
     hom_inv_id := by
       ext x
       · exact P.isEmbedding_map.toHomeomorph.symm_apply_apply x
       · rfl
     inv_hom_id := by
       ext x
       · exact P.isEmbedding_map.toHomeomorph.apply_symm_apply x
       · rfl }⟩

/-- A map of pairs `(X, A) ⟶ (Y, B)` of subspaces is a continuous map `f : X ⟶ Y` with
`f A ⊆ B`: the map on the spaces determines it, and every such `f` occurs. -/
theorem exists_equiv_mapsTo {X Y : TopCat.{u}} (A : Set X) (B : Set Y) :
    ∃ e : (ofSubset A ⟶ ofSubset B) ≃ {f : X ⟶ Y // Set.MapsTo f A B},
      ∀ g, (e g).1 = Hom.fst g :=
  ⟨{ toFun := fun g => ⟨Hom.fst g, fun a ha => by
        have h := ConcreteCategory.congr_hom (Hom.w g) ⟨a, ha⟩
        exact (show (Hom.fst g) a = _ from h.symm) ▸ ((Hom.snd g) ⟨a, ha⟩).2⟩
     invFun := fun f => TopPair.ofHom f.1
        (TopCat.ofHom ⟨f.2.restrict, f.1.hom.continuous.restrict f.2⟩) (by ext; rfl)
     left_inv := fun g => by
       ext x
       · exact Subtype.ext (ConcreteCategory.congr_hom (Hom.w g) x).symm
       · rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- A homotopy of maps of pairs is a homotopy `H : I × X → Y` with `H(t, A) ⊆ B` for every `t`. -/
theorem homotopic_iff_exists_homotopy {X Y : TopCat.{u}} (A : Set X) (B : Set Y)
    (f g : ofSubset A ⟶ ofSubset B) :
    TopPair.Homotopic f g ↔ ∃ H : ContinuousMap.Homotopy (Hom.fst f).hom (Hom.fst g).hom,
      ∀ t, ∀ a ∈ A, H (t, a) ∈ B := by
  refine ⟨fun ⟨F⟩ => ⟨F.fst, fun t a ha => ?_⟩, fun ⟨H, hH⟩ => ⟨?_⟩⟩
  · have h := Homotopy.w_apply' F ⟨a, ha⟩ t
    exact h ▸ (F.snd (t, ⟨a, ha⟩)).2
  · exact
      { fst := H
        snd :=
          { toFun := fun p => ⟨H (p.1, p.2.1), hH p.1 p.2.1 p.2.2⟩
            continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
              ((continuous_subtype_val (p := fun a => a ∈ A)).comp continuous_snd))).subtype_mk _
            map_zero_left := fun a => Subtype.ext ((H.map_zero_left a.1).trans
              (ConcreteCategory.congr_hom (Hom.w f) a).symm)
            map_one_left := fun a => Subtype.ext ((H.map_one_left a.1).trans
              (ConcreteCategory.congr_hom (Hom.w g) a).symm) }
        w := by ext p; rfl }

/-- For two points `a`, `b`, excision gives `H^q({a, b}, {a}) ≅ H^q({b})` in every degree and
every theory. -/
theorem twoPoints_linearEquiv {S : Type} [Ring S] (T : EilenbergSteenrodCohomology.{0} S) (q : ℕ) :
    Nonempty ((T.H q).obj (op (ofSubset (X := TopCat.of Bool) {true})) ≃ₗ[S]
      (T.H q).obj (op (incl.obj (TopCat.of PUnit.{1})))) := by
  let A : Set (TopCat.of Bool) := {true}
  have : IsEmpty ↥(Subtype.val ⁻¹' A : Set ↥Aᶜ) := ⟨fun x => x.1.2 x.2⟩
  have := T.excision q (TopCat.of Bool) A A
    (by rw [(isClosed_discrete A).closure_eq, (isOpen_discrete A).interior_eq])
  let e : ofSubset (X := TopCat.of ↥Aᶜ) (Subtype.val ⁻¹' A) ≅ incl.obj (TopCat.of PUnit.{1}) :=
    { hom := TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
        (TopCat.ofHom ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩)
        (by ext x; exact isEmptyElim (α := ↥(Subtype.val ⁻¹' A : Set ↥Aᶜ)) x)
      inv := TopPair.ofHom
        (TopCat.ofHom (ContinuousMap.const _ (⟨false, by simp [A]⟩ : ↥Aᶜ)))
        (TopCat.isInitialPEmpty.to _) (by ext x; exact x.elim)
      hom_inv_id := by
        ext x
        · exact isEmptyElim (α := ↥(Subtype.val ⁻¹' A : Set ↥Aᶜ)) x
        · obtain ⟨_ | _, hb⟩ := x
          · rfl
          · exact absurd rfl hb
      inv_hom_id := by
        ext x
        · exact x.elim
        · rfl }
  exact ⟨(asIso ((T.H q).map
    (GeneralizedCohomologyTheory.excisionMap (TopCat.of Bool) A A).op) ≪≫
      ((T.H q).mapIso e.op).symm).toLinearEquiv⟩

/-- The values that the axioms force on the spheres: with `M = H⁰(pt)`, for `n ≥ 1` both `H⁰(Sⁿ)`
and `Hⁿ(Sⁿ)` are `M`, and every other group is zero. -/
theorem sphere_values {S : Type} [Ring S] (T : EilenbergSteenrodCohomology.{0} S) (n : ℕ) :
    Nonempty ((T.H 0).obj
        (op (incl.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1))))
        ≃ₗ[S] (T.H 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) ∧
      Nonempty ((T.H (n + 1)).obj
          (op (incl.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1))))
        ≃ₗ[S] (T.H 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) ∧
      ∀ q, q ≠ 0 → q ≠ n + 1 → Subsingleton ((T.H q).obj
        (op (incl.obj
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1))))) :=
  ⟨(FoundationalLemmas.EilenbergSteenrodValues.nonempty_sphere_equiv T n).1,
    (FoundationalLemmas.EilenbergSteenrodValues.nonempty_sphere_equiv T n).2,
    fun q => FoundationalLemmas.EilenbergSteenrodValues.subsingleton_sphere T (n + 1) q⟩

/-- The coboundary is not zero in integral singular cohomology: `H¹(S¹; ℤ)` is not trivial. -/
theorem exists_nontrivial_H_one_circle :
    ∃ T : EilenbergSteenrodCohomology.{0} ℤ, Nontrivial ((T.H 1).obj
      (op (incl.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))))) := by
  obtain ⟨e⟩ := FoundationalLemmas.EilenbergSteenrodValues.nonempty_circle_equiv singularInt
  exact ⟨singularInt, @Equiv.nontrivial _ _ e.toEquiv singularInt_nontrivial_H_zero_pt⟩

/-- The five lemma, which rests on the naturality of the connecting homomorphism: a map of
pairs `(X, A) → (Y, B)` that induces bijections from `H^*(Y)` to `H^*(X)` and from `H^*(B)` to
`H^*(A)` induces bijections from `H^*(Y, B)` to `H^*(X, A)`. -/
theorem map_bijective_of_absolute {R : Type u} [Ring R]
    (T : EilenbergSteenrodCohomology.{u} R) {P Q : TopPair.{u}} (f : P ⟶ Q)
    (hX : ∀ q, Function.Bijective ((T.H q).map (incl.map (Hom.fst f)).op).hom)
    (hA : ∀ q, Function.Bijective ((T.H q).map (incl.map (Hom.snd f)).op).hom) (q : ℕ) :
    Function.Bijective ((T.H q).map f.op).hom :=
  FoundationalLemmas.EilenbergSteenrodValues.map_bijective_of_absolute T f hX hA q

/-- The values on the two-point sphere: `H⁰(S⁰) = M × M` for `M = H⁰(pt)`. -/
theorem sphere_zero_value {S : Type} [Ring S] (T : EilenbergSteenrodCohomology.{0} S) :
    Nonempty ((T.H 0).obj
        (op (incl.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))))
      ≃ₗ[S] (T.H 0).obj (op (incl.obj (TopCat.of PUnit.{1}))) ×
        (T.H 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) :=
  ⟨(FoundationalLemmas.EilenbergSteenrodValues.exists_sphere_zero_equiv T 0).choose⟩

/-- `δ ∘ (f|A)^* = f^* ∘ δ` for the inclusion of `([0, 1], {0, 1})` in `(ℝ, {0, 1})`. -/
theorem connecting_natural_segment (T : EilenbergSteenrodCohomology.{0} ℚ)
    (a : (T.H 0).obj (op (incl.obj (TopCat.of ↥({0, 1} : Set unitInterval))))) :
    ((T.H 1).map (TopPair.ofHom (X := ofSubset (X := TopCat.of unitInterval) {0, 1})
        (Y := FoundationalLemmas.EilenbergSteenrod.Singular.lineEnds)
        FoundationalLemmas.EilenbergSteenrod.Singular.segmentInLine (𝟙 _) (by ext; rfl)).op).hom
        ((T.δ 0 FoundationalLemmas.EilenbergSteenrod.Singular.lineEnds.map
          FoundationalLemmas.EilenbergSteenrod.Singular.lineEnds.isEmbedding_map).hom a) =
      (T.δ 0 (ofSubset (X := TopCat.of unitInterval) {0, 1}).map
        (ofSubset (X := TopCat.of unitInterval) {0, 1}).isEmbedding_map).hom
        (((T.H 0).map (incl.map (𝟙 _)).op).hom a) :=
  (FoundationalLemmas.EilenbergSteenrodValues.delta_restrict T
    FoundationalLemmas.EilenbergSteenrod.Singular.segmentEndsInLine 0 a).symm

/-- A value that rests on the naturality of `δ`: in every theory, reversing the interval negates
`H¹([0, 1], {0, 1})`. -/
theorem reverse_segment_map_eq_neg {S : Type} [Ring S] (T : EilenbergSteenrodCohomology.{0} S)
    (z : (T.H 1).obj (op (ofSubset (X := TopCat.of unitInterval) {0, 1}))) :
    ((T.H 1).map FoundationalLemmas.EilenbergSteenrodValues.reverseEnds.op).hom z = -z :=
  FoundationalLemmas.EilenbergSteenrodValues.reverseEnds_map_eq_neg T z

/-- The empty space has no cohomology in any degree. -/
theorem subsingleton_H_of_isEmpty {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R)
    (X : TopCat.{u}) [IsEmpty X] (q : ℕ) : Subsingleton ((T.H q).obj (op (incl.obj X))) :=
  FoundationalLemmas.EilenbergSteenrodValues.subsingleton_absolute_of_isEmpty T X q

/-- A theory is a homotopy invariant pretheory in Mathlib's sense, with values in the opposite
of the category of modules: its functors are the `H^q` and its boundary is `δ`. -/
theorem exists_homologyPretheory {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R) :
    ∃ (P : HomologyPretheory.{u} (ModuleCat.{u} R)ᵒᵖ (ComplexShape.down ℕ))
      (eₚ : ∀ q, P.Hₚ q ≅ (T.H q).rightOp) (e : ∀ q, P.H q ≅ incl ⋙ (T.H q).rightOp),
      P.IsHomotopyInvariant ∧ ∀ (q : ℕ) (X : TopPair.{u}),
        (P.δ (q + 1) q).app X ≫ (e q).hom.app X.snd =
          (eₚ (q + 1)).hom.app X ≫ (T.δ q X.map X.isEmbedding_map).op :=
  FoundationalLemmas.EilenbergSteenrodValues.exists_homologyPretheory T

/-- A homotopy equivalence of spaces induces bijections in every degree. -/
theorem bijective_of_homotopyEquiv {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R)
    (q : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X) (F : TopCat.Homotopy (f ≫ g) (𝟙 X))
    (G : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    Function.Bijective ((T.H q).map (incl.map f).op).hom :=
  FoundationalLemmas.EilenbergSteenrodValues.restrict_bijective_of_homotopyEquiv T q f g F G

/-- A map of pairs that is a homotopy equivalence on the spaces and on the subspaces separately
induces bijections on the relative groups. -/
theorem map_bijective_of_homotopyEquiv {R : Type u} [Ring R]
    (T : EilenbergSteenrodCohomology.{u} R) {P Q : TopPair.{u}} (f : P ⟶ Q)
    (g : Q.fst ⟶ P.fst) (h : Q.snd ⟶ P.snd)
    (F : TopCat.Homotopy (Hom.fst f ≫ g) (𝟙 P.fst))
    (F' : TopCat.Homotopy (g ≫ Hom.fst f) (𝟙 Q.fst))
    (G : TopCat.Homotopy (Hom.snd f ≫ h) (𝟙 P.snd))
    (G' : TopCat.Homotopy (h ≫ Hom.snd f) (𝟙 Q.snd)) (q : ℕ) :
    Function.Bijective ((T.H q).map f.op).hom :=
  FoundationalLemmas.EilenbergSteenrodValues.map_bijective_of_homotopyEquiv T f g h F F' G G' q

/-- Finite additivity follows from the axioms: for a clopen `A`, restriction gives a bijection
`H^q(X) → H^q(A) × H^q(X − A)`. -/
theorem prod_bijective_of_isClopen {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R)
    (q : ℕ) {X : TopCat.{u}} (A : Set X) (hA : IsClopen A) :
    Function.Bijective
      (((T.H q).map (incl.map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X)).op).hom.prod
        ((T.H q).map (incl.map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥Aᶜ ⟶ X)).op).hom) :=
  FoundationalLemmas.EilenbergSteenrodValues.restrict_prod_bijective_of_isClopen T A hA q

end TopPair.EilenbergSteenrodSanity
