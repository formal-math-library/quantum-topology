/-
The grading of the disoriented cobordism category by degree.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Lemmas.ClarkMorrisonWalker.Discs
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The parts of one degree of a morphism

A picture set beside a product keeps its degree and degrees add under gluing, so each local
relation, put anywhere, is homogeneous.  Hence, modulo the relations, every morphism is in one way
a sum of morphisms of single degrees.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.degree_insertPicture`;
* `ClarkMorrisonWalker.DisCob.exists_degreePart`, `DisCob.degreePart_of_mem`;
* `ClarkMorrisonWalker.DisCob.comp_mem_ofDegree`, `DisCob.iSup_ofDegree_eq_top`.
-/

namespace ClarkMorrisonWalker

open CategoryTheory Sum

variable {S T U : DisorientedSmoothing}

/-- The product has degree zero. -/
theorem DisorientedSurface.degree_product (S : DisorientedSmoothing) :
    (DisorientedSurface.product S).degree = 0 := by
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar_product,
    finsum_eq_zero_of_forall_eq_zero
      (show ∀ r, ((DisorientedSurface.product S).dots r : ℤ) = 0 from fun _ => rfl)]
  rfl

/-- A picture set beside a product has the degree of the picture. -/
theorem DisorientedSurface.degree_insertPicture (T : DisorientedSmoothing)
    {M : DisorientedSmoothing} (P : DisorientedSurface M DisorientedSmoothing.empty) :
    (P.insertPicture T).degree = P.degree := by
  classical
  have h0 : Nat.card DisorientedSmoothing.empty.Source = 0 :=
    Nat.card_of_isEmpty (α := PEmpty)
  have hp := DisorientedSurface.degree_product T
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar,
    DisorientedSurface.natCard_entry] at hp
  rw [DisorientedSurface.degree, DisorientedSurface.degree, DisorientedSurface.eulerChar,
    DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry,
    DisorientedSurface.natCard_entry, h0]
  have hsink : Nat.card (T.disjointUnion M).Sink = Nat.card T.Sink + Nat.card M.Sink :=
    Nat.card_sum
  have := Fintype.ofFinite (DisorientedSurface.product T).Region
  have := Fintype.ofFinite P.Region
  have he : ∑ᶠ r, (P.insertPicture T).euler r =
      ∑ᶠ r, (DisorientedSurface.product T).euler r + ∑ᶠ r, P.euler r := by
    show ∑ᶠ r : (DisorientedSurface.product T).Region ⊕ P.Region,
      Sum.elim (DisorientedSurface.product T).euler P.euler r = _
    simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  have hd : ∑ᶠ r, ((P.insertPicture T).dots r : ℤ) =
      ∑ᶠ r, ((DisorientedSurface.product T).dots r : ℤ) + ∑ᶠ r, (P.dots r : ℤ) := by
    show ∑ᶠ r : (DisorientedSurface.product T).Region ⊕ P.Region,
      ((Sum.elim (DisorientedSurface.product T).dots P.dots r : ℕ) : ℤ) = _
    simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  rw [hsink, he, hd]
  push_cast at hp ⊢
  linarith

open LocalPicture in
/-- The pictures of one local relation all have one degree. -/
theorem exists_degree_localRelations {R : Type} [CommRing R] {ω : Rˣ} {r : LocalCombination R}
    (hr : r ∈ localRelations R ω) : ∃ n : ℤ, ∀ P ∈ r.2.support, P.degree = n := by
  classical
  have he : ∀ M : DisorientedSmoothing, Nat.card {m : EndMark M DisorientedSmoothing.empty //
      m.isEntry = true} = Nat.card M.Sink := fun M => by
    rw [DisorientedSurface.natCard_entry]
    exact (congrArg (Nat.card M.Sink + ·) (Nat.card_of_isEmpty (α := PEmpty))).trans (add_zero _)
  have hsphere : ∀ d : ℕ, (sphere.withDots fun _ => d).degree = 2 - 2 * (d : ℤ) := fun d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, sphere,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have hdisc : ∀ d : ℕ, (disc.withDots fun _ => d).degree = 1 - 2 * (d : ℤ) := fun d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, disc, discs,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have hpair : ∀ d : Bool → ℕ,
      (discPair.withDots d).degree = 2 - 2 * ((d true : ℤ) + d false) := fun d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, discPair, discs,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have hseam : ∀ (b : Bool) (d : Bool → ℕ),
      ((seamDisc b).withDots d).degree = 1 - 2 * ((d true : ℤ) + d false) := fun b d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, seamDisc,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have htube : tube.degree = 0 := by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, tube, finsum_eq_sum_of_fintype]
  have htwo : facingSeams.degree = 1 ∧ turnedSeams.degree = 1 := by
    constructor <;>
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, facingSeams, turnedSeams,
        twoSeams, finsum_eq_sum_of_fintype, he]
  have hd0 : disc.degree = 1 := hdisc 0
  have hs0 : ∀ b, (seamDisc b).degree = 1 := fun b => hseam b fun _ => 0
  have one : ∀ {M : DisorientedSmoothing} {P : DisorientedSurface M DisorientedSmoothing.empty}
      {a : R} (n : ℤ), P.degree = n → ∀ Q ∈ (Finsupp.single P a).support, Q.degree = n :=
    fun n h Q hQ => Finset.mem_singleton.1 (Finsupp.support_single_subset hQ) ▸ h
  have sub : ∀ {M : DisorientedSmoothing}
      {u v : DisorientedSurface M DisorientedSmoothing.empty →₀ R} {n : ℤ},
      (∀ Q ∈ u.support, Q.degree = n) → (∀ Q ∈ v.support, Q.degree = n) →
        ∀ Q ∈ (u - v).support, Q.degree = n :=
    fun hu hv Q hQ => (Finset.mem_union.1 (Finsupp.support_sub hQ)).elim (hu Q) (hv Q)
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, one 2 (hsphere 0)⟩
  · exact ⟨0, sub (one 0 (by simp [hsphere])) (one 0 (DisorientedSurface.degree_product _))⟩
  · exact ⟨-3, one _ (by simp [hdisc])⟩
  · exact ⟨0, sub (sub (one 0 htube) (one 0 (by simp [hpair]))) (one 0 (by simp [hpair]))⟩
  · exact ⟨1, sub (one 1 (hs0 true)) (one 1 hd0)⟩
  · exact ⟨1, sub (one 1 (hs0 false)) (one 1 hd0)⟩
  · exact ⟨1, sub (one 1 htwo.1) (one 1 htwo.2)⟩
  · exact ⟨-1, sub (one _ (by simp [hseam])) (one _ (by simp [hseam]))⟩
  · exact ⟨-1, sub (one _ (by simp [hseam])) (one _ (by simp [hseam]))⟩

namespace DisCob

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Classes of cobordisms of degrees `m` and `n` compose to degree `k = m + n`. -/
theorem comp_mem_ofDegree {m n k : ℤ} (hk : m + n = k) {x : (of S : DisCob R ω) ⟶ of T}
    {y : (of T : DisCob R ω) ⟶ of U} (hx : x ∈ ofDegree R ω m S T)
    (hy : y ∈ ofDegree R ω n T U) : x ≫ y ∈ ofDegree R ω k S U := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, rfl, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨g, rfl, rfl⟩ := hb
      exact Submodule.subset_span
        ⟨f.comp g, (Discs.degree_comp f g).trans hk, ofCobordism_comp f g⟩

/-- The class of a combination of single cobordisms, scaled. -/
theorem map_single (f : DisorientedCobordism S T) (c : R) :
    (classFunctor R ω).map (Finsupp.single f c : Free.of R S ⟶ Free.of R T) =
      c • (ofCobordism f : (of S : DisCob R ω) ⟶ of T) := by
  refine (congrArg (classFunctor R ω).map (Finsupp.smul_single_one f c).symm).trans ?_
  rfl

/-- Every morphism is a combination of homogeneous ones. -/
theorem iSup_ofDegree_eq_top (S T : DisorientedSmoothing) :
    ⨆ n, ofDegree R ω n S T = ⊤ := by
  have : (classFunctor R ω).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (relationRel ω)).Full
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨a, rfl⟩ := (classFunctor R ω).map_surjective (X := Free.of R S) (Y := Free.of R T) x
  induction a using Finsupp.induction_linear with
  | zero => rw [(classFunctor R ω).map_zero]; exact zero_mem _
  | add a b ha hb => rw [(classFunctor R ω).map_add]; exact add_mem ha hb
  | single f c =>
    refine Submodule.mem_iSup_of_mem f.degree ?_
    exact Eq.mpr (congrArg (· ∈ ofDegree R ω _ S T) (map_single f c))
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨f, rfl, rfl⟩))

open scoped Classical in
/-- The part of degree `n` of a combination of cobordisms. -/
noncomputable def freePart (R : Type) [CommRing R] (S T : DisorientedSmoothing) (n : ℤ) :
    (Free.of R S ⟶ Free.of R T) →ₗ[R] (Free.of R S ⟶ Free.of R T) where
  toFun x := Finsupp.filter (fun f : DisorientedCobordism S T => f.degree = n)
    (x : DisorientedCobordism S T →₀ R)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

open scoped Classical in
/-- A combination of cobordisms of one degree is its own part of that degree and has no other. -/
theorem freePart_of_degree {x : Free.of R S ⟶ Free.of R T} {k : ℤ}
    (hx : ∀ f ∈ (x : DisorientedCobordism S T →₀ R).support, f.degree = k) (n : ℤ) :
    freePart R S T n x = if k = n then x else 0 := by
  split_ifs with h
  · exact Finsupp.filter_eq_self_iff _ _ |>.2 fun f hf =>
      (hx f (Finsupp.mem_support_iff.2 hf)).trans h
  · exact Finsupp.filter_eq_zero_iff _ _ |>.2 fun f hf => by
      by_contra hne
      exact h ((hx f (Finsupp.mem_support_iff.2 hne)).symm.trans hf)

/-- Composites of combinations of degrees `m` and `n` are combinations of degree `m + n`. -/
theorem degree_of_mem_support_comp {x : Free.of R S ⟶ Free.of R T} {y : Free.of R T ⟶ Free.of R U}
    {m n : ℤ} (hx : ∀ f ∈ (x : DisorientedCobordism S T →₀ R).support, f.degree = m)
    (hy : ∀ g ∈ (y : DisorientedCobordism T U →₀ R).support, g.degree = n) :
    ∀ h ∈ (x ≫ y : DisorientedCobordism S U →₀ R).support, h.degree = m + n := by
  classical
  intro h hh
  obtain ⟨f, hf, hh⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hh)
  obtain ⟨g, hg, hh⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hh)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hh)
  exact (Discs.degree_comp f g).trans (congrArg₂ (· + ·) (hx f hf) (hy g hg))

/-- What vanishes modulo the relations keeps vanishing in each degree. -/
theorem freePart_mem_relationSpan (n : ℤ) {z : Free.of R S ⟶ Free.of R T}
    (hz : z ∈ relationSpan (localRelations R ω) (Free.of R S) (Free.of R T)) :
    (freePart R S T n z : Free.of R S ⟶ Free.of R T) ∈
      relationSpan (localRelations R ω) (Free.of R S) (Free.of R T) := by
  classical
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem z hz =>
    obtain ⟨r, hr, U, f, g, rfl⟩ := hz
    obtain ⟨m, hm⟩ := exists_degree_localRelations hr
    induction f using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]; exact zero_mem _
    | add a b ha hb => rw [Preadditive.add_comp, map_add]; exact add_mem ha hb
    | single a p =>
      induction g using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]; exact zero_mem _
      | add b c hb hc => rw [Preadditive.comp_add, Preadditive.comp_add, map_add]; exact add_mem hb hc
      | single b q =>
        let F : Free.of R S ⟶ Free.of R (U.disjointUnion r.1) := Finsupp.single a p
        let G : Free.of R U ⟶ Free.of R T := Finsupp.single b q
        let w : Free.of R S ⟶ Free.of R T := F ≫ glueRelation U r ≫ G
        have hw : w ∈ relationSpan (localRelations R ω) (Free.of R S) (Free.of R T) :=
          Submodule.subset_span ⟨r, hr, U, F, G, rfl⟩
        have hF : ∀ h ∈ (F : DisorientedCobordism S (U.disjointUnion r.1) →₀ R).support,
            h.degree = a.degree := fun h hh =>
          congrArg _ (Finset.mem_singleton.1 (Finsupp.support_single_subset hh))
        have hG : ∀ h ∈ (G : DisorientedCobordism U T →₀ R).support, h.degree = b.degree :=
          fun h hh => congrArg _ (Finset.mem_singleton.1 (Finsupp.support_single_subset hh))
        have hr' : ∀ h ∈ (glueRelation U r :
            DisorientedCobordism (U.disjointUnion r.1) U →₀ R).support, h.degree = m := fun h hh => by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hh)
          exact (DisorientedSurface.degree_insertPicture U P).trans (hm P hP)
        have key := degree_of_mem_support_comp hF (degree_of_mem_support_comp hr' hG)
        have hpart := freePart_of_degree (x := w) key n
        show (freePart R S T n w : Free.of R S ⟶ Free.of R T) ∈ _
        rw [hpart]
        split_ifs
        · exact hw
        · exact zero_mem _

/-- A morphism has a part of each degree, linearly in it. -/
theorem exists_degreePart (S T : DisorientedSmoothing) (n : ℤ) :
    ∃ P : ((of S : DisCob R ω) ⟶ of T) →ₗ[R] ((of S : DisCob R ω) ⟶ of T),
      ∀ f, P (ofCobordism f) = if f.degree = n then ofCobordism f else 0 := by
  classical
  let q : (Free.of R S ⟶ Free.of R T) →ₗ[R] ((of S : DisCob R ω) ⟶ of T) :=
    { toFun := fun x => (classFunctor R ω).map x
      map_add' := fun _ _ => (classFunctor R ω).map_add
      map_smul' := fun _ _ => rfl }
  have : (classFunctor R ω).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (relationRel ω)).Full
  have hq : Function.Surjective q := fun x => (classFunctor R ω).map_surjective x
  let qf : (Free.of R S ⟶ Free.of R T) →ₗ[R] ((of S : DisCob R ω) ⟶ of T) :=
    q ∘ₗ freePart R S T n
  have hker : LinearMap.ker q ≤ LinearMap.ker qf := fun z hz => by
    have h0 : relationRel ω z 0 := (CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω)
      z 0).1 (hz.trans ((classFunctor R ω).map_zero _ _).symm)
    have h1 : z ∈ relationSpan (localRelations R ω) (Free.of R S) (Free.of R T) := by
      simpa [relationRel] using h0
    refine (CategoryTheory.Quotient.sound (relationRel ω) ?_).trans
      ((classFunctor R ω).map_zero (Free.of R S) (Free.of R T))
    show (freePart R S T n z : Free.of R S ⟶ Free.of R T) - 0 ∈ _
    rw [sub_zero]
    exact freePart_mem_relationSpan n h1
  refine ⟨(LinearMap.ker q).liftQ qf hker ∘ₗ
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap, fun f => ?_⟩
  have he : (q.quotKerEquivOfSurjective hq).symm (ofCobordism f) =
      Submodule.Quotient.mk (Finsupp.single f 1 : Free.of R S ⟶ Free.of R T) :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [LinearMap.comp_apply]
  erw [he, Submodule.liftQ_apply]
  show q (freePart R S T n (Finsupp.single f 1 : Free.of R S ⟶ Free.of R T)) = _
  rw [freePart_of_degree (k := f.degree) fun g hg => congrArg _
    (Finset.mem_singleton.1 (Finsupp.support_single_subset hg))]
  split_ifs
  · rfl
  · exact map_zero q

variable (R ω) in
/-- The part of degree `n` of a morphism. -/
noncomputable def degreePart (S T : DisorientedSmoothing) (n : ℤ) :
    ((of S : DisCob R ω) ⟶ of T) →ₗ[R] ((of S : DisCob R ω) ⟶ of T) :=
  (exists_degreePart S T n).choose

/-- A morphism of degree `m` is its own part of degree `m` and has no other. -/
theorem degreePart_of_mem {n m : ℤ} {x : (of S : DisCob R ω) ⟶ of T}
    (hx : x ∈ ofDegree R ω m S T) :
    degreePart R ω S T n x = if m = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]; split_ifs <;> simp
  | smul c a _ ha => rw [map_smul, ha]; split_ifs <;> simp
  | mem a ha =>
    obtain ⟨f, rfl, rfl⟩ := ha
    exact (exists_degreePart S T n).choose_spec f

end DisCob

end ClarkMorrisonWalker
