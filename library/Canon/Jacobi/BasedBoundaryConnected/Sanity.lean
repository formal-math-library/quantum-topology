import Canon.Jacobi.BasedBoundaryConnected
import Canon.Jacobi.BoundaryConnected
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Jacobi.VacuumConnSum
import Canon.Lemmas.Jacobi.VertexFreeLinked

/-!
# Tests for `A_bc(X ∪ Y)` and for the projection onto `A_bc(X)`

The series of a boundary-connected diagram lies in `A_bc(X ∪ Y)`, and a series lies in it exactly
when each of its terms is a combination of boundary-connected diagrams of any degrees; its
members with finitely many terms are the combinations of the diagrams. A strut whose two ends
carry labels is not in it, with or without skeleton and also beside a chord on the skeleton, nor
is the theta graph beside the skeleton; the chord from the skeleton to a label is in it. Infinite
sums are in it. The projection fixes the part, is onto, kills vacuum components, agrees in each
degree with the projection of `Jacobi.SupportSpace`, and on one circle is multiplicative for the
connected sum of series.
-/

noncomputable section

namespace Jacobi

namespace BasedBoundaryConnectedTest

open BasedSpace ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool} {Y : Type}

variable (k closed) in
/-- The series whose only term is the class of the diagram `D`, in its degree. -/
def series (D : ListedDiagram (X ⊕ Y)) : Completed k closed Y :=
  ⟨fun n => if n = D.degree then of k closed Y D else 0, fun n => by
    change (if n = D.degree then of k closed Y D else 0) ∈ degreePart k closed Y n
    split_ifs with h
    · exact h ▸ of_mem_degreePart D
    · exact Submodule.zero_mem _⟩

/-! ### The part `A_bc(X ∪ Y)` -/

/-- The series of a boundary-connected diagram lies in the part. -/
theorem series_mem {D : ListedDiagram (X ⊕ Y)} (hD : D.MeetsSkeleton) :
    series k closed D ∈ boundaryConnected k closed Y := fun n => by
  change (if n = D.degree then of k closed Y D else 0) ∈ _
  split_ifs with h
  · exact Submodule.subset_span ⟨D, h.symm, hD, rfl⟩
  · exact Submodule.zero_mem _

/-- A series lies in the part exactly when each of its terms lies in the linear span of the
classes of all the boundary-connected diagrams: the grading splits this span. -/
theorem mem_boundaryConnected_iff (a : Completed k closed Y) :
    a ∈ boundaryConnected k closed Y ↔ ∀ n, a.1 n ∈ Submodule.span k
      {b | ∃ D : ListedDiagram (X ⊕ Y), D.MeetsSkeleton ∧ b = of k closed Y D} := by
  constructor
  · intro h n
    refine Submodule.span_mono ?_ (h n)
    rintro _ ⟨D, -, hD, rfl⟩
    exact ⟨D, hD, rfl⟩
  · intro h n
    suffices key : ∀ x ∈ Submodule.span k
        {b | ∃ D : ListedDiagram (X ⊕ Y), D.MeetsSkeleton ∧ b = of k closed Y D},
        degreeProj k closed Y n x ∈ boundaryConnectedTerms k closed Y n by
      have hmap := key _ (h n)
      rw [degreeProj_of_mem (a.2 n)] at hmap
      exact hmap
    intro x hx
    induction hx using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨D, hD, rfl⟩ := hb
      rw [degreeProj_of]
      split_ifs with hn
      · exact Submodule.subset_span ⟨D, hn, hD, rfl⟩
      · exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The members with finitely many non-zero terms are the linear combinations of the series of
the boundary-connected diagrams: among finite sums the part is their linear span. -/
theorem mem_span_series_of_finite (a : Completed k closed Y)
    (ha : a ∈ boundaryConnected k closed Y) (N : ℕ) (hN : ∀ n, N ≤ n → a.1 n = 0) :
    a ∈ Submodule.span k {b | ∃ D : ListedDiagram (X ⊕ Y),
      D.MeetsSkeleton ∧ b = series k closed D} := by
  set S := {b | ∃ D : ListedDiagram (X ⊕ Y), D.MeetsSkeleton ∧ b = series k closed D}
  have key : ∀ n, ∀ x ∈ boundaryConnectedTerms k closed Y n,
      ∃ b ∈ Submodule.span k S, b.1 = fun m => if m = n then x else 0 := by
    intro n x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, rfl, hD, rfl⟩ := hx
      exact ⟨series k closed D, Submodule.subset_span ⟨D, hD, rfl⟩, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, funext fun m => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, hb'⟩ := hx
      obtain ⟨c, hc, hc'⟩ := hy
      refine ⟨b + c, Submodule.add_mem _ hb hc, ?_⟩
      rw [Submodule.coe_add, hb', hc']
      funext m
      by_cases hm : m = n <;> simp [hm]
    | smul r x _ hx =>
      obtain ⟨b, hb, hb'⟩ := hx
      refine ⟨r • b, Submodule.smul_mem _ r hb, ?_⟩
      rw [Submodule.coe_smul, hb']
      funext m
      by_cases hm : m = n <;> simp [hm]
  choose b hb hb' using fun n => key n (a.1 n) (ha n)
  have hsum : a = ∑ n ∈ Finset.range N, b n := by
    refine Subtype.ext (funext fun m => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    simp only [hb', Finset.sum_ite_eq]
    by_cases hm : m ∈ Finset.range N
    · rw [if_pos hm]
    · rw [if_neg hm, hN m (Nat.le_of_not_lt fun h => hm (Finset.mem_range.2 h))]
  rw [hsum]
  exact Submodule.sum_mem _ fun n _ => hb n

/-- A linear functional that vanishes on the boundary-connected diagrams of one degree and not
on a diagram of that degree keeps the series of the latter out of the part. -/
theorem series_notMem (φ : BasedSpace k closed Y →ₗ[k] k) (D : ListedDiagram (X ⊕ Y))
    (hφ : ∀ E : ListedDiagram (X ⊕ Y), E.degree = D.degree → E.MeetsSkeleton →
      φ (of k closed Y E) = 0) (hD : φ (of k closed Y D) ≠ 0) :
    series k closed D ∉ boundaryConnected k closed Y := fun h => by
  have h0 : boundaryConnectedTerms k closed Y D.degree ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨E, hE, hE', rfl⟩; exact hφ E hE hE')
  have h1 := h0 (h D.degree)
  rw [LinearMap.mem_ker] at h1
  change φ (if D.degree = D.degree then of k closed Y D else 0) = 0 at h1
  rw [if_pos rfl] at h1
  exact hD h1

/-- The only boundary-connected diagram on the empty skeleton is the empty diagram. -/
theorem isEmpty_of_meetsSkeleton [IsEmpty X] {D : ListedDiagram (X ⊕ Y)} (hD : D.MeetsSkeleton) :
    IsEmpty (D.V ⊕ D.L) :=
  ⟨fun a => isEmptyElim (hD a).choose⟩

/-- Without skeleton a strut with labelled ends is not boundary-connected, and its series is not
in the part: an end with a label does not meet the skeleton. -/
theorem strut_notMem_of_empty :
    series ℚ Empty.elim (strutAt (Sum.inr () : Empty ⊕ Unit) (Sum.inr ())) ∉
      boundaryConnected ℚ Empty.elim Unit := by
  refine series_notMem (lengthIndicator ℚ Empty.elim Unit (Sum.inr ()) 2) _ (fun E _ hE => ?_) ?_
  · rw [lengthIndicator_of, if_neg]
    rintro ⟨-, hlen⟩
    obtain ⟨l, -⟩ := List.exists_mem_of_length_pos (l := E.legs (Sum.inr ())) (by omega)
    exact (isEmpty_of_meetsSkeleton hE).false (Sum.inr l)
  · rw [lengthIndicator_of, if_pos ⟨inferInstanceAs (IsEmpty Empty), rfl⟩]
    exact one_ne_zero

/-- A chord from the skeleton to a label meets the skeleton, and its series is in the part. -/
theorem chord_to_label_mem :
    (strutAt (Sum.inl () : Unit ⊕ Unit) (Sum.inr ())).MeetsSkeleton ∧
      series ℚ (fun _ => true) (strutAt (Sum.inl () : Unit ⊕ Unit) (Sum.inr ())) ∈
        boundaryConnected ℚ (fun _ => true) Unit := by
  have h : (strutAt (Sum.inl () : Unit ⊕ Unit) (Sum.inr ())).MeetsSkeleton := by
    have h0 : (0 : Fin 2) ∈ (strutAt (Sum.inl () : Unit ⊕ Unit) (Sum.inr ())).legs
        (Sum.inl ()) := (mem_ofSites_legs _ _ _ _).2 rfl
    rintro (v | l)
    · exact v.elim
    · refine ⟨(), (0 : Fin 2), h0, ?_⟩
      fin_cases l
      · exact Diagram.Linked.refl _ _
      · exact Diagram.linked_pair SmallDiagram.strut.graph (Sum.inr (1 : Fin 2))
  exact ⟨h, series_mem h⟩

/-- Beside a circle, the strut with two labelled ends is not in the part. -/
theorem strut_notMem :
    series ℚ (fun _ : Unit => true) (strutAt (Sum.inr () : Unit ⊕ Unit) (Sum.inr ())) ∉
      boundaryConnected ℚ (fun _ : Unit => true) Unit := by
  refine series_notMem (lengthIndicator ℚ _ Unit (Sum.inl ()) 0) _ (fun E hdeg hE => ?_) ?_
  · rw [lengthIndicator_of, if_neg]
    rintro ⟨hV, hlen⟩
    have h1 : 0 < Fintype.card E.L := by
      have : (Fintype.card E.V + Fintype.card E.L) / 2 = 1 := hdeg.trans (strutAt_degree _ _)
      rw [Fintype.card_eq_zero] at this
      omega
    obtain ⟨⟨⟩, l, hl, -⟩ := hE (Sum.inr (Fintype.card_pos_iff.1 h1).some)
    rw [List.length_eq_zero_iff] at hlen
    rw [hlen] at hl
    exact List.not_mem_nil hl
  · rw [lengthIndicator_of, if_pos ⟨inferInstanceAs (IsEmpty Empty), rfl⟩]
    exact one_ne_zero

/-- A chord from the circle to a label beside a strut between labels. -/
def chordBesideStrut : ListedDiagram (Unit ⊕ Unit) :=
  ofSites SmallDiagram.parallelChords.graph
    ![Sum.inl (), Sum.inr (), Sum.inr (), Sum.inr ()]

/-- One component that misses the skeleton is enough: a chord from the circle to a label
together with a strut between labels is not in the part. -/
theorem chordBesideStrut_notMem :
    series ℚ (fun _ : Unit => true) chordBesideStrut ∉
      boundaryConnected ℚ (fun _ : Unit => true) Unit := by
  classical
  refine series_notMem (lengthIndicator ℚ _ Unit (Sum.inl ()) 1) _ (fun E hdeg hE => ?_) ?_
  · rw [lengthIndicator_of, if_neg]
    rintro ⟨hV, hlen⟩
    obtain ⟨l₀, hl₀⟩ := List.length_eq_one_iff.1 hlen
    have key : ∀ l : E.L, l = l₀ ∨ E.graph.pair (Sum.inr l) = Sum.inr l₀ := by
      intro l
      obtain ⟨⟨⟩, m, hm, hlm⟩ := hE (Sum.inr l)
      rw [hl₀, List.mem_singleton] at hm
      subst hm
      rcases hlm.eq_or_eq_of_isEmpty with h | h
      · exact Or.inl (Sum.inr.inj h).symm
      · right
        rcases hp : E.graph.pair (Sum.inr l) with ⟨v, i⟩ | p
        · exact isEmptyElim v
        · rw [hp] at h
          rw [Sum.inr.inj h]
    have hcard : Fintype.card E.L ≤ 2 := by
      have hinj : Function.Injective fun l : E.L => decide (l = l₀) := by
        intro a b hab
        rcases key a with ha | ha <;> rcases key b with hb | hb
        · rw [ha, hb]
        · by_cases hb' : b = l₀
          · rw [ha, hb']
          · simp [ha, hb'] at hab
        · by_cases ha' : a = l₀
          · rw [ha', hb]
          · simp [ha', hb] at hab
        · exact Sum.inr.inj (E.graph.pair_injective (ha.trans hb.symm))
      simpa using Fintype.card_le_of_injective _ hinj
    have hd : (Fintype.card E.V + Fintype.card E.L) / 2 =
        (Fintype.card Empty + Fintype.card (Fin 4)) / 2 := hdeg
    rw [Fintype.card_eq_zero, Fintype.card_empty, Fintype.card_fin] at hd
    omega
  · rw [lengthIndicator_of, if_pos ⟨inferInstanceAs (IsEmpty Empty), rfl⟩]
    exact one_ne_zero

/-- The part holds infinite sums: the series of `n` chords on the circle, `n = 0, 1, 2, …`, has
all terms non-zero and lies in it. -/
theorem exists_mem_forall_ne_zero :
    ∃ a : Completed ℚ (fun _ : Unit => true) Empty,
      a ∈ boundaryConnected ℚ (fun _ : Unit => true) Empty ∧ ∀ n, a.1 n ≠ 0 := by
  have hd : ∀ n, ((manyChords n).based Empty).degree = n := fun n => by
    change (Fintype.card Empty + Fintype.card (Fin n × Bool)) / 2 = n
    simp
  refine ⟨⟨fun n => of ℚ _ Empty ((manyChords n).based Empty),
    fun n => Submodule.subset_span ⟨_, hd n, rfl⟩⟩,
    fun n => Submodule.subset_span ⟨_, hd n, ?_, rfl⟩, fun n => ?_⟩
  · exact (isBoundaryConnected_unbased_iff ((manyChords n).based Empty)
      fun y => y.elim).1 fun v => Empty.elim v
  · exact of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))

/-! ### The older keepers of the same part -/

/-- The boundary-connected part of the diagrams with a univalent vertex in every component maps,
degree by degree, into `A_bc(X ∪ Y)`. -/
theorem series_toSupport_mem {D : TangleDiagram (X ⊕ Y)}
    (hD : D.IsBoundaryConnected (basedKinds closed Y)) :
    series k closed D.toSupport ∈ boundaryConnected k closed Y := by
  refine series_mem fun a => ?_
  obtain ⟨s, l, hs, hl, hal⟩ := hD a
  rcases s with x | y
  · exact ⟨x, l, hl, hal⟩
  · rcases hs with h | h <;> exact absurd h (by simp [basedKinds])

/-- The image of `Jacobi.TangleSpace.boundaryConnected` in `A^f(X ∪ Y)` lies in the span of the
diagrams whose components all meet the skeleton. -/
theorem map_tangleSpace_boundaryConnected_le :
    (TangleSpace.boundaryConnected k (basedKinds closed Y)).map (ofTangle k closed Y) ≤
      Submodule.span k {b | ∃ D : ListedDiagram (X ⊕ Y), D.MeetsSkeleton ∧
        b = of k closed Y D} := by
  rw [TangleSpace.boundaryConnected, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨D, hD, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨D.toSupport, fun a => ?_, ofTangle_of D⟩
  obtain ⟨s, l, hs, hl, hal⟩ := hD a
  rcases s with x | y
  · exact ⟨x, l, hl, hal⟩
  · rcases hs with h | h <;> exact absurd h (by simp [basedKinds])

/-- Without labels a series is in the part exactly when each term, read in the space of chord
diagrams with support `X`, is in `Jacobi.SupportSpace.boundaryConnected`. -/
theorem mem_boundaryConnected_iff_toSupport (a : Completed k closed Empty) :
    a ∈ boundaryConnected k closed Empty ↔
      ∀ n, toSupport k closed Empty (a.1 n) ∈ SupportSpace.boundaryConnected k closed := by
  rw [mem_boundaryConnected_iff]
  refine forall_congr' fun n => ⟨fun h => ?_, fun h => ?_⟩
  · generalize a.1 n = c at h ⊢
    induction h using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨D, hD, rfl⟩ := hb
      rw [toSupport_of D fun y => y.elim]
      exact Submodule.subset_span
        ⟨_, (isBoundaryConnected_unbased_iff D fun y => y.elim).2 hD, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  · rw [← ofSupport_toSupport (a.1 n)]
    generalize toSupport k closed Empty (a.1 n) = b at h ⊢
    induction h using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨D, hD, rfl⟩ := hb
      rw [ofSupport_of]
      exact Submodule.subset_span
        ⟨_, (isBoundaryConnected_unbased_iff (D.based Empty) fun y => y.elim).1 hD, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-! ### The projection -/

/-- The series of a diagram all of whose components meet the skeleton is fixed. -/
theorem projection_series {D : ListedDiagram (X ⊕ Empty)} (hD : D.MeetsSkeleton) :
    (boundaryConnectedProjection k closed (series k closed D) : Completed k closed Empty) =
      series k closed D := by
  refine Subtype.ext (funext fun n => ?_)
  change keepBoundaryConnected k closed (if n = D.degree then of k closed Empty D else 0) =
    if n = D.degree then of k closed Empty D else 0
  split_ifs
  · rw [keepBoundaryConnected_of, if_pos hD]
  · rw [map_zero]

/-- The series of a diagram with a vacuum component is sent to zero. -/
theorem projection_series_eq_zero {D : ListedDiagram (X ⊕ Empty)} (v : D.V)
    (hv : ∀ l : D.L, ¬ D.graph.Linked (Sum.inl v) (Sum.inr l)) :
    boundaryConnectedProjection k closed (series k closed D) = 0 := by
  have hD : ¬ D.MeetsSkeleton := fun h => by
    obtain ⟨x, l, -, hl⟩ := h (Sum.inl v)
    exact hv l hl
  refine Subtype.ext (Subtype.ext (funext fun n => ?_))
  change keepBoundaryConnected k closed (if n = D.degree then of k closed Empty D else 0) = 0
  split_ifs
  · rw [keepBoundaryConnected_of, if_neg hD]
  · rw [map_zero]

/-- The theta graph beside the skeleton is killed although its series is not zero, so it is not
in the part. -/
theorem projection_theta :
    ∀ {X : Type} (closed : X → Bool),
      boundaryConnectedProjection ℚ closed
          (series ℚ closed ((ofClosed X Diagram.theta).based Empty)) = 0 ∧
        series ℚ closed ((ofClosed X Diagram.theta).based Empty) ≠ 0 := by
  intro X closed
  refine ⟨projection_series_eq_zero (0 : Fin 2) fun l => Empty.elim l, fun h => ?_⟩
  have h1 : (fun n => if n = ((ofClosed X Diagram.theta).based Empty).degree then
      of ℚ closed Empty ((ofClosed X Diagram.theta).based Empty) else 0) = 0 := congrArg Subtype.val h
  have h2 := congrFun h1 ((ofClosed X Diagram.theta).based Empty).degree
  simp only [if_pos] at h2
  have h3 := congrArg (SupportSpace.toClosed (closed := closed) ∘
    toSupport ℚ closed Empty) h2
  simp only [Function.comp_apply, Pi.zero_apply, map_zero] at h3
  rw [toSupport_of _ fun y => y.elim] at h3
  exact cls_theta_ne_zero ℚ
    ((SupportSpace.toClosed_of_ofClosed Diagram.theta).symm.trans h3)

/-- The series of the empty diagram on a circle is kept and is not zero: the projection is
not the zero map. -/
theorem projection_empty :
    (boundaryConnectedProjection ℚ (fun _ : Unit => true)
        (series ℚ _ ((ListedDiagram.empty Unit).based Empty)) :
      Completed ℚ (fun _ : Unit => true) Empty) ≠ 0 := by
  have hD : ((ListedDiagram.empty Unit).based Empty).MeetsSkeleton := by
    rintro (v | l)
    · exact Empty.elim v
    · exact Empty.elim l
  rw [projection_series hD]
  intro h
  have h1 := congrFun (congrArg Subtype.val h) ((ListedDiagram.empty Unit).based Empty).degree
  change (if ((ListedDiagram.empty Unit).based Empty).degree =
      ((ListedDiagram.empty Unit).based Empty).degree then
    of ℚ (fun _ => true) Empty ((ListedDiagram.empty Unit).based Empty) else 0) = 0 at h1
  rw [if_pos rfl] at h1
  exact of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty)) h1

/-- The projection fixes the elements of the part, hence is onto it and idempotent. -/
theorem projection_apply_coe (a : boundaryConnected k closed Empty) :
    boundaryConnectedProjection k closed (a : Completed k closed Empty) = a := by
  refine Subtype.ext (Subtype.ext (funext fun n => ?_))
  change keepBoundaryConnected k closed (a.1.1 n) = a.1.1 n
  have h : a.1.1 n ∈ boundaryConnectedTerms k closed Empty n := a.2 n
  generalize a.1.1 n = c at h ⊢
  induction h using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨D, -, hD, rfl⟩ := hb
    rw [keepBoundaryConnected_of, if_pos hD]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, hx]

/-- The projection is onto `A_bc(X)`. -/
theorem projection_surjective :
    Function.Surjective (boundaryConnectedProjection k closed) := fun a =>
  ⟨a, projection_apply_coe a⟩

/-- In each degree the projection is `Jacobi.SupportSpace.boundaryConnectedProjection` of the
term. -/
theorem toSupport_projection (a : Completed k closed Empty) (n : ℕ) :
    toSupport k closed Empty ((boundaryConnectedProjection k closed a).1.1 n) =
      (SupportSpace.boundaryConnectedProjection k closed (toSupport k closed Empty (a.1 n)) :
        SupportSpace k closed) :=
  toSupport_ofSupport _

/-! ### Multiplicativity on one circle -/

variable (k) in
/-- The term of degree `n` of the product of two series of diagrams on one circle: the connected
sums of their terms of complementary degrees. -/
def circleProduct [Invertible (2 : k)] (a b : Completed k (fun _ : Unit => true) Empty) (n : ℕ) :
    SupportSpace k (fun _ : Unit => true) :=
  ∑ p ∈ Finset.antidiagonal n, SupportSpace.forgetUnit k (fun _ : Unit => true)
    (SupportSpace.connSumAlong k (fun _ : Unit => true) () ()
      (toSupport k _ Empty (a.1 p.1)) (toSupport k _ Empty (b.1 p.2)))

/-- Renaming the components of the support commutes with dropping the vacuum components. -/
theorem dropVacuum_forgetUnit (x : SupportSpace k
    (Sum.elim (fun _ : {u : Unit // u ≠ ()} => true) fun _ : Unit => true)) :
    SupportSpace.dropVacuum k _ (SupportSpace.forgetUnit k (fun _ : Unit => true) x) =
      SupportSpace.forgetUnit k (fun _ : Unit => true) (SupportSpace.dropVacuum k _ x) := by
  classical
  induction x using SupportSpace.induction_on with
  | h0 => simp only [map_zero]
  | hof F =>
    rw [SupportSpace.forgetUnit_of, SupportSpace.dropVacuum_of, SupportSpace.dropVacuum_of]
    by_cases hF : F.IsBoundaryConnected
    · rw [if_pos hF, if_pos (show (F.comap _).IsBoundaryConnected from hF),
        SupportSpace.forgetUnit_of]
    · rw [if_neg hF, if_neg (show ¬ (F.comap _).IsBoundaryConnected from hF), map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- The projection of `A = A(○)` is multiplicative: the product of the images is the image of
the product, in every degree. -/
theorem projection_circleProduct [Invertible (2 : k)]
    (a b : Completed k (fun _ : Unit => true) Empty) (n : ℕ) :
    circleProduct k (boundaryConnectedProjection k _ a).1 (boundaryConnectedProjection k _ b).1 n =
      SupportSpace.dropVacuum k _ (circleProduct k a b n) := by
  rw [circleProduct, circleProduct, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dropVacuum_forgetUnit, SupportSpace.dropVacuum_connSumAlong, toSupport_projection,
    toSupport_projection]
  rfl

end BasedBoundaryConnectedTest

end Jacobi

end
