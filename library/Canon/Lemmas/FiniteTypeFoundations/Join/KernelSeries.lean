import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingDegree
import Canon.Lemmas.FiniteTypeFoundations.Join.GluingBridge
import Canon.Lemmas.FiniteTypeFoundations.Join.KernelPieces
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OpenGaussian
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# The series that joins

The exponential of a strut for a component with one colour and `λ(x, y; r)` for a component with
two multiply to a series whose pairing with an open diagram is the joined diagram read among
coloured diagrams.

## Main definitions and results

* `FiniteTypeFoundations.openKernelHom`: mixed open diagrams read among coloured diagrams.
* `FiniteTypeFoundations.kernelSeries`: the series.
* `FiniteTypeFoundations.component_kernelSeries`: its terms as sums of kernel factors.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram

variable {S Y : Type}

/-- The kinds of mixed open diagrams are plain. -/
theorem kernelKinds_plain :
    (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk) = fun _ => SiteKind.asterisk := by
  funext t
  rcases t with s | y <;> rfl

variable (S Y) in
/-- Mixed open diagrams among diagrams with coloured legs, as a linear map. -/
def openKernelLinear :
    TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk) →ₗ[ℚ]
      DiagramSpace ℚ (S ⊕ Y) :=
  (ofOpenSpace (S ⊕ Y)).comp (TangleSpace.castKinds ℚ kernelKinds_plain)

theorem openKernelLinear_of (E : TangleDiagram (S ⊕ Y)) :
    openKernelLinear S Y (TangleSpace.of ℚ _ E) = DiagramSpace.of ℚ E.graph E.site := by
  rw [openKernelLinear, LinearMap.comp_apply, TangleSpace.castKinds_of, ofOpenSpace_of]

variable (S Y) in
/-- Mixed open diagrams among diagrams with coloured legs, as a map of algebras. -/
def openKernelHom :
    TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk) →ₐ[ℚ]
      DiagramSpace ℚ (S ⊕ Y) :=
  AlgHom.ofLinearMap (openKernelLinear S Y)
    (by
      rw [TangleSpace.stack_one_def, openKernelLinear_of, DiagramSpace.one_def,
        ← DiagramSpace.of_map (TangleDiagram.empty (S ⊕ Y)).graph
          (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.equivOfIsEmpty Empty (Fin 0)) _ Fin.elim0
          (fun l => l.elim)]
      exact congrArg (fun G => DiagramSpace.of ℚ G Fin.elim0)
        (Jacobi.Diagram.ext fun x => by rcases x with ⟨v, -⟩ | l; exacts [v.elim0, l.elim0]))
    (fun x y => by
      induction x using TangleSpace.induction_on with
      | h0 => simp
      | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
      | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, ha, smul_mul_assoc]
      | hof D =>
        induction y using TangleSpace.induction_on with
        | h0 => simp
        | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
        | hsmul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha, mul_smul_comm]
        | hof E =>
          rw [TangleSpace.of_mul_of, openKernelLinear_of, openKernelLinear_of, openKernelLinear_of,
            DiagramSpace.of_mul_of]
          refine congrArg (DiagramSpace.of ℚ (D.graph.sum E.graph)) (funext fun l => ?_)
          rcases l with l | l
          · exact (D.stack E).site_eq_of_mem
              (List.mem_append_left _ (List.mem_map.2 ⟨l, D.mem_legs_site l, rfl⟩))
          · exact (D.stack E).site_eq_of_mem
              (List.mem_append_right _ (List.mem_map.2 ⟨l, E.mem_legs_site l, rfl⟩)))

variable [DecidableEq S] [DecidableEq Y]

/-- A chord becomes a strut. -/
theorem openKernelHom_chordClass (p : S × Y) :
    openKernelHom S Y (chordClass ℚ _ p) =
      DiagramSpace.strut ℚ (Sum.inr p.2) (Sum.inl p.1) := by
  refine (openKernelLinear_of (chordTo p)).trans ?_
  refine congrArg (DiagramSpace.of ℚ SmallDiagram.strut.graph) (funext fun l => ?_)
  change Fin 2 at l
  fin_cases l
  · exact SmallDiagram.strandChord_site_zero _ _
  · exact SmallDiagram.strandChord_site_one _ _

/-- A component with two colours becomes recoloured terms of `λ(x, y; r)`. -/
theorem openKernelHom_embedSites (s : S) {x y : Y} (h : x ≠ y)
    (z : TangleSpace ℚ (colourKinds 3)) :
    openKernelHom S Y (TangleSpace.embedSites ℚ (colourKinds 3) _
        (isPartialInv_pieceColours s h) (kinds_pieceColours s x y) z) =
      DiagramSpace.recolour ℚ (pieceColours s x y) (ofOpenLinear 3 z) := by
  induction z using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [TangleSpace.embedSites_of, ofOpenLinear_of, DiagramSpace.recolour_of]
    refine (openKernelLinear_of _).trans ?_
    refine congrArg (DiagramSpace.of ℚ D.graph) (funext fun l => ?_)
    exact TangleDiagram.site_eq_of_mem _
      ((D.embedSites_legs_apply (isPartialInv_pieceColours s h) _).symm ▸ D.mem_legs_site l)

/-- The series of one component. -/
def siteSeries (s : S) : List Y → JacobiSeries ℚ (S ⊕ Y)
  | [y] => GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
      ⟨DiagramSpace.strut ℚ (Sum.inr y) (Sum.inl s), DiagramSpace.strut_mem_degreePart _ _⟩)
  | [x, y] => JacobiSeries.recolour ℚ (pieceColours s x y) bchOpen
  | _ => 1

/-- The series that joins along `c`. -/
def kernelSeries [Fintype S] (c : S → List Y) : JacobiSeries ℚ (S ⊕ Y) :=
  ∏ s, siteSeries s (c s)

omit [DecidableEq S] in
/-- The term of a degree of one component. -/
theorem component_siteSeries [DecidableEq S] (s : S) (l : List Y)
    (hl : (∃ y, l = [y]) ∨ ∃ x y, x ≠ y ∧ l = [x, y]) (d : ℕ) :
    GradedCompletion.component _ d (siteSeries s l) =
      ∑ n ∈ Finset.piAntidiag l.toFinset d, openKernelHom S Y (sitePiece n s l) := by
  rcases hl with ⟨y, rfl⟩ | ⟨x, y, h, rfl⟩
  · rw [siteSeries, GradedCompletion.component_exp_ofHomogeneous_one, Finset.sum_eq_single
      (Pi.single y d)]
    · rw [sitePiece, map_smul, map_pow, openKernelHom_chordClass, Pi.single_eq_same,
        Algebra.algebraMap_self, RingHom.id_apply]
    · intro n hn hne
      obtain ⟨hsum, hsupp⟩ := Finset.mem_piAntidiag.mp hn
      refine absurd (funext fun z => ?_) hne
      by_cases hz : z = y
      · subst hz
        rw [Pi.single_eq_same]
        simpa using hsum
      · rw [Pi.single_eq_of_ne hz]
        by_contra hnz
        exact hz (by simpa using hsupp z hnz)
    · intro hd
      refine absurd (Finset.mem_piAntidiag.mpr ⟨by simp, fun z hz => ?_⟩) hd
      by_contra hne
      have hzy : z ≠ y := by simpa using hne
      exact hz (by simp [hzy])
  · rw [siteSeries, JacobiSeries.recolour, GradedCompletion.component_map]
    refine (congrArg (DiagramSpace.recolour ℚ (pieceColours s x y))
      (component_ofOpenSeries _ d)).trans ?_
    change DiagramSpace.recolour ℚ (pieceColours s x y)
      (ofOpenLinear 3 (GradedCompletion.component _ d bchSeries)) = _
    rw [component_bchSeries, map_sum, map_sum]
    refine Finset.sum_nbij' (fun p => Pi.single x p.1 + Pi.single y p.2) (fun n => (n x, n y))
      (fun p hp => ?_) (fun n hn => ?_) (fun p _ => ?_) (fun n hn => ?_) fun p _ => ?_
    · refine Finset.mem_piAntidiag.mpr ⟨?_, fun z hz => ?_⟩
      · simpa [h, Ne.symm h] using hp
      · by_contra hne
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
          or_false, not_or] at hne
        exact hz (by simp [hne.1, hne.2])
    · obtain ⟨hsum, -⟩ := Finset.mem_piAntidiag.mp hn
      simpa [h] using hsum
    · simp [h, Ne.symm h]
    · obtain ⟨-, hsupp⟩ := Finset.mem_piAntidiag.mp hn
      funext z
      by_cases hx : z = x
      · subst hx
        simp [h]
      · by_cases hy : z = y
        · subst hy
          simp [Ne.symm h]
        · have : n z = 0 := by
            by_contra hnz
            simpa [hx, hy] using hsupp z hnz
          simp [hx, hy, this]
    · rw [sitePiece, dif_pos h, openKernelHom_embedSites]
      · simp [h, Ne.symm h]
      · exact h

omit [DecidableEq S] [DecidableEq Y] in
/-- A sum over the splittings of a degree between two disjoint sets of colours. -/
theorem sum_piAntidiag_union {R : Type*} [CommSemiring R] [DecidableEq Y] {A B : Finset Y}
    (h : Disjoint A B) (F G : (Y → ℕ) → R)
    (hF : ∀ m n, (∀ a ∈ A, m a = n a) → F m = F n) (hG : ∀ m n, (∀ b ∈ B, m b = n b) → G m = G n)
    (d : ℕ) :
    ∑ n ∈ Finset.piAntidiag (A ∪ B) d, F n * G n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (∑ a ∈ Finset.piAntidiag A p.1, F a) * ∑ b ∈ Finset.piAntidiag B p.2, G b := by
  simp only [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun q _ => q.2.1 + q.2.2)
    (fun n _ => ⟨(∑ a ∈ A, n a, ∑ b ∈ B, n b),
      (fun z => if z ∈ A then n z else 0, fun z => if z ∈ B then n z else 0)⟩)
    (fun q hq => ?_) (fun n hn => ?_) (fun q hq => ?_) (fun n hn => ?_) (fun q hq => ?_)
  all_goals
    try simp only [Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_piAntidiag] at hq ⊢
    try simp only [Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_piAntidiag] at hn ⊢
  · obtain ⟨hd, ⟨ha, ha'⟩, hb, hb'⟩ := hq
    refine ⟨?_, fun z hz => ?_⟩
    · have h1 : ∑ z ∈ A, q.2.2 z = 0 := Finset.sum_eq_zero fun z hz => by
        by_contra hne
        exact Finset.disjoint_left.mp h hz (hb' z hne)
      have h2 : ∑ z ∈ B, q.2.1 z = 0 := Finset.sum_eq_zero fun z hz => by
        by_contra hne
        exact Finset.disjoint_left.mp h (ha' z hne) hz
      simp [Finset.sum_union h, Finset.sum_add_distrib, ha, hb, h1, h2, hd]
    · by_contra hne
      rw [Finset.mem_union, not_or] at hne
      exact hz (Nat.add_eq_zero_iff.mpr ⟨by_contra fun e => hne.1 (ha' z e),
        by_contra fun e => hne.2 (hb' z e)⟩)
  · refine ⟨(Finset.sum_union h).symm.trans hn.1, ⟨Finset.sum_congr rfl fun z hz => if_pos hz,
      fun z hz => ?_⟩, Finset.sum_congr rfl fun z hz => if_pos hz, fun z hz => ?_⟩
    · by_contra hne
      exact hz (if_neg hne)
    · by_contra hne
      exact hz (if_neg hne)
  · obtain ⟨⟨i, j⟩, a, b⟩ := q
    obtain ⟨-, ⟨ha, ha'⟩, hb, hb'⟩ := hq
    have hA : ∀ z ∈ A, b z = 0 := fun z hz => by
      by_contra hne
      exact Finset.disjoint_left.mp h hz (hb' z hne)
    have hB : ∀ z ∈ B, a z = 0 := fun z hz => by
      by_contra hne
      exact Finset.disjoint_left.mp h (ha' z hne) hz
    refine Sigma.ext (Prod.ext ?_ ?_) (heq_of_eq (Prod.ext (funext fun z => ?_) (funext fun z => ?_)))
    · exact (Finset.sum_congr rfl fun z hz => by simp [hA z hz]).trans ha
    · exact (Finset.sum_congr rfl fun z hz => by simp [hB z hz]).trans hb
    · by_cases hz : z ∈ A
      · simp [hz, hA z hz]
      · simpa [hz, eq_comm] using fun e => hz (ha' z e)
    · by_cases hz : z ∈ B
      · simp [hz, hB z hz]
      · simpa [hz, eq_comm] using fun e => hz (hb' z e)
  · funext z
    by_cases hzA : z ∈ A
    · simp [hzA, Finset.disjoint_left.mp h hzA]
    · by_cases hzB : z ∈ B
      · simp [hzA, hzB]
      · have : n z = 0 := by
          by_contra hne
          simpa [hzA, hzB] using hn.2 z hne
        simp [hzA, hzB, this]
  · obtain ⟨-, ⟨-, ha'⟩, -, hb'⟩ := hq
    refine congrArg₂ (· * ·) (hF _ _ fun z hz => ?_) (hG _ _ fun z hz => ?_)
    · have : q.2.2 z = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp h hz (hb' z hne)
      simp [this]
    · have : q.2.1 z = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp h (ha' z hne) hz
      simp [this]

omit [DecidableEq S] in
/-- The factor of a component depends only on the numbers of its colours. -/
theorem sitePiece_congr [DecidableEq S] (s : S) (l : List Y) {m n : Y → ℕ}
    (h : ∀ y ∈ l, m y = n y) : sitePiece m s l = sitePiece n s l := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · rfl
  · simp only [sitePiece, h x List.mem_cons_self]
  · simp only [sitePiece, h x List.mem_cons_self, h y (List.mem_cons_of_mem _ List.mem_cons_self)]
  · rfl

variable [Fintype S] [Fintype Y] {c : S → List Y}
  (hc : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : S => false) c)

include hc in
/-- **The terms of the series that joins** are the products of the factors of the components. -/
theorem component_kernelSeries (hlen : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, c s = [x, y]) (d : ℕ) :
    GradedCompletion.component _ d (kernelSeries c) =
      ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset Y) d,
        openKernelHom S Y ((Finset.univ : Finset S).toList.map fun s => sitePiece n s (c s)).prod := by
  have hlen' : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, x ≠ y ∧ c s = [x, y] := fun s => by
    rcases hlen s with h | ⟨x, y, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, y, ?_, h⟩
      have := hc.toIsCutting.nodup s
      simpa [h] using this
  have huniv : ((Finset.univ : Finset S).toList.flatMap c).toFinset = (Finset.univ : Finset Y) := by
    rw [List.toFinset_eq_of_perm _ _ (perm_flatMap_univ hc), Finset.toList_toFinset]
  have key : ∀ L : List S, L.Nodup → ∀ d,
      GradedCompletion.component _ d (L.map fun s => siteSeries s (c s)).prod =
        ∑ n ∈ Finset.piAntidiag (L.flatMap c).toFinset d,
          openKernelHom S Y (L.map fun s => sitePiece n s (c s)).prod := by
    intro L hL
    induction L with
    | nil =>
      intro d
      simp only [List.map_nil, List.prod_nil, List.flatMap_nil, List.toFinset_nil, map_one,
        Finset.piAntidiag_empty, GradedCompletion.component_one]
      split_ifs <;> simp
    | cons s L ih =>
      intro d
      obtain ⟨hs, hL⟩ := List.nodup_cons.mp hL
      have hdisj : Disjoint (c s).toFinset (L.flatMap c).toFinset := by
        rw [List.disjoint_toFinset_iff_disjoint]
        intro y hy hy'
        obtain ⟨t, ht, hty⟩ := List.mem_flatMap.mp hy'
        exact hc.toIsCutting.disjoint s t (fun e => hs (e ▸ ht)) hy hty
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.toFinset_append, map_mul,
        GradedCompletion.component_mul, ih hL]
      rw [sum_piAntidiag_union hdisj
        (fun n => openKernelHom S Y (sitePiece n s (c s)))
        (fun n => openKernelHom S Y (L.map fun t => sitePiece n t (c t)).prod)
        (fun m n h => congrArg _ (sitePiece_congr s _ fun y hy => h y (List.mem_toFinset.mpr hy)))
        (fun m n h => congrArg _ (congrArg List.prod (List.map_congr_left fun t ht =>
          sitePiece_congr t _ fun y hy =>
            h y (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hy⟩)))))]
      exact Finset.sum_congr rfl fun p _ =>
        congrArg (· * _) (component_siteSeries s (c s) (hlen' s) p.1)
  rw [kernelSeries, ← Finset.prod_map_toList, key _ (Finset.nodup_toList _), huniv]

end FiniteTypeFoundations

end
