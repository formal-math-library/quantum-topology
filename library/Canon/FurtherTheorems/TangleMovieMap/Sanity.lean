import Canon.KhovanovRozansky.CobordismMap.Sanity
import Canon.KhovanovRozansky.Complex.Sanity
import Canon.KhovanovRozansky.ComplexOfTangle
import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Lemmas.KhovanovRozansky.KinkUnique
import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeElements
import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeMatrices
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Degrees
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Matching
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.ErasedFactors
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleAdding
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleErasing
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideEdges
import Canon.Lemmas.FurtherTheorems.TangleMovie.EmptyFrame
import Canon.Lemmas.FurtherTheorems.TangleMovieMap.Isomorphism
import Canon.Lemmas.StandardForms.KhovanovRozansky.ParityObstruction
import Canon.Lemmas.Tangle.SmallCodes
import Canon.FurtherTheorems.TangleMovie.Sanity
import Canon.FurtherTheorems.TangleMovieMap
import Canon.FurtherTheorems.TangleMovieMap.Shift.Sanity
import Canon.Models.FurtherTheorems.TangleMovie.StrandFrame
import Canon.Models.FurtherTheorems.TangleMovieMap.Classes
import Canon.Models.FurtherTheorems.TangleMovieMap.RoundCircle
import Canon.Models.FurtherTheorems.TangleMovieMap.SphereDegree

/-!
# Tests for the maps of movies of tangles

* Complexes: those of any two marked diagrams of one tangle are isomorphic, and that of a strand is
  the factorization of an arc.
* Maps of the form `1 ⊗ F`: for links they are those of the library's marked link diagrams, and each
  has one class in the category `K_w`.
* Steps: the maps of the birth and the death of a circle, of the saddle that cuts a circle in two
  and of an erased mark are computed.  A kink has one map up to factors, and the maps of all
  Reidemeister moves are isomorphisms.
* Movies: the only map of a movie without steps is the identity, the maps of movies compose, and the
  birth and death of a circle, a sphere, give zero for `n ≥ 2`.
-/

namespace FurtherTheorems.TangleMovieMap

open CategoryTheory MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

section Complex

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} (n : ℕ)

/-- For a complex of factorizations the shift `⟨k⟩` is the `k`-fold shift `⟨1⟩`. -/
theorem nonempty_shift_natCast_iso
    (X : CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ) (k : ℕ) :
    Nonempty ((Kw.shift (k, 0)).obj ((Kw.ofComplex n ε).obj (hmfComplex X)) ≅
      (Kw.ofComplex n ε).obj (hmfComplex (shiftIter k X))) := by
  induction k with
  | zero => exact ⟨(shiftFunctorZero' (Kw n ε) (((0 : ℕ) : ZMod 2), (0 : ℤ)) (by simp)).app _⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨f⟩ := nonempty_shift_iso_parityShift (n := n) (ε := ε)
    have h : shiftIter (k + 1) X =
        ((MatrixFactorization.shiftFunctor _ n _).mapHomologicalComplex _).obj (shiftIter k X) :=
      Function.iterate_succ_apply' _ _ _
    rw [h]
    exact ⟨(shiftFunctorAdd' (Kw n ε) ((k : ZMod 2), (0 : ℤ)) (1, 0) _ (by simp)).app _ ≪≫
      (Kw.shift (1, 0)).mapIso e ≪≫ f.app _⟩

/-- Property. The complexes of any two marked diagrams of one tangle are isomorphic. -/
theorem nonempty_complex_iso_of_presents {k l : ℕ} (L : TangleB k l) (M M' : MarkedCode ε)
    (hM : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ M.code.Presents M.orientation T)
    (hM' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ M'.code.Presents M'.orientation T) :
    Nonempty (M.complex n ≅ M'.complex n) := by
  obtain ⟨e⟩ := nonempty_shift_natCast_iso n
    (complex.strict n M.code M.orientation M.marking ε M.out_eq) M.code.numCrossings
  obtain ⟨e'⟩ := nonempty_shift_natCast_iso n
    (complex.strict n M'.code M'.orientation M'.marking ε M'.out_eq) M'.code.numCrossings
  have h := (StandardForms.KhovanovRozansky.complexEquiv_strict_shiftIter n L M.orientation
    M'.orientation M.marking M'.marking hM hM' ε M.out_eq M'.out_eq).shiftIter M.code.numCrossings
  rw [← shiftIter_add] at h
  obtain ⟨f⟩ := h.trans (complexEquiv_shiftIter_of_even _ (k := M'.code.numCrossings)
    ⟨M.code.numCrossings + M'.code.numCrossings, by omega⟩)
  exact ⟨e ≪≫ f ≪≫ e'.symm⟩

/-- Link. Without the shift `⟨1⟩` of every crossing, the complex of a frame is a complex of its
tangle in the sense of `KhovanovRozansky.IsComplexOfTangle`. -/
theorem isComplexOfTangle_complex (F : Frame ε) : IsComplexOfTangle n F.tangle ε
    ((Kw.shift (F.diagram.code.numCrossings, 0)).obj (F.diagram.complex n)) := by
  obtain ⟨-, hg, -, comp, par, -, h, -⟩ := F.isPlaced
  exact ⟨_, F.diagram.orientation, F.diagram.marking, F.diagram.out_eq,
    ⟨_, TangleB.FixedEndIsotopic.refl _, hg, comp, par, h⟩, ⟨(shiftFunctorCompIsoId (Kw n ε)
      ((F.diagram.code.numCrossings : ZMod 2), (0 : ℤ)) (F.diagram.code.numCrossings, 0)
        (Prod.ext (CharTwo.add_self_eq_zero _) rfl)).app _⟩⟩

/-- Example. The complex of a strand without marks between its ends is the factorization of its arc,
from the bottom end point to the top end point, in cohomological degree `0`. -/
theorem nonempty_complex_strand_iso : Nonempty ((strandCode 0 0).complex n ≅ strand n) := by
  obtain ⟨e⟩ := Arc.nonempty_complex_iso (strandCode 0 0).orientation (strandCode 0 0).marking
    (strandCode 0 0).out_eq rfl rfl (fun _ => rfl) (p := Sum.inl 0) (q := Sum.inr 0) rfl
      (n := n) (by simp [boundaryPotential, sub_eq_neg_add])
  exact ⟨(shiftFunctorZero' (Kw n strandSigns) (((0 : ℕ) : ZMod 2), (0 : ℤ)) (by simp)).app _ ≪≫
    (Kw.ofComplex n strandSigns).mapIso e⟩

/-- Value. The complex of the empty diagram is not zero, and its identity has infinite order. -/
theorem zsmul_id_complex_ne_zero (M : MarkedCode ε) [IsEmpty M.Position] {k : ℤ} (hk : k ≠ 0) :
    k • 𝟙 (M.complex n) ≠ 0 := by
  have h : M.code.numCrossings + (M.arcs.length + M.marking.marklessLoops.length) = 0 :=
    not_not.1 fun h => IsEmpty.false (M.positionEquiv.symm ⟨0, Nat.pos_of_ne_zero h⟩)
  refine zsmul_id_shift_ne_zero _ _ _ ((M.pieces_eq n).trans (List.ofFn_eq_nil_iff.2 h)) ?_ hk
  rw [(Nat.add_eq_zero_iff.1 h).1, Nat.cast_zero]
  rfl

end Complex

section Link

set_option smartUnfolding false

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

/-- A marked link diagram, as a marked tangle diagram without end points. -/
abbrev ofLink (m : LinkMarking X) : MarkedCode fun p : Fin 0 ⊕ Fin 0 => isEmptyElim p where
  code := TangleB.PD.ofLinkCode X.1
  orientation := linkOrientation X.1 X.2
  marking := m
  out_eq p := isEmptyElim p

/-- Link. For links the basis and the two differentials are those of the library's complex of a
marked link diagram. -/
theorem differentials_ofLink (m : LinkMarking X) :
    (ofLink m).indexEquiv n = m.indexEquiv n ∧
      (ofLink m).factorDifferential n = m.factorDifferential n ∧
      (ofLink m).edgeDifferential n = m.edgeDifferential n :=
  ⟨rfl, rfl, rfl⟩

/-- An identity at a factor, for links. -/
theorem isIdentityAt_ofLink {m : LinkMarking X} {m' : LinkMarking Y} {p : ZMod 2} {h : ℤ}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (r : m.Position) (r' : m'.Position) :
    IsIdentityAt (M := ofLink m) (N := ofLink m') n p h f r r' ↔
      ∀ (e : m.kind r = m'.kind r') (a b : FactorGen n (m.kind r)) (v : m.Chain n),
        f (m.replaceGen n r a b v) =
          (paritySign (p * (LinkMarking.genParity n (m.kind r) a +
              LinkMarking.genParity n (m.kind r) b)) *
            (h * (LinkMarking.genHeight n (m.kind r) b -
              LinkMarking.genHeight n (m.kind r) a)).negOnePow : ℤ) •
            m'.replaceGen n r' (e ▸ a) (e ▸ b) (f v) := by
  rcases r with c | a | l <;> rcases r' with c' | a' | l' <;> exact Iff.rfl

/-- The marks at the ends of a factor, for links. -/
theorem ends_ofLink (m : LinkMarking X) (r : m.Position) : (ofLink m).ends r = m.ends r := by
  rcases r with c | a | l <;> rfl

/-- The factors of a matching are matched exactly when they have ends and the marks there are
matched, in their order. -/
def MatchesEnds (L : DiscMatching X Y) : Prop :=
  ∀ r r', r' ∈ L.positions r ↔ L.marking.ends r ≠ [] ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')

/-- Every partial bijection of the marks gives such a matching. -/
theorem matchesEnds_ofMarks {m : LinkMarking X} {m' : LinkMarking Y} (τ : m.MarkVar ≃. m'.MarkVar) :
    MatchesEnds (TangleCobordism.ofMarks τ) := fun _ _ =>
  TangleCobordism.mem_matchEnds.trans and_comm

variable {L : DiscMatching X Y}

/-- Reading a matching backwards. -/
theorem matchesEnds_symm (hL : MatchesEnds L) : MatchesEnds L.symm := fun r r' =>
  (PEquiv.mem_iff_mem _).trans ((hL r' r).trans
    ⟨fun h => ⟨fun h₀ => h.1 (List.forall₂_nil_right_iff.1 (h₀ ▸ h.2)),
        .flip (h.2.imp fun _ _ => (PEquiv.mem_iff_mem _).2)⟩,
      fun h => ⟨fun h₀ => h.1 (List.forall₂_nil_right_iff.1 (h₀ ▸ h.2)),
        .flip (h.2.imp fun _ _ => (PEquiv.mem_iff_mem _).1)⟩⟩)

/-- The factors outside, for links. -/
theorem areOutside_ofLink (hL : MatchesEnds L) (r : L.marking.Position) (r' : L.marking'.Position) :
    AreOutside (M := ofLink L.marking) (N := ofLink L.marking') (fun x x' => x' ∈ L.marks x) r r' ↔
      r' ∈ L.positions r := by
  rw [AreOutside, ends_ofLink, ends_ofLink]
  exact (hL r r').symm

/-- Maps that are the identity outside, for links. -/
theorem isOutsideLinear_ofLink {R : L.marking.MarkVar → L.marking'.MarkVar → Prop}
    {Q : L.marking.Position → L.marking'.Position → Prop} (hR : ∀ x x', R x x' ↔ x' ∈ L.marks x)
    (hQ : ∀ r r', Q r r' ↔ r' ∈ L.positions r) {p : ZMod 2} {h : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    IsOutsideLinear (M := ofLink L.marking) (N := ofLink L.marking') R Q n p h f ↔
      L.IsOutsideLinear n p h f :=
  and_congr (forall₂_congr fun x x' => imp_congr_left (hR x x')) (forall₂_congr fun r r' =>
    imp_congr (hQ r r') (isIdentityAt_ofLink r r'))

/-- Link. For links the maps `1 ⊗ F` are those of the library's matchings; the parity of the library
does not count the shifts `⟨1⟩` of the crossings. -/
theorem isInsideMap_ofLink (hL : MatchesEnds L) {p : ZMod 2} {q : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    IsInsideMap (M := ofLink L.marking) (N := ofLink L.marking') (fun x x' => x' ∈ L.marks x)
      n p q f ↔ L.IsInsideMap n (p + X.1.numCrossings + Y.1.numCrossings) 0 q f := by
  have h := fun {p : ZMod 2} {h : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} =>
    isOutsideLinear_ofLink (p := p) (h := h) (f := f) (fun x x' => Iff.rfl) (areOutside_ofLink hL)
  exact (and_congr h (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun K =>
    and_congr h Iff.rfl)))).trans DiscMatching.isInsideMap_zero_iff.symm

/-- Null homotopies that are the identity outside, for links. -/
theorem isNullHomotopic_ofLink {R : L.marking.MarkVar → L.marking'.MarkVar → Prop}
    {Q : L.marking.Position → L.marking'.Position → Prop} (hR : ∀ x x', R x x' ↔ x' ∈ L.marks x)
    (hQ : ∀ r r', Q r r' ↔ r' ∈ L.positions r) {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    IsNullHomotopic (M := ofLink L.marking) (N := ofLink L.marking') R Q n f ↔
      L.IsNullHomotopic n 0 f := by
  have h₁ : ∀ v : L.marking'.Chain n, paritySign 0 • v = v := fun v => by simp [paritySign]
  refine exists₂_congr fun η K => and_congr (isOutsideLinear_ofLink hR hQ) (and_congr Iff.rfl
    (and_congr (forall_congr' fun v => ?_) (and_congr (isOutsideLinear_ofLink hR hQ)
      (and_congr Iff.rfl (forall_congr' fun v => ?_)))))
  · rw [h₁]
    rfl
  · rw [h₁]
    rfl

/-- The elements that a partial bijection matches with something. -/
theorem mem_trans_symm {A B : Type} (f : A ≃. B) (x x' : A) :
    x' ∈ (f.trans f.symm) x ↔ x = x' ∧ ∃ y, y ∈ f x := by
  refine (PEquiv.mem_trans f f.symm x x').trans ⟨?_, ?_⟩
  · rintro ⟨y, hy, hy'⟩
    exact ⟨f.inj hy ((PEquiv.mem_iff_mem f).1 hy'), y, hy⟩
  · rintro ⟨rfl, y, hy⟩
    exact ⟨y, hy, (PEquiv.mem_iff_mem f).2 hy⟩

/-- Link. For links the isomorphisms `1 ⊗ F` are those of the library's matchings. -/
theorem isInsideIso_ofLink (hL : MatchesEnds L) {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    IsInsideIso (M := ofLink L.marking) (N := ofLink L.marking') (fun x x' => x' ∈ L.marks x) n f ↔
      L.IsLocalEquivalence n (X.1.numCrossings + Y.1.numCrossings) f := by
  have h₁ : (flip fun (x : L.marking.MarkVar) (x' : L.marking'.MarkVar) => x' ∈ L.marks x) =
      fun x' x => x ∈ L.symm.marks x' := by
    funext x' x
    exact propext (PEquiv.mem_iff_mem _).symm
  refine and_congr ((isInsideMap_ofLink hL).trans (by rw [zero_add]))
    (exists_congr fun g => and_congr ?_ (and_congr ?_ ?_))
  · rw [h₁]
    exact (isInsideMap_ofLink (L := L.symm) (matchesEnds_symm hL)).trans
      (by rw [zero_add, add_comm (Y.1.numCrossings : ZMod 2)])
  · exact isNullHomotopic_ofLink (L := L.source) (fun x x' => (mem_trans_symm L.marks x x').symm)
      fun r r' => (and_congr_right fun _ => exists_congr fun s => areOutside_ofLink hL r s).trans
        (mem_trans_symm L.positions r r').symm
  · exact isNullHomotopic_ofLink (L := L.symm.source) (fun x x' => (and_congr_right fun _ =>
        exists_congr fun y => (PEquiv.mem_iff_mem _).symm).trans
          (mem_trans_symm L.marks.symm x x').symm)
      fun r r' => (and_congr_right fun _ => exists_congr fun s => (areOutside_ofLink hL s r).trans
        (PEquiv.mem_iff_mem _).symm).trans (mem_trans_symm L.positions.symm r r').symm

/-- Link. With nothing outside, the null homotopic maps of a link diagram to itself are those of the
library. -/
theorem isNullHomotopic_ofLink_iff {m : LinkMarking X} {f : m.Chain n →ₗ[ℚ] m.Chain n} :
    IsNullHomotopic (M := ofLink m) (N := ofLink m) (fun _ _ => False) (fun _ _ => False) n f ↔
      m.IsNullHomotopic n f := by
  have h : ∀ {A : Type} (x x' : A), False ↔ x' ∈ (⊥ : A ≃. A) x := fun x x' =>
    (iff_false_intro fun h => nomatch (show (none : Option _) = some x' from h)).symm
  exact (isNullHomotopic_ofLink (L := ⟨m, m, ⊥, ⊥⟩) h h).trans
    (DiscMatching.isNullHomotopic_iff_of_allInside (fun _ => rfl) fun _ => rfl)

end Link

section Basis

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {n : ℕ}

/-- Property. The basis element of a choice has the sums of the parities, of the cohomological
degrees and of the internal degrees of the chosen elements. -/
theorem degrees_indexEquiv (M : MarkedCode ε) (γ : M.Index n) :
    ((M.tensorProduct n).2.X (M.indexEquiv n γ).1).parity (M.indexEquiv n γ).2 =
        ∑ r, LinkMarking.genParity n (M.kind r) (γ r) ∧
      (M.indexEquiv n γ).1 = ∑ r, LinkMarking.genHeight n (M.kind r) (γ r) ∧
      ((M.tensorProduct n).2.X (M.indexEquiv n γ).1).deg (M.indexEquiv n γ).2 =
        ∑ r, LinkMarking.genDeg n (M.kind r) (γ r) :=
  TangleCobordism.degrees_indexEquiv M n γ

/-- A base is even in every factor before the circles without marks. -/
theorem genParity_base {M : MarkedCode ε} {γ : M.Index n} (hγ : M.IsBase n γ) {r s : M.Position}
    (hr : ∀ l, r ≠ .inr (.inr l)) (hs : M.positionEquiv s < M.positionEquiv r) :
    LinkMarking.genParity n (M.kind s) (γ s) = 0 := by
  rcases s with c | i | l
  · rw [show γ (.inl c) = (false, Sum.inl 0) from hγ.1 c]
    rfl
  · rw [show γ (.inr (.inl i)) = (0 : Fin 2) from hγ.2 i]
    rfl
  · refine absurd hs (not_lt_of_ge ?_)
    rcases r with c | i | l'
    · simp only [MarkedCode.positionEquiv, Fin.le_def]
      simp
      omega
    · simp [MarkedCode.positionEquiv, Fin.le_def]
      omega
    · exact absurd rfl (hr l')

/-- The coefficient at a base of the differential of a choice that differs from it in one
factor. -/
theorem factorDifferential_base {M : MarkedCode ε} {γ : M.Index n} (hγ : M.IsBase n γ)
    {r : M.Position} (hr : ∀ l, r ≠ .inr (.inr l)) {g : FactorGen n (M.kind r)} (hg : g ≠ γ r) :
    M.factorDifferential n (Finsupp.single (Function.update γ r g) 1) γ =
      TangleCobordism.ClosureDatum.factorMatrices n M r (γ r) g := by
  rw [TangleCobordism.factorDifferential_single, Finsupp.finsetSum_apply,
    Finset.sum_eq_single r]
  · rw [Finset.sum_eq_zero fun s _ => ?_]
    · rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single (γ r)]
      · rw [Function.update_idem, Function.update_eq_self, Finsupp.single_eq_same,
          Function.update_self]
        exact one_smul ℤ _
      · intro h _ hh
        refine Finsupp.single_eq_of_ne fun e => hh ?_
        have := congrFun e r
        rwa [Function.update_self, eq_comm] at this
      · exact fun h => absurd (Finset.mem_univ _) h
    · split_ifs with hs
      · rw [Function.update_of_ne fun e => (e ▸ hs).false]
        exact genParity_base hγ hr hs
      · rfl
  · intro s _ hs
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => ?_)
    refine Finsupp.single_eq_of_ne fun e => hg ?_
    have := congrFun e r
    rwa [Function.update_of_ne hs.symm, Function.update_self, eq_comm] at this
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Property. Every arc stands at its own place: the differential takes its odd generator to the
difference of the variables at the ends of this arc. -/
theorem factorDifferential_arc (M : MarkedCode ε) {γ : M.Index n} (hγ : M.IsBase n γ)
    (j : Fin M.arcs.length) :
    M.factorDifferential n (Finsupp.single (Function.update γ (.inr (.inl j)) (1 : Fin 2)) 1) γ =
      MvPolynomial.X (M.arcs.get j).2 - MvPolynomial.X (M.arcs.get j).1 := by
  have hj : γ (.inr (.inl j)) = (0 : Fin 2) := hγ.2 j
  rw [factorDifferential_base hγ (fun l h => by simp at h) (hj ▸ (by decide : (1 : Fin 2) ≠ 0)), hj]
  rfl

/-- Property. Every crossing stands at its own place: with the marks `x₁, x₂` on the outgoing and
`x₃, x₄` on the incoming strands the differential takes the two odd elements of the oriented
resolution to `x₁ - x₄` and `x₂ - x₃`. -/
theorem factorDifferential_crossing (M : MarkedCode ε) {γ : M.Index n} (hγ : M.IsBase n γ)
    (c : M.code.Crossing) :
    let x := complex.crossingMarks _ M.orientation M.marking c
    let d (i : Fin 2) := M.factorDifferential n
      (Finsupp.single (Function.update γ (.inl c) (false, Sum.inr i)) 1) γ
    d 0 = MvPolynomial.X x.1 - MvPolynomial.X x.2.2.2 ∧
      d 1 = MvPolynomial.X x.2.1 - MvPolynomial.X x.2.2.1 := by
  have hc : γ (.inl c) = (false, Sum.inl 0) := hγ.1 c
  have h (i : Fin 2) : ((false, Sum.inr i) : Bool × (Fin 2 ⊕ Fin 2)) ≠ γ (.inl c) := by
    rw [hc]
    simp
  refine ⟨?_, ?_⟩ <;>
  · refine (factorDifferential_base hγ (fun l h => by simp at h) (h _)).trans ?_
    rw [hc]
    rfl

/-- The choice `g` on a strand without marks between its ends. -/
def strandGen (n : ℕ) (g : Fin 2) : (strandCode 0 0).Index n
  | .inl c => c.elim0
  | .inr (.inl _) => g
  | .inr (.inr l) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) l)

/-- Value. On a strand the choice `0` is the element `1`, even of degree `0`, and the choice `1` is
the odd generator, of internal degree `1 - n`. -/
theorem indexEquiv_strand (n : ℕ) (g : Fin 2) :
    let M := strandCode 0 0
    let x := M.indexEquiv n (strandGen n g)
    x.1 = 0 ∧ ((M.tensorProduct n).2.X x.1).parity x.2 = (g : ℕ) ∧
      ((M.tensorProduct n).2.X x.1).deg x.2 = (g : ℕ) * (1 - n : ℤ) := by
  refine ⟨rfl, ?_, ?_⟩
  · fin_cases g <;> rfl
  · fin_cases g
    · exact Eq.trans (b := 0) rfl (by simp)
    · exact Eq.trans (b := (n : ℤ) + 1 - 2 * n) rfl (by simp; ring)

/-- A circle without marks. -/
abbrev circleCode : MarkedCode (isEmptyElim : Fin 0 ⊕ Fin 0 → Bool) where
  code := TangleB.PD.Example.circles 1
  orientation :=
    { out := fun _ => true
      out_edge := by rintro (x | x | x); exacts [x.1.elim0, x.elim0, x.elim0]
      out_opp := fun x => x.1.elim0
      loopDir := fun _ => true }
  marking := Marking.minimal _
  out_eq p := isEmptyElim p

/-- The choice `k` on the circle. -/
def circleGen (n : ℕ) (k : Fin n) : circleCode.Index n
  | .inl c => c.elim0
  | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
  | .inr (.inr _) => k

/-- Value. On a circle without marks the choice `k` is the power `Xᵏ` in `A⟨1⟩`, odd of internal
degree `2k + 1 - n`. -/
theorem indexEquiv_circle (n : ℕ) (k : Fin n) :
    let x := circleCode.indexEquiv n (circleGen n k)
    x.1 = 0 ∧ ((circleCode.tensorProduct n).2.X x.1).parity x.2 = 1 ∧
      ((circleCode.tensorProduct n).2.X x.1).deg x.2 = 2 * (k : ℕ) + 1 - n :=
  ⟨rfl, rfl, rfl⟩

/-- A crossing of two upward strands, the strand from the lower left in front if `ov` is true. -/
abbrev crossingCode (ov : Bool) : MarkedCode (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool) where
  code := TangleB.PD.Example.crossing ov
  orientation := TangleB.PD.Example.crossingOrient ov true
  marking := Marking.minimal _
  out_eq := by revert ov; decide

/-- The choice `g` at the crossing. -/
def crossingGen (n : ℕ) : ∀ ov, Bool × (Fin 2 ⊕ Fin 2) → (crossingCode ov).Index n
  | true, g => fun r => match r with
    | .inl _ => g
    | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
    | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)
  | false, g => fun r => match r with
    | .inl _ => g
    | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
    | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- Value. The oriented resolution of a crossing is in degree `0`, the wide edge in degree `-1` or
`1`. -/
theorem indexEquiv_crossing (n : ℕ) (i : Fin 2 ⊕ Fin 2) :
    (∀ ov, ((crossingCode ov).indexEquiv n (crossingGen n ov (false, i))).1 = 0) ∧
      ((crossingCode true).indexEquiv n (crossingGen n true (true, i))).1 = -1 ∧
      ((crossingCode false).indexEquiv n (crossingGen n false (true, i))).1 = 1 :=
  ⟨fun s => by cases s <;> rfl, rfl, rfl⟩

/-- Two upward strands that cross twice, the left strand in front. -/
abbrev bigonCode : MarkedCode (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool) where
  code := TangleB.PD.Example.bigon
  orientation := TangleB.PD.Example.bigonUp
  marking := Marking.minimal _
  out_eq := by decide

/-- The choices `g` at the two crossings. -/
def bigonGen (n : ℕ) (g : Fin 2 → Bool × (Fin 2 ⊕ Fin 2)) : bigonCode.Index n
  | .inl c => g c
  | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
  | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- Value. Of the two crossings, which have opposite signs, the first has its wide edge in degree
`-1` and the second in degree `1`. -/
theorem indexEquiv_bigon (n : ℕ) (s t : Bool) (i j : Fin 2 ⊕ Fin 2) :
    (bigonCode.indexEquiv n (bigonGen n ![(s, i), (t, j)])).1 =
      (if t then 1 else 0) - if s then 1 else 0 := by
  cases s <;> cases t <;> rfl

end Basis

section Degrees

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- Property. A mark has internal degree `2`. -/
theorem hasTridegree_mark_smul {M : MarkedCode ε} (x : M.Mark) {p : ZMod 2} {i j : ℤ}
    {v : M.Chain n} (h : M.HasTridegree n p i j v) :
    M.HasTridegree n p i (j + 2) ((MvPolynomial.X x : MvPolynomial M.Mark ℚ) • v) := by
  classical
  intro γ u hu
  rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul, Finset.mem_map] at hu
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨h1, h2, h3⟩ := h γ u hu
  refine ⟨h1, h2, ?_⟩
  rw [addLeftEmbedding_apply, map_add, Finsupp.degree_single]
  push_cast
  linarith

end Degrees

section Identity

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {M : MarkedCode ε}

/-- A mark is the next one after at most one crossing. -/
theorem nearMark_injOn (M : MarkedCode ε) {x y : M.code.Crossing × ZMod 4}
    (hx : M.orientation.out (.inl x) = true) (hy : M.orientation.out (.inl y) = true)
    (h : M.marking.nearMark M.orientation (.inl x) = M.marking.nearMark M.orientation (.inl y)) :
    x = y := by
  have key : ∀ {x} (hx : M.orientation.out (.inl x) = true),
      (∃ r, M.marking.nearMark M.orientation (.inl x) =
          M.marking.arcMark M.orientation ⟨.inl x, hx⟩ r) ∨
        ∃ p, M.code.edge (.inl x) = .inr p ∧
          M.marking.nearMark M.orientation (.inl x) = M.marking.boundaryMark M.orientation p := by
    intro x hx
    refine ((TangleCobordism.mem_arcMarks_iff _ _ _ _).1 ?_).resolve_left
      fun ⟨p, hp, _⟩ => nomatch hp
    rw [M.marking.nearMark_start M.orientation ⟨.inl x, hx⟩]
    exact List.head_mem _
  rcases key hx with ⟨r, e⟩ | ⟨p, hp, e⟩ <;> rcases key hy with ⟨r', e'⟩ | ⟨p', hp', e'⟩
  · have h' := (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (e.symm.trans (h.trans e'))))).1
    exact Sum.inl.inj (congrArg Subtype.val h')
  · exact absurd (e'.symm.trans (h.symm.trans e)) Sum.inl_ne_inr
  · exact absurd (e.symm.trans (h.trans e')) Sum.inl_ne_inr
  · have h' : p = p' := Sum.inl.inj (e.symm.trans (h.trans e'))
    have h'' := congrArg M.code.edge (hp.trans ((congrArg Sum.inr h').trans hp'.symm))
    rw [M.code.edge_edge, M.code.edge_edge] at h''
    exact Sum.inl.inj h''

/-- The marks at its ends determine a crossing or an arc. -/
theorem eq_of_ends_eq {r r' : M.Position} (hr : M.ends r ≠ []) (h : M.ends r = M.ends r') :
    r = r' := by
  rcases r with c | j | k <;> rcases r' with c' | j' | k'
  · have h₁ := nearMark_injOn M (TangleCobordism.out_outIndex_add_one M.orientation c)
      (TangleCobordism.out_outIndex_add_one M.orientation c') (List.head_eq_of_cons_eq h)
    exact congrArg Sum.inl (congrArg Prod.fst h₁)
  · exact absurd (show 4 = 2 from congrArg List.length h) (by decide)
  · exact absurd h hr
  · exact absurd (show 2 = 4 from congrArg List.length h) (by decide)
  · have h₁ : (M.arcs.get j).1 = (M.arcs.get j').1 := List.head_eq_of_cons_eq h
    have h₂ := List.nodup_iff_injective_get.1
      (TangleCobordism.nodup_map_fst_arcs M.marking M.orientation)
    have h₃ : Fin.cast (List.length_map (as := M.arcs) Prod.fst).symm j =
        Fin.cast (List.length_map (as := M.arcs) Prod.fst).symm j' := h₂ (by simpa using h₁)
    exact congrArg (fun j => Sum.inr (Sum.inl j)) (by simpa using h₃)
  · exact absurd h hr
  all_goals exact absurd rfl hr

/-- Example. Where nothing changes, the identity is an isomorphism of the form `1 ⊗ F`. -/
theorem isInsideIso_id : IsInsideIso (M := M) (N := M) Eq n LinearMap.id := by
  have h₀ : ∀ r s, AreOutside (M := M) (N := M) Eq r s → r = s := fun r s h =>
    eq_of_ends_eq h.1 (List.forall₂_eq_eq_eq ▸ h.2)
  have hf : (flip Eq : M.Mark → M.Mark → Prop) = Eq := by
    funext x y
    exact propext eq_comm
  have hp : (0 : ZMod 2) + M.code.numCrossings + M.code.numCrossings = 0 := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h₁ : IsInsideMap (M := M) (N := M) Eq n 0 0 LinearMap.id := by
    rw [IsInsideMap, hp]
    refine ⟨⟨?_, fun r s h e g g' v => ?_⟩, fun e i j v h => ?_, fun v => ?_, 0,
      ⟨fun x y _ v => ?_, fun r s _ e g g' v => ?_⟩, fun e i j v _ γ u h => ?_, fun v => ?_⟩
    · rintro x _ rfl v
      rfl
    · obtain rfl := h₀ r s h
      simp [paritySign]
    · simpa using h
    · simp [paritySign]
    · simp
    · simp
    · simp at h
    · simp
  have h₂ : ∀ R Q, IsNullHomotopic (M := M) (N := M) R Q n
      (LinearMap.id ∘ₗ LinearMap.id - LinearMap.id) := fun R Q => by
    refine ⟨0, 0, ⟨fun x y _ v => ?_, fun r s _ e g g' v => ?_⟩, fun e i j v _ γ u h => ?_,
      fun v => ?_, ⟨fun x y _ v => ?_, fun r s _ e g g' v => ?_⟩, fun e i j v _ γ u h => ?_,
      fun v => ?_⟩
    all_goals simp_all
  exact ⟨h₁, LinearMap.id, hf.symm ▸ h₁, h₂ _ _, h₂ _ _⟩

end Identity

section Inside

/-- The differential of a circle with two arcs does not keep the generators of one arc. -/
theorem exists_factorDifferential_replaceGen_ne (n : ℕ) : ∃ v,
    KinkMove.circleMarks.factorDifferential n (KinkMove.circleMarks.replaceGen n
        (.inr (.inl (KinkMove.circleArc 0))) (1 : Fin 2) (1 : Fin 2) v) ≠
      KinkMove.circleMarks.replaceGen n (.inr (.inl (KinkMove.circleArc 0))) (1 : Fin 2) (1 : Fin 2)
        (KinkMove.circleMarks.factorDifferential n v) := by
  refine ⟨KinkMove.ofCircleCoord n fun _ _ => 1, fun h => ?_⟩
  have c := KinkMove.circleCoord_replaceGen n 1 1
  have h₁ := congrFun (congrArg (KinkMove.circleCoord n 0) h) 0
  rw [KinkMove.circleCoord_factorDifferential, Fin.sum_univ_two, c, c, c, if_neg zero_ne_one,
    if_pos rfl, if_neg zero_ne_one, KinkMove.circleCoord_ofCircleCoord] at h₁
  simp only [KinkMove.outerEntry, KinkMove.innerDifferential, Curl.LoopData.dArc] at h₁
  simp [sub_eq_zero] at h₁

set_option smartUnfolding false

/-- The arc outside a first Reidemeister move is the one whose ends are matched. -/
theorem matchesEnds_kink : MatchesEnds KinkMove.matching := fun r r' => by
  have hm : ∀ i j, KinkMove.outerMark j ∈ KinkMove.marks (KinkMove.circleMark i) ↔ i = j := by
    intro i j
    refine (Option.some_inj (a := KinkMove.outerMark (KinkMove.circleMarkNumber
      (KinkMove.circleMark i))) (b := KinkMove.outerMark j)).trans ?_
    rw [KinkMove.circleMarkNumber_eq]
    exact ⟨fun h => Option.some_injective _ ((KinkMove.outerMarkNumber_eq.1 i).symm.trans
      ((congrArg KinkMove.outerMarkNumber h).trans (KinkMove.outerMarkNumber_eq.1 j))),
      fun h => h ▸ rfl⟩
  obtain ⟨i, rfl⟩ := KinkMove.circle_position r
  rcases KinkMove.kink_position r' with rfl | rfl
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · exact absurd ((PEquiv.mem_single_iff _ _ _ _).1 h).2 Sum.inl_ne_inr
    · exact absurd h.2.length_eq (by decide : 2 ≠ 4)
  · refine (PEquiv.mem_single_iff _ _ _ _).trans ?_
    fin_cases i
    · exact iff_of_true ⟨rfl, rfl⟩ ⟨List.cons_ne_nil _ _,
        .cons ((hm 0 0).2 rfl) (.cons ((hm 1 1).2 rfl) .nil)⟩
    · refine iff_of_false (fun h => ?_) fun h => ?_
      · exact absurd (Fin.cast_injective _ (Sum.inl_injective (Sum.inr_injective h.1))) (by decide)
      · exact absurd ((hm 1 0).1 (List.forall₂_cons.1 h.2).1) (by decide)

/-- Example. The isomorphism of the first Reidemeister move that makes a kink in a circle, the
inclusion of an arc in the crossing, has the form `1 ⊗ F` with the other arc of the circle
outside. -/
theorem isInsideIso_moveMap (n : ℕ) : IsInsideIso (M := ofLink KinkMove.circleMarks)
    (N := ofLink KinkMove.kinkMarks) (fun x x' => x' ∈ KinkMove.marks x) n (KinkMove.moveMap n) :=
  (isInsideIso_ofLink matchesEnds_kink).2 (KinkMove.isLocalEquivalence_moveMap n)

/-- Property. Every map assigned to this move is, up to a null homotopic map, a nonzero rational
multiple of this isomorphism. -/
theorem exists_smul_of_isAssignedMap {n : ℕ} (hn : 0 < n)
    {g : KinkMove.circleMarks.Chain n →ₗ[ℚ] KinkMove.kinkMarks.Chain n}
    (hg : IsAssignedMap (M := ofLink KinkMove.circleMarks) (N := ofLink KinkMove.kinkMarks)
      (fun x x' => x' ∈ KinkMove.marks x) n (some .reidemeister) g) :
    ∃ c : ℚ, c ≠ 0 ∧ KinkMove.matching.IsNullHomotopic n 1 (g - c • KinkMove.moveMap n) :=
  (KinkMove.exists_smul_moveMap hn ((isInsideIso_ofLink matchesEnds_kink).1 hg)).2

/-- A map of the form `1 ⊗ F` keeps the generators of an arc outside. -/
theorem map_replaceGen {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m : LinkMarking X}
    {p : ZMod 2} {q : ℤ} {f : m.Chain n →ₗ[ℚ] m.Chain n}
    (hf : IsInsideMap (M := ofLink m) (N := ofLink m) Eq n p q f) (j : Fin m.linkArcs.length)
    (v : m.Chain n) : f (m.replaceGen n (.inr (.inl j)) (1 : Fin 2) (1 : Fin 2) v) =
      m.replaceGen n (.inr (.inl j)) (1 : Fin 2) (1 : Fin 2) (f v) := by
  refine ((isIdentityAt_ofLink _ _).1 (hf.1.2 (.inr (.inl j)) (.inr (.inl j))
    ⟨List.cons_ne_nil _ _, List.forall₂_refl _⟩) rfl (1 : Fin 2) (1 : Fin 2) v).trans ?_
  rw [CharTwo.add_self_eq_zero, mul_zero, sub_self, mul_zero, Int.negOnePow_zero]
  exact one_smul ℤ _

/-- Non-example. The differential of the factorizations is linear over all marks and commutes with
both differentials, but it is not the identity on the arcs of a circle: with all arcs outside it has
not the form `1 ⊗ F`. -/
theorem not_isInsideMap_factorDifferential (n : ℕ) :
    ¬ IsInsideMap (M := ofLink KinkMove.circleMarks) (N := ofLink KinkMove.circleMarks) Eq n 1
      (n + 1) ((KinkMove.circleMarks.factorDifferential n).restrictScalars ℚ) := fun h =>
  (exists_factorDifferential_replaceGen_ne n).elim fun v hv => hv (map_replaceGen h _ v)

end Inside

section Boundaries

open TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {M N : MarkedCode ε}

/-- Integral multiples keep the degrees. -/
theorem hasTridegree_zsmul (z : ℤ) {p : ZMod 2} {i j : ℤ} {v : N.Chain n}
    (hv : N.HasTridegree n p i j v) : N.HasTridegree n p i j (z • v) := fun γ u hu =>
  hv γ u (MvPolynomial.support_smul (show u ∈ (z • v γ).support from hu))

/-- Differences keep the degrees. -/
theorem hasTridegree_sub {p : ZMod 2} {i j : ℤ} {v w : N.Chain n} (hv : N.HasTridegree n p i j v)
    (hw : N.HasTridegree n p i j w) : N.HasTridegree n p i j (v - w) := fun γ u hu => by
  classical
  exact (Finset.mem_union.1 (MvPolynomial.support_sub _ (v γ) (w γ) hu)).elim (hv γ u) (hw γ u)

/-- Property. With nothing outside, a map that is null homotopic in every term is a morphism: it
commutes with the differential of the complex up to homotopy. -/
theorem isInsideMap_boundary {R : M.Mark → N.Mark → Prop} (hR : ∀ r s, ¬ AreOutside R r s)
    (hb : ∀ i, R (M.marking.boundaryMark M.orientation i) (N.marking.boundaryMark N.orientation i))
    {p e : ZMod 2} (he : e = p + M.code.numCrossings + N.code.numCrossings) {q : ℤ}
    {H : M.Chain n →ₗ[ℚ] N.Chain n} (hl : IsLinearOver R n H)
    (hh : IsHomogeneous n (e + 1) 0 (q - (n + 1)) H) :
    IsInsideMap R n p q ((N.factorDifferential n).restrictScalars ℚ ∘ₗ H +
      paritySign e • H ∘ₗ (M.factorDifferential n).restrictScalars ℚ) := by
  rw [IsInsideMap, ← he]
  have hd v : N.factorDifferential n (N.factorDifferential n (H v)) =
      H (M.factorDifferential n (M.factorDifferential n v)) := by
    rw [factorDifferential_factorDifferential, factorDifferential_factorDifferential]
    exact (map_rename_smul (fun i v => hl _ _ (hb i) v) _ v).symm
  have two (x : ZMod 2) : x + 1 + 1 = x := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨⟨fun x y h v => ?_, fun r s h => absurd h (hR r s)⟩, fun e i j v hv => ?_, fun v => ?_,
    (N.edgeDifferential n).restrictScalars ℚ ∘ₗ H - H ∘ₗ (M.edgeDifferential n).restrictScalars ℚ,
    ⟨fun x y h v => ?_, fun r s h => absurd h (hR r s)⟩, fun e i j v hv => ?_, fun v => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, hl x y h, map_smul, smul_add]
    rw [smul_comm]
  · refine HasTridegree.add ?_ (hasTridegree_zsmul _ ?_)
    · convert hasTridegree_factorDifferential (hh _ _ _ _ hv) using 1
      · rw [← add_assoc, two]
      · ring
      · rfl
    · convert hh _ _ _ _ (hasTridegree_factorDifferential hv) using 1
      · rw [add_right_comm, ← add_assoc, two]
      · ring
      · rfl
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, map_add, map_zsmul, hd, smul_add, smul_smul, paritySign_mul_self,
      one_smul]
    rw [add_comm]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      hl x y h, map_smul, smul_sub]
  · refine hasTridegree_sub ?_ ?_
    · convert hasTridegree_edgeDifferential (hh _ _ _ _ hv) using 1
      · ring
      · rfl
    · convert hh _ _ _ _ (hasTridegree_edgeDifferential hv) using 1
      · ring
      · rfl
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply, map_add, map_sub, smul_sub, map_zsmul,
      edgeDifferential_factorDifferential]
    exact add_sub_add_comm (α := N.Chain n) _ _ _ _

end Boundaries

section Morse

open KhovanovRozansky.Test

set_option smartUnfolding false

variable {n : ℕ}

/-- Nothing is matched. -/
theorem mem_bot {A B : Type} : (fun (x : A) (y : B) => y ∈ (⊥ : A ≃. B) x) = fun _ _ => False := by
  funext x y
  exact propext (iff_false_intro fun h => nomatch (show (none : Option B) = some y from h))

/-- Value. The odd generators of two arcs anticommute: written before that of an earlier arc, the
odd generator of a later one gets a sign. -/
theorem replaceGen_replaceGen :
    let a := fun i : Fin 4 => (ofLink fourMarks).replaceGen n (srcPos i) (0 : Fin 2) (1 : Fin 2)
    let v : (ofLink fourMarks).Chain n := Finsupp.single (srcGen n 0) 1
    let w : (ofLink fourMarks).Chain n := Finsupp.single (srcGen n ![1, 1, 0, 0]) 1
    a 0 (a 1 v) = w ∧ a 1 (a 0 v) = -w := by
  have h := fun e i => replaceGen_srcPos n e i 0 1 1
  have h₀ : ∀ i, (ofLink fourMarks).replaceGen n (srcPos i) (0 : Fin 2) (1 : Fin 2)
      (Finsupp.single (srcGen n 0) 1) =
        Finsupp.single (srcGen n (Function.update (0 : Fin 4 → Fin 2) i 1)) 1 := fun i => by
    refine (h 0 i).trans ?_
    simp [before, paritySign]
  refine ⟨(congrArg _ (h₀ 1)).trans ((h _ 0).trans ?_),
    (congrArg _ (h₀ 0)).trans ((h _ 1).trans ?_)⟩
  · rw [if_pos (by decide), show paritySign ((((0 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ)) *
      before (Function.update (0 : Fin 4 → Fin 2) 1 1) 0) = 1 from by decide, one_smul]
    congr 2
    decide
  · rw [if_pos (by decide), show paritySign ((((0 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ)) *
      before (Function.update (0 : Fin 4 → Fin 2) 0 1) 1) = -1 from by decide, neg_smul, one_smul]
    congr 3
    decide

/-- Non-example. The zero map of the empty diagram is no isomorphism. -/
theorem not_isInsideIso_zero (R : emptyMarking.MarkVar → emptyMarking.MarkVar → Prop) :
    ¬ IsInsideIso (M := ofLink emptyMarking) (N := ofLink emptyMarking) R n 0 := by
  rintro ⟨-, g, -, ⟨η, K, -, -, -, -, -, h⟩, -⟩
  have h₁ : g 0 - Finsupp.single (noGen n) (1 : MvPolynomial emptyMarking.MarkVar ℚ) =
      emptyMarking.edgeDifferential n (η (Finsupp.single (noGen n) 1)) +
        η (emptyMarking.edgeDifferential n (Finsupp.single (noGen n) 1)) +
          (emptyMarking.factorDifferential n (K (Finsupp.single (noGen n) 1)) +
            K (emptyMarking.factorDifferential n (Finsupp.single (noGen n) 1))) :=
    h (Finsupp.single (noGen n) 1)
  rw [(differentials_empty n _).1, (differentials_empty n _).2, (differentials_empty n _).1,
    (differentials_empty n _).2, map_zero, map_zero, map_zero, add_zero, add_zero, zero_sub,
    neg_eq_zero] at h₁
  exact one_ne_zero (Finsupp.single_eq_zero.1 h₁)

/-- Non-example. The zero map of the empty diagram is not assigned to an isotopy of the plane or a
Reidemeister move. -/
theorem not_isAssignedMap_zero (R : emptyMarking.MarkVar → emptyMarking.MarkVar → Prop)
    {k : Knot.MoveKind} (hk : k = .isotopy ∨ k = .reidemeister) :
    ¬ IsAssignedMap (M := ofLink emptyMarking) (N := ofLink emptyMarking) R n (some k) 0 := by
  rcases hk with rfl | rfl <;> exact not_isInsideIso_zero R

/-- Property. On a kink with all of it inside the disc, the map `dη + ηd` for a homotopy `η` of
cohomological degree `-1` is null homotopic. -/
theorem isNullHomotopic_kink : IsNullHomotopic (M := ofLink km) (N := ofLink km)
    (fun _ _ => False) (fun _ _ => False) 2 kinkNull :=
  isNullHomotopic_ofLink_iff.2 isNullHomotopic_kinkNull

/-- Example and value. At the birth of a circle from the empty diagram the assigned maps are `ι` and
`-ι`. -/
theorem isAssignedMap_birth_iff (f : emptyMarking.Chain n →ₗ[ℚ] oneMark.Chain n) :
    IsAssignedMap (M := ofLink emptyMarking) (N := ofLink oneMark) (fun _ _ => False) n
      (some .birth) f ↔ ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ f = c • unitMap n := by
  constructor
  · rintro ⟨-, j, x, c, -, -, hc, h⟩
    refine ⟨c, hc, LinearMap.ext fun v => ?_⟩
    have hj : j = theArc := Sum.inl_injective (Sum.inr_injective (position_eq (.inr (.inl j))))
    have h' := (h _ _ (isBase_noGen n) (isBase_arcGen_zero n)).trans
      (congrArg (c • ·) ((congrArg (fun j => oneMark.arcUp n j _) hj).trans (arcUp_single n 1)))
    rw [chain_empty_eq n v, map_smul, map_smul, LinearMap.smul_apply, unitMap_single]
    exact congrArg _ h'
  · rintro ⟨c, hc, rfl⟩
    refine ⟨?_, theArc, theMark, c, fun _ => not_false, Prod.ext (mark_eq _) (mark_eq _), hc,
      fun γ γ' _ hγ' => ?_⟩
    · rw [← mem_bot]
      exact (isInsideMap_ofLink (L := birthMatching) fun r => (isEmpty_position.false r).elim).2
        (isInsideMap_unitMap n c)
    · rw [eq_noGen n γ, eq_zero_of_isBase n hγ', LinearMap.smul_apply, unitMap_single]
      exact congrArg (c • ·) (arcUp_single n 1).symm

/-- Example and value. At the death of a circle the assigned maps take `xⁿ⁻¹` times the odd
generator to `±1 / (n + 1)` and all other products of powers of `x` and the odd generator to
zero. -/
theorem isAssignedMap_death_iff (hn : 0 < n) (f : oneMark.Chain n →ₗ[ℚ] emptyMarking.Chain n) :
    IsAssignedMap (M := ofLink oneMark) (N := ofLink emptyMarking) (fun _ _ => False) n
      (some .death) f ↔ ∃ ζ : ℚ, (ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) ∧
        f = ζ • traceMap n := by
  constructor
  · rintro ⟨-, j, x, ζ, -, -, hζ, h⟩
    have hj : j = theArc := Sum.inl_injective (Sum.inr_injective (position_eq (.inr (.inl j))))
    obtain rfl : x = theMark := mark_eq x
    refine ⟨ζ, hζ, hom_ext_oneMark n fun b k => ?_⟩
    obtain ⟨hk₀, hk₁⟩ := h _ _ (isBase_arcGen_zero n) (isBase_noGen n) k
    have hk₁' : f (Finsupp.single (arcGen n 1) (MvPolynomial.X theMark ^ k)) =
        if k + 1 = n then ζ • Finsupp.single (noGen n) 1 else 0 :=
      (congrArg f ((congrArg (fun j => oneMark.arcUp n j _) hj).trans
        (arcUp_single n _)).symm).trans hk₁
    rw [LinearMap.smul_apply, traceMap_single n b k hn]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simpa using hk₀
    · rw [hk₁']
      split_ifs <;> simp_all
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨?_, theArc, theMark, ζ, fun _ => not_false, Prod.ext (mark_eq _) (mark_eq _), hζ,
      fun γ γ' hγ _ k => ?_⟩
    · rw [← mem_bot]
      exact (isInsideMap_ofLink (L := deathMatching) fun r r' => (isEmpty_position.false r').elim).2
        (isInsideMap_traceMap n hn ζ)
    · obtain rfl := eq_zero_of_isBase n hγ
      obtain rfl := eq_noGen n γ'
      refine ⟨?_, ?_⟩
      · rw [LinearMap.smul_apply, traceMap_single n 0 k hn]; simp
      · refine (congrArg (ζ • traceMap n) (arcUp_single n _)).trans ?_
        rw [LinearMap.smul_apply, traceMap_single n 1 k hn]
        split_ifs with h₁ h₂ <;> simp_all

/-- The factors of the saddle of a circle are matched when their end marks are. -/
theorem matchesEnds_saddle : MatchesEnds saddleMatching := by
  intro r r'
  obtain ⟨i, rfl⟩ := srcPos_surjective r
  obtain ⟨j, rfl⟩ := tgtPos_surjective r'
  have h₁ : tgtPos j ∈ saddlePositions (srcPos i) ↔ i = j ∧ (i = 0 ∨ i = 2) := by
    rw [mem_saddlePositions]
    split_ifs with h
    · exact ⟨fun e => ⟨tgtPos_bijective.1 (Option.some.inj e), h⟩, fun e => by rw [e.1]; rfl⟩
    · exact ⟨fun e => (nomatch e), fun e => absurd e.2 h⟩
  have h₂ : List.Forall₂ (fun x x' => x' ∈ saddleMarks.toPEquiv x) [src i, src (i + 1)]
      [tgt j, tgt (![1, 0, 3, 2] j)] ↔ i = j ∧ i + 1 = ![1, 0, 3, 2] j := by
    have h : ∀ i j : Fin 4, tgt j ∈ saddleMarks.toPEquiv (src i) ↔ i = j := fun i j =>
      ⟨fun e => tgt_injective (Option.some.inj e), fun e => by rw [e]; rfl⟩
    simp only [List.forall₂_cons, h, List.Forall₂.nil, and_true]
  have h₃ : ∀ i j : Fin 4, (i = j ∧ (i = 0 ∨ i = 2)) ↔ i = j ∧ i + 1 = ![1, 0, 3, 2] j := by decide
  refine h₁.trans ((h₃ i j).trans (h₂.symm.trans ((iff_of_eq ?_).trans
    (and_iff_right (List.cons_ne_nil _ _)).symm)))
  have e₁ : fourMarks.ends (srcPos i) = [src i, src (i + 1)] :=
    congrArg (fun a : fourMarks.MarkVar × fourMarks.MarkVar => [a.1, a.2]) (linkArcs_get_pos i).1
  have e₂ : twoCircles.ends (tgtPos j) = [tgt j, tgt (![1, 0, 3, 2] j)] :=
    congrArg (fun a : twoCircles.MarkVar × twoCircles.MarkVar => [a.1, a.2]) (linkArcs_get_pos j).2
  exact congrArg₂ (List.Forall₂ fun x x' => x' ∈ saddleMarks.toPEquiv x) e₁.symm e₂.symm

/-- In any labelling of the saddle of a circle the arcs that change are the second and the
fourth. -/
theorem saddle_arcs {j₁ j₂ : Fin fourMarks.linkArcs.length}
    {j₁' j₂' : Fin twoCircles.linkArcs.length} {x : Fin 4 → fourMarks.MarkVar}
    {y : Fin 4 → twoCircles.MarkVar} (hj : j₁ ≠ j₂)
    (hxy : ∀ i, y i ∈ saddleMarks.toPEquiv (x i)) (g₁ : fourMarks.linkArcs.get j₁ = (x 3, x 0))
    (g₂ : fourMarks.linkArcs.get j₂ = (x 1, x 2)) (g₁' : twoCircles.linkArcs.get j₁' = (y 1, y 0))
    (g₂' : twoCircles.linkArcs.get j₂' = (y 3, y 2)) :
    (saddlePositions (.inr (.inl j₁)) = none ∧ saddlePositions (.inr (.inl j₂)) = none) ∧
      saddlePositions.symm (.inr (.inl j₁')) = none ∧
        saddlePositions.symm (.inr (.inl j₂')) = none := by
  have hs : ∀ j : Fin fourMarks.linkArcs.length, ∃ i : Fin 4, srcPos i = .inr (.inl j) ∧
      fourMarks.linkArcs.get j = (src i, src (i + 1)) := fun j =>
    ⟨⟨j, j.isLt.trans_le (by decide +kernel)⟩, rfl, (linkArcs_get_pos _).1⟩
  have ht : ∀ j : Fin twoCircles.linkArcs.length, ∃ i : Fin 4, tgtPos i = .inr (.inl j) ∧
      twoCircles.linkArcs.get j = (tgt i, tgt (![1, 0, 3, 2] i)) := fun j =>
    ⟨⟨j, j.isLt.trans_le (by decide +kernel)⟩, rfl, (linkArcs_get_pos _).2⟩
  obtain ⟨i₁, e₁, a₁⟩ := hs j₁
  obtain ⟨i₂, e₂, a₂⟩ := hs j₂
  obtain ⟨k₁, e₁', a₁'⟩ := ht j₁'
  obtain ⟨k₂, e₂', a₂'⟩ := ht j₂'
  have hi : i₁ ≠ i₂ := fun e => hj (Sum.inl_injective (Sum.inr_injective
    (e₁.symm.trans ((congrArg srcPos e).trans e₂))))
  have hm : ∀ i l k, x l = src i → y l = tgt k → i = k := fun i l k h h' => by
    have h'' := hxy l
    rw [h, h'] at h''
    exact tgt_injective (Option.some.inj h'')
  obtain ⟨b₃, b₀⟩ := Prod.mk.inj (g₁.symm.trans a₁)
  obtain ⟨b₁, b₂⟩ := Prod.mk.inj (g₂.symm.trans a₂)
  obtain ⟨c₁, c₀⟩ := Prod.mk.inj (g₁'.symm.trans a₁')
  obtain ⟨c₃, c₂⟩ := Prod.mk.inj (g₂'.symm.trans a₂')
  have key : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → i₁ + 1 = ![1, 0, 3, 2] i₂ → i₂ + 1 = ![1, 0, 3, 2] i₁ →
      ¬ (i₁ = 0 ∨ i₁ = 2) ∧ ¬ (i₂ = 0 ∨ i₂ = 2) := by decide
  obtain rfl := hm _ _ _ b₁ c₁
  obtain rfl := hm _ _ _ b₃ c₃
  obtain ⟨h₁, h₂⟩ := key i₁ i₂ hi (hm _ _ _ b₀ c₀) (hm _ _ _ b₂ c₂)
  rw [← e₁, ← e₂, ← e₁', ← e₂', mem_saddlePositions, mem_saddlePositions, mem_saddlePositions_symm,
    mem_saddlePositions_symm, if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Example and value. At the saddle that cuts a circle into two, the assigned maps are `±η` for the
admissible polynomials `r`. -/
theorem isAssignedMap_saddle_iff (f : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n) :
    IsAssignedMap (M := ofLink fourMarks) (N := ofLink twoCircles)
      (fun x x' => x' ∈ saddleMarks.toPEquiv x) n (some .saddle) f ↔
      ∃ (c : ℚ) (r : MvPolynomial (Fin 4) ℚ), (c = 1 ∨ c = -1) ∧ HasDegree r (2 * (n : ℤ) - 4) ∧
        f = c • saddleChainMap n r := by
  refine ⟨fun h => (isMorseMap_saddle_iff n f).1 ?_, fun h => ?_⟩
  · obtain ⟨hf, r, hr, j₁, j₂, j₁', j₂', x, y, c, hc, hj, hj', hxy, g₁, g₂, g₁', g₂', hval⟩ := h
    obtain ⟨⟨h₁, h₂⟩, h₁', h₂'⟩ := saddle_arcs hj hxy g₁ g₂ g₁' g₂'
    obtain ⟨hout, hshape⟩ := matchesOutside_of_isMadeBy isMadeBy_saddle
    have hf' := (isInsideMap_ofLink matchesEnds_saddle).1 hf
    exact ⟨hout, hshape, by simpa [stepEulerCharacteristic] using hf'.isChainMap, r, hr, hf'.1,
      j₁, j₂, j₁', j₂', x, y, c, hc, hj, hj', h₁, h₂, h₁', h₂', hxy, g₁, g₂, g₁', g₂', hval⟩
  · obtain ⟨-, -, -, r, hr, -, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', -, -, -, -, hx, g₁, g₂, g₁',
      g₂', hval⟩ := (isMorseMap_saddle_iff n f).2 h
    suffices h' : saddleMatching.IsInsideMap n 1 0 (n - 1) f from
      ⟨(isInsideMap_ofLink matchesEnds_saddle).2 h', r, hr, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj',
        hx, g₁, g₂, g₁', g₂', hval⟩
    obtain ⟨c, r, -, hr, rfl⟩ := h
    obtain ⟨h₁, h₂, h₃, K, h₄, h₅, h₆⟩ := DiscMatching.isInsideMap_zero_iff.1
      (isInsideMap_saddleChainMap n hr)
    refine DiscMatching.isInsideMap_zero_iff.2 ⟨DiscMatching.isOutsideLinear_smul c h₁,
      fun ε i j v hv => hasTridegree_rat_smul n (h₂ ε i j v hv) c, fun v => ?_, c • K,
      DiscMatching.isOutsideLinear_smul c h₄,
      fun ε i j v hv => hasTridegree_rat_smul n (h₅ ε i j v hv) c, fun v => ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, h₃, smul_comm]
    · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower]
      rw [← smul_sub, h₆, smul_add, smul_comm c (paritySign 1)]

end Morse

section Classes

open TangleCobordism (IsMorphism chainParity)

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {M N : MarkedCode ε}

/-- Property. A map of the form `1 ⊗ F` that keeps the end points is assigned exactly one morphism
of the category `K_w`, with the shift of its parity and its degree. -/
theorem existsUnique_isClass {R : M.Mark → N.Mark → Prop}
    (hR : ∀ i, R (M.marking.boundaryMark _ i) (N.marking.boundaryMark _ i)) {p : ZMod 2} {q : ℤ}
    {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsInsideMap R n p (-q) f) :
    ∃! φ : ShiftedHom (M.complex n) (N.complex n) (p, q), IsClass φ f := by
  obtain ⟨h₁, h₂, h₃, K, h₄, h₅, h₆⟩ := hf
  have h : IsMorphism (chainParity M N (p, q)) (-q) f :=
    ⟨fun i => h₁.1 _ _ (hR i), h₂, h₃, K, fun i => h₄.1 _ _ (hR i), h₅, h₆⟩
  obtain ⟨φ, hφ⟩ := h.exists_isClass
  exact ⟨φ, hφ, fun ψ hψ => (one_smul ℤ ψ).symm.trans
    ((smul_eq_smul_of_smul_eq_smul hψ hφ rfl).trans (one_smul ℤ φ))⟩

/-- Value. The class of the identity of the chains is the identity. -/
theorem isClass_id_iff (φ : ShiftedHom (M.complex n) (M.complex n) (0 : ZMod 2 × ℤ)) :
    IsClass φ LinearMap.id ↔ φ = .mk₀ 0 rfl (𝟙 _) :=
  ⟨fun h => (one_smul ℤ φ).symm.trans
    ((smul_eq_smul_of_smul_eq_smul h (isClass_id M rfl) rfl).trans (one_smul ℤ _)),
      fun h => h ▸ isClass_id M rfl⟩

end Classes

section Marks

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The odd generator of an arc, put in place of `1` where all factors before it are even. -/
theorem arcUp_single {M : MarkedCode ε} {γ : M.Index n} {j : Fin M.arcs.length}
    (hj : (show Fin 2 from γ (.inr (.inl j))) = 0)
    (h : ∀ s, M.positionEquiv s < M.positionEquiv (.inr (.inl j)) →
      LinkMarking.genParity n (M.kind s) (γ s) = 0) :
    M.arcUp n j (Finsupp.single γ 1) =
      Finsupp.single (Function.update γ (.inr (.inl j)) (1 : Fin 2)) 1 := by
  refine (Finsupp.linearCombination_single _ _ _).trans
    ((one_smul _ _).trans ((if_pos hj).trans ?_))
  rw [Finset.sum_eq_zero fun s _ => ite_eq_right_iff.2 (h s), mul_zero]
  refine (congrArg (· • _) ?_).trans (one_smul ℤ _)
  refine (one_mul _).trans ?_
  show (((0 - 0) * _ : ℤ).negOnePow : ℤ) = 1
  rw [sub_self, zero_mul, Int.negOnePow_zero, Units.val_one]

/-- The choices `g 0` on the lower and `g 1` on the upper half of a strand with one mark. -/
def halvesGen (n : ℕ) (g : Fin 2 → Fin 2) : (strandCode 0 1).Index n
  | .inl c => c.elim0
  | .inr (.inl j) => g j
  | .inr (.inr l) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) l)

/-- Changing the choice on one half of the strand. -/
theorem update_halvesGen (g : Fin 2 → Fin 2) (i x : Fin 2) :
    Function.update (halvesGen n g) (.inr (.inl i)) x = halvesGen n (Function.update g i x) := by
  funext r
  rcases r with c | j | l
  · exact c.elim0
  · by_cases h : j = i
    · subst h
      exact (Function.update_self ..).trans (Function.update_self (β := fun _ => Fin 2) ..).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl.inj (Sum.inr.inj e))) ..).trans
        (Function.update_of_ne (β := fun _ => Fin 2) h ..).symm
  · exact Fin.elim0 (α := _ = _) (Fin.cast (by decide +kernel) l)

/-- Changing the choice on a strand. -/
theorem update_strandGen (x y : Fin 2) :
    Function.update (strandGen n x) (.inr (.inl (0 : Fin 1))) y = strandGen n y := by
  funext r
  rcases r with c | j | l
  · exact c.elim0
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Function.update_self ..
  · exact Fin.elim0 (α := _ = _) (Fin.cast (by decide +kernel) l)

/-- In the erasure of the mark in the middle of a strand the ends of its lower half become one. -/
theorem exists_erasedArc_strand (n : ℕ) :
    ∃ E : TangleCobordism.ErasedArc (strandCode 0 1) (strandCode 0 0),
      (∀ x y, EraseRel 0 zero_le_one x y ↔ E.mark x = y) ∧ E.arc = (0 : Fin 2) ∧
        IsErasing (EraseRel 0 zero_le_one) n (E.erase (strandGen n 0)) := by
  have hR := (shows_erase 0 zero_le_one (S := TangleCobordism.product hasStraightEnds_strandTangle)
    rfl).2.2.2.resolve_right fun ⟨_, _, _, y, _, _, _, _, _, h⟩ => by
      obtain ⟨z', -, e⟩ := exists_ne_middleMark 0 zero_le_one y
      obtain ⟨z, hz, e'⟩ := h z'
      obtain ⟨_, _, h'⟩ := TangleCobordism.exists_isClosedMarks
        (TangleCobordism.endsAgree_refl (strandFrame 0 0 zero_le_one))
      exact hz (h'.place_injective (e'.trans e))
  obtain ⟨E, hj, hE⟩ : ∃ E : TangleCobordism.ErasedArc (strandCode 0 1) (strandCode 0 0),
      E.arc = (0 : Fin 2) ∧ ∀ x y, EraseRel 0 zero_le_one x y ↔ E.mark x = y :=
    TangleCobordism.exists_erasedArc_of_isErasure (G := strandFrame 0 1 zero_le_one)
      (H := strandFrame 0 0 zero_le_one) rfl rfl hR (j := (0 : Fin 2)) Sum.inl_ne_inr
      ⟨Sum.inl (Sum.inl 0), Or.inr ⟨Sum.inl_ne_inr, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨E, hE, hj, E.isErasing_erase hE
    (TangleCobordism.ends_ne_nil (strandFrame 0 1 zero_le_one).isPlaced.2.2.1)
    (TangleCobordism.ends_ne_nil (strandFrame 0 0 zero_le_one).isPlaced.2.2.1)
    (fun _ _ e => TangleCobordism.ends_injective (strandFrame 0 0 zero_le_one) e)
    ⟨fun c => c.elim0, fun _ => rfl⟩⟩

/-- Two maps that are linear over the marks agree if they agree on the basis. -/
theorem hom_ext_strand {f f' : (strandCode 0 1).Chain n →ₗ[ℚ] (strandCode 0 0).Chain n}
    (hf : IsLinearOver (EraseRel 0 zero_le_one) n f)
    (hf' : IsLinearOver (EraseRel 0 zero_le_one) n f')
    (h : ∀ g, f (Finsupp.single (halvesGen n g) 1) = f' (Finsupp.single (halvesGen n g) 1)) :
    f = f' := by
  obtain ⟨E, hE, -⟩ := exists_erasedArc_strand n
  have hs {f : (strandCode 0 1).Chain n →ₗ[ℚ] (strandCode 0 0).Chain n}
      (hf : IsLinearOver (EraseRel 0 zero_le_one) n f) (p v) :=
    TangleCobordism.map_rename_smul (f := f) (x := id) (y := E.mark)
      (fun x v => hf _ _ ((hE x _).2 rfl) v) p v
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single γ p =>
    obtain ⟨g, rfl⟩ : ∃ g, halvesGen n g = γ := by
      refine ⟨fun i => γ (.inr (.inl i)), funext fun r => ?_⟩
      rcases r with c | i | l
      · exact c.elim0
      · rfl
      · exact Fin.elim0 (α := _ = _) (Fin.cast (by decide +kernel) l)
    have h₁ := hs hf p (Finsupp.single (halvesGen n g) 1)
    have h₂ := hs hf' p (Finsupp.single (halvesGen n g) 1)
    rw [MvPolynomial.rename_id_apply, Finsupp.smul_single, smul_eq_mul, mul_one] at h₁ h₂
    exact h₁.trans ((congrArg _ (h g)).trans h₂.symm)

/-- Value. There is one map that erases the mark in the middle of a strand.  It identifies the mark
with the bottom end point, takes the odd generator of the lower half of the strand to zero and that
of the upper half to that of the strand. -/
theorem isErasing_strand_iff (f : (strandCode 0 1).Chain n →ₗ[ℚ] (strandCode 0 0).Chain n) :
    IsErasing (EraseRel 0 zero_le_one) n f ↔ IsLinearOver (EraseRel 0 zero_le_one) n f ∧
      ∀ g : Fin 2 → Fin 2, f (Finsupp.single (halvesGen n g) 1) =
        if g 0 = 0 then Finsupp.single (strandGen n (g 1)) 1 else 0 := by
  have hb : (strandCode 0 1).IsBase n (halvesGen n 0) := ⟨fun c => c.elim0, fun _ => rfl⟩
  have hb' : (strandCode 0 0).IsBase n (strandGen n 0) := ⟨fun c => c.elim0, fun _ => rfl⟩
  have key : ∀ f, IsErasing (EraseRel 0 zero_le_one) n f → ∀ g : Fin 2 → Fin 2,
      f (Finsupp.single (halvesGen n g) 1) =
        if g 0 = 0 then Finsupp.single (strandGen n (g 1)) 1 else 0 := by
    rintro f ⟨-, j, -, ⟨y, hy, hy'⟩, hi, hu, h⟩ g
    have hj : j = (0 : Fin 2) := by
      refine ((by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j).resolve_right fun hj => ?_
      subst hj
      have h₁ : (1, 0, 0) = (strandFrame 0 0 zero_le_one).place y := hy.elim And.right fun h =>
        absurd rfl h.1
      have h₂ : (1, 0, 1) = (strandFrame 0 0 zero_le_one).place y := hy'.elim
        (fun h => absurd h.1 Sum.inl_ne_inr) And.right
      simp [← h₂] at h₁
    subst hj
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (g 0) with h0 | h0
    · rw [if_pos h0]
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (g 1) with h1 | h1
      · obtain rfl : g = 0 := funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)
        exact h _ _ hb hb'
      · have e₁ : (strandCode 0 1).arcUp n (1 : Fin 2) (Finsupp.single (halvesGen n 0) 1) =
            Finsupp.single (halvesGen n g) 1 := by
          refine (arcUp_single rfl fun s hs => genParity_base hb (fun l h => ?_) hs).trans ?_
          · exact Sum.inl_ne_inr (Sum.inr.inj h)
          · refine congrArg (Finsupp.single · 1) ((update_halvesGen 0 1 1).trans ?_)
            exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨h0.symm, h1.symm⟩))
        have e₂ : (strandCode 0 0).arcUp n (0 : Fin 1) (Finsupp.single (strandGen n 0) 1) =
            Finsupp.single (strandGen n 1) 1 := by
          refine (arcUp_single rfl fun s hs => genParity_base hb' (fun l h => ?_) hs).trans ?_
          · exact Sum.inl_ne_inr (Sum.inr.inj h)
          · exact congrArg (Finsupp.single · 1) (update_strandGen 0 1)
        have e₃ := hi (.inr (.inl (1 : Fin 2))) (.inr (.inl (0 : Fin 1)))
          (fun e => absurd (Sum.inl.inj (Sum.inr.inj e)) (by decide : (1 : Fin 2) ≠ 0))
          ⟨List.cons_ne_nil _ _, .cons (.inl ⟨rfl, rfl⟩) (.cons (.inr ⟨Sum.inl_ne_inr, rfl⟩) .nil)⟩
          rfl (0 : Fin 2) (1 : Fin 2) (Finsupp.single (halvesGen n 0) 1)
        rw [zero_mul, zero_mul] at e₃
        rw [h1]
        exact (congrArg f e₁.symm).trans (e₃.trans ((one_smul ℤ _).trans
          ((congrArg ((strandCode 0 0).arcUp n (0 : Fin 1)) (h _ _ hb hb')).trans e₂)))
    · rw [h0, if_neg one_ne_zero]
      refine (congrArg f (?_ : _ = (strandCode 0 1).arcUp n (0 : Fin 2)
        (Finsupp.single (halvesGen n (Function.update g 0 0)) 1))).trans (hu _)
      refine ((arcUp_single rfl fun s hs => absurd hs ?_).trans
        (congrArg (Finsupp.single · 1) ((update_halvesGen _ 0 1).trans ?_))).symm
      · rcases s with c | i | l
        · exact c.elim0
        · show ¬ 0 + i.1 < 0 + 0
          omega
        · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) l)
      · rw [Function.update_idem, ← h0, Function.update_eq_self]
  refine ⟨fun h => ⟨h.1, key f h⟩, fun ⟨hf, h⟩ => ?_⟩
  obtain ⟨E, hE, -, h₀⟩ := exists_erasedArc_strand n
  exact hom_ext_strand hf h₀.1 (fun g => (h g).trans (key _ h₀ g).symm) ▸ h₀

/-- No mark of the strand without marks is erased. -/
theorem not_isErasing_flip (f : (strandCode 0 0).Chain n →ₗ[ℚ] (strandCode 0 1).Chain n) :
    ¬ IsErasing (flip (EraseRel 0 zero_le_one)) n f := by
  rintro ⟨-, j, hj, ⟨y, h₁, h₂⟩, -⟩
  obtain ⟨E, hE, -⟩ := exists_erasedArc_strand n
  exact hj (((hE _ _).1 h₁).symm.trans ((hE _ _).1 h₂))

/-- There is only one map that erases the mark. -/
theorem isErasing_unique {f f' : (strandCode 0 1).Chain n →ₗ[ℚ] (strandCode 0 0).Chain n}
    (hf : IsErasing (EraseRel 0 zero_le_one) n f) (hf' : IsErasing (EraseRel 0 zero_le_one) n f') :
    f = f' :=
  have h := (isErasing_strand_iff f).1 hf
  have h' := (isErasing_strand_iff f').1 hf'
  hom_ext_strand h.1 h'.1 fun g => (h.2 g).trans (h'.2 g).symm

/-- Example and value. Exactly one map erases the mark in the middle of a strand and identifies it
with the bottom end point. -/
theorem existsUnique_isErasing_strand (n : ℕ) :
    ∃! f, IsErasing (M := strandCode 0 1) (N := strandCode 0 0)
      (fun x y => Sum.elim Sum.inl (fun _ => .inl (.inl 0)) x = y) n f := by
  obtain ⟨E, hE, -, h₀⟩ := exists_erasedArc_strand n
  have hx : ∀ x, Sum.elim Sum.inl (fun _ => .inl (.inl 0)) x = E.mark x := by
    rintro (p | ⟨⟨d | i | i, hd⟩, r⟩ | ⟨j, -⟩)
    · exact (E.mark_boundaryMark p).symm
    · exact d.1.elim0
    · refine ((hE _ _).1 (.inl ⟨?_, rfl⟩)).symm
      rw [Subsingleton.elim i 0, middleMark, Subsingleton.elim r 0]
    · cases hd
    · exact j.elim0
  have h : (fun x y => Sum.elim Sum.inl (fun _ => .inl (.inl 0)) x = y) = EraseRel 0 zero_le_one :=
    funext fun x => funext fun y =>
      propext ((iff_of_eq (congrArg (· = y) (hx x))).trans (hE x y).symm)
  exact h ▸ ⟨_, h₀, fun f hf => isErasing_unique hf h₀⟩

/-- Value. The step that erases the mark in the middle of a strand has exactly one map. -/
theorem existsUnique_isStepMap_eraseStep (n : ℕ) :
    ∃! φ, IsStepMap n (eraseStep 0 zero_le_one) φ := by
  obtain ⟨E, -, hj, h₀⟩ := exists_erasedArc_strand n
  have h₁ := E.isInsideMap_erase (fun _ _ e => TangleCobordism.ends_injective
    (strandFrame 0 0 zero_le_one) e) (strandGen n 0) (y := middleMark 0) (.inr (hj ▸ rfl))
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_isClass (q := 0)
    (fun i => ⟨Sum.inl_ne_inr, E.mark_boundaryMark i⟩) h₁
  refine ⟨φ, ⟨_, .inl h₀, hφ⟩, ?_⟩
  rintro ψ ⟨f, hf | ⟨-, g, hg, -⟩, hψ⟩
  · exact hφ' ψ (isErasing_unique hf h₀ ▸ hψ)
  · exact absurd hg (not_isErasing_flip g)

/-- The product of a strand with the interval shows that a mark is added. -/
theorem shows_add :
    (TangleCobordism.product (hasStraightEnds_strandTangle (hl := zero_le_one))).Shows
      (strandFrame 0 0 zero_le_one) (strandFrame 0 1 zero_le_one) none
        (flip (EraseRel 0 zero_le_one)) 0 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := shows_erase 0 zero_le_one
    (S := TangleCobordism.product hasStraightEnds_strandTangle) rfl
  exact ⟨h₁, h₂, h₃, h₄.symm⟩

/-- The step that adds a mark in the middle of a strand. -/
noncomputable def addStep : Step (strandFrame 0 0 zero_le_one) (strandFrame 0 1 zero_le_one) :=
  ⟨none, flip (EraseRel 0 zero_le_one), strandFrame 0 0 zero_le_one, strandFrame 0 1 zero_le_one,
    TangleCobordism.product (hasStraightEnds_strandTangle (hl := zero_le_one)), 0, 1, shows_add⟩

/-- Example and property. The step that adds a mark in the middle of a strand has a map, and erasing
the mark again gives the identity. -/
theorem isStepMap_addStep (n : ℕ) : (∃ φ, IsStepMap n addStep φ) ∧
    ∀ φ ψ, IsStepMap n addStep φ → IsStepMap n (eraseStep 0 zero_le_one) ψ →
      φ.comp ψ (add_zero 0) = .mk₀ 0 rfl (𝟙 _) := by
  constructor
  · obtain ⟨E, -, -, h₀⟩ := exists_erasedArc_strand n
    obtain ⟨g, hg, e⟩ := E.exists_isInsideMap_boundary (fun _ _ e => TangleCobordism.ends_injective
      (strandFrame 0 0 zero_le_one) e) (strandGen n 0)
    obtain ⟨φ, hφ, -⟩ := existsUnique_isClass (q := 0) (fun i => ⟨i, rfl, rfl⟩) hg
    exact ⟨φ, g, .inr ⟨hg, _, h₀, e⟩, hφ⟩
  · rintro φ ψ ⟨f, hf | ⟨-, g, hg, e⟩, hφ⟩ ⟨f', hf' | ⟨-, g', hg', -⟩, hψ⟩
    · exact absurd hf (not_isErasing_flip f)
    · exact absurd hf (not_isErasing_flip f)
    · obtain rfl := isErasing_unique hg hf'
      have h := isClass_comp hφ hψ (add_zero 0)
      rw [e] at h
      exact (one_smul ℤ _).symm.trans
        ((smul_eq_smul_of_smul_eq_smul h (isClass_id _ rfl) rfl).trans (one_smul ℤ _))
    · exact absurd hg' (not_isErasing_flip g')

end Marks

section Movies

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε}

/-- Property. The composites for a movie that shows one movie after the other are the composites of
those for the two movies, and their degrees add up. -/
theorem isComposite_comp_iff (z : Movie F G) (z' : Movie G H) {t : ZMod 2 × ℤ}
    (φ : ShiftedHom (F.diagram.complex n) (H.diagram.complex n) t) :
    Movie.IsComposite n (@Quiver.Path.comp _ (movieQuiver ε) _ _ _ z z') φ ↔
      ∃ (r r' : ZMod 2 × ℤ) (h : r' + r = t)
        (ψ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n) r)
        (ψ' : ShiftedHom (G.diagram.complex n) (H.diagram.complex n) r'),
        Movie.IsComposite n z ψ ∧ Movie.IsComposite n z' ψ' ∧ φ = ψ.comp ψ' h := by
  induction z' generalizing t with
  | nil =>
    constructor
    · exact fun h => ⟨t, 0, zero_add t, φ, .mk₀ 0 rfl (𝟙 _), h, ⟨rfl, rfl⟩,
        (ShiftedHom.comp_mk₀_id φ 0 rfl).symm⟩
    · rintro ⟨r, _, h, ψ, _, hψ, ⟨rfl, rfl⟩, rfl⟩
      obtain rfl : r = t := (zero_add r).symm.trans h
      rwa [ShiftedHom.comp_mk₀_id]
  | cons z' s ih =>
    constructor
    · rintro ⟨r, rfl, ψ, χ, hψ, hχ, rfl⟩
      obtain ⟨r₁, r₂, rfl, ψ₁, ψ₂, h₁, h₂, rfl⟩ := (ih ψ).1 hψ
      exact ⟨r₁, stepShift n s.kind + r₂, add_assoc _ _ _, ψ₁, ψ₂.comp χ rfl, h₁,
        ⟨r₂, rfl, ψ₂, χ, h₂, hχ, rfl⟩, ShiftedHom.comp_assoc ψ₁ ψ₂ χ rfl rfl (add_assoc _ _ _)⟩
    · rintro ⟨r, _, rfl, ψ, _, hψ, ⟨r', rfl, ψ', χ, hψ', hχ, rfl⟩, rfl⟩
      exact ⟨r' + r, (add_assoc _ _ _).symm, ψ.comp ψ' rfl, χ,
        (ih _).2 ⟨r, r', rfl, ψ, ψ', hψ, hψ', rfl⟩, hχ,
        (ShiftedHom.comp_assoc ψ ψ' χ rfl rfl rfl).symm⟩

/-- Value. The movie without steps presents the product of the tangle with the interval, and its
only map is the identity. -/
theorem isMap_nil_iff {S : TangleCobordism F.tangle F.tangle}
    (hS : S.carrier = {p | p.1 ∈ longCarrier F.tangle})
    (φ : ShiftedHom (F.diagram.complex n) (F.diagram.complex n) (S.parityShift, S.degreeShift n)) :
    Movie.IsMap n (@Quiver.Path.nil _ (movieQuiver ε) F) S φ ↔ φ = .mk₀ _
      (Prod.ext (Sanity.shifts_of_product hS).1 ((Sanity.shifts_of_product hS).2 n)) (𝟙 _) :=
  (and_iff_right ((Sanity.presents_nil_iff hS).2 (.refl S))).trans
    ⟨fun h => h.choose_spec, fun h => ⟨_, h⟩⟩

/-- Value. Without steps there is one composite in the degree `⟨0⟩{0}` and none in others. -/
theorem existsUnique_isComposite_nil_iff (F : Frame ε) (t : ZMod 2 × ℤ) :
    (∃! φ : ShiftedHom (F.diagram.complex n) (F.diagram.complex n) t,
      Movie.IsComposite n (@Quiver.Path.nil _ (movieQuiver ε) F) φ) ↔ t = 0 :=
  ⟨fun ⟨_, ⟨h, _⟩, _⟩ => h, fun h => ⟨_, ⟨h, rfl⟩, fun _ ⟨_, e⟩ => e⟩⟩

/-- Property. The shift in the map of a step is `⟨χ⟩{(n - 1) χ}`, where `χ` is the Euler
characteristic of a cobordism with one critical point or none. -/
theorem stepShift_eq (n : ℕ) (k : Option Knot.MoveKind) : stepShift n k =
    (((k.elim 0 stepEulerCharacteristic : ℤ) : ZMod 2),
      ((n : ℤ) - 1) * k.elim 0 stepEulerCharacteristic) := by
  rcases k with _ | _ | _ | _ | _ | _ <;> simp [stepShift, stepEulerCharacteristic] <;> rfl

/-- A cobordism that shows one step is presented by the movie with this step. -/
theorem presents_toPath {κ : Option Knot.MoveKind} {R : F.diagram.Mark → G.diagram.Mark → Prop}
    {S : TangleCobordism F.tangle G.tangle} (h : S.Shows F G κ R 0 1) :
    Movie.Presents (@Quiver.Hom.toPath _ (movieQuiver ε) _ _ ⟨κ, R, F, G, S, 0, 1, h⟩) S :=
  have ⟨_, hδ, hb⟩ := S.bottom'
  ⟨S, .refl S, 0, fun τ hτ => hb τ (lt_of_le_of_lt hτ hδ), h⟩

/-- Value. For a kink, the birth of a circle beside a strand and a saddle, the shift in the map of
the step is the parity and the degree of the cobordism. -/
theorem exists_shift_eq (n : ℕ) (k : Knot.MoveKind)
    (hk : k = .reidemeister ∨ k = .birth ∨ k = .saddle) :
    ∃ (a : ℕ) (ε : Fin a ⊕ Fin a → Bool) (F G : Frame ε) (s : Step F G)
      (S : TangleCobordism F.tangle G.tangle), s.kind = some k ∧
        Movie.Presents (@Quiver.Hom.toPath _ (movieQuiver ε) _ _ s) S ∧
        stepShift n s.kind = (S.parityShift, S.degreeShift n) := by
  rcases hk with rfl | rfl | rfl
  · obtain ⟨F, G, S, R, -, -, h, hp, hd⟩ := Sanity.exists_shows_kink
    exact ⟨_, _, F, G, _, S, rfl, presents_toPath h, Prod.ext hp.symm (hd n).symm⟩
  · obtain ⟨F, G, s, S, hs, -, -, h, hp, hd⟩ := Sanity.exists_presents_birth
    exact ⟨_, _, F, G, s, S, hs, h, by rw [hs, hp, hd]; rfl⟩
  · have h := presents_toPath (F := throughFrame) (G := turnFrame) (S := saddleCobordism)
      shows_saddle
    exact ⟨_, _, throughFrame, turnFrame, _, saddleCobordism, rfl, h,
      Prod.ext parityShift_saddleCobordism.symm (degreeShift_saddleCobordism n).symm⟩

/-- Property. The map of an isotopy of the plane or of a Reidemeister move is an isomorphism. -/
theorem exists_inverse_of_isStepMap (s : Step F G)
    (hs : s.kind = some .isotopy ∨ s.kind = some .reidemeister) (e : stepShift n s.kind = 0)
    {φ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n) (stepShift n s.kind)}
    (hφ : IsStepMap n s φ) :
    ∃ ψ : ShiftedHom (G.diagram.complex n) (F.diagram.complex n) (0 : ZMod 2 × ℤ),
      φ.comp ψ ((zero_add _).trans e) = .mk₀ 0 rfl (𝟙 _) ∧
        ψ.comp φ ((add_zero _).trans e) = .mk₀ 0 rfl (𝟙 _) :=
  exists_comp_eq_id_of_isStepMap s hs e hφ

/-- The empty frame has no tensor factor. -/
instance isEmpty_position_emptyFrame : IsEmpty emptyFrame.diagram.Position := by
  refine ⟨?_⟩
  rintro (c | j | l)
  · exact c.elim0
  · exact Fin.elim0 (α := False) (Fin.cast (by decide +kernel) j)
  · exact Fin.elim0 (α := False) (Fin.cast (by decide +kernel) l)

/-- Non-example. Zero is no composite for the movie in which the empty frame rests. -/
theorem not_isComposite_zero {R : emptyFrame.diagram.Mark → emptyFrame.diagram.Mark → Prop}
    {S : TangleCobordism emptyFrame.tangle emptyFrame.tangle}
    (h : S.Shows emptyFrame emptyFrame (some .isotopy) R 0 1) (t : ZMod 2 × ℤ) :
    ¬ Movie.IsComposite n (@Quiver.Hom.toPath _ (movieQuiver _) _ _
        (⟨some .isotopy, R, emptyFrame, emptyFrame, S, 0, 1, h⟩ : Step emptyFrame emptyFrame))
      (0 : ShiftedHom (emptyFrame.diagram.complex n) (emptyFrame.diagram.complex n) t) := by
  rintro ⟨r, ht, ψ, χ, ⟨rfl, rfl⟩, hχ, e⟩
  obtain rfl : stepShift n (some .isotopy) = t := (add_zero _).symm.trans ht
  obtain rfl := e.trans (ShiftedHom.mk₀_id_comp 0 rfl χ)
  obtain ⟨_, h', -⟩ := exists_inverse_of_isStepMap _ (.inl rfl) rfl hχ
  refine zsmul_id_complex_ne_zero n emptyFrame.diagram one_ne_zero ((one_smul ℤ _).trans ?_)
  exact (Preadditive.IsIso.comp_right_eq_zero (𝟙 _) _).1
    (h'.symm.trans (ShiftedHom.zero_comp _ _ _ _))

end Movies

section Sphere

open KhovanovRozansky.Test

set_option smartUnfolding false

variable {n : ℕ}

/-- Value. The morphisms assigned to the birth of a circle are the classes of `ι` and `-ι`, in the
degree `⟨1⟩{n - 1}`. -/
theorem isStepMap_roundBirth_iff (φ : ShiftedHom ((roundFrame zero_le_one).diagram.complex n)
      ((roundFrame le_rfl).diagram.complex n) ((1, (n : ℤ) - 1) : ZMod 2 × ℤ)) :
    IsStepMap n roundBirth φ ↔ ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ IsClass φ (c • unitMap n) := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, hc, rfl⟩ := (isAssignedMap_birth_iff f).1 hf
    exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨_, (isAssignedMap_birth_iff _).2 ⟨c, hc, rfl⟩, h⟩

/-- Value. The morphisms assigned to the death of a circle are the classes of the maps that take
`xⁿ⁻¹` times the odd generator to `±1 / (n + 1)`, in the degree `⟨1⟩{n - 1}`. -/
theorem isStepMap_roundDeath_iff (hn : 0 < n)
    (φ : ShiftedHom ((roundFrame le_rfl).diagram.complex n)
      ((roundFrame zero_le_one).diagram.complex n) ((1, (n : ℤ) - 1) : ZMod 2 × ℤ)) :
    IsStepMap n roundDeath φ ↔ ∃ ζ : ℚ, (ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) ∧
      IsClass φ (ζ • traceMap n) := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨ζ, hζ, rfl⟩ := (isAssignedMap_death_iff hn f).1 hf
    exact ⟨ζ, hζ, h⟩
  · rintro ⟨ζ, hζ, h⟩
    exact ⟨_, (isAssignedMap_death_iff hn _).2 ⟨ζ, hζ, rfl⟩, h⟩

/-- The maps of the movie in which a circle is born and dies. -/
theorem isMap_roundMovie_iff_isClass (hn : 0 < n)
    (φ : ShiftedHom ((roundFrame zero_le_one).diagram.complex n)
      ((roundFrame zero_le_one).diagram.complex n)
      (roundSphere.parityShift, roundSphere.degreeShift n)) :
    roundMovie.IsMap n roundSphere φ ↔ ∃ c : ℚ, (c * ((n : ℚ) + 1) = 1 ∨ c * ((n : ℚ) + 1) = -1) ∧
      IsClass φ (c • traceMap n ∘ₗ unitMap n) := by
  have e (ζ c : ℚ) : (ζ • traceMap n) ∘ₗ (c • unitMap n) ∘ₗ LinearMap.id =
      (ζ * c) • traceMap n ∘ₗ unitMap n := LinearMap.ext fun v =>
    ((ζ • traceMap n).map_smul c _).trans ((smul_comm _ _ _).trans (mul_smul _ _ _).symm)
  refine (and_iff_right presents_roundMovie).trans ⟨?_, ?_⟩
  · rintro ⟨_, h, _, χ, ⟨_, h', _, ψ, ⟨rfl, rfl⟩, hψ, rfl⟩, hχ, rfl⟩
    obtain ⟨c, hc, hψ⟩ := (isStepMap_roundBirth_iff ψ).1 hψ
    obtain ⟨ζ, hζ, hχ⟩ := (isStepMap_roundDeath_iff hn χ).1 hχ
    refine ⟨ζ * c, ?_, e ζ c ▸ isClass_comp (isClass_comp (isClass_id _ rfl) hψ h') hχ h⟩
    rcases hc with rfl | rfl
    · simpa using hζ
    · rw [or_comm]
      simpa [neg_eq_iff_eq_neg] using hζ
  · rintro ⟨c, hc, h⟩
    have hu := ((isAssignedMap_birth_iff (n := n) _).2 ⟨1, Or.inl rfl, rfl⟩).1
    have ht := ((isAssignedMap_death_iff hn _).2 ⟨c, hc, rfl⟩).1
    rw [← neg_sub] at hu ht
    obtain ⟨ψ, hψ, -⟩ := existsUnique_isClass (fun i => isEmptyElim i) hu
    obtain ⟨χ, hχ, -⟩ := existsUnique_isClass (fun i => isEmptyElim i) ht
    have hd : ((1, (n : ℤ) - 1) : ZMod 2 × ℤ) + ((1, (n : ℤ) - 1) + 0) =
        (roundSphere.parityShift, roundSphere.degreeShift n) := by
      rw [parityShift_roundSphere, degreeShift_roundSphere]
      exact Prod.ext (show (1 : ZMod 2) + (1 + 0) = 0 by decide) (by simp; ring)
    refine ⟨_, hd, _, χ, ⟨0, rfl, _, ψ, ⟨rfl, rfl⟩, (isStepMap_roundBirth_iff ψ).2
      ⟨1, Or.inl rfl, hψ⟩, rfl⟩, (isStepMap_roundDeath_iff hn χ).2 ⟨c, hc, hχ⟩, ?_⟩
    have h' := e c 1 ▸ isClass_comp (isClass_comp (isClass_id _ rfl) hψ rfl) hχ hd
    rw [mul_one] at h'
    exact (one_smul ℤ φ).symm.trans
      ((smul_eq_smul_of_smul_eq_smul h h' rfl).trans (one_smul ℤ _))

/-- The trace of `1` is zero for `n ≥ 2`. -/
theorem traceMap_comp_unitMap (hn : 0 < n) :
    traceMap n ∘ₗ unitMap n = if n = 1 then LinearMap.id else 0 := by
  refine LinearMap.ext fun v => ?_
  have h := traceMap_single n 1 0 hn
  rw [pow_zero, zero_add] at h
  rw [chain_empty_eq n v, map_smul, map_smul, LinearMap.comp_apply, unitMap_single, h]
  congr 1
  by_cases hn : n = 1
  · simp [hn]
  · simp [hn, Ne.symm hn]

/-- Example and value. In the movie `roundMovie` a circle is born and dies; it presents a sphere.
For `n ≥ 2` its only map is zero. -/
theorem isMap_roundMovie_iff (hn : 1 < n)
    (φ : ShiftedHom ((roundFrame zero_le_one).diagram.complex n)
      ((roundFrame zero_le_one).diagram.complex n)
      (roundSphere.parityShift, roundSphere.degreeShift n)) :
    roundMovie.IsMap n roundSphere φ ↔ φ = 0 := by
  rw [isMap_roundMovie_iff_isClass (by omega), traceMap_comp_unitMap (by omega), if_neg (by omega)]
  simp only [smul_zero]
  exact ⟨fun ⟨_, _, h⟩ => isClass_zero_iff.1 h,
    fun h => ⟨1 / (n + 1), Or.inl (by field_simp), isClass_zero_iff.2 h⟩⟩

/-- Example and value. For `n = 1` the sphere has a map, and twice such a map is the identity, up to
sign. -/
theorem isMap_roundMovie_one : (∃ φ, roundMovie.IsMap 1 roundSphere φ) ∧
    ∃ h : (roundSphere.parityShift, roundSphere.degreeShift 1) = 0,
      ∀ φ, roundMovie.IsMap 1 roundSphere φ →
        (2 : ℤ) • φ = .mk₀ _ h (𝟙 _) ∨ (2 : ℤ) • φ = -.mk₀ _ h (𝟙 _) := by
  have h : (roundSphere.parityShift, roundSphere.degreeShift 1) = 0 :=
    Prod.ext parityShift_roundSphere ((degreeShift_roundSphere 1).trans (by simp))
  have h₀ (φ) := isMap_roundMovie_iff_isClass one_pos φ
  rw [traceMap_comp_unitMap one_pos, if_pos rfl] at h₀
  refine ⟨?_, h, fun φ hφ => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_isClass_smul_id (n := 1) (roundFrame zero_le_one).diagram (1 / 2) h
    exact ⟨φ, (h₀ φ).2 ⟨1 / 2, by norm_num, hφ⟩⟩
  · obtain ⟨c, hc, hφ⟩ := (h₀ φ).1 hφ
    have h₁ : ∀ t : ℤ, c * 2 = t → (2 : ℤ) • φ = t • .mk₀ _ h (𝟙 _) := fun t ht => by
      refine smul_eq_smul_of_smul_eq_smul hφ (isClass_id _ h) (LinearMap.ext fun v => ?_)
      show (2 : ℤ) • c • v = t • v
      rw [← Int.cast_smul_eq_zsmul ℚ 2, ← Int.cast_smul_eq_zsmul ℚ t, smul_smul, ← ht, mul_comm]
      rfl
    exact hc.imp (fun hc => (h₁ 1 (by norm_num at hc ⊢; exact hc)).trans (one_smul _ _))
      fun hc => (h₁ (-1) (by norm_num at hc ⊢; exact hc)).trans (neg_one_smul _ _)

/-- Non-example. The movie without steps has no map for the sphere, which it does not present. -/
theorem not_isMap_nil_roundSphere (φ : ShiftedHom ((roundFrame zero_le_one).diagram.complex n)
      ((roundFrame zero_le_one).diagram.complex n)
      (roundSphere.parityShift, roundSphere.degreeShift n)) :
    ¬ Movie.IsMap n (@Quiver.Path.nil _ (movieQuiver _) (roundFrame zero_le_one)) roundSphere
      φ := by
  rintro ⟨h, -⟩
  obtain ⟨e⟩ := ((TangleMovie.Sanity.presents_nil_iff (S₀ := TangleCobordism.product
    (hasStraightEnds_roundTangle zero_le_one)) rfl).1 h).nonempty_homeomorph
  have hp : (((3 + 1 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)), (1 / 2 : ℝ)) ∈ roundSphere.surface := by
    rw [mem_surface_roundSphere, sphereRadius_of_le (by norm_num), bornRadius_of_ge (by norm_num)]
    norm_num
  exact zero_ne_one ((mem_longCarrier_roundTangle zero_le_one _).1 (e ⟨_, hp⟩).2.1).2.1

end Sphere

end FurtherTheorems.TangleMovieMap
