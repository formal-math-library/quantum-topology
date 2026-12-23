import Canon.FoamCategories.Webster.Functors
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.FoamCategories.Webster.TrivialCapValue
import Canon.Lemmas.FurtherTheory.Webster.BoxWord
import Canon.Lemmas.FurtherTheory.Webster.CupCapAdjoint
import Canon.Lemmas.FurtherTheory.Webster.CupRightAdjoint
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.FloerLinks.Webster.BoxShiftDual
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Value
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Bidegree
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Existence
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Line
import Canon.Lemmas.KhovanovStudies.WebsterSMove.Value
import Canon.Lemmas.KhovanovStudies.WebsterCupValue.Degree
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknot
import Canon.Lemmas.FurtherNotions.Webster.FundamentalCupAdjoint
import Canon.Lemmas.FurtherNotions.WebsterAdjoint.FiniteDimension
import Canon.Lemmas.FurtherNotions.WebsterAdjoint.InfiniteDimension
import Canon.FoamCategories.Webster.Coevaluation.Sanity

/-!
# Tests of the functors of cups and caps

* Functors of cups, and functors of caps, are isomorphic.
* The block `ν` after a cap only reads the block `ν + i^μ` before it, and the block `ν + i^μ`
  after a cup only reads the block `ν`: a zero object there gives a zero object.
* The two ends of a cup or cap of a strand have the labels `μ`, `μ*`, whatever the orientation.
* For `𝔰𝔩₃` and `ω₁` the two orientations of a cap have the left labels `ω₁` and `ω₁* = ω₂`:
  their boxes carry the sequences of these labels, their shifts are both `(2)[-2]`.
* Cups and caps send the zero object to zero, so the constant functors at the ground field are
  neither.
* Below the empty sequence there is a functor of every cup, whatever the labels and the letters.
* For the trivial colour there is a functor of the cap, and it takes the ground field to a
  nonzero object with cohomology in homological and internal degree `0`.
* A cap with two fundamental ends sends the projective module of the arrangement with the strand
  between the ends to a nonzero object in homological degree `0`, where the cup has `1`: a cap is
  not shifted like the cup; that part is a line. Such a cap exists.
* With other red strands on either side, a cap takes the black strand between its ends to a line
  in bidegree `(0, 0)` and the black strand in any other place to zero.
* A cup and then the cap on the same ends send the ground field to two lines, the unknot's.
* A cup and then a cap beside it, as in the S-move, send the ground field to a line in bidegree
  `(0, 0)`.
* Cups and caps exist at every place of every sequence if the blocks have resolutions in `C↑`, as
  they have in finite type. The cup of the S-move exists for `𝔰𝔩₂` without this assumption.
* For two fundamental ends of `𝔰𝔩₂`, or any one letter, the cup sends the ground field to a
  nonzero object: its cohomology between the red strands is nonzero in homological degree `1` and
  internal degree `-D d_i`, the shift by `(2⟨μ, ρ⟩)[-2ρ^∨(μ)] = (d_i)[-1]`, and it is zero in
  the other homological degrees and below that internal degree.
* For `𝔰𝔩₂` and weight `2` the cup sends the ground field to a nonzero object in homological
  degree `2` and internal degree `-3D`, the box adding `-D` to the shift by `(2)[-2]`.
* With no other red strands the cup sends the ground field to `L_λ(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`, and the
  cap is the evaluation.
* For the vector representation of `𝔰𝔩_(n + 1)`, along any reduced word of the longest element, the
  cup is the coevaluation and sends the ground field to a line with strands of `n` colours.
* There the cap is the left adjoint of the cup with the shift `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`.
* If both ends are labelled `1` the cup is left adjoint to the cap with the shift
  `(2⟨μ, ρ⟩)[-2ρ^∨(μ)]`, so the cap is the right adjoint `RHom(K, -)` with the opposite shift.
* For `𝔰𝔩₂` and weight `2` the cup has no right adjoint: `RHom` out of its bimodule leaves `𝒱`.
* The cups and the caps are the same for all reduced words of the longest element, whatever the
  colour.
-/

namespace FoamCat.WebsterCupsSanity

universe u v

open CategoryTheory Limits KLR KLR.CupCap QuantumGroup Webster

section Orientations

/-- Property. The ends of the cup or cap of a strand are labelled `μ`, `μ*` in both orientations. -/
theorem labels_succ_eq_dualWeight {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {w : List I} (hw : C.IsLongestWord w) {n : ℕ} {r : Fin (n + 2) → (I → ℕ) × Bool}
    {j : Fin (n + 1)} (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    labels C w r j.succ = dualWeight C w (labels C w r j.castSucc) :=
  FloerLinks.Webster.labels_arc hw h

/-- A reduced word of the longest element of `𝔰𝔩₃`. -/
abbrev wordSl3 : List (Fin 2) :=
  [0, 1, 0]

/-- The labels of the ends of a cup or cap coloured `ω₁` of `𝔰𝔩₃`, in its two orientations. -/
abbrev endsSl3 (b : Bool) : Fin 2 → Fin 2 → ℕ :=
  labels (CartanDatum.typeA 2) wordSl3 ![(![1, 0], b), (![1, 0], !b)]

/-- The two orientations of a strand coloured `ω₁` of `𝔰𝔩₃` at a cup or cap: the right label is
the dual of the left one in both, the sequences of the boxes are those of `ω₁` and of `ω₂`, and
the two shifts agree. -/
theorem orientations_sl3 :
    endsSl3 true 0 = ![1, 0] ∧ endsSl3 false 0 = ![0, 1] ∧
      (∀ b, dualWeight (CartanDatum.typeA 2) wordSl3 (endsSl3 b 0) = endsSl3 b 1) ∧
      extremalSequence (CartanDatum.typeA 2) wordSl3 (fun i => (endsSl3 true 0 i : ℤ)) =
        [(0, 1), (1, 1), (0, 0)] ∧
      extremalSequence (CartanDatum.typeA 2) wordSl3 (fun i => (endsSl3 false 0 i : ℤ)) =
        [(0, 0), (1, 1), (0, 1)] ∧
      ∀ b, twoRho (CartanDatum.typeA 2) wordSl3 (endsSl3 b 0) = 2 ∧
        twoRhoCheck (CartanDatum.typeA 2) wordSl3 (endsSl3 b 0) = 2 := by
  decide

end Orientations

section Functors

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} {k : Type v}
  [Field k] {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}

omit [Fintype I] in
/-- The block `ν` after a cap only reads the block `ν + i^μ` before it. -/
theorem isZero_of_isCap {Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}
    (h : IsCap C D Q w lamPlus j Φ) (X : Cat C Q D lamPlus) (ν : Multiset I)
    (hX : IsZero (X (ν + capContent C w lamPlus j))) : IsZero ((Φ.obj X) ν) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h ν
  exact (isZero_of_isDerivedTensor hK hX).of_iso (e.app X)

omit [Fintype I] in
/-- The block `ν + i^μ` after a cup only reads the block `ν` before it. -/
theorem isZero_of_isCup {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) (X : Cat C Q D (lamPlus ∘ gapSkip j)) (ν : Multiset I)
    (hX : IsZero (X ν)) : IsZero ((Φ.obj X) (ν + capContent C w lamPlus j)) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h.1 ν
  exact (isZero_shift C Q D _ _ _ _ (isZero_of_isDerivedTensor hK hX)).of_iso (e.app X)

omit [Fintype I] in
/-- A cup sends the zero family to zero in every block. -/
theorem isZero_of_isCup_zero {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) (μ : Multiset I) :
    IsZero ((Φ.obj (zeroObj C Q D _)) μ) := by
  by_cases hle : capContent C w lamPlus j ≤ μ
  · have := isZero_of_isCup h (zeroObj C Q D _) (μ - capContent C w lamPlus j)
      (isZero_zeroObj C Q D _ _)
    rwa [tsub_add_cancel_of_le hle] at this
  · exact h.2 μ hle _

omit [Fintype I] in
/-- Non-example. A constant functor at the ground field is not that of a cap. -/
theorem not_isCap_const :
    ¬ IsCap C D Q w lamPlus j
      ((Functor.const _).obj (unitObj C Q D (lamPlus ∘ gapSkip j))) := fun h =>
  not_isZero_unitObj C Q D _
    (isZero_of_isCap h (zeroObj C Q D _) 0 (isZero_zeroObj C Q D _ _))

omit [Fintype I] in
/-- Non-example. A constant functor at the ground field is not that of a cup. -/
theorem not_isCup_const :
    ¬ IsCup C D Q w lamPlus j ((Functor.const _).obj (unitObj C Q D lamPlus)) := fun h =>
  not_isZero_unitObj C Q D _ (isZero_of_isCup_zero h 0)

omit [Fintype I] in
/-- The functors of a cap are isomorphic. -/
theorem nonempty_iso_of_isCap {Φ Φ' : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}
    (h : IsCap C D Q w lamPlus j Φ) (h' : IsCap C D Q w lamPlus j Φ') : Nonempty (Φ ≅ Φ') := by
  have e : ∀ ν, Nonempty (Φ ⋙ Pi.eval _ ν ≅ Φ' ⋙ Pi.eval _ ν) := fun ν => by
    obtain ⟨K, ⟨_, α, hα⟩, ⟨eK⟩⟩ := h ν
    obtain ⟨K', ⟨_, α', hα'⟩, ⟨eK'⟩⟩ := h' ν
    exact ⟨eK ≪≫ Functor.isoWhiskerLeft _ (Functor.leftDerivedUnique (LF := K) (LF' := K')
      (α := α) (α'₂ := α') (W := scaledQuasiIso C Q D lamPlus _)) ≪≫ eK'.symm⟩
  exact ⟨NatIso.ofComponents (fun X => Pi.isoMk fun ν => (e ν).some.app X) fun f =>
    funext fun ν => (e ν).some.hom.naturality f⟩

omit [Fintype I] in
/-- The functors of a cup are isomorphic. -/
theorem nonempty_iso_of_isCup {Φ Φ' : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) (h' : IsCup C D Q w lamPlus j Φ') : Nonempty (Φ ≅ Φ') := by
  have e : ∀ μ, Nonempty (Φ ⋙ Pi.eval _ μ ≅ Φ' ⋙ Pi.eval _ μ) := fun μ => by
    by_cases hle : capContent C w lamPlus j ≤ μ
    · obtain ⟨K, ⟨_, α, hα⟩, ⟨eK⟩⟩ := h.1 (μ - capContent C w lamPlus j)
      obtain ⟨K', ⟨_, α', hα'⟩, ⟨eK'⟩⟩ := h'.1 (μ - capContent C w lamPlus j)
      rw [← tsub_add_cancel_of_le hle]
      exact ⟨eK ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
        (Functor.leftDerivedUnique (LF := K) (LF' := K') (α := α) (α'₂ := α')
          (W := scaledQuasiIso C Q D (lamPlus ∘ gapSkip j) _)) _) ≪≫ eK'.symm⟩
    · exact ⟨NatIso.ofComponents (fun X => (h.2 μ hle X).iso (h'.2 μ hle X))
        fun {X Y} f => (h.2 μ hle X).eq_of_src _ _⟩
  exact ⟨NatIso.ofComponents (fun X => Pi.isoMk fun μ => (e μ).some.app X) fun f =>
    funext fun μ => (e μ).some.hom.naturality f⟩

end Functors

section Empty

open StendhalTriple (onePos)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} {k : Type v}
  [Field k] {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- Example. A cup below the empty sequence: the tensor products with its bimodules, shifted. -/
theorem isCup_emptyCup (w : List I) (lamPlus : Fin 2 → I → ℕ) :
    IsCup C D Q w lamPlus (0 : Fin 1) (emptyCup C D Q w lamPlus
      (D * twoRho C w (lamPlus (Fin.castSucc (0 : Fin 1))))
      (-(twoRhoCheck C w (lamPlus (Fin.castSucc (0 : Fin 1))) : ℤ))) :=
  ⟨fun ν => ⟨_, isDerivedTensor_emptyCupBlock C D Q w lamPlus ν,
    ⟨eqToIso (emptyCup_comp_eval C D Q w lamPlus _ _ ν)⟩⟩,
    fun _ hμ X => isZero_emptyCup C D Q w lamPlus _ _ hμ X⟩

omit [Fintype I] in
/-- The cup with fundamental labels at both ends sends the ground field to the tensor product with
its bimodule, with the shift `(d_i)[-1]`. -/
theorem nonempty_iso_isCup_fundamental {i : I}
    {Φ : Cat C Q D ((fundamentalEnds (I := I)) ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D fundamentalEnds}
    (h : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ) :
    Nonempty ((Φ.obj (unitObj C Q D _))
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q (D * C.d i : ℤ) (-1))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h.1 0
  have ha : (D * twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ) =
      (D * C.d i : ℤ) := by
    simp [twoRho, extremalSequence, fundamentalEnds]
  have ht : (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ)) =
      -1 := by
    simp [twoRhoCheck, extremalSequence, fundamentalEnds]
  obtain ⟨f⟩ := nonempty_iso_shift_unitObj C D i Q hK
    (D * twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))))
    (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ))
  exact ⟨e.app (unitObj C Q D _) ≪≫ f ≪≫ eqToIso (by rw [ha, ht])⟩

omit [Fintype I] in
/-- Example. The value of the cup with the fundamental labels at both ends at the ground field:
nonzero, in homological degree `1` only, and there in internal degree `-D d_i` between the red
strands. -/
theorem cohomology_isCup_fundamental {i : I}
    {Φ : Cat C Q D ((fundamentalEnds (I := I)) ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D fundamentalEnds}
    (h : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ) :
    ¬ IsZero ((cohomology C Q D fundamentalEnds (onePos fundamentalEnds i 1) 1
        (-(D * C.d i : ℤ))).obj ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) ∧
      ∀ (p : ℤ), p ≠ 1 → ∀ (j : ℤ) (s : StendhalTriple fundamentalEnds ({i} : Multiset I)),
        IsZero ((cohomology C Q D fundamentalEnds s p j).obj
          ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) := by
  obtain ⟨g⟩ := nonempty_iso_isCup_fundamental h
  exact ⟨fun hz => not_isZero_cohomology_shift_fundamental C D i Q _ _ 1 (by norm_num)
    (hz.of_iso ((cohomology C Q D fundamentalEnds _ 1 _).mapIso g).symm),
    fun p hp j s => (isZero_cohomology_shift_fundamental C D i Q _ _ p j (by omega) s).of_iso
      ((cohomology C Q D fundamentalEnds _ p j).mapIso g)⟩

omit [Fintype I] in
/-- Example. Below internal degree `-D d_i` the cup with the fundamental labels has nothing at the
ground field, so the internal shift is no larger than `2⟨μ, ρ⟩ = d_i`. -/
theorem isZero_cohomology_isCup_fundamental_below {i : I}
    {Φ : Cat C Q D ((fundamentalEnds (I := I)) ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D fundamentalEnds}
    (h : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ) (p : ℤ) {j : ℤ}
    (hj : j < -(D * C.d i : ℤ))
    (s : StendhalTriple (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))) :
    IsZero ((cohomology C Q D fundamentalEnds s p j).obj ((Φ.obj (unitObj C Q D _))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)))) :=
  KhovanovStudies.WebsterCupValue.isZero_cohomology_isCup_fundamental_of_lt C D Q i h p hj s

omit [Fintype I] in
/-- Example. A cap of the trivial colour: the tensor products with its bimodules. -/
theorem isCap_trivialCap (i : I) :
    IsCap C D Q [i] trivialEnds (0 : Fin 1) (trivialCap C D Q i) :=
  fun ν => ⟨_, isDerivedTensor_trivialCapBlock C D Q i ν, ⟨Iso.refl _⟩⟩

omit [Fintype I] in
/-- Example. The value of the cap of the trivial colour at the ground field: nonzero, in
homological degree `0` only, and there in internal degree `0`. -/
theorem cohomology_isCap_trivial {i : I}
    {Φ : Cat C Q D (trivialEnds (I := I)) ⥤ Cat C Q D (trivialEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] trivialEnds (0 : Fin 1) Φ)
    (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ¬ IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) ∧
      ∀ (p : ℤ), p ≠ 0 → ∀ j : ℤ,
        IsZero ((cohomology C Q D _ s p j).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h 0
  obtain ⟨f⟩ := nonempty_iso_trivialUnit C D i Q hK
  let g := e.app (unitObj C Q D _) ≪≫ f
  exact ⟨fun hz => not_isZero_cohomology_trivialTensor C D i Q s
    (hz.of_iso ((cohomology C Q D _ s 0 0).mapIso g).symm),
    fun p hp j => (isZero_cohomology_trivialTensor C D i Q hp j s).of_iso
      ((cohomology C Q D _ s p j).mapIso g)⟩

end Empty

section Evaluation

open KhovanovStudies.WebsterCapValue (middleProjective)

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- Example. The value of a cap with two fundamental ends at the projective module of the middle
arrangement: nonzero in homological and internal degree `0`, and zero in every other bidegree. -/
theorem cohomology_isCap_middle {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ) {X : Cat C Q D (fundamentalEnds (I := I))}
    (hX : X ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) =
      middleProjective C D Q i)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj X) (0 : Multiset I))) ∧
      ∀ p j : ℤ, p ≠ 0 ∨ j ≠ 0 →
        IsZero ((cohomology C Q D _ s p j).obj ((Φ.obj X) (0 : Multiset I))) :=
  ⟨(KhovanovStudies.WebsterCapValue.cohomology_isCap_fundamental C D Q i h hX s).1,
    fun _ _ hpj => KhovanovStudies.WebsterCapValue.isZero_cohomology_isCap_fundamental C D Q i h hX s
      hpj⟩

omit [Fintype I] in
/-- Example. A functor of the cap with two fundamental ends exists and is not zero: some object
has an image with cohomology in homological and internal degree `0`. -/
theorem exists_isCap_middle (i : I)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ∃ (Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
        Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1)))
      (X : Cat C Q D (fundamentalEnds (I := I))),
      IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ ∧
        ¬IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj X) (0 : Multiset I))) :=
  KhovanovStudies.WebsterCapValue.exists_isCap_fundamental C D Q i s

omit [Fintype I] in
/-- Value. At the projective module of the middle arrangement the cap is a line in bidegree
`(0, 0)`, as the evaluation `V ⊗ V* → k` of the vectors at the two ends is a scalar. -/
theorem finrank_cohomology_isCap_middle {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ) {X : Cat C Q D (fundamentalEnds (I := I))}
    (hX : X ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) =
      middleProjective C D Q i)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    Module.finrank k ((cohomology C Q D _ s 0 0).obj ((Φ.obj X) (0 : Multiset I))) = 1 :=
  KhovanovStudies.WebsterCapValue.finrank_cohomology_isCap_fundamental C D Q i h hX s

end Evaluation

section Beside

open KhovanovStudies.WebsterCapBeside (allOnes positionProjective)

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D] [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {l : ℕ}

omit [Fintype I] in
/-- Value. A cap in the places `j`, `j + 1` of `l + 2` red strands labelled `1` sends the projective
module of a black strand with `p` red ones on its left to a line in bidegree `(0, 0)` if
`p = j + 1`, so that it stands between the ends, and to zero in every other case. -/
theorem finrank_cohomology_isCap_beside {i : I} {j : Fin (l + 1)}
    {Φ : Cat C Q D (allOnes (I := I) l) ⥤ Cat C Q D (allOnes l ∘ gapSkip j)}
    (h : IsCap C D Q [i] (allOnes l) j Φ) {p : ℕ} (hp : p ≤ l + 2)
    {X : Cat C Q D (allOnes (I := I) l)}
    (hX : X ((0 : Multiset I) + capContent C [i] (allOnes l) j) = positionProjective C D Q i j p)
    (s : StendhalTriple (allOnes (I := I) l ∘ gapSkip j) (0 : Multiset I)) (n d : ℤ) :
    Module.finrank k ((cohomology C Q D _ s n d).obj ((Φ.obj X) (0 : Multiset I))) =
      if n = 0 ∧ p = (j : ℕ) + 1 ∧ d = 0 then 1 else 0 :=
  KhovanovStudies.WebsterCapBeside.finrank_cohomology_isCap C D Q i j h hp hX s n d

omit [Fintype I] in
/-- Property. The S-move: a cup on the right of a strand labelled `1`, then the cap that joins that
strand with the left end of the cup, sends the ground field to a line in bidegree `(0, 0)`, as the
straight strand does, so the shifts of the cup undo those of the cap. -/
theorem finrank_cohomology_smove {i : I}
    {Φ : Cat C Q D (allOnes (I := I) 1 ∘ gapSkip (1 : Fin 2)) ⥤ Cat C Q D (allOnes (I := I) 1)}
    {Ψ : Cat C Q D (allOnes (I := I) 1) ⥤ Cat C Q D (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2))}
    (hΦ : IsCup C D Q [i] (allOnes (I := I) 1) (1 : Fin 2) Φ)
    (hΨ : IsCap C D Q [i] (allOnes (I := I) 1) (0 : Fin 2) Ψ)
    (s : StendhalTriple (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2)) (0 : Multiset I)) (n d : ℤ) :
    Module.finrank k ((cohomology C Q D _ s n d).obj
      ((Ψ.obj (Φ.obj (unitObj C Q D _))) (0 : Multiset I))) =
      if n = 0 ∧ d = 0 then 1 else 0 :=
  KhovanovStudies.WebsterSMove.finrank_cohomology_smove C D Q i hΦ hΨ s n d

omit [Fintype I] [NeZero D] in
/-- Value. A cup and then the cap on the same two ends labelled `1` send the ground field to two
lines, in the bidegrees `(1, -D d_i)` and `(-1, D d_i)`: for `d_i = 1` the value `-(q + q⁻¹)` of
the unknot. -/
theorem finrank_cohomology_cup_cap {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D (fundamentalEnds (I := I))}
    {Ψ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (hΦ : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ)
    (hΨ : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Ψ)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
    (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ s p j).obj
        ((Ψ.obj (Φ.obj (unitObj C Q D _))) (0 : Multiset I))) =
      if p = 1 ∧ j = -(D * C.d i : ℤ) ∨ p = -1 ∧ j = (D * C.d i : ℤ) then 1 else 0 :=
  KhovanovStudies.WebsterDiagram.finrank_cohomology_of_isCup_isCap C D Q i rfl hΦ hΨ s p j

omit [Fintype I] [NeZero D] in
/-- Example. There are a cup and a cap with two ends labelled `1`, and one after the other they
send the ground field to the two lines of the unknot. The cup alone sends it to a module in
homological degree `1`, so the line in degree `-1` is a torsion group: the cap is derived. -/
theorem exists_isCup_isCap_unknot (i : I)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ∃ (Φ : Cat C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) ⥤
        Cat C Q D (fundamentalEnds (I := I)))
      (Ψ : Cat C Q D (fundamentalEnds (I := I)) ⥤
        Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))),
      IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ ∧
        IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Ψ ∧
        ∀ p j : ℤ, Module.finrank k ((cohomology C Q D _ s p j).obj
            ((Ψ.obj (Φ.obj (unitObj C Q D _))) (0 : Multiset I))) =
          if p = 1 ∧ j = -(D * C.d i : ℤ) ∨ p = -1 ∧ j = (D * C.d i : ℤ) then 1 else 0 := by
  obtain ⟨Ψ, _, hΨ, -⟩ := exists_isCap_middle (C := C) (D := D) (Q := Q) i s
  exact ⟨_, Ψ, isCup_emptyCup [i] fundamentalEnds, hΨ,
    finrank_cohomology_cup_cap (isCup_emptyCup [i] fundamentalEnds) hΨ s⟩

end Beside

section Existence

open FloerLinks.Webster (HasUpperResolutions exists_isDerivedTensor
  hasFiniteGlobalDimension_of_isSemisimpleRing hasUpperResolutions_of_hasFiniteGlobalDimension)
open KhovanovStudies.WebsterCapBeside (allOnes)

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}

omit [Fintype I] in
/-- Example. There is a functor of every cap, with any strands beside it, if the blocks of `λ⁺` have
resolutions in `C↑`, as they have in finite type. -/
theorem exists_isCap_of_hasUpperResolutions
    (h : ∀ ν : Multiset I, HasUpperResolutions C Q D lamPlus (ν + capContent C w lamPlus j)) :
    ∃ Φ, IsCap C D Q w lamPlus j Φ := by
  have := finite_capBimodule C D Q w lamPlus j
  choose K hK using fun ν => exists_isDerivedTensor C Q D (h ν) (capBimodule C Q D w lamPlus j ν)
  exact ⟨Functor.pi' fun ν => Pi.eval _ (ν + capContent C w lamPlus j) ⋙ K ν,
    fun ν => ⟨K ν, hK ν, ⟨Iso.refl _⟩⟩⟩

omit [Fintype I] in
/-- Example. There is a functor of every cup, with any strands beside it, if the blocks of `λ` have
resolutions in `C↑`, as they have in finite type. -/
theorem exists_isCup_of_hasUpperResolutions
    (h : ∀ ν : Multiset I, HasUpperResolutions C Q D (lamPlus ∘ gapSkip j) ν) :
    ∃ Φ, IsCup C D Q w lamPlus j Φ := by
  have := finite_cupBimodule C D Q w lamPlus j
  choose K hK using fun ν => exists_isDerivedTensor C Q D (h ν) (cupBimodule C Q D w lamPlus j ν)
  let F : ∀ ν, Cat C Q D (lamPlus ∘ gapSkip j) ⥤
      ScaledDerivedCategory C Q D lamPlus (ν + capContent C w lamPlus j) := fun ν =>
    Pi.eval _ ν ⋙ K ν ⋙ shift C Q D lamPlus _ (D * twoRho C w (lamPlus j.castSucc))
      (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ))
  have key : ∀ μ : Multiset I, ∃ G : Cat C Q D (lamPlus ∘ gapSkip j) ⥤
      ScaledDerivedCategory C Q D lamPlus μ,
      (∀ ν (e : μ = ν + capContent C w lamPlus j), e ▸ G = F ν) ∧
        (¬capContent C w lamPlus j ≤ μ → ∀ X, IsZero (G.obj X)) := fun μ => by
    by_cases hμ : capContent C w lamPlus j ≤ μ
    · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C w lamPlus j :=
        ⟨_, (tsub_add_cancel_of_le hμ).symm⟩
      refine ⟨F ν, fun ν' e => ?_, fun h' => absurd hμ h'⟩
      obtain rfl := add_right_cancel e
      rfl
    · exact ⟨(Functor.const _).obj (zeroObj C Q D lamPlus μ), fun ν e =>
        absurd (e ▸ Multiset.le_add_left _ _) hμ, fun _ X => isZero_zeroObj C Q D lamPlus μ⟩
  choose G hG hG0 using key
  exact ⟨Functor.pi' G, fun ν => ⟨K ν, hK ν, ⟨eqToIso (hG _ ν rfl)⟩⟩, fun μ hμ X => hG0 μ hμ X⟩

omit [Fintype I] in
/-- Example. For `𝔰𝔩₂` there is a functor of the cup on the right of a strand labelled `1`, the
first half of the S-move: the blocks of that strand are the ground field or zero. -/
theorem exists_isCup_beside [Subsingleton I] [NeZero D] (i : I) :
    ∃ Φ, IsCup C D Q [i] (allOnes (I := I) 1) (1 : Fin 2) Φ := by
  refine exists_isCup_of_hasUpperResolutions fun ν => ?_
  let ls : Fin 1 → I → ℕ := allOnes 1 ∘ gapSkip (1 : Fin 2)
  rcases lt_or_ge (Multiset.card ν) 2 with hν | hν
  · obtain hν | hν : Multiset.card ν = 0 ∨ Multiset.card ν = 1 := by omega
    · obtain rfl := Multiset.card_eq_zero.1 hν
      have := (RingEquiv.ofBijective (algebraMap k _)
        (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).isSemisimpleRing
      exact hasUpperResolutions_of_hasFiniteGlobalDimension
        (hasFiniteGlobalDimension_of_isSemisimpleRing _)
    · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.1 hν
      exact KhovanovStudies.WebsterDerived.hasUpperResolutions_oneBlack i fun _ => le_rfl
  · have := TensorProductAlgebra.subsingleton_of_two_le (Q := Q) ls (fun _ => le_rfl) hν
    exact hasUpperResolutions_of_hasFiniteGlobalDimension
      (hasFiniteGlobalDimension_of_isSemisimpleRing _)

end Existence

section WeightTwo

open WebsterCoevaluationSanity (endsTwo one_notMem_capSpan_two)

/-- Example. For `𝔰𝔩₂` and weight `2` at both ends the cup sends the ground field to an object
with cohomology in homological degree `2` and internal degree `-3D`. -/
theorem cohomology_isCup_two {k : Type} [Field k] {P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k}
    {D : ℕ} [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)]
    {Φ : Cat (CartanDatum.typeA 1) P D (endsTwo ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA 1) P D endsTwo}
    (h : IsCup (CartanDatum.typeA 1) D P [0] endsTwo (0 : Fin 1) Φ) :
    ∃ s : StendhalTriple endsTwo ((0 : Multiset (Fin 1)) +
        capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)),
      ¬ IsZero ((cohomology (CartanDatum.typeA 1) P D endsTwo s 2 (-3 * D : ℤ)).obj
        ((Φ.obj (unitObj (CartanDatum.typeA 1) P D _)) ((0 : Multiset (Fin 1)) +
          capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)))) := by
  have h1 : twoRhoCheck (CartanDatum.typeA 1) [0] (endsTwo (Fin.castSucc (0 : Fin 1))) = 2 := by
    decide
  have h2 : CupCap.twoRho (CartanDatum.typeA 1) [0] (endsTwo (Fin.castSucc (0 : Fin 1))) = 2 := by
    decide
  have h3 : boxShift (CartanDatum.typeA 1) [0] (endsTwo (Fin.castSucc (0 : Fin 1))) = 1 := by
    decide
  obtain ⟨s, hs⟩ := KhovanovStudies.WebsterCupValue.exists_not_isZero_cohomology_isCup
    (CartanDatum.typeA 1) D [0] P endsTwo h (one_notMem_capSpan_two P D)
  refine ⟨s, fun hz => hs ?_⟩
  convert hz using 4
  · exact_mod_cast h1
  · rw [h2, h3]; push_cast; ring

/-- Example. In the other homological degrees this object has no cohomology. -/
theorem isZero_cohomology_isCup_two {k : Type} [Field k]
    {P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k} {D : ℕ}
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)]
    {Φ : Cat (CartanDatum.typeA 1) P D (endsTwo ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA 1) P D endsTwo}
    (h : IsCup (CartanDatum.typeA 1) D P [0] endsTwo (0 : Fin 1) Φ) {p : ℤ} (hp : p ≠ 2) (j : ℤ)
    (s : StendhalTriple endsTwo ((0 : Multiset (Fin 1)) +
      capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1))) :
    IsZero ((cohomology (CartanDatum.typeA 1) P D endsTwo s p j).obj
      ((Φ.obj (unitObj (CartanDatum.typeA 1) P D _)) ((0 : Multiset (Fin 1)) +
        capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)))) := by
  have h1 : twoRhoCheck (CartanDatum.typeA 1) [0] (endsTwo (Fin.castSucc (0 : Fin 1))) = 2 := by
    decide
  exact KhovanovStudies.WebsterCupValue.isZero_cohomology_isCup
    (CartanDatum.typeA 1) D [0] P endsTwo h (by rw [h1]; exact_mod_cast hp) j s

/-- Non-example. For `𝔰𝔩₂` and weight `2` at both ends the cup has no right adjoint `𝒱^λ ⥤ 𝒱^∅`, so
the cap is not one either, with any shift. -/
theorem isEmpty_adjunction_two {k : Type v} [Field k] {P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k}
    {D : ℕ} [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)]
    {Φ : Cat (CartanDatum.typeA 1) P D (endsTwo ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA 1) P D endsTwo}
    (h : IsCup (CartanDatum.typeA 1) D P [0] endsTwo (0 : Fin 1) Φ)
    (R : Cat (CartanDatum.typeA 1) P D endsTwo ⥤
      Cat (CartanDatum.typeA 1) P D (endsTwo ∘ gapSkip (0 : Fin 1))) : IsEmpty (Φ ⊣ R) :=
  ⟨fun a => by
    obtain ⟨n, hn⟩ := FurtherNotions.WebsterAdjoint.exists_hasProjectiveDimensionLT_of_adjunction h a
    exact FurtherNotions.WebsterTwoTwo.not_hasProjectiveDimensionLT (by decide) n hn⟩

end WeightTwo

section EmptyRow

open FloerLinks.Webster (HasUpperResolutions castBlock pairObj)
open ShortProofs.WebsterClass (moduleObject)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} {k : Type v}
  [Field k] {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {lam : I → ℕ}

omit [Fintype I] in
/-- Value. A cup with no strand outside it sends the ground field to the module `L_λ` of its ends,
with the shift `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`. -/
theorem nonempty_iso_isCup_unitObj {mu : I → ℕ}
    {Φ : Cat C Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ![lam, mu]}
    (h : IsCup C D Q w ![lam, mu] (0 : Fin 1) Φ) :
    Nonempty (Φ.obj (unitObj C Q D _) ≅ (shiftAll C Q D ![lam, mu] (D * twoRho C w lam)
      (-(twoRhoCheck C w lam : ℤ))).obj
        (moduleObject C Q D ![lam, mu] (pairObj C D Q w lam mu))) :=
  FurtherTheory.WebsterCups.nonempty_iso_isCup_unitObj C D Q w h

/-- Comparison. A cap with no strand outside it is the evaluation, given resolutions in `C↑` of
the modules over the block before it. -/
theorem exists_isEvaluationFunctor_of_isCap
    (hres : HasUpperResolutions C Q D ![dualWeight C w lam, lam]
      (content C w (dualWeight C w lam)))
    {Φ : Cat C Q D ![dualWeight C w lam, lam] ⥤
      Cat C Q D (![dualWeight C w lam, lam] ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q w ![dualWeight C w lam, lam] (0 : Fin 1) Φ) :
    ∃ E, IsEvaluationFunctor C Q D w lam E ∧
      Nonempty (Φ ⋙ Pi.eval _ (0 : Multiset I) ⋙ castBlock C Q D
            (Subsingleton.elim (![dualWeight C w lam, lam] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
            (rfl : (0 : Multiset I) = 0) ≅
        Pi.eval _ (content C w (dualWeight C w lam)) ⋙ E) :=
  FurtherTheory.WebsterCups.exists_isEvaluationFunctor_of_isCap hres h

/-- Comparison. For the vector representation of `𝔰𝔩₂`, the case `λ = 1`, the cap is the
evaluation. -/
theorem exists_isEvaluationFunctor_of_isCap_sl2 {k : Type} [Field k] {A : CartanDatum (Fin 1)}
    (hA : A = CartanDatum.typeA 1) {w : List (Fin 1)} (hw : w = [0])
    {P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials A P)]
    {Φ : Cat A P D ![dualWeight A w 1, 1] ⥤
      Cat A P D (![dualWeight A w 1, 1] ∘ gapSkip (0 : Fin 1))}
    (h : IsCap A D P w ![dualWeight A w 1, 1] (0 : Fin 1) Φ) :
    ∃ E, IsEvaluationFunctor A P D w 1 E ∧
      Nonempty (Φ ⋙ Pi.eval _ (0 : Multiset (Fin 1)) ⋙ castBlock A P D
            (Subsingleton.elim (![dualWeight A w 1, 1] ∘ gapSkip (0 : Fin 1)) Fin.elim0)
            (rfl : (0 : Multiset (Fin 1)) = 0) ≅
        Pi.eval _ (content A w (dualWeight A w 1)) ⋙ E) := by
  subst hA hw
  refine exists_isEvaluationFunctor_of_isCap ?_ h
  rw [show dualWeight (CartanDatum.typeA 1) [0] 1 = fun _ => 1 by decide]
  exact KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds P 0

end EmptyRow

section Vector

open FloerLinks.Webster (HasUpperResolutions castBlock)

variable {n D : ℕ} {k : Type v} [Field k] {Q : Fin n → Fin n → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials (CartanDatum.typeA n) Q)] {w : List (Fin n)} {lam : Fin n → ℕ}

/-- Value. For the vector representation of `𝔰𝔩_(n + 1)`, with the highest weights `ω₁` and
`ω_n` on the two ends, and any reduced word of the longest element, the cup sends the ground field
to a line: in homological degree `n` and internal degree `-n D`, with strands of the colours
`0, …, n - 1` in this order between the ends. -/
theorem finrank_cohomology_isCup_vector (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) {mu : Fin n → ℕ}
    (hmu : ∀ i, mu i = if (i : ℕ) + 1 = n then 1 else 0)
    {Φ : Cat (CartanDatum.typeA n) Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA n) Q D ![lam, mu]}
    (h : IsCup (CartanDatum.typeA n) D Q w ![lam, mu] (0 : Fin 1) Φ)
    (s : StendhalTriple ![lam, mu] (content (CartanDatum.typeA n) w lam)) (p d : ℤ) :
    Module.finrank k ((cohomology (CartanDatum.typeA n) Q D ![lam, mu] s p d).obj
        (Φ.obj (unitObj (CartanDatum.typeA n) Q D _) (content (CartanDatum.typeA n) w lam))) =
      if p = n ∧ d = -(D * n) ∧ (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = n ∧
        ∀ a, (s.seq.1 a : ℕ) = a then 1 else 0 :=
  FurtherTheory.WebsterCups.finrank_cohomology_isCup_vector hw hlam
    (fun i hi => by rw [hmu, if_pos hi]) h s p d

/-- Comparison. For the vector representation of `𝔰𝔩_(n + 1)` and any reduced word of the longest
element the cup is the coevaluation. -/
theorem nonempty_iso_coevaluationFunctor_of_isCup (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0)
    {Φ : Cat (CartanDatum.typeA n) Q D
        (![lam, dualWeight (CartanDatum.typeA n) w lam] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA n) Q D ![lam, dualWeight (CartanDatum.typeA n) w lam]}
    (h : IsCup (CartanDatum.typeA n) D Q w ![lam, dualWeight (CartanDatum.typeA n) w lam]
      (0 : Fin 1) Φ) :
    Nonempty (Φ ⋙ Pi.eval _ (content (CartanDatum.typeA n) w lam) ≅
      Pi.eval _ (0 : Multiset (Fin n)) ⋙ castBlock (CartanDatum.typeA n) Q D
          (Subsingleton.elim (![lam, dualWeight (CartanDatum.typeA n) w lam] ∘
            gapSkip (0 : Fin 1)) Fin.elim0)
          (rfl : (0 : Multiset (Fin n)) = 0) ⋙
        coevaluationFunctor (CartanDatum.typeA n) Q D w lam) :=
  FurtherTheory.WebsterCups.nonempty_iso_coevaluationFunctor_vector hw hlam h

/-- Comparison. For the vector representation of `𝔰𝔩_(n + 1)`, with the highest weights `ω₁` and
`ω_n` on the two ends, the cap is `T(2⟨λ, ρ⟩)[-2ρ^∨(λ)]` for the left adjoint `T` of the cup, given
resolutions in `C↑` of the modules over the block between them. -/
theorem exists_leftAdjoint_of_isCap (hw : (CartanDatum.typeA n).IsLongestWord w)
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) {mu : Fin n → ℕ}
    (hmu : ∀ i, mu i = if (i : ℕ) + 1 = n then 1 else 0)
    (hres : HasUpperResolutions (CartanDatum.typeA n) Q D ![lam, mu]
      (content (CartanDatum.typeA n) w lam))
    {Φ : Cat (CartanDatum.typeA n) Q D (![lam, mu] ∘ gapSkip (0 : Fin 1)) ⥤
      Cat (CartanDatum.typeA n) Q D ![lam, mu]}
    (hΦ : IsCup (CartanDatum.typeA n) D Q w ![lam, mu] (0 : Fin 1) Φ)
    {Ψ : Cat (CartanDatum.typeA n) Q D ![lam, mu] ⥤
      Cat (CartanDatum.typeA n) Q D (![lam, mu] ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap (CartanDatum.typeA n) D Q w ![lam, mu] (0 : Fin 1) Ψ) :
    ∃ T, Nonempty (T ⊣ Φ) ∧ Nonempty (Ψ ≅ T ⋙ shiftAll (CartanDatum.typeA n) Q D _
      (D * CupCap.twoRho (CartanDatum.typeA n) w lam)
      (-(twoRhoCheck (CartanDatum.typeA n) w lam : ℤ))) :=
  FurtherTheory.WebsterCups.exists_leftAdjoint_of_isCap_vector hw hlam hmu hres hΦ hΨ

end Vector

section SlTwo

variable {D : ℕ} {k : Type} [Field k] {P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)]
  {Φ : Cat (CartanDatum.typeA 1) P D (fundamentalEnds ∘ gapSkip (0 : Fin 1)) ⥤
    Cat (CartanDatum.typeA 1) P D fundamentalEnds}
  {Ψ : Cat (CartanDatum.typeA 1) P D fundamentalEnds ⥤
    Cat (CartanDatum.typeA 1) P D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}

/-- Comparison. For `𝔰𝔩₂` and ends labelled `1` the cap is `T(1)[-1]` for the left adjoint `T` of
the cup. -/
theorem exists_leftAdjoint_of_isCap_sl2
    (hΦ : IsCup (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Φ)
    (hΨ : IsCap (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Ψ) :
    ∃ T, Nonempty (T ⊣ Φ) ∧
      Nonempty (Ψ ≅ T ⋙ shiftAll (CartanDatum.typeA 1) P D _ D (-1)) :=
  FurtherTheory.WebsterCups.exists_leftAdjoint_of_isCap_sl2 hΦ hΨ

/-- Comparison. For `𝔰𝔩₂` and ends labelled `1` the cap is `R(-1)[1]` for the right adjoint `R` of
the cup. -/
theorem exists_rightAdjoint_of_isCap_sl2
    (hΦ : IsCup (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Φ)
    (hΨ : IsCap (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Ψ) :
    ∃ R, Nonempty (Φ ⊣ R) ∧
      Nonempty (Ψ ≅ R ⋙ shiftAll (CartanDatum.typeA 1) P D _ (-D) 1) := by
  have hd : (D * (CartanDatum.typeA 1).d 0 : ℤ) = D := mul_one _
  exact hd ▸ FurtherNotions.Webster.exists_rightAdjoint_of_isCap hΦ hΨ

/-- Non-example. With the opposite shift, `R(1)[-1]`, it is not the cap. -/
theorem isEmpty_iso_rightAdjoint_sl2
    (hΦ : IsCup (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Φ)
    (hΨ : IsCap (CartanDatum.typeA 1) D P [0] fundamentalEnds (0 : Fin 1) Ψ)
    {R : Cat (CartanDatum.typeA 1) P D fundamentalEnds ⥤
      Cat (CartanDatum.typeA 1) P D (fundamentalEnds ∘ gapSkip (0 : Fin 1))} (a : Φ ⊣ R) :
    IsEmpty (Ψ ≅ R ⋙ shiftAll (CartanDatum.typeA 1) P D _ D (-1)) := by
  have hd : (D * (CartanDatum.typeA 1).d 0 : ℤ) = D := mul_one _
  exact hd ▸ FurtherTheory.WebsterCups.isEmpty_iso_shift_rightAdjoint hΦ hΨ a

end SlTwo

section RightAdjoint

variable {I k : Type u} [DecidableEq I] {C : CartanDatum I} {D : ℕ} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]

/-- Comparison. If both ends are labelled `1` the cup is left adjoint to the cap followed by the
shift `(2⟨μ, ρ⟩)[-2ρ^∨(μ)] = (d_i)[-1]`: up to the shift the cap is `RHom(K, -)`. -/
theorem cup_adjoint_cap_shift {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D fundamentalEnds}
    (hΦ : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ)
    {Ψ : Cat C Q D (fundamentalEnds (I := I)) ⥤ Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (hΨ : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Ψ) :
    Nonempty (Φ ⊣ Ψ ⋙ shiftAll C Q D _ (D * C.d i) (-1)) :=
  FurtherNotions.Webster.nonempty_adjunction_isCup_isCap hΦ hΨ

/-- Non-example. With the right adjoint of the cup and the shift `(2⟨μ, ρ⟩)[-2ρ^∨(μ)] = (d_i)[-1]`
in the place of the cap the unknot would be two lines in the bidegrees `(1, -D d_i)` and
`(3, -3 D d_i)`, not `-(q + q⁻¹)`. -/
theorem finrank_cohomology_cup_rightAdjoint {i : I}
    {Φ : Cat C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D fundamentalEnds}
    (hΦ : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ)
    {R : Cat C Q D (fundamentalEnds (I := I)) ⥤ Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (a : Φ ⊣ R)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
    (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ s p j).obj
        ((R ⋙ shiftAll C Q D _ (D * C.d i) (-1)).obj (Φ.obj (unitObj C Q D _)) (0 : Multiset I))) =
      if p = 1 ∧ j = -(D * C.d i : ℤ) ∨ p = 3 ∧ j = -(3 * (D * C.d i) : ℤ) then 1 else 0 := by
  obtain ⟨Ψ, _, hΨ, -⟩ := KhovanovStudies.WebsterCapValue.exists_isCap_fundamental C D Q i s
  obtain ⟨b⟩ := FurtherNotions.Webster.nonempty_adjunction_isCup_isCap hΦ hΨ
  let X := Φ.obj (unitObj C Q D _)
  let e : R.obj X ≅ (Ψ ⋙ shiftAll C Q D _ (D * C.d i) (-1)).obj X := (a.rightAdjointUniq b).app X
  obtain ⟨f⟩ := FloerLinks.Webster.nonempty_cohomology_shift_iso C Q D _ s (D * C.d i) (-1) p j
    (R.obj X (0 : Multiset I))
  obtain ⟨g⟩ := FloerLinks.Webster.nonempty_cohomology_shift_iso C Q D _ s (D * C.d i) (-1)
    (p + -1) (j + D * C.d i) (Ψ.obj X (0 : Multiset I))
  have h := (f ≪≫ (cohomology C Q D _ s (p + -1) (j + D * C.d i)).mapIso
    ((Pi.eval _ (0 : Multiset I)).mapIso e) ≪≫ g).toLinearEquiv.finrank_eq
  refine h.trans ((finrank_cohomology_cup_cap hΦ hΨ s _ _).trans (if_congr ?_ rfl rfl))
  constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith

end RightAdjoint

section ReducedWords

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D l : ℕ} {k : Type v}
  [Field k] {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {w w' : List I} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}

/-- Property. The cups and the caps are the same for all reduced words of the longest element. -/
theorem isCup_isCap_iff_of_isLongestWord (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    (∀ Φ, IsCup C D Q w lamPlus j Φ ↔ IsCup C D Q w' lamPlus j Φ) ∧
      ∀ Ψ, IsCap C D Q w lamPlus j Ψ ↔ IsCap C D Q w' lamPlus j Ψ :=
  ⟨FurtherTheory.Webster.isCup_iff_of_isLongestWord hw hw',
    FurtherTheory.Webster.isCap_iff_of_isLongestWord hw hw'⟩

end ReducedWords

section LongestWords

open KLR KLR.CupCap QuantumGroup

/-- Property. The shift of a cup is the same for all reduced words of the longest element. -/
theorem cup_shift_eq_of_isLongestWord {J : Type*} [Fintype J] [DecidableEq J]
    {C₀ : CartanDatum J} {w₀ w₁ : List J} (hw : C₀.IsLongestWord w₀)
    (hw' : C₀.IsLongestWord w₁) (mu : J → ℕ) :
    CupCap.twoRho C₀ w₀ mu = CupCap.twoRho C₀ w₁ mu ∧
      twoRhoCheck C₀ w₀ mu = twoRhoCheck C₀ w₁ mu := by
  rw [twoRho_eq_sum_content, twoRho_eq_sum_content, twoRhoCheck_eq_card_content,
    twoRhoCheck_eq_card_content, content_eq_of_isLongestWord C₀ hw hw']
  exact ⟨rfl, rfl⟩

/-- Property. For a reduced word of the longest element the label on the right of a cap is a
dominant weight whose box has the same degree, and all such words give the same label, strands and
degree. -/
theorem cup_data_eq_of_isLongestWord {J : Type*} [Fintype J] [DecidableEq J]
    {C₀ : CartanDatum J} {w₀ w₁ : List J} (hw : C₀.IsLongestWord w₀)
    (hw' : C₀.IsLongestWord w₁) (mu : J → ℕ) :
    dualWeight C₀ w₀ mu = dualWeight C₀ w₁ mu ∧ content C₀ w₀ mu = content C₀ w₁ mu ∧
      boxShift C₀ w₀ mu = boxShift C₀ w₁ mu ∧
      boxShift C₀ w₀ (dualWeight C₀ w₀ mu) = boxShift C₀ w₁ mu :=
  ⟨dualWeight_eq_of_isLongestWord C₀ hw hw' mu, content_eq_of_isLongestWord C₀ hw hw' mu,
    FloerLinks.Webster.boxShift_eq_of_isLongestWord C₀ hw hw' mu,
    (FloerLinks.Webster.boxShift_dualWeight C₀ hw mu).trans
      (FloerLinks.Webster.boxShift_eq_of_isLongestWord C₀ hw hw' mu)⟩

end LongestWords

end FoamCat.WebsterCupsSanity
