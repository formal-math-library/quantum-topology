/-
Tests for disoriented Khovanov homology of link diagrams.
-/
import Canon.ClarkMorrisonWalker.Homology.Sanity
import Canon.ClarkMorrisonWalker.KhovanovHomology
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.PositiveCurlEquiv
import Canon.ClarkMorrisonWalker.MovieClass.Sanity
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.CurlRemoval
import Canon.ClarkMorrisonWalker.Surface.Sanity
import Canon.Lemmas.BarNatan.MovieMapDegree
import Canon.Lemmas.BarNatan.RelabelOfMap
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.ClarkMorrisonWalker.HomologyParts
import Canon.Lemmas.ClarkMorrisonWalker.KinkClass

/-!
# Tests for disoriented Khovanov homology of link diagrams

The homology of a round circle, and of the circle with a curl of either sign, is free of rank one
in the bidegrees `(0, 1)` and `(0, -1)` and zero in every other; the curl with a negative crossing
has a class in `(0, 1)`; for every diagram the homology in each height is the direct sum of its
parts, and another numbering of the crossings gives isomorphic ones; a movie induces at most one
family of maps, these compose and determine the map on the whole height; the movie without steps
induces the identity and not zero, and a birth maps that raise the quantum degree by one.
-/

namespace ClarkMorrisonWalker.KhovanovHomologyTest

open BarNatan CategoryTheory
open BarNatan.MovieSanity (loopKink)

/-- The Gaussian integers act on the field with two elements. -/
local instance : Algebra GaussianInt (ZMod 2) := gaussianModTwo.toAlgebra

/-- The round circle as a diagram without end points. -/
abbrev roundCircle (b : Bool) : OrientedTangleDiagram [] :=
  OrientedTangleDiagram.circles 1 fun _ => b

/-- Codes of link diagrams with the same darts, arcs and directions are equal. -/
theorem code_ext : ∀ {P Q : Σ P : Diagram.PD, P.Orientation}, ∀ hn : P.1.numCrossings = Q.1.numCrossings,
    P.1.loops = Q.1.loops →
    (∀ d, (P.1.edge d).map (Fin.cast hn) id = Q.1.edge (d.map (Fin.cast hn) id)) →
    (∀ d, P.1.isOver d = Q.1.isOver (d.map (Fin.cast hn) id)) →
    (∀ d, P.2.out d = Q.2.out (d.map (Fin.cast hn) id)) →
    (∀ i, P.2.loopDir i = false) → (∀ i, Q.2.loopDir i = false) → P = Q := by
  rintro ⟨⟨n, e, ee, en, ov, rot, l⟩, ⟨out, oe, oo, ld⟩⟩ ⟨⟨n', e', ee', en', ov', rot', l'⟩,
    ⟨out', oe', oo', ld'⟩⟩ hn hl he hov hout hd hd'
  dsimp at hn hl he hov hout hd hd'
  subst hn hl
  obtain rfl : e = e' := funext fun d => he d
  obtain rfl : ov = ov' := funext fun d => hov d
  obtain rfl : out = out' := funext fun d => hout d
  obtain rfl : ld = ld' := funext fun i => (hd i).trans (hd' i).symm
  rfl

open Diagram.Example in
/-- The code of the round circle is that of the crossingless unknot. -/
theorem toCode_roundCircle (b : Bool) : (roundCircle b).toCode = unknotOriented false :=
  code_ext rfl rfl (fun d => d.1.elim0) (fun d => d.1.elim0) (fun d => d.1.elim0) (fun _ => rfl)
    fun _ => rfl

/-- The round circle has classes in the bidegrees `(0, 1)` and `(0, -1)` and none outside the
height zero. -/
theorem homology_roundCircle (b : Bool) :
    disorientedKhovanovHomology (roundCircle b) 0 1 ≠ ⊥ ∧
      disorientedKhovanovHomology (roundCircle b) 0 (-1) ≠ ⊥ ∧
      ∀ r ≠ 0, Subsingleton ((khHomologyFunctor GaussianInt gaussianI r).obj
        ((HomotopyCategory.quotient _ _).obj
          (recordComplex GaussianInt gaussianI (roundCircle b)))) := by
  suffices h : ∀ Y : Σ P : Diagram.PD, P.Orientation, Y = Diagram.Example.unknotOriented false →
      let C := Y.1.disorientedComplex Y.2 GaussianInt gaussianI
      homologyPart C.1 C.2 0 1 ≠ ⊥ ∧ homologyPart C.1 C.2 0 (-1) ≠ ⊥ ∧
        ∀ r ≠ 0, Subsingleton ((khFunctor GaussianInt gaussianI r).obj C.1) from
    h _ (toCode_roundCircle b)
  rintro _ rfl
  exact HomologyTest.homologyPart_unknot false

/-- For every diagram the homology in each height is the direct sum of its parts. -/
theorem homology_isInternal (X : OrientedTangleDiagram []) (r : ℤ) :
    DirectSum.IsInternal fun j => disorientedKhovanovHomology X r j :=
  HomologyTest.isInternal_homologyPart_disorientedComplex X.toCode.1 X.toCode.2 r

/-- The homology of the unknot: `ℤ[i]` in the bidegrees `(0, 1)` and `(0, -1)` and zero in every
other one. -/
abbrev HasUnknotHomology (X : OrientedTangleDiagram []) : Prop :=
  Nonempty (disorientedKhovanovHomology X 0 1 ≃ₗ[GaussianInt] GaussianInt) ∧
    Nonempty (disorientedKhovanovHomology X 0 (-1) ≃ₗ[GaussianInt] GaussianInt) ∧
    ∀ r j, (r, j) ≠ (0, 1) → (r, j) ≠ (0, -1) → disorientedKhovanovHomology X r j = ⊥

/-- A diagram without crossings of one circle has the homology of the unknot. -/
theorem hasUnknotHomology_crossingless (X : OrientedTangleDiagram [])
    [IsEmpty X.toCode.1.Crossing] (p : X.toCode.1.StateLayer X.toCode.2 0)
    (hl : X.toCode.1.loops = 1) : HasUnknotHomology X := by
  classical
  have hX : Nat.card (X.toCode.1.UnmarkedCircle X.toCode.2 p.1) = 1 := by
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ x _ => isEmptyElim x.1)).trans ?_
    have : IsEmpty {x : X.toCode.1.Dart // X.toCode.1.IsFirstOnCircle p.1 x} :=
      ⟨fun x => isEmptyElim x.1.1⟩
    exact (Nat.card_congr (Equiv.emptySum _ _)).trans (by simpa using hl)
  have : IsEmpty (X.toCode.1.disorientedSmoothing X.toCode.2 p.1).Source :=
    ⟨fun x => isEmptyElim x.1⟩
  have : IsEmpty (X.toCode.1.disorientedSmoothing X.toCode.2 p.1).Sink :=
    ⟨fun x => isEmptyElim x.1⟩
  obtain ⟨⟨b, hb⟩, hsub⟩ := MovieClassTest.khHomologyFunctor_crossingless
    (R := GaussianInt) (ω := gaussianI) X (fun c => (DisCob.smul_id_empty_eq_zero_iff c).1) p
  obtain ⟨hsing, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.1 hX
  have : Subsingleton (X.toCode.1.disorientedSmoothing X.toCode.2 p.1).Circle := hsing
  let f (d : (X.toCode.1.disorientedSmoothing X.toCode.2 p.1).Circle → Bool) : ℤ :=
    if d c then -1 else 1
  have hf : Function.Injective f := fun d d' h => funext fun c' => by
    obtain rfl : c' = c := Subsingleton.elim _ _
    cases hd : d c' <;> cases hd' : d' c' <;> simp [f, hd, hd'] at h ⊢
  have hmem : ∀ d, b d ∈ disorientedKhovanovHomology X 0 (f d) := fun d => by
    obtain ⟨x, hx, e⟩ := hb d
    rw [← e]
    refine (map_cycleClass_eq_homologyPart _ _ 0 (f d)).le
      ⟨⟨x.1, Submodule.mem_pi.2 fun q _ => ?_, x.2⟩, rfl⟩
    obtain rfl : q = p := Subtype.ext (funext fun z => isEmptyElim z)
    show x.1 q ∈ DisCob.ofDegree _ _ _ _ (X.toCode.1.disorientedSmoothing X.toCode.2 q.1)
    rw [hx]
    have hd : DisCob.dotsOf d = fun _ => if d c then 1 else 0 := funext fun z => by
      rw [Subsingleton.elim z c]; rfl
    rw [hd]
    have hs : recordShifts GaussianInt gaussianI X 0 q = 0 := by
      show X.toCode.1.stateShift X.toCode.2 q.1 = 0
      exact Finset.sum_eq_zero fun z _ => isEmptyElim z
    rw [hs, sub_zero, show f d = 1 - 2 * ((if d c then 1 else 0 : ℕ) : ℤ) by
      simp only [f]; cases d c <;> norm_num]
    exact (HomologyTest.cups_class hX (by split_ifs <;> norm_num)).1
  have hI := homology_isInternal X
  refine ⟨?_, ?_, fun r j h h' => ?_⟩
  · simpa [f] using nonempty_equiv_of_isInternal (hI 0) b hf hmem fun _ => false
  · simpa [f] using nonempty_equiv_of_isInternal (hI 0) b hf hmem fun _ => true
  · rcases eq_or_ne r 0 with rfl | hr
    · refine (eq_span_of_isInternal (hI 0) b f hmem j).trans ?_
      rw [show {d | f d = j} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun d (hd : f d = j) => by
        subst hd; simp only [f] at h h'; cases hd : d c <;> simp [hd] at h h']
      simp
    · have := hsub r hr
      have : Subsingleton (disorientedKhovanovHomology X r j) :=
        ⟨fun y z => Subtype.ext (Subsingleton.elim _ _)⟩
      exact Submodule.eq_bot_of_subsingleton

/-- Homotopy equivalent diagrams of degree zero share the homology of the unknot. -/
theorem HasUnknotHomology.congr {X Y : OrientedTangleDiagram []}
    (e : HomotopyEquiv (recordComplex GaussianInt gaussianI X)
      (recordComplex GaussianInt gaussianI Y))
    (he : IsHomogeneous e.hom (recordShifts GaussianInt gaussianI X)
      (recordShifts GaussianInt gaussianI Y) 0) (hX : HasUnknotHomology X) :
    HasUnknotHomology Y := by
  have F : ∀ r j, Nonempty (disorientedKhovanovHomology X r j ≃ₗ[GaussianInt]
      disorientedKhovanovHomology Y r j) := fun r j =>
    nonempty_homologyPart_equiv he e rfl (homology_isInternal X r) (homology_isInternal Y r) j
  obtain ⟨⟨u⟩, ⟨v⟩, h⟩ := hX
  refine ⟨⟨(F 0 1).some.symm.trans u⟩, ⟨(F 0 (-1)).some.symm.trans v⟩, fun r j h₁ h₂ => ?_⟩
  have : Subsingleton (disorientedKhovanovHomology X r j) := by
    rw [h r j h₁ h₂]; infer_instance
  have := (F r j).some.symm.toEquiv.subsingleton
  exact Submodule.eq_bot_of_subsingleton

open CurlPictures in
/-- The disc beside a tube has degree one, with a dot minus one, the dotted tube minus two. -/
theorem degree_curlPictures :
    (DisorientedCobordism.mk cup).degree = 1 ∧
      (DisorientedCobordism.mk (cup.withDots fun b : Bool => if b then 0 else 1)).degree = -1 ∧
      (DisorientedCobordism.mk (annulus.withDots fun _ => 1)).degree = -2 := by
  have h : ∀ T : DisorientedSmoothing, IsEmpty T.Source → IsEmpty T.Sink →
      IsEmpty (EndMark one T) := fun T h₁ h₂ =>
    inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (T.Source ⊕ T.Sink)))
  have := h two (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))
  have := h one (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))
  have : Fintype (cup.withDots fun b : Bool => if b then 0 else 1).Region := inferInstanceAs (Fintype Bool)
  have : Fintype (annulus.withDots fun _ => 1).Region := inferInstanceAs (Fintype Unit)
  refine ⟨?_, ?_, ?_⟩ <;>
  · show DisorientedSurface.degree _ = _
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, DisorientedSurface.withDots,
      finsum_eq_sum_of_fintype]

/-- Isomorphisms of smoothings have degree zero. -/
theorem toIso_mem {S S' : DisorientedSmoothing} (σ : SmoothingIso S S') :
    (σ.toIso.hom : (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ _) ∈
        DisCob.ofDegree GaussianInt gaussianI 0 S S' ∧
      (σ.toIso.inv : (DisCob.of S' : DisCob GaussianInt gaussianI) ⟶ _) ∈
        DisCob.ofDegree GaussianInt gaussianI 0 S' S :=
  have h := (SurfaceTest.degree_product S).2
  ⟨Submodule.subset_span ⟨DisorientedCobordism.mk _, ((DisorientedSurface.product S).degree_carry _ _).trans h, rfl⟩,
    Submodule.subset_span ⟨DisorientedCobordism.mk _, ((DisorientedSurface.product S).degree_carry _ _).trans h, rfl⟩⟩

/-- The round circle has the homology of the unknot. -/
theorem homology_roundCircle_rank (b : Bool) : HasUnknotHomology (roundCircle b) :=
  have : IsEmpty (roundCircle b).toCode.1.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  hasUnknotHomology_crossingless _ ⟨fun c => isEmptyElim c,
    Finset.sum_eq_zero fun c _ => isEmptyElim c⟩ rfl

/-- The circle that curls are added to has the homology of the unknot. -/
theorem hasUnknotHomology_strandFrame (dir : Bool) :
    HasUnknotHomology (PositiveCurl.strandFrame dir) :=
  have : IsEmpty (PositiveCurl.strandFrame dir).toCode.1.Crossing :=
    ⟨fun c => (Fin.cast (PositiveCurl.numCrossings_strandFrame dir) c).elim0⟩
  hasUnknotHomology_crossingless _ (MovieClassTest.circleState dir)
    (by cases dir <;> decide +kernel)

/-- Adding a curl of either sign to the circle is a homotopy equivalence by a map of the first move
that keeps the quantum degree. -/
theorem exists_curlEquiv (b : Bool) :
    ∃ e : HomotopyEquiv
        (recordComplex GaussianInt gaussianI (MovieSanity.loopStrand false).frame)
        (recordComplex GaussianInt gaussianI (loopKink b false).frame),
      IsStepMap (MovieSanity.actStep (MovieSanity.loop false) (.r1Inv b false) MovieSanity.noPieces
        (MovieSanity.loopStrand false) (loopKink b false)) e.hom ∧
      IsHomogeneous e.hom (recordShifts GaussianInt gaussianI _)
        (recordShifts GaussianInt gaussianI _) 0 := by
  cases b
  · obtain ⟨e, hk⟩ := PositiveCurl.exists_isKinkMap false GaussianInt gaussianI
    refine ⟨e, ⟨by decide, hk⟩, isHomogeneous_of_chainEntry fun a a' h => ?_⟩
    obtain rfl := PositiveCurl.eq_flatState false a
    obtain rfl : a' = PositiveCurl.curlState false false := by
      have e' := PositiveCurl.eq_curlState false a'
      have h' := h.trans (PositiveCurl.stateHeight_flatState false _)
      rw [e'] at h' ⊢
      have := (PositiveCurl.stateHeight_curlState false _).symm.trans h'
      cases hb : a' (PositiveCurl.curlZero false)
      · rfl
      · simp [hb] at this
    have hs : 0 + (PositiveCurl.strandCode false).stateShift
        (PositiveCurl.strandFrame false).toCode.2 (PositiveCurl.flatState false) -
        (PositiveCurl.kinkCode false).stateShift (PositiveCurl.kinkFrame false).toCode.2
          (PositiveCurl.curlState false false) = -1 := by decide +kernel
    refine Eq.mpr (congrArg₂ (fun n y => y ∈ DisCob.ofDegree GaussianInt gaussianI n _ _) hs
      ((PositiveCurl.chainEntry_of_isKinkMap false hk _ _).trans (CurlRemoval.single_self _))) ?_
    refine DisCob.comp_mem_ofDegree (m := 0) (n := -1) (by ring) (toIso_mem _).2
      (DisCob.comp_mem_ofDegree (m := -1) (n := 0) (by ring) ?_ (toIso_mem _).1)
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨_, degree_curlPictures.2.1, rfl⟩
    · exact DisCob.comp_mem_ofDegree (m := -2) (n := 1) (by ring)
        (Submodule.subset_span ⟨_, degree_curlPictures.2.2, rfl⟩)
        (Submodule.subset_span ⟨_, degree_curlPictures.1, rfl⟩)
  · obtain ⟨e, hk⟩ := CurlRemoval.exists_homotopyEquiv GaussianInt gaussianI
    refine ⟨e.symm, ⟨by decide, hk⟩, isHomogeneous_of_chainEntry fun a a' h => ?_⟩
    obtain rfl := CurlRemoval.eq_flatState a
    obtain rfl : a' = CurlRemoval.curlState true :=
      CurlRemoval.eq_true_of_stateHeight (h.trans (CurlRemoval.stateHeight_flatState _))
    have hs : 0 + CurlRemoval.strandCode.stateShift CurlRemoval.strandFrame.toCode.2
        CurlRemoval.flatState - CurlRemoval.kinkCode.stateShift CurlRemoval.kinkFrame.toCode.2
          (CurlRemoval.curlState true) = 1 := by decide +kernel
    rcases hk CurlRemoval.flatState (CurlRemoval.curlState true) with ⟨-, hh⟩ | ⟨hno, -⟩
    · rcases hh with ⟨-, _, ht⟩ | ⟨c, _, _, hc, -⟩
      · refine Eq.mpr (congrArg₂ (fun n y => y ∈ DisCob.ofDegree GaussianInt gaussianI n _ _) hs
          (ht.trans (CurlRemoval.ofSurface_addSurface GaussianInt gaussianI))) ?_
        exact DisCob.comp_mem_ofDegree (m := 0) (n := 1) (by ring) (toIso_mem _).2
          (DisCob.comp_mem_ofDegree (m := 1) (n := 0) (by ring)
            (Submodule.subset_span ⟨_, degree_curlPictures.1, rfl⟩) (toIso_mem _).1)
      · exact absurd hc ((show ∀ c : Fin (OrientedTangleDiagram.kink true false).numCrossings,
          (OrientedTangleDiagram.kink true false).sign c ≠ 1 by decide +kernel) c)
    · exact (hno ⟨fun z => z.1.elim0, by decide +kernel⟩).elim

/-- The unknot with one crossing of either sign has the homology of the round one. -/
theorem homology_kink_rank (b : Bool) : HasUnknotHomology (loopKink b false).frame := by
  obtain ⟨e, -, he⟩ := exists_curlEquiv b
  exact (hasUnknotHomology_strandFrame false).congr e he

section renumbering

open StepMapSanity

variable {X Y : OrientedTangleDiagram []}

/-- The maps of a renumbering and of one that undoes it compose to the identity. -/
theorem comp_eq_id_of_renumbering (ρ : Renumbering X Y) (σ : Renumbering Y X)
    {φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}
    {ψ : recordComplex GaussianInt gaussianI Y ⟶ recordComplex GaussianInt gaussianI X}
    (hφ : IsStepMap ρ.step φ) (hψ : IsStepMap σ.step ψ)
    (h : (ρ.trans σ).1 = (Equiv.refl _, fun _ => 0, Equiv.refl _)) : φ ≫ ψ = 𝟙 _ := by
  have h₁ := isStepMap_relabel_comp ρ σ hφ hψ
  generalize ρ.trans σ = τ at h h₁
  obtain ⟨_, hτ⟩ := τ
  subst h
  exact (isStepMap_keep_iff X hτ _).1 h₁

/-- A renumbering has an equivalence of quantum degree zero among its chain maps. -/
theorem exists_renumberingEquiv (ρ : Renumbering X Y) :
    ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI X)
        (recordComplex GaussianInt gaussianI Y),
      IsStepMap ρ.step e.hom ∧ IsHomogeneous e.hom (recordShifts GaussianInt gaussianI X)
        (recordShifts GaussianInt gaussianI Y) 0 := by
  let σ : Renumbering Y X := ⟨(_, _, _), ρ.2.symm⟩
  obtain ⟨φ, hφ⟩ := exists_relabelHom (R := GaussianInt) (ω := gaussianI) ρ.2
  obtain ⟨ψ, hψ⟩ := exists_relabelHom (R := GaussianInt) (ω := gaussianI) σ.2
  have h₁ : φ ≫ ψ = 𝟙 _ := comp_eq_id_of_renumbering ρ σ hφ hψ <|
    Prod.ext (Equiv.self_trans_symm _) (Prod.ext (funext fun c => by
      show ρ.1.2.1 c + -ρ.1.2.1 (ρ.1.1.symm (ρ.1.1 c)) = 0
      rw [Equiv.symm_apply_apply, add_neg_cancel]) (Equiv.self_trans_symm _))
  have h₂ : ψ ≫ φ = 𝟙 _ := comp_eq_id_of_renumbering σ ρ hψ hφ <|
    Prod.ext (Equiv.symm_trans_self _) (Prod.ext (funext fun c => neg_add_cancel _)
      (Equiv.symm_trans_self _))
  refine ⟨⟨φ, ψ, Homotopy.ofEq h₁, Homotopy.ofEq h₂⟩, hφ, isHomogeneous_of_chainEntry fun s t _ => ?_⟩
  by_cases ht : (relabelRenaming ρ.2).state s = t
  · subst ht
    have hs : 0 + X.toCode.1.stateShift X.toCode.2 s -
        Y.toCode.1.stateShift Y.toCode.2 ((relabelRenaming ρ.2).state s) = 0 := by
      rw [zero_add, sub_eq_zero]
      exact Fintype.sum_equiv ρ.1.1 _ _ fun c => congrArg₂
        (fun (k : ℤ) (b : Bool) => (if k = 1 then (1 : ℤ) else -2) + if b then 1 else 0)
        (sign_relabel ρ.2 c).symm ((relabelRenaming ρ.2).state_crossing s c).symm
    exact Eq.mpr (congrArg₂ (fun n y => y ∈ DisCob.ofDegree GaussianInt gaussianI n _ _) hs
      ((chainEntry_relabel ρ.2 hφ s _).trans (CurlRemoval.single_self _)))
        (Submodule.smul_mem _ _ (toIso_mem _).1)
  · exact Eq.mpr (congrArg (· ∈ _) ((chainEntry_relabel ρ.2 hφ s t).trans
      (CurlRemoval.single_of_not fun h => ht h.2))) (Submodule.zero_mem _)

/-- **The numbering of the crossings does not show**: diagrams that differ by a renumbering have
isomorphic homology in every bidegree. -/
theorem homology_renumbering (ρ : Renumbering X Y) (r j : ℤ) :
    Nonempty (disorientedKhovanovHomology X r j ≃ₗ[GaussianInt]
      disorientedKhovanovHomology Y r j) := by
  obtain ⟨e, -, he⟩ := exists_renumberingEquiv ρ
  exact nonempty_homologyPart_equiv he e rfl (homology_isInternal X r) (homology_isInternal Y r) j

end renumbering

/-- The negative kink has a class of the discs without dots on its oriented state, of shift `-1`,
in the bidegree `(0, 1)` and in no other quantum degree; so that class is not zero. -/
theorem homology_negativeKink :
    (KinkClass.kinkClass : (khHomologyFunctor GaussianInt gaussianI 0).obj
        ((HomotopyCategory.quotient _ _).obj
          (recordComplex GaussianInt gaussianI KinkClass.negativeKink))) ∈
        disorientedKhovanovHomology KinkClass.negativeKink 0 1 ∧
      ∀ j ≠ 1, KinkClass.kinkClass ∉
        disorientedKhovanovHomology KinkClass.negativeKink 0 j := by
  refine ⟨KinkClass.kinkClass_mem _ KinkClass.stateShift_stateB, fun j hj => ?_⟩
  exact KinkClass.kinkClass_notMem _ KinkClass.stateShift_stateB (by simpa using hj)

/-- A class that is homogeneous of degree `d` induces exactly one map of bigraded modules raising
the quantum degree by `d`. -/
theorem existsUnique_induced {X Y : OrientedTangleDiagram []} {d : ℤ}
    {Φ : (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI Y)}
    (hΦ : IsHomogeneousClass Φ (recordShifts GaussianInt gaussianI X)
      (recordShifts GaussianInt gaussianI Y) d) :
    ∃! f : ∀ r j, disorientedKhovanovHomology X r j →ₗ[GaussianInt]
        disorientedKhovanovHomology Y r (j + d),
      ∀ r j x, (f r j x).1 = ((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom x.1 := by
  obtain ⟨φ, rfl, hφ⟩ := hΦ
  refine ⟨fun r j => LinearMap.codRestrict _ (((khHomologyFunctor GaussianInt gaussianI r).map
      ((HomotopyCategory.quotient _ _).map φ)).hom ∘ₗ (disorientedKhovanovHomology X r j).subtype)
      fun x => hφ.map_homologyPart_le r j ⟨x.1, x.2, rfl⟩,
    fun r j x => rfl, fun f hf => funext fun r => funext fun j => LinearMap.ext fun x =>
      Subtype.ext (hf r j x)⟩

/-- A birth and a death count one, a saddle minus one. -/
theorem degree_kinds :
    ∀ (X Y : Σ P : Diagram.PD, P.Orientation) (s : Knot.MovieStep X Y),
      (s.kind = .birth → IsDisorientedKhovanovHomology.degree ((Knot.Movie.nil X).snoc s) = 1) ∧
        (s.kind = .death → IsDisorientedKhovanovHomology.degree ((Knot.Movie.nil X).snoc s) = 1) ∧
        (s.kind = .saddle → IsDisorientedKhovanovHomology.degree ((Knot.Movie.nil X).snoc s) = -1) := by
  intro X Y s
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [IsDisorientedKhovanovHomology.degree, Knot.Movie.nil, Knot.Movie.snoc, show s.1 = _ from h]

/-- A step counts as its kind does. -/
theorem degree_step {X Y : OrientedTangleDiagram []} (σ : BarNatan.MovieStep X Y) :
    (if σ.toKnot.1 = .birth ∨ σ.toKnot.1 = .death then (1 : ℤ) else
      if σ.toKnot.1 = .saddle then -1 else 0) = σ.eulerDegree := by
  cases σ with
  | act D σ T J ν hJ J' ν' hJ' => cases σ <;> rfl
  | relabel e r π h => rfl

/-- The degree is the Euler degree of the movie: the sum over its steps. -/
theorem degree_toKnot {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []} (m : BarNatan.Movie X Y),
      IsDisorientedKhovanovHomology.degree m.toKnot = BarNatan.Movie.eulerDegree m
  | _, @Quiver.Path.nil _ BarNatan.movieQuiver _ => by
    rw [BarNatan.Movie.toKnot, BarNatan.Movie.eulerDegree]
    simp [Knot.Movie.nil, IsDisorientedKhovanovHomology.degree]
  | _, @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _ m σ => by
    rw [BarNatan.Movie.toKnot, BarNatan.Movie.eulerDegree, Knot.Movie.snoc,
      IsDisorientedKhovanovHomology.degree, degree_toKnot m, degree_step]

/-- The Euler characteristic of a movie followed by another one is the sum of the two. -/
theorem eulerDegree_comp {X Y : OrientedTangleDiagram []} (m : BarNatan.Movie X Y) :
    ∀ {Z : OrientedTangleDiagram []} (m' : BarNatan.Movie Y Z),
      BarNatan.Movie.eulerDegree (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m') =
        m.eulerDegree + m'.eulerDegree
  | _, @Quiver.Path.nil _ BarNatan.movieQuiver _ => (add_zero _).symm
  | _, @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _ m' σ => by
    show BarNatan.Movie.eulerDegree (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m') + _ =
      _ + (BarNatan.Movie.eulerDegree m' + BarNatan.MovieStep.eulerDegree σ)
    rw [eulerDegree_comp m m']
    ring

/-- The degree of a movie followed by another one is the sum of the two. -/
theorem degree_comp {X Y Z : OrientedTangleDiagram []} (m : BarNatan.Movie X Y)
    (m' : BarNatan.Movie Y Z) :
    IsDisorientedKhovanovHomology.degree
        (BarNatan.Movie.toKnot (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m')) =
      IsDisorientedKhovanovHomology.degree m.toKnot + IsDisorientedKhovanovHomology.degree m'.toKnot := by
  rw [degree_toKnot, degree_toKnot, degree_toKnot, eulerDegree_comp]

/-- The identity of every bidegree, as a map of quantum degree that of the movie without steps. -/
noncomputable def idMaps (X : OrientedTangleDiagram []) (r j : ℤ) :
    disorientedKhovanovHomology X r j →ₗ[GaussianInt]
      disorientedKhovanovHomology X r (j + IsDisorientedKhovanovHomology.degree (BarNatan.Movie.nil X).toKnot) :=
  LinearMap.codRestrict _ (disorientedKhovanovHomology X r j).subtype fun x => by
    rw [degree_toKnot, BarNatan.Movie.eulerDegree, add_zero]
    exact x.2

/-- The maps `idMaps` keep every class. -/
theorem idMaps_apply (X : OrientedTangleDiagram []) (r j : ℤ)
    (x : disorientedKhovanovHomology X r j) : (idMaps X r j x).1 = x.1 :=
  LinearMap.codRestrict_apply _ _ x

/-- A movie induces at most one class up to homotopy and one family of maps. -/
theorem khovanovHomology_unique {X Y : OrientedTangleDiagram []} {m : Movie X Y} {H₀ H₁ Φ Ψ f g}
    (hf : IsDisorientedKhovanovHomology m H₀ H₁ Φ f)
    (hg : IsDisorientedKhovanovHomology m H₀ H₁ Ψ g) : Φ = Ψ ∧ f = g := by
  obtain rfl := MovieClassTest.isMovieValue_unique hf.2.2.1 hg.2.2.1
  exact ⟨rfl, funext fun r => funext fun j => LinearMap.ext fun x =>
    Subtype.ext ((hf.2.2.2 r j x).trans (hg.2.2.2 r j x).symm)⟩

/-- Movies played one after the other induce the composites. -/
theorem khovanovHomology_comp {X Y Z : OrientedTangleDiagram []} {m : Movie X Y} {m' : Movie Y Z}
    {H₀ H₁ H₂ Φ Ψ f g} (hf : IsDisorientedKhovanovHomology m H₀ H₁ Φ f)
    (hg : IsDisorientedKhovanovHomology m' H₁ H₂ Ψ g) :
    ∃ k, IsDisorientedKhovanovHomology (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m')
        H₀ H₂ (Φ ≫ Ψ) k ∧ ∀ r j x, (k r j x).1 = (g r _ (f r j x)).1 := by
  have e : ∀ r j (x : H₀ r j), ((khHomologyFunctor GaussianInt gaussianI r).map (Φ ≫ Ψ)).hom x.1 =
      (g r _ (f r j x)).1 := fun r j x => by
    rw [hg.2.2.2, hf.2.2.2, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine ⟨fun r j => LinearMap.codRestrict _
      (((khHomologyFunctor GaussianInt gaussianI r).map (Φ ≫ Ψ)).hom ∘ₗ (H₀ r j).subtype)
      fun x => ?_,
    ⟨hf.1, hg.2.1, MovieClassTest.isMovieValue_comp m m' hf.2.2.1 hg.2.2.1, fun r j x => rfl⟩, e⟩
  rw [degree_comp, ← add_assoc, LinearMap.comp_apply, Submodule.subtype_apply, e r j x]
  exact (g r _ (f r j x)).2

/-- The movie without steps induces the identities, and nothing else. -/
theorem khovanovHomology_nil (X : OrientedTangleDiagram []) {Φ f} :
    IsDisorientedKhovanovHomology (Movie.nil X) (disorientedKhovanovHomology X)
        (disorientedKhovanovHomology X) Φ f ↔
      Φ = 𝟙 _ ∧ ∀ r j x, (f r j x).1 = x.1 := by
  rw [IsDisorientedKhovanovHomology, MovieClassTest.isMovieValue_nil_iff]
  refine ⟨fun ⟨_, _, hΦ, hf⟩ => ⟨hΦ, fun r j x => ?_⟩, ?_⟩
  · rw [hf r j x, hΦ, CategoryTheory.Functor.map_id]
    rfl
  · rintro ⟨rfl, hf⟩
    exact ⟨rfl, rfl, rfl, fun r j x => by rw [CategoryTheory.Functor.map_id]; exact hf r j x⟩

/-- The homology that stands at both ends of the movie without steps of the round circle is free
of rank one in the bidegrees `(0, 1)` and `(0, -1)` and zero in every other one. -/
theorem khovanovHomology_roundCircle (b : Bool) {H₀ H₁ Φ f}
    (h : IsDisorientedKhovanovHomology (Movie.nil (roundCircle b)) H₀ H₁ Φ f) :
    (Nonempty (H₀ 0 1 ≃ₗ[GaussianInt] GaussianInt) ∧
        Nonempty (H₀ 0 (-1) ≃ₗ[GaussianInt] GaussianInt) ∧
        ∀ r j, (r, j) ≠ (0, 1) → (r, j) ≠ (0, -1) → H₀ r j = ⊥) ∧
      Nonempty (H₁ 0 1 ≃ₗ[GaussianInt] GaussianInt) ∧
        Nonempty (H₁ 0 (-1) ≃ₗ[GaussianInt] GaussianInt) ∧
        ∀ r j, (r, j) ≠ (0, 1) → (r, j) ≠ (0, -1) → H₁ r j = ⊥ := by
  rw [h.1, h.2.1]
  exact ⟨homology_roundCircle_rank b, homology_roundCircle_rank b⟩

/-- The parts give back the homology of a whole height: a map of it that agrees on every part with
the induced one is the map of the class. -/
theorem khovanovHomology_whole {X Y : OrientedTangleDiagram []} {m : Movie X Y} {H₀ H₁ Φ f}
    (h : IsDisorientedKhovanovHomology m H₀ H₁ Φ f) (r : ℤ)
    (g : (khHomologyFunctor GaussianInt gaussianI r).obj
        ((HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X)) →ₗ[GaussianInt]
      (khHomologyFunctor GaussianInt gaussianI r).obj
        ((HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI Y)))
    (hg : ∀ j (x : H₀ r j), g x.1 = (f r j x).1) :
    g = ((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ j, disorientedKhovanovHomology X r j :=
    (homology_isInternal X r).submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem j y hy =>
    have hy' : y ∈ H₀ r j := by rw [h.1]; exact hy
    exact (hg j ⟨y, hy'⟩).trans (h.2.2.2 r j ⟨y, hy'⟩)
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]

/-- On the negative kink the movie without steps does not induce zero, in height zero or on the
whole. -/
theorem not_khovanovHomology_nil_zero :
    ¬ ∃ Φ f, IsDisorientedKhovanovHomology (Movie.nil KinkClass.negativeKink)
        (disorientedKhovanovHomology _) (disorientedKhovanovHomology _) Φ f ∧ f 0 1 = 0 := by
  rintro ⟨Φ, f, h, h0⟩
  have e := ((khovanovHomology_nil _).1 h).2 0 1 ⟨_, homology_negativeKink.1⟩
  refine homology_negativeKink.2 0 zero_ne_one ?_
  rw [show KinkClass.kinkClass = 0 from e.symm.trans (by rw [h0]; rfl)]
  exact Submodule.zero_mem _

/-- The birth of a circle induces maps, and they raise the quantum degree by one. -/
theorem khovanovHomology_birth (b : Bool) :
    IsDisorientedKhovanovHomology.degree (Movie.snoc (Movie.nil MovieSanity.islandEmpty.frame)
        (MovieSanity.birthStep b)).toKnot = 1 ∧
      ∃ Φ f, IsDisorientedKhovanovHomology (Movie.snoc (Movie.nil MovieSanity.islandEmpty.frame)
          (MovieSanity.birthStep b)) (disorientedKhovanovHomology _)
            (disorientedKhovanovHomology _) Φ f ∧
        IsHomogeneousClass Φ (recordShifts GaussianInt gaussianI _)
          (recordShifts GaussianInt gaussianI _) 1 := by
  have hm : IsDisorientedKhovanovHomology.degree (Movie.snoc
      (Movie.nil MovieSanity.islandEmpty.frame) (MovieSanity.birthStep b)).toKnot = 1 := by
    rw [degree_toKnot, BarNatan.Movie.eulerDegree, BarNatan.Movie.eulerDegree]
    rfl
  obtain ⟨Φ, hΦ, hhom⟩ :=
    MovieClassTest.isMovieValue_birth (R := GaussianInt) (ω := gaussianI) b
  obtain ⟨f, hf, -⟩ := existsUnique_induced (d := IsDisorientedKhovanovHomology.degree
    (Movie.snoc (Movie.nil MovieSanity.islandEmpty.frame) (MovieSanity.birthStep b)).toKnot)
    (Φ := Φ) (hm.symm ▸ hhom)
  exact ⟨hm, Φ, f, ⟨rfl, rfl, hΦ, hf⟩, hhom⟩

/-- The saddle that splits a circle induces maps, and they lower the quantum degree by one. -/
theorem khovanovHomology_split (a : Bool) :
    IsDisorientedKhovanovHomology.degree (Movie.snoc (Movie.nil (MovieSanity.ringFlat a).frame)
        (MovieSanity.splitStep a)).toKnot = -1 ∧
      ∃ Φ f, IsDisorientedKhovanovHomology (Movie.snoc (Movie.nil (MovieSanity.ringFlat a).frame)
          (MovieSanity.splitStep a)) (disorientedKhovanovHomology _)
            (disorientedKhovanovHomology _) Φ f ∧
        IsHomogeneousClass Φ (recordShifts GaussianInt gaussianI _)
          (recordShifts GaussianInt gaussianI _) (-1) := by
  have hm : IsDisorientedKhovanovHomology.degree (Movie.snoc
      (Movie.nil (MovieSanity.ringFlat a).frame) (MovieSanity.splitStep a)).toKnot = -1 := by
    rw [degree_toKnot, BarNatan.Movie.eulerDegree, BarNatan.Movie.eulerDegree]
    rfl
  obtain ⟨φ, hφ, huniq⟩ := StepMapSanity.existsUnique_split (R := GaussianInt) (ω := gaussianI) a
  have hhom : IsHomogeneous φ (recordShifts GaussianInt gaussianI (MovieSanity.ringFlat a).frame)
      (recordShifts GaussianInt gaussianI (MovieSanity.ringTurnback a).frame) (-1) := by
    refine isHomogeneous_of_chainEntry fun v w _ => ?_
    have hp : (MovieSanity.ringFlat a).frame.toCode.1.stateShift
        (MovieSanity.ringFlat a).frame.toCode.2 v = 0 :=
      Finset.sum_eq_zero fun c _ =>
        isEmptyElim (α := Fin (MovieSanity.ringFlat a).frame.numCrossings) c
    have hq : (MovieSanity.ringTurnback a).frame.toCode.1.stateShift
        (MovieSanity.ringTurnback a).frame.toCode.2 w = 0 :=
      Finset.sum_eq_zero fun c _ =>
        isEmptyElim (α := Fin (MovieSanity.ringTurnback a).frame.numCrossings) c
    rw [hp, hq, add_zero, sub_zero]
    rcases hφ.2 v w with ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, _, hx⟩ | ⟨hno, -⟩
    · rw [one_smul] at hx
      exact (congrArg (· ∈ _) hx).mpr
        (Submodule.subset_span ⟨_, (StepMapSanity.split_degree a v w _).2, rfl⟩)
    · exact absurd ⟨rfl, rfl, rfl⟩ (hno
        (fun (y : (j : Fin 0) × Fin (MovieSanity.noPieces j).numCrossings) => y.1.elim0) 1 id fun _ _ => False)
  obtain ⟨f, hf, -⟩ := existsUnique_induced (d := IsDisorientedKhovanovHomology.degree
    (Movie.snoc (Movie.nil (MovieSanity.ringFlat a).frame) (MovieSanity.splitStep a)).toKnot)
    (Φ := (HomotopyCategory.quotient _ _).map φ) (hm.symm ▸ ⟨φ, rfl, hhom⟩)
  exact ⟨hm, _, f, ⟨rfl, rfl, MovieClassTest.isMovieValue_of_unique _ hφ fun ψ hψ => huniq ψ hψ,
    hf⟩, φ, rfl, hhom⟩

/-- The first move that adds a curl of either sign induces maps of quantum degree zero, which are
bijective on the homology in each height and so injective in each bidegree. -/
theorem khovanovHomology_curl (b : Bool) :
    ∃ Φ f, IsDisorientedKhovanovHomology (Movie.snoc (Movie.nil (MovieSanity.loopStrand false).frame)
        (MovieSanity.actStep (MovieSanity.loop false) (.r1Inv b false) MovieSanity.noPieces
          (MovieSanity.loopStrand false) (loopKink b false)))
        (disorientedKhovanovHomology _) (disorientedKhovanovHomology _) Φ f ∧
      IsHomogeneousClass Φ (recordShifts GaussianInt gaussianI _)
        (recordShifts GaussianInt gaussianI _) 0 ∧
      (∀ r, Function.Bijective ((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom) ∧
      ∀ r j, Function.Injective (f r j) := by
  obtain ⟨e, hσ, he⟩ := exists_curlEquiv b
  have hm : IsDisorientedKhovanovHomology.degree (Movie.snoc
      (Movie.nil (MovieSanity.loopStrand false).frame)
      (MovieSanity.actStep (MovieSanity.loop false) (.r1Inv b false) MovieSanity.noPieces
        (MovieSanity.loopStrand false) (loopKink b false))).toKnot = 0 := by
    rw [degree_toKnot, BarNatan.Movie.eulerDegree, BarNatan.Movie.eulerDegree]
    rfl
  obtain ⟨f, hf, -⟩ := existsUnique_induced (d := IsDisorientedKhovanovHomology.degree (Movie.snoc
    (Movie.nil (MovieSanity.loopStrand false).frame)
    (MovieSanity.actStep (MovieSanity.loop false) (.r1Inv b false) MovieSanity.noPieces
      (MovieSanity.loopStrand false) (loopKink b false))).toKnot)
    (Φ := (HomotopyCategory.quotient _ _).map e.hom) (hm.symm ▸ ⟨e.hom, rfl, he⟩)
  have hbij : ∀ r, Function.Bijective ((khHomologyFunctor GaussianInt gaussianI r).map
      ((HomotopyCategory.quotient _ _).map e.hom)).hom := fun r =>
    ((khHomologyFunctor GaussianInt gaussianI r).mapIso
      (HomotopyCategory.isoOfHomotopyEquiv e)).toLinearEquiv.bijective
  refine ⟨_, f, ⟨rfl, rfl, MovieClassTest.isMovieValue_of_unique _ hσ fun ψ hψ => ?_, hf⟩,
    ⟨e.hom, rfl, he⟩, hbij, fun r j x y h => Subtype.ext ((hbij r).injective ?_)⟩
  · exact StepMapSanity.hom_ext_of_entries fun s t =>
      MoveOneTwoSanity.isKinkMap_unique _ _ hψ.2 hσ.2 s t
  · rw [← hf, ← hf, h]

end ClarkMorrisonWalker.KhovanovHomologyTest
