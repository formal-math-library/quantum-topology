/-
Proof of universality of the LMO functor for invariants of finite type.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Statements
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.BracketSurgery
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Graded
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.SurgeriesFactor
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.LinkingCalculus
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Pair.Difference
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Pair.Words
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Reach
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Relations
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ValueLaws
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Exists
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BorromeanValue
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingLaws
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairTransfer
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery

/-!
# Universality of the LMO functor for invariants of finite type: the graded form

The surgery map of the statement, which realises diagrams by claspers, is not derived here.

Surgeries along Y-graphs factor through the pair of the cap and its surgery; the difference of
this pair lies in the first step of the pair of three arcs and three arcs with a Borromean
window, for which brackets satisfy the relations of Jacobi diagrams and whose value is a tripod.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Matrix TangleB
open Autonomous.WordCat (Slab)

/-- Classes without bottom genus have the linking matrix zero. -/
theorem LinkingCalculus.hasLinking_zero (hL : LinkingCalculus) {n : ℕ}
    (c : LagrangianClass n 0) : c.HasLinking 0 := by
  obtain ⟨A, C, -, hc⟩ := hL.shape c
  convert hc using 1
  ext (i | i) (j | j) <;> first | rfl | exact i.elim0 | exact j.elim0

/-- Classes with one linking matrix differ by a member of every group of combinations which
holds the changes by delta steps of words. -/
theorem sub_mem_of_hasLinking {n : ℕ} {H : AddSubgroup (ClassSpan n 0)}
    (hstep : ∀ {W W' : List (Slab RibbonCat.sig)} {x y : LagrangianClass n 0},
      DeltaStep (pairSigns 0) (pairSigns n) W W' →
      PresentsWord (pairSigns 0) (pairSigns n) W x.1 →
      PresentsWord (pairSigns 0) (pairSigns n) W' y.1 → classVec x - classVec y ∈ H)
    {a b : LagrangianClass n 0} {L : Matrix (ArcIndex n 0) (ArcIndex n 0) ℤ} (ha : a.HasLinking L)
    (hb : b.HasLinking L) : classVec a - classVec b ∈ H := by
  let IsLag : CobordismClass n 0 → Prop := fun x =>
    ∃ M : Cobordism n 0, Quot.mk _ M = x ∧ M.IsLagrangian
  let r : CobordismClass n 0 → CobordismClass n 0 → Prop := fun x y => ∀ hx : IsLag x,
    ∃ hy : IsLag y, classVec (⟨x, hx⟩ : LagrangianClass n 0) - classVec ⟨y, hy⟩ ∈ H
  have next : ∀ {x y : CobordismClass n 0}, (x = y ∨ ∃ M N : Cobordism n 0,
      Quot.mk _ M = x ∧ Quot.mk _ N = y ∧ M.IsYGraphSurgery N) → IsLag x → IsLag y :=
    fun e hx => e.elim (fun e => e ▸ hx)
      fun e => exists_isLagrangian_of_reflTransGen (.single e) hx
  have h := reflTransGen_of_hasLinking_of_deltaStep (r := r) (fun {W W' x y} h hx hy => ⟨.single
    fun hl => ?_, .single fun hl => ?_⟩) ha hb
  · have key : ∀ {x y : CobordismClass n 0}, Relation.ReflTransGen r x y → r x y := by
      intro x y h
      induction h with
      | refl => exact fun hx => ⟨hx, by rw [sub_self]; exact zero_mem H⟩
      | tail _ hyz ih =>
        intro hx
        obtain ⟨hy, e⟩ := ih hx
        obtain ⟨hz, e'⟩ := hyz hy
        exact ⟨hz, sub_add_sub_cancel (classVec _) _ (classVec _) ▸ add_mem e e'⟩
    obtain ⟨_, e⟩ := key h a.2
    exact e
  · obtain ⟨z, hz, e⟩ := PresentsWord.exists_of_deltaStep h hx
    obtain rfl := hz.unique hy
    exact ⟨next e hl, hstep (x := ⟨x, hl⟩) (y := ⟨z, next e hl⟩) h hx hy⟩
  · obtain ⟨z, hz, e⟩ := PresentsWord.exists_of_deltaStep_symm h hy
    obtain rfl := hz.unique hx
    exact ⟨next e hl, neg_sub (classVec _) (classVec _) ▸
      neg_mem (hstep (x := ⟨z, next e hl⟩) (y := ⟨y, hl⟩) h hx hy)⟩

/-- The three arcs and the three arcs with a Borromean window form a pair calculus; a delta step
keeps a class or changes it by the composite of one class with their difference; the difference
of their values starts with the tripod or its negative. -/
theorem exists_pairCalculus_deltaStep (Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3))
    (hΦ : StrandChord.IsAssociator ℚ Φ) (hΦ' : StrandChord.IsGroupLike Φ) :
    ∃ E B : LagrangianClass 3 0, PairCalculus E B ∧
      (∀ {n : ℕ} {W W' : List (Slab RibbonCat.sig)} {x y : LagrangianClass n 0},
        DeltaStep (pairSigns 0) (pairSigns n) W W' →
        PresentsWord (pairSigns 0) (pairSigns n) W x.1 →
        PresentsWord (pairSigns 0) (pairSigns n) W' y.1 →
        x = y ∨ ∃ X : LagrangianClass n 3,
          compL (classVec X) (pairPower E B 0 1) = classVec x - classVec y) ∧
      ∃ c : ℤˣ, ∀ zE zB : TsA ℚ 3 0, IsLMOValue Φ tripleWord 1 E.1 zE →
        IsLMOValue Φ tripleWord 1 B.1 zB →
        JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zB.1) = ((c : ℤ) : ℚ) • tripodTsA.1 := by
  obtain ⟨-, huniq, -, -⟩ := lmoValueLaws hΦ hΦ'
  have hL : LinkingCalculus := linkingCalculus
  have hfac : SurgeriesFactor pairE pairY := surgeriesFactor_pair
  obtain ⟨E, S, hS, hE, hE'⟩ := exists_capsClass
  obtain ⟨B, S', hS', hB, hB'⟩ := exists_windowClass
  have hY : pairVec pairE pairY ∈ pairFiltration E B 3 0 1 :=
    sub_mem_of_hasLinking (H := (pairFiltration E B 3 0 1).toAddSubgroup) (fun h hx hy => by
      rcases exists_compL_eq_of_deltaStep hE' hB' h hx hy with rfl | ⟨X, e⟩
      · rw [sub_self]
        exact zero_mem _
      · exact ⟨classVec X, e⟩) (hL.hasLinking_zero pairE) (hL.hasLinking_zero pairY)
  have hP : PairCalculus E B := wordPresentation_presentsHom.pairCalculus hE' hB' hL
    (fun c => idClass_zero ▸ c.tensor_cube) hfac
    (fun M₀ R => by
      by_cases h : ∀ p, LagrangianClass.comp R (idTensorPair pairE pairY _ _ p) ∈ yGraphClass M₀
      · exact pairBracket_mem_yFiltration M₀ R h
      · rw [pairBracket, dif_neg h]; exact zero_mem _) hY
  refine ⟨E, B, hP, exists_compL_eq_of_deltaStep hE' hB', ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ, BorromeanArcs.weight (fun _ => false) -
      BorromeanArcs.weight ![true, false, true, false] = ((c : ℤ) : ℚ) := by
    rcases (by decide +kernel : BorromeanArcs.weight (fun _ => false) -
        BorromeanArcs.weight ![true, false, true, false] = 1 ∨
        BorromeanArcs.weight (fun _ => false) -
        BorromeanArcs.weight ![true, false, true, false] = -1) with e | e
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  exact ⟨c, fun zE zB hzE hzB => hc ▸ iDegreePart_one_isLMOValue_sub_borromeanArcs hΦ hΦ'
    (readsLinking hΦ hΦ') huniq hS hS' hE hB hzE hzB⟩

/-- The three arcs and the three arcs with a Borromean window form a pair calculus, and the
difference of their values starts with a non-zero multiple of the tripod. -/
theorem exists_pairCalculus (Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3))
    (hΦ : StrandChord.IsAssociator ℚ Φ) (hΦ' : StrandChord.IsGroupLike Φ) :
    ∃ E B : LagrangianClass 3 0, PairCalculus E B ∧
      ∀ zE zB : TsA ℚ 3 0, IsLMOValue Φ tripleWord 1 E.1 zE → IsLMOValue Φ tripleWord 1 B.1 zB →
        ∃ c : ℚ, c ≠ 0 ∧
          JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zB.1) = c • tripodTsA.1 := by
  obtain ⟨E, B, hP, -, c, hc⟩ := exists_pairCalculus_deltaStep Φ hΦ hΦ'
  exact ⟨E, B, hP, fun zE zB hzE hzB =>
    ⟨_, Int.cast_ne_zero.mpr c.ne_zero, hc zE zB hzE hzB⟩⟩

/-- **Universality of the LMO functor for invariants of finite type**, without the surgery map:
the results of surgeries, the values, the invariants of bounded degree and the graded quotients.

Route: the published proof cites the calculus of claspers for the surgery map from Jacobi
diagrams: that surgeries along Y-graphs factor through one standard pair is
`surgeriesFactor_pair`, the relations are `WordPresentation.pairRelations`, and that the map is
onto, with the LMO functor as inverse, is `PairCalculus.isDegreeLE_iff`, and for the graded
quotients `gradedQuotient_of_section`. The value of a Y-graph is
`iDegreePart_one_isLMOValue_sub_borromeanArcs`, the linking matrix in the value `readsLinking`,
the laws of the value `lmoValueLaws`, the classification of Y-equivalence by linking matrices
`reflTransGen_isYGraphSurgery_of_hasLinking`, and the realisation of matrices `exists_hasLinking`.
Departure: graph claspers are replaced by composites with the differences of three arcs and three
arcs with a Borromean window, joined to surgeries along Y-graphs by delta moves of words
(`sub_mem_of_hasLinking`). -/
theorem isDegreeLE_iff_exists_linearMap_lmo_graded
    (Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)) (hΦ : StrandChord.IsAssociator ℚ Φ)
    (hΦ' : StrandChord.IsGroupLike Φ) {g f : ℕ} (w v : NonAssocWord Unit) (hw : w.length = g)
    (hv : v.length = f) (M₀ : LagrangianClass g f) :
    (∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
      ∀ (P : Cobordism.InteriorPiece M) (k : ℕ)
        (G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
        (U : Fin k → Set P.space.carrier)
        (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier),
        (∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i)) →
        Pairwise (fun i j => Disjoint (U i) (U j)) →
          ∃ d : yGraphClass M₀, (∃ R : Cobordism g f,
              M.IsSurgeryAlong P (fun x : (Σ i : Fin k, Fin (G i).numEdges × Bool) => κ x.1 x.2)
                R) ∧
            ∀ R : Cobordism g f,
              M.IsSurgeryAlong P (fun x : (Σ i : Fin k, Fin (G i).numEdges × Bool) => κ x.1 x.2)
                R → Quot.mk _ R = d.1.1) ∧
    (∀ c : yGraphClass M₀, ∃! z : topSubstantial ℚ g f, IsLMOValue Φ w v c.1.1 z) ∧
    (∀ (n : ℕ) (u : yGraphClass M₀ → ℚ),
      IsDegreeLE (yGraphClass M₀) n u ↔
        ∃ φ : topSubstantial ℚ g f →ₗ[ℚ] ℚ,
          (∀ x : topSubstantial ℚ g f,
            x.1 ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (n + 1) → φ x = 0) ∧
          ∀ (c : yGraphClass M₀) (z : topSubstantial ℚ g f), IsLMOValue Φ w v c.1.1 z →
            u c = φ z) ∧
    ∀ Z : yGraphClass M₀ → topSubstantial ℚ g f, (∀ c, IsLMOValue Φ w v c.1.1 (Z c)) → ∀ i : ℕ,
      IsDegreeLE (yGraphClass M₀) i
          (fun c => JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) i
            (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f) (Z c).1)) ∧
        (∀ x ∈ yFiltration M₀ i,
          Finsupp.linearCombination ℚ (fun c => JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) i
              (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f) (Z c).1)) x = 0 ↔
            x ∈ yFiltration M₀ (i + 1)) ∧
        (yFiltration M₀ i).map
            (Finsupp.linearCombination ℚ fun c => JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) i
              (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f) (Z c).1)) =
          LinearMap.range ((JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) i).comp
            (JacobiSeries.yPart ℚ (Fin g ⊕ Fin f))) := by
  obtain ⟨hex, huniq, hcomp, hid⟩ := lmoValueLaws hΦ hΦ'
  have hlink : ReadsLinking Φ := readsLinking hΦ hΦ'
  have hfac : SurgeriesFactor pairE pairY := surgeriesFactor_pair
  obtain ⟨E, B, hP, hval⟩ := exists_pairCalculus Φ hΦ hΦ'
  have hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) L z, c.HasLinking L → IsLMOValue Φ w v c.1 z →
      z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
        JacobiSeries.iFilter ℚ _ 1 :=
    fun _ _ c L z hc hz => sub_expStruts_mem_iFilter_of_isLMOValue hΦ hΦ' hlink c L z hc hz
  obtain ⟨h₁, h₂⟩ := hP.isDegreeLE_iff (M₀ := M₀) hfac hw hv hex huniq hid hcomp hlin hval
  refine ⟨fun c M hM P k G U κ hG hd => ?_, h₁, h₂, fun Z hZ i => ?_⟩
  swap
  · obtain ⟨A, T, hT, hTsup, hTval⟩ :=
      hP.exists_surgeryMap hfac hw hv hex huniq hid hcomp hlin hval hZ i
    exact gradedQuotient_of_section Z A i
      (zMap_mem_iFilter hw hv hex huniq hid hcomp hfac
        (fun _ _ => hP.linking.pairValues_sub_mem_iFilter hlin) hZ (i + 1)) T hT hTsup hTval
  obtain ⟨d, ⟨R, hRd, hR⟩, -⟩ := existsUnique_yGraphClass_isSurgeryAlong c hM P hG hd
  refine ⟨d, ⟨R, hR⟩, fun R' hR' => ?_⟩
  have : IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) 1 P.space.carrier :=
    IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  rw [← hRd]
  exact Quot.sound (hR'.equivalent_of_isFramedTubes
    (isFramedTubes_sigma (fun i => (hG i).2) hd) hR)

end FiniteTypeFoundations
