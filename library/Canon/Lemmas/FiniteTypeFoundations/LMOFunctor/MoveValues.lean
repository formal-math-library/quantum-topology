import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegralPull
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReverseValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwistInvariance
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwistShedding
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheLinking
import Canon.Lemmas.Analysis.GaussLinking.Integrality

/-!
# Values of framed tangles and the moves between presentations

A framed tangle has a value if some diagram of it with given boundary words has this value, its
arcs named by their places. Such values do not depend on the diagram, pass along isotopies with
reversal and renumbering of components, and do not see a factorised twist move.

## Main definitions and results

* `FiniteTypeFoundations.AdmitsValue`: the values of a framed tangle.
* `FiniteTypeFoundations.AdmitsValue.of_presents`: read on any diagram.
* `FiniteTypeFoundations.AdmitsValue.of_fixedEndIsotopic`: isotopy, reversal, renumbering.
* `FiniteTypeFoundations.admitsValue_iff_of_factorisation`: the twist move.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Matrix TangleB
open StrandChord.CompletedChordAlgebra (pull IsComulSquare)
open Autonomous.WordCat (Slab IsPath)
open CategoryTheory MonoidalCategory

section Renaming

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Series with one closing keep one when the strands are renamed. -/
theorem completedChordsToJacobi_pull_equiv_congr (e : X ≃ Z) {closed : X → Bool}
    {u u' : CompletedChordAlgebra ℚ X}
    (h : completedChordsToJacobi ℚ closed u = completedChordsToJacobi ℚ closed u') :
    completedChordsToJacobi ℚ (fun z => closed (e.symm z)) (pull ℚ (fun z => some (e.symm z)) u) =
      completedChordsToJacobi ℚ (fun z => closed (e.symm z))
        (pull ℚ (fun z => some (e.symm z)) u') := by
  have hjoin : IsJoining (skeletonKinds closed) (skeletonKinds fun z => closed (e.symm z))
      (embedPieces e) := by
    refine ⟨(isJoining_embedPieces e).toIsCutting, fun z => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [embedPieces_apply e.injective]
    cases hw : closed w with
    | true => exact Or.inl ⟨w, rfl, by simp [skeletonKinds, hw], by simp [skeletonKinds, hw]⟩
    | false =>
      exact Or.inr ⟨fun t ht => by simp [skeletonKinds, List.mem_singleton.mp ht, hw],
        Or.inl (by simp [skeletonKinds, hw])⟩
  refine Subtype.ext (funext fun d => ?_)
  have key : ∀ v : CompletedChordAlgebra ℚ X,
      (completedChordsToJacobi ℚ (fun z => closed (e.symm z))
        (pull ℚ (fun z => some (e.symm z)) v)).1 d =
      joinSpace ℚ hjoin ((completedChordsToJacobi ℚ closed v).1 d) := fun v => by
    rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply,
      CompletedChordAlgebra.component_pull, ← closeStrands_chordsToJacobi closed,
      ← closeStrands_chordsToJacobi fun z => closed (e.symm z),
      chordsToJacobi_pull_embed e.injective
        (fun x y => by rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]),
      closeStrands_joinSpace _ _ (isJoining_embedPieces e) hjoin]
  rw [key, key, h]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
/-- Renaming keeps the places of the ends. -/
theorem QTangleDecomposition.renamed_places (D : QTangleDecomposition X) (e : X ≃ Z) (x : X) :
    (D.renamed e).entryPlace (e x) = D.entryPlace x ∧
      (D.renamed e).exitPlace (e x) = D.exitPlace x := by
  simp [entryPlace, exitPlace, QTangleDecomposition.renamed, QTangleDecomposition.isUp]

end Renaming

section Presented

variable {X : Type} {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
  {S : FramedTangleB a c}

/-- The circles of a presenting diagram are the components named by circles. -/
theorem QTangleDecomposition.Presents.closed_eq (h : D.Presents e S) (x : X) :
    D.closed x = (e x).isRight := by
  obtain ⟨T, -, -, ⟨hc, -⟩, -⟩ := h
  exact hc x

/-- The words at the two ends of a presented tangle are those of the diagram. -/
theorem QTangleDecomposition.Presents.signs_eq (h : D.Presents e S) {v w : List Bool}
    {F : FramedHom v w} (hF : F.IsClassOf S) :
    boundarySigns D.bottom = v ∧ boundarySigns D.top = w := by
  obtain ⟨⟨hb, ht⟩, -⟩ := h.isClassOf_slabWord
  obtain ⟨⟨hb', ht'⟩, -⟩ := hF
  exact ⟨hb.symm.trans hb', ht.symm.trans ht'⟩

/-- **Two circles of a diagram cross evenly.** -/
theorem QTangleDecomposition.Presents.even_writhe_circles [DecidableEq X] (h : D.Presents e S)
    {x y : X} (hxy : x ≠ y) (hx : D.closed x = true) (hy : D.closed y = true) :
    Even (D.writhe x y) := by
  rw [h.closed_eq, Sum.isRight_iff] at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain rfl : x = e.symm (.inr i) := (e.symm_apply_eq.mpr hi.symm).symm
  obtain rfl : y = e.symm (.inr j) := (e.symm_apply_eq.mpr hj.symm).symm
  have hij : i ≠ j := fun e' => hxy (by rw [e'])
  obtain ⟨T, -, hdr, -, -⟩ := h.exists_draws_linking
  obtain ⟨m, hm⟩ := GaussLinking.exists_int_gaussLinking (T := 1)
    ((T.toTangleB.circle_contDiff i).of_le (by exact_mod_cast le_top))
    ((T.toTangleB.circle_contDiff j).of_le (by exact_mod_cast le_top))
    (T.toTangleB.circle_periodic i) (T.toTangleB.circle_periodic j)
    (fun s t e' => hij (T.toTangleB.circle_eq_imp e').1)
  rw [hdr.gaussLinking_eq_writhe hij] at hm
  refine ⟨m, ?_⟩
  have : (D.writhe (e.symm (.inr i)) (e.symm (.inr j)) : ℝ) = 2 * m := by
    have hpi := Real.pi_ne_zero
    field_simp at hm
    linarith
  have h2 : D.writhe (e.symm (.inr i)) (e.symm (.inr j)) = 2 * m := by exact_mod_cast this
  omega

end Presented

/-- Tangles of one height with the same end points have the same ends on the left. -/
theorem endRank_eq_of_endPoint_eq {a c c' : ℕ} {T : TangleB a c} {T' : TangleB a c'}
    (hh : T.height = T'.height) (h : ∀ d, T'.endPoint d = T.endPoint d) (d : Fin a × Bool) :
    (T'.IsTopEnd d ↔ T.IsTopEnd d) ∧ endRank T' d = endRank T d := by
  simp only [endRank, IsTopEnd, h, hh, and_self, iff_self]

variable {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)} {tw bw : NonAssocWord Bool}
  {z : JacobiSeries ℚ (ArcIndex g f)}

/-- The framed tangle `S` **has the value `z`** on some diagram with the boundary words `tw` and
`bw` whose arcs are named by the places where they enter. -/
def AdmitsValue (Φ : CompletedChordAlgebra ℚ (Fin 3)) (tw bw : NonAssocWord Bool)
    (S : FramedTangleB (g + f) k) (z : JacobiSeries ℚ (ArcIndex g f)) : Prop :=
  ∃ (D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)) (e : ArcIndex g f ⊕ Fin k ≃ Fin (g + f) ⊕ Fin k),
    D.Presents e S ∧ D.closed = Sum.isRight ∧ D.top = tw ∧ D.bottom = bw ∧
    (∀ a, D.entryPlace (.inl a) = endPlace a false) ∧ ∃ Lk, IsSurgeryValue Φ D Lk z

variable {S : FramedTangleB (g + f) k}

/-- **Read on any diagram.** -/
theorem AdmitsValue.of_presents (h : AdmitsValue Φ tw bw S z) (hΦ : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) {D' : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    {e' : ArcIndex g f ⊕ Fin k ≃ Fin (g + f) ⊕ Fin k} (hD' : D'.Presents e' S)
    (hc' : D'.closed = Sum.isRight) (ht' : D'.top = tw) (hb' : D'.bottom = bw)
    (hp' : ∀ a, D'.entryPlace (.inl a) = endPlace a false) :
    ∃ Lk, IsSurgeryValue Φ D' Lk z := by
  obtain ⟨D, e, hD, hc, ht, hb, hp, Lk, hv⟩ := h
  set π := e.trans e'.symm with hπ
  have hπl : ∀ a, π (.inl a) = .inl a := fun a => by
    obtain ⟨i, hi⟩ : ∃ i, e (.inl a) = .inl i := by
      have := hD.closed_eq (.inl a)
      rw [hc] at this
      rcases he : e (.inl a) with i | i
      · exact ⟨i, rfl⟩
      · simp [he] at this
    have hi' : e' (π (.inl a)) = .inl i := by simp [π, hi]
    obtain ⟨t₁, r₁⟩ := hD.entryPlace_eq hi
    obtain ⟨t₂, r₂⟩ := hD'.entryPlace_eq hi'
    refine D'.eq_of_entryPlace_eq (by rw [hD'.closed_eq, hi']; rfl) (by rw [hc']; rfl) ?_
    rw [hp' a, ← hp a]
    exact Prod.ext (Bool.eq_iff_iff.mpr (t₂.trans t₁.symm)) (r₂.trans r₁.symm)
  have hπr : ∀ i, ∃ j, π (.inr i) = .inr j := fun i => by
    rcases hj : π (.inr i) with a | j
    · exact absurd (π.injective (hj.trans (hπl a).symm)) (by simp)
    · exact ⟨j, rfl⟩
  choose ρ hρ using hπr
  have hρb : Function.Bijective ρ := Finite.injective_iff_bijective.mp fun i j e' =>
    Sum.inr_injective (π.injective (by rw [hρ, hρ, e']))
  have hE : π = Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective ρ hρb) := by
    refine Equiv.ext fun x => ?_
    rcases x with a | i
    · exact hπl a
    · exact hρ i
  have hren : (D.renamed π).Presents e' S := by
    have := hD.renamed π
    rwa [show π.symm.trans e = e' from Equiv.ext fun x => by simp [π]] at this
  rw [hE] at hren
  refine ⟨_, (hv.renamed (Equiv.ofBijective ρ hρb)).of_eq ?_
    (hren.completedChordsToJacobi_withNu_eq hΦ hG hD' (ht.trans ht'.symm) (hb.trans hb'.symm) _)⟩
  funext x
  rw [hren.closed_eq, hD'.closed_eq]

/-- **Isotopy with fixed ends after reversing closed components.** -/
theorem AdmitsValue.of_fixedEndIsotopic (h : AdmitsValue Φ tw bw S z) (hΦ : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) (r : Fin k → Bool) {S' : FramedTangleB (g + f) k}
    (hS : (S.reverse (fun _ => false) r).FixedEndIsotopic S') : AdmitsValue Φ tw bw S' z := by
  obtain ⟨D, e, hD, hc, ht, hb, hp, Lk, hv⟩ := h
  set R : ArcIndex g f ⊕ Fin k → Bool := fun x => Sum.elim (fun _ => false) r (e x)
  have hR : ∀ x, R x = true → D.closed x = true := fun x hx => by
    rw [hD.closed_eq]
    rcases he : e x with i | i <;> simp [R, he] at hx ⊢
  obtain ⟨D₁, hrev, hD₁⟩ := hD.exists_isReversalOf R hR
  rw [show (fun i => R (e.symm (Sum.inr i))) = r from funext fun i => by simp [R]] at hD₁
  obtain ⟨σ, τ, -, hD₁'⟩ := hD₁.exists_renumber hS
  have harc : ∀ a, R (.inl a) = false := fun a => Bool.eq_false_iff.mpr fun hx => by
    simpa [hc] using hR _ hx
  refine ⟨D₁, _, hD₁', hrev.closed.trans hc, hrev.top.trans ht, hrev.bottom.trans hb, fun a => ?_,
    _, hv.turn hΦ hG (fun i => R (.inr i)) ?_⟩
  · have hu := hrev.isUp (.inl a) _ (D.walk_head_mem (.inl a))
    rw [harc, Bool.xor_false] at hu
    rw [← hp a, QTangleDecomposition.entryPlace, QTangleDecomposition.entryPlace, hrev.walk_same _ (harc a), hu]
  · rw [show Sum.elim (fun _ => false) (fun i => R (.inr i)) = R from funext fun x => by
      rcases x with a | i
      · exact (harc a).symm
      · rfl]
    exact hrev

/-- An arc of the tangle for every arc of a bottom-top tangle, from the places of a diagram. -/
theorem exists_arc_numbering {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    {e : ArcIndex g f ⊕ Fin k ≃ Fin (g + f) ⊕ Fin k} (hD : D.Presents e S)
    (hc : D.closed = Sum.isRight) (hp : ∀ a, D.entryPlace (.inl a) = endPlace a false) :
    ∃ em : ArcIndex g f ≃ Fin (g + f), ∀ a,
      ((endPlace a false).1 = true ↔ S.toTangleB.IsTopEnd (em a, false)) ∧
        (endPlace a false).2 = endRank S.toTangleB (em a, false) := by
  have hl : ∀ a, ∃ i, e (.inl a) = .inl i := fun a => by
    have := hD.closed_eq (.inl a)
    rw [hc] at this
    rcases he : e (.inl a) with i | i
    · exact ⟨i, rfl⟩
    · simp [he] at this
  choose m hm using hl
  have hb : Function.Bijective m := by
    refine (Fintype.bijective_iff_injective_and_card m).mpr
      ⟨fun a b h => Sum.inl_injective (e.injective (by rw [hm, hm, h])), by simp⟩
  refine ⟨Equiv.ofBijective m hb, fun a => ?_⟩
  rw [← hp a]
  exact hD.entryPlace_eq (hm a)

/-- A diagram with the levels of one of the class, named as given. -/
theorem exists_renamed_presents_of_isClassOf {Y : Type} {a c : ℕ} {v w : List Bool}
    {E : QTangleDecomposition Y} {f : RibbonCat.ofList v ⟶ RibbonCat.ofList w}
    {h : IsPath v E.slabWord w} (hE : RibbonCat.ofWord E.slabWord h = f)
    (hv : boundarySigns E.bottom = v) (hw : boundarySigns E.top = w) {S : FramedTangleB a c}
    (hS : (FramedHom.stacking.real f).IsClassOf S) :
    ∃ π : Y ≃ Fin a ⊕ Fin c, E.Presents π S := by
  subst hE
  rw [FramedHom.Stacking.real_ofWord] at hS
  obtain ⟨P, hl, ht, hb, hP⟩ :=
    E.exists_presents_of_isClassOf (Equiv.refl (Fin a ⊕ Fin c)) rfl hv hw hS
  obtain ⟨π, hπ, hwalk⟩ := P.exists_equiv_of_levels_eq E hl ht
  refine ⟨π, ?_⟩
  have h' := hP.renamed π.symm
  rw [Equiv.symm_symm, Equiv.trans_refl] at h'
  exact h'.congr_diagram hl ht (funext fun y => hπ.closed y) (funext hwalk)

/-- **The twist move, factorised, keeps values.** -/
theorem admitsValue_iff_of_factorisation (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hB2 : IntegratesTwistedCircle Φ ε)
    {S₁ : FramedTangleB (g + f) (k + 1)} {S' : FramedTangleB (g + f) k}
    (hh : S₁.height = S'.height) (hend : ∀ d, S'.toTangleB.endPoint d = S₁.toTangleB.endPoint d)
    {v t w p : List Bool}
    (L : RibbonCat.ofList v ⟶ RibbonCat.ofList w ⊗ RibbonCat.ofList p)
    (U : RibbonCat.ofList w ⊗ RibbonCat.ofList p ⟶ RibbonCat.ofList t)
    (h₁ : (FramedHom.stacking.real
      (L ≫ RibbonCat.twistedCircle ε w ▷ RibbonCat.ofList p ≫ U)).IsClassOf S₁)
    (h₀ : (FramedHom.stacking.real (L ≫ U)).IsClassOf S') :
    AdmitsValue Φ tw bw S₁ z ↔ AdmitsValue Φ tw bw S' z := by
  classical
  have key : ∀ em : ArcIndex g f ≃ Fin (g + f), boundarySigns bw = v → boundarySigns tw = t →
      (∀ a, ((endPlace a false).1 = true ↔ S'.toTangleB.IsTopEnd (em a, false)) ∧
        (endPlace a false).2 = endRank S'.toTangleB (em a, false)) →
      (AdmitsValue Φ tw bw S₁ z ↔ AdmitsValue Φ tw bw S' z) := by
    intro em hbv htt hem
    obtain ⟨n, E₁, E₀, hshed, hends, hE₁t, hE₁b, hE₀t, hE₀b, ⟨p₁, hw₁⟩, ⟨p₀, hw₀⟩⟩ :=
      exists_shedsCircle_factorisation hG hB2 L U hbv htt
    obtain ⟨π, hπ⟩ := exists_renamed_presents_of_isClassOf hw₀ (by rw [hE₀b, hbv])
      (by rw [hE₀t, htt]) h₀
    obtain ⟨π₁, hπ₁⟩ := exists_renamed_presents_of_isClassOf hw₁ (by rw [hE₁b, hbv])
      (by rw [hE₁t, htt]) h₁
    let φ : Fin n ≃ ArcIndex g f ⊕ Fin k := π.trans (Equiv.sumCongr em.symm (Equiv.refl _))
    let φs : Fin n ⊕ Fin 1 ≃ (ArcIndex g f ⊕ Fin k) ⊕ Fin 1 := Equiv.sumCongr φ (Equiv.refl _)
    let ξ : (ArcIndex g f ⊕ Fin k) ⊕ Fin 1 ≃ ArcIndex g f ⊕ Fin (k + 1) :=
      (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)
    let D₀ := E₀.renamed φ
    let D₁ := E₁.renamed (φs.trans ξ)
    have hc₀E : ∀ x, E₀.closed x = (φ x).isRight := fun x => by
      rw [hπ.closed_eq]
      simp only [φ, Equiv.trans_apply, Equiv.sumCongr_apply]
      rcases π x with i | i <;> rfl
    have hc₀ : D₀.closed = Sum.isRight := funext fun x => by
      change E₀.closed (φ.symm x) = _
      rw [hc₀E, φ.apply_symm_apply]
    have hc₁ : D₁.closed = Sum.isRight := funext fun x => by
      obtain ⟨y, rfl⟩ := (φs.trans ξ).surjective x
      change E₁.closed ((φs.trans ξ).symm _) = _
      rw [Equiv.symm_apply_apply, hshed.closed]
      rcases y with y | i
      · rcases hy : φ y with a | j <;> simp [φs, ξ, hy, hc₀E]
      · simp [φs, ξ]
    have hp₀ : ∀ a, D₀.entryPlace (.inl a) = endPlace a false := fun a => by
      have hx : (φ.symm.trans π) (.inl a) = .inl (em a) := by simp [φ]
      obtain ⟨h1, h2⟩ := (hπ.renamed φ).entryPlace_eq hx
      exact Prod.ext (Bool.eq_iff_iff.mpr (h1.trans (hem a).1.symm)) (h2.trans (hem a).2.symm)
    have hp₁ : ∀ a, D₁.entryPlace (.inl a) = endPlace a false := fun a => by
      obtain ⟨y, hy⟩ := φ.surjective (.inl a)
      have hcy : E₀.closed y = false := by rw [hc₀E, hy]; rfl
      have e₁ : (φs.trans ξ) (.inl y) = .inl a := by simp [φs, ξ, hy]
      rw [← e₁, (E₁.renamed_places _ _).1, (hends y hcy).1, ← hp₀ a, ← hy]
      exact (E₀.renamed_places φ y).1.symm
    -- the series
    obtain ⟨hcl, Y, y, hY, hYc, hY0, hyc, hy0, eY, ey⟩ :=
      hshed.addNu hG fun x => if E₀.closed x then 1 else 0
    have hdet : (Matrix.of fun _ _ : Fin 1 => (ε : ℚ)).det ≠ 0 := by
      rcases hε with rfl | rfl <;> simp
    have hYp := hY.pull hdet
      (fun x : (ArcIndex g f ⊕ Fin k) ⊕ Fin 1 => some (φs.symm x)) (fun s => by simp [φs])
    rw [show (fun c : ArcIndex g f ⊕ Fin k => (some (φs.symm (Sum.inl c))).bind Sum.getLeft?) =
      fun c => some (φ.symm c) from funext fun c => by simp [φs]] at hYp
    have hE0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 0
        (pull ℚ (fun x => some (φs.symm x)) Y) = 1 := by
      rw [CompletedChordAlgebra.component_pull, hY0, map_one]
    have he₀ : completedChordsToJacobi ℚ Sum.isRight (pull ℚ (fun c => some (φ.symm c)) y) =
        completedChordsToJacobi ℚ Sum.isRight
          (D₀.withNu Φ fun x => D₀.numMinima x + if Sum.isRight x then 1 else 0) := by
      rw [show (D₀.withNu Φ fun x => D₀.numMinima x + if Sum.isRight x then 1 else 0) =
          pull ℚ (fun x => some (φ.symm x))
            (E₀.withNu Φ fun w => E₀.numMinima w + if E₀.closed w then 1 else 0) from
        (congrArg (D₀.withNu Φ) (funext fun x => by
          simp only [D₀, QTangleDecomposition.numMinima_renamed, hc₀E, φ.apply_symm_apply])).trans
          (QTangleDecomposition.withNu_renamed Φ E₀ φ _), ← hc₀]
      exact completedChordsToJacobi_pull_equiv_congr φ ey
    have he₁ : completedChordsToJacobi ℚ Sum.isRight (pull ℚ (fun x => some (ξ.symm x))
          (pull ℚ (fun x => some (φs.symm x)) Y)) =
        completedChordsToJacobi ℚ Sum.isRight
          (D₁.withNu Φ fun x => D₁.numMinima x + if Sum.isRight x then 1 else 0) := by
      rw [show (D₁.withNu Φ fun x => D₁.numMinima x + if Sum.isRight x then 1 else 0) =
          pull ℚ (fun x => some ((φs.trans ξ).symm x)) (E₁.withNu Φ fun w => E₁.numMinima w +
            Sum.elim (fun x => if E₀.closed x then 1 else 0) (fun _ => 1) w) from
        (congrArg (D₁.withNu Φ) (funext fun x => by
          simp only [D₁, QTangleDecomposition.numMinima_renamed]
          obtain ⟨y, rfl⟩ := (φs.trans ξ).surjective x
          rw [Equiv.symm_apply_apply]
          rcases y with y | i
          · rcases hy : φ y with a | j <;> simp [φs, ξ, hy, hc₀E]
          · simp [φs, ξ])).trans (QTangleDecomposition.withNu_renamed Φ E₁ (φs.trans ξ) _),
        ← hc₁, CompletedChordAlgebra.pull_pull]
      exact completedChordsToJacobi_pull_equiv_congr (φs.trans ξ) eY
    let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j =>
      if i = j then D₁.writhe (.inr i) (.inr j) else D₁.writhe (.inr i) (.inr j) / 2
    have hEs : E.IsSymm := Matrix.IsSymm.ext fun i j => by
      by_cases hij : i = j
      · subst hij; rfl
      · simp [E, hij, Ne.symm hij, D₁.writhe_symm (.inr i)]
    have hπ₁' := hπ₁.renamed (φs.trans ξ)
    have hE : ∀ i j, TangleSpace.chordCount ℚ (skeletonKinds Sum.isRight) (.inr i) (.inr j)
        ((completedChordsToJacobi ℚ Sum.isRight
          (D₁.withNu Φ fun x => D₁.numMinima x + if Sum.isRight x then 1 else 0)).1 1) =
        (if i = j then 1 / 2 else 1) * (E i j : ℚ) := fun i j => by
      have h := D₁.chordCount_integralNu hΦ hG Sum.isRight (.inr i) (.inr j)
      rw [QTangleDecomposition.integralNu, hc₁] at h
      rw [h]
      by_cases hij : i = j
      · subst hij
        simp only [E, Matrix.of_apply, if_true]
        ring
      · obtain ⟨m, hm⟩ := hπ₁'.even_writhe_circles (x := .inr i) (y := .inr j) (by simp [hij])
          (by rw [show (E₁.renamed (φs.trans ξ)).closed = Sum.isRight from hc₁]; rfl)
          (by rw [show (E₁.renamed (φs.trans ξ)).closed = Sum.isRight from hc₁]; rfl)
        simp only [E, Matrix.of_apply, if_neg hij]
        rw [show D₁.writhe (.inr i) (.inr j) = m + m from hm,
          show (m + m) / 2 = m by omega]
        push_cast
        ring
    have hiff := isSurgeryValue_iff_of_integratesTo (z := z) (D' := D₀) (D₁ := D₁) hG hε hYp
      (hYc.pull _) hE0 (hyc.pull _)
      (by rw [CompletedChordAlgebra.component_pull, hy0, map_one]) finSumFinEquiv hc₁ hc₀ he₁ he₀
      hEs hE
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨D₀, _, hπ.renamed φ, hc₀, hE₀t, hE₀b, hp₀,
        hiff.mp (h.of_presents hΦ hG hπ₁' hc₁ hE₁t hE₁b hp₁)⟩
    · exact ⟨D₁, _, hπ₁', hc₁, hE₁t, hE₁b, hp₁,
        hiff.mpr (h.of_presents hΦ hG (hπ.renamed φ) hc₀ hE₀t hE₀b hp₀)⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨D, e, hD, hc, ht, hb, hp, -⟩ := id h
    obtain ⟨em, hem⟩ := exists_arc_numbering hD hc hp
    obtain ⟨hbv, htt⟩ := hD.signs_eq h₁
    refine (key em (hb ▸ hbv) (ht ▸ htt) fun a => ?_).mp h
    obtain ⟨h1, h2⟩ := endRank_eq_of_endPoint_eq hh hend (em a, false)
    exact ⟨(hem a).1.trans h1.symm, (hem a).2.trans h2.symm⟩
  · obtain ⟨D, e, hD, hc, ht, hb, hp, -⟩ := id h
    obtain ⟨em, hem⟩ := exists_arc_numbering hD hc hp
    obtain ⟨hbv, htt⟩ := hD.signs_eq h₀
    exact (key em (hb ▸ hbv) (ht ▸ htt) hem).mpr h

end FiniteTypeFoundations

end
