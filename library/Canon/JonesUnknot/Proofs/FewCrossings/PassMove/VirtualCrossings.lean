import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes

/-!
# Virtual diagrams of a link have no fewer crossings than planar ones

A Gauss diagram that is virtually equivalent to that of a planar code is planar itself, or it has
more arrows than some equivalent planar code: along a path between the two, the lifts of peak
reduction erase crossings until the genus is zero.

## Main result

* `RefinedNotions.PassMove.isPlanar_or_exists_lt`
-/

noncomputable section

open Canon Canon.PairedPoints Function Relation

namespace RefinedNotions.PassMove

variable {P : Type} [DecidableEq P] [Finite P] {τ : Equiv.Perm P} {A X : PairedPoints P}

/-- A diagram that is reached from one of lower complexity lies on a level stretch above a third
one. -/
theorem exists_onLevel {m : ℕ ×ₗ ℕ} (hA : A.complexity τ < m)
    (h : ReflTransGen (fun C D => C.Adjacent D τ ∧ C.complexity τ ≤ m ∧ D.complexity τ ≤ m) A X)
    (hX : X.complexity τ = m) :
    ∃ A₀ A₁, A₀.complexity τ < m ∧ Reaches τ A A₀ ∧ OnLevel τ A₀ A₁ X := by
  induction h with
  | refl => exact absurd hX hA.ne
  | @tail X Y hAX hXY ih =>
    obtain ⟨hadj, hXm, -⟩ := hXY
    rcases hXm.lt_or_eq with hlt | heq
    · obtain ⟨γ, γ₀, hflat, hfit, hfit₀, ht⟩ := exists_top hadj.symm (hX.symm ▸ hlt)
      exact ⟨X, Y, hlt, ReflTransGen.mono (fun _ _ e => e.1) _ _ hAX, γ₀, γ, hflat, hfit, hfit₀, ht⟩
    · obtain ⟨A₀, A₁, hA₀, hr, γ₀, γ, hflat, hfit, hfit₀, ht⟩ := ih heq
      obtain ⟨γ', hflat', hfit', ht'⟩ := exists_level hflat hfit hadj (hX.trans heq.symm)
      exact ⟨A₀, A₁, hA₀, hr, γ₀, γ', hflat', hfit', hfit₀, ht.trans ht'⟩

/-- Erasing crossings lowers the complexity of a diagram that is reached from a lower one. -/
theorem exists_lower (h : Reaches τ A X) (hlt : A.complexity τ < X.complexity τ) :
    ∃ Y, Reaches τ A Y ∧ Y.complexity τ < X.complexity τ ∧ numVisits Y < numVisits X := by
  have hp := exists_path_complexity_le_max h
  rw [max_eq_right hlt.le] at hp
  obtain ⟨A₀, A₁, hA₀, hr, γ₀, γ, -, hfit, hfit₀, ht⟩ := exists_onLevel hlt hp rfl
  have hone : ∀ C : PairedPoints P × (P → A₁.FaceGroup τ),
      liftAt C (fun _ => PUnit.unit) = C.1 := fun C => by
    ext p : 2
    · exact C.1.liftKeep_mate_of_eq rfl
    · rfl
    · rfl
  obtain ⟨hj, hle⟩ := ht.joinedBelow_orbit (exists_fits_fitSet A₁) hfit₀
    (w := fun _ => PUnit.unit) (fun _ => rfl) (by rwa [hone])
  rw [hone] at hj hle
  have hlt' := hle.trans_lt hA₀
  refine ⟨_, hr.trans (ReflTransGen.mono (fun _ _ e => e.1) _ _ hj), hlt', ?_⟩
  have hX := hone (X, γ)
  rcases X.liftKeep_eq_or_numVisits_lt (w := fun p => γ p • PUnit.unit.{1})
    (w' := fun p => γ p • A₀.orbitPoint τ (A₁.faceLabel τ) γ₀ (fun _ => PUnit.unit.{1}) p)
    fun _ _ => rfl with e | e
  · exact absurd (congrArg (·.complexity τ) (e.trans hX)) hlt'.ne
  · exact e.trans_eq (congrArg numVisits hX)

/-- A diagram that is reached from a planar one is planar, or it contains a smaller planar one that
is reached as well. -/
theorem exists_planar (h : Reaches τ A X) (hA : A.formRank τ = 0) :
    X.formRank τ = 0 ∨ ∃ Y, Reaches τ A Y ∧ Y.formRank τ = 0 ∧ numVisits Y < numVisits X := by
  induction hm : X.complexity τ using WellFoundedLT.induction generalizing X with
  | _ m ih =>
  subst hm
  rcases le_or_gt (X.complexity τ) (A.complexity τ) with hle | hlt
  · left
    rcases Prod.Lex.toLex_le_toLex.1 hle with e | e <;> simp_all
  · obtain ⟨Y, hY, hYX, hn⟩ := exists_lower h hlt
    rcases ih _ hYX hY rfl with hY₀ | ⟨Z, hZ, hZ₀, hn'⟩
    · exact .inr ⟨Y, hY, hY₀, hn⟩
    · exact .inr ⟨Z, hZ, hZ₀, hn'.trans hn⟩

variable {G H : GaussDiagram} {f : Fin G.numArrows × Bool → P} {f' : Fin H.numArrows × Bool → P}

omit [DecidableEq P] [Finite P] in
/-- Each arrow of a Gauss diagram has two visits. -/
theorem numVisits_eq (hA : A.Realises τ G f) : numVisits A = 2 * G.numArrows := by
  have h : {p | A.mate p ≠ p} = Set.range f := Set.Subset.antisymm (fun p hp => hA.mem_range p hp)
    (Set.range_subset_iff.2 hA.mate_apply_ne)
  rw [numVisits, ← Set.coe_ofPred, h, Nat.card_range_of_injective hA.follows.injective,
    Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

/-- Diagrams joined by steps have virtually equivalent Gauss diagrams. -/
theorem isVirtuallyEquivalent_of_reaches (h : Reaches τ A X) (hA : A.Realises τ G f)
    (hX : X.Realises τ H f') : G.IsVirtuallyEquivalent H := by
  induction h generalizing H with
  | refl => exact .rel _ _ (Or.inl (hA.isIso hX))
  | @tail B C _ hs ih =>
    obtain ⟨K, k, hK⟩ := exists_realises τ B
    refine .trans _ _ _ (ih hK) ?_
    rcases hs with hs | hs
    · exact .rel _ _ (hs.virtualStep hK hX)
    · exact .symm _ _ (.rel _ _ (hs.virtualStep hX hK))

/-- Virtually equivalent Gauss diagrams are realised by diagrams joined by steps. -/
theorem exists_reaches_of_isVirtuallyEquivalent (h : G.IsVirtuallyEquivalent H) :
    ∃ (c N : ℕ) (_ : NeZero N) (A X : PairedPoints (Fin c × ZMod N)) (f : _) (f' : _),
      Reaches (roundCircles c N) A X ∧ A.Realises (roundCircles c N) G f ∧
        X.Realises (roundCircles c N) H f' := by
  obtain ⟨M₀, hM⟩ := h.exists_boundedPath
  let M := max M₀ G.numArrows
  let N := 2 * M + 2
  have hτ := roundCircles_injOn G.numCircles N
  have horb : G.numCircles = numCircleOrbits (roundCircles G.numCircles N) :=
    (numCircleOrbits_roundCircles _ N).symm
  obtain ⟨f, hf, -⟩ := exists_extension (X := Fin G.numArrows × Bool) hτ
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
        have : G.numArrows ≤ M := le_max_right _ _
        omega)
    G.next ((Nat.le_add_right _ _).trans G.numCircles_eq_numCircleOrbits.ge |>.trans horb.le)
    (Y := Empty) (f := Empty.elim) (e := Empty.elim) (h := Equiv.refl _)
    ⟨fun a => a.elim, fun a => a.elim⟩ ⟨fun a => a.elim, fun a => a.elim⟩
  obtain ⟨A, hA⟩ := exists_of_follows hf horb
  obtain ⟨X, f', hAX, hX⟩ := exists_reaches_of_boundedPath hτ (by omega)
    (ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1.trans (le_max_left M₀ G.numArrows),
      h.2.2.trans (le_max_left _ _)⟩) _ _ hM) hA
  exact ⟨_, N, inferInstance, A, X, f, f', hAX, hA, hX⟩

/-- **A virtual diagram of a planar link is planar or has more crossings than some planar one.** -/
theorem isPlanar_or_exists_lt {D : LinkDiagram} (hD : D.IsPlanar)
    (h : D.gaussDiagram.IsVirtuallyEquivalent G) :
    G.toLinkDiagram.IsPlanar ∧ D.ReidemeisterEquiv G.toLinkDiagram ∨
      ∃ D' : LinkDiagram, D'.IsPlanar ∧ D'.numCrossings < G.numArrows ∧ D.ReidemeisterEquiv D' := by
  have hmk : ∀ {H : GaussDiagram}, H.toLinkDiagram.IsPlanar →
      D.gaussDiagram.IsVirtuallyEquivalent H → D.ReidemeisterEquiv H.toLinkDiagram := fun hp e =>
    LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent hD hp (by
      rwa [GaussDiagram.gaussDiagram_toLinkDiagram_eq])
  obtain ⟨c, N, _, A, X, f, f', hAX, hA, hX⟩ := exists_reaches_of_isVirtuallyEquivalent h
  rcases exists_planar hAX (hA.formRank_eq_zero hD) with hX₀ | ⟨Y, hY, hY₀, hn⟩
  · have hp := hX.isPlanar_toLinkDiagram hX₀
    exact .inl ⟨hp, hmk hp h⟩
  · obtain ⟨H, k, hH⟩ := exists_realises (roundCircles c N) Y
    have hp := hH.isPlanar_toLinkDiagram hY₀
    rw [numVisits_eq hH, numVisits_eq hX] at hn
    exact .inr ⟨_, hp, Nat.lt_of_mul_lt_mul_left hn,
      hmk hp (isVirtuallyEquivalent_of_reaches hY hA hH)⟩

/-- A virtual diagram of a planar link has no fewer crossings than some planar one. -/
theorem exists_isPlanar_of_isVirtuallyEquivalent {D : LinkDiagram} (hD : D.IsPlanar)
    (h : D.gaussDiagram.IsVirtuallyEquivalent G) :
    ∃ D' : LinkDiagram, D'.IsPlanar ∧ D'.numCrossings ≤ G.numArrows ∧ D.ReidemeisterEquiv D' := by
  rcases isPlanar_or_exists_lt hD h with ⟨hp, e⟩ | ⟨D', hp, hlt, e⟩
  exacts [⟨_, hp, le_rfl, e⟩, ⟨D', hp, hlt.le, e⟩]

end RefinedNotions.PassMove
