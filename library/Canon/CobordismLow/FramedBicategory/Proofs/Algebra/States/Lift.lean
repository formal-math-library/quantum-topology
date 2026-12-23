import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Colours

/-!
# Colouring the insertions of a pasting of cusps

Among coherence cells and cusps the two adjoints of the evaluation are never created, duplicated
or removed. So when each of their occurrences in the source of such a pasting has a colour, the
pasting is the one under a coloured pasting, whose target has the same colours in some order.

## Main results

* `CobordismLow.FreeFramed.exists_coloured_lift`: pastings of cusps lift to coloured ones.
-/

namespace CobordismLow.FreeFramed

open Canon Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point plusWord minusWord)

variable {ι : Type} (kind : ι → Bool)

/-- The coloured sentences over a sentence, one symbol deep. -/
private def Over : ∀ {a b : Word Point}, Sentence Elbow a b →
    Sentence (ColouredElbow ι) a b → Prop
  | _, _, .of e, f => ∃ h, f = .of h ∧ h.forget kind = e
  | _, _, .comp g h, f =>
    ∃ g' h', f = .comp g' h' ∧ forgetColours kind g' = g ∧ forgetColours kind h' = h
  | _, _, .tensor g h, f =>
    ∃ g' h', f = .tensor g' h' ∧ forgetColours kind g' = g ∧ forgetColours kind h' = h
  | _, _, .id a, f => f = .id a
  | _, _, .idInv a, f => f = .idInv a
  | _, _, .assoc a b c, f => f = .assoc a b c
  | _, _, .assocInv a b c, f => f = .assocInv a b c
  | _, _, .leftUnitor a, f => f = .leftUnitor a
  | _, _, .leftUnitorInv a, f => f = .leftUnitorInv a
  | _, _, .rightUnitor a, f => f = .rightUnitor a
  | _, _, .rightUnitorInv a, f => f = .rightUnitorInv a
  | _, _, .braiding a b, f => f = .braiding a b
  | _, _, .braidingInv a b, f => f = .braidingInv a b

/-- A coloured sentence is over the one under it. -/
private theorem over_of_eq {a b : Word Point} {f : Sentence (ColouredElbow ι) a b}
    {f₀ : Sentence Elbow a b} (h : forgetColours kind f = f₀) : Over kind f₀ f := by
  subst h
  cases f <;> simp [Over]

/-- The only elbow over the evaluation is the evaluation. -/
private theorem eq_ev {h : ColouredElbow ι (.tensor plusWord minusWord) .unit}
    (_ : h.forget kind = .ev) : h = .ev := by
  cases h; rfl

/-- The only elbow over the coevaluation is the coevaluation. -/
private theorem eq_coev {h : ColouredElbow ι .unit (.tensor plusWord minusWord)}
    (e : h.forget kind = .coev) : h = .coev := by
  cases h with
  | coev => rfl
  | ins i => cases hi : kind i <;> simp [ColouredElbow.forget, hi] at e

/-- A sentence over one without colours is that sentence. -/
private theorem eq_of_colourless : ∀ {a b : Word Point} (u : Sentence (ColouredElbow ι) a b),
    sentenceColours u = [] → ∀ {f}, forgetColours kind f = forgetColours kind u → f = u
  | _, _, .of x, hu, f, h => by
    obtain ⟨y, rfl, hy⟩ := over_of_eq kind h
    cases x with
    | ev => rw [eq_ev kind hy]
    | coev => rw [eq_coev kind hy]
    | ins i => simp at hu
  | _, _, .comp u v, hu, f, h => by
    obtain ⟨u', v', rfl, hu', hv'⟩ := over_of_eq kind h
    obtain ⟨hu₀, hv₀⟩ := List.append_eq_nil_iff.1 hu
    rw [eq_of_colourless u hu₀ hu', eq_of_colourless v hv₀ hv']
  | _, _, .tensor u v, hu, f, h => by
    obtain ⟨u', v', rfl, hu', hv'⟩ := over_of_eq kind h
    obtain ⟨hu₀, hv₀⟩ := List.append_eq_nil_iff.1 hu
    rw [eq_of_colourless u hu₀ hu', eq_of_colourless v hv₀ hv']
  | _, _, .id _, _, _, h => over_of_eq kind h
  | _, _, .idInv _, _, _, h => over_of_eq kind h
  | _, _, .assoc _ _ _, _, _, h => over_of_eq kind h
  | _, _, .assocInv _ _ _, _, _, h => over_of_eq kind h
  | _, _, .leftUnitor _, _, _, h => over_of_eq kind h
  | _, _, .leftUnitorInv _, _, _, h => over_of_eq kind h
  | _, _, .rightUnitor _, _, _, h => over_of_eq kind h
  | _, _, .rightUnitorInv _, _, _, h => over_of_eq kind h
  | _, _, .braiding _ _, _, _, h => over_of_eq kind h
  | _, _, .braidingInv _ _, _, _, h => over_of_eq kind h

/-- The lifts of a pasting from a coloured source. -/
private abbrev Lifts {a b : Word Point} {f g : Sentence Elbow a b}
    (π : (restrictComputad cusps).Paragraph f g) : Prop :=
  ∀ f' : Sentence (ColouredElbow ι) a b, forgetColours kind f' = f →
    ∃ (g' : Sentence (ColouredElbow ι) a b) (π' : (colouredCusps ι).Paragraph f' g'),
      forgetColours kind g' = g ∧ (sentenceColours g').Perm (sentenceColours f') ∧
        HEq (forgetParagraph kind π') π

/-- The cusps lift. -/
private theorem lifts_cusp : ∀ {a b : Word Point} {f g : Sentence Elbow a b}
    (η : (restrictComputad cusps).Hom₂ f g), Lifts (ι := ι) kind (Paragraph.of η)
  | _, _, _, _, ⟨.cuspPlusDeath, _⟩ => fun f' h => by
    obtain rfl := eq_of_colourless kind colouredZigzagPlus rfl h
    exact ⟨.id _, .of .plusDeath, rfl, .refl _, heq_of_eq rfl⟩
  | _, _, _, _, ⟨.cuspPlusBirth, _⟩ => fun f' h => by
    obtain rfl : f' = .id plusWord := over_of_eq kind h
    exact ⟨colouredZigzagPlus, .of .plusBirth, rfl, .refl _, heq_of_eq rfl⟩
  | _, _, _, _, ⟨.cuspMinusDeath, _⟩ => fun f' h => by
    obtain rfl := eq_of_colourless kind colouredZigzagMinus rfl h
    exact ⟨.id _, .of .minusDeath, rfl, .refl _, heq_of_eq rfl⟩
  | _, _, _, _, ⟨.cuspMinusBirth, _⟩ => fun f' h => by
    obtain rfl : f' = .id minusWord := over_of_eq kind h
    exact ⟨colouredZigzagMinus, .of .minusBirth, rfl, .refl _, heq_of_eq rfl⟩

/-- A coloured coherence cell lifts the cell under it. -/
private theorem lift_of_coherence {a b : Word Point} {f' g' : Sentence (ColouredElbow ι) a b}
    (c' : (colouredCusps ι).Coherence f' g')
    (hp : (sentenceColours g').Perm (sentenceColours f')) :
    ∃ (g'' : Sentence (ColouredElbow ι) a b) (π' : (colouredCusps ι).Paragraph f' g''),
      forgetColours kind g'' = forgetColours kind g' ∧
        (sentenceColours g'').Perm (sentenceColours f') ∧
          HEq (forgetParagraph kind π')
            (Paragraph.coh (G := restrictComputad cusps)
              (substituteCoherence (C := ColouredCusp ι) (forgetElbow kind) c')) :=
  ⟨g', .coh c', rfl, hp, heq_of_eq rfl⟩

/-- The inverse of a coloured coherence cell lifts the inverse of the cell under it. -/
private theorem lift_of_coherenceInv {a b : Word Point} {f' g' : Sentence (ColouredElbow ι) a b}
    (c' : (colouredCusps ι).Coherence g' f')
    (hp : (sentenceColours g').Perm (sentenceColours f')) :
    ∃ (g'' : Sentence (ColouredElbow ι) a b) (π' : (colouredCusps ι).Paragraph f' g''),
      forgetColours kind g'' = forgetColours kind g' ∧
        (sentenceColours g'').Perm (sentenceColours f') ∧
          HEq (forgetParagraph kind π')
            (Paragraph.cohInv (G := restrictComputad cusps)
              (substituteCoherence (C := ColouredCusp ι) (forgetElbow kind) c')) :=
  ⟨g', .cohInv c', rfl, hp, heq_of_eq rfl⟩

/-- A coherence cell between sentences without colours lifts both ways. -/
private theorem lifts_colourless {a b : Word Point} {u v : Sentence (ColouredElbow ι) a b}
    (c : (colouredCusps ι).Coherence u v) (hu : sentenceColours u = [])
    (hv : sentenceColours v = []) :
    Lifts (ι := ι) kind (Paragraph.coh (G := restrictComputad cusps)
        (substituteCoherence (C := ColouredCusp ι) (forgetElbow kind) c)) ∧
      Lifts (ι := ι) kind (Paragraph.cohInv (G := restrictComputad cusps)
        (substituteCoherence (C := ColouredCusp ι) (forgetElbow kind) c)) := by
  constructor <;> intro f h
  · obtain rfl := eq_of_colourless kind u hu h
    exact lift_of_coherence kind c (by rw [hu, hv])
  · obtain rfl := eq_of_colourless kind v hv h
    exact lift_of_coherenceInv kind c (by rw [hu, hv])

/-- The lifts of a coherence cell and of its inverse. -/
private abbrev LiftsBoth {a b : Word Point} {f g : Sentence Elbow a b}
    (c : (restrictComputad cusps).Coherence f g) : Prop :=
  Lifts (ι := ι) kind (Paragraph.coh c) ∧ Lifts (ι := ι) kind (Paragraph.cohInv c)

/-- The identity symbol lifts both ways. -/
private theorem lifts_identity {a b : Word Point} (f : Sentence Elbow a b) :
    LiftsBoth (ι := ι) kind (Coherence.identity (G := restrictComputad cusps) f) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · subst h
    exact lift_of_coherence kind (Coherence.identity (G := colouredCusps ι) f') (.refl _)
  · subst h
    exact lift_of_coherenceInv kind (Coherence.identity (G := colouredCusps ι) f') (by simp)

/-- Associativity of composition lifts both ways. -/
private theorem lifts_compAssoc {a b c d : Word Point} (f : Sentence Elbow a b)
    (g : Sentence Elbow b c) (h : Sentence Elbow c d) :
    LiftsBoth (ι := ι) kind (Coherence.compAssoc (G := restrictComputad cusps) f g h) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨u, r, rfl, rfl, hr⟩ := over_of_eq kind h
    obtain ⟨v, w, rfl, rfl, rfl⟩ := over_of_eq kind hr
    exact lift_of_coherence kind
      (Coherence.compAssoc (G := colouredCusps ι) u v w) (by simp)
  · obtain ⟨l, w, rfl, hl, rfl⟩ := over_of_eq kind h
    obtain ⟨u, v, rfl, rfl, rfl⟩ := over_of_eq kind hl
    exact lift_of_coherenceInv kind (Coherence.compAssoc (G := colouredCusps ι) u v w) (by simp)

/-- The left unit law lifts both ways. -/
private theorem lifts_idComp {a b : Word Point} (f : Sentence Elbow a b) :
    LiftsBoth (ι := ι) kind (Coherence.idComp (G := restrictComputad cusps) f) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨u, v, rfl, hu, rfl⟩ := over_of_eq kind h
    obtain rfl := show u = _ from over_of_eq kind hu
    exact lift_of_coherence kind
      (Coherence.idComp (G := colouredCusps ι) v) (by simp)
  · subst h
    exact lift_of_coherenceInv kind (Coherence.idComp (G := colouredCusps ι) f') (by simp)

/-- The right unit law lifts both ways. -/
private theorem lifts_compId {a b : Word Point} (f : Sentence Elbow a b) :
    LiftsBoth (ι := ι) kind (Coherence.compId (G := restrictComputad cusps) f) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨v, u, rfl, rfl, hu⟩ := over_of_eq kind h
    obtain rfl := show u = _ from over_of_eq kind hu
    exact lift_of_coherence kind
      (Coherence.compId (G := colouredCusps ι) v) (by simp)
  · subst h
    exact lift_of_coherenceInv kind (Coherence.compId (G := colouredCusps ι) f') (by simp)

/-- The tensorator lifts both ways. -/
private theorem lifts_tensorComp {a b a' b' a'' b'' : Word Point} (f : Sentence Elbow a a')
    (g : Sentence Elbow b b') (f₁ : Sentence Elbow a' a'') (g₁ : Sentence Elbow b' b'') :
    LiftsBoth (ι := ι) kind (Coherence.tensorComp (G := restrictComputad cusps) f g f₁ g₁) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain ⟨u, v, rfl, rfl, rfl⟩ := over_of_eq kind hl
    obtain ⟨u', v', rfl, rfl, rfl⟩ := over_of_eq kind hr
    refine lift_of_coherence kind
      (Coherence.tensorComp (G := colouredCusps ι) u v u' v') ?_
    simpa using (List.perm_append_comm_assoc _ _ _).append_left (sentenceColours u)
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain ⟨u, u', rfl, rfl, rfl⟩ := over_of_eq kind hl
    obtain ⟨v, v', rfl, rfl, rfl⟩ := over_of_eq kind hr
    refine lift_of_coherenceInv kind (Coherence.tensorComp (G := colouredCusps ι) u v u' v') ?_
    simpa using (List.perm_append_comm_assoc _ _ _).append_left (sentenceColours u)

/-- Naturality of the associator lifts both ways. -/
private theorem lifts_assocNat {a a' b b' c c' : Word Point} (f : Sentence Elbow a a')
    (g : Sentence Elbow b b') (h : Sentence Elbow c c') :
    LiftsBoth (ι := ι) kind (Coherence.assocNat (G := restrictComputad cusps) f g h) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain rfl := show l = _ from over_of_eq kind hl
    obtain ⟨u, r', rfl, rfl, hr'⟩ := over_of_eq kind hr
    obtain ⟨v, w, rfl, rfl, rfl⟩ := over_of_eq kind hr'
    exact lift_of_coherence kind
      (Coherence.assocNat (G := colouredCusps ι) u v w) (by simp)
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain rfl := show r = _ from over_of_eq kind hr
    obtain ⟨l', w, rfl, hl', rfl⟩ := over_of_eq kind hl
    obtain ⟨u, v, rfl, rfl, rfl⟩ := over_of_eq kind hl'
    exact lift_of_coherenceInv kind (Coherence.assocNat (G := colouredCusps ι) u v w) (by simp)

/-- Naturality of the left unitor lifts both ways. -/
private theorem lifts_leftUnitorNat {a a' : Word Point} (f : Sentence Elbow a a') :
    LiftsBoth (ι := ι) kind (Coherence.leftUnitorNat (G := restrictComputad cusps) f) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨l, u, rfl, hl, rfl⟩ := over_of_eq kind h
    obtain rfl := show l = _ from over_of_eq kind hl
    exact lift_of_coherence kind
      (Coherence.leftUnitorNat (G := colouredCusps ι) u) (by simp)
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain ⟨i, u, rfl, hi, rfl⟩ := over_of_eq kind hl
    obtain rfl := show r = _ from over_of_eq kind hr
    obtain rfl := show i = _ from over_of_eq kind hi
    exact lift_of_coherenceInv kind (Coherence.leftUnitorNat (G := colouredCusps ι) u) (by simp)

/-- Naturality of the right unitor lifts both ways. -/
private theorem lifts_rightUnitorNat {a a' : Word Point} (f : Sentence Elbow a a') :
    LiftsBoth (ι := ι) kind (Coherence.rightUnitorNat (G := restrictComputad cusps) f) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain rfl := show l = _ from over_of_eq kind hl
    obtain ⟨u, i, rfl, rfl, hi⟩ := over_of_eq kind hr
    obtain rfl := show i = _ from over_of_eq kind hi
    exact lift_of_coherence kind
      (Coherence.rightUnitorNat (G := colouredCusps ι) u) (by simp)
  · obtain ⟨u, r, rfl, rfl, hr⟩ := over_of_eq kind h
    obtain rfl := show r = _ from over_of_eq kind hr
    exact lift_of_coherenceInv kind (Coherence.rightUnitorNat (G := colouredCusps ι) u) (by simp)

/-- Naturality of the braiding lifts both ways. -/
private theorem lifts_braidingNat {a a' b b' : Word Point} (f : Sentence Elbow a a')
    (g : Sentence Elbow b b') :
    LiftsBoth (ι := ι) kind (Coherence.braidingNat (G := restrictComputad cusps) f g) := by
  refine ⟨fun f' h => ?_, fun f' h => ?_⟩
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain rfl := show l = _ from over_of_eq kind hl
    obtain ⟨v, u, rfl, rfl, rfl⟩ := over_of_eq kind hr
    refine lift_of_coherence kind
      (Coherence.braidingNat (G := colouredCusps ι) u v) ?_
    simpa using List.perm_append_comm
  · obtain ⟨l, r, rfl, hl, hr⟩ := over_of_eq kind h
    obtain ⟨u, v, rfl, rfl, rfl⟩ := over_of_eq kind hl
    obtain rfl := show r = _ from over_of_eq kind hr
    refine lift_of_coherenceInv kind (Coherence.braidingNat (G := colouredCusps ι) u v) ?_
    simpa using List.perm_append_comm

/-- Each coherence cell lifts both ways. -/
private theorem lifts_coherence : ∀ {a b : Word Point} {f g : Sentence Elbow a b}
    (c : (restrictComputad cusps).Coherence f g), LiftsBoth (ι := ι) kind c
  | _, _, _, _, .identity _ => lifts_identity kind _
  | _, _, _, _, .compAssoc _ _ _ => lifts_compAssoc kind _ _ _
  | _, _, _, _, .idComp _ => lifts_idComp kind _
  | _, _, _, _, .compId _ => lifts_compId kind _
  | _, _, _, _, .tensorComp _ _ _ _ => lifts_tensorComp kind _ _ _ _
  | _, _, _, _, .assocNat _ _ _ => lifts_assocNat kind _ _ _
  | _, _, _, _, .leftUnitorNat _ => lifts_leftUnitorNat kind _
  | _, _, _, _, .rightUnitorNat _ => lifts_rightUnitorNat kind _
  | _, _, _, _, .braidingNat _ _ => lifts_braidingNat kind _ _
  | _, _, _, _, .tensorId a b =>
    lifts_colourless kind (Coherence.tensorId (G := colouredCusps ι) a b) rfl rfl
  | _, _, _, _, .idUnit a =>
    lifts_colourless kind (Coherence.idUnit (G := colouredCusps ι) a) rfl rfl
  | _, _, _, _, .assocUnit a b c =>
    lifts_colourless kind (Coherence.assocUnit (G := colouredCusps ι) a b c) rfl rfl
  | _, _, _, _, .leftUnitorUnit a =>
    lifts_colourless kind (Coherence.leftUnitorUnit (G := colouredCusps ι) a) rfl rfl
  | _, _, _, _, .rightUnitorUnit a =>
    lifts_colourless kind (Coherence.rightUnitorUnit (G := colouredCusps ι) a) rfl rfl
  | _, _, _, _, .braidingUnit a b =>
    lifts_colourless kind (Coherence.braidingUnit (G := colouredCusps ι) a b) rfl rfl
  | _, _, _, _, .syllepsis a b =>
    lifts_colourless kind (Coherence.syllepsis (G := colouredCusps ι) a b) rfl rfl
  | _, _, _, _, .idCounit a =>
    lifts_colourless kind (Coherence.idCounit (G := colouredCusps ι) a) rfl rfl
  | _, _, _, _, .assocCounit a b c =>
    lifts_colourless kind (Coherence.assocCounit (G := colouredCusps ι) a b c) rfl rfl
  | _, _, _, _, .leftUnitorCounit a =>
    lifts_colourless kind (Coherence.leftUnitorCounit (G := colouredCusps ι) a) rfl rfl
  | _, _, _, _, .rightUnitorCounit a =>
    lifts_colourless kind (Coherence.rightUnitorCounit (G := colouredCusps ι) a) rfl rfl
  | _, _, _, _, .braidingCounit a b =>
    lifts_colourless kind (Coherence.braidingCounit (G := colouredCusps ι) a b) rfl rfl
  | _, _, _, _, .pentagonator a b c d =>
    lifts_colourless kind (Coherence.pentagonator (G := colouredCusps ι) a b c d) rfl rfl
  | _, _, _, _, .middleUnit a b =>
    lifts_colourless kind (Coherence.middleUnit (G := colouredCusps ι) a b) rfl rfl
  | _, _, _, _, .leftUnit a b =>
    lifts_colourless kind (Coherence.leftUnit (G := colouredCusps ι) a b) rfl rfl
  | _, _, _, _, .rightUnit a b =>
    lifts_colourless kind (Coherence.rightUnit (G := colouredCusps ι) a b) rfl rfl
  | _, _, _, _, .hexagonatorForward a b c =>
    lifts_colourless kind (Coherence.hexagonatorForward (G := colouredCusps ι) a b c) rfl rfl
  | _, _, _, _, .hexagonatorReverse a b c =>
    lifts_colourless kind (Coherence.hexagonatorReverse (G := colouredCusps ι) a b c) rfl rfl

/-- A composite of pastings that lift lifts. -/
private theorem lifts_comp {a b : Word Point} {f g h : Sentence Elbow a b}
    {η : (restrictComputad cusps).Paragraph f g} {θ : (restrictComputad cusps).Paragraph g h}
    (hη : Lifts (ι := ι) kind η) (hθ : Lifts (ι := ι) kind θ) :
    Lifts (ι := ι) kind (Paragraph.comp η θ) := fun f' e => by
  subst e
  obtain ⟨g', η', rfl, hp, hη'⟩ := hη f' rfl
  obtain ⟨h', θ', rfl, hp', hθ'⟩ := hθ g' rfl
  cases hη'
  cases hθ'
  exact ⟨h', .comp η' θ', rfl, hp'.trans hp, heq_of_eq rfl⟩

/-- A pasting that lifts does so whiskered on the left. -/
private theorem lifts_whiskerLeft {a b c : Word Point} (u : Sentence Elbow a b)
    {g h : Sentence Elbow b c} {η : (restrictComputad cusps).Paragraph g h}
    (hη : Lifts (ι := ι) kind η) : Lifts (ι := ι) kind (Paragraph.whiskerLeft u η) := fun f' e => by
  obtain ⟨u', v', rfl, rfl, rfl⟩ := over_of_eq kind e
  obtain ⟨w', η', rfl, hp, hη'⟩ := hη v' rfl
  cases hη'
  exact ⟨.comp u' w', .whiskerLeft u' η', rfl, hp.append_left _, heq_of_eq rfl⟩

/-- A pasting that lifts does so whiskered on the right. -/
private theorem lifts_whiskerRight {a b c : Word Point} {f g : Sentence Elbow a b}
    {η : (restrictComputad cusps).Paragraph f g} (hη : Lifts (ι := ι) kind η)
    (u : Sentence Elbow b c) : Lifts (ι := ι) kind (Paragraph.whiskerRight η u) := fun f' e => by
  obtain ⟨v', u', rfl, rfl, rfl⟩ := over_of_eq kind e
  obtain ⟨w', η', rfl, hp, hη'⟩ := hη v' rfl
  cases hη'
  exact ⟨.comp w' u', .whiskerRight η' u', rfl, hp.append_right _, heq_of_eq rfl⟩

/-- A tensor product of pastings that lift lifts. -/
private theorem lifts_tensor {a a' b b' : Word Point} {f g : Sentence Elbow a a'}
    {f' g' : Sentence Elbow b b'} {η : (restrictComputad cusps).Paragraph f g}
    {θ : (restrictComputad cusps).Paragraph f' g'} (hη : Lifts (ι := ι) kind η)
    (hθ : Lifts (ι := ι) kind θ) : Lifts (ι := ι) kind (Paragraph.tensor η θ) := fun s e => by
  obtain ⟨u', v', rfl, rfl, rfl⟩ := over_of_eq kind e
  obtain ⟨w', η', rfl, hp, hη'⟩ := hη u' rfl
  obtain ⟨x', θ', rfl, hp', hθ'⟩ := hθ v' rfl
  cases hη'
  cases hθ'
  exact ⟨.tensor w' x', .tensor η' θ', rfl, hp.append hp', heq_of_eq rfl⟩

/-- An identity pasting lifts. -/
private theorem lifts_id {a b : Word Point} (f : Sentence Elbow a b) :
    Lifts (ι := ι) kind (Paragraph.id (G := restrictComputad cusps) f) := fun f' e => by
  subst e
  exact ⟨f', Paragraph.id (G := colouredCusps ι) f', rfl, .refl _, heq_of_eq rfl⟩

/-- A pasting of cusps from the sentence under a coloured one is the one under a coloured pasting,
whose target has the same colours. -/
theorem exists_coloured_lift {a b : Word Point} {f g : Sentence Elbow a b}
    (π : (restrictComputad cusps).Paragraph f g) (f' : Sentence (ColouredElbow ι) a b)
    (h : forgetColours kind f' = f) :
    ∃ (g' : Sentence (ColouredElbow ι) a b) (π' : (colouredCusps ι).Paragraph f' g'),
      forgetColours kind g' = g ∧ (sentenceColours g').Perm (sentenceColours f') ∧
        HEq (forgetParagraph kind π') π :=
  lifts π f' h
where
  /-- Each pasting of cusps lifts. -/
  lifts : ∀ {a b : Word Point} {f g : Sentence Elbow a b}
      (π : (restrictComputad cusps).Paragraph f g), Lifts (ι := ι) kind π
    | _, _, _, _, .of η => lifts_cusp kind η
    | _, _, _, _, .coh c => (lifts_coherence kind c).1
    | _, _, _, _, .cohInv c => (lifts_coherence kind c).2
    | _, _, _, _, .id f => lifts_id kind f
    | _, _, _, _, .comp η θ => lifts_comp kind (lifts η) (lifts θ)
    | _, _, _, _, .whiskerLeft u η => lifts_whiskerLeft kind u (lifts η)
    | _, _, _, _, .whiskerRight η u => lifts_whiskerRight kind (lifts η) u
    | _, _, _, _, .tensor η θ => lifts_tensor kind (lifts η) (lifts θ)

end CobordismLow.FreeFramed
