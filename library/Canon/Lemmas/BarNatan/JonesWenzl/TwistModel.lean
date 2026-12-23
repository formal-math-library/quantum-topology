/-
A small complex homotopy equivalent in every window of degrees to the late powers of the full
twist, on which caps are contractible.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex
import Canon.Lemmas.BarNatan.JonesWenzl.SlideSound

/-!
# The model of the infinite twist

The complexes of the growing words `v ++ Δ^q` of crossings, `v` an end of `Δ`, each arise from the
one before by an extension whose new part is a turnback on the complex of the word, so has a deep
model.  The limit `P` of these models is zero in positive degrees, has the identity as its only
summand in degree `0`, all others turning back, has finitely many summands below each bound on
`σ s - #Loop`, and becomes contractible under every cap.

## Main results

* `BarNatan.CrossingFamily.exists_twistModel_of_sub`: the model, for crossings that have the
  identity as their quotient.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TwistedSum

attribute [local instance] additive_mapMat

section SplittingIso

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}
  {A B K A' B' K' : HomologicalComplex (Mat_ C) c}

/-- Isomorphic complexes have corresponding split extensions. -/
def TwistedSum.Splitting.congr (s : Splitting A B K) (a : A ≅ A') (b : B ≅ B') (k : K ≅ K') :
    Splitting A' B' K' where
  incl := a.inv ≫ s.incl ≫ k.hom
  proj := k.inv ≫ s.proj ≫ b.hom
  ret i := k.inv.f i ≫ s.ret i ≫ a.hom.f i
  sec i := b.inv.f i ≫ s.sec i ≫ k.hom.f i
  incl_ret i := by
    have h₁ : k.hom.f i ≫ k.inv.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp k i).hom_inv_id
    have h₂ : a.inv.f i ≫ a.hom.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp a i).inv_hom_id
    simp [reassoc_of% h₁, reassoc_of% (s.incl_ret i), h₂]
  sec_proj i := by
    have h₁ : k.hom.f i ≫ k.inv.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp k i).hom_inv_id
    have h₂ : b.inv.f i ≫ b.hom.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp b i).inv_hom_id
    simp [reassoc_of% h₁, reassoc_of% (s.sec_proj i), h₂]
  total i := by
    have h₁ : a.hom.f i ≫ a.inv.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp a i).hom_inv_id
    have h₂ : b.hom.f i ≫ b.inv.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp b i).hom_inv_id
    have h₃ : k.inv.f i ≫ k.hom.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp k i).inv_hom_id
    have h := congrArg (fun x => k.inv.f i ≫ x ≫ k.hom.f i) (s.total i)
    simpa [reassoc_of% h₁, reassoc_of% h₂, h₃] using h
  incl_proj i := by
    have h₁ : k.hom.f i ≫ k.inv.f i = 𝟙 _ := (HomologicalComplex.Hom.isoApp k i).hom_inv_id
    simp [reassoc_of% h₁, reassoc_of% (s.incl_proj i)]

end SplittingIso

variable {R : Type} [CommRing R] {n : ℕ}

/-- The word of `q + 1` full twists is that of one followed by that of `q`. -/
theorem fullTwistWord_succ (n q : ℕ) :
    fullTwistWord n (q + 1) = fullTwistWord n 1 ++ fullTwistWord n q := by
  rw [fullTwistWord, fullTwistWord, fullTwistWord, ← List.flatten_append,
    List.replicate_append_replicate, mul_one, Nat.mul_succ, Nat.add_comm]

/-- The word of the `q`-th power of the full twist, as a word of positions. -/
theorem map_val_fullTwistWord (n : ℕ) : ∀ q : ℕ, (fullTwistWord n q).map Fin.val =
    TwistSlide.wordPow (TwistSlide.fullTwistWord n) q
  | 0 => by simp [fullTwistWord, TwistSlide.wordPow]
  | q + 1 => by
    have h : ∀ m : ℕ, ((List.replicate m (List.finRange (n - 1))).flatten).map Fin.val =
        TwistSlide.wordPow (TwistSlide.coxeterWord n) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ, List.flatten_cons, List.map_append, ih,
          List.map_coe_finRange_eq_range]
        rfl
    rw [fullTwistWord_succ, List.map_append, map_val_fullTwistWord n q, fullTwistWord, h,
      mul_one]
    rfl

/-- The word of the first `k` crossings of the infinite twist, the last on top. -/
def growingWord (n k : ℕ) : List (Fin (n - 1)) :=
  (fullTwistWord n 1).drop ((fullTwistWord n 1).length - k % (fullTwistWord n 1).length) ++
    fullTwistWord n (k / (fullTwistWord n 1).length)

/-- The full twist on at least two strands has crossings. -/
theorem length_fullTwistWord_pos (hn : 2 ≤ n) : 0 < (fullTwistWord n 1).length := by
  simp only [fullTwistWord, List.length_flatten, List.map_replicate, List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  exact Nat.mul_pos (Nat.mul_pos (by omega) Nat.one_pos) (by omega)

/-- The words grow by one crossing on top. -/
theorem exists_growingWord_succ (hn : 2 ≤ n) (k : ℕ) :
    ∃ i, growingWord n (k + 1) = i :: growingWord n k := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (fullTwistWord n 1).length := ⟨_, rfl⟩
  have hpos : 0 < ℓ := hℓ ▸ length_fullTwistWord_pos hn
  have hr : k % ℓ < ℓ := Nat.mod_lt k hpos
  have hlt : ℓ - (k % ℓ + 1) < (fullTwistWord n 1).length := by omega
  refine ⟨(fullTwistWord n 1)[ℓ - (k % ℓ + 1)], ?_⟩
  have hd : (fullTwistWord n 1).drop (ℓ - (k % ℓ + 1)) =
      (fullTwistWord n 1)[ℓ - (k % ℓ + 1)] :: (fullTwistWord n 1).drop (ℓ - k % ℓ) := by
    rw [List.drop_eq_getElem_cons hlt, show ℓ - (k % ℓ + 1) + 1 = ℓ - k % ℓ by omega]
  rw [growingWord, growingWord, ← hℓ, ← List.cons_append, ← hd]
  rcases Nat.lt_or_ge (k % ℓ + 1) ℓ with h | h
  · have h₁ : (k + 1) % ℓ = k % ℓ + 1 := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt h]
    have h₂ : (k + 1) / ℓ = k / ℓ := Nat.succ_div_of_not_dvd fun h' => by
      have := Nat.dvd_iff_mod_eq_zero.1 h'
      omega
    rw [h₁, h₂]
  · have h₀ : k % ℓ + 1 = ℓ := by omega
    have hk : k + 1 = ℓ * (k / ℓ + 1) := by
      have := Nat.mod_add_div k ℓ
      rw [Nat.mul_add, mul_one]
      omega
    rw [hk, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hpos, h₀, Nat.sub_self, Nat.sub_zero,
      List.drop_zero, hℓ, List.drop_length, List.nil_append, fullTwistWord_succ]

/-- The words of whole twists are their powers. -/
theorem growingWord_mul (hn : 2 ≤ n) (q : ℕ) :
    growingWord n ((fullTwistWord n 1).length * q) = fullTwistWord n q := by
  rw [growingWord, Nat.mul_mod_right, Nat.sub_zero, List.drop_length, List.nil_append,
    Nat.mul_div_cancel_left _ (length_fullTwistWord_pos hn)]

/-- A complex that is a model of the infinite twist: a cap-contractible complex of finite type
with the unshifted identity as its only summand in degree `0`. -/
structure IsTwistModel {sh : ComplexShape ℤ} (hc : StepsByOne sh) (σ : ℤ)
    (P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh) : Prop where
  /-- It is zero in positive degrees. -/
  isZero_of_pos : ∀ p : ℤ, 0 < p → IsZero (P.X p)
  /-- The identity is the only summand in degree `0`; all others are in negative degrees and turn
  back. -/
  exists_identity : ∃ z : (P.X 0).ι, ((P.X 0).X z).shift = 0 ∧ IsIdentityTangle ((P.X 0).X z) ∧
    ∀ y : Σ p, (P.X p).ι, y ≠ ⟨0, z⟩ →
      y.1 < 0 ∧ HasTurnback ((P.X y.1).X y.2).smoothing.toDiagram
  /-- Only finitely many summands lie below each bound. -/
  finite : ∀ N : ℤ, {y : Σ p, (P.X p).ι |
    σ * ((P.X y.1).X y.2).shift - ((P.X y.1).X y.2).smoothing.loopCount < N}.Finite
  /-- Caps on top make it contractible. -/
  cap_contractible : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
    (stackComplex hc (diagramComplex R sh (Smoothing.ofDiagram (capDiagram n i h))) P
      (boundedAbove_diagramComplex R sh _) ⟨0, isZero_of_pos⟩)

namespace CrossingFamily

variable {sh : ComplexShape ℤ} {σ : ℤ} (K : CrossingFamily R sh σ n)
  {K' : CrossingFamily R sh σ (n - 2)} {hc : StepsByOne sh} (M : CapMoves hc K K')
  (hσ : σ * σ = 1) (hn : 2 ≤ n)

variable (R sh n) in
/-- The unshifted identity in degree `0` as a complex of one summand. -/
abbrev identityComplex : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh :=
  oneSummand sh 0 (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0)

/-- The summands allowed in the `k`-th new part. -/
def newPart (R : Type) [CommRing R] (σ : ℤ) (n k : ℕ) (r : ℤ) (Y : ShiftedDotted R (n + n)) :
    Prop :=
  Deep σ (((k / (fullTwistWord n 1).length : ℕ) : ℤ) * ((2 * n - 2 : ℕ) : ℤ) + 1)
    (((k / (fullTwistWord n 1).length : ℕ) : ℤ) * (2 * n) -
      (2 * n + n * (fullTwistWord n 1).length)) r Y

include M hσ in
/-- The new part of the `k`-th step has a deep model. -/
theorem hasModel_newPart (k : ℕ) {U : ShiftedDotted R (n + n)}
    (hU : Light σ (-1) U) (hT : HasTurnback U.smoothing.toDiagram) :
    HasModel (newPart R σ n k) (stackComplex hc (oneSummand sh (-1) U)
      (K.word hc (growingWord n k)) (boundedAbove_oneSummand _ U)
      (K.boundedAbove_word hc _)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = k / (fullTwistWord n 1).length := ⟨_, rfl⟩
  have h := CrossingFamily.HasDepth.append K hc (K.hasDepth_of_caps hc fun i hi =>
    M.hasModel_cap_fullTwist hc hσ q (fullTwistWord n q) (map_val_fullTwistWord n q) i hi)
    ((fullTwistWord n 1).drop ((fullTwistWord n 1).length - k % (fullTwistWord n 1).length))
  have hv : ((fullTwistWord n 1).drop
      ((fullTwistWord n 1).length - k % (fullTwistWord n 1).length)).length ≤
      (fullTwistWord n 1).length := by simp
  have hs := hU.within.2
  rw [growingWord, ← hq]
  refine (h (-1) U hT).mono fun r Y hY => ?_
  rw [newPart, ← hq]
  refine hY.mono ?_ ?_
  · push_cast
    linarith
  · have h₁ : (n : ℤ) * _ ≤ n * ((fullTwistWord n 1).length : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.2 hv) (Int.natCast_nonneg n)
    have h₂ : ((n - 2 : ℕ) : ℤ) ≤ n := Int.ofNat_le.2 (Nat.sub_le n 2)
    push_cast
    linarith

include hn in
/-- The new parts leave every window of degrees. -/
theorem exists_newPart_deep (m : ℤ) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∀ i, m ≤ i → ∀ Y : ShiftedDotted R (n + n), ¬ newPart R σ n k i Y := by
  refine ⟨(fullTwistWord n 1).length * (-m).toNat, fun k hk i hi Y hY => ?_⟩
  have hq : (-m).toNat ≤ k / (fullTwistWord n 1).length :=
    (Nat.le_div_iff_mul_le (length_fullTwistWord_pos hn)).2 (by rwa [Nat.mul_comm])
  have := hY.1.1
  have h1 : (1 : ℤ) ≤ ((2 * n - 2 : ℕ) : ℤ) := by omega
  have := le_mul_of_one_le_right (Int.natCast_nonneg (k / (fullTwistWord n 1).length)) h1
  omega

/-- The members of the growing sequence: the first is the identity alone. -/
def stages (hc : StepsByOne sh) : ℕ → HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh
  | 0 => (identityComplex R n sh)
  | k + 1 => K.word hc (growingWord n (k + 1))

/-- The members of the sequence are the complexes of the words. -/
theorem nonempty_word_iso_stages (hc : StepsByOne sh) :
    ∀ k, Nonempty (K.word hc (growingWord n k) ≅ K.stages hc k)
  | 0 => ⟨eqToIso (by rw [show growingWord n 0 = [] by
      simp [growingWord, fullTwistWord]]; rfl) ≪≫ diagramIsoOneSummand _⟩
  | _ + 1 => ⟨Iso.refl _⟩

/-- The identity on top of the complex of a word changes nothing. -/
theorem nonempty_stack_id_word (hc : StepsByOne sh) (w : List (Fin (n - 1))) :
    Nonempty (stackComplex hc (identityComplex R n sh) (K.word hc w) (boundedAbove_oneSummand 0 _)
      (K.boundedAbove_word hc w) ≅ K.word hc w) := by
  obtain ⟨e⟩ := nonempty_stackComplex_id_left hc _ (boundedAbove_diagramComplex R sh _)
    (K.boundedAbove_word hc w)
  exact ⟨stackComplexMapIso hc (boundedAbove_oneSummand 0 _) (K.boundedAbove_word hc w)
    (boundedAbove_diagramComplex R sh _) (K.boundedAbove_word hc w)
    (diagramIsoOneSummand _).symm (Iso.refl _) ≪≫ e⟩

include M hn in
/-- A model limit of the growing sequence is a model of the infinite twist. -/
theorem isTwistModel_of_isModelLimit (hσ : σ * σ = 1)
    {P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh}
    (hP : IsModelLimit (K.stages hc) (newPart R σ n) P) : IsTwistModel hc σ P := by
  have hdeg : ∀ k r Y, newPart R σ n k r Y → r < 0 := fun k r Y hY => by
    have := hY.1.1
    have : 0 ≤ ((k / (fullTwistWord n 1).length : ℕ) : ℤ) * ((2 * n - 2 : ℕ) : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hle : ∀ p (x : (P.X p).ι), p ≤ 0 := fun p x => by
    rcases hP.summand p x with ⟨x₀, -⟩ | ⟨k, hk⟩
    · exact le_of_eq x₀.down
    · exact (hdeg k p _ hk).le
  have hpos : ∀ p : ℤ, 0 < p → IsZero (P.X p) := fun p hp =>
    haveI : IsEmpty (P.X p).ι := ⟨fun x => absurd (hle p x) (not_le.2 hp)⟩
    isZero_mat_of_isEmpty _
  let T : ℤ → ShiftedDotted R (n + n) → Prop := fun r Y =>
    r < 0 ∧ HasTurnback (Smoothing.toDiagram (m := n) (n := n) Y.smoothing)
  have hT : ∀ k r Y, newPart R σ n k r Y → T r Y := fun k r Y hY => ⟨hdeg k r Y hY, hY.2⟩
  obtain ⟨e, he⟩ := hP.rest T hT 0
  let z := e.symm ⟨⟨rfl⟩, fun h => lt_irrefl _ h.1⟩
  have hz : (P.X 0).X z.1 =
      ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0 := he z
  refine ⟨hpos, ⟨z.1, ?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [hz, ShiftedDotted.shift_of]
  · rw [hz, IsIdentityTangle, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
    exact ⟨rfl, Smoothing.loopCount_ofDiagram _⟩
  · rintro ⟨p, y⟩ hy
    by_contra hTy
    obtain ⟨e', he'⟩ := hP.rest T hT p
    obtain rfl : p = 0 := (e' ⟨y, hTy⟩).1.down
    refine hy ?_
    have : (⟨y, hTy⟩ : {x // ¬ T 0 ((P.X 0).X x)}) = z :=
      e.injective (Subtype.ext (Subsingleton.elim (α := PLift ((0 : ℤ) = 0)) _ _))
    rw [← this]
  · intro N
    refine hP.finite (fun _ Y => σ * Y.shift - Y.smoothing.loopCount < N)
      ⟨(fullTwistWord n 1).length * (N + 2 * n + n * (fullTwistWord n 1).length).toNat,
        fun k hk i Y hY h => ?_⟩
    have hq : (N + 2 * n + n * (fullTwistWord n 1).length).toNat ≤
        k / (fullTwistWord n 1).length :=
      (Nat.le_div_iff_mul_le (length_fullTwistWord_pos hn)).2 (by rwa [Nat.mul_comm])
    have := hY.1.2
    have : ((k / (fullTwistWord n 1).length : ℕ) : ℤ) * 1 ≤
        ((k / (fullTwistWord n 1).length : ℕ) : ℤ) * (2 * n) :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    omega
  · let O := Smoothing.ofDiagram (capDiagram n i hi)
    let F := stackTop n (ShiftedDotted.of R O 0)
    obtain ⟨η⟩ := nonempty_stackComplex_diagramComplex_top hc O P
      (boundedAbove_diagramComplex R sh O) ⟨0, hpos⟩
    suffices h : ((F.mapMat_.mapHomologicalComplex sh).obj P).IsContractibleOn Set.univ from
      (h.of_homotopyEquiv (HomotopyEquiv.ofIso η.symm)).nonempty_homotopy
    have hFpos : ∀ p, 0 < p → IsZero (((F.mapMat_.mapHomologicalComplex sh).obj P).X p) :=
      fun p hp => F.mapMat_.map_isZero (hpos p hp)
    have hwin : ∀ m : ℤ,
        ((F.mapMat_.mapHomologicalComplex sh).obj P).IsContractibleOn (Set.Ici m) := by
      intro m
      obtain ⟨N, hN⟩ := hP.agree (m - 1)
      obtain ⟨q, hq, hq'⟩ : ∃ q : ℕ, N ≤ q ∧ (2 - m).toNat ≤ q :=
        ⟨N + (2 - m).toNat, by omega, by omega⟩
      obtain ⟨X', ⟨eX⟩, hagree⟩ := hN ((fullTwistWord n 1).length * q)
        (hq.trans (Nat.le_mul_of_pos_left q (length_fullTwistWord_pos hn)))
      obtain ⟨a⟩ := K.nonempty_word_iso_stages hc ((fullTwistWord n 1).length * q)
      obtain ⟨η'⟩ := nonempty_stackComplex_diagramComplex_top hc O
        (K.word hc (growingWord n ((fullTwistWord n 1).length * q)))
        (boundedAbove_diagramComplex R sh O) (K.boundedAbove_word hc _)
      obtain ⟨Y, ⟨eY⟩, -, hY⟩ := M.hasModel_cap_fullTwist hc hσ q
        (growingWord n ((fullTwistWord n 1).length * q))
        (by rw [growingWord_mul hn, map_val_fullTwistWord]) i hi
      have hY0 : Y.IsContractibleOn (Set.Ici (m - 1)) := .of_isZero fun p hp =>
        haveI : IsEmpty (Y.X p).ι := ⟨fun y => by
          have h₁ := (hY p y).1
          have h₂ : q ≤ q * (2 * n - 2) := Nat.le_mul_of_pos_right q (by omega)
          have h₃ : m - 1 ≤ p := hp
          omega⟩
        isZero_mat_of_isEmpty _
      refine (hagree.map F).isContractibleOn (fun p hp => le_trans (by omega) (Set.mem_Ici.1 hp))
        (fun p hp hr => ?_) (fun p hp hr => ?_) ((hY0.of_homotopyEquiv
          ((eY.symm.trans (HomotopyEquiv.ofIso η')).trans (F.mapMat_.mapHomotopyEquiv
            ((HomotopyEquiv.ofIso a).trans eX)))).mono
              fun p hp => le_trans (by omega) (Set.mem_Ici.1 hp))
      all_goals
        rcases hc with rfl | rfl <;>
          simp only [ComplexShape.up_Rel, ComplexShape.down_Rel, Set.mem_Ici] at hr hp ⊢ <;>
            omega
    rcases hc with rfl | rfl
    · exact CochainComplex.isContractibleOn_univ_of_windows _ hFpos hwin
    · exact ChainComplex.isContractibleOn_univ_of_windows _ hFpos hwin

include M hσ hn in
/-- **The model, the identity a quotient of every crossing.** -/
theorem exists_twistModel_of_sub
    (hK : ∀ i, ∃ U : ShiftedDotted R (n + n), Light σ (-1) U ∧
      HasTurnback U.smoothing.toDiagram ∧
      Nonempty (Splitting (oneSummand sh (-1) U) (identityComplex R n sh) (K.cx i))) :
    ∃ P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh, IsTwistModel hc σ P := by
  choose it hit using exists_growingWord_succ (n := n) hn
  choose U hU hT hs using hK
  let Q : ℕ → HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh := fun k =>
    stackComplex hc (oneSummand sh (-1) (U (it k))) (K.word hc (growingWord n k))
      (boundedAbove_oneSummand _ _) (K.boundedAbove_word hc _)
  have s : ∀ k, Splitting (Q k) (K.stages hc k) (K.stages hc (k + 1)) := fun k =>
    (stackSplittingTop hc (hs (it k)).some (boundedAbove_oneSummand (-1) _)
      (boundedAbove_oneSummand 0 _) (K.bdd _) (K.boundedAbove_word hc _)).congr (Iso.refl _)
      ((K.nonempty_stack_id_word hc _).some ≪≫ (K.nonempty_word_iso_stages hc k).some)
      ((eqToIso (by rw [hit k]; rfl) : _ ≅ K.word hc (growingWord n (k + 1))) ≪≫
        (K.nonempty_word_iso_stages hc (k + 1)).some)
  obtain ⟨P, hP⟩ := exists_modelLimit_of_sub s
    (fun k => hasModel_newPart K M hσ k (hU _) (hT _)) (finite_support_oneSummand 0 _)
    (exists_newPart_deep (R := R) (σ := σ) hn)
  exact ⟨P, K.isTwistModel_of_isModelLimit M hn hσ hP⟩

end CrossingFamily

end BarNatan

end
