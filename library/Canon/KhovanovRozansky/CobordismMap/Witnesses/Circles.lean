import Canon.Lemmas.KhovanovRozansky.KinkDiscUnique
import Canon.Lemmas.KhovanovRozansky.MatchedMaps
import Canon.Lemmas.KhovanovRozansky.SaddleParameter
import Canon.Lemmas.FurtherTheorems.TangleCobordism.LocalDuality

/-!
# Crossingless circles with and without marks

The marked diagrams of circles without crossings, the basis elements of their complexes, and the
classes that their cycles represent, for the tests of the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

variable (n : ℕ)

/-- The crossingless diagram of `k` circles, all directed alike. -/
abbrev circles (k : ℕ) : Σ P : Diagram.PD, P.Orientation :=
  ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, k⟩,
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩⟩

/-- The circles, each with `r` marks. -/
def circleMarking (k r : ℕ) : LinkMarking (circles k) :=
  { Marking.minimal (TangleB.PD.ofLinkCode (circles k).1) with loopMarks := fun _ => r }

/-- The marking of the empty diagram. -/
abbrev emptyMarking : LinkMarking (circles 0) := circleMarking 0 1

/-- The circle with one mark. -/
abbrev oneMark : LinkMarking (circles 1) := circleMarking 1 1

/-- The empty diagram has no tensor factor. -/
local instance isEmpty_position : IsEmpty emptyMarking.Position := by
  refine ⟨?_⟩
  rintro (c | a | q)
  · exact c.elim0
  · exact Fin.elim0 (α := False) (Fin.cast (by decide +kernel) a)
  · exact Fin.elim0 (α := False) (Fin.cast (by decide +kernel) q)

/-- The only arc of the circle with one mark. -/
def theArc : Fin oneMark.linkArcs.length := ⟨0, by decide +kernel⟩

/-- The circle with one mark has one tensor factor, its arc. -/
theorem position_eq : ∀ r : oneMark.Position, r = .inr (.inl theArc) := by
  rintro (c | a | q)
  · exact c.elim0
  · have h : oneMark.linkArcs.length = 1 := by decide +kernel
    have := a.isLt
    exact congrArg (fun a => Sum.inr (Sum.inl a)) (Fin.ext (by
      simp only [theArc]; omega))
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)

/-- The arc is the only tensor factor. -/
local instance uniquePosition : Unique oneMark.Position := ⟨⟨.inr (.inl theArc)⟩, position_eq⟩

/-- The choice `b` on the arc. -/
def arcGen (b : Fin 2) : oneMark.Index n := fun r => (position_eq r).symm ▸ b

/-- The choice at the arc. -/
theorem arcGen_theArc (b : Fin 2) : arcGen n b (.inr (.inl theArc)) = b := rfl

/-- A choice is told by its value at the arc. -/
theorem eq_arcGen (γ : oneMark.Index n) :
    γ = arcGen n (show Fin 2 from γ (.inr (.inl theArc))) := by
  funext r
  obtain rfl := position_eq r
  rfl

/-- The choice of `1` is the base. -/
theorem isBase_arcGen_zero : oneMark.IsBase n (arcGen n 0) := by
  refine ⟨fun c => c.elim0, fun a => ?_⟩
  have h := position_eq (.inr (.inl a))
  simp only [Sum.inr.injEq, Sum.inl.injEq] at h
  subst h
  rfl

/-- The base is the choice of `1`. -/
theorem eq_zero_of_isBase {γ : oneMark.Index n} (h : oneMark.IsBase n γ) : γ = arcGen n 0 := by
  rw [eq_arcGen n γ]; exact congrArg _ (h.2 theArc)

/-- The only choice for the empty diagram. -/
def noGen : emptyMarking.Index n := isEmptyElim

/-- The empty diagram has one choice. -/
theorem eq_noGen (γ : emptyMarking.Index n) : γ = noGen n := funext isEmptyElim

/-- That choice is the base. -/
theorem isBase_noGen : emptyMarking.IsBase n (noGen n) :=
  ⟨fun c => c.elim0, fun a =>
    (IsEmpty.false (α := emptyMarking.Position) (.inr (.inl a))).elim⟩

/-- Putting in the odd generator on the circle. -/
theorem arcUp_single (p : MvPolynomial oneMark.MarkVar ℚ) :
    oneMark.arcUp n theArc (Finsupp.single (arcGen n 0) p) =
      Finsupp.single (arcGen n 1) p := by
  have hu : Function.update (arcGen n 0) (.inr (.inl theArc)) (1 : Fin 2) = arcGen n 1 := by
    funext r
    obtain rfl := position_eq r
    exact Function.update_self _ _ _
  have hnot : ∀ s : oneMark.Position,
      ¬ oneMark.positionEquiv s < oneMark.positionEquiv (.inr (.inl theArc)) := fun s => by
    rw [position_eq s]; exact lt_irrefl _
  rw [LinkMarking.arcUp, LinkMarking.replaceGen, Finsupp.linearCombination_single,
    if_pos (arcGen_theArc n 0), hu]
  simp [LinkMarking.passSign, hnot, Finsupp.smul_single, MatrixFactorization.paritySign]

/-- The matching in which the circle appears inside the disc. -/
abbrev birthMatching : DiscMatching (circles 0) (circles 1) :=
  ⟨emptyMarking, oneMark, ⊥, ⊥⟩

/-- The mark of the circle. -/
def theMark : oneMark.MarkVar := .inr (.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩)

/-- The circle has one mark. -/
theorem mark_eq (x : oneMark.MarkVar) : x = theMark := by
  rcases x with p | e | ⟨l, r⟩
  · exact isEmptyElim p
  · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
  · have hl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hl
    have hr : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hr
    rfl

/-- `ι`. -/
def unitMap : emptyMarking.Chain n →ₗ[ℚ] oneMark.Chain n :=
  Finsupp.lsum ℚ fun _ => Finsupp.lsingle (arcGen n 1) ∘ₗ
    (MvPolynomial.aeval (fun _ : emptyMarking.MarkVar =>
      (0 : MvPolynomial oneMark.MarkVar ℚ))).toLinearMap

/-- The value of `ι`. -/
theorem unitMap_single : unitMap n (Finsupp.single (noGen n) 1) =
    Finsupp.single (arcGen n 1) 1 := by
  simp [unitMap]

/-- The empty diagram has no mark. -/
local instance isEmpty_markVar : IsEmpty emptyMarking.MarkVar := by
  refine ⟨?_⟩
  rintro (p | e | ⟨l, _⟩)
  · exact isEmptyElim p
  · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
  · exact l.elim0

/-- The chains of the empty diagram are the rational numbers. -/
theorem chain_empty_eq (v : emptyMarking.Chain n) :
    v = (constantCoeff (v (noGen n))) • Finsupp.single (noGen n) 1 := by
  refine Finsupp.ext fun γ => ?_
  rw [eq_noGen n γ, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_C_mul, mul_one]
  exact MvPolynomial.eq_C_of_isEmpty _

/-- The matching in which the circle disappears inside the disc. -/
abbrev deathMatching : DiscMatching (circles 1) (circles 0) :=
  ⟨oneMark, emptyMarking, ⊥, ⊥⟩

/-- `ε` with `ζ = 1`: the coefficient of `xⁿ⁻¹` at the odd generator of the arc. -/
def traceMap : oneMark.Chain n →ₗ[ℚ] emptyMarking.Chain n :=
  Finsupp.lsum ℚ fun γ =>
    if (show Fin 2 from γ (.inr (.inl theArc))) = 1 then
      Finsupp.lsingle (noGen n) ∘ₗ (Algebra.linearMap ℚ (MvPolynomial emptyMarking.MarkVar ℚ)) ∘ₗ
        (MvPolynomial.lcoeff ℚ (Finsupp.single theMark (n - 1))).restrictScalars ℚ
    else 0

/-- The values of `ε` on the powers of the mark. -/
theorem traceMap_single (b : Fin 2) (k : ℕ) (hn : 0 < n) :
    traceMap n (Finsupp.single (arcGen n b) (X theMark ^ k)) =
      if b = 1 ∧ k + 1 = n then Finsupp.single (noGen n) 1 else 0 := by
  classical
  rw [traceMap, Finsupp.lsum_single]
  show (ite (b = 1) _ _ : _ →ₗ[ℚ] _) _ = _
  by_cases hb : b = 1
  · by_cases hk : k + 1 = n
    · have : k = n - 1 := by omega
      subst this
      simp [hb, MvPolynomial.coeff_X_pow, show n - 1 + 1 = n by omega]
    · have : ¬ k = n - 1 := by omega
      rw [if_pos hb, if_neg (fun h => hk h.2)]
      have hc : (MvPolynomial.coeff (Finsupp.single theMark (n - 1))
          (X theMark ^ k : MvPolynomial oneMark.MarkVar ℚ)) = 0 := by
        rw [MvPolynomial.coeff_X_pow, if_neg]
        intro h
        have := DFunLike.congr_fun h theMark
        simp only [Finsupp.single_eq_same] at this
        omega
      simp [MvPolynomial.lcoeff_apply, hc, -Finsupp.single_tsub]
  · simp [hb]

/-- The monomials in one mark are its powers. -/
theorem monomial_oneMark (d : oneMark.MarkVar →₀ ℕ) :
    monomial d (1 : ℚ) = X theMark ^ d theMark := by
  rw [X_pow_eq_monomial]
  refine congrArg (fun e : oneMark.MarkVar →₀ ℕ => monomial e (1 : ℚ)) (Finsupp.ext fun x => ?_)
  rw [mark_eq x, Finsupp.single_eq_same]

/-- Maps out of the circle are told by the powers of the mark. -/
theorem hom_ext_oneMark {f g : oneMark.Chain n →ₗ[ℚ] emptyMarking.Chain n}
    (h : ∀ (b : Fin 2) (k : ℕ), f (Finsupp.single (arcGen n b) (X theMark ^ k)) =
      g (Finsupp.single (arcGen n b) (X theMark ^ k))) : f = g := by
  refine Finsupp.lhom_ext fun γ p => ?_
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    have ha : (monomial d a : MvPolynomial oneMark.MarkVar ℚ) = a • monomial d 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [ha, ← Finsupp.smul_single, map_smul, map_smul, monomial_oneMark, eq_arcGen n γ, h]
  | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq]

/-- The identity matching of a marked diagram: everything is outside. -/
abbrev identityMatching {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) :
    DiscMatching X X :=
  ⟨m, m, PEquiv.refl _, PEquiv.refl _⟩

/-- The identity is the identity outside tensored with that inside, if the outside is matched with
itself. -/
theorem isInsideMap_id {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {P : m.Position ≃. m.Position} {M : m.MarkVar ≃. m.MarkVar}
    (hP : ∀ r r', P r = some r' → r = r') (hM : ∀ x x', M x = some x' → x = x') :
    DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 LinearMap.id := by
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩,
    fun ε i j v hv => by simpa using hv, fun v => by simp [MatrixFactorization.paritySign], 0,
    isOutsideLinear_zero n _ _ _, isHomogeneous_zero n _ _ _ _, fun v => by simp⟩
  · obtain rfl : x = x' := hM _ _ hx
    rfl
  · obtain rfl : r = r' := hP _ _ hr
    simp [MatrixFactorization.paritySign]

/-- The identity is a morphism of complexes. -/
theorem isChainMap_id {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) :
    m.IsChainMap n m 0 0 0 LinearMap.id :=
  (isInsideMap_id n (P := PEquiv.refl m.Position) (M := PEquiv.refl m.MarkVar)
    (fun _ _ h => Option.some.inj h) fun _ _ h => Option.some.inj h).isChainMap

/-- The matching with all of both marked diagrams inside the disc. -/
abbrev allInside {X Y : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (m' : LinkMarking Y) :
    DiscMatching X Y :=
  ⟨m, m', ⊥, ⊥⟩

/-- With everything inside the disc every map is linear over the outside. -/
theorem isOutsideLinear_allInside {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} (p : ZMod 2) (h : ℤ) (f : m.Chain n →ₗ[ℚ] m'.Chain n) :
    (allInside m m').IsOutsideLinear n p h f :=
  isOutsideLinear_of_allInside n (L := allInside m m') (fun _ => rfl) (fun _ => rfl) p h f

/-- With all of both diagrams inside the disc a morphism is one inside it. -/
theorem isInsideMap_allInside {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : m.IsChainMap n m' p h q f) : (allInside m m').IsInsideMap n p h q f :=
  let ⟨K, hK⟩ := hf
  ⟨isOutsideLinear_allInside n _ _ _, K, isOutsideLinear_allInside n _ _ _, hK⟩

/-- The zero map is null homotopic. -/
theorem isNullHomotopic_zero {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) :
    m.IsNullHomotopic n 0 :=
  ⟨0, 0, fun _ _ _ _ _ γ a ha => by simp at ha, fun v => by simp,
    fun _ _ _ _ _ γ a ha => by simp at ha, fun v => by simp⟩

/-- Where both differentials vanish, only the zero map is null homotopic. -/
theorem isNullHomotopic_iff_eq_zero {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    (hm : ∀ v, m.factorDifferential n v = 0 ∧ m.edgeDifferential n v = 0)
    {f : m.Chain n →ₗ[ℚ] m.Chain n} : m.IsNullHomotopic n f ↔ f = 0 := by
  refine ⟨fun ⟨η, K, _, _, _, h⟩ => LinearMap.ext fun v => ?_,
    fun h => h ▸ isNullHomotopic_zero n m⟩
  rw [h v, (hm v).1, (hm v).2, (hm _).1, (hm _).2, map_zero, map_zero]
  simp

/-- The empty diagram has no differential of factorizations. -/
theorem factorDifferential_noGen :
    emptyMarking.factorDifferential n (Finsupp.single (noGen n) 1) = 0 := by
  rw [LinkMarking.factorDifferential_single, Finset.univ_eq_empty, Finset.sum_empty]

/-- The empty diagram has no differential of the complex. -/
theorem edgeDifferential_noGen :
    emptyMarking.edgeDifferential n (Finsupp.single (noGen n) 1) = 0 := by
  rw [LinkMarking.edgeDifferential_single, Finset.univ_eq_empty, Finset.sum_empty]

/-- A chain of the empty diagram is a multiple of its generator. -/
theorem chain_empty_smul (c : MvPolynomial emptyMarking.MarkVar ℚ) :
    Finsupp.single (noGen n) c = c • Finsupp.single (noGen n) 1 := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Both differentials of the empty diagram vanish. -/
theorem differentials_empty (v : emptyMarking.Chain n) :
    emptyMarking.factorDifferential n v = 0 ∧ emptyMarking.edgeDifferential n v = 0 := by
  have hv : v = Finsupp.single (noGen n) (v (noGen n)) :=
    Finsupp.ext fun γ => by rw [eq_noGen n γ, Finsupp.single_eq_same]
  rw [hv, chain_empty_smul, map_smul, map_smul, factorDifferential_noGen, edgeDifferential_noGen]
  simp

/-- The choice `Xᵏ` on the circle without marks. -/
def circleGen (k : Fin n) : (minimalMarking (circles 1)).Index n
  | .inl c => c.elim0
  | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
  | .inr (.inr _) => k

/-- The degrees of `Xᵏ` on the circle without marks. -/
theorem degrees_circleGen (k : Fin n) :
    let m := minimalMarking (circles 1)
    let x := m.indexEquiv n (circleGen n k)
    x.1 = 0 ∧ ((m.tensorProduct n).2.X x.1).parity x.2 = 1 ∧
      ((m.tensorProduct n).2.X x.1).deg x.2 = 2 * ((k : ℕ) : ℤ) + 1 - n := by
  refine ⟨rfl, rfl, ?_⟩
  refine (LinkMarking.degrees_indexEquiv _ n (circleGen n k)).2.2.trans
    ((Finset.sum_eq_single (Sum.inr (Sum.inr ⟨0, by decide +kernel⟩)) ?_ (by simp)).trans rfl)
  rintro (c | a | q) - hne
  · exact c.elim0
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
  · have h : (minimalMarking (circles 1)).marklessLoops.length = 1 := by decide +kernel
    exact (hne (congrArg (fun q => Sum.inr (Sum.inr q)) (Fin.ext (by
      have := q.isLt; simp only; omega)))).elim

/-- The only choice on the empty diagram without marks. -/
def emptyGen : (minimalMarking (circles 0)).Index n
  | .inl c => c.elim0
  | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
  | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- The empty diagram without marks has one choice. -/
theorem eq_emptyGen (γ : (minimalMarking (circles 0)).Index n) : γ = emptyGen n := by
  funext r
  rcases r with c | a | q
  · exact c.elim0
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)

/-- The choices on the circle without marks are the powers of `X`. -/
theorem eq_circleGen (γ : (minimalMarking (circles 1)).Index n) :
    γ = circleGen n (show Fin n from γ (.inr (.inr ⟨0, by decide +kernel⟩))) := by
  funext r
  rcases r with c | a | q
  · exact c.elim0
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
  · have h : (minimalMarking (circles 1)).marklessLoops.length = 1 := by decide +kernel
    obtain rfl : q = ⟨0, by omega⟩ := Fin.ext (by have := q.isLt; omega)
    rfl

/-- Circles without marks have no variables. -/
local instance isEmpty_minimalVar (k : ℕ) :
    IsEmpty (minimalMarking (circles k)).MarkVar := by
  refine ⟨?_⟩
  rintro (p | e | ⟨_, r⟩)
  · exact isEmptyElim p
  · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
  · exact r.elim0

/-- Coefficients of the chains of circles without marks are rational. -/
theorem minimal_single_eq {k : ℕ} (γ : (minimalMarking (circles k)).Index n)
    (p : MvPolynomial (minimalMarking (circles k)).MarkVar ℚ) :
    Finsupp.single γ p = constantCoeff p • Finsupp.single γ 1 := by
  rw [Finsupp.smul_single, smul_eq_C_mul, mul_one]
  exact congrArg (Finsupp.single γ) (MvPolynomial.eq_C_of_isEmpty p)

/-- The power of `X` is in its tridegree. -/
theorem hasTridegree_circleGen (k : Fin n) :
    (minimalMarking (circles 1)).HasTridegree n 1 0 (2 * ((k : ℕ) : ℤ) + 1 - n)
      (Finsupp.single (circleGen n k) 1) := by
  classical
  intro γ a ha
  obtain ⟨h1, h2, h3⟩ := degrees_circleGen n k
  by_cases h : γ = circleGen n k
  · subst h
    simp at ha
    subst ha
    exact ⟨h2, h1, by simp [h3]⟩
  · simp [Finsupp.single_eq_of_ne h] at ha

/-- A chain of the circle in one tridegree is a multiple of one power of `X`. -/
theorem eq_smul_circleGen {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking (circles 1)).Chain n}
    (hv : (minimalMarking (circles 1)).HasTridegree n ε i j v) (h : v ≠ 0) :
    ∃ (k : Fin n) (c : ℚ), ε = 1 ∧ i = 0 ∧ j = 2 * ((k : ℕ) : ℤ) + 1 - n ∧
      v = c • Finsupp.single (circleGen n k) 1 := by
  classical
  have key : ∀ γ, v γ ≠ 0 → ∃ k, γ = circleGen n k ∧ ε = 1 ∧ i = 0 ∧
      j = 2 * ((k : ℕ) : ℤ) + 1 - n := by
    intro γ hγ
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.1 hγ
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain ⟨h2', h1', h3'⟩ := hv γ 0 (MvPolynomial.mem_support_iff.2 ha)
    refine ⟨_, eq_circleGen n γ, ?_⟩
    rw [eq_circleGen n γ] at h1' h2' h3'
    obtain ⟨h1, h2, h3⟩ := degrees_circleGen n
      (show Fin n from γ (.inr (.inr ⟨0, by decide +kernel⟩)))
    simp only [map_zero, Nat.cast_zero, mul_zero, add_zero] at h3'
    exact ⟨h2'.symm.trans h2, h1'.symm.trans h1, h3'.symm.trans h3⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, v γ ≠ 0 := by
    by_contra hne
    exact h (Finsupp.ext fun γ => by simpa using not_exists.1 hne γ)
  obtain ⟨k, rfl, hε, hi, hj⟩ := key γ hγ
  refine ⟨k, constantCoeff (v (circleGen n k)), hε, hi, hj, ?_⟩
  rw [← minimal_single_eq]
  refine Finsupp.ext fun δ => ?_
  by_cases hδ : δ = circleGen n k
  · subst hδ; rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hδ]
    by_contra hv'
    obtain ⟨k', rfl, -, -, hj'⟩ := key δ hv'
    exact hδ (congrArg _ (Fin.ext (by omega)))

/-- The only choice on the empty diagram has tridegree zero. -/
theorem hasTridegree_emptyGen :
    (minimalMarking (circles 0)).HasTridegree n 0 0 0 (Finsupp.single (emptyGen n) 1) := by
  classical
  intro γ a ha
  rw [eq_emptyGen n γ] at ha ⊢
  simp at ha
  subst ha
  exact ⟨rfl, rfl, rfl⟩

/-- A chain of the empty diagram is a multiple of `1`. -/
theorem eq_smul_emptyGen (v : (minimalMarking (circles 0)).Chain n) :
    v = constantCoeff (v (emptyGen n)) • Finsupp.single (emptyGen n) 1 := by
  rw [← minimal_single_eq]
  refine Finsupp.ext fun γ => ?_
  rw [eq_emptyGen n γ, Finsupp.single_eq_same]

/-- A nonzero chain of the empty diagram is in tridegree zero. -/
theorem tridegree_empty {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking (circles 0)).Chain n}
    (hv : (minimalMarking (circles 0)).HasTridegree n ε i j v) (h : v ≠ 0) :
    ε = 0 ∧ i = 0 ∧ j = 0 := by
  have h0 : v (emptyGen n) ≠ 0 := fun e => h (Finsupp.ext fun γ => by rw [eq_emptyGen n γ, e]; rfl)
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.1 h0
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain ⟨h2, h1, h3⟩ := hv _ 0 (MvPolynomial.mem_support_iff.2 ha)
  exact ⟨h2.symm, h1.symm, h3.symm⟩

/-- Circles without marks have no differentials. -/
theorem differentials_minimal {k : ℕ} (hk : k ≤ 1)
    (v : (minimalMarking (circles k)).Chain n) :
    (minimalMarking (circles k)).factorDifferential n v = 0 ∧
      (minimalMarking (circles k)).edgeDifferential n v = 0 := by
  have h : ∀ γ, (minimalMarking (circles k)).factorDifferential n (Finsupp.single γ 1) = 0 ∧
      (minimalMarking (circles k)).edgeDifferential n (Finsupp.single γ 1) = 0 := by
    intro γ
    have hr : ∀ r : (minimalMarking (circles k)).Position, ∃ q, r = .inr (.inr q) := by
      rintro (c | a | q)
      · exact c.elim0
      · interval_cases k <;> exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
      · exact ⟨q, rfl⟩
    rw [LinkMarking.factorDifferential_single, LinkMarking.edgeDifferential_single]
    constructor <;> refine Finset.sum_eq_zero fun r _ => ?_ <;>
      (obtain ⟨q, rfl⟩ := hr r; simp [LinkMarking.dEntry, LinkMarking.eEntry])
  constructor <;>
  · induction v using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add v w hv hw => rw [map_add, hv, hw, add_zero]
    | single γ p =>
      rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      simp [(h γ).1, (h γ).2]

/-- The classes of the two parities are independent. -/
theorem parityInclusion_injective {X : Σ P : Diagram.PD, P.Orientation} (ε : ZMod 2) (i j : ℤ) :
    Function.Injective (parityInclusion n X i j ε) := by
  fin_cases ε
  · exact LinearMap.inl_injective
  · exact LinearMap.inr_injective

/-- Two cycles represent the even and the odd part of a class. -/
theorem exists_isCycle_add {X : Σ P : Diagram.PD, P.Orientation} {i j : ℤ}
    (z : linkHomology n X.1 X.2 i j) :
    ∃ v w z₀ z₁, (minimalMarking X).IsCycle n 0 i j v ∧ Represents n X 0 i j v z₀ ∧
      (minimalMarking X).IsCycle n 1 i j w ∧ Represents n X 1 i j w z₁ ∧ z = z₀ + z₁ := by
  obtain ⟨v, hv, hv'⟩ := exists_isCycle_represents (n := n) (X := X) (ε := 0) (i := i) (j := j) z.1
  obtain ⟨w, hw, hw'⟩ := exists_isCycle_represents (n := n) (X := X) (ε := 1) (i := i) (j := j) z.2
  refine ⟨v, w, _, _, hv, hv', hw, hw', ?_⟩
  exact Prod.ext (add_zero z.1).symm (zero_add z.2).symm

/-- A chain that spans the cycles of one parity and degree represents a nonzero class, if that
part of the homology is a line. -/
theorem exists_represents_ne_zero {X : Σ P : Diagram.PD, P.Orientation} {ε : ZMod 2} {i j : ℤ}
    {v₀ : (minimalMarking X).Chain n} (hc : (minimalMarking X).IsCycle n ε i j v₀)
    (hall : ∀ v, (minimalMarking X).HasTridegree n ε i j v → ∃ r : ℚ, v = r • v₀)
    (hrank : Module.finrank ℚ ((linkComplex n X.1 X.2 ε j).homology i) = 1) :
    ∃ z, z ≠ 0 ∧ Represents n X ε i j v₀ z := by
  obtain ⟨z, hz⟩ := exists_represents hc
  refine ⟨z, fun h0 => ?_, hz⟩
  obtain ⟨y, hy, -⟩ := finrank_eq_one_iff'.1 hrank
  obtain ⟨v, hv, hy'⟩ := exists_isCycle_represents y
  obtain ⟨r, rfl⟩ := hall v hv.1
  have h := hy'.eq (hz.smul r)
  rw [h0, smul_zero, ← map_zero (parityInclusion n X i j ε)] at h
  exact hy (parityInclusion_injective n ε i j h)

/-- A chain whose coordinates vanish in a degree represents zero there. -/
theorem represents_zero_of_linkCoordinates {X : Σ P : Diagram.PD, P.Orientation} {ε : ZMod 2}
    {i j : ℤ} {v : (minimalMarking X).Chain n} (h : linkCoordinates n X i v = 0) :
    Represents n X ε i j v 0 := by
  refine ⟨by rw [h]; exact zero_mem _, 0, ?_, by simp⟩
  simp only [map_zero, h]
  exact (map_zero _).symm

/-- The class of a chain with vanishing coordinates is zero. -/
theorem eq_zero_of_linkCoordinates {X : Σ P : Diagram.PD, P.Orientation} {ε : ZMod 2}
    {i j : ℤ} {v : (minimalMarking X).Chain n} {z : linkHomology n X.1 X.2 i j}
    (hz : Represents n X ε i j v z) (h : linkCoordinates n X i v = 0) : z = 0 :=
  hz.eq (represents_zero_of_linkCoordinates n h)

/-- Erasing no marks on the empty diagram. -/
theorem forget_noGen (p : MvPolynomial emptyMarking.MarkVar ℚ) :
    emptyMarking.forget n (Finsupp.single (noGen n) p) =
      constantCoeff p • Finsupp.single (emptyGen n) 1 := by
  classical
  have : IsEmpty (Fin emptyMarking.linkArcs.length) :=
    ⟨fun a => (IsEmpty.false (α := emptyMarking.Position) (.inr (.inl a))).elim⟩
  have : IsEmpty (Fin (minimalMarking (circles 0)).marklessLoops.length) :=
    ⟨fun q => Fin.elim0 (α := False) (Fin.cast (by decide +kernel) q)⟩
  rw [LinkMarking.forget, Finsupp.lsum_single, if_pos (fun a => isEmptyElim a),
    Fintype.sum_unique]
  have hp : emptyMarking.collapse p = MvPolynomial.C (MvPolynomial.C (constantCoeff p)) := by
    conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty p]
    simp [constantCoeff_eq]
  have : IsEmpty (Fin emptyMarking.marklessLoops.length) :=
    ⟨fun q => (IsEmpty.false (α := emptyMarking.Position) (.inr (.inr q))).elim⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hp,
    LinearMap.mulRight_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [eq_emptyGen n (LinkMarking.minimalIndex _ _ _ _)]
  simp [Finsupp.smul_single, smul_eq_C_mul]

/-- The last arc is the closing one. -/
theorem theArc_isClosingArc : oneMark.IsClosingArc theArc := by
  refine ⟨(0 : Fin 1), (0 : Fin 1), (0 : Fin 1), rfl, rfl, ?_⟩
  have h : ∀ p : oneMark.MarkVar × oneMark.MarkVar, p = (theMark, theMark) :=
    fun p => Prod.ext (mark_eq p.1) (mark_eq p.2)
  exact (h _).trans (h _).symm

/-- Erasing the mark of the circle: `xᵃ` times the odd generator becomes `Xᵃ`, zero for
`a ≥ n`, and the multiples of `1` disappear. -/
theorem forget_arcGen (b : Fin 2) (a : ℕ) :
    oneMark.forget n (Finsupp.single (arcGen n b) (X theMark ^ a)) =
      if h : b = 1 ∧ a < n then Finsupp.single (circleGen n ⟨a, h.2⟩) 1 else 0 := by
  classical
  rw [LinkMarking.forget, Finsupp.lsum_single]
  by_cases hb : b = 1
  · subst hb
    rw [if_pos (fun r => by
      obtain rfl : r = theArc := Sum.inl_injective (Sum.inr_injective (position_eq (.inr (.inl r))))
      rw [if_pos theArc_isClosingArc]; rfl)]
    have hlen : (minimalMarking (circles 1)).marklessLoops.length = 1 := by decide +kernel
    let q₀ : Fin (minimalMarking (circles 1)).marklessLoops.length := ⟨0, by omega⟩
    have hq : ∀ q, q = q₀ := fun q => Fin.ext (by have := q.isLt; simp only [q₀]; omega)
    have : Unique (Fin (minimalMarking (circles 1)).marklessLoops.length) := ⟨⟨q₀⟩, hq⟩
    have hl : ∀ x : Fin (circles 1).1.loops, x =
      (minimalMarking (circles 1)).marklessLoops.get q₀ :=
      fun x => Subsingleton.elim (α := Fin 1) _ _
    have hc : oneMark.collapse (X theMark) =
        X ((minimalMarking (circles 1)).marklessLoops.get q₀) := by
      show MvPolynomial.aeval _ (X theMark) = _
      rw [MvPolynomial.aeval_X]
      exact congrArg X (hl _)
    have : IsEmpty (Fin oneMark.marklessLoops.length) :=
      ⟨fun q => Fin.elim0 (α := False) (Fin.cast (by decide +kernel) q)⟩
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, map_pow, hc, LinearMap.coe_restrictScalars,
      LinearMap.mulRight_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      MvPolynomial.lcoeff_apply, Fintype.sum_unique, MvPolynomial.coeff_X_pow]
    have hgen : ∀ k : Fin (minimalMarking (circles 1)).marklessLoops.length → Fin n,
        oneMark.minimalIndex n (arcGen n 1) k = circleGen n (k q₀) := by
      intro k
      funext r
      rcases r with c | r | q
      · exact c.elim0
      · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) r)
      · exact congrArg k (hq q)
    by_cases ha : a < n
    · rw [dif_pos ⟨trivial, ha⟩, Finset.sum_eq_single (fun _ => (⟨a, ha⟩ : Fin n))]
      · simp [hgen, Subsingleton.elim (default : Fin _) q₀]
      · intro k _ hk
        have : (k q₀ : ℕ) ≠ a := fun e => hk (funext fun q => by rw [hq q]; exact Fin.ext e)
        rw [if_neg, Finsupp.lsingle_apply, Finsupp.single_zero]
        intro e
        have := DFunLike.congr_fun e ((minimalMarking (circles 1)).marklessLoops.get q₀)
        rw [show (default : Fin _) = q₀ from hq _, Finsupp.single_eq_same,
          Finsupp.single_eq_same] at this
        omega
      · simp
    · rw [dif_neg (fun h => ha h.2)]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg, Finsupp.lsingle_apply, Finsupp.single_zero]
      intro e
      have := DFunLike.congr_fun e ((minimalMarking (circles 1)).marklessLoops.get q₀)
      rw [show (default : Fin _) = q₀ from hq _, Finsupp.single_eq_same,
        Finsupp.single_eq_same] at this
      have := (k q₀).isLt
      omega
  · rw [dif_neg (fun h => hb h.1), if_neg, LinearMap.zero_apply]
    intro h
    exact hb ((h theArc).trans (if_pos theArc_isClosingArc))

/-- The classes over the cycles of a marked diagram span if every cycle of the minimally marked
diagram is what such a cycle becomes when the marks are erased. -/
theorem span_eq_top_of_lift {X Y : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X Y)
    (h : ∀ ε i j v, (minimalMarking X).IsCycle n ε i j v →
      ∃ u, L.marking.IsCycle n ε i j u ∧ L.marking.forget n u = v) (i j : ℤ) :
    Submodule.span ℚ {z | ∃ ε u, L.IsCycleOver n ε i j u z} = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨v, w, z₀, z₁, hv, hz₀, hw, hz₁, rfl⟩ := exists_isCycle_add n z
  obtain ⟨u, ⟨h1, h2, h3⟩, rfl⟩ := h 0 i j v hv
  obtain ⟨u', ⟨h1', h2', h3'⟩, rfl⟩ := h 1 i j w hw
  exact add_mem (Submodule.subset_span ⟨0, u, h1, h2, h3, hz₀⟩)
    (Submodule.subset_span ⟨1, u', h1', h2', h3', hz₁⟩)

/-- The chain `1` of the empty diagram, in the tridegree zero. -/
theorem hasTridegree_noGen : emptyMarking.HasTridegree n 0 0 0 (Finsupp.single (noGen n) 1) := by
  classical
  intro γ a ha
  rw [eq_noGen n γ] at ha ⊢
  simp at ha
  subst ha
  obtain ⟨h1, h2, h3⟩ := emptyMarking.degrees_indexEquiv n (noGen n)
  refine ⟨h1.trans (by simp), h2.trans (by simp), ?_⟩
  refine (congrArg (· + _) h3).trans ?_
  simp

/-- The bigraded homology of a diagram, all degrees together. -/
abbrev totalHomology (X : Σ P : Diagram.PD, P.Orientation) :=
  ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)

/-- The inclusion of one bidegree. -/
abbrev incl (X : Σ P : Diagram.PD, P.Orientation) (i j : ℤ) :
    linkHomology n X.1 X.2 i j →ₗ[ℚ] totalHomology n X :=
  DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j)

/-- The inclusion of a bidegree is injective. -/
theorem incl_injective (X : Σ P : Diagram.PD, P.Orientation) (i j : ℤ) :
    Function.Injective (incl n X i j) :=
  DirectSum.of_injective (i, j)

/-- A multiple of a map induces the same multiple of the map of homology, and nothing else. -/
theorem induces_smul_iff {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}
    {p : ZMod 2} {q : ℤ} {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {f : totalHomology n X →ₗ[ℚ] totalHomology n Y} (hm : ∀ l, 0 < L.marking.loopMarks l)
    (h : L.Induces n p 0 q g f) (r : ℚ)
    (f' : totalHomology n X →ₗ[ℚ] totalHomology n Y) :
    L.Induces n p 0 q (r • g) f' ↔ f' = r • f := by
  constructor
  · intro h'
    refine DirectSum.linearMap_ext ℚ fun a => ?_
    obtain ⟨i, j⟩ := a
    refine LinearMap.ext fun z => ?_
    induction (DiscMatching.span_isCycleOver_of_marked hm i j ▸ Submodule.mem_top :
      z ∈ Submodule.span ℚ
        {z | ∃ ε v, L.IsCycleOver n ε i j v z}) using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨ε, v, hv⟩ := hz
      obtain ⟨z₁, e₁, r₁⟩ := (DiscMatching.induces_zero_iff.1 h).2 ε i j v z hv
      obtain ⟨z₂, e₂, r₂⟩ := (DiscMatching.induces_zero_iff.1 h').2 ε i j v z hv
      rw [LinearMap.smul_apply, map_smul] at r₂
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply]
      rw [e₁, e₂, r₂.eq (r₁.smul r), map_smul]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smul, hx]
  · rintro rfl
    refine ⟨isChainMap_smul n h.1 r, fun ε i j v z hv => ?_⟩
    obtain ⟨z₁, e₁, r₁⟩ := h.2 ε i j v z hv
    refine ⟨r • z₁, ?_, ?_⟩
    · rw [LinearMap.smul_apply, e₁, map_smul]
    · rw [LinearMap.smul_apply, map_smul]
      exact r₁.smul r

/-- The map that is `f` on one bidegree and zero on the others. -/
def concentrated {X Y : Σ P : Diagram.PD, P.Orientation} (i j d e : ℤ)
    (f : ModuleCat.of ℚ (linkHomology n X.1 X.2 i j) →ₗ[ℚ]
      ModuleCat.of ℚ (linkHomology n Y.1 Y.2 (i + d) (j + e))) :
    totalHomology n X →ₗ[ℚ] totalHomology n Y :=
  DirectSum.toModule ℚ _ _ fun a => if h : a = (i, j) then
    h ▸ (DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
      (i + d, j + e) ∘ₗ f) else 0

/-- It is homogeneous. -/
theorem isHomogeneous_concentrated {X Y : Σ P : Diagram.PD, P.Orientation} (i j d e : ℤ)
    (f : ModuleCat.of ℚ (linkHomology n X.1 X.2 i j) →ₗ[ℚ]
      ModuleCat.of ℚ (linkHomology n Y.1 Y.2 (i + d) (j + e))) :
    GradedModule.IsHomogeneous (concentrated n i j d e f) (d, e) := by
  intro a x
  rw [concentrated, DirectSum.toModule_lof]
  by_cases h : a = (i, j)
  · subst h
    rw [dif_pos rfl, Prod.mk_add_mk]
    exact ⟨f x, rfl⟩
  · rw [dif_neg h]
    exact ⟨0, by simp⟩

/-- The value of a concentrated map at its bidegree. -/
theorem concentrated_incl {X Y : Σ P : Diagram.PD, P.Orientation} (i j d e : ℤ)
    (f : ModuleCat.of ℚ (linkHomology n X.1 X.2 i j) →ₗ[ℚ]
      ModuleCat.of ℚ (linkHomology n Y.1 Y.2 (i + d) (j + e)))
    (z : linkHomology n X.1 X.2 i j) :
    concentrated n i j d e f (incl n X i j z) = incl n Y (i + d) (j + e) (f z) := by
  simp only [concentrated, incl, DirectSum.toModule_lof, dif_pos]
  rfl

/-- A homogeneous map with a prescribed value at a nonzero class, zero in the other bidegrees. -/
theorem exists_homogeneous_eq (X Y : Σ P : Diagram.PD, P.Orientation) {i j d e i' j' : ℤ}
    {z : linkHomology n X.1 X.2 i j} (hz : z ≠ 0) (hi : i + d = i') (hj : j + e = j')
    (w : linkHomology n Y.1 Y.2 i' j') :
    ∃ f : totalHomology n X →ₗ[ℚ] totalHomology n Y, GradedModule.IsHomogeneous f (d, e) ∧
      f (incl n X i j z) = incl n Y i' j' w ∧
      ∀ i₁ j₁, (i₁, j₁) ≠ (i, j) → ∀ z₁, f (incl n X i₁ j₁ z₁) = 0 := by
  subst hi hj
  obtain ⟨f₀, hf⟩ := exists_linearMap_eq
    (W := ModuleCat.of ℚ (linkHomology n Y.1 Y.2 (i + d) (j + e))) hz w
  refine ⟨concentrated n i j d e f₀, isHomogeneous_concentrated n i j d e f₀,
    (concentrated_incl n i j d e f₀ z).trans (congrArg (incl n Y (i + d) (j + e)) hf),
    fun i₁ j₁ h z₁ => ?_⟩
  simp only [concentrated, incl, DirectSum.toModule_lof, dif_neg h, LinearMap.zero_apply]

/-- The chains of crossingless diagrams are in cohomological degree `0`. -/
theorem isInDegree_circles {k : ℕ} (hk : k ≤ 1) (v : (minimalMarking (circles k)).Chain n) :
    (minimalMarking (circles k)).IsInDegree n 0 v := by
  intro γ _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · rw [eq_emptyGen n γ]; rfl
  · rw [eq_circleGen n γ]; rfl

/-- A class that a chain of the empty diagram represents is zero, or the chain and the class are
nonzero in tridegree zero. -/
theorem represents_empty_cases {ε : ZMod 2} {i j : ℤ}
    {v : (minimalMarking (circles 0)).Chain n} {z : linkHomology n (circles 0).1 (circles 0).2 i j}
    (h : Represents n (circles 0) ε i j v z) : z = 0 ∧ (i ≠ 0 ∨ v = 0) ∨ ε = 0 ∧ i = 0 ∧ j = 0 := by
  by_cases hi : i = 0
  · subst hi
    by_cases hv : v = 0
    · exact .inl ⟨eq_zero_of_linkCoordinates n h (by rw [hv, linkCoordinates_zero]), .inr hv⟩
    · exact .inr (tridegree_empty n
        (hasTridegree_of_linkCoordinates (isInDegree_circles n zero_le_one v) h.1.2) hv)
  · exact .inl ⟨eq_zero_of_linkCoordinates n h
      (linkCoordinates_eq_zero n (isInDegree_circles n zero_le_one v) (Ne.symm hi)), .inl hi⟩

/-- `ι` takes `1` to `X⁰` when the marks are erased. -/
theorem forget_unitMap (hn : 0 < n) (v : emptyMarking.Chain n) :
    ∃ r : ℚ, emptyMarking.forget n v = r • Finsupp.single (emptyGen n) 1 ∧
      oneMark.forget n (unitMap n v) = r • Finsupp.single (circleGen n ⟨0, hn⟩) 1 := by
  refine ⟨constantCoeff (v (noGen n)), ?_, ?_⟩
  · conv_lhs => rw [chain_empty_eq n v]
    rw [map_smul, forget_noGen, map_one, one_smul]
  · conv_lhs => rw [chain_empty_eq n v]
    rw [map_smul, map_smul, unitMap_single]
    have h := forget_arcGen n 1 0
    rw [pow_zero, dif_pos ⟨rfl, hn⟩] at h
    rw [h]

/-- The degree of the odd generator of the arc times a power of the mark. -/
theorem hasTridegree_arcGen (a : ℕ) :
    oneMark.HasTridegree n 1 0 (2 * (a : ℤ) + 1 - n)
      (Finsupp.single (arcGen n 1) (X theMark ^ a)) := by
  classical
  intro γ b hb
  by_cases h : γ = arcGen n 1
  · subst h
    rw [Finsupp.single_eq_same, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.support_monomial] at hb
    simp at hb
    subst hb
    obtain ⟨h1, h2, h3⟩ := oneMark.degrees_indexEquiv n (arcGen n 1)
    rw [Fintype.sum_unique] at h1 h2 h3
    refine ⟨h1.trans rfl, h2.trans rfl, ?_⟩
    refine (congrArg (· + _) h3).trans ?_
    rw [Finsupp.degree_single]
    show ((n : ℤ) + 1 - 2 * n) + 2 * (a : ℤ) = _
    ring
  · simp [Finsupp.single_eq_of_ne h] at hb

/-- The odd generator of the arc times a polynomial is a cycle of both differentials. -/
theorem differentials_arcGen (p : MvPolynomial oneMark.MarkVar ℚ) :
    oneMark.factorDifferential n (Finsupp.single (arcGen n 1) p) = 0 ∧
      oneMark.edgeDifferential n (Finsupp.single (arcGen n 1) p) = 0 := by
  classical
  have h : oneMark.factorDifferential n (Finsupp.single (arcGen n 1) 1) = 0 ∧
      oneMark.edgeDifferential n (Finsupp.single (arcGen n 1) 1) = 0 := by
    rw [LinkMarking.factorDifferential_single, LinkMarking.edgeDifferential_single]
    constructor <;> refine Finset.sum_eq_zero fun r _ => ?_ <;> obtain rfl := position_eq r
    · have hz : ∀ h' : Fin 2,
          oneMark.dEntry n (.inr (.inl theArc)) h' (1 : Fin 2) = 0 := by
        intro h'
        have : (oneMark.linkArcs.get theArc).1 = (oneMark.linkArcs.get theArc).2 :=
          (mark_eq _).trans (mark_eq _).symm
        rw [List.get_eq_getElem] at this
        fin_cases h' <;> simp [LinkMarking.dEntry, this]
      rw [arcGen_theArc]
      refine smul_eq_zero.2 (.inr (Finset.sum_eq_zero fun h' _ => ?_))
      rw [hz, Finsupp.single_zero]
    · simp [LinkMarking.eEntry]
  rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h.1, h.2]
  simp

/-- On one arc the differential of the complex is zero. -/
theorem edgeDifferential_oneMark (v : oneMark.Chain n) : oneMark.edgeDifferential n v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add v w hv hw => rw [map_add, hv, hw, add_zero]
  | single γ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      LinkMarking.edgeDifferential_single, Finset.sum_eq_zero, smul_zero]
    intro r _
    obtain rfl := position_eq r
    simp [LinkMarking.eEntry]

/-- The trace kills the image of the differential of the factorizations. -/
theorem traceMap_factorDifferential (hn : 0 < n) (v : oneMark.Chain n) :
    traceMap n (oneMark.factorDifferential n v) = 0 := by
  classical
  suffices h : ∀ b k, traceMap n
      (oneMark.factorDifferential n (Finsupp.single (arcGen n b) (X theMark ^ k))) = 0 from
    LinearMap.congr_fun (f := (traceMap n).comp
      ((oneMark.factorDifferential n).restrictScalars ℚ)) (g := 0)
      (hom_ext_oneMark n fun b k => h b k) v
  intro b k
  have hp : (X theMark ^ k : MvPolynomial oneMark.MarkVar ℚ) = X theMark ^ k * 1 := (mul_one _).symm
  rw [hp, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · rw [LinkMarking.factorDifferential_single, Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    obtain rfl := position_eq r
    rw [Finset.smul_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero fun h' _ => ?_
    rw [smul_comm, map_zsmul, Finsupp.smul_single, smul_eq_mul, arcGen_theArc]
    have hy : (oneMark.linkArcs.get theArc).1 = theMark := mark_eq _
    have hz : (oneMark.linkArcs.get theArc).2 = theMark := mark_eq _
    rw [List.get_eq_getElem] at hy hz
    have hu : ∀ b' : Fin 2, Function.update (arcGen n (0 : Fin 2)) (.inr (.inl theArc)) b' =
        arcGen n b' := fun b' => by
      refine (eq_arcGen n _).trans (congrArg (arcGen n) ?_)
      exact Function.update_self _ _ _
    fin_cases h'
    · simp [LinkMarking.dEntry]
    · refine smul_eq_zero.2 (.inr ?_)
      refine (congrArg (fun g => traceMap n (Finsupp.single g _)) (hu 1)).trans ?_
      have hd : ((X theMark : MvPolynomial oneMark.MarkVar ℚ) ^ k *
          oneMark.dEntry n (.inr (.inl theArc)) (1 : Fin 2) (0 : Fin 2)) =
            ∑ i ∈ Finset.range (n + 1), X theMark ^ (k + (i + (n - i))) := by
        simp [LinkMarking.dEntry, hy, hz, arcPoly, Finset.mul_sum, ← pow_add]
      refine (congrArg (fun p => traceMap n (Finsupp.single (arcGen n 1) p)) hd).trans ?_
      rw [Finsupp.single_finsetSum, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [traceMap_single n 1 _ hn, if_neg]
      simp only [Finset.mem_range] at hi
      omega
  · have h : oneMark.factorDifferential n (Finsupp.single (arcGen n 1) 1) = 0 :=
      (differentials_arcGen n 1).1
    rw [h, smul_zero, map_zero]

/-- A nonzero multiple of `ι` is a morphism of parity `1` and internal degree `1 - n`. -/
theorem isInsideMap_unitMap (c : ℚ) :
    birthMatching.IsInsideMap n 1 0 (1 - (n : ℤ)) (c • unitMap n) := by
  classical
  have hv : ∀ v, ∃ r : ℚ, (c • unitMap n) v = r • Finsupp.single (arcGen n 1) 1 ∧
      v = constantCoeff (v (noGen n)) • Finsupp.single (noGen n) 1 ∧
      r = c * constantCoeff (v (noGen n)) := fun v => by
    refine ⟨_, ?_, chain_empty_eq n v, rfl⟩
    conv_lhs => rw [chain_empty_eq n v, LinearMap.smul_apply, map_smul, unitMap_single, smul_smul]
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨⟨fun x => isEmptyElim x, fun r => isEmptyElim r⟩, fun
    ε i j v hvd => ?_, fun v => ?_,
    0, isOutsideLinear_zero n _ _ _, isHomogeneous_zero n _ _ _ _, fun v => ?_⟩
  · obtain ⟨r, hr, hv', hr'⟩ := hv v
    rw [hr]
    rcases eq_or_ne r 0 with rfl | hr0
    · intro γ a ha; simp at ha
    have hc : constantCoeff (v (noGen n)) ≠ 0 := fun h => hr0 (by rw [hr', h, mul_zero])
    have h1 := hvd (noGen n) 0 (MvPolynomial.mem_support_iff.2 hc)
    have h2 := hasTridegree_noGen n (noGen n) 0 (by simp)
    obtain ⟨rfl, rfl, rfl⟩ : ε = 0 ∧ i = 0 ∧ j = 0 :=
      ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
    refine hasTridegree_rat_smul n ?_ r
    simpa using hasTridegree_arcGen n 0
  · obtain ⟨r, hr, -, -⟩ := hv v
    show oneMark.factorDifferential n ((c • unitMap n) v) = _
    rw [hr, LinearMap.map_smul_of_tower, (differentials_arcGen n 1).1, smul_zero]
    show (0 : oneMark.Chain n) =
      paritySign (1 : ZMod 2) • (c • unitMap n) (emptyMarking.factorDifferential n v)
    rw [(differentials_empty n v).1, map_zero, smul_zero]
  · obtain ⟨r, hr, -, -⟩ := hv v
    show oneMark.edgeDifferential n ((c • unitMap n) v) -
      (c • unitMap n) (emptyMarking.edgeDifferential n v) = _
    rw [hr, LinearMap.map_smul_of_tower, (differentials_arcGen n 1).2, smul_zero,
      (differentials_empty n v).2, map_zero]
    simp

/-- A nonzero multiple of `ε` is a morphism of parity `1` and internal degree `1 - n`. -/
theorem isInsideMap_traceMap (hn : 0 < n) (c : ℚ) :
    deathMatching.IsInsideMap n 1 0 (1 - (n : ℤ)) (c • traceMap n) := by
  classical
  refine DiscMatching.isInsideMap_zero_iff.2
    ⟨⟨fun x x' hx => by simp at hx, fun r r' hr => by simp at hr⟩,
    fun ε i j v hv => ?_, fun v => ?_, 0, isOutsideLinear_zero n _ _ _,
    isHomogeneous_zero n _ _ _ _, fun v => ?_⟩
  · rw [LinearMap.smul_apply]
    refine hasTridegree_rat_smul n (fun γ a ha => ?_) c
    obtain rfl := eq_noGen n γ
    obtain rfl : a = 0 := Subsingleton.elim _ _
    have e : traceMap n v = coeff (Finsupp.single theMark (n - 1)) (v (arcGen n 1)) •
        Finsupp.single (noGen n) 1 := by
      rw [traceMap, Finsupp.lsum_apply, Finsupp.sum_eq_single (arcGen n 1)]
      · rw [arcGen_theArc, if_pos rfl]
        simp [Algebra.smul_def]
      · intro γ _ hγ
        rw [eq_arcGen n γ] at hγ ⊢
        rw [arcGen_theArc, if_neg (fun h => hγ (by rw [h])), LinearMap.zero_apply]
      · intro _; exact map_zero _
    rw [MvPolynomial.mem_support_iff] at ha
    have hc : coeff (Finsupp.single theMark (n - 1)) (v (arcGen n 1)) ≠ 0 := fun h =>
      ha (by rw [e, h, zero_smul]; simp)
    have h1 := hv _ _ (MvPolynomial.mem_support_iff.2 hc)
    have h2 := hasTridegree_arcGen n (n - 1) (arcGen n 1) (Finsupp.single theMark (n - 1))
      (by simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_pow])
    obtain ⟨rfl, rfl, rfl⟩ : ε = 1 ∧ i = 0 ∧ j = 2 * ((n - 1 : ℕ) : ℤ) + 1 - n :=
      ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
    have h3 := hasTridegree_noGen n (noGen n) 0 (by simp)
    refine ⟨h3.1.trans (by decide), h3.2.1, h3.2.2.trans ?_⟩
    rw [Nat.cast_sub hn]; push_cast; ring
  · show emptyMarking.factorDifferential n ((c • traceMap n) v) =
      paritySign (1 : ZMod 2) • (c • traceMap n) (oneMark.factorDifferential n v)
    rw [(differentials_empty n _).1, LinearMap.smul_apply, traceMap_factorDifferential n hn,
      smul_zero, smul_zero]
  · show emptyMarking.edgeDifferential n ((c • traceMap n) v) -
      (c • traceMap n) (oneMark.edgeDifferential n v) = _
    rw [(differentials_empty n _).2, edgeDifferential_oneMark, map_zero, sub_zero]
    simp

/-- The number of things of one kind inside, when all things are. -/
theorem card_none {A B : Type} (P : A ≃. B) (h : P = ⊥) :
    Nat.card {x // P x = none} = Nat.card A :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun x => by rw [h]; rfl)

/-- A sign is not zero. -/
theorem ne_zero_of_sign {c : ℚ} (hc : c = 1 ∨ c = -1) : c ≠ 0 := by
  rcases hc with rfl | rfl <;> norm_num

/-- The trace parameter `ζ = ±1 / (n + 1)` is not zero. -/
theorem ne_zero_of_trace {ζ : ℚ} (hζ : ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) :
    ζ ≠ 0 :=
  left_ne_zero_of_mul (ne_zero_of_sign hζ)

/-- A matching made by a step is one outside and has the shape of its kind. -/
theorem matchesOutside_of_isMadeBy {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}
    {s : Knot.MovieStep X Y} (h : L.IsMadeBy s) : L.MatchesOutside ∧ L.HasShape s.kind := by
  obtain ⟨hm, hm', hout, hd, hd', -, -, hshape⟩ := h
  exact ⟨⟨hm, hm', fun r r' e => ⟨(hout r r' e).1, (hout r r' e).2.1⟩, hd, hd'⟩, hshape⟩

/-- `ε` reads the coefficient of `Xⁿ⁻¹` after the marks are erased. -/
theorem forget_traceMap (hn : 0 < n) (v : oneMark.Chain n) :
    emptyMarking.forget n (traceMap n v) =
      constantCoeff ((oneMark.forget n v) (circleGen n ⟨n - 1, by omega⟩)) •
        Finsupp.single (emptyGen n) 1 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, Finsupp.add_apply, add_smul]
  | single γ p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [Finsupp.single_add, map_add, hp, hq, Finsupp.add_apply, add_smul]
    | monomial d r =>
      have hr : (monomial d r : MvPolynomial oneMark.MarkVar ℚ) = r • monomial d 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hr, ← Finsupp.smul_single, monomial_oneMark, eq_arcGen n γ]
      generalize (show Fin 2 from γ (.inr (.inl theArc))) = b
      rw [map_smul, map_smul, map_smul, Finsupp.smul_apply, constantCoeff_smul, smul_eq_mul,
        mul_smul]
      refine congrArg (r • ·) ?_
      rw [traceMap_single n b _ hn, forget_arcGen]
      by_cases hb : b = 1
      · subst hb
        by_cases hk : d theMark + 1 = n
        · rw [if_pos ⟨rfl, hk⟩, forget_noGen, dif_pos ⟨rfl, by omega⟩]
          have : (⟨d theMark, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by simp only; omega)
          simp [this, Finsupp.single_eq_same]
        · rw [if_neg fun h => hk h.2, map_zero]
          split_ifs with hlt
          · rw [Finsupp.single_eq_of_ne, map_zero, zero_smul]
            intro e
            have := congrArg (fun γ : (minimalMarking (circles 1)).Index n =>
              ((show Fin n from γ (.inr (.inr ⟨0, by decide +kernel⟩))) : ℕ)) e
            simp only [circleGen] at this
            omega
          · simp
      · rw [if_neg fun h => hb h.1, dif_neg fun h => hb h.1]
        simp

/-- A class that a chain of the circle represents is zero with vanishing coordinates, or the
chain is a multiple of one power of `X` in its tridegree. -/
theorem represents_circle_cases {ε : ZMod 2} {i j : ℤ}
    {v : (minimalMarking (circles 1)).Chain n} {z : linkHomology n (circles 1).1 (circles 1).2 i j}
    (h : Represents n (circles 1) ε i j v z) :
    z = 0 ∧ (i ≠ 0 ∨ v = 0) ∨ ∃ (k : Fin n) (c : ℚ), ε = 1 ∧ i = 0 ∧
      j = 2 * ((k : ℕ) : ℤ) + 1 - n ∧ v = c • Finsupp.single (circleGen n k) 1 := by
  by_cases hi : i = 0
  · subst hi
    by_cases hv : v = 0
    · exact .inl ⟨eq_zero_of_linkCoordinates n h (by rw [hv, linkCoordinates_zero]), .inr hv⟩
    · exact .inr (eq_smul_circleGen n
        (hasTridegree_of_linkCoordinates (isInDegree_circles n le_rfl v) h.1.2) hv)
  · exact .inl ⟨eq_zero_of_linkCoordinates n h
      (linkCoordinates_eq_zero n (isInDegree_circles n le_rfl v) (Ne.symm hi)), .inl hi⟩

/-- Two markings with the same numbers of marks are the same. -/
theorem marking_ext {k r : ℕ} {m : LinkMarking (circles k)} (h : ∀ l, m.loopMarks l = r) :
    m = circleMarking k r := by
  obtain ⟨mk, he, hp, lm⟩ := m
  have h1 : mk = (circleMarking k r).marks := funext fun d =>
    d.elim (fun d => d.1.elim0) isEmptyElim
  have h2 : lm = fun _ => r := funext h
  subst h1 h2
  rfl

/-- The marks of circles are those on the circles. -/
def markEquiv {k : ℕ} (m : LinkMarking (circles k)) :
    m.MarkVar ≃ Σ l : Fin k, Fin (m.loopMarks l) where
  toFun
    | .inl p => isEmptyElim p
    | .inr (.inl e) => (e.1.1.elim (fun d => d.1.elim0) isEmptyElim)
    | .inr (.inr y) => y
  invFun y := .inr (.inr y)
  left_inv := by
    rintro (p | e | y)
    · exact isEmptyElim p
    · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
    · rfl
  right_inv _ := rfl

/-- Every marking of the empty diagram is the same. -/
theorem eq_emptyMarking (m : LinkMarking (circles 0)) : m = emptyMarking :=
  marking_ext fun l => l.elim0

/-- A circle all whose marks are inside a disc with one mark inside has one mark. -/
theorem eq_oneMark {Y : Type} [IsEmpty Y] (m : LinkMarking (circles 1)) (M : m.MarkVar ≃. Y)
    (h : Nat.card {x // M x = none} = 1) : m = oneMark := by
  refine marking_ext fun l => ?_
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hall : ∀ x, M x = none := fun x => by
    rcases M x with _ | y
    · rfl
    · exact isEmptyElim y
  rw [Nat.card_congr ((Equiv.subtypeUnivEquiv hall).trans (markEquiv m)), Nat.card_sigma,
    Fintype.sum_unique, Nat.card_fin] at h
  exact h

/-- A partial bijection into a type without elements is empty. -/
theorem pequiv_eq_bot {A B : Type} [IsEmpty B] (P : A ≃. B) : P = ⊥ :=
  PEquiv.ext fun a => by rcases P a with _ | b <;> [rfl; exact isEmptyElim b]

/-- The matching of a birth on the empty diagram is the one in which the circle is inside. -/
theorem eq_birthMatching {L : DiscMatching (circles 0) (circles 1)}
    {s : Knot.MovieStep (circles 0) (circles 1)} (hs : s.kind = .birth) (h : L.IsMadeBy s) :
    L = birthMatching := by
  obtain ⟨m, m', P, M⟩ := L
  obtain ⟨-, -, -, -, -, -, -, hshape⟩ := h
  rw [hs] at hshape
  obtain ⟨-, -, -, hcard⟩ := hshape
  obtain rfl := eq_emptyMarking m
  obtain rfl := eq_oneMark m' M.symm hcard
  have hP : P = ⊥ := PEquiv.ext fun a => isEmptyElim a
  have hM : M = ⊥ := PEquiv.ext fun a => isEmptyElim a
  subst hP hM
  rfl

/-- The matching of the death of a circle is the one in which the circle is inside. -/
theorem eq_deathMatching {L : DiscMatching (circles 1) (circles 0)}
    {s : Knot.MovieStep (circles 1) (circles 0)} (hs : s.kind = .death) (h : L.IsMadeBy s) :
    L = deathMatching := by
  obtain ⟨m, m', P, M⟩ := L
  obtain ⟨-, -, -, -, -, -, -, hshape⟩ := h
  rw [hs] at hshape
  obtain ⟨⟨-, -, hcard⟩, -⟩ := hshape
  obtain rfl := eq_emptyMarking m'
  obtain rfl := eq_oneMark m M hcard
  obtain rfl := pequiv_eq_bot P
  obtain rfl := pequiv_eq_bot M
  rfl

/-- The homogeneous maps between the bigraded spaces. -/
abbrev GradedMap (X Y : Σ P : Diagram.PD, P.Orientation) :=
  {f : totalHomology n X →ₗ[ℚ] totalHomology n Y // ∃ d, GradedModule.IsHomogeneous f d}

/-- Classes up to a nonzero factor. -/
theorem class_smul {X Y : Σ P : Diagram.PD, P.Orientation} (f g : GradedMap n X Y) {c : ℚ}
    (hc : c ≠ 0) (h : g.1 = c • f.1) :
    (Quot.mk _ g : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ f :=
  (Quot.sound ⟨Units.mk0 c hc, h⟩).symm

/-- A class is zero only if its map is. -/
theorem class_eq_zero {X Y : Σ P : Diagram.PD, P.Orientation} {f g : GradedMap n X Y}
    (h : (Quot.mk _ g : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ f) (hf : f.1 = 0) :
    g.1 = 0 := by
  have key : ∀ a b : GradedMap n X Y, Relation.EqvGen
      (fun f g : GradedMap n X Y => ∃ u : ℚˣ, g.1 = u • f.1) a b → (a.1 = 0 ↔ b.1 = 0) := by
    intro a b hab
    induction hab with
    | rel a b h => obtain ⟨u, hu⟩ := h; rw [hu, smul_eq_zero_iff_eq]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key g f (Quot.eqvGen_exact h)).2 hf

/-- Some frames and some cobordism present the movie whose only step is `s`. -/
abbrev IsPresented {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y) : Prop :=
  ∃ (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link),
    ((Knot.Movie.nil X).snoc s).Represents F [] G E

local instance isEmpty_dart_circles (k : ℕ) : IsEmpty (circles k).1.Dart := ⟨fun d => d.1.elim0⟩

/-- The step from the empty diagram to itself that says that a circle is born. -/
def falseBirth : Knot.MovieStep (circles 0) (circles 0) :=
  (.birth, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False)

/-- The sum of the Euler characteristics of the steps of a movie. -/
def movieEuler {X : Σ P : Diagram.PD, P.Orientation} :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Z → ℤ
  | _, @Quiver.Path.nil _ Knot.movieQuiver _ => 0
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s =>
    movieEuler m + stepEulerCharacteristic s.kind

/-- A map of nonzero degree from the homology of the empty diagram to itself is zero. -/
theorem eq_zero_of_hasDegree_empty {f : GradedMap n (circles 0) (circles 0)} {d : ℤ} (hd : d ≠ 0)
    (h : GradedModule.IsHomogeneous f.1 (0, d)) : f.1 = 0 := by
  have hzero : ∀ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) →
      ∀ z : linkHomology n (circles 0).1 (circles 0).2 i j, z = 0 := by
    intro i j hij z
    obtain ⟨v, w, z₀, z₁, -, hv, -, hw, rfl⟩ := exists_isCycle_add n z
    rcases represents_empty_cases n hv with ⟨h₀, -⟩ | ⟨-, h1, h2⟩
    · rcases represents_empty_cases n hw with ⟨h₁, -⟩ | ⟨h, -, -⟩
      · rw [h₀, h₁, add_zero]
      · exact absurd h (by decide)
    · rcases hij with h | h
      · exact (h h1).elim
      · exact (h h2).elim
  refine DirectSum.linearMap_ext ℚ fun a => LinearMap.ext fun x => ?_
  obtain ⟨y, hy⟩ := h a x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
  by_cases ha : a.1 = 0 ∧ a.2 = 0
  · rw [hy, hzero _ _ (.inr (by simp [ha.2, hd])) y, map_zero]
  · rw [hzero a.1 a.2 (by tauto) x, map_zero, map_zero]

/-- Without marks nothing is erased. -/
theorem forget_circleGen (k : Fin n) :
    (minimalMarking (circles 1)).forget n (Finsupp.single (circleGen n k) 1) =
      Finsupp.single (circleGen n k) 1 := by
  classical
  have hnoarc : ∀ a : Fin (minimalMarking (circles 1)).linkArcs.length, False :=
    fun a => Fin.elim0 (α := False) (Fin.cast (by decide +kernel) a)
  have hlen : (minimalMarking (circles 1)).marklessLoops.length = 1 := by decide +kernel
  let q₀ : Fin (minimalMarking (circles 1)).marklessLoops.length := ⟨0, by omega⟩
  have hq : ∀ q, q = q₀ := fun q => Fin.ext (by have := q.isLt; simp only [q₀]; omega)
  have : Unique (Fin (minimalMarking (circles 1)).marklessLoops.length) := ⟨⟨q₀⟩, hq⟩
  have hgen : ∀ f : Fin (minimalMarking (circles 1)).marklessLoops.length → Fin n,
      (minimalMarking (circles 1)).minimalIndex n (circleGen n k) f = circleGen n (f q₀) := by
    intro f
    funext r
    rcases r with c | r | q
    · exact c.elim0
    · exact (hnoarc r).elim
    · exact congrArg f (hq q)
  have hγ : ((show Fin n from circleGen n k (.inr (.inr default))) : ℕ) = k := rfl
  rw [LinkMarking.forget, Finsupp.lsum_single, if_pos (fun a => (hnoarc a).elim),
    LinearMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single (fun _ => k)]
  · simp [hgen, hγ, MvPolynomial.coeff_X_pow]
  · intro f _ hf
    have hne : (f default : ℕ) ≠ k := fun e => hf (funext fun q => by
      rw [Subsingleton.elim q default]; exact Fin.ext e)
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_one,
      LinearMap.mulRight_apply, one_mul, Fintype.prod_unique, Fintype.sum_unique, hγ,
      LinearMap.coe_restrictScalars, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X_pow]
    rw [if_neg, Finsupp.lsingle_apply, Finsupp.single_zero]
    intro e
    exact hne (Finsupp.single_injective _ e).symm
  · simp

/-- Cycles of the markless circle are their own lifts. -/
theorem lift_markless {ε : ZMod 2} {i j : ℤ} {v : (minimalMarking (circles 1)).Chain n}
    (hv : (minimalMarking (circles 1)).IsCycle n ε i j v) :
    (minimalMarking (circles 1)).forget n v = v := by
  by_cases h : v = 0
  · rw [h, map_zero]
  · obtain ⟨k, c, -, -, -, rfl⟩ := eq_smul_circleGen n hv.1 h
    rw [map_smul, forget_circleGen]

/-- The matching of an isotopy of the empty diagram has nothing inside. -/
theorem eq_identityMatching_empty (L : DiscMatching (circles 0) (circles 0)) :
    L = identityMatching emptyMarking := by
  obtain ⟨m, m', P, M⟩ := L
  obtain rfl := eq_emptyMarking m
  obtain rfl := eq_emptyMarking m'
  obtain rfl : P = PEquiv.refl _ := PEquiv.ext fun a => isEmptyElim a
  obtain rfl : M = PEquiv.refl _ := PEquiv.ext fun a => isEmptyElim a
  rfl

/-- An isotopy of two circles in which each is related to both. -/
abbrev mergingIsotopy : Knot.MovieStep (circles 2) (circles 2) :=
  (Knot.MoveKind.isotopy, Eq, fun _ _ => True, fun _ _ => False, fun _ _ => False)

/-- The two marks on the circle. -/
def circleMark (r : Fin 2) : (circleMarking 1 2).MarkVar := .inr (.inr ⟨(0 : Fin 1), r⟩)

/-- Rescaling each power of `X` on the circle by its own factor. -/
def scalePowers (w : Fin n → ℚ) :
    (minimalMarking (circles 1)).Chain n →ₗ[ℚ] (minimalMarking (circles 1)).Chain n :=
  Finsupp.lsum ℚ fun γ => w (show Fin n from γ (.inr (.inr ⟨0, by decide +kernel⟩))) •
    Finsupp.lsingle γ

/-- Its coefficients. -/
theorem scalePowers_apply (w : Fin n → ℚ) (v : (minimalMarking (circles 1)).Chain n)
    (γ : (minimalMarking (circles 1)).Index n) :
    scalePowers n w v γ = w (show Fin n from γ (.inr (.inr ⟨0, by decide +kernel⟩))) • v γ := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => simp [map_add, hv, hv', smul_add]
  | single δ p =>
    rw [scalePowers, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
      Finsupp.smul_apply]
    by_cases h : γ = δ
    · subst h; rfl
    · rw [Finsupp.single_eq_of_ne h, smul_zero, smul_zero]

/-- Two rescalings compose to that by the products. -/
theorem scalePowers_comp (w w' : Fin n → ℚ) (h : ∀ k, w' k * w k = 1) :
    scalePowers n w' ∘ₗ scalePowers n w = LinearMap.id :=
  LinearMap.ext fun v => Finsupp.ext fun γ => by
    rw [LinearMap.comp_apply, scalePowers_apply, scalePowers_apply, smul_smul, h, one_smul]
    rfl

/-- Rescaling keeps the three degrees. -/
theorem hasTridegree_scalePowers (w : Fin n → ℚ) {ε : ZMod 2} {i j : ℤ}
    {v : (minimalMarking (circles 1)).Chain n}
    (hv : (minimalMarking (circles 1)).HasTridegree n ε i j v) :
    (minimalMarking (circles 1)).HasTridegree n (ε + 0) i j (scalePowers n w v) := by
  intro γ a ha
  rw [scalePowers_apply] at ha
  rw [add_zero]
  exact hv γ a (MvPolynomial.support_smul ha)

/-- The circle with one mark staying itself with all of it inside the disc. -/
abbrev circleAllInside : DiscMatching (circles 1) (circles 1) :=
  ⟨oneMark, oneMark, ⊥, ⊥⟩

/-- The circle with two marks, both of its arcs inside a disc and both marks on its boundary. -/
abbrev circleInTwoArcs : DiscMatching (circles 1) (circles 1) :=
  ⟨circleMarking 1 2, circleMarking 1 2, ⊥, PEquiv.refl _⟩

/-- A mark on the boundary of a disc ends one piece inside, but each of the two marks ends two. -/
theorem not_hasDistinctBoundary_twoArcs : ¬ circleInTwoArcs.HasDistinctBoundary := by
  intro h
  have h₀ : (0 : ℕ) < (circleMarking 1 2).linkArcs.length := by decide +kernel
  have h₁ : (1 : ℕ) < (circleMarking 1 2).linkArcs.length := by decide +kernel
  exact absurd (h (circleMark 0) (Option.some_ne_none _) (.inr (.inl ⟨0, h₀⟩))
    (.inr (.inl ⟨1, h₁⟩)) rfl rfl 0 1
    rfl rfl).2 zero_ne_one

section Morphisms

variable {X Y : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

/-- Null homotopic maps add. -/
theorem isNullHomotopic_add {m : LinkMarking X} {u v : m.Chain n →ₗ[ℚ] m.Chain n}
    (hu : m.IsNullHomotopic n u) (hv : m.IsNullHomotopic n v) : m.IsNullHomotopic n (u + v) :=
  (DiscMatching.isNullHomotopic_add
    ((DiscMatching.isNullHomotopic_iff_of_allInside (P := ⊥) (M := ⊥) (fun _ => rfl) fun _ => rfl).2
      hu)
    ((DiscMatching.isNullHomotopic_iff_of_allInside (fun _ => rfl) fun _ => rfl).2
      hv)).isNullHomotopic

/-- Null homotopic maps of a complex stay so between two morphisms. -/
theorem isNullHomotopic_conj {m : LinkMarking X} {m' : LinkMarking Y} {p : ZMod 2}
    {u : m.Chain n →ₗ[ℚ] m'.Chain n} {w : m'.Chain n →ₗ[ℚ] m.Chain n}
    {h : m'.Chain n →ₗ[ℚ] m'.Chain n} (hu : m.IsChainMap n m' p 0 0 u)
    (hw : m'.IsChainMap n m p 0 0 w) (hh : m'.IsNullHomotopic n h) :
    m.IsNullHomotopic n (w ∘ₗ h ∘ₗ u) := by
  have hT : ∀ {A B C : Σ P : Diagram.PD, P.Orientation} {a : LinkMarking A} {b : LinkMarking B}
      {c : LinkMarking C}, DiscMatching.PassesThrough (m := a) (m' := b) (m'' := c) ⊥ ⊥ ⊥ ⊥ ⊥ ⊥ :=
    ⟨fun x x'' h => by simp at h, fun r r'' h => by simp at h⟩
  have h₁ := DiscMatching.isNullHomotopic_isInsideMap_comp hT
    (DiscMatching.isNullHomotopic_comp_isInsideMap hT (isInsideMap_allInside n hu)
      ((DiscMatching.isNullHomotopic_iff_of_allInside (fun _ => rfl) fun _ => rfl).2 hh))
    (isInsideMap_allInside n hw)
  rw [add_zero, CharTwo.add_self_eq_zero] at h₁
  exact h₁.isNullHomotopic

end Morphisms

end KhovanovRozansky.Test

end
