import Canon.Knot.Movie.Sanity
import Canon.Lemmas.KhovanovRozansky.KinkDiscUnique
import Canon.Lemmas.KhovanovRozansky.MatchedMaps
import Canon.Lemmas.KhovanovRozansky.SplitPolynomial

/-!
# Models for the tests of the maps assigned to the steps of a movie

The circles with their marks, the saddles that split and join them with the entries of `η`, and
the kink: the diagrams and steps on which the tests compute maps, and the facts about them that do
not concern these maps.
-/

noncomputable section

namespace KhovanovRozansky.CobordismMapSanity

open CategoryTheory MatrixFactorization MvPolynomial
open scoped DirectSum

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

variable (n : ℕ)

/-- The choice `b` on the arc. -/
def arcGen (b : Fin 2) : oneMark.Index n := fun r => (position_eq r).symm ▸ b

/-- The mark of the circle. -/
def theMark : oneMark.MarkVar := .inr (.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩)

/-- `ι`. -/
def unitMap : emptyMarking.Chain n →ₗ[ℚ] oneMark.Chain n :=
  Finsupp.lsum ℚ fun _ => Finsupp.lsingle (arcGen n 1) ∘ₗ
    (MvPolynomial.aeval
      (fun _ : emptyMarking.MarkVar => (0 : MvPolynomial oneMark.MarkVar ℚ))).toLinearMap

/-- The parity of the choices before the arc `i`. -/
def before (e : Fin 4 → Fin 2) (i : Fin 4) : ZMod 2 :=
  ∑ j, if j < i then ((e j : ℕ) : ZMod 2) else 0

/-- The entry of `η` from the choices at the inner arcs `(3, 1)` before to those at the inner arcs
`(1, 3)` after, on the chains with `1` outside. -/
def innerEntry (r : MvPolynomial (Fin 4) ℚ) (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  let M := saddleMatrices n r
  match e 3, e 1, o 1, o 3 with
  | 0, 0, 1, 0 => M.1 0 0
  | 0, 0, 0, 1 => M.1 1 0
  | 1, 1, 1, 0 => M.1 0 1
  | 1, 1, 0, 1 => M.1 1 1
  | 1, 0, 0, 0 => M.2 0 0
  | 1, 0, 1, 1 => -M.2 1 0
  | 0, 1, 0, 0 => M.2 0 1
  | 0, 1, 1, 1 => -M.2 1 1
  | _, _, _, _ => 0

/-- The sign with which the odd map inside passes the odd generators outside. -/
def outerSign (e o : Fin 4 → Fin 2) : ℤ :=
  paritySign ((e 0 : ℕ) + (e 2 : ℕ) + (e 2 : ℕ) * ((e 1 : ℕ) + (o 1 : ℕ)) : ZMod 2)

/-- The signs agree. -/
theorem sign_identity : ∀ (e : Fin 4 → Fin 2) (o : Fin 2 × Fin 2) (b : Fin 2),
    ∀ i ∈ ([0, 2] : List (Fin 4)),
      paritySign (((e i : ℕ) + (b : ℕ)) * before e i : ZMod 2) *
          outerSign (Function.update e i b)
            ![Function.update e i b 0, o.1, Function.update e i b 2, o.2] =
        paritySign ((e i : ℕ) + (b : ℕ) : ZMod 2) *
          (outerSign e ![e 0, o.1, e 2, o.2] *
            paritySign (((e i : ℕ) + (b : ℕ)) * before ![e 0, o.1, e 2, o.2] i : ZMod 2)) := by
  decide +kernel

/-- An exchange outside does not touch the inside. -/
theorem update_outer : ∀ (e : Fin 4 → Fin 2) (o : Fin 2 × Fin 2) (b : Fin 2),
    ∀ i ∈ ([0, 2] : List (Fin 4)),
      ![Function.update e i b 0, o.1, Function.update e i b 2, o.2] =
          Function.update ![e 0, o.1, e 2, o.2] i b ∧
        (Function.update e i b) 3 = e 3 ∧ (Function.update e i b) 1 = e 1 ∧
          Function.update ![e 0, o.1, e 2, o.2] i b 1 = o.1 ∧
          Function.update ![e 0, o.1, e 2, o.2] i b 3 = o.2 ∧
          ![e 0, o.1, e 2, o.2] i = e i := by
  decide +kernel

/-- A kink with a crossing of negative sign. -/
abbrev kink : Σ P : Diagram.PD, P.Orientation :=
  ⟨@Diagram.PD.mk 1 (fun d => (0, ![1, 0, 3, 2] d.2)) (by decide) (by decide)
      (Diagram.PD.overOfOdd (fun _ => true)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 0 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩⟩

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

/-- For `n = 2` the two polynomials of the wide edge of the kink. -/
theorem wideEdgeU_kink {A : Type} [CommRing A] (a b : A) :
    wideEdgeU₁ 2 a b b a = 3 * (a + b) ^ 2 - 3 * (a * b) ∧
      wideEdgeU₂ 2 a b b a = -3 * (a + b) := by
  constructor
  · have h : powerSumPoly 2 (Polynomial.X : Polynomial A) (Polynomial.C (a * b)) =
        Polynomial.C (-3 * (a * b)) * Polynomial.X ^ 1 + Polynomial.C 1 * Polynomial.X ^ 3 := by
      simp [powerSumPoly, Polynomial.dickson_add_two, Polynomial.dickson_one,
        Polynomial.dickson_zero, map_ofNat]
      ring
    show ((powerSumPoly 2 (Polynomial.X : Polynomial A) (Polynomial.C (a * b))).sum fun i r =>
      r * ↑(Polynomial.powSubPowFactor (a + b) (b + a) i)) = _
    rw [h, Polynomial.sum_add_index _ _ _ (fun i => zero_mul _) (fun i p q => add_mul p q _),
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.sum_monomial_index, Polynomial.sum_monomial_index]
    · simp [Polynomial.powSubPowFactor]
      ring
    all_goals simp
  · have h : powerSumPoly 2 (Polynomial.C (b + a)) (Polynomial.X : Polynomial A) =
        Polynomial.C ((b + a) ^ 3) + Polynomial.C (-3 * (b + a)) * Polynomial.X ^ 1 := by
      simp [powerSumPoly, Polynomial.dickson_add_two, Polynomial.dickson_one,
        Polynomial.dickson_zero, map_ofNat]
      ring
    show ((powerSumPoly 2 (Polynomial.C (b + a)) (Polynomial.X : Polynomial A)).sum fun i r =>
      r * ↑(Polynomial.powSubPowFactor (a * b) (b * a) i)) = _
    rw [h, Polynomial.sum_add_index _ _ _ (fun i => zero_mul _) (fun i p q => add_mul p q _),
      Polynomial.sum_C_index (by simp), Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.sum_monomial_index]
    · simp [Polynomial.powSubPowFactor]
      ring
    · simp

/-- A partial bijection into a type without elements is empty. -/
theorem pequiv_eq_bot {A B : Type} [IsEmpty B] (P : A ≃. B) : P = ⊥ :=
  PEquiv.ext fun a => by rcases P a with _ | b <;> [rfl; exact isEmptyElim b]

/-- Some frames and some cobordism present the movie whose only step is `s`. -/
abbrev IsPresented {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y) : Prop :=
  ∃ (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link),
    ((Knot.Movie.nil X).snoc s).Represents F [] G E

local instance isEmpty_dart_circles (k : ℕ) : IsEmpty (circles k).1.Dart := ⟨fun d => d.1.elim0⟩

/-- Example. A flat disc presents every step of the birth of a circle on the empty diagram. -/
theorem isPresented_birth {s : Knot.MovieStep (circles 0) (circles 1)} (hs : s.kind = .birth) :
    IsPresented s := by
  obtain ⟨F, G, E, s', -, -, hk, -, -, h⟩ := Knot.exists_isBirthStep (circles 0).2 (circles 1).2
  obtain rfl := step_eq (X := circles 0) (Y := circles 1) s s' (hs.trans hk.symm) fun j => j.elim0
  exact ⟨F, G, E, h⟩

/-- Example. The disc upside down presents every step of the death of a circle. -/
theorem isPresented_death {s : Knot.MovieStep (circles 1) (circles 0)} (hs : s.kind = .death) :
    IsPresented s := by
  obtain ⟨F, G, E, s', -, -, hk, -, -, h⟩ := Knot.exists_isDeathStep (circles 1).2 (circles 0).2
  obtain rfl := step_eq (X := circles 1) (Y := circles 0) s s' (hs.trans hk.symm)
    fun _ j' => j'.elim0
  exact ⟨F, G, E, h⟩

/-- Example. The product presents every step of an isotopy of the empty diagram. -/
theorem isPresented_isotopy_empty {s : Knot.MovieStep (circles 0) (circles 0)}
    (hs : s.kind = .isotopy) : IsPresented s := by
  obtain ⟨F, -⟩ := Knot.exists_isBirthStep (circles 0).2 (circles 1).2
  obtain rfl := step_eq (X := circles 0) (Y := circles 0) s
    (Knot.MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False) hs fun j => j.elim0
  exact ⟨F, F, _, Knot.represents_isotopy_cylinder F⟩

/-- The saddle that splits the circle. -/
abbrev saddleStep : Knot.MovieStep (circles 1) (circles 2) :=
  (Knot.MoveKind.saddle, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False)

/-- Example. The saddle step is a step of a movie: the saddle of `Knot.exists_isRealizedBy_saddle`
presents it, none of the two ovals at its top being the ellipse at its bottom. -/
theorem isPresented_saddle : IsPresented saddleStep := by
  obtain ⟨F, G, E, s, hF, -, hFc, hGc, hk, hs, -, -, -, h⟩ :=
    Knot.exists_isRealizedBy_saddle (circles 1).2 (circles 2).2
  have hst : Knot.IsSaddleStep F G E s := by simpa [Knot.MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨e, h0, τ, γ, -, -, -, -, -, -, -, hloop, -⟩ := hst
  obtain rfl := step_eq (X := circles 1) (Y := circles 2) s saddleStep hk fun j j' =>
    iff_of_false (fun hj => by
      have hp : (!₂[(1 / 2 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F.link.carrier :=
        (hFc _).2 ⟨by simp, by norm_num⟩
      obtain ⟨i, θ, hθ⟩ : ∃ i θ,
          F.link i θ = (!₂[(1 / 2 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
        simpa [Knot.Link.carrier] using hp
      have hmem : F.diagram (F.loop j) θ ∈ Set.range (G.diagram (G.loop j')) :=
        ((hloop j j').1 hj) ▸ Set.mem_range_self θ
      obtain rfl : i = (F.loop j : Fin F.n) := Fin.ext (by omega)
      obtain ⟨θ', hθ'⟩ := hmem
      rw [F.isProjectionOf.1, G.isProjectionOf.1, hθ] at hθ'
      obtain ⟨h2, h0'⟩ := (hGc _).1 (Set.mem_iUnion.2 ⟨_, Set.mem_range_self θ'⟩)
      have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hθ'
      have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hθ'
      simp [Diagram.vertProj] at e0 e1
      rw [e0, e1, Knot.saddleProfile_of_ge _ (by norm_num),
        Knot.saddleBump_of_sq_le (by norm_num)] at h0'
      norm_num at h0') id
  exact ⟨F, G, E, h⟩

/-- The entries of `η` between two choices. -/
def saddleEntry (r : MvPolynomial (Fin 4) ℚ) (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  if o 0 = e 0 ∧ o 2 = e 2 then outerSign e o • innerEntry n r e o else 0

/-- The entries of the factor of the arc from the mark `i` to the mark `j`. -/
def arcEntry (i j : Fin 4) (h g : Fin 2) : MvPolynomial (Fin 4) ℚ :=
  !![0, X j - X i; arcPoly n (X j) (X i), 0] h g

/-- The factor of an arc has no entry from a choice to itself. -/
theorem arcEntry_diag (i j : Fin 4) (x : Fin 2) (u v : MvPolynomial (Fin 4) ℚ) :
    arcEntry n i j x 0 * (if 0 = x then u else 0) +
        arcEntry n i j x 1 * (if 1 = x then v else 0) = 0 ∧
      arcEntry n i j 0 x * (if x = 0 then u else 0) +
        arcEntry n i j 1 x * (if x = 1 then v else 0) = 0 := by
  fin_cases x <;> simp [arcEntry]

/-- A change of one of four choices. -/
theorem update_four (a b c d x : Fin 2) :
    Function.update ![a, b, c, d] 0 x = ![x, b, c, d] ∧
      Function.update ![a, b, c, d] 1 x = ![a, x, c, d] ∧
      Function.update ![a, b, c, d] 2 x = ![a, b, x, d] ∧
      Function.update ![a, b, c, d] 3 x = ![a, b, c, x] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- The parities before the four arcs. -/
theorem before_four (a b c d : Fin 2) :
    before ![a, b, c, d] 0 = 0 ∧ before ![a, b, c, d] 1 = ((a : ℕ) : ZMod 2) ∧
      before ![a, b, c, d] 2 = ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) ∧
      before ![a, b, c, d] 3 = ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) + ((c : ℕ) : ZMod 2) := by
  revert a b c d
  decide

/-- An entry of `η` in terms of the eight choices. -/
theorem saddleEntry_four (r : MvPolynomial (Fin 4) ℚ) (a b c d a' b' c' d' : Fin 2) :
    saddleEntry n r ![a, b, c, d] ![a', b', c', d'] = if a' = a ∧ c' = c then
      paritySign (((a : ℕ) : ZMod 2) + (c : ℕ) + (c : ℕ) * ((b : ℕ) + (b' : ℕ))) •
        innerEntry n r ![0, b, 0, d] ![0, b', 0, d'] else 0 :=
  rfl

set_option maxHeartbeats 8000000 in
/-- The entries anticommute with those of the factors of the arcs. -/
theorem saddle_entries_commute (r : MvPolynomial (Fin 4) ℚ) (a b c d a' b' c' d' : Fin 2) :
    (∑ i : Fin 4, paritySign (before ![a', b', c', d'] i) •
      ∑ h : Fin 2, arcEntry n i (![1, 0, 3, 2] i) (![a', b', c', d'] i) h *
        saddleEntry n r ![a, b, c, d] (Function.update ![a', b', c', d'] i h)) =
    -∑ i : Fin 4, paritySign (before ![a, b, c, d] i) •
      ∑ h : Fin 2, arcEntry n i (i + 1) h (![a, b, c, d] i) *
        saddleEntry n r (Function.update ![a, b, c, d] i h) ![a', b', c', d'] := by
  have hs := arcPoly_comm n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2)
  have two0 : (1 : ZMod 2) + 1 = 0 := rfl
  have hS : saddleMatrices n r = saddleShape (saddlePoly n) 1 r (X 0 : MvPolynomial (Fin 4) ℚ)
      (X 1) (X 2) (X 3) := rfl
  have hA := saddleShape_snd_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    r (X 0) (X 1) (X 2) (X 3)
  have hB := saddleShape_fst_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    r (X 0) (X 1) (X 2) (X 3)
  rw [← hS] at hA hB
  have k₀₀ := congrFun (congrFun hA 0) 0
  have k₀₁ := congrFun (congrFun hA 0) 1
  have k₁₀ := congrFun (congrFun hA 1) 0
  have k₁₁ := congrFun (congrFun hA 1) 1
  have l₀₀ := congrFun (congrFun hB 0) 0
  have l₀₁ := congrFun (congrFun hB 0) 1
  have l₁₀ := congrFun (congrFun hB 1) 0
  have l₁₁ := congrFun (congrFun hB 1) 1
  simp [resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    at k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, (update_four _ _ _ _ _).1, (update_four _ _ _ _ _).2.1,
    (update_four _ _ _ _ _).2.2.1, (update_four _ _ _ _ _).2.2.2, (before_four _ _ _ _).1,
    (before_four _ _ _ _).2.1, (before_four _ _ _ _).2.2.1, (before_four _ _ _ _).2.2.2,
    saddleEntry_four]
  by_cases ha : a' = a <;> by_cases hc : c' = c
  · subst ha hc
    have e0 : ![a', b', c', d'] 0 = a' := rfl
    have e2 : ![a', b', c', d'] 2 = c' := rfl
    have e0' : ![a', b, c', d] 0 = a' := rfl
    have e2' : ![a', b, c', d] 2 = c' := rfl
    simp only [true_and, and_true, if_true, e0, e2, e0', e2',
      (arcEntry_diag n _ _ _ _ _).1, (arcEntry_diag n _ _ _ _ _).2, smul_zero, zero_add, add_zero]
    fin_cases a' <;> fin_cases c' <;> fin_cases b <;> fin_cases d <;> fin_cases b' <;>
        fin_cases d' <;> simp [arcEntry, innerEntry, paritySign, two0] <;>
      first
        | ring1
        | linear_combination k₀₀ | linear_combination k₀₁ | linear_combination k₁₀
        | linear_combination k₁₁ | linear_combination l₀₀ | linear_combination l₀₁
        | linear_combination l₁₀ | linear_combination l₁₁
        | linear_combination -k₀₀ | linear_combination -k₀₁ | linear_combination -k₁₀
        | linear_combination -k₁₁ | linear_combination -l₀₀ | linear_combination -l₀₁
        | linear_combination -l₁₀ | linear_combination -l₁₁
  · subst ha
    generalize innerEntry n r ![0, b, 0, d] ![0, b', 0, d'] = I
    simp only [hc, and_false, if_false, mul_zero, smul_zero, add_zero, zero_add, true_and]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hc | skip
    all_goals fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp [arcEntry, paritySign, two0]
  · subst hc
    generalize innerEntry n r ![0, b, 0, d] ![0, b', 0, d'] = I
    simp only [ha, false_and, if_false, mul_zero, smul_zero, add_zero, zero_add, and_true]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases a <;> fin_cases a' <;> first | exact absurd rfl ha | skip
    all_goals fin_cases c' <;> fin_cases b <;> fin_cases b' <;> simp [arcEntry, paritySign, two0]
  · simp [ha, hc]

/-- The entries of `η` have the parity and degree of an odd map of internal degree `n - 1`. -/
theorem innerEntry_degree {r : MvPolynomial (Fin 4) ℚ} (hr : HasDegree r (2 * (n : ℤ) - 4))
    (e o : Fin 4 → Fin 2) (h : innerEntry n r e o ≠ 0) :
    (((o 1 : ℕ) : ZMod 2) + ((o 3 : ℕ) : ZMod 2) =
        ((e 1 : ℕ) : ZMod 2) + ((e 3 : ℕ) : ZMod 2) + 1) ∧
      ∃ d, (innerEntry n r e o).IsHomogeneous d ∧
        ((1 - (n : ℤ)) * ((o 1 : ℕ) + (o 3 : ℕ)) + 2 * (d : ℤ) =
          (1 - (n : ℤ)) * ((e 1 : ℕ) + (e 3 : ℕ)) + ((n : ℤ) - 1)) := by
  have two : (1 : ZMod 2) + 1 = 0 := rfl
  have hp := isHomogeneous_saddlePoly n
  have hX : ∀ i j : Fin 4, 0 < n → ((X i - X j) * r).IsHomogeneous (n - 1) := fun i j hn => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · rw [(isHomogeneous_parameter hr).1 h2, mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have := ((isHomogeneous_X ℚ i).sub (isHomogeneous_X ℚ j)).mul (isHomogeneous_parameter hr).2
      rwa [show 1 + (n - 2) = n - 1 by omega] at this
  have hone : (1 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 0 := isHomogeneous_one _ _
  revert h
  unfold innerEntry
  generalize e 3 = a, e 1 = b, o 1 = c, o 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    intro h <;> first | exact absurd rfl h | refine ⟨by simp [two], ?_⟩
  all_goals simp [saddleMatrices] at h ⊢
  all_goals first
    | exact hone
    | exact hone.neg
    | exact ⟨0, hone, by ring⟩
    | skip
  all_goals rcases Nat.eq_zero_or_pos n with rfl | hn
  all_goals try (refine absurd ?_ h; simp [saddlePoly, (isHomogeneous_parameter hr).1]; done)
  all_goals refine ⟨n - 1, ?_, by rw [Nat.cast_sub hn]; push_cast; ring⟩
  exacts [((hp _ _ _).neg.sub (hp _ _ _)).add (hX _ _ hn),
    ((hp _ _ _).add (hp _ _ _)).add (hX _ _ hn), (hX _ _ hn).neg.add ((hp _ _ _).add (hp _ _ _)),
    (hX _ _ hn).neg.add ((hp _ _ _).add (hp _ _ _))]

/-- The leading coefficient of the sum in `η`. -/
theorem coeff_splitPoly (hn : 0 < n) :
    (splitPoly n).coeff (Finsupp.single 0 (n - 1)) = ((n : ℚ) + 1) / 2 := by
  classical
  rw [splitPoly_eq, coeff_C_mul, coeff_sum, Finset.sum_eq_single 0]
  · simp [coeff_X_pow]
  · intro i _ hi
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro h
    have := h 1
    simp at this
    exact hi this
  · exact fun h => absurd (Finset.mem_range.2 hn) h

/-- The blocks of `χ₀` and `χ₁` commute with those of the two resolutions. -/
theorem chiBlocks_mul {ι : Type} (n : ℕ) (b : Bool) (i₁ i₂ i₃ i₄ : ι) :
    chiBlocks n b i₁ i₂ i₃ i₄ * resolutionBlocks n b i₁ i₂ i₃ i₄ =
      resolutionBlocks n (!b) i₁ i₂ i₃ i₄ * chiBlocks n b i₁ i₂ i₃ i₄ := by
  cases b <;>
    simp [chiBlocks, resolutionBlocks, Matrix.fromBlocks_multiply, chiZeroMatrices_snd_mul,
      chiZeroMatrices_fst_mul, chiOneMatrices_snd_mul, chiOneMatrices_fst_mul]

/-- The first Reidemeister move that makes a kink: the circle comes to lie along both strands of
the kink. -/
abbrev kinkStep : Knot.MovieStep (circles 1) kink :=
  (Knot.MoveKind.reidemeister, fun _ _ => False, fun _ _ => False,
    fun _ _ => True, fun _ _ => False)

/-- The same relations but those of the circle with the loop of the kink. -/
abbrev partialKinkStep : Knot.MovieStep (circles 1) kink :=
  (Knot.MoveKind.reidemeister, fun _ _ => False, fun _ _ => False,
    fun _ d => d.2 = 2 ∨ d.2 = 3, fun _ _ => False)

section KinkFrames

open Diagram.Witness

/-- The darts `0`, `2` of the kink sit at `5π/6` on the kinked circle, `1`, `3` at `π/6`. -/
def kinkDartPar (d : kink.1.Dart) : ℝ :=
  ![5 * Real.pi / 6, Real.pi / 6, 5 * Real.pi / 6, Real.pi / 6] d.2

theorem kinkDartPar_opp : ∀ d : kink.1.Dart, kinkDartPar (kink.1.opp d) = kinkDartPar d := by
  rintro ⟨c, i⟩
  rcases Diagram.zmod_four_cases' i with rfl | rfl | rfl | rfl <;> rfl

/-- The kink is the code of the round circle with a kink at its top. -/
theorem isMarking_kink :
    kink.1.IsMarking kink.2 (kinkDiagram true false true true) (fun _ => 0) kinkDartPar := by
  have p0 : ∀ c, kinkDartPar (c, 0) = 5 * Real.pi / 6 := fun c => rfl
  have p1 : ∀ c, kinkDartPar (c, 1) = Real.pi / 6 := fun c => rfl
  have hcr := crossings_kinkDiagram_true_false true true
  refine ⟨fun d => ⟨rfl, kinkDartPar_opp d⟩, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · rw [p0, p1]
    refine ⟨(kinkDiagram_five_pi_div_six ..).trans (kinkDiagram_pi_div_six ..).symm, ?_⟩
    rintro ⟨-, m, hm⟩
    have h3 : (3 * m : ℤ) = -1 ∨ (3 * m : ℤ) = 1 := by
      have hm' : (3 * m : ℝ) = -1 ∨ (3 * m : ℝ) = 1 := by
        have := Real.pi_pos
        rcases lt_or_gt_of_ne (show (m : ℝ) ≠ 0 by intro h; rw [h] at hm; nlinarith) with h | h
        · left; nlinarith
        · right; nlinarith
      rcases hm' with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    omega
  · rw [p1]
    exact iff_of_true rfl ((kinkDiagram_isOver_pi_div_six ..).2 rfl)
  · rw [p0, p1]
    refine iff_of_false (by fin_cases c; decide) ?_
    have h := planeDet_deriv_kinkDiagram_top false true true (0 : Fin 1)
    rw [deriv_kinkDiagram_pi_div_six, deriv_kinkDiagram_five_pi_div_six] at h ⊢
    simp only [planeDet_mk] at h ⊢
    nlinarith [sqrt_three_pos]
  · rw [hcr]
    refine ⟨fun c _ => ?_, fun c _ c' _ _ => Subsingleton.elim (α := Fin 1) c c', fun p hp => ?_⟩
    · exact kinkDiagram_five_pi_div_six ..
    · exact ⟨⟨0, by decide⟩, Set.mem_univ _, (kinkDiagram_five_pi_div_six ..).trans hp.symm⟩
  · rintro ⟨c, i⟩ hd
    rw [hcr]
    have hne : ∀ t, Real.sin t ≠ 1 / 2 →
        kinkDiagram true false true true 0 t ∉
          ({!₂[0, 1 / 2]} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro t ht he
      rw [kinkDiagram_apply, Set.mem_singleton_iff] at he
      exact ht (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) he)
    rcases Diagram.zmod_four_cases' i with rfl | rfl | rfl | rfl
    · refine ⟨4 * Real.pi / 3, by positivity, ⟨rfl, -1, ?_⟩, fun θ hθ => hne _ (ne_of_lt ?_)⟩
      · show Real.pi / 6 - (5 * Real.pi / 6 + 4 * Real.pi / 3) = ((-1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring
      · show Real.sin (5 * Real.pi / 6 + θ) < 1 / 2
        rw [show 5 * Real.pi / 6 + θ = (Real.pi / 3 + θ) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, ← Real.cos_pi_div_three]
        rcases le_or_gt (Real.pi / 3 + θ) Real.pi with h | h
        · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) h
            (by linarith [hθ.1])
        · rw [← Real.cos_two_pi_sub (Real.pi / 3 + θ)]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
            (by linarith [hθ.2])
    · exact absurd hd (by fin_cases c; decide)
    · exact absurd hd (by fin_cases c; decide)
    · refine ⟨2 * Real.pi / 3, by positivity, ⟨rfl, 0, ?_⟩, fun θ hθ => hne _ (ne_of_gt ?_)⟩
      · show 5 * Real.pi / 6 - (Real.pi / 6 + 2 * Real.pi / 3) = ((0 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring
      · show 1 / 2 < Real.sin (Real.pi / 6 + θ)
        rw [show Real.pi / 6 + θ = (θ - Real.pi / 3) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, ← Real.cos_abs (θ - Real.pi / 3), ← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  · symm
    have : IsEmpty {i : Fin 1 // ∀ t, kinkDiagram true false true true i t ∉
        (kinkDiagram true false true true).crossings} :=
      ⟨fun i => i.2 (Real.pi / 6)
        ((congrArg (kinkDiagram true false true true i.1 (Real.pi / 6) ∈ ·) hcr).mpr
          (kinkDiagram_pi_div_six ..))⟩
    exact Nat.card_of_isEmpty

/-- Example. The kink step is a step of a movie: it is what the family of knots
`Knot.kinkFamily` does to the round circle. -/
theorem isPresented_kinkStep : IsPresented kinkStep := by
  classical
  have e0 : Knot.kinkFamily 0 = Knot.kinkLink 0 := Knot.kinkFamily_of_le (by norm_num)
  have hp0 : (kinkDiagram false false true true).IsProjectionOf (Knot.kinkFamily 0) := by
    rw [e0]
    exact Knot.isProjectionOf_kinkLink false Knot.kinkMix_zero
  have hp1 : (kinkDiagram true false true true).IsProjectionOf (Knot.kinkFamily 1) := by
    rw [Knot.kinkFamily_of_ge (by norm_num)]
    exact Knot.isProjectionOf_kinkLink true Knot.kinkMix_one
  obtain ⟨comp₀, par₀, hm₀⟩ := Diagram.PD.PresentsSanity.presents_unlink_of_crossings_eq_empty
    (kinkDiagram false false true true) (crossings_kinkDiagram_false_false true true) (circles 1).2
  let F : Knot.Frame (circles 1) :=
    ⟨1, Knot.kinkFamily 0, kinkDiagram false false true true, hp0, comp₀, par₀, hm₀,
      (finCongr hm₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Knot.Frame kink :=
    ⟨1, Knot.kinkFamily 1, kinkDiagram true false true true, hp1, fun _ => 0, kinkDartPar,
      isMarking_kink, (finCongr isMarking_kink.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  have hs : kinkStep.IsRealizedBy F G Knot.kinkTrace := by
    show Knot.IsReidemeisterStep F G Knot.kinkTrace kinkStep
    refine ⟨Knot.kinkFamily, Equiv.refl _, kinkDiagram true false true true, kinkCentre, 197 / 100,
      1 / 2, ⟨Knot.contDiff_kinkFamily, rfl, fun i θ => rfl, fun t _ x => Iff.rfl⟩, hp1,
      by norm_num, by norm_num, fun t _ => Knot.exists_isProjectionOf_kinkFamily_iff t, ?_,
      Or.inl ⟨0, -kinkArc, kinkArc, Real.pi / 6, 5 * Real.pi / 6,
        Or.inl (Diagram.PlaneDiagram.addsKink_kinkDiagram true true)⟩,
      ⟨fun d => d.1.elim0, fun _ j' => j'.elim0,
        fun _ _ => iff_of_true trivial (Subsingleton.elim (α := Fin 1) _ _),
        fun d => d.1.elim0⟩⟩
    intro t ht i θ
    have h := Knot.kinkLink_disc (Knot.smoothStep_nonneg (1 / 3) (2 / 3) t)
      (Knot.smoothStep_le_one (1 / 3) (2 / 3) t) i θ
    show (Knot.kinkFamily 0 i θ ∉ Knot.vertCylinder _ →
        Knot.kinkFamily t i θ = Knot.kinkFamily 0 i θ) ∧
      (Knot.kinkFamily 0 i θ ∈ Knot.vertCylinder _ →
        Knot.kinkFamily t i θ ∈ Knot.vertCylinder _)
    rw [e0]
    exact h
  exact ⟨F, G, _, Knot.Movie.represents_single_of_isShownBy hs.isShownBy⟩

/-- Non-example. A step that forgets that the circle comes to lie along the loop of the kink is
no step of a movie: no frames of the two diagrams present it. -/
theorem not_isPresented_partialKinkStep : ¬ IsPresented partialKinkStep := by
  rintro ⟨F, G, E, h⟩
  obtain ⟨-, F', G', I, E', I', -, hr, -⟩ := (Knot.Movie.represents_single _ _ _ _ _).1 h
  have hr' : Knot.IsReidemeisterStep F' G' E' partialKinkStep := hr
  obtain ⟨Φ, e, D, c, r, t₀, -, -, -, -, -, -, -, -, -, hdart, -⟩ := hr'
  have hcr : F'.diagram.crossings = ∅ := by
    rw [← F'.isMarking.2.2.2.2.1.image_eq]
    exact Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty (α := Fin 0) _)
  have hn : F'.n = 1 := by
    have h1 := F'.isMarking.2.2.2.2.2.2
    rw [hcr] at h1
    simpa using h1.symm
  have : Subsingleton (Fin G'.n) := by
    have : Subsingleton (Fin F'.n) := by rw [hn]; infer_instance
    exact e.symm.subsingleton
  rcases (hdart (0 : Fin 1) ((⟨0, by decide⟩ : Fin 1), 0)).2 (Subsingleton.elim _ _) with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end KinkFrames

local instance isEmpty_crossing_circles (k : ℕ) : IsEmpty (circles k).1.Crossing :=
  ⟨fun c => c.elim0⟩

/-- The saddle that joins two circles. -/
abbrev mergeStep : Knot.MovieStep (circles 2) (circles 1) :=
  (Knot.MoveKind.saddle, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False)

/-- Example. The saddle that splits a circle, seen backwards, presents the one that joins two. -/
theorem isPresented_merge : IsPresented mergeStep := by
  obtain ⟨F, G, E, h⟩ := isPresented_saddle
  exact ⟨G, F, E.reverse, Knot.Movie.represents_single_of_isShownBy
    ((Knot.Movie.represents_single _ F [] G E).1 h).2.reverse⟩

/-- The four marks of the two circles as the marks of the circle. -/
def joinNumber : Fin 4 → Fin 4 := ![2, 1, 0, 3]

/-- The second end of each arc of the two circles, as a mark of the circle. -/
def joinNext : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- The matrices of `η` in the marks of the circle: `x₁, x₂, x₃, x₄` are the marks `1, 0, 3, 2`. -/
def mergeMatrices : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ) ×
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ) :=
  saddleShape (saddlePoly n) 1 0 (X 1) (X 0) (X 3) (X 2)

/-- They are those of `saddleMatrices` with the marks renamed. -/
theorem mergeMatrices_eq (i j : Fin 2) :
    rename ![1, 0, 3, 2] ((saddleMatrices n 0).1 i j) = (mergeMatrices n).1 i j ∧
      rename ![1, 0, 3, 2] ((saddleMatrices n 0).2 i j) = (mergeMatrices n).2 i j := by
  fin_cases i <;> fin_cases j <;>
    simp [saddleMatrices, mergeMatrices, saddleShape, saddlePoly, map_sum]

/-- The entry of `η` from the choices at the arcs `(0, 2)` inside before to those inside after. -/
def mergeInner (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  let M := mergeMatrices n
  match e 0, e 2, o 0, o 2 with
  | 0, 0, 1, 0 => M.1 0 0
  | 0, 0, 0, 1 => M.1 1 0
  | 1, 1, 1, 0 => -M.1 0 1
  | 1, 1, 0, 1 => -M.1 1 1
  | 1, 0, 0, 0 => M.2 0 0
  | 1, 0, 1, 1 => -M.2 1 0
  | 0, 1, 0, 0 => M.2 0 1
  | 0, 1, 1, 1 => -M.2 1 1
  | _, _, _, _ => 0

/-- The sign with which the odd map inside passes the odd generators outside. -/
def mergeSign (e o : Fin 4 → Fin 2) : ℤ :=
  paritySign ((e 1 : ℕ) * (1 + (e 0 : ℕ) + (o 0 : ℕ)) : ZMod 2)

/-- The entries of `η` tensored with the identity outside. -/
def mergeEntry (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  if o 1 = e 1 ∧ o 3 = e 3 then mergeSign e o • mergeInner n e o else 0

/-- The entries in terms of the eight choices. -/
theorem mergeEntry_four (a b c d a' b' c' d' : Fin 2) :
    mergeEntry n ![a, b, c, d] ![a', b', c', d'] = if b' = b ∧ d' = d then
      paritySign (((b : ℕ) : ZMod 2) * (1 + (a : ℕ) + (a' : ℕ))) •
        mergeInner n ![a, 0, c, 0] ![a', 0, c', 0] else 0 :=
  rfl

set_option maxHeartbeats 8000000 in
/-- The entries anticommute with those of the factors of the arcs. -/
theorem merge_entries_commute (a b c d a' b' c' d' : Fin 2) :
    (∑ i : Fin 4, paritySign (before ![a', b', c', d'] i) •
      ∑ h : Fin 2, arcEntry n i (i + 1) (![a', b', c', d'] i) h *
        mergeEntry n ![a, b, c, d] (Function.update ![a', b', c', d'] i h)) =
    -∑ i : Fin 4, paritySign (before ![a, b, c, d] i) •
      ∑ h : Fin 2, arcEntry n (joinNumber i) (joinNext i) h (![a, b, c, d] i) *
        mergeEntry n (Function.update ![a, b, c, d] i h) ![a', b', c', d'] := by
  have two0 : (1 : ZMod 2) + 1 = 0 := rfl
  have hs := arcPoly_comm n (X 0 : MvPolynomial (Fin 4) ℚ) (X 3)
  have hs' := arcPoly_comm n (X 1 : MvPolynomial (Fin 4) ℚ) (X 2)
  have hA := saddleShape_snd_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    (0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 0) (X 3) (X 2)
  have hB := saddleShape_fst_mul n (saddlePoly n) (C (1 / 2)) 1 two_mul_C_half (fun _ _ _ => rfl)
    (0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 0) (X 3) (X 2)
  rw [← mergeMatrices] at hA hB
  have k₀₀ := congrFun (congrFun hA 0) 0
  have k₀₁ := congrFun (congrFun hA 0) 1
  have k₁₀ := congrFun (congrFun hA 1) 0
  have k₁₁ := congrFun (congrFun hA 1) 1
  have l₀₀ := congrFun (congrFun hB 0) 0
  have l₀₁ := congrFun (congrFun hB 0) 1
  have l₁₀ := congrFun (congrFun hB 1) 0
  have l₁₁ := congrFun (congrFun hB 1) 1
  simp [resolutionZeroMatrices, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    at k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, (update_four _ _ _ _ _).1, (update_four _ _ _ _ _).2.1,
    (update_four _ _ _ _ _).2.2.1, (update_four _ _ _ _ _).2.2.2, (before_four _ _ _ _).1,
    (before_four _ _ _ _).2.1, (before_four _ _ _ _).2.2.1, (before_four _ _ _ _).2.2.2,
    mergeEntry_four]
  by_cases hb : b' = b <;> by_cases hd : d' = d
  · subst hb hd
    have e1 : ![a', b', c', d'] 1 = b' := rfl
    have e3 : ![a', b', c', d'] 3 = d' := rfl
    have e1' : ![a, b', c, d'] 1 = b' := rfl
    have e3' : ![a, b', c, d'] 3 = d' := rfl
    simp only [true_and, and_true, if_true, e1, e3, e1', e3', (arcEntry_diag n _ _ _ _ _).1,
      (arcEntry_diag n _ _ _ _ _).2, smul_zero, add_zero]
    fin_cases b' <;> fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
        simp [arcEntry, mergeInner, joinNumber, joinNext, paritySign, two0] <;>
      first
        | ring1
        | linear_combination k₀₀ | linear_combination k₀₁ | linear_combination k₁₀
        | linear_combination k₁₁ | linear_combination l₀₀ | linear_combination l₀₁
        | linear_combination l₁₀ | linear_combination l₁₁
        | linear_combination -k₀₀ | linear_combination -k₀₁ | linear_combination -k₁₀
        | linear_combination -k₁₁ | linear_combination -l₀₀ | linear_combination -l₀₁
        | linear_combination -l₁₀
  · subst hb
    simp only [hd, and_false, if_false, mul_zero, smul_zero, add_zero, zero_add, true_and]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases d <;> fin_cases d' <;> first | exact absurd rfl hd | skip
    all_goals fin_cases b' <;> fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
      simp [arcEntry, joinNumber, joinNext, mergeInner, paritySign, two0]
  · subst hd
    generalize mergeInner n ![a, 0, c, 0] ![a', 0, c', 0] = I
    simp only [hb, false_and, if_false, mul_zero, smul_zero, add_zero, zero_add, and_true]
    clear hA hB k₀₀ k₀₁ k₁₀ k₁₁ l₀₀ l₀₁ l₁₀ l₁₁
    fin_cases b <;> fin_cases b' <;> first | exact absurd rfl hb | skip
    all_goals fin_cases a <;> fin_cases a' <;>
      simp [arcEntry, joinNumber, joinNext, paritySign, two0]
  · simp [hb, hd]

/-- The signs of exchanges outside. -/
theorem merge_sign_identity : ∀ (e o : Fin 4 → Fin 2) (b : Fin 2), ∀ i ∈ ([1, 3] : List (Fin 4)),
    o 1 = e 1 → o 3 = e 3 →
      ((o 0 : ℕ) : ZMod 2) + ((o 2 : ℕ) : ZMod 2) =
          ((e 0 : ℕ) : ZMod 2) + ((e 2 : ℕ) : ZMod 2) + 1 →
      paritySign (((e i : ℕ) + (b : ℕ)) * before e i : ZMod 2) *
          mergeSign (Function.update e i b) (Function.update o i b) =
        paritySign ((e i : ℕ) + (b : ℕ) : ZMod 2) *
          (paritySign (((e i : ℕ) + (b : ℕ)) * before o i : ZMod 2) * mergeSign e o) := by
  decide +kernel

/-- An exchange outside does not touch the inside. -/
theorem mergeInner_update (e o : Fin 4 → Fin 2) (b : Fin 2) {i : Fin 4} (hi : i = 1 ∨ i = 3) :
    mergeInner n (Function.update e i b) (Function.update o i b) = mergeInner n e o := by
  rcases hi with rfl | rfl <;> simp [mergeInner, Function.update]

/-- The entries have the parity and degree of an odd map of internal degree `n - 1`. -/
theorem mergeInner_degree (e o : Fin 4 → Fin 2) (h : mergeInner n e o ≠ 0) :
    (((o 0 : ℕ) : ZMod 2) + ((o 2 : ℕ) : ZMod 2) =
        ((e 0 : ℕ) : ZMod 2) + ((e 2 : ℕ) : ZMod 2) + 1) ∧
      ∃ d, (mergeInner n e o).IsHomogeneous d ∧
        ((1 - (n : ℤ)) * ((o 0 : ℕ) + (o 2 : ℕ)) + 2 * (d : ℤ) =
          (1 - (n : ℤ)) * ((e 0 : ℕ) + (e 2 : ℕ)) + ((n : ℤ) - 1)) := by
  have two : (1 : ZMod 2) + 1 = 0 := rfl
  have hp := isHomogeneous_saddlePoly n
  have hone : (1 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 0 := isHomogeneous_one _ _
  revert h
  unfold mergeInner
  generalize e 0 = a, e 2 = b, o 0 = c, o 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    intro h <;> first | exact absurd rfl h | refine ⟨by simp [two], ?_⟩
  all_goals simp [mergeMatrices, saddleShape] at h ⊢
  all_goals first
    | exact ⟨0, hone.neg, by ring⟩
    | exact hone
    | exact hone.neg
    | skip
  all_goals rcases Nat.eq_zero_or_pos n with rfl | hn
  all_goals first
    | (refine absurd ?_ h; simp [saddlePoly]; done)
    | exact ⟨n - 1, (hp _ _ _).add (hp _ _ _), by rw [Nat.cast_sub hn]; push_cast; ring⟩
    | exact ⟨n - 1, (hp _ _ _).neg.sub (hp _ _ _), by rw [Nat.cast_sub hn]; push_cast; ring⟩

/-- A polynomial all of whose terms have degree zero is constant. -/
theorem eq_C_of_degree_eq_zero {σ : Type*} (p : MvPolynomial σ ℚ)
    (h : ∀ d ∈ p.support, d.degree = 0) : p = C (coeff 0 p) := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; rw [if_pos rfl]
  · rw [if_neg (Ne.symm hd)]
    by_contra hne
    exact hd ((Finsupp.degree_eq_zero_iff _).1 (h d (mem_support_iff.2 hne)))

end KhovanovRozansky.CobordismMapSanity

end
