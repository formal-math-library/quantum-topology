import Canon.Algebra.Vertex.Orbifold.DiscreteTorsion
import Canon.Algebra.Vertex.Orbifold.TwistedSector.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open groupCohomology commutatorElement

noncomputable section

namespace Orbifold

section General

variable {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B]

/-- `wordPhase` is additive in the cochain.
Catalogue: qt-def-discrete-torsion-2. -/
lemma wordPhase_add (c c' : G × G → A) (p : G) (w : List (G × Bool)) :
    wordPhase (c + c') p w = wordPhase c p w + wordPhase c' p w := by
  induction w generalizing p with
  | nil => simp [wordPhase]
  | cons y w ih =>
    obtain ⟨g, _ | _⟩ := y <;> simp only [wordPhase, ih, Pi.add_apply] <;> abel

/-- `wordPhase` commutes with a homomorphism of coefficient groups.
Catalogue: qt-def-discrete-torsion-2. -/
lemma wordPhase_comp (f : A →+ B) (c : G × G → A) (p : G) (w : List (G × Bool)) :
    wordPhase (fun q => f (c q)) p w = f (wordPhase c p w) := by
  induction w generalizing p with
  | nil => simp [wordPhase]
  | cons y w ih => obtain ⟨g, _ | _⟩ := y <;> simp [wordPhase, ih]

/-- The boundary formula: a coboundary `δx` evaluated on the chain of a word is
`x(p₀) - x(p_m) + Σ ε_j x(y_j)`.
Catalogue: qt-def-discrete-torsion-2. -/
lemma wordPhase_coboundary (x : G → A) (p : G) (w : List (G × Bool)) :
    wordPhase (fun q => x q.2 - x (q.1 * q.2) + x q.1) p w =
      x p - x (p * (w.map fun y => if y.2 then y.1 else y.1⁻¹).prod) +
        (w.map fun y => if y.2 then x y.1 else -x y.1).sum := by
  induction w generalizing p with
  | nil => simp [wordPhase]
  | cons y w ih =>
    obtain ⟨g, _ | _⟩ := y <;>
      simp only [wordPhase, ih, List.map_cons, List.prod_cons, List.sum_cons, Bool.false_eq_true,
        ↓reduceIte, mul_assoc, inv_mul_cancel, mul_one] <;> abel

/-- The relator word multiplies out to `∏ ⁅gᵢ, hᵢ⁆`.
Catalogue: qt-def-discrete-torsion-2. -/
lemma relatorWord_prod {n : ℕ} (t : Fin n → G × G) :
    ((relatorWord t).map fun y => if y.2 then y.1 else y.1⁻¹).prod =
      (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod := by
  have key : ∀ L : List (List (G × Bool)),
      (L.flatten.map fun y => if y.2 then y.1 else y.1⁻¹).prod =
        (L.map fun w => (w.map fun y => if y.2 then y.1 else y.1⁻¹).prod).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons w L ih =>
      simp only [List.flatten_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.prod_cons]
  rw [relatorWord, key, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [commutatorElement_def, mul_assoc]

omit [Group G] in
/-- Each letter of the relator occurs once with each sign.
Catalogue: qt-def-discrete-torsion-2. -/
lemma relatorWord_sum (x : G → A) {n : ℕ} (t : Fin n → G × G) :
    ((relatorWord t).map fun y => if y.2 then x y.1 else -x y.1).sum = 0 := by
  have key : ∀ L : List (List (G × Bool)),
      (L.flatten.map fun y => if y.2 then x y.1 else -x y.1).sum =
        (L.map fun w => (w.map fun y => if y.2 then x y.1 else -x y.1).sum).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons w L ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons]
  rw [relatorWord, key, List.map_ofFn, Fin.sum_ofFn]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.false_eq_true, ↓reduceIte]
  abel

/-- A coboundary pairs to zero with the fundamental class: the Hopf chain is a cycle.
Catalogue: qt-def-discrete-torsion-2. -/
lemma surfacePhase_eq_zero_of_mem_coboundaries₂ {n : ℕ} (c : G × G → A)
    (hc : c ∈ coboundaries₂ (Rep.trivial ℤ G A)) (t : monodromyData G n) :
    surfacePhase c t.1 = 0 := by
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hc
  have ht : (List.ofFn fun i => ⁅(t.1 i).1, (t.1 i).2⁆).prod = 1 := t.2
  change wordPhase (fun q => x q.2 - x (q.1 * q.2) + x q.1) 1 (relatorWord t.1) = 0
  rw [wordPhase_coboundary, relatorWord_prod, ht, relatorWord_sum]
  simp

/-- `W` may be computed from any cocycle of the class.
Catalogue: qt-def-discrete-torsion-2. -/
lemma discreteTorsionPhase_eq {n : ℕ} (c : cocycles₂ (Rep.trivial ℤ G A))
    (γ : FlatBundle G n) :
    discreteTorsionPhase (H2π _ c) γ = surfacePhase (A := A) c (Quotient.out γ).1 := by
  unfold discreteTorsionPhase
  generalize_proofs h
  have hx : ⇑h.choose - ⇑c ∈ coboundaries₂ (Rep.trivial ℤ G A) :=
    (H2π_eq_iff _ _).1 h.choose_spec
  have e : (⇑h.choose : G × G → A) = ⇑c + (⇑h.choose - ⇑c) := by abel
  rw [surfacePhase, e, wordPhase_add, ← surfacePhase, ← surfacePhase,
    surfacePhase_eq_zero_of_mem_coboundaries₂ _ hx (Quotient.out γ), add_zero]

/-- For `β = 0` the phase is trivial, `W(γ) = 0` in `A` (`= 1` in `U(1)`), for every
bundle `γ` over every closed surface.
Catalogue: qt-def-discrete-torsion-2. -/
theorem discreteTorsionPhase_zero {n : ℕ} (γ : FlatBundle G n) :
    discreteTorsionPhase (0 : H2 (Rep.trivial ℤ G A)) γ = 0 := by
  unfold discreteTorsionPhase
  generalize_proofs h
  exact surfacePhase_eq_zero_of_mem_coboundaries₂ _ ((H2π_eq_zero_iff _).1 h.choose_spec) _

/-- Degenerate case: the sphere (`n = 0`) carries no discrete torsion; `W = 0` for every class.
Catalogue: qt-def-discrete-torsion-2. -/
theorem discreteTorsionPhase_genus_zero (β : H2 (Rep.trivial ℤ G A)) (γ : FlatBundle G 0) :
    discreteTorsionPhase β γ = 0 := by
  simp [discreteTorsionPhase, surfacePhase, relatorWord, wordPhase]

/-- `β = 0` acts as the identity on every state.
Catalogue: qt-def-discrete-torsion-action-on-hilbert-space-states. -/
theorem discreteTorsionAction_zero {n : ℕ} :
    discreteTorsionAction (G := G) (n := n) 0 = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun γ => ?_
  simp [discreteTorsionPhase_zero]

end General

section Torus

/-- The test group `ℤ/3 × ℤ/3`, written multiplicatively.
Catalogue: qt-def-discrete-torsion-2. -/
abbrev G₃ : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- The 2-cochain `c(a, b) = a₁ b₂` on `ℤ/3 × ℤ/3` with values in `ℤ/3`.
Catalogue: qt-def-discrete-torsion-2. -/
def c₃ : G₃ × G₃ → ZMod 3 := fun q => (Multiplicative.toAdd q.1).1 * (Multiplicative.toAdd q.2).2

/-- `c₃` is a 2-cocycle for the trivial action.
Catalogue: qt-def-discrete-torsion-2. -/
lemma c₃_mem : c₃ ∈ cocycles₂ (Rep.trivial ℤ G₃ (ZMod 3)) := by
  rw [mem_cocycles₂_iff]
  intro g h j
  simp only [c₃, Representation.trivial_apply, toAdd_mul, Prod.fst_add, Prod.snd_add]
  ring

/-- Torus twist data `g = (1, 0)`, `h = (0, 1)`.
Catalogue: qt-def-discrete-torsion-2. -/
def t₃ : Fin 1 → G₃ × G₃ := fun _ => (Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1))

/-- `t₃` satisfies the torus relation `⁅g, h⁆ = 1`.
Catalogue: qt-def-discrete-torsion-2. -/
lemma t₃_mem : t₃ ∈ monodromyData G₃ 1 := by
  show (List.ofFn fun i => ⁅(t₃ i).1, (t₃ i).2⁆).prod = 1
  decide

/-- The `G₃`-bundle over the torus with holonomies `t₃`.
Catalogue: qt-def-discrete-torsion-2. -/
def γ₃ : FlatBundle G₃ 1 := Quotient.mk _ ⟨t₃, t₃_mem⟩

/-- `G₃` is abelian, so every representative of `γ₃` is `t₃`.
Catalogue: qt-def-discrete-torsion-2. -/
lemma out_γ₃ : (Quotient.out γ₃).1 = t₃ := by
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel (ConjAct G₃) (monodromyData G₃ 1)) ⟨t₃, t₃_mem⟩))
  show (Quotient.out (Quotient.mk _ ⟨t₃, t₃_mem⟩ : FlatBundle G₃ 1)).1 = t₃
  rw [← ha]
  funext i
  simp [t₃, ConjAct.smul_def]

/-- The torus value of `c₃` at `t₃`: `c(1, g) + c(g, h) - c(h, g) - c(1, h) = 1`.
Catalogue: qt-def-discrete-torsion-2. -/
lemma surfacePhase_c₃ : surfacePhase c₃ t₃ = 1 := by
  decide

/-- Test, concrete: on the torus, `W([c₃], (g, h)) = c₃(g, h) - c₃(h, g) = 1 ∈ ℤ/3` for
`g = (1, 0)`, `h = (0, 1)` in `ℤ/3 × ℤ/3`. This is the Vafa phase `t_c(g, h)`, with the
orientation fixed (the reversed orientation gives `-1 = 2`).
Catalogue: qt-def-discrete-torsion-2. -/
theorem discreteTorsionPhase_torus :
    discreteTorsionPhase (H2π (Rep.trivial ℤ G₃ (ZMod 3)) ⟨c₃, c₃_mem⟩) γ₃ = 1 := by
  rw [discreteTorsionPhase_eq, out_γ₃]
  exact surfacePhase_c₃

/-- The `U(1)`-valued cocycle `e^{2πi a₁ b₂ / 3}` on `ℤ/3 × ℤ/3`.
Catalogue: qt-def-discrete-torsion-action-on-hilbert-space-states. -/
def u₃ : G₃ × G₃ → Additive Circle :=
  fun q => (ZMod.toCircle : AddChar (ZMod 3) Circle).toAddMonoidHom (c₃ q)

/-- `u₃` is a 2-cocycle for the trivial action.
Catalogue: qt-def-discrete-torsion-action-on-hilbert-space-states. -/
lemma u₃_mem : u₃ ∈ cocycles₂ (Rep.trivial ℤ G₃ (Additive Circle)) := by
  rw [mem_cocycles₂_iff]
  intro g h j
  simp only [u₃, Representation.trivial_apply]
  rw [← map_add, ← map_add]
  congr 1
  simp only [c₃, toAdd_mul, Prod.fst_add, Prod.snd_add]
  ring

/-- Concrete action: the class of `u₃` multiplies every state at the torus bundle `γ₃` by
`e^{2πi/3}` (`ZMod.toCircle 1`), which is neither `1` nor its inverse `e^{-2πi/3}`.
Catalogue: qt-def-discrete-torsion-action-on-hilbert-space-states. -/
theorem discreteTorsionAction_torus (v : FlatBundle G₃ 1 → ℂ) :
    discreteTorsionAction (H2π (Rep.trivial ℤ G₃ (Additive Circle)) ⟨u₃, u₃_mem⟩) v γ₃ =
      v γ₃ * (ZMod.toCircle (1 : ZMod 3) : ℂ) := by
  rw [discreteTorsionAction_apply, discreteTorsionPhase_eq, out_γ₃]
  have h1 : surfacePhase (A := Additive Circle) u₃ t₃ =
      (ZMod.toCircle : AddChar (ZMod 3) Circle).toAddMonoidHom (surfacePhase c₃ t₃) :=
    wordPhase_comp _ c₃ 1 _
  show v γ₃ * ((Additive.toMul (surfacePhase (A := Additive Circle) u₃ t₃) : Circle) : ℂ) = _
  rw [h1, surfacePhase_c₃, AddChar.toAddMonoidHom_apply, toMul_ofMul]

end Torus

end Orbifold

namespace ComplementaryLemmas.DiscreteTorsion

open Orbifold

variable {G : Type} [Group G]

/-- The twist data `g`, `h` along the two circles of a torus. -/
def torusTwist (g h : G) (hgh : Commute g h) : monodromyData G 1 :=
  ⟨fun _ => (g, h), show (List.ofFn fun _ : Fin 1 => ⁅g, h⁆).prod = 1 by
    simpa using commutatorElement_eq_one_iff_commute.2 hgh⟩

/-- The bundle over the torus with the holonomies `g`, `h` along the two circles. -/
def torusBundle (g h : G) (hgh : Commute g h) : FlatBundle G 1 :=
  Quotient.mk _ (torusTwist g h hgh)

/-- On the torus with the holonomies `g`, `h` a 2-cocycle `c` has the phase `c(g, h) - c(h, g)`. -/
theorem discreteTorsionPhase_torusBundle {A : Type} [AddCommGroup A]
    (c : cocycles₂ (Rep.trivial ℤ G A)) (g h : G) (hgh : Commute g h) :
    discreteTorsionPhase (H2π (Rep.trivial ℤ G A) c) (torusBundle g h hgh) =
      (c : G × G → A) (g, h) - (c : G × G → A) (h, g) := by
  have hc : ∀ a b d : G, (c : G × G → A) (a * b, d) + (c : G × G → A) (a, b) =
      (c : G × G → A) (b, d) + (c : G × G → A) (a, b * d) := (mem_cocycles₂_iff _).1 c.2
  obtain ⟨x, hx⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.mk_out
    (s := MulAction.orbitRel (ConjAct G) (monodromyData G 1)) (torusTwist g h hgh)))
  have hout : (Quotient.out (torusBundle g h hgh)).1 = fun _ =>
      (ConjAct.ofConjAct x * g * (ConjAct.ofConjAct x)⁻¹,
        ConjAct.ofConjAct x * h * (ConjAct.ofConjAct x)⁻¹) := by
    change (Quotient.out (Quotient.mk _ (torusTwist g h hgh))).1 = _
    rw [← hx]
    funext i
    simp [torusTwist, ConjAct.smul_def]
  rw [discreteTorsionPhase_eq, hout]
  generalize ConjAct.ofConjAct x = y
  have hy : Commute (y * g * y⁻¹) (y * h * y⁻¹) := (Commute.conj_iff y).2 hgh
  have h1 : ∀ a : G, (c : G × G → A) (1, a) = (c : G × G → A) (1, 1) := fun a => by
    simpa using (hc 1 1 a).symm
  have key := div_swap_conj (M := Multiplicative A)
    (c := fun a b => Multiplicative.ofAdd ((c : G × G → A) (a, b))) hc hgh y
  refine Eq.trans ?_ key
  generalize y * g * y⁻¹ = a at hy
  generalize y * h * y⁻¹ = b at hy
  simp only [surfacePhase, relatorWord, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil, wordPhase, one_mul]
  rw [hy.eq, mul_inv_cancel_right, mul_inv_cancel, h1 a, h1 b]
  change _ = (c : G × G → A) (a, b) - (c : G × G → A) (b, a)
  abel

/-- A discrete torsion is the system of torus phases of a class in `H²(G, kˣ)`. -/
theorem exists_class_discreteTorsionPhase {k : Type} [Field k] (T : DiscreteTorsion G k) :
    ∃ β : H2 (Rep.trivial ℤ G (Additive kˣ)), ∀ (g h : G) (hgh : Commute g h),
      discreteTorsionPhase (A := Additive kˣ) β (torusBundle g h hgh) = .ofMul (T.t g h) := by
  obtain ⟨c, hc, ht⟩ := T.exists_isMulCocycle₂
  refine ⟨H2π _ ⟨fun p => .ofMul (c p), (mem_cocycles₂_iff _).2 hc⟩, fun g h hgh => ?_⟩
  rw [discreteTorsionPhase_torusBundle, ht g h hgh]
  rfl

/-- The torus phases of a class in `H²(G, kˣ)` are a discrete torsion. -/
theorem exists_t_eq_discreteTorsionPhase {k : Type} [Field k]
    (β : H2 (Rep.trivial ℤ G (Additive kˣ))) :
    ∃ T : DiscreteTorsion G k, ∀ (g h : G) (hgh : Commute g h),
      discreteTorsionPhase (A := Additive kˣ) β (torusBundle g h hgh) = .ofMul (T.t g h) := by
  induction β using H2_induction_on with | _ c
  refine ⟨ofCocycle (fun a b => ((c : G × G → Additive kˣ) (a, b)).toMul)
    ((mem_cocycles₂_iff _).1 c.2), fun g h hgh => ?_⟩
  rw [discreteTorsionPhase_torusBundle]
  exact (congrArg Additive.ofMul (if_pos hgh)).symm

end ComplementaryLemmas.DiscreteTorsion
