import Canon.Algebra.Vertex.Conformal.ModularFunctor
import Canon.Lemmas.ComplementaryLemmas.BundleInverse
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Constant
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Scaling
import Canon.Lemmas.ComplementaryLemmas.Plumbing.FourSpin
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Growth
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Weights
import Canon.Lemmas.ComplementaryLemmas.VerlindeLoop
import Canon.Lemmas.Links3.ModularData.CyclicThree
import Canon.Lemmas.Links3.ModularData.Ising
import Canon.Lemmas.Links3.ModularData.Semion
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Real

noncomputable section

namespace CFT.ModularFunctorSanity

open CFT CFT.Phi3Diagram ComplementaryLemmas.ConfigurationFamily Bundle TopologicalSpace
open scoped Manifold ContDiff

/-- The graph on one vertex is connected.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
theorem connected_fin_one (r : Fin 1 → Fin 1 → Prop) : (SimpleGraph.fromRel r).Connected :=
  ⟨fun u v => by obtain rfl := Subsingleton.elim u v; exact SimpleGraph.Reachable.refl _⟩

/-- The trinion, the φ³-diagram of type `(0, 3)`: one vertex, three legs.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
abbrev trinion : Phi3Diagram 0 3 where
  vertices := 1
  vertices_pos := Nat.one_pos
  vertices_add_two := rfl
  pair := id
  pair_pair _ := rfl
  leg := { toFun := fun k => ⟨(0, k), rfl⟩, invFun := fun h => h.1.2, left_inv := fun _ => rfl,
           right_inv := fun _ => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl) }
  connected := connected_fin_one _

/-- The tadpole, the φ³-diagram of type `(1, 1)`: one vertex, slots `∞` and `1` joined
by a propagator, the leg at `0`.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
abbrev tadpole : Phi3Diagram 1 1 where
  vertices := 1
  vertices_pos := Nat.one_pos
  vertices_add_two := rfl
  pair h := (h.1, ![1, 0, 2] h.2)
  pair_pair := by decide
  leg := { toFun := fun _ => ⟨(0, 2), by decide⟩, invFun := fun _ => 0,
           left_inv := fun _ => Subsingleton.elim _ _, right_inv := by decide }
  connected := connected_fin_one _

/-- Degenerate: there is no φ³-diagram of the unstable type `(0, 2)` (`2g - 2 + n = 0`).
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
theorem isEmpty_zero_two : IsEmpty (Phi3Diagram 0 2) :=
  ⟨fun Γ => by have := Γ.vertices_pos; have := Γ.vertices_add_two; omega⟩

/-- Degenerate: there is no φ³-diagram of the unstable type `(1, 0)` (the unpunctured torus,
whose blocks are the characters).
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
theorem isEmpty_one_zero : IsEmpty (Phi3Diagram 1 0) :=
  ⟨fun Γ => by have := Γ.vertices_pos; have := Γ.vertices_add_two; omega⟩

/-- Characterisation: a φ³-diagram of type `(g, n)` has `2(3g - 3 + n)` propagator ends.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
theorem card_propagatorEnds {g n : ℕ} (Γ : Phi3Diagram g n) :
    Fintype.card {h // ¬Γ.pair h = h} + 6 = 2 * (3 * g + n) := by
  have h1 := Fintype.card_subtype_compl (fun h => Γ.pair h = h)
  have h2 : Fintype.card {h // Γ.pair h = h} = n := by
    rw [← Fintype.card_congr Γ.leg, Fintype.card_fin]
  have h3 := Fintype.card_subtype_le (fun h => Γ.pair h = h)
  have h4 := Γ.vertices_add_two
  simp only [Fintype.card_prod, Fintype.card_fin] at h1 h3
  omega

/-- Non-instance: the trinion with externals `a, b, d` at `∞, 1, 0` has no label when
`N_abd = 0`.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
theorem isEmpty_labelling_trinion {ι : Type*} (N : ι → ι → ι → ℕ) (c : ι → ι) (a b d : ι)
    (h : N a b d = 0) : IsEmpty (trinion.Labelling N c ![a, b, d]) :=
  ⟨fun L => by
    have e0 : L.label (0, 0) = a := L.label_leg 0
    have e1 : L.label (0, 1) = b := L.label_leg 1
    have e2 : L.label (0, 2) = d := L.label_leg 2
    have x := L.coupling 0
    rw [e0, e1, e2, h] at x
    exact x.elim0⟩

/-- Characterisation: the tadpole with `c = not` and couplings only for `(a, !a, d)` has a label:
its propagator carries `false` into slot `∞` and `true` into slot `1`.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
theorem nonempty_labelling_tadpole :
    Nonempty (tadpole.Labelling (fun a b _ => if b = !a then 1 else 0) not fun _ => true) :=
  ⟨{ label := fun h => ![false, true, true] h.2
     label_pair := by decide
     label_leg := fun _ => rfl
     coupling := fun _ => ⟨0, Nat.one_pos⟩ }⟩

/-- The Ising fusion rules on the labels `0 = 1`, `1 = ψ`, `2 = σ` (all self-conjugate):
`N_abd = 1` for `(1, 1, 1)`, `(1, ψ, ψ)`, `(1, σ, σ)`, `(ψ, σ, σ)` in any order, else `0`.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
def isingFusion (a b d : Fin 3) : ℕ :=
  if (a, b, d) ∈ ({(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0),
    (1, 2, 2), (2, 1, 2), (2, 2, 1)} : Finset (Fin 3 × Fin 3 × Fin 3)) then 1 else 0

/-- Instance: the Ising label of the one-point torus block of the fermion `ψ` on the tadpole:
`σ` runs around the propagator (entering slots `∞` and `1`), `ψ` on the leg at `0`, and the vertex
carries the single coupling `N_{σσψ} = 1`.
Original citation: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory.
See more: Dijkgraaf thesis, §4.4, eqs. (4.37)-(4.38), fig. 6, p. 49 (Ising fusion rules: §4.5).
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
def isingLabelling_tadpole : tadpole.Labelling isingFusion id fun _ => 1 where
  label h := ![2, 2, 1] h.2
  label_pair := by decide
  label_leg _ := rfl
  coupling _ := ⟨0, show 0 < isingFusion 2 2 1 by decide⟩

/-- Non-instance: `|q| = 1` is not a plumbing modulus (no tube).
Catalogue: qt-con-plumbing-construction. -/
theorem const_one_not_mem_plumbingModulus : (fun _ => (1 : ℂ)) ∉ tadpole.PlumbingModulus := by
  intro h
  have := (h.1 (0, 0) (by decide)).2.2
  exact absurd this (by norm_num)

/-- Characterisation: on the tadpole a plumbing modulus is one `q` on its propagator (slots `∞`
and `1`), `0 < |q| < 1`, and `0` on its leg (slot `0`).
Catalogue: qt-con-plumbing-construction. -/
theorem mem_plumbingModulus_tadpole (q : Fin 1 × Fin 3 → ℂ) :
    q ∈ tadpole.PlumbingModulus ↔
      q (0, 1) = q (0, 0) ∧ q (0, 0) ≠ 0 ∧ ‖q (0, 0)‖ < 1 ∧ q (0, 2) = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h.1 (0, 0) (by decide)
    exact ⟨h1, h2, h3, h.2 (0, 2) (by decide)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · obtain ⟨v, s⟩ := h
      obtain rfl := Subsingleton.elim v 0
      fin_cases s
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1.symm, h1 ▸ h2, h1 ▸ h3⟩
      · exact (hh rfl).elim
    · obtain ⟨v, s⟩ := h
      obtain rfl := Subsingleton.elim v 0
      fin_cases s
      · exact absurd hh (by decide)
      · exact absurd hh (by decide)
      · exact h4

/-- Degenerate: on the trinion (no propagator) only the punctures `0, 1` (and `∞`) are removed.
Catalogue: qt-con-plumbing-construction. -/
theorem mem_plumbingPieces_trinion (q : Fin 1 × Fin 3 → ℂ) (z : ℂ) :
    ((0 : Fin 1), z) ∈ trinion.plumbingPieces q ↔ z ≠ 0 ∧ z ≠ 1 :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ hs => (hs rfl).elim⟩⟩

/-- Degenerate: on the trinion nothing is glued: the plumbed surface is `ℂ \ {0, 1}`.
Catalogue: qt-con-plumbing-construction. -/
theorem plumbedSurface_trinion_injective (q : Fin 1 × Fin 3 → ℂ)
    (p p' : trinion.plumbingPieces q)
    (h : (Quot.mk _ p : trinion.PlumbedSurface q) = Quot.mk _ p') : p = p' := by
  have key := Quot.eqvGen_exact h
  clear h
  induction key with
  | rel _ _ r => obtain ⟨_, _, _, hs, _⟩ := r; exact (hs rfl).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- On the tadpole with `q = 1/4`, the point `z = 6` (`3/z = 1/2`) is glued to `z' = 7/6`
(`3(z' - 1) = 1/2`), since `(1/2)(1/2) = q`.
Catalogue: qt-con-plumbing-construction. -/
theorem plumbedSurface_tadpole_glue :
    ∃ (hp : ((0 : Fin 1), (6 : ℂ)) ∈ tadpole.plumbingPieces fun _ => 1 / 4)
      (hp' : ((0 : Fin 1), (7 / 6 : ℂ)) ∈ tadpole.plumbingPieces fun _ => 1 / 4),
      (Quot.mk _ ⟨_, hp⟩ : tadpole.PlumbedSurface fun _ => 1 / 4) = Quot.mk _ ⟨_, hp'⟩ := by
  have hp : ((0 : Fin 1), (6 : ℂ)) ∈ tadpole.plumbingPieces fun _ => 1 / 4 := by
    refine ⟨by norm_num, by norm_num, fun s _ => ?_⟩
    fin_cases s <;> norm_num [slotCoord]
  have hp' : ((0 : Fin 1), (7 / 6 : ℂ)) ∈ tadpole.plumbingPieces fun _ => 1 / 4 := by
    refine ⟨by norm_num, by norm_num, fun s _ => ?_⟩
    fin_cases s <;> norm_num [slotCoord]
  exact ⟨hp, hp', Quot.sound ⟨0, 1, rfl, show ((0 : Fin 1), (1 : Fin 3)) ≠ (0, 0) by decide,
    by norm_num [slotCoord], by norm_num [slotCoord]⟩⟩

/-- Characterisation: the Dehn twists `t ↦ t + 2πi` along the cuts (every propagator, legs
untouched) send a choice of dual cycles to another.
Catalogue: qt-def-choice-of-dual-cycles-fixing-the-phase-of-a-holomorphic-bloc. -/
theorem dualCycles_twist {g n : ℕ} (Γ : Phi3Diagram g n) (q t : Fin Γ.vertices × Fin 3 → ℂ)
    (ht : t ∈ Γ.DualCycles q) :
    (fun h => if Γ.pair h = h then t h else t h + 2 * π * I) ∈ Γ.DualCycles q := by
  refine ⟨fun h hh => ?_, fun h hh => by simp only [if_pos hh]; exact ht.2 h hh⟩
  have hh' : Γ.pair (Γ.pair h) ≠ Γ.pair h := by rw [Γ.pair_pair]; exact fun e => hh e.symm
  simp only [if_neg hh, if_neg hh']
  exact ⟨by rw [(ht.1 h hh).1],
    by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, (ht.1 h hh).2]⟩

/-- Non-instance: a choice of dual cycles is `0` on the external legs, so no `t` changed on a
leg to `z ≠ 0` is one.
Catalogue: qt-def-choice-of-dual-cycles-fixing-the-phase-of-a-holomorphic-bloc. -/
theorem update_leg_not_mem_dualCycles {g n : ℕ} (Γ : Phi3Diagram g n)
    (q t : Fin Γ.vertices × Fin 3 → ℂ) (k : Fin n) (z : ℂ) (hz : z ≠ 0) :
    Function.update t (Γ.leg k).1 z ∉ Γ.DualCycles q := by
  intro h
  have := h.2 _ (Γ.leg k).2
  rw [Function.update_self] at this
  exact hz this

/-- Characterisation: two choices of dual cycles differ on a propagator by the same `2πik` at both
ends.
Catalogue: qt-def-choice-of-dual-cycles-fixing-the-phase-of-a-holomorphic-bloc. -/
theorem dualCycles_sub {g n : ℕ} (Γ : Phi3Diagram g n) (q t t' : Fin Γ.vertices × Fin 3 → ℂ)
    (ht : t ∈ Γ.DualCycles q) (ht' : t' ∈ Γ.DualCycles q) (h : Fin Γ.vertices × Fin 3)
    (hh : Γ.pair h ≠ h) : ∃ k : ℤ, t' h = t h + k * (2 * π * I) ∧
      t' (Γ.pair h) = t (Γ.pair h) + k * (2 * π * I) := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((ht'.1 h hh).2.trans (ht.1 h hh).2.symm)
  exact ⟨k, hk, by rw [(ht.1 h hh).1, (ht'.1 h hh).1, hk]⟩

open Classical in
/-- `q^{L₀}` acts by `q^μ = e^{tμ}` on weight `μ`.
Catalogue: qt-con-plumbing-construction. -/
theorem plumbingInsertion_of {M : Type*} [AddCommGroup M] [Module ℂ M] (L₀ : Module.End ℂ M)
    (t μ : ℂ) (v : Module.End.eigenspace L₀ μ) :
    plumbingInsertion L₀ t (DirectSum.lof ℂ ℂ _ μ v) = DirectSum.lof ℂ ℂ _ μ (exp (t * μ) • v) :=
  DFinsupp.mapRange_single (hf := fun _ => map_zero _)

open Classical in
/-- Characterisation: the Dehn twist `t ↦ t + 2πi` multiplies `q^{L₀}` on weight `μ` by
`e^{2πiμ}` (the phase the dual cycle fixes).
Catalogue: qt-con-plumbing-construction. -/
theorem plumbingInsertion_twist {M : Type*} [AddCommGroup M] [Module ℂ M] (L₀ : Module.End ℂ M)
    (t μ : ℂ) (v : Module.End.eigenspace L₀ μ) :
    plumbingInsertion L₀ (t + 2 * π * I) (DirectSum.lof ℂ ℂ _ μ v) =
      exp (2 * π * I * μ) • plumbingInsertion L₀ t (DirectSum.lof ℂ ℂ _ μ v) := by
  have key : ∀ s : ℂ, plumbingInsertion L₀ s (DirectSum.lof ℂ ℂ _ μ v) =
      DirectSum.lof ℂ ℂ _ μ (exp (s * μ) • v) := fun _ =>
    DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  rw [key, key, ← map_smul, smul_smul, ← Complex.exp_add, add_mul, add_comm (2 * π * I * μ)]

/-- Characterisation: an isomorphism of pointed surfaces carries each mark to the same-index mark.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem iso_mark {g n : ℕ} {S T : PointedRiemannSurface g n} (e : S.Iso T) :
    e.1.toEquiv ∘ S.mark = T.mark :=
  funext e.2

/-- Characterisation: transport along `e` then along an inverse of `e` is the identity.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem transport_transport {g n : ℕ} (B : FriedanShenkerBundle g n)
    {S T : PointedRiemannSurface g n} (e : S.Iso T) (f : T.Iso S)
    (hef : e.1.toEquiv.trans f.1.toEquiv = Equiv.refl _) (v : B.Fibre S) :
    B.transport f (B.transport e v) = v := by
  let i : S.Iso S := ⟨⟨Equiv.refl _, mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl⟩
  have := B.transport_trans e f i hef.symm
  rw [B.transport_refl S i rfl] at this
  exact (LinearEquiv.congr_fun this v).symm

/-- Characterisation: every fibre has the dimension `rank`, as every pointed surface is a member of
a family.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem nonempty_fibre_equiv {g n : ℕ} (B : FriedanShenkerBundle g n)
    (S : PointedRiemannSurface g n) : Nonempty (B.Fibre S ≃ₗ[ℂ] (Fin B.rank → ℂ)) :=
  let f : ConfigurationFamily g n 0 := constantFamily S ⊤
  let b : f.base := ⟨0, trivial⟩
  ⟨(B.transport ⟨constantIso S ⊤ b, constantIso_mark S ⊤ b⟩).trans
    ((trivializationAt (Fin B.rank → ℂ) (fun b => B.Fibre (fibre f b)) b).continuousLinearEquivAt ℂ
      b (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv⟩

/-- Characterisation: all fibres have one dimension, even over non-isomorphic surfaces.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem finrank_fibre_eq {g n : ℕ} (B : FriedanShenkerBundle g n)
    (S T : PointedRiemannSurface g n) :
    Module.finrank ℂ (B.Fibre S) = Module.finrank ℂ (B.Fibre T) := by
  obtain ⟨eS⟩ := nonempty_fibre_equiv B S
  obtain ⟨eT⟩ := nonempty_fibre_equiv B T
  rw [eS.finrank_eq, eT.finrank_eq]

/-- Degenerate: a bundle of rank `0` has only the zero vector in every fibre.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem subsingleton_fibre_of_rank_eq_zero {g n : ℕ} (B : FriedanShenkerBundle g n)
    (h : B.rank = 0) (S : PointedRiemannSurface g n) : Subsingleton (B.Fibre S) := by
  obtain ⟨e⟩ := nonempty_fibre_equiv B S
  have : IsEmpty (Fin B.rank) := by rw [h]; infer_instance
  exact e.toEquiv.subsingleton

/-- Characterisation: transport along an isomorphism depends only on its underlying map.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem transport_eq_of_toEquiv_eq {g n : ℕ} (B : FriedanShenkerBundle g n)
    {S T : PointedRiemannSurface g n} (e e' : S.Iso T) (h : e.1.toEquiv = e'.1.toEquiv) :
    B.transport e = B.transport e' := by
  let i : T.Iso T := ⟨⟨Equiv.refl _, mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl⟩
  have := B.transport_trans e i e' (h.symm.trans (Equiv.trans_refl _).symm)
  rw [B.transport_refl T i rfl, LinearEquiv.trans_refl] at this
  exact this.symm

/-- Non-instance: spaces of different dimensions over two pointed surfaces are not the fibres of
one bundle.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem not_exists_fibres_of_finrank_ne {g n : ℕ} (F : PointedRiemannSurface g n → Type)
    [∀ S, AddCommGroup (F S)] [∀ S, Module ℂ (F S)] (S T : PointedRiemannSurface g n)
    (h : Module.finrank ℂ (F S) ≠ Module.finrank ℂ (F T)) :
    ¬∃ B : FriedanShenkerBundle g n, ∀ U, Nonempty (B.Fibre U ≃ₗ[ℂ] F U) := by
  rintro ⟨B, hB⟩
  obtain ⟨eS⟩ := hB S
  obtain ⟨eT⟩ := hB T
  exact h (by rw [← eS.finrank_eq, ← eT.finrank_eq, finrank_fibre_eq B S T])

/-- Characterisation: automorphisms of a pointed surface that depend holomorphically on parameters
act holomorphically on the fibre.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem mdifferentiable_transport_apply {g n k : ℕ} (B : FriedanShenkerBundle g n)
    {S : PointedRiemannSurface g n} {U : Opens (Fin k → ℂ)} {a : U → S.Iso S}
    (ha : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ, Fin k → ℂ)) 𝓘(ℂ)
      fun x : S.surface.carrier × U => (a x.2).1.toEquiv x.1)
    (v : B.Fibre S) (l : B.Fibre S →ₗ[ℂ] ℂ) :
    MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) fun b => l (B.transport (a b) v) := by
  let f := constantFamily S U
  let f' : ConfigurationFamily g n 0 := constantFamily S ⊤
  let c : f'.base := ⟨0, trivial⟩
  let i : S.Iso S := ⟨⟨Equiv.refl _, mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl⟩
  let κ : S.Iso (fibre f' c) := ⟨constantIso S ⊤ c, constantIso_mark S ⊤ c⟩
  let κ' (b : f.base) : S.Iso (fibre f b) := ⟨constantIso S U b, constantIso_mark S U b⟩
  let m (e : S.Iso S) (b : f.base) : (fibre f b).Iso (fibre f' c) :=
    ⟨constantMap U ⊤ e.1 b c, fun j => constantMap_mark U ⊤ (e.2 j) b c⟩
  have hm (e : S.Iso S) (b : f.base) (w : B.Fibre S) :
      B.transport (m e b) (B.transport (κ' b) w) = B.transport κ (B.transport e w) := by
    let x : S.Iso (fibre f' c) := ⟨⟨e.1.toEquiv.trans κ.1.toEquiv,
      κ.1.mdifferentiable_toFun.comp e.1.mdifferentiable_toFun,
      e.1.mdifferentiable_invFun.comp κ.1.mdifferentiable_invFun⟩,
      fun j => (congrArg κ.1.toEquiv (e.2 j)).trans (κ.2 j)⟩
    have h1 := B.transport_trans (κ' b) (m e b) x rfl
    have h2 := B.transport_trans e κ x rfl
    exact (LinearEquiv.congr_fun h1 w).symm.trans (LinearEquiv.congr_fun h2 w)
  have hi (w : B.Fibre S) : B.transport i w = w := by
    rw [B.transport_refl S i rfl]
    rfl
  have h (e : U → S.Iso S) (he : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ, Fin k → ℂ)) 𝓘(ℂ)
      fun x : S.surface.carrier × U => (e x.2).1.toEquiv x.1) :=
    B.mdifferentiable_transport (f := f) (f' := f') (fun _ => c) (fun b => m (e b) b)
      mdifferentiable_const (mdifferentiable_constantMap U ⊤ (a := fun b => (e b).1) he c)
  have key := ComplementaryLemmas.BundleInverse.mdifferentiable_comp_symm (b' := c)
    (E := fun b : f.base => B.Fibre (fibre f b)) (E' := fun b : f'.base => B.Fibre (fibre f' b))
    (T₀ := fun b => B.transport (m i b)) (T := fun b => B.transport (m (a b) b))
    (h (fun _ => i) mdifferentiable_fst) (h a ha) (l ∘ₗ (B.transport κ).symm.toLinearMap)
    (B.transport κ v)
  have h2 (b : f.base) : (l ∘ₗ (B.transport κ).symm.toLinearMap)
      (B.transport (m (a b) b) ((B.transport (m i b)).symm (B.transport κ v))) =
        l (B.transport (a b) v) := by
    have h3 : (B.transport (m i b)).symm (B.transport κ v) = B.transport (κ' b) v :=
      (LinearEquiv.symm_apply_eq _).2 ((hm i b v).trans (congrArg _ (hi v))).symm
    refine (congrArg _ ((congrArg _ h3).trans (hm (a b) b v))).trans (congrArg l ?_)
    exact (B.transport κ).symm_apply_apply _
  exact (funext h2 : _ = fun b => l (B.transport (a b) v)) ▸ key

/-- A holomorphic map of the bases gives a holomorphic map of the trivial bundles. -/
theorem mdifferentiable_trivial {E E' H H' F B B' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℂ E H}
    {I' : ModelWithCorners ℂ E' H'} [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace B']
    [ChartedSpace H' B'] {u : B → B'} (hu : MDifferentiable I I' u) :
    MDifferentiable (I.prod 𝓘(ℂ, F)) (I'.prod 𝓘(ℂ, F))
      fun v : TotalSpace F (Bundle.Trivial B F) =>
        (⟨u v.proj, v.snd⟩ : TotalSpace F (Bundle.Trivial B' F)) := by
  intro v
  have h := (mdifferentiableAt_totalSpace (IB := I) (IM := I.prod 𝓘(ℂ, F)) (F := F)
    (E := Bundle.Trivial B F) id (x₀ := v)).1 mdifferentiableAt_id
  exact (mdifferentiableAt_totalSpace _ _).2 ⟨(hu _).comp v h.1, h.2⟩

/-- Instance: the trivial bundle of rank `r`, with `V_Σ = ℂ^r` and identity transports.
Catalogue: qt-def-friedan-shenker-bundle. -/
def trivialFriedanShenkerBundle (g n r : ℕ) : FriedanShenkerBundle g n where
  rank := r
  Fibre _ := Fin r → ℂ
  transport _ := LinearEquiv.refl ℂ _
  transport_refl _ _ _ := rfl
  transport_trans _ _ _ _ := rfl
  totalSpace f := Bundle.Trivial.topologicalSpace f.base (Fin r → ℂ)
  fiberBundle f := Bundle.Trivial.fiberBundle f.base (Fin r → ℂ)
  vectorBundle f := Bundle.Trivial.vectorBundle ℂ f.base (Fin r → ℂ)
  contMDiffVectorBundle _ := Bundle.Trivial.contMDiffVectorBundle (Fin r → ℂ)
  mdifferentiable_transport _ _ hu _ := mdifferentiable_trivial hu

/-- Model: the cotangent lines at the `i`-th marked point.
Catalogue: qt-def-friedan-shenker-bundle. -/
def cotangentFriedanShenkerBundle (g : ℕ) {n : ℕ} (i : Fin n) : FriedanShenkerBundle g n where
  rank := 1
  Fibre S := cotangentLine S i
  transport e := cotangentTransport e.1 i
  transport_refl _ e he := cotangentTransport_refl e.1 i he
  transport_trans e f ef h := cotangentTransport_trans e.1 f.1 ef.1 (e.2 i) h
  totalSpace f := (cotangentFrames f i).prebundle.totalSpaceTopology
  fiberBundle f := (cotangentFrames f i).prebundle.toFiberBundle
  vectorBundle f := (cotangentFrames f i).prebundle.toVectorBundle
  contMDiffVectorBundle f :=
    have := (cotangentFrames f i).isContMDiff
    (cotangentFrames f i).prebundle.contMDiffVectorBundle 𝓘(ℂ, _)
  mdifferentiable_transport _ e hu he :=
    mdifferentiable_cotangentTransport _ (fun b => (e b).1) (fun b => (e b).2 _) hu he

/-- Characterisation: the scaling by `b` of the sphere with the marked point `0` acts on the
cotangent line by `b⁻¹`, so this bundle is not trivial.
Catalogue: qt-def-friedan-shenker-bundle. -/
theorem transport_scaling (b : factors) (l : cotangentLine markedSphere 0) :
    (cotangentFriedanShenkerBundle 0 0).transport ⟨scaling b, scaling_mark b⟩ l = (b.1 0)⁻¹ • l :=
  cotangentTransport_scaling b 0 l

/-- Degenerate: at the unstable type `(0, 2)` (no φ³-diagram) duality holds vacuously.
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
theorem satisfiesDuality_zero_two {ι : Type*} (N : ι → ι → ι → ℕ) (c : ι → ι) (h h' : ι → ℂ)
    (ext : Fin 2 → ι) {k : ℕ} (f : ConfigurationFamily 0 2 k) (A : f.base → ℂ)
    (V : Submodule ℂ (f.base → ℂ)) : SatisfiesDuality N c h h' ext f A V :=
  fun Γ => (isEmpty_zero_two.false Γ).elim

/-- No surface at all is plumbed over the empty region. -/
theorem isPlumbedOver_empty {g n k : ℕ} (Γ : Phi3Diagram g n) (f : ConfigurationFamily g n k) :
    Γ.IsPlumbedOver f ∅ 0 :=
  ⟨isOpen_empty, isPreconnected_empty, continuousOn_empty _, fun _ hb => hb.elim⟩

/-- Non-instance: a nonzero amplitude on the sphere with three punctures admits no duality with
no blocks (`V = 0`).
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
theorem not_satisfiesDuality_bot {ι : Type*} (N : ι → ι → ι → ℕ) (c : ι → ι) (h h' : ι → ℂ)
    (ext : Fin 3 → ι) {k : ℕ} (f : ConfigurationFamily 0 3 k) (A : f.base → ℂ) (x : f.base)
    (hA : A x ≠ 0) : ¬SatisfiesDuality N c h h' ext f A ⊥ := by
  intro hd
  obtain ⟨J, _, _, F, F', _, _, hsum, _, hspan, _⟩ := (hd trinion).2 _ _ (isPlumbedOver_empty _ f)
  apply hA
  rw [hsum x]
  refine Finset.sum_eq_zero fun I _ => ?_
  have hI : F I ∈ (⊥ : Submodule ℂ (f.base → ℂ)) := hspan ▸ Submodule.subset_span ⟨I, rfl⟩
  rw [Submodule.mem_bot] at hI
  rw [hI, Pi.zero_apply, zero_mul]

/-- Characterisation: under duality every φ³-diagram of type `(g, n)` has exactly `dim V` labels.
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
theorem card_labelling_eq_finrank {ι : Type*} (N : ι → ι → ι → ℕ) (c : ι → ι) (h h' : ι → ℂ)
    {g n k : ℕ} (ext : Fin n → ι) (f : ConfigurationFamily g n k) (A : f.base → ℂ)
    (V : Submodule ℂ (f.base → ℂ)) (hd : SatisfiesDuality N c h h' ext f A V)
    (Γ : Phi3Diagram g n) :
    Nat.card (Γ.Labelling N c ext) = Module.finrank ℂ V := by
  obtain ⟨J, _, e, F, F', _, _, _, hli, hspan, _⟩ := (hd Γ).2 _ _ (isPlumbedOver_empty _ f)
  subst hspan
  rw [finrank_span_eq_card hli, ← Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Model: the four-spin function of the critical Ising model,
`(|1 + √(1 - x)| + |1 - √(1 - x)|) / (2 |x (1 - x)|^(1/4))` at the points `0`, `x`, `1`, `∞`,
satisfies duality, with the fusion rules and the conformal weights `0`, `1/16`, `1/2` of the sectors
`1`, `σ`, `ψ`.
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
theorem satisfiesDuality_fourSpin : SatisfiesDuality ComplementaryLemmas.FourPointDiagram.couplings id
    ![0, 1 / 16, 1 / 2] ![0, 1 / 16, 1 / 2] (fun _ => 1) ComplementaryLemmas.Plumbing.fourPoints
    (fun b => ComplementaryLemmas.Plumbing.fourSpin (b.1 0)) ComplementaryLemmas.Plumbing.spinSpace :=
  ComplementaryLemmas.Plumbing.satisfiesDuality_fourSpin

/-- Agreement: the couplings of the four-spin function are the fusion rules of the Ising theory.
Catalogue: qt-con-labeling-of-holomorphic-blocks-by-phi-3-diagrams. -/
theorem couplings_eq_fusionRule (a b d : Fin 3) :
    (ComplementaryLemmas.FourPointDiagram.couplings a b d : ℚ) =
      Published3.ModularData.Ising.rule.N a b d :=
  ComplementaryLemmas.FourPointDiagram.couplings_eq a b d

/-- Characterisation: the four-spin function determines the conformal weights. If it satisfies
duality for the weights `h` and `h'`, then `h_ψ - h_1` and `h'_ψ - h'_1` are `1/2` up to integers.
Catches a duality in which the blocks may have any exponents.
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
theorem exists_weight_sub_eq {h h' : Fin 3 → ℂ}
    {V : Submodule ℂ (ComplementaryLemmas.Plumbing.fourPoints.base → ℂ)}
    (H : SatisfiesDuality ComplementaryLemmas.FourPointDiagram.couplings id h h' (fun _ => 1)
      ComplementaryLemmas.Plumbing.fourPoints (fun b => ComplementaryLemmas.Plumbing.fourSpin (b.1 0)) V) :
    (∃ n : ℤ, h 2 - h 0 = 1 / 2 + n) ∧ ∃ n : ℤ, h' 2 - h' 0 = 1 / 2 + n :=
  ComplementaryLemmas.Plumbing.exists_weight_sub_eq H

/-- Non-instance: on the family of the four points `0`, `x`, `1`, `∞` the amplitude `|e^x|²`, though
the absolute square of a holomorphic function, violates duality for every choice of sectors,
couplings, weights and blocks: at `x = ∞` blocks grow at most as a power of `x`. Catches a duality
that does not tie the blocks to the degeneration of their diagram.
Catalogue: qt-def-duality-crossing-symmetry-of-conformal-blocks. -/
theorem not_satisfiesDuality_exp {ι : Type} (N : ι → ι → ι → ℕ) (c : ι → ι) (h h' : ι → ℂ)
    (ext : Fin 4 → ι) (V : Submodule ℂ (ComplementaryLemmas.Plumbing.fourPoints.base → ℂ)) :
    ¬ SatisfiesDuality N c h h' ext ComplementaryLemmas.Plumbing.fourPoints
      (fun b => ‖Complex.exp (b.1 0)‖ ^ 2) V :=
  ComplementaryLemmas.Plumbing.not_satisfiesDuality_norm_exp N c h h' ext V

section LoopOperators

open ComplementaryLemmas.VerlindeLoop Matrix

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A matrix as an operator on the torus blocks. -/
lemma toLinAlgEquiv_single (X : Matrix L L ℂ) (j : L) :
    toLinAlgEquiv Finsupp.basisSingleOne X (Finsupp.single j 1) =
      ∑ k, X k j • Finsupp.single k 1 := by
  have h := toLinAlgEquiv_self (Finsupp.basisSingleOne (R := ℂ)) X j
  simpa only [Finsupp.coe_basisSingleOne] using h

/-- A diagonal matrix multiplies each torus block by a scalar. -/
lemma toLinAlgEquiv_diagonal_single (d : L → ℂ) (j : L) :
    toLinAlgEquiv Finsupp.basisSingleOne (diagonal d) (Finsupp.single j 1) =
      d j • Finsupp.single j 1 := by
  rw [toLinAlgEquiv_single, Finset.sum_eq_single j]
  · rw [diagonal_apply_eq]
  · intro k _ hk
    rw [diagonal_apply_ne _ hk, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

variable {Λ : LabelSet L} (M : ModularSymbol Λ)

/-- The `S`-matrix is invertible. -/
lemma isUnit_det_S : IsUnit M.S.det :=
  (isUnit_iff_isUnit_det _).1 ⟨sUnit M, rfl⟩

/-- The `T`-matrix is invertible. -/
lemma isUnit_det_T : IsUnit M.T.det :=
  (isUnit_iff_isUnit_det _).1 ⟨tUnit M, (T_eq M).symm⟩

/-- Model: all modular data have Verlinde loop operators.
Catalogue: qt-con-verlinde-loop-operator. -/
def loopOperators : VerlindeLoopOperators L Λ.unit Λ.dual where
  labels := Λ
  unit_labels := rfl
  dual_labels := rfl
  data := M
  op i C := toLinAlgEquiv Finsupp.basisSingleOne (loopOperator M i C)
  op_vacuum C := by rw [loopOperator_unit, map_one]
  op_neg i C C' h := by rw [loopOperator_neg M i C C' h]
  op_B_vacuum i := by
    rw [toLinAlgEquiv_single, loopOperator_B, Finset.sum_eq_single i]
    · rw [transpose_apply, map_apply, N_unit_right, if_pos rfl, Rat.cast_one, one_smul]
    · intro k _ hk
      rw [transpose_apply, map_apply, N_unit_right, if_neg hk, Rat.cast_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  op_A_diag i j := by rw [loopOperator_A, toLinAlgEquiv_diagonal_single]
  op_mul i j C := by
    rw [← map_mul, loopOperator_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_smul]
    exact congrArg _ (Matrix.ext fun a b => Rat.smul_def _ _)
  op_S i C C' h := by
    rw [← map_mul, ← map_mul, loopOperator_S M i C C' (by rw [h]) (by rw [h]), mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (isUnit_det_S M)]
  op_T i C C' h := by
    rw [← map_mul, ← map_mul, loopOperator_T M i C C' (by rw [h]) (by rw [h]), mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (isUnit_det_T M)]

variable {i₀ : L} {c : L → L} (V : VerlindeLoopOperators L i₀ c)

/-- Characterisation: the modular data determine the loop operators. Catches a structure whose
operators are free on the loops other than `A` and `B`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem op_eq (i : L) (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) :
    V.op i C = toLinAlgEquiv Finsupp.basisSingleOne (loopOperator V.data i C) := by
  have hconj (X Y Z : Matrix L L ℂ) (h : IsUnit X.det) (e : X * Y = Z * X) : Y = X⁻¹ * Z * X := by
    rw [mul_assoc, ← e, nonsing_inv_mul_cancel_left _ _ h]
  have key := (existsUnique_loopOperator V.data).unique
    (y₁ := fun i C => (toLinAlgEquiv Finsupp.basisSingleOne).symm (V.op i C))
    (y₂ := loopOperator V.data) ⟨fun i => ?_, fun i C C' h1 h2 => ?_, fun i C C' h1 h2 => ?_⟩
    ⟨loopOperator_A V.data, loopOperator_S V.data, loopOperator_T V.data⟩
  · exact (AlgEquiv.symm_apply_eq _).1 (congrFun (congrFun key i) C)
  · refine (AlgEquiv.symm_apply_eq _).2 (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_)
    refine ((V.op_A_diag i j).trans ?_).trans (toLinAlgEquiv_diagonal_single _ j).symm
    exact congrArg (fun a => (V.data.S i j / V.data.S a j) • Finsupp.single j (1 : ℂ))
      V.unit_labels.symm
  · refine hconj _ _ _ (isUnit_det_S _) ((toLinAlgEquiv Finsupp.basisSingleOne).injective ?_)
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact V.op_S i C C' (Prod.ext h1 h2)
  · refine hconj _ _ _ (isUnit_det_T _) ((toLinAlgEquiv Finsupp.basisSingleOne).injective ?_)
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact V.op_T i C C' (Prod.ext h1 h2)

/-- Characterisation: `φ_i(B) χ_j = ∑_k N_ij^k χ_k`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem op_B (i j : L) : V.op i ⟨(0, 1), isCoprime_one_right⟩ (Finsupp.single j 1) =
    ∑ k, (V.data.N i j k : ℂ) • Finsupp.single k 1 := by
  rw [op_eq, toLinAlgEquiv_single, loopOperator_B]
  rfl

/-- Characterisation: no loop operator is nilpotent. Catches a structure that fixes the operators
around `B` on the vacuum character alone, or leaves out the fusion rules.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem not_isNilpotent_op (i : L) (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) :
    ¬ IsNilpotent (V.op i C) := by
  intro h
  rw [op_eq] at h
  have h1 := (h.map (toLinAlgEquiv (Finsupp.basisSingleOne (R := ℂ))).symm)
  rw [AlgEquiv.symm_apply_apply, loopOperator] at h1
  have h2 := h1.map (action V.data (C.2.exists_SL2_col 0).choose).symm
  rw [RingEquiv.symm_apply_apply] at h2
  obtain ⟨n, hn⟩ := h2
  have h3 := congrFun (congrFun hn V.labels.unit) V.labels.unit
  rw [cycleA, diagonal_pow, diagonal_apply_eq, Matrix.zero_apply, Pi.pow_apply,
    Published3.ModularData.S_eq_mul_sTilde V.data i] at h3
  exact pow_ne_zero n (div_ne_zero (mul_ne_zero
    (Published3.ModularData.S_unit_unit_ne_zero V.data) (V.data.sTilde_ne_zero i))
    (Published3.ModularData.S_unit_unit_ne_zero V.data)) h3

/-- Characterisation: `φ_i(B) ≠ 1` when `χ_i ≠ χ₀`, i.e. `i ≠ i₀`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem op_B_ne_one (i : L) (hi : i ≠ i₀) : V.op i ⟨(0, 1), isCoprime_one_right⟩ ≠ 1 := by
  intro h
  have := V.op_B_vacuum i
  rw [h, Module.End.one_apply] at this
  exact hi (Finsupp.single_left_injective one_ne_zero this).symm

/-- Characterisation: the operators of one loop commute.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem op_commute (i j : L) (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) :
    Commute (V.op i C) (V.op j C) := by
  rw [op_eq, op_eq, loopOperator, loopOperator]
  exact ((commute_diagonal _ _).map (action V.data _)).map (toLinAlgEquiv Finsupp.basisSingleOne)

/-- Characterisation: the conjugate `ī₀` of the vacuum moves trivially too: `φ_{ī₀}(C) = 1`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem op_conj_vacuum (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) : V.op (c i₀) C = 1 := by
  have h : V.labels.dual i₀ = i₀ :=
    (congrArg V.labels.dual V.unit_labels).symm.trans (V.labels.dual_unit.trans V.unit_labels)
  rw [← congrFun V.dual_labels, h, V.op_vacuum]

end LoopOperators

section Z3

open Published3.ModularData.CyclicThree ComplementaryLemmas.VerlindeLoop

/-- The Verlinde loop operators of the `ℤ₃` (`SU(3)` level-one) theory, with conjugation `j ↦ -j`.
Original citation: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory; Verlinde, Fusion rules and modular transformations in 2D conformal field theory.
See more: Dijkgraaf thesis, §4.5, p. 52, eq. (4.46); Gaiotto, Open Verlinde line operators,
arXiv:1404.0332, §1 and §2.2 (after Verlinde, 1988).
Catalogue: qt-con-verlinde-loop-operator. -/
def z3LoopOperators : VerlindeLoopOperators (Fin 3) 0 Neg.neg :=
  loopOperators symbol

/-- `φ_i(A) χ_j = (S_{ij}/S_{0j}) χ_j = ω^{ij} χ_j` in the `ℤ₃` model.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem z3LoopOperators_op_A (i j : Fin 3) :
    z3LoopOperators.op i ⟨(1, 0), isCoprime_one_left⟩ (Finsupp.single j 1) =
      omega ^ (i.val * j.val) • Finsupp.single j 1 := by
  refine (z3LoopOperators.op_A_diag i j).trans (congrArg (· • _) ?_)
  change (order⁻¹ * omega ^ (i.val * j.val)) / (order⁻¹ * omega ^ (0 * j.val)) = _
  rw [zero_mul, pow_zero, mul_one, mul_div_cancel_left₀ _ (inv_ne_zero order_ne_zero)]

/-- Characterisation of the free carrier `V_Σ = ι →₀ ℂ`: in the `ℤ₃` model the conjugate pair
`χ₁, χ₂ = χ̄₁` (`c 1 = 2 ≠ 1`) gets the distinct `A`-eigenvalues `ω ≠ ω²` of `φ₁(A)`, which no
operator on the span of the `τ`-characters can do, since there `χ₁ = χ₂`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem z3LoopOperators_conj_eigen_ne : -(1 : Fin 3) = 2 ∧ ∃ a b : ℂ, a ≠ b ∧
    z3LoopOperators.op 1 ⟨(1, 0), isCoprime_one_left⟩ (Finsupp.single 1 1) =
      a • Finsupp.single 1 1 ∧
    z3LoopOperators.op 1 ⟨(1, 0), isCoprime_one_left⟩ (Finsupp.single 2 1) =
      b • Finsupp.single 2 1 := by
  refine ⟨by decide, omega ^ 1, omega ^ 2, fun h => ?_, z3LoopOperators_op_A 1 1,
    z3LoopOperators_op_A 1 2⟩
  exact absurd (isPrimitiveRoot_omega.pow_inj (by norm_num) (by norm_num) h) (by norm_num)

end Z3

section SU2

open scoped UpperHalfPlane

/-- The theta series `θ_λ(τ) = ∑_{n ∈ ℤ} q^{(n + λ/2)²}` of the coset `(λ/2)√2 + √2ℤ` of the
lattice `√2ℤ`; its term `n` is `jacobiTheta₂_term (2n + λ) 0 (τ/2) = e^{πi(2n + λ)² τ/2}`.
Catalogue: qt-con-verlinde-loop-operator. -/
def su2Theta (l : Fin 2) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, jacobiTheta₂_term (2 * n + l.val) 0 (τ / 2)

/-- The characters `χ_λ = θ_λ / η` of the two sectors of the `SU(2)` level-one WZW model.
Catalogue: qt-con-verlinde-loop-operator. -/
def su2Character (l : Fin 2) (τ : ℍ) : ℂ :=
  su2Theta l τ / ModularForm.eta τ

/-- `τ ↦ τ + 2` multiplies `θ_λ` by `(-1)^λ`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem su2Theta_add_two (l : Fin 2) (τ : ℂ) :
    su2Theta l (τ + 2) = (-1) ^ l.val * su2Theta l τ := by
  unfold su2Theta
  rw [← tsum_mul_left]
  congr 1
  ext n
  have key : ∀ m : ℤ, jacobiTheta₂_term m 0 ((τ + 2) / 2) =
      cexp (π * I * m ^ 2) * jacobiTheta₂_term m 0 (τ / 2) := by
    intro m
    simp only [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    ring
  rw [key]
  congr 1
  obtain ⟨k, hk⟩ := l
  simp only
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · have : π * I * ((2 * n + ((0 : ℕ) : ℤ) : ℤ) : ℂ) ^ 2 =
        ((2 * n ^ 2 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [pow_zero]
  · have : π * I * ((2 * n + ((1 : ℕ) : ℤ) : ℤ) : ℂ) ^ 2 =
        π * I + ((2 * n ^ 2 + 2 * n : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    simp only [mul_one, pow_one]

/-- At `τ = i` the terms of `θ_λ` are the positive reals `e^{-π(2n + λ)²/2}`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem jacobiTheta₂_term_I_half (m : ℤ) :
    jacobiTheta₂_term m 0 (I / 2) = ((Real.exp (-(π * m ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [ofReal_exp]
  simp only [jacobiTheta₂_term]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- `θ_λ(i) ≠ 0`: a convergent sum of positive terms.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem su2Theta_I_ne_zero (l : Fin 2) : su2Theta l I ≠ 0 := by
  have hs : Summable fun m : ℤ => jacobiTheta₂_term m 0 (I / 2) :=
    (summable_jacobiTheta₂_term_iff 0 (I / 2)).2
      (by simp only [div_ofNat_im, I_im, one_div, inv_pos, Nat.ofNat_pos])
  have hinj : Function.Injective fun n : ℤ => 2 * n + (l.val : ℤ) := by
    intro a b h
    simp only [add_left_inj] at h
    omega
  have hs' := hs.comp_injective hinj
  simp only [Function.comp_def, jacobiTheta₂_term_I_half] at hs'
  have hr := Complex.summable_ofReal.1 hs'
  unfold su2Theta
  simp only [jacobiTheta₂_term_I_half]
  rw [← Complex.ofReal_tsum, Complex.ofReal_ne_zero]
  exact (hr.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne'

/-- `η` does not vanish on the upper half-plane.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem eta_ne_zero' (τ : ℍ) : ModularForm.eta τ ≠ 0 :=
  ModularForm.eta_ne_zero τ.2

/-- The characters `χ₀, χ₁` of the `SU(2)` level-one theory are linearly independent.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem su2Character_linearIndependent : LinearIndependent ℂ su2Character := by
  have hχ : su2Character = ![su2Character 0, su2Character 1] := by
    ext i; fin_cases i <;> rfl
  rw [hχ, LinearIndependent.pair_iff]
  intro s t h
  let τ₀ : ℍ := ⟨I, by simp only [I_im, zero_lt_one]⟩
  let τ₁ : ℍ := ⟨I + 2, by simp only [add_im, I_im, im_ofNat, add_zero, zero_lt_one]⟩
  have h₀ := congrFun h τ₀
  have h₁ := congrFun h τ₁
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, su2Character] at h₀ h₁
  have e₀ := eta_ne_zero' τ₀
  have e₁ := eta_ne_zero' τ₁
  have hτ₀ : ((τ₀ : ℂ)) = I := rfl
  have hτ₁ : ((τ₁ : ℂ)) = I + 2 := rfl
  rw [hτ₁, su2Theta_add_two, su2Theta_add_two] at h₁
  rw [hτ₀] at h₀
  simp only [← mul_div_assoc, ← add_div] at h₀ h₁
  replace h₀ := (div_eq_zero_iff.1 h₀).resolve_right e₀
  replace h₁ := (div_eq_zero_iff.1 h₁).resolve_right e₁
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h₁
  have a0 : s * su2Theta 0 I = 0 := by linear_combination (h₀ + h₁) / 2
  have a1 : t * su2Theta 1 I = 0 := by linear_combination (h₀ - h₁) / 2
  exact ⟨(mul_eq_zero.1 a0).resolve_right (su2Theta_I_ne_zero 0),
    (mul_eq_zero.1 a1).resolve_right (su2Theta_I_ne_zero 1)⟩

/-- The realisation `V_Σ = Fin 2 →₀ ℂ → (ℍ → ℂ)`, `χ_j ↦ θ_j / η`, of the `SU(2)` level-one
theory is injective: it has no conjugate pair, and its loop operators descend to `span χ`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem su2Realisation_injective :
    Function.Injective (Finsupp.linearCombination ℂ su2Character) :=
  su2Character_linearIndependent

/-- The Verlinde loop operators of the `SU(2)` level-one WZW model: `φ₁(A) χ_j = (-1)^j χ_j`
(`S_{1j}/S_{0j}`), and `φ₁(B)` is the swap `χ₀ ↔ χ₁`, so that `φ₁(B) χ₀ = χ₁` (4.46).
Original citation: Dijkgraaf, A Geometrical Approach to Two-Dimensional Conformal Field Theory; Verlinde, Fusion rules and modular transformations in 2D conformal field theory.
See more: Dijkgraaf thesis, §4.5, p. 52, eq. (4.46); Gaiotto, Open Verlinde line operators,
arXiv:1404.0332, §1 and §2.2 (after Verlinde, 1988).
Catalogue: qt-con-verlinde-loop-operator. -/
def su2LoopOperators : VerlindeLoopOperators (Fin 2) 0 id :=
  loopOperators Published3.ModularData.Semion.symbol

/-- `φ₁(A) χ_j = (S_{1j}/S_{0j}) χ_j = (-1)^j χ_j` in the `SU(2)` level-one model.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem su2LoopOperators_op_A (j : Fin 2) :
    su2LoopOperators.op 1 ⟨(1, 0), isCoprime_one_left⟩ (Finsupp.single j 1) =
      (-1 : ℂ) ^ j.val • Finsupp.single j 1 := by
  refine (su2LoopOperators.op_A_diag 1 j).trans (congrArg (· • _) ?_)
  have h : Published3.ModularData.Semion.order⁻¹ ≠ 0 :=
    inv_ne_zero Published3.ModularData.Semion.order_ne_zero
  fin_cases j
  · exact div_self (mul_ne_zero h one_ne_zero)
  · exact (mul_div_mul_left (-1 : ℂ) 1 h).trans (by norm_num)

/-- Non-instance: on the `SU(2)` level-one sectors the all-identity family is no system of
Verlinde loop operators, since `φ₁(B) χ₀ = χ₁ ≠ χ₀`.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem op_ne_one_su2 (c : Fin 2 → Fin 2) (V : VerlindeLoopOperators (Fin 2) 0 c) :
    V.op ≠ fun _ _ => 1 := fun h =>
  op_B_ne_one V 1 (by decide) (congrFun (congrFun h 1) _)

end SU2

/-- In the Ising theory (labels `1`, `σ`, `ψ`) carrying `σ` twice around a loop is the sum
of carrying `1` and `ψ`: `φ_σ(C)² = 1 + φ_ψ(C)`. Catches a structure without the fusion rules.
Catalogue: qt-con-verlinde-loop-operator. -/
theorem ising_op_sq (θ : ℂ) (hθ : ‖θ‖ = 1) (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) :
    (loopOperators (Published3.ModularData.Ising.symbol θ hθ)).op 1 C ^ 2 =
      1 + (loopOperators (Published3.ModularData.Ising.symbol θ hθ)).op 2 C := by
  set V := loopOperators (Published3.ModularData.Ising.symbol θ hθ)
  have h : ∀ k, V.data.N 1 1 k = ![1, 0, 1] k := by
    intro k
    fin_cases k <;> rfl
  have h0 : V.op 0 C = 1 := V.op_vacuum C
  rw [pow_two, V.op_mul, Fin.sum_univ_three, h, h, h, h0]
  simp


end CFT.ModularFunctorSanity
