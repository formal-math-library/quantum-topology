/-
Lemmas only: the bound on the tilde complex of a designed grid from its point cube.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxEdge
import Canon.Lemmas.FloerApplications.KhovanovRank.CirclePin
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedKiller
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedStates
import Canon.Lemmas.FloerApplications.KhovanovRank.PageBound
import Canon.Lemmas.Dowlin.DesignedCircles

/-!
# The bound on a designed grid

Give the arcs of the closure diagram of a word with the letters of `w` at the same places scalars
in `F₂[T, X_j : j ∈ τ]` with the values of the points of the circles and with sum zero at every
crossing.  If over every state the weighted grid of the boxes has free homology over the points
with `m` generators, the cube of smoothings is a point cube.  So when the designed diagram presents
a knot, its tilde complex is at most `2 ^ |τ| * m` times the reduced Khovanov homology.

## Main results

* `Grid.BraidGrid.exists_pointCube`: the point cube.
* `Grid.BraidGrid.finrank_homologyIn_tilde_le`: the bound.
-/

open Finset Function FarFloer.KhovanovRank
open scoped DirectSum

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

variable (v : List (Fin (m - 1) × Bool)) (hv : v.length = w.length)

/-- The state of the closure diagram of a choice of smoothings. -/
def closureState (b : Fin w.length → Bool) : (Braid.closureDiagram v).State :=
  fun c => b (c.cast hv)

variable (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  {τ : Type} [Fintype τ] [DecidableEq τ]
  (Y : (Braid.closureDiagram v).Edge → MvPolynomial (Option τ) (ZMod 2))
  (arcs : MvPolynomial (Option τ) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Braid.closureDiagram v).Edge (Polynomial (ZMod 2)))
  (hT : arcs (MvPolynomial.X none) = MvPolynomial.C Polynomial.X)
  (pt : (Braid.closureDiagram v).Edge) (eps : (Braid.closureDiagram v).Edge → Bool)
  (hpoint : ∀ (s : (Braid.closureDiagram v).State)
    (ν : (Braid.closureDiagram v).Circle s → Bool),
    ν ((Braid.closureDiagram v).circleOf s pt) = false → ∀ e, point arcs s ν (Y e) =
      if (ν ((Braid.closureDiagram v).circleOf s e) ^^ eps e) then Polynomial.X else 0)
  (heps : ∀ c : (Braid.closureDiagram v).Crossing,
    eps ((Braid.closureDiagram v).edgeOf (c, 0)) ≠ eps ((Braid.closureDiagram v).edgeOf (c, 2)))
  (hy : HeightRelations w fun k i => Y (Braid.arcAt v k i))
  (S : SignAssignment (size w)) {M : ℕ}
  (hfree : ∀ b : Fin w.length → Bool, ∃ g : Fin M → Equiv.Perm (Fin (size w)) →
      MvPolynomial (Option τ) (ZMod 2),
    HasFreeHomology (Matrix.vecMulLinear
      (weightedMatrix S (stateWeight w (fun k i => Y (Braid.arcAt v k i)) (MvPolynomial.X none) b) +
        (∑ t, boxSum w (fun k i => Y (Braid.arcAt v k i)) (MvPolynomial.X none) b t) • 1))
      (pointIdeal arcs pt (closureState w v hv b)) g)
  (hn : 2 ≤ size w)

include hv hpos hT hpoint heps hy hfree hn in
omit [Fintype τ] [DecidableEq τ] in
/-- **The cube of smoothings is a point cube.** -/
theorem exists_pointCube :
    ∃ Q : PointCube (Braid.closureDiagram v) pt (MvPolynomial (Option τ) (ZMod 2))
        (MvPolynomial τ (ZMod 2)) (Equiv.Perm (Fin (size w)) × SlotTuple
          ((designedBox w (fun k i => Y (Braid.arcAt v k i)) (MvPolynomial.X none :
            MvPolynomial (Option τ) (ZMod 2))).cubeSlots univ)) M,
      Q.red = pinMap (ZMod 2) τ ∧ Q.matrix =
        (designedBox w (fun k i => Y (Braid.arcAt v k i)) (MvPolynomial.X none)).blockMatrix 0
          ((designedBox w (fun k i => Y (Braid.arcAt v k i))
            (MvPolynomial.X none)).cubeSlots univ) := by
  classical
  set y : Fin m → ℕ → MvPolynomial (Option τ) (ZMod 2) := fun k i => Y (Braid.arcAt v k i) with hy'
  set G := designedBox w y (MvPolynomial.X none) with hG
  let f : SlotTuple (G.cubeSlots univ) → (Braid.closureDiagram v).State :=
    fun ρ => closureState w v hv (G.cubeBits ρ)
  have hf : Injective f := fun ρ ρ' h =>
    G.cubeBits.injective <| funext fun t => congrFun h (t.cast hv.symm)
  have hpot : G.potential = 0 := potential_designedBox w _ hy
  have hfb : ∀ b, f (G.cubeBits.symm b) = closureState w v hv b := fun b =>
    congrArg (closureState w v hv) (G.cubeBits.apply_symm_apply b)
  have hslot : ∀ (b : Fin w.length → Bool) t,
      (G.cubeBits.symm b).1 (colE w t) = if b t then 1 else 0 := fun b t => by
    rw [show colE w t = G.mid t from rfl, G.cubeBits_symm_mid]
    cases b t <;> rfl
  have hgen : ∀ s, ∃ g : Fin M → ({x : Equiv.Perm (Fin (size w)) ×
      SlotTuple (G.cubeSlots univ) // f x.2 = s} → MvPolynomial (Option τ) (ZMod 2)),
      HasFreeHomology (Matrix.vecMulLinear (stateBlock (fun x => f x.2)
        (G.blockMatrix 0 (G.cubeSlots univ)) s s)) (pointIdeal arcs pt s) g := by
    intro s
    obtain ⟨ρ, rfl⟩ : ∃ ρ, f ρ = s :=
      ⟨G.cubeBits.symm fun t => s (t.cast hv.symm), (hfb _).trans rfl⟩
    obtain ⟨g, hg⟩ := hfree (G.cubeBits ρ)
    have hρ : ∀ t, ρ.1 (colE w t) = if G.cubeBits ρ t then 1 else 0 := fun t => by
      conv_lhs => rw [← G.cubeBits.symm_apply_apply ρ]
      exact hslot _ t
    have hblock : stateBlock (fun x => f x.2) (G.blockMatrix 0 (G.cubeSlots univ)) (f ρ) (f ρ) =
        (G.blockMatrix 0 (G.cubeSlots univ)).submatrix Subtype.val Subtype.val := rfl
    rw [hblock, G.blockMatrix_fibre f S hf ρ, slotWeight_designedBox w _ _ hy hρ,
      slotScalar_designedBox w _ _ hρ]
    exact ⟨_, hg.of_homotopyEquivalence (homotopyEquivalenceSubmatrix _ _)⟩
  choose g hg using hgen
  have hcirc : ∀ (t : Fin w.length),
      y (lo w t) t.val = Y ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 2)) ∧
        y (hi w t) (t.val + 1) = Y ((Braid.closureDiagram v).edgeOf (t.cast hv.symm, 0)) :=
    fun t => by
    have h₁ := (arcAt_side w v hv hpos t false).1
    have h₂ := (arcAt_side w v hv hpos t true).2
    exact ⟨congrArg Y h₁, congrArg Y h₂⟩
  refine ⟨{
    arcs := arcs
    lift := fun e => ⟨Y e + if eps e then MvPolynomial.X none else 0, fun s ν hν => ?_⟩
    t := MvPolynomial.X none
    arcs_t := hT
    t_regular := fun r hr => (mul_eq_zero.1 hr).resolve_left (MvPolynomial.X_ne_zero _)
    red := pinMap (ZMod 2) τ
    red_surjective := fun p => ⟨MvPolynomial.rename some p, pinMap_rename p⟩
    red_eq_zero := fun r => pinMap_eq_zero_iff
    vertex := fun x => f x.2
    matrix := G.blockMatrix 0 (G.cubeSlots univ)
    matrix_mul_self := ?_
    vertex_le := fun x x' h c => G.cubeBits_le_of_ne_zero h (c.cast hv)
    gen := g
    free := hg
    killer := fun s c hc => ?_ }, rfl, rfl⟩
  · have hXv : point arcs s ν (MvPolynomial.X none) = Polynomial.X := by simp [point, hT]
    rw [map_add, hpoint s ν hν, apply_ite (point arcs s ν), map_zero, hXv]
    cases ν ((Braid.closureDiagram v).circleOf s e) <;> cases eps e <;>
      simp [CharTwo.add_self_eq_zero]
  · have h := G.blockMatrix_mul_self hn 0 (G.cubeSlots univ) (fun c a b k => by
      unfold BoxGrid.cubeSlots
      split_ifs <;> fin_cases a <;> fin_cases b <;> fin_cases k <;> simp)
      fun c => Or.inl fun _ _ => rfl
    simpa [hpot] using h
  · set t : Fin w.length := c.cast hv with ht
    set b : Fin w.length → Bool := fun i => s (i.cast hv.symm) with hb
    have hbt : b t = false := hc
    have hσ : f (G.cubeBits.symm b) = s := (hfb b).trans rfl
    have hτ : f (G.cubeBits.symm (update b t true)) = update s c true := by
      rw [hfb]
      funext c'
      change update b t true (Fin.cast hv c') = update s c true c'
      rcases eq_or_ne c' c with rfl | hne
      · exact (update_self t true b).trans (update_self c' true s).symm
      · refine (update_of_ne (show c'.cast hv ≠ t from fun h =>
          hne (Fin.ext (congrArg Fin.val h :))) true b).trans ?_
        exact (update_of_ne (f := s) (v := true) hne).symm
    have h0 : (G.cubeBits.symm b).1 (G.mid t) = 0 := by
      rw [G.cubeBits_symm_mid, hbt]; rfl
    have hz : G.otherProduct t + G.wt t 2 = y (lo w t) t.val + y (hi w t) (t.val + 1) := by
      rw [otherProduct_add_designedBox w (MvPolynomial.X none) hy t]
      split_ifs
      · rfl
      · rw [← CharTwo.add_eq_zero, ← hy.balance t]
        abel
    refine ⟨G.otherProduct t + G.wt t 2, fun u ν hν => ?_, ?_, ?_⟩
    · rw [hz, map_add, (hcirc t).1, (hcirc t).2]
      change point arcs u ν (Y ((Braid.closureDiagram v).edgeOf (c, 2))) +
        point arcs u ν (Y ((Braid.closureDiagram v).edgeOf (c, 0))) = _
      rw [hpoint u ν hν, hpoint u ν hν]
      have h := heps c
      cases ν ((Braid.closureDiagram v).circleOf u ((Braid.closureDiagram v).edgeOf (c, 0))) <;>
        cases ν ((Braid.closureDiagram v).circleOf u ((Braid.closureDiagram v).edgeOf (c, 2))) <;>
        revert h <;>
        cases eps ((Braid.closureDiagram v).edgeOf (c, 0)) <;>
        cases eps ((Braid.closureDiagram v).edgeOf (c, 2)) <;>
        simp [CharTwo.add_self_eq_zero]
    · rw [← hτ, ← hσ]
      exact G.killsCone_edge f hn h0 (G.cubeBits_symm_update b t) hf S hpot
    · rw [← hτ, ← hσ]
      exact G.killsCone_edge_map f hn h0 (G.cubeBits_symm_update b t) hf S hpot
        (pinMap (ZMod 2) τ).toRingHom

include hv hpos hT hpoint heps hy hfree hn in
/-- **The bound on a designed grid.** -/
theorem finrank_homologyIn_tilde_le
    (hD : ∀ i j, (diagram w (crossings w)).comp i = (diagram w (crossings w)).comp j)
    {w₀ : Fin (size w) × Fin (size w) → ZMod 2}
    (hO : ∀ i, w₀ (i, (diagram w (crossings w)).O i) = 0)
    (hX : ∀ i, w₀ (i, (diagram w (crossings w)).X i) = 0)
    (h1 : ∀ p : Fin (size w) × Fin (size w), p.2 ≠ (diagram w (crossings w)).O p.1 →
      p.2 ≠ (diagram w (crossings w)).X p.1 → w₀ p = 1)
    (hpin : Y pt = 0) (hconst : ∀ e, MvPolynomial.constantCoeff (Y e) = 0)
    (hgen : ∀ j, MvPolynomial.X j ∈
      Ideal.span (Set.range fun e => pinMap (ZMod 2) τ (Y e)))
    (o : (Braid.closureDiagram v).Orientation) :
    Module.finrank (ZMod 2) (SubquotientHomology.homologyIn (Grid.weightedBoundary S w₀) ⊤ ⊤) ≤
      2 ^ Fintype.card τ * M * Module.finrank (ZMod 2) (⨁ hq : ℤ × ℤ,
        KhovanovB.reducedHomology (ZMod 2) (Braid.closureDiagram v) o pt hq.1 hq.2) := by
  classical
  obtain ⟨Q, hred, hmat⟩ :=
    exists_pointCube w v hv hpos Y arcs hT pt eps hpoint heps hy S hfree hn
  have hb := Q.finrank_homologyIn_le_directSum o
  rw [hred, hmat] at hb
  set π := pinMap (ZMod 2) τ
  set y : Fin m → ℕ → MvPolynomial (Option τ) (ZMod 2) := fun k i => Y (Braid.arcAt v k i)
  have hG : (designedBox w y (MvPolynomial.X none)).map π.toRingHom =
      designedBox w (fun k i => π (y k i)) 0 := by
    rw [designedBox_map]
    simp [π, pinMap]
  have hblock : ((designedBox w y (MvPolynomial.X none)).blockMatrix 0
      ((designedBox w y (MvPolynomial.X none)).cubeSlots univ)).map π =
      ((designedBox w y (MvPolynomial.X none)).map π.toRingHom).blockMatrix 0
        (((designedBox w y (MvPolynomial.X none)).map π.toRingHom).cubeSlots univ) := by
    have h := (designedBox w y (MvPolynomial.X none)).blockMatrix_map π.toRingHom 0
      ((designedBox w y (MvPolynomial.X none)).cubeSlots univ)
    rw [show (π.toRingHom ∘ (0 : Fin w.length → MvPolynomial (Option τ) (ZMod 2))) = 0 from
      funext fun _ => map_zero _] at h
    exact h
  rw [hblock] at hb
  have hcube := congrArg (fun H : BoxGrid (size w) (MvPolynomial τ (ZMod 2)) (Fin w.length) =>
    Module.finrank (ZMod 2) (SubquotientHomology.homologyIn
      ((Matrix.vecMulLinear (H.blockMatrix 0 (H.cubeSlots univ))).restrictScalars (ZMod 2)) ⊤ ⊤)) hG
  replace hb := hcube.symm.trans_le hb
  have hy0 : HeightRelations w (fun k i => π (y k i)) := hy.map w π.toRingHom
  have hrow : ∀ e, ∃ x : Row w, rowVar w (fun k i => π (y k i)) x = π (Y e) := fun e => by
    obtain ⟨k, i, hi, rfl⟩ := Braid.exists_eq_arcAt v e
    exact ⟨.strand k ⟨i, by omega⟩, rfl⟩
  have hY0 : ∀ x : Row w, ∃ e, rowVar w (fun k i => π (y k i)) x = π (Y e) := fun x => by
    cases x <;> exact ⟨_, rfl⟩
  have hconst0 : ∀ e, MvPolynomial.constantCoeff (π (Y e)) = 0 := fun e => by
    have h : (MvPolynomial.constantCoeff (σ := τ) (R := ZMod 2)).comp π.toRingHom =
        MvPolynomial.constantCoeff := by
      ext a
      · simp [π]
      · rcases a with _ | a <;> simp [π, pinMap]
    exact (RingHom.congr_fun h _).trans (hconst e)
  obtain ⟨x₀, hx₀⟩ := hrow pt
  have hsub : (Set.range fun e => π (Y e)) ⊆ Set.range (rowVar w fun k i => π (y k i)) := by
    rintro _ ⟨e, rfl⟩
    exact hrow e
  obtain ⟨-, hrank⟩ := finrank_homologyIn_tilde_eq_cube w hy0 hn hD S hO hX h1
    (fun x => by obtain ⟨e, he⟩ := hY0 x; rw [he, hconst0]) ⟨x₀, by rw [hx₀, hpin, map_zero]⟩
    fun j => Ideal.span_mono hsub (hgen j)
  rw [hrank, mul_assoc]
  exact Nat.mul_le_mul_left _ hb

end BraidGrid

end Grid
