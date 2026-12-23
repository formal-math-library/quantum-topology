import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.AlgebraicTopology.Quasicategory.Straightening
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable
import Mathlib.Topology.Homotopy.Contractible

universe u

open CategoryTheory unitInterval

noncomputable section

namespace Matrix

/-- `Gr_k(ℝ^ι)`: orthogonal projections `P` (`Pᵀ = P`, `P² = P`) of trace `k` (empty for `k < 0`).
See more: freed-hopkins-reflection-positivity-invertible-phases, p.56, prose, diagram (7.3).
Catalogue: qt-con-grassmannian-model-for-thom-spectra. -/
def grassmannian (ι : Type) [Fintype ι] (k : ℤ) : Set (Matrix ι ι ℝ) :=
  {P | Pᵀ = P ∧ IsIdempotentElem P ∧ P.trace = k}

/-- The Stiefel space `St_n(ℝ^ι)` of orthonormal `n`-frames, `Aᵀ A = 1`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p.56, prose, diagram (7.3).
Catalogue: qt-con-grassmannian-model-for-thom-spectra. -/
def stiefel (ι : Type) [Fintype ι] (n : ℕ) : Set (Matrix ι (Fin n) ℝ) := {A | Aᵀ * A = 1}

/-- `ℝ^{m ⊕ m} → ℝ^{(m+1) ⊕ (m+1)}`, `(w, a, b) ↦ ((w₁, a), (w₂, b))`: the new directions.
See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
def snocSum {m : ℕ} (w : Fin m ⊕ Fin m → ℝ) (a b : ℝ) : Fin (m + 1) ⊕ Fin (m + 1) → ℝ :=
  Sum.elim (Fin.snoc (α := fun _ => ℝ) (w ∘ Sum.inl) a) (Fin.snoc (α := fun _ => ℝ) (w ∘ Sum.inr) b)

end Matrix

open Matrix

section ThomSpace

variable {X : Type u} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The unit disc bundle `{(x, v) | P(x) v = v, ‖v‖ ≤ 1}` of the image bundle of `P`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
def ThomSpace.disc (P : X → Matrix ι ι ℝ) : Set (X × (ι → ℝ)) :=
  {q | P q.1 *ᵥ q.2 = q.2 ∧ ‖q.2‖ ≤ 1}

/-- The Thom space `Thom(X; P) = D ⊔ {∞} / (S ∼ ∞)`, with the quotient topology (a point if
`X = ∅`, `X₊` in rank zero).
See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
def ThomSpace (P : X → Matrix ι ι ℝ) : Type u :=
  Quot fun a b : ThomSpace.disc P ⊕ Unit =>
    ∃ q : ThomSpace.disc P, a = .inl q ∧ b = .inr () ∧ ‖q.1.2‖ = 1

/-- The quotient topology on `Thom(X; P)`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
instance (P : X → Matrix ι ι ℝ) : TopologicalSpace (ThomSpace P) := instTopologicalSpaceQuot

/-- `Thom(X; P)` based at `∞`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
def ThomSpace.pointed (P : X → Matrix ι ι ℝ) : PointedTopCat.{u} :=
  PointedTopCat.of (ThomSpace P) (Quot.mk _ (.inr ()))

end ThomSpace

/-- A tower of bundles, a Grassmannian model of a virtual bundle of virtual dimension `d`: spaces
`X_m`, bundles `V_m : X_m → Gr_{m+d}(ℝ^{m ⊕ m})` and maps `f_m` with `f_m^* V_{m+1} = V_m ⊕ ℝ` (the
new direction of the first summand), `V_m^⊥ ⊕ ℝ` being `f_m^* V_{m+1}^⊥` (that of the second).

This is less than the datum of the source, a space `X` with a map `V : X → BO`.  A tower has neither
`X` nor `BO`: its spaces `X_m` are arbitrary and need not be the homotopy pullbacks of a map along
`BO_m → BO`, and the bundles lie in finite Grassmannians.  The homotopy pullbacks of a map to `BO`
along its half-dimensional planes form a tower with `d = 0`, `VirtualBundleTower.ofMap` of
`Canon/Lemmas/AlgebraicTopology/Bordism/ClassifyingTower.lean`.  No theorem of the library uses
towers; `VirtualBundleTower.equivariantThomSpectrum` starts from a map to `BO`.

See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 43, unnumbered, via (6.11).
Catalogue: qt-def-thom-spectrum-of-a-virtual-bundle. -/
structure VirtualBundleTower (d : ℤ) where
  /-- The spaces `X_m`. -/
  X : ℕ → Type u
  [top : ∀ m, TopologicalSpace (X m)]
  /-- The bundles `V_m`, as projection families. -/
  V : ∀ m, C(X m, Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
  /-- Each `V_m x` is an orthogonal projection of trace `m + d`. -/
  mem : ∀ m x, V m x ∈ grassmannian (Fin m ⊕ Fin m) (m + d)
  /-- The maps `f_m : X_m → X_{m+1}`. -/
  f : ∀ m, C(X m, X (m + 1))
  /-- `f_m^* V_{m+1} = V_m ⊕ ℝ`: the new first-summand direction lies in `V_{m+1}`, the new
  second-summand direction in `V_{m+1}^⊥`. -/
  compat : ∀ m x v s t, V (m + 1) (f m x) *ᵥ snocSum v s t = snocSum (V m x *ᵥ v) s 0

attribute [instance] VirtualBundleTower.top

namespace VirtualBundleTower

variable {d : ℤ} (T : VirtualBundleTower.{u} d)

/-- The `m`-th space `Thom(X_m; V_m)` of the Thom spectrum `Thom(X; V)`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
def space (m : ℕ) : PointedTopCat.{u} := ThomSpace.pointed (T.V m)

/-- The structure map `Σ Thom(X_m; V_m) → Thom(X_{m+1}; V_{m+1})`,
`[[x, v], s] ↦ [f x, (v, 2s-1, 0)]`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
def structureMap (m : ℕ) : PointedTopCat.suspension.obj (T.space m) ⟶ T.space (m + 1) :=
  let j : (Fin m ⊕ Fin m → ℝ) → I → (Fin (m + 1) ⊕ Fin (m + 1) → ℝ) :=
    fun v s => snocSum v (2 * (s : ℝ) - 1) 0
  have hi : ∀ (v : Fin m ⊕ Fin m → ℝ) s k, ‖v k‖ ≤ ‖j v s‖ := fun v s k => by
    rcases k with k | k
    · simpa only [j, snocSum, Sum.elim_inl, Fin.snoc_castSucc, Function.comp_apply] using
        norm_le_pi_norm (j v s) (.inl k.castSucc)
    · simpa only [j, snocSum, Sum.elim_inr, Fin.snoc_castSucc, Function.comp_apply] using
        norm_le_pi_norm (j v s) (.inr k.castSucc)
  have hl : ∀ v (s : I), |2 * (s : ℝ) - 1| ≤ ‖j v s‖ := fun v s => by
    simpa only [j, snocSum, Sum.elim_inl, Fin.snoc_last, Real.norm_eq_abs] using
      norm_le_pi_norm (j v s) (.inl (Fin.last m))
  have mem : ∀ (q : ThomSpace.disc (T.V m)) s,
      (T.f m q.1.1, j q.1.2 s) ∈ ThomSpace.disc (T.V (m + 1)) := fun q s =>
    ⟨by simp only [j, T.compat, q.2.1], (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
      have hs : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      have hv : ∀ k, |q.1.2 k| ≤ 1 := fun k => by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm q.1.2 k).trans q.2.2
      rcases k with k | k <;> cases k using Fin.lastCases <;>
        simp only [j, snocSum, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
          Function.comp_apply, Real.norm_eq_abs, abs_zero, zero_le_one, hs, hv]⟩
  have norm_eq : ∀ (q : ThomSpace.disc (T.V m)) (s : I), (‖q.1.2‖ = 1 ∨ s = 0 ∨ s = 1) →
      ‖j q.1.2 s‖ = 1 := fun q s h => le_antisymm (mem q s).2 (by
    rcases h with h | rfl | rfl
    · exact h.symm.trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hi q.1.2 s))
    all_goals exact le_trans (by norm_num) (hl q.1.2 _))
  let g : ThomSpace (T.V m) × I → ThomSpace (T.V (m + 1)) := fun ts => Quot.lift
    (Sum.elim (fun q => Quot.mk _ (.inl ⟨_, mem q ts.2⟩)) fun _ => Quot.mk _ (.inr ()))
    (by rintro _ _ ⟨q, rfl, rfl, hq⟩; exact Quot.sound ⟨_, rfl, rfl, norm_eq q ts.2 (.inl hq)⟩) ts.1
  have hj : Continuous fun qs : ThomSpace.disc (T.V m) × I =>
      (T.f m qs.1.1.1, j qs.1.1.2 qs.2) := by
    refine ((T.f m).continuous.comp (continuous_subtype_val.comp continuous_fst).fst).prodMk
      (continuous_pi fun k => ?_)
    have hv : Continuous fun qs : ThomSpace.disc (T.V m) × I => qs.1.1.2 :=
      (continuous_subtype_val.comp continuous_fst).snd
    rcases k with k | k
    · exact (continuous_apply k).comp (Continuous.finSnoc (A := fun _ => ℝ)
        (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp hv) (by fun_prop))
    · exact (continuous_apply k).comp (Continuous.finSnoc (A := fun _ => ℝ)
        (continuous_pi fun i => (continuous_apply (Sum.inr i)).comp hv) continuous_const)
  have hg : Continuous g := isQuotientMap_quot_mk.continuous_lift_prod_left <| by
    have hc : Continuous fun x : (ThomSpace.disc (T.V m) × I) ⊕ (Unit × I) => Sum.elim
        (fun qs => (Quot.mk _ (.inl ⟨_, mem qs.1 qs.2⟩) : ThomSpace (T.V (m + 1))))
        (fun _ => Quot.mk _ (.inr ())) x :=
      continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
        (hj.subtype_mk fun qs => mem qs.1 qs.2)), continuous_const⟩
    refine (hc.comp (Homeomorph.sumProdDistrib).continuous).congr ?_
    rintro ⟨a | a, s⟩ <;> rfl
  have hcol : ∀ ts : ThomSpace (T.V m) × I, PointedTopCat.SuspensionCollapsed (T.space m).pt ts →
      g ts = Quot.mk _ (.inr ()) := by
    rintro ⟨t, s⟩ (h | h)
    · change t = Quot.mk _ (.inr ()) at h; subst h; rfl
    · induction t using Quot.ind with
      | mk a => rcases a with q | _
                · exact Quot.sound ⟨_, rfl, rfl, norm_eq q s (.inr h)⟩
                · rfl
  Under.homMk (TopCat.ofHom ⟨Quot.lift g fun a b h => (hcol a h.1).trans (hcol b h.2).symm,
    continuous_quot_lift _ hg⟩) (by ext ⟨⟩; rfl)

/-- The negative `-V` of a tower: the same `X_m` and `f_m`, with the bundles `V_m^⊥` in
`ℝ^{m ⊕ m}`, the two summands exchanged, of virtual dimension `-d`.  On each `X_m` one has
`V_m ⊕ V_m^⊥ = ℝ^{2 m}`, so `V_m^⊥ - ℝ^m` is the additive inverse of `V_m - ℝ^m`.  For the tower of
a map `V : X → BO` this is the tower of the composite of `V` with the additive inverse of `BO`
(`VirtualBundleTower.exists_homeomorph_neg_ofMap`); that the Thom spectrum of the negative is the
homotopy colimit which the source gives is not proved.

See more: freed-hopkins-reflection-positivity-invertible-phases p.42
See more: freed-hopkins-reflection-positivity-invertible-phases p.43
See more: freed-hopkins-reflection-positivity-invertible-phases p.46
Convention: `-V` is formed on the Grassmannian model, levelwise as the orthogonal complement with the summands exchanged; no map `(-1) : BO → BO` and no colimit presentation of its Thom spectrum is part of the definition. -/
def neg : VirtualBundleTower.{u} (-d) where
  X := T.X
  V m := ⟨fun x => (1 - T.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _),
    (continuous_const.sub (T.V m).continuous).matrix_submatrix _ _⟩
  mem m x := by
    obtain ⟨h1, h2, h3⟩ := T.mem m x
    change (1 - T.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) ∈ grassmannian _ _
    refine ⟨by rw [transpose_submatrix, transpose_sub, transpose_one, h1],
      (submatrix_mul_equiv _ _ _ _ _).trans (congrArg (fun N : Matrix (Fin m ⊕ Fin m)
        (Fin m ⊕ Fin m) ℝ => N.submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _))
        (show (1 - T.V m x) * (1 - T.V m x) = 1 - T.V m x from h2.one_sub)), ?_⟩
    have e : ((1 - T.V m x).submatrix (Equiv.sumComm (Fin m) (Fin m))
        (Equiv.sumComm (Fin m) (Fin m))).trace = (1 - T.V m x).trace :=
      Equiv.sum_comp (Equiv.sumComm (Fin m) (Fin m)) fun i => (1 - T.V m x) i i
    rw [e, trace_sub, trace_one, h3, Fintype.card_sum, Fintype.card_fin]
    push_cast; ring
  f := T.f
  compat m x v s t := by
    simp only [ContinuousMap.coe_mk, submatrix_mulVec_equiv, sub_mulVec, one_mulVec]
    have hσ : ∀ {k : ℕ} (w : Fin k ⊕ Fin k → ℝ) a b, snocSum w a b ∘ (Equiv.sumComm _ _).symm =
        snocSum (w ∘ (Equiv.sumComm _ _).symm) b a := fun w a b => by
      funext i; rcases i with i | i <;> rfl
    rw [hσ, T.compat]
    funext i
    rcases i with i | i <;> cases i using Fin.lastCases <;>
      simp only [snocSum, Equiv.sumComm_symm, Equiv.sumComm_apply, Function.comp_apply,
        Sum.swap_inl, Sum.swap_inr, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
        Fin.snoc_castSucc, sub_zero, sub_self]

/-- The Thom spectrum of a tower of bundles, as a sequential prespectrum: the spaces
`Thom(X_m; V_m)` based at `∞`, with structure maps
`I × Thom(X_m; V_m) → Σ Thom(X_m; V_m) → Thom(X_{m+1}; V_{m+1})`,
`(s, [x, v]) ↦ [f x, (v, 2s-1, 0)]`.

The source defines the Thom spectrum of a map `V : X → BO`.  Here `V` and the homotopy pullbacks
along `BO_m → BO` are replaced by an arbitrary tower, so this is the spectrum of the source only for
the tower of a map (`VirtualBundleTower.ofMap`).  The bundle at level `m` has rank `m + d`, which
makes the spectrum that of a virtual bundle of dimension `d`, and not of one of dimension `0`.

See more: freed-hopkins-reflection-positivity-invertible-phases, §6.1.4, unnumbered, via (6.10).
Catalogue: qt-def-thom-spectrum. -/
def thomSpectrum : Prespectrum.{u} where
  space m := (T.space m).right
  base m := (T.space m).pt
  structMap m := ⟨fun p => (T.structureMap m).right.hom (Quot.mk _ (p.2, p.1)),
    (T.structureMap m).right.hom.continuous.comp (continuous_quot_mk.comp continuous_swap)⟩
  structMap_zero m e := by
    have h : (T.structureMap m).right.hom (Quot.mk _ ((T.space m).pt, 0)) =
        (T.space (m + 1)).pt := ConcreteCategory.congr_hom (Under.w (T.structureMap m)) PUnit.unit
    exact (congrArg _ (Quot.sound ⟨.inr (.inl rfl), .inr (.inl rfl)⟩)).trans h
  structMap_one m e := by
    have h : (T.structureMap m).right.hom (Quot.mk _ ((T.space m).pt, 0)) =
        (T.space (m + 1)).pt := ConcreteCategory.congr_hom (Under.w (T.structureMap m)) PUnit.unit
    exact (congrArg _ (Quot.sound ⟨.inr (.inr rfl), .inr (.inl rfl)⟩)).trans h
  structMap_base m s := by
    have h : (T.structureMap m).right.hom (Quot.mk _ ((T.space m).pt, 0)) =
        (T.space (m + 1)).pt := ConcreteCategory.congr_hom (Under.w (T.structureMap m)) PUnit.unit
    exact (congrArg _ (Quot.sound (a := ((T.space m).pt, s)) (b := ((T.space m).pt, 0))
      ⟨.inl rfl, .inl rfl⟩)).trans h

end VirtualBundleTower

namespace Matrix

variable (ι : Type) [Fintype ι] [DecidableEq ι] {n : ℕ} {H : Type} [Group H]
  (ρ : H →* orthogonalGroup (Fin n) ℝ) (E : Type u) [TopologicalSpace E] [MulAction H E]

/-- The Borel model `X_{n,ι} = St_n(ℝ^ι) ×_H E`, `[A ρ(h), e] = [A, h e]`: for `E` a free
contractible `H`-space (`EH`), the pullback of `BH → BO_n` along `Gr_n(ℝ^ι) → BO_n`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p.56, prose, diagram (7.3).
Catalogue: qt-con-grassmannian-model-for-thom-spectra. -/
def StiefelBorel : Type u :=
  Quot fun a b : stiefel ι n × E => ∃ h : H, a.1.1 = b.1.1 * (ρ h : Matrix (Fin n) (Fin n) ℝ) ∧
    h • a.2 = b.2

/-- The quotient topology on `X_{n,ι}`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p.56, prose, diagram (7.3).
Catalogue: qt-con-grassmannian-model-for-thom-spectra. -/
instance : TopologicalSpace (StiefelBorel ι ρ E) := instTopologicalSpaceQuot

/-- The map `X_{n,ι} → Gr_n(ℝ^ι)`, `[A, e] ↦ A Aᵀ`, the projection onto the span of the frame.
See more: freed-hopkins-reflection-positivity-invertible-phases, p.56, prose, diagram (7.3).
Catalogue: qt-con-grassmannian-model-for-thom-spectra. -/
def StiefelBorel.proj : C(StiefelBorel ι ρ E, Matrix ι ι ℝ) :=
  ⟨Quot.lift (fun a => a.1.1 * a.1.1ᵀ) (by
      rintro ⟨⟨A, hA⟩, e⟩ ⟨⟨B, hB⟩, e'⟩ ⟨h, hAB, -⟩
      obtain rfl : A = B * (ρ h : Matrix (Fin n) (Fin n) ℝ) := hAB
      show B * (ρ h : Matrix (Fin n) (Fin n) ℝ) * (B * (ρ h : Matrix (Fin n) (Fin n) ℝ))ᵀ = B * Bᵀ
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ρ h : Matrix (Fin n) (Fin n) ℝ),
        (mem_orthogonalGroup_iff _ _).1 (ρ h).2, Matrix.one_mul]),
    continuous_quot_lift _ ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_fst).matrix_transpose)⟩

end Matrix
