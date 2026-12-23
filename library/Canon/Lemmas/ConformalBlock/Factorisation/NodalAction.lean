/-
The action of two copies of the Lie algebra at a node of a nodal curve.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Separation
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Mathlib.Algebra.Lie.Prod

/-!
# The action of `g × g` at a node

On a compact connected Riemann surface with marked points let `a ≠ b` be two further points, and
`N` the functions with poles at the marked points which vanish at `a` and `b`.  The functions
taking equal values at `a` and `b` are those of the curve with `a` and `b` identified.  The
quotient of the tensor product of modules of one level by the images of `N ⊗ g` is acted on by
`g × g`, through any two functions with values `(1, 0)` and `(0, 1)` at `(a, b)`, and it is finite
dimensional for integrable modules.  Its further quotient by the diagonal is the space of
coinvariants of the nodal curve.  This is the first half of the factorisation of conformal
blocks by Tsuchiya, Ueno and Yamada.

## Main definitions

* `CFT.IsSplitPair E c₁ c₂`: what makes two tuples act as orthogonal idempotents modulo `E`.
* `CFT.splitAction`: the Lie algebra map from `g × g`.
* `CFT.diagRelations`: the span of the images of the diagonal.

## Main results

* `CFT.map_mkQ_tupleRelations_sup_span`: the diagonal relations are the relations of `c₁ + c₂`.
* `CFT.InsertionData.isSplitPair_nodeExpansions`.
* `CFT.InsertionData.finite_quotient_tupleRelations_nodeExpansions`.
-/

open scoped TensorProduct Manifold
open Function LieAlgebra Submodule

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance] LieRing.ofAssociativeRing

namespace CFT

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))

/-- The image of a vector under a tuple of `E` is a relation. -/
theorem tupleAction_apply_mem_tupleRelations {E : Submodule ℂ (ι → LaurentSeries ℂ)}
    {c : ι → LaurentSeries ℂ} (hc : c ∈ E) (x : g) (v : ⨂[ℂ] i, H i) :
    tupleAction ρ c x v ∈ tupleRelations ρ E :=
  subset_span ⟨c, hc, x, v, rfl⟩

/-- More tuples, more relations. -/
theorem tupleRelations_mono {E F : Submodule ℂ (ι → LaurentSeries ℂ)} (h : E ≤ F) :
    tupleRelations ρ E ≤ tupleRelations ρ F :=
  span_mono fun _ ⟨c, hc, r⟩ => ⟨c, h hc, r⟩

/-- The relations of a sum of spaces of tuples. -/
theorem tupleRelations_sup (E F : Submodule ℂ (ι → LaurentSeries ℂ)) :
    tupleRelations ρ (E ⊔ F) = tupleRelations ρ E ⊔ tupleRelations ρ F := by
  refine le_antisymm (span_le.2 ?_)
    (sup_le (tupleRelations_mono ρ le_sup_left) (tupleRelations_mono ρ le_sup_right))
  rintro _ ⟨c, hc, x, v, rfl⟩
  obtain ⟨d, hd, e, he, rfl⟩ := mem_sup.1 hc
  simp only [map_add, LinearMap.add_apply, SetLike.mem_coe]
  exact add_mem_sup (tupleAction_apply_mem_tupleRelations ρ hd x v)
    (tupleAction_apply_mem_tupleRelations ρ he x v)

/-- The relations of the multiples of one tuple. -/
theorem tupleRelations_span_singleton (c : ι → LaurentSeries ℂ) :
    tupleRelations ρ (ℂ ∙ c) = ⨆ x, LinearMap.range (tupleAction ρ c x) := by
  refine le_antisymm (span_le.2 ?_) (iSup_le fun x => ?_)
  · rintro _ ⟨_, hd, x, v, rfl⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hd
    simp only [map_smul, LinearMap.smul_apply, SetLike.mem_coe]
    exact Submodule.smul_mem _ r (mem_iSup_of_mem x ⟨v, rfl⟩)
  · rintro _ ⟨v, rfl⟩
    exact tupleAction_apply_mem_tupleRelations ρ (mem_span_singleton_self c) x v

/-- The sum of the residue pairings over the points. -/
def tuplePairing (c d : ι → LaurentSeries ℂ) : ℂ :=
  ∑ i, LaurentSeries.residuePairing ℂ (c i) (d i)

omit [DecidableEq ι] in
/-- The sum of the residue pairings over the points, written out. -/
theorem tuplePairing_def (c d : ι → LaurentSeries ℂ) :
    tuplePairing c d = ∑ i, LaurentSeries.residuePairing ℂ (c i) (d i) := rfl

/-- A tuple normalising `E` and without residues against it preserves the relations of `E`. -/
theorem tupleAction_mem_tupleRelations {E : Submodule ℂ (ι → LaurentSeries ℂ)}
    {c : ι → LaurentSeries ℂ} (hmul : ∀ d ∈ E, c * d ∈ E) (hres : ∀ d ∈ E, tuplePairing c d = 0)
    (x : g) {w : ⨂[ℂ] i, H i} (hw : w ∈ tupleRelations ρ E) :
    tupleAction ρ c x w ∈ tupleRelations ρ E := by
  suffices tupleRelations ρ E ≤ (tupleRelations ρ E).comap (tupleAction ρ c x) from this hw
  refine span_le.2 ?_
  rintro _ ⟨d, hd, y, v, rfl⟩
  have h := LinearMap.congr_fun (Propagation.tupleAction_comm ρ c d x y) v
  rw [← tuplePairing_def, hres d hd, mul_zero, zero_mul, zero_smul, add_zero, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at h
  rw [SetLike.mem_coe, mem_comap, h]
  exact add_mem (tupleAction_apply_mem_tupleRelations ρ (hmul d hd) _ v)
    (tupleAction_apply_mem_tupleRelations ρ hd _ _)

/-- Two tuples which normalise `E`, are orthogonal idempotents modulo it and have no residues
against it or each other. -/
structure IsSplitPair (E : Submodule ℂ (ι → LaurentSeries ℂ)) (c₁ c₂ : ι → LaurentSeries ℂ) :
    Prop where
  mul_mem_fst : ∀ d ∈ E, c₁ * d ∈ E
  mul_mem_snd : ∀ d ∈ E, c₂ * d ∈ E
  pairing_fst : ∀ d ∈ E, tuplePairing c₁ d = 0
  pairing_snd : ∀ d ∈ E, tuplePairing c₂ d = 0
  sq_fst : c₁ * c₁ - c₁ ∈ E
  sq_snd : c₂ * c₂ - c₂ ∈ E
  mul_mem : c₁ * c₂ ∈ E
  pairing_fst_fst : tuplePairing c₁ c₁ = 0
  pairing_snd_snd : tuplePairing c₂ c₂ = 0
  pairing_fst_snd : tuplePairing c₁ c₂ = 0
  pairing_snd_fst : tuplePairing c₂ c₁ = 0

variable {E : Submodule ℂ (ι → LaurentSeries ℂ)} {c₁ c₂ : ι → LaurentSeries ℂ}
  (h : IsSplitPair E c₁ c₂)

/-- Two copies of `g` acting on the tensor product through the two tuples. -/
def pairAction (c₁ c₂ : ι → LaurentSeries ℂ) : g × g →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, H i) :=
  (tupleAction ρ c₁).coprod (tupleAction ρ c₂)

variable {ρ}

/-- The two copies of `g`, written out. -/
theorem pairAction_apply (x : g × g) :
    pairAction ρ c₁ c₂ x = tupleAction ρ c₁ x.1 + tupleAction ρ c₂ x.2 := rfl

include h in
/-- The two copies of `g` preserve the relations. -/
theorem IsSplitPair.pairAction_mem_compatibleMaps (x : g × g) :
    pairAction ρ c₁ c₂ x ∈ compatibleMaps (tupleRelations ρ E) (tupleRelations ρ E) :=
  fun w hw => by
    rw [mem_comap, pairAction_apply, LinearMap.add_apply]
    exact add_mem (tupleAction_mem_tupleRelations ρ h.mul_mem_fst h.pairing_fst _ hw)
      (tupleAction_mem_tupleRelations ρ h.mul_mem_snd h.pairing_snd _ hw)

include h in
/-- Modulo the relations the two copies of `g` bracket componentwise. -/
theorem IsSplitPair.pairAction_lie_sub_mem (x y : g × g) (w : ⨂[ℂ] i, H i) :
    (pairAction ρ c₁ c₂ x * pairAction ρ c₁ c₂ y - pairAction ρ c₁ c₂ y * pairAction ρ c₁ c₂ x -
      pairAction ρ c₁ c₂ ⁅x, y⁆) w ∈ tupleRelations ρ E := by
  have key : pairAction ρ c₁ c₂ x * pairAction ρ c₁ c₂ y -
      pairAction ρ c₁ c₂ y * pairAction ρ c₁ c₂ x - pairAction ρ c₁ c₂ ⁅x, y⁆ =
      tupleAction ρ (c₁ * c₁ - c₁) ⁅x.1, y.1⁆ + tupleAction ρ (c₁ * c₂) ⁅x.1, y.2⁆ +
        tupleAction ρ (c₁ * c₂) ⁅x.2, y.1⁆ + tupleAction ρ (c₂ * c₂ - c₂) ⁅x.2, y.2⁆ := by
    have h11 := Propagation.tupleAction_comm ρ c₁ c₁ x.1 y.1
    have h12 := Propagation.tupleAction_comm ρ c₁ c₂ x.1 y.2
    have h21 := Propagation.tupleAction_comm ρ c₂ c₁ x.2 y.1
    have h22 := Propagation.tupleAction_comm ρ c₂ c₂ x.2 y.2
    simp only [← tuplePairing_def, h.pairing_fst_fst, h.pairing_fst_snd, h.pairing_snd_fst,
      h.pairing_snd_snd, mul_zero, zero_mul, zero_smul, add_zero, mul_comm c₂ c₁]
      at h11 h12 h21 h22
    simp only [map_sub, LinearMap.sub_apply, ← h11, ← h12, ← h21, ← h22, pairAction_apply,
      LieAlgebra.Prod.bracket_apply]
    noncomm_ring
  rw [key]
  simp only [LinearMap.add_apply]
  exact add_mem (add_mem (add_mem (tupleAction_apply_mem_tupleRelations ρ h.sq_fst _ w)
    (tupleAction_apply_mem_tupleRelations ρ h.mul_mem _ w))
    (tupleAction_apply_mem_tupleRelations ρ h.mul_mem _ w))
    (tupleAction_apply_mem_tupleRelations ρ h.sq_snd _ w)

variable (ρ)

/-- The action of `g × g` on the quotient by the relations of `E`. -/
def splitAction : g × g →ₗ⁅ℂ⁆ Module.End ℂ ((⨂[ℂ] i, H i) ⧸ tupleRelations ρ E) where
  toLinearMap := (mapQLinear (tupleRelations ρ E) (tupleRelations ρ E)).comp
    ((pairAction ρ c₁ c₂).codRestrict _ h.pairAction_mem_compatibleMaps)
  map_lie' {x y} := by
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with
    | _ w =>
      rw [LieRing.of_associative_ring_bracket]
      refine ((Submodule.Quotient.eq (tupleRelations ρ E)).2 ?_).symm
      have hw := h.pairAction_lie_sub_mem (ρ := ρ) x y w
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at hw
      exact hw

/-- The action on a class. -/
theorem splitAction_mk (x : g × g) (w : ⨂[ℂ] i, H i) :
    splitAction ρ h x (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (tupleAction ρ c₁ x.1 w + tupleAction ρ c₂ x.2 w) := rfl

/-- A tuple congruent to `s c₁ + t c₂` acts through `(s • x, t • x)`. -/
theorem mk_tupleAction_eq_splitAction {d : ι → LaurentSeries ℂ} {s t : ℂ}
    (hd : d - (s • c₁ + t • c₂) ∈ E) (x : g) (w : ⨂[ℂ] i, H i) :
    (Submodule.Quotient.mk (tupleAction ρ d x w) : (⨂[ℂ] i, H i) ⧸ tupleRelations ρ E) =
      splitAction ρ h (s • x, t • x) (Submodule.Quotient.mk w) := by
  rw [splitAction_mk, Submodule.Quotient.eq]
  have := tupleAction_apply_mem_tupleRelations ρ hd x w
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply] at this ⊢
  exact this

/-- The span of the images of the diagonal of an action of two copies of `g`. -/
def diagRelations {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (A : g × g →ₗ⁅ℂ⁆ Module.End ℂ Q) : Submodule ℂ Q :=
  ⨆ x : g, LinearMap.range (A (x, x))

/-- The diagonal relations are the relations of the tuples in `E` and `c₁ + c₂`. -/
theorem map_mkQ_tupleRelations_sup_span :
    (tupleRelations ρ (E ⊔ ℂ ∙ (c₁ + c₂))).map (tupleRelations ρ E).mkQ =
      diagRelations (splitAction ρ h) := by
  rw [tupleRelations_sup, Submodule.map_sup, mkQ_map_self, bot_sup_eq,
    tupleRelations_span_singleton, Submodule.map_iSup]
  refine iSup_congr fun x => ?_
  rw [← LinearMap.range_comp, show (tupleRelations ρ E).mkQ ∘ₗ tupleAction ρ (c₁ + c₂) x =
      (splitAction ρ h (x, x)) ∘ₗ (tupleRelations ρ E).mkQ from LinearMap.ext fun w => by
    simp [splitAction_mk], LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ _)]

namespace InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] [Nonempty ι] (P : InsertionData X ι) {a b : X}

omit [DecidableEq ι] in
/-- Functions with values `(1, 0)` and `(0, 1)` at two points split the functions vanishing at
both; the constants are congruent to their sum. -/
theorem isSplitPair_nodeExpansions (hab : a ≠ b) (ha : a ∉ Set.range P.point)
    (hb : b ∉ Set.range P.point) :
    ∃ c₁ c₂, IsSplitPair (P.nodeExpansions a b) c₁ c₂ ∧
      P.nodeExpansions a b ⊔ ℂ ∙ (c₁ + c₂) = P.nodeExpansions a b ⊔ ℂ ∙ 1 ∧
      ∀ d ∈ P.expansions, ∃ s t : ℂ, d - (s • c₁ + t • c₂) ∈ P.nodeExpansions a b := by
  obtain ⟨c₁, c₂, h₁, h₂, hsum, hs₁, hs₂, h₁₂, hdec⟩ := P.exists_idempotents hab ha hb
  have hres : ∀ {c d}, c ∈ P.expansions → d ∈ P.expansions → tuplePairing c d = 0 :=
    fun hc hd => P.sum_residuePairing_eq_zero hc hd
  have hle := P.nodeExpansions_le_expansions a b
  refine ⟨c₁, c₂, ⟨fun d hd => P.mul_mem_nodeExpansions h₁ hd,
    fun d hd => P.mul_mem_nodeExpansions h₂ hd, fun d hd => hres h₁ (hle hd),
    fun d hd => hres h₂ (hle hd), hs₁, hs₂, h₁₂, hres h₁ h₁, hres h₂ h₂, hres h₁ h₂, hres h₂ h₁⟩,
    le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_), hdec⟩ <;>
    rw [span_singleton_le_iff_mem]
  · rw [show c₁ + c₂ = (c₁ + c₂ - 1) + 1 from (sub_add_cancel _ _).symm]
    exact add_mem_sup hsum (mem_span_singleton_self _)
  · rw [show (1 : ι → LaurentSeries ℂ) = -(c₁ + c₂ - 1) + (c₁ + c₂) from (neg_add_eq_sub _ _).trans
      (sub_sub_cancel _ _) |>.symm]
    exact add_mem_sup (neg_mem hsum) (mem_span_singleton_self _)

omit [Fintype ι] [DecidableEq ι] [CompactSpace X] [ConnectedSpace X] [Nonempty ι] in
/-- The functions vanishing at the two points and the constants are the functions of the nodal
curve: those with equal values at the two points. -/
theorem mem_nodeExpansions_sup_span_one {d : ι → LaurentSeries ℂ} :
    d ∈ P.nodeExpansions a b ⊔ ℂ ∙ 1 ↔
      ∃ f : X → ℂ, (∀ p ∉ Set.range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) ∧
        (∀ i, (d i).IsExpansionAtZero (f ∘ (P.coord i).symm)) ∧ f a = f b := by
  constructor
  · intro hd
    obtain ⟨e, ⟨f, hf, he, hfa, hfb⟩, u, hu, rfl⟩ := mem_sup.1 hd
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    exact ⟨f + r • 1, fun p hp => (hf p hp).add (mdifferentiableAt_const.const_smul r),
      fun i => (he i).add_series ((P.isExpansionAtZero_one i).smul_series r), by simp [hfa, hfb]⟩
  · rintro ⟨f, hf, hd, hfab⟩
    rw [show d = (d + (-f a) • 1) + f a • 1 by module]
    refine add_mem_sup ⟨f + (-f a) • 1, fun p hp => (hf p hp).add
      (mdifferentiableAt_const.const_smul _),
      fun i => (hd i).add_series ((P.isExpansionAtZero_one i).smul_series _), by simp, by simp [hfab]⟩
      (smul_mem _ _ (mem_span_singleton_self _))

/-- The quotient by the functions vanishing at two further points is finite-dimensional, for
modules generated by finite-dimensional subspaces stable under the loops without poles on which
the polar loops of spanning elements act locally nilpotently. -/
theorem finite_quotient_tupleRelations_nodeExpansions [Module.Finite ℂ g]
    (hab : a ≠ b) (ha : a ∉ Set.range P.point) (hb : b ∉ Set.range P.point)
    {V : ∀ i, Submodule ℂ (H i)} (hV : ∀ i, (V i).FG)
    (hstab : ∀ i, ∀ c : LaurentSeries ℂ, (∀ n < 0, c.coeff n = 0) → ∀ x : g, ∀ v ∈ V i,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ V i)
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {Nil : Set g} (hspan : span ℂ Nil = ⊤)
    (hnil : ∀ i, ∀ x ∈ Nil, ∀ (n : ℕ) (v : H i), ∃ k,
      ((ρ i).toLieHom (AffineLaurent.loop hκ hκs
        (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℂ) ⊗ₜ x)) ^ k) v = 0) :
    Module.Finite ℂ ((⨂[ℂ] i, H i) ⧸ tupleRelations ρ (P.nodeExpansions a b)) := by
  have := P.finite_quotient_nodeExpansions_sup_powerTuples hab ha hb
  obtain ⟨U, hU, htop⟩ := exists_fg_sup_tupleRelations_eq_top ρ (E := P.nodeExpansions a b)
    hV hstab hgen hspan hnil
  have : Module.Finite ℂ U := Module.Finite.iff_fg.2 hU
  refine Module.Finite.of_surjective ((tupleRelations ρ _).mkQ.comp U.subtype) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, range_subtype]
  have h := congrArg (Submodule.map (tupleRelations ρ (P.nodeExpansions a b)).mkQ) htop
  rwa [Submodule.map_sup, mkQ_map_self, bot_sup_eq, Submodule.map_top, range_mkQ] at h

end InsertionData

end CFT
