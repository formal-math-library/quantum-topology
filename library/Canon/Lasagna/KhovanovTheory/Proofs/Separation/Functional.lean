/-
A functional on the cabled homology of a knot whose cables have a top line of height one.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.RowMaps
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TopLine
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TubeSign
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.UnknotClasses
import Canon.Lasagna.SphereProduct.Proofs.Shapes.AnnulusDots

/-!
# Survival in the cabled homology

Let the cables of class `±1` of a framed knot have a top line one above the number `n` of strands,
carried onto that of the next cable by the dotted annulus, and let the tube relations hold.  Then
all braids fix these lines.  Normalise functionals on the lines along the dotted annuli; after
the difference of the sums of the dots of the two directions they respect all the relators on the
classes of bidegree `(0, n - 1)`.

## Main results

* `Lasagna.CabledHomology.cableClass_ne_zero`: a class of one strand of bidegree `(0, 0)` whose
  dot is not zero survives in the cabled homology.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- The dots on the strands directed like the knot less those on the others. -/
def Theory.signedDotSum (A : Theory.{0} F 2) (T : Knot.Tube L)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    Module.End F (⨁ d, A.space (cable T k) d) :=
  A.dotSum T k 0 true x - A.dotSum T k 0 false x

/-- The signed sum of dots raises the quantum degree by `2`. -/
theorem Theory.signedDotSum_mem_range (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    A.signedDotSum T x k (DirectSum.lof F _ (fun d => A.space (cable T k) d) d v) ∈
      LinearMap.range (DirectSum.lof F _ (fun d => A.space (cable T k) d) (d + (0, 2))) := by
  simp only [Theory.signedDotSum, Theory.dotSum, LinearMap.sub_apply, LinearMap.sum_apply]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ => ?_)
    (Submodule.sum_mem _ fun a _ => ?_) <;>
  · split_ifs
    · exact Theory.strandDot_lof_mem_range a x d v
    · exact zero_mem _

/-- The difference of the sums of dots passes through a bare annulus. -/
theorem Theory.signedDotSum_comp_bareMap (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    A.signedDotSum T x (addPair k 0) ∘ₗ A.bareMap T k 0 =
      A.bareMap T k 0 ∘ₗ A.signedDotSum T x k := by
  simp only [Theory.signedDotSum, LinearMap.sub_comp, LinearMap.comp_sub,
    A.dotSum_comp_bareMap 0 0 _ Even.zero x,
    A.strandDot_born_comp_bareMap k _ Even.zero x]
  abel

/-- The difference of the sums of dots passes through a dotted annulus. -/
theorem Theory.signedDotSum_dottedBareMap (k : (Fin 1 → ℕ) × (Fin 1 → ℕ))
    (v : ⨁ d, A.space (cable T k) d) :
    A.signedDotSum T x (addPair k 0) (A.dottedBareMap T x k v) =
      A.dottedBareMap T x k (A.signedDotSum T x k v) := by
  have hc : Commute (A.signedDotSum T x (addPair k 0)) (A.strandDot T (Strand.newPos k 0) x) :=
    (A.commute_dotSum 0 true Even.zero x _).sub_left (A.commute_dotSum 0 false Even.zero x _)
  exact (LinearMap.congr_fun hc.eq _).trans
    (congrArg (A.strandDot T (Strand.newPos k 0) x)
      (LinearMap.congr_fun (A.signedDotSum_comp_bareMap k) v))

/-- The sums of dots commute with the maps of braids when the action factors. -/
theorem Theory.totalMap_signedDotSum (hfac : A.FactorsThroughSymmetricGroups T k)
    {b : CableBraid k} {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    (v : ⨁ d, A.space (cable T k) d) :
    A.totalMap E (A.signedDotSum T x k v) = A.signedDotSum T x k (A.totalMap E v) := by
  obtain ⟨b', E', hb', hE', hdot⟩ := A.exists_braid_strandDot (T := T) b.perm
  rw [Theory.totalMap_eq_of_perm hfac hE hE' hb'.symm]
  have he : ∀ side, A.totalMap E' (A.dotSum T k 0 side x v) =
      A.dotSum T k 0 side x (A.totalMap E' v) := fun side => by
    simp only [Theory.dotSum, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv b.perm.onStrands _ _ fun a => ?_
    rw [(BraidShell.onStrands_fst b.perm a).1, CablePerm.direction_onStrands b.perm a]
    split_ifs
    · exact LinearMap.congr_fun (hdot a Even.zero x) v
    · exact map_zero _
  simp only [Theory.signedDotSum, LinearMap.sub_apply, map_sub, he]

/-- The braids of a single strand have the identity map. -/
theorem Theory.totalMap_eq_id_of_subsingleton (hfac : A.FactorsThroughSymmetricGroups T k)
    (hk : Subsingleton (CablePerm k)) {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) :
    A.totalMap E = LinearMap.id := by
  obtain ⟨act, hact⟩ := hfac
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of, Theory.totalMap_of,
    hact b E hE d v, hk.elim b.perm 1, map_one]
  simp

/-- Two single strands of one class have the same copies. -/
theorem Multiplicity.eq_of_cableSize_eq_one {α : Fin 1 → ℤ} {l l' : Multiplicity α}
    (h : cableSize l.1 = 1) (h' : cableSize l'.1 = 1) : l = l' := by
  have hl := l.2 0
  have hl' := l'.2 0
  simp only [cableSize] at h h'
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    omega

namespace Theory.IsTopLine

variable {α : Fin 1 → ℤ} {c : ℤ}

/-- The line is carried onto the next one without loss. -/
theorem dottedBareMap_ne_zero (hline : A.IsTopLine T x α c) (l : Multiplicity α)
    {e : ⨁ d, A.space (cable T l.1) d} (he : e ∈ A.cableRow T l.1 (cableSize l.1 + c))
    (he0 : e ≠ 0) : A.dottedBareMap T x l.1 e ≠ 0 := fun h0 => by
  refine hline.ne_bot (l.addPair 0) (eq_bot_iff.2 fun y hy => ?_)
  change y ∈ A.cableRow T (addPair l.1 0) (cableSize (addPair l.1 0) + c) at hy
  rw [cableSize_addPair] at hy
  obtain ⟨w, hw, rfl⟩ := hline.le_map l hy
  obtain ⟨s, rfl⟩ := hline.exists_smul l e he he0 w hw
  rw [map_smul, h0, smul_zero]
  exact zero_mem _

/-- Generators of the lines of height one that the dotted annuli carry onto each other. -/
theorem exists_generators (hα : α 0 = 1 ∨ α 0 = -1)
    (hline : A.IsTopLine T x α 1) :
    ∃ e : ∀ l : Multiplicity α, ⨁ d, A.space (cable T l.1) d,
      ∀ l, e l ∈ A.cableRow T l.1 (cableSize l.1 + 1) ∧ e l ≠ 0 ∧
        e (l.addPair 0) = A.dottedBareMap T x l.1 (e l) := by
  classical
  have hsingle : ∃ k₀ : Multiplicity α, cableSize k₀.1 = 1 := by
    refine ⟨⟨(fun _ => (α 0).toNat, fun _ => (-α 0).toNat), fun i => ?_⟩, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only
      omega
    · rcases hα with h | h <;> simp [cableSize, h]
  obtain ⟨k₀, hk₀⟩ := hsingle
  obtain ⟨e₀, he₀, he₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hline.ne_bot k₀)
  let step : (Σ l : Multiplicity α, ⨁ d, A.space (cable T l.1) d) →
      Σ l : Multiplicity α, ⨁ d, A.space (cable T l.1) d :=
    fun s => ⟨s.1.addPair 0, A.dottedBareMap T x s.1 s.2⟩
  have hseq : ∀ t, cableSize (step^[t] ⟨k₀, e₀⟩).1.1 = 1 + 2 * t ∧
      (step^[t] ⟨k₀, e₀⟩).2 ∈ A.cableRow T (step^[t] ⟨k₀, e₀⟩).1.1 (2 * t + 2) ∧
        (step^[t] ⟨k₀, e₀⟩).2 ≠ 0 := fun t => by
    induction t with
    | zero =>
      refine ⟨by simpa using hk₀, ?_, he₀0⟩
      rw [show 2 * ((0 : ℕ) : ℤ) + 2 = cableSize k₀.1 + 1 by omega]
      exact he₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, hline.dottedBareMap_ne_zero _ ?_ ih.2.2⟩
      · show cableSize (addPair _ 0) = _
        rw [cableSize_addPair, ih.1]
        push_cast
        ring
      · rw [show (2 * ((t + 1 : ℕ) : ℤ) + 2) = 2 * (t : ℤ) + 2 + 2 by push_cast; ring]
        exact Theory.strandDot_mem_cableRow _ x (Theory.bareMap_mem_cableRow ih.2.1)
      · rw [ih.1, show (1 + 2 * (t : ℤ) + 1) = 2 * t + 2 by ring]
        exact ih.2.1
  have hreach : ∀ (n : ℕ) (l : Multiplicity α), cableSize l.1 ≤ n →
      ∃ e, ∃ t, step^[t] ⟨k₀, e₀⟩ = ⟨l, e⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl
      rcases cableSize_eq_one_or hα l with h | ⟨l', rfl⟩
      · obtain rfl := Multiplicity.eq_of_cableSize_eq_one h hk₀
        exact ⟨e₀, 0, rfl⟩
      · change cableSize (addPair l'.1 0) ≤ _ at hl
        rw [cableSize_addPair] at hl
        have h0 : 0 ≤ cableSize l'.1 := add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        obtain ⟨e, t, ht⟩ := ih (cableSize l'.1).toNat (by omega) l' (Int.self_le_toNat _)
        exact ⟨A.dottedBareMap T x l'.1 e, t + 1, by rw [Function.iterate_succ_apply', ht]⟩
  choose e he using fun l => hreach (cableSize l.1).toNat l (Int.self_le_toNat _)
  refine ⟨e, fun l => ?_⟩
  obtain ⟨t, ht⟩ := he l
  have h₁ := hseq t
  rw [ht] at h₁
  refine ⟨?_, h₁.2.2, ?_⟩
  · rw [h₁.1, show (1 + 2 * (t : ℤ) + 1) = 2 * t + 2 by ring]
    exact h₁.2.1
  · obtain ⟨t', ht'⟩ := he (l.addPair 0)
    have h₂ := (hseq t').1
    rw [ht'] at h₂
    change cableSize (addPair l.1 0) = _ at h₂
    rw [cableSize_addPair, h₁.1] at h₂
    obtain rfl : t' = t + 1 := by omega
    rw [Function.iterate_succ_apply', ht] at ht'
    exact (eq_of_heq (Sigma.mk.inj_iff.1 ht').2).symm

/-- The dot on every strand reaches the line of height one. -/
theorem exists_strandDot_ne_zero (hα : α 0 = 1 ∨ α 0 = -1)
    (hline : A.IsTopLine T x α 1) (n : ℕ) :
    ∀ l : Multiplicity α, cableSize l.1 ≤ n → ∀ a : Strand l.1,
      ∃ w ∈ A.cableRow T l.1 (cableSize l.1 - 1), A.strandDot T a x w ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl a
    rcases cableSize_eq_one_or hα l with h | ⟨l', rfl⟩
    · rw [h]
      exact hline.exists_dot_ne_zero l h a
    obtain ⟨k, hk⟩ := l'
    change Strand (addPair k 0) at a
    change cableSize (addPair k 0) ≤ _ at hl
    show ∃ w ∈ A.cableRow T (addPair k 0) (cableSize (addPair k 0) - 1),
      A.strandDot T a x w ≠ 0
    rw [cableSize_addPair] at hl ⊢
    have h0 : 0 ≤ cableSize k := add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨w, hw, hw0⟩ := ih (cableSize k).toNat (by omega) ⟨k, hk⟩ (Int.self_le_toNat _) a
      refine ⟨A.dottedBareMap T x k w, ?_, fun h => ?_⟩
      · rw [show cableSize k + 2 - 1 = cableSize k - 1 + 2 by ring]
        exact Theory.strandDot_mem_cableRow _ x (Theory.bareMap_mem_cableRow hw)
      · refine hline.dottedBareMap_ne_zero ⟨k, hk⟩ ?_ hw0 ?_
        · rw [show cableSize k + 1 = cableSize k - 1 + 2 by ring]
          exact Theory.strandDot_mem_cableRow a x hw
        · exact (congrArg (A.strandDot T (Strand.newPos k 0) x)
            (LinearMap.congr_fun (A.bareMap_comp_strandDot 0 a Even.zero x) w)).trans
            ((LinearMap.congr_fun (A.strandDot_comm _ _ Even.zero x) _).trans h)
    · obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hline.ne_bot ⟨k, hk⟩)
      refine ⟨A.bareMap T k 0 e, ?_, fun h => hline.dottedBareMap_ne_zero ⟨k, hk⟩ he he0 ?_⟩
      · rw [show cableSize k + 2 - 1 = cableSize k + 1 by ring]
        exact Theory.bareMap_mem_cableRow he
      · exact (LinearMap.congr_fun (A.strandDot_born_comp_bareMap k b Even.zero x) e).symm.trans h

/-- **All braids fix the lines of height one.** -/
theorem totalMap_eq_self [CharZero F] (hA : A.IsKhRTwo) (hα : α 0 = 1 ∨ α 0 = -1)
    (hline : A.IsTopLine T x α 1) (hfac : ∀ l, A.FactorsThroughSymmetricGroups T l)
    (htube : ∀ l : Multiplicity α, A.TubeRelation T l.1 x) (l : Multiplicity α)
    {b : CableBraid l.1} {E : Diagram (fun _ : Unit => cable T l.1) (cable T l.1)}
    (hE : E.IsBraid T b) {y : ⨁ d, A.space (cable T l.1) d}
    (hy : y ∈ A.cableRow T l.1 (cableSize l.1 + 1)) : A.totalMap E y = y := by
  rcases cableSize_eq_one_or hα l with h | ⟨l', rfl⟩
  · have hsub : Subsingleton (CablePerm l.1) := by
      have hone : ∀ i : Fin 1, l.1.1 i ≤ 1 ∧ l.1.2 i ≤ 1 := fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [cableSize] at h
        omega
      refine ⟨fun p q => funext fun i => ?_⟩
      have := Fin.subsingleton_iff_le_one.2 (hone i).1
      have := Fin.subsingleton_iff_le_one.2 (hone i).2
      exact Subsingleton.elim _ _
    rw [Theory.totalMap_eq_id_of_subsingleton (hfac _) hsub hE]
    rfl
  obtain ⟨k, hk⟩ := l'
  change CableBraid (addPair k 0) at b
  change y ∈ A.cableRow T (addPair k 0) (cableSize (addPair k 0) + 1) at hy
  rw [cableSize_addPair] at hy
  obtain ⟨u, hu, rfl⟩ := hline.le_map ⟨k, hk⟩ hy
  refine A.totalMap_eq_self_of_mem_top Even.zero
    (fun l a => A.strandDot_strandDot hA.hasUnlinkValues a x x) hfac (htube ⟨k, hk⟩)
    (fun a => ?_) (fun a => ?_) hE
  · have hmem := Theory.strandDot_mem_cableRow a x hu
    rw [hline.row_eq_bot ⟨k, hk⟩ _ (lt_add_of_pos_right _ two_pos)] at hmem
    exact hmem
  · obtain ⟨w, hw, hw0⟩ := exists_strandDot_ne_zero hα hline (cableSize k).toNat ⟨k, hk⟩
      (Int.self_le_toNat _) a
    refine ⟨w, hline.dottedBareMap_ne_zero ⟨k, hk⟩ ?_ hw0⟩
    rw [show cableSize k + 1 = cableSize k - 1 + 2 by ring]
    exact Theory.strandDot_mem_cableRow a x hw

end Theory.IsTopLine

/-- The pairing with `f` after the signed sum of dots, on the classes one below the number of
strands in degree `0`. -/
def Theory.dotPairing (A : Theory.{0} F 2) (T : Knot.Tube L)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) (k : (Fin 1 → ℕ) × (Fin 1 → ℕ))
    (f : (⨁ d, A.space (cable T k) d) →ₗ[F] F) : (⨁ d, A.space (cable T k) d) →ₗ[F] F :=
  DirectSum.toModule F (ℤ × ℤ) _ fun d => if d = (0, cableSize k - 1) then
    f ∘ₗ A.signedDotSum T x k ∘ₗ DirectSum.lof F _ (fun d => A.space (cable T k) d) d
  else 0

theorem Theory.dotPairing_lof (f : (⨁ d, A.space (cable T k) d) →ₗ[F] F) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    A.dotPairing T x k f (DirectSum.lof F _ (fun d => A.space (cable T k) d) d v) =
      if d = (0, cableSize k - 1) then
        f (A.signedDotSum T x k (DirectSum.lof F _ (fun d => A.space (cable T k) d) d v))
      else 0 := by
  simp only [Theory.dotPairing, DirectSum.toModule_lof]
  split_ifs <;> rfl

/-- The signed sum of dots maps the paired classes to the line of height one. -/
theorem Theory.signedDotSum_mem_line
    (v : A.space (cable T k) (0, cableSize k - 1)) :
    A.signedDotSum T x k (DirectSum.lof F _ (fun d => A.space (cable T k) d) _ v) ∈
      A.cableRow T k (cableSize k + 1) := by
  have h := Theory.signedDotSum_mem_range (x := x) _ v
  rwa [Prod.mk_add_mk, zero_add, show cableSize k - 1 + 2 = cableSize k + 1 by ring] at h

/-- A pairing with a functional fixed by the braids on the line is fixed by the braids. -/
theorem Theory.dotPairing_comp_totalMap
    (hfac : A.FactorsThroughSymmetricGroups T k)
    {f : (⨁ d, A.space (cable T k) d) →ₗ[F] F} {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    (hfix : ∀ y ∈ A.cableRow T k (cableSize k + 1), A.totalMap E y = y) :
    A.dotPairing T x k f ∘ₗ A.totalMap E = A.dotPairing T x k f := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ := Theory.totalMap_lof_mem_range (A := A) hE d v
  simp only [LinearMap.comp_apply]
  rw [← hw, Theory.dotPairing_lof, Theory.dotPairing_lof, hw]
  split_ifs with hd
  · subst hd
    rw [← Theory.totalMap_signedDotSum hfac hE, hfix _ (Theory.signedDotSum_mem_line v)]
  · rfl

/-- The pairings vanish on the bare annuli when nothing lies above the lines. -/
theorem Theory.dotPairing_comp_bareMap
    (f : (⨁ d, A.space (cable T (addPair k 0)) d) →ₗ[F] F)
    (hbot : A.cableRow T k (cableSize k + 3) = ⊥) :
    A.dotPairing T x (addPair k 0) f ∘ₗ A.bareMap T k 0 = 0 := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ := Theory.bareMap_lof_mem_range (A := A) (T := T) (k := k) (i := 0) d v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [← hw, Theory.dotPairing_lof, hw]
  split_ifs with hd
  · obtain rfl : d = (0, cableSize k + 1) := hd.trans (by rw [cableSize_addPair]; ring_nf)
    have h0 := A.signedDotSum_mem_range (x := x) _ v
    rw [Prod.mk_add_mk, zero_add, show cableSize k + 1 + 2 = cableSize k + 3 by ring] at h0
    change _ ∈ A.cableRow T k _ at h0
    rw [hbot, Submodule.mem_bot] at h0
    rw [← LinearMap.comp_apply (A.signedDotSum T x _), A.signedDotSum_comp_bareMap,
      LinearMap.comp_apply, h0, map_zero, map_zero]
  · rfl

/-- The pairings agree along a dotted annulus when their functionals agree on the line. -/
theorem Theory.dotPairing_comp_dottedBareMap
    {f : (⨁ d, A.space (cable T (addPair k 0)) d) →ₗ[F] F}
    {g : (⨁ d, A.space (cable T k) d) →ₗ[F] F}
    (hfg : ∀ y ∈ A.cableRow T k (cableSize k + 1), f (A.dottedBareMap T x k y) = g y) :
    A.dotPairing T x (addPair k 0) f ∘ₗ A.dottedBareMap T x k = A.dotPairing T x k g := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  obtain ⟨u, hu⟩ := Theory.bareMap_lof_mem_range (A := A) (T := T) (k := k) (i := 0) d v
  obtain ⟨w, hw⟩ := Theory.strandDot_lof_mem_range (T := T) (A := A) (Strand.newPos k 0) x d u
  rw [hu] at hw
  show A.dotPairing T x (addPair k 0) f (A.strandDot T (Strand.newPos k 0) x
    (A.bareMap T k 0 (DirectSum.lof F _ (fun d => A.space (cable T k) d) d v))) = _
  rw [← hw, LinearMap.comp_apply, Theory.dotPairing_lof, Theory.dotPairing_lof, hw]
  by_cases hd : d = (0, cableSize k - 1)
  · subst hd
    rw [if_pos rfl, if_pos (by rw [cableSize_addPair, Prod.mk_add_mk, Prod.mk.injEq]; omega)]
    exact (congrArg f (A.signedDotSum_dottedBareMap k _)).trans
      (hfg _ (Theory.signedDotSum_mem_line v))
  · rw [if_neg hd, if_neg]
    rw [cableSize_addPair]
    intro h
    refine hd (Prod.ext ?_ ?_) <;> simp [Prod.ext_iff] at h <;> omega

/-- **A class of one strand survives** where the top lines are one above the strands. -/
theorem CabledHomology.cableClass_ne_zero [CharZero F] (hA : A.IsKhRTwo) (hx : A.IsDot x)
    (hfac : ∀ l, A.FactorsThroughSymmetricGroups T l) {α : Fin 1 → ℤ}
    (hα : α 0 = 1 ∨ α 0 = -1) (hline : A.IsTopLine T x α 1)
    (htube : ∀ l : Multiplicity α, A.TubeRelation T l.1 x) {k₀ : Multiplicity α}
    (hk₀ : cableSize k₀.1 = 1) (a₀ : Strand k₀.1) {v₀ : ⨁ d, A.space (cable T k₀.1) d}
    (hv₀ : v₀ ∈ A.cableRow T k₀.1 0) (hdot₀ : A.strandDot T a₀ x v₀ ≠ 0) :
    CabledHomology.cableClass A T k₀ v₀ ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := hline.exists_generators hα
  have hdual : ∀ l, ∃ f : (⨁ d, A.space (cable T l.1) d) →ₗ[F] F, f (e l) = 1 := fun l => by
    obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.toSpanSingleton F _ (e l)) (LinearMap.ker_toSpanSingleton F (he l).2.1)
    exact ⟨f, by simpa using LinearMap.congr_fun hf 1⟩
  choose f hf using hdual
  have hfg : ∀ l : Multiplicity α, ∀ y ∈ A.cableRow T l.1 (cableSize l.1 + 1),
      f (l.addPair 0) (A.dottedBareMap T x l.1 y) = f l y := fun l y hy => by
    obtain ⟨s, rfl⟩ := hline.exists_smul l (e l) (he l).1 (he l).2.1 y hy
    have h1 : f (l.addPair 0) (A.dottedBareMap T x l.1 (e l)) = 1 := (he l).2.2 ▸ hf _
    rw [map_smul]
    exact ((f (l.addPair 0)).map_smul s _).trans (by rw [map_smul, hf l]; exact congrArg (s • ·) h1)
  let ψ : ∀ l : Multiplicity α, (⨁ d, A.space (cable T l.1) d) →ₗ[F] F :=
    fun l => A.dotPairing T x l.1 (f l)
  let Φ : CableSum A T α →ₗ[F] F := DirectSum.toModule F (Multiplicity α × (ℤ × ℤ)) _ fun q =>
    ψ q.1 ∘ₗ DirectSum.lof F _ (fun d => A.space (cable T q.1.1) d) q.2
  have hΦ : ∀ (l : Multiplicity α) d (v : A.space (cable T l.1) d),
      Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (l, d) v) =
        ψ l (DirectSum.of (fun d => A.space (cable T l.1) d) d v) := fun l d v => by
    simp only [Φ, ← DirectSum.lof_eq_of F]
    erw [DirectSum.toModule_lof]
    rfl
  have hker : cabledRelators A T α ⊆ LinearMap.ker Φ := by
    rintro r (⟨l, b, E, d, v, hE, rfl⟩ | ⟨l, i, E, y, d, v, hy, hE, rfl⟩ |
      ⟨l, i, E, j, y, d, v, hj, hE, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, sub_eq_zero, ← A.totalMap_of]
      exact (LinearMap.congr_fun (Theory.dotPairing_comp_totalMap (hfac _) hE
        fun z hz => hline.totalMap_eq_self hA hα hfac htube l hE hz) _).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : y = x := Theory.isDot_unique hA.hasUnlinkValues hy hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, sub_eq_zero]
      refine Eq.trans ?_ (hΦ (l.addPair 0) _ _).symm
      erw [← A.dotMap_of]
      exact ((congrArg (ψ (l.addPair 0)) (LinearMap.congr_fun
        (A.dotMap_eq_strandDot_comp_bareMap hE
          (Even.zero : Even ((0, ((2 : ℕ) : ℤ) - 1) : ℤ × ℤ).1) y) _)).trans
        (LinearMap.congr_fun (Theory.dotPairing_comp_dottedBareMap (hfg l)) _)).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨c, hc⟩ := Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE
        (show j < 1 by norm_num at hj; exact hj) y
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine (hΦ (l.addPair 0) _ _).trans ?_
      erw [← A.dotMap_of]
      refine (congrArg (ψ (l.addPair 0)) (LinearMap.congr_fun hc _)).trans ?_
      exact ((ψ (l.addPair 0)).map_smul c _).trans ((congrArg (c • ·) (LinearMap.congr_fun
        (Theory.dotPairing_comp_bareMap (x := x) (f (l.addPair 0))
          (hline.row_eq_bot l _ (by omega)))
          (DirectSum.of (fun q => A.space (cable T l.1) q) d v))).trans (smul_zero c))
  intro h0
  obtain ⟨v, rfl⟩ := hv₀
  rw [CabledHomology.cableClass_lof] at h0
  have h1 := Submodule.span_le.2 hker ((Submodule.Quotient.mk_eq_zero _).1 h0)
  erw [LinearMap.mem_ker, hΦ, ← DirectSum.lof_eq_of F] at h1
  rw [Theory.dotPairing_lof, if_pos (by rw [hk₀]; rfl)] at h1
  have : Subsingleton (Strand k₀.1) := by
    rw [← Fintype.card_le_one_iff_subsingleton]
    simp only [cableSize] at hk₀
    simp
    omega
  have hD : ∃ s : F, s ≠ 0 ∧ ∀ z, A.signedDotSum T x k₀.1 z = s • A.strandDot T a₀ x z := by
    have h0 : (a₀.1 : Fin 1) = 0 := Subsingleton.elim _ _
    simp only [Theory.signedDotSum, Theory.dotSum, Fintype.sum_subsingleton _ a₀, h0, true_and]
    obtain ⟨i, j | j⟩ := a₀
    · refine ⟨1, one_ne_zero, fun z => ?_⟩
      norm_num [Strand.direction]
    · refine ⟨-1, neg_ne_zero.2 one_ne_zero, fun z => ?_⟩
      norm_num [Strand.direction]
  obtain ⟨s, hs, hD⟩ := hD
  have hmem : A.strandDot T a₀ x (DirectSum.lof F _ (fun d => A.space (cable T k₀.1) d) (0, 0) v) ∈
      A.cableRow T k₀.1 (cableSize k₀.1 + 1) := by
    have h := Theory.strandDot_mem_cableRow a₀ x (LinearMap.mem_range_self _ v)
    simpa only [hk₀, zero_add, one_add_one_eq_two] using h
  obtain ⟨c, hc⟩ := hline.exists_smul k₀ (e k₀) (he k₀).1 (he k₀).2.1 _ hmem
  rw [hD, hc, map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_one] at h1
  exact hdot₀ (by rw [hc, (mul_eq_zero.1 h1).resolve_left hs, zero_smul])

end Lasagna

end
