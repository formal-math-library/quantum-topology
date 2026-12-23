/-
The braids fix the top line of a cable.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Rows
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornBraid
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DottedAnnuli
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DotsThrough
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Operators
import Mathlib.GroupTheory.Perm.Sign

/-!
# The sign of the braids on the top line

Let the dotted annulus carry the top row of a cable onto that of the next, which is a line.  A
tube relation, `E (a x + b x') B = (a x + b x') B` for the braid exchanging the new strand with an
old one of its direction, has `a ≠ 0` as soon as the dot on the old strand reaches the top row;
then the braid fixes the line, and these exchanges generate all permutations of the copies.

## Main results

* `Lasagna.Theory.TubeRelation`: the relation of a tube.
* `Lasagna.Theory.totalMap_eq_self_of_mem_top`: all braids fix the top row.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

/-- A subgroup of a symmetric group that contains all transpositions at one point is everything. -/
theorem mem_of_swap_mem {α : Type*} [DecidableEq α] [Finite α] (G : Subgroup (Equiv.Perm α))
    (l : α) (h : ∀ x, x ≠ l → Equiv.swap x l ∈ G) (σ : Equiv.Perm α) : σ ∈ G := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact one_mem G
  | swap_mul f x y hxy hf =>
    refine mul_mem ?_ hf
    rcases eq_or_ne y l with rfl | hy
    · exact h x hxy
    rcases eq_or_ne x l with rfl | hx
    · rw [Equiv.swap_comm]
      exact h y hy
    rw [show Equiv.swap x y = Equiv.swap y l * Equiv.swap x l * Equiv.swap y l by
      refine Equiv.ext fun z => ?_
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all]
    exact mul_mem (mul_mem (h y hy) (h x hx)) (h y hy)

/-- The exchange of two copies along the knot, on the strands. -/
private theorem onStrands_mulSingle_zero_swap_inl {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    (a b : Fin (k.1 0)) :
    CablePerm.onStrands (Pi.mulSingle 0 (Equiv.swap a b, 1) : CablePerm k) =
      Equiv.swap (α := Strand k) ⟨0, Sum.inl a⟩ ⟨0, Sum.inl b⟩ := by
  generalize hσ : (Pi.mulSingle 0 (Equiv.swap a b, 1) : CablePerm k) = σ
  have h : σ 0 = (Equiv.swap a b, 1) := by
    subst hσ
    exact Pi.mulSingle_eq_same 0 _
  refine Equiv.ext ?_
  rintro ⟨i, c | c⟩
  · obtain rfl := Subsingleton.elim 0 i
    have hl : CablePerm.onStrands (k := k) σ ⟨0, Sum.inl c⟩ = ⟨0, Sum.inl ((σ 0).1 c)⟩ := rfl
    refine hl.trans ?_
    rw [h]
    exact Function.Injective.map_swap (f := fun c : Fin (k.1 0) => (⟨0, Sum.inl c⟩ : Strand k))
      (fun x y hxy => by simpa using hxy) a b c
  · obtain rfl := Subsingleton.elim 0 i
    have hr : CablePerm.onStrands (k := k) σ ⟨0, Sum.inr c⟩ = ⟨0, Sum.inr ((σ 0).2 c)⟩ := rfl
    refine hr.trans ?_
    rw [h]
    exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm

/-- The exchange of two copies against the knot, on the strands. -/
private theorem onStrands_mulSingle_zero_swap_inr {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    (a b : Fin (k.2 0)) :
    CablePerm.onStrands (Pi.mulSingle 0 (1, Equiv.swap a b) : CablePerm k) =
      Equiv.swap (α := Strand k) ⟨0, Sum.inr a⟩ ⟨0, Sum.inr b⟩ := by
  generalize hσ : (Pi.mulSingle 0 (1, Equiv.swap a b) : CablePerm k) = σ
  have h : σ 0 = (1, Equiv.swap a b) := by
    subst hσ
    exact Pi.mulSingle_eq_same 0 _
  refine Equiv.ext ?_
  rintro ⟨i, c | c⟩
  · obtain rfl := Subsingleton.elim 0 i
    have hl : CablePerm.onStrands (k := k) σ ⟨0, Sum.inl c⟩ = ⟨0, Sum.inl ((σ 0).1 c)⟩ := rfl
    refine hl.trans ?_
    rw [h]
    exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
  · obtain rfl := Subsingleton.elim 0 i
    have hr : CablePerm.onStrands (k := k) σ ⟨0, Sum.inr c⟩ = ⟨0, Sum.inr ((σ 0).2 c)⟩ := rfl
    refine hr.trans ?_
    rw [h]
    exact Function.Injective.map_swap (f := fun c : Fin (k.2 0) => (⟨0, Sum.inr c⟩ : Strand k))
      (fun x y hxy => by simpa using hxy) a b c

variable {F : Type} [Field F]
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {A : Theory.{0} F 2} {T : Knot.Tube L} {p : ℤ × ℤ}

/-- The map of a braid is injective when the action factors. -/
theorem Theory.totalMap_injective_of_isBraid {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    (hfac : A.FactorsThroughSymmetricGroups T k) {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) :
    Function.Injective (A.totalMap E) := by
  obtain ⟨act, hact⟩ := hfac
  obtain ⟨b', E', hb', hE', -⟩ := A.exists_braid_strandDot (T := T) b.perm⁻¹
  refine Function.LeftInverse.injective (g := A.totalMap E') fun z => ?_
  have h : A.totalMap E' ∘ₗ A.totalMap E = LinearMap.id := by
    refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of, Theory.totalMap_of,
      hact b E hE d v, hact b' E' hE' d, hb']
    rw [← LinearEquiv.trans_apply]
    congr 1
    rw [map_inv]
    simp
  exact LinearMap.congr_fun h z

/-- **The relation of a tube** at the cable `k`: for each exchange of a new strand with an old one
of its direction, a combination of the dots on the two after the bare annulus is fixed by a braid
of the exchange. -/
def Theory.TubeRelation (A : Theory.{0} F 2) (T : Knot.Tube L)
    (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (x : A.space roundUnknot p) : Prop :=
  ∀ (side : Bool) (c : Strand k), c.direction = (bif side then (1 : ℝ) else -1) →
    ∀ σ : CablePerm (addPair k 0),
      σ.onStrands = Equiv.swap (Strand.born k 0 side) (Strand.old 0 c) →
    ∃ (a b : F), (a ≠ 0 ∨ b ≠ 0) ∧ ∃ (β : CableBraid (addPair k 0))
      (E : Diagram (fun _ : Unit => cable T (addPair k 0)) (cable T (addPair k 0))),
      β.perm = σ ∧ E.IsBraid T β ∧
        A.totalMap E ∘ₗ ((a • A.strandDot T (Strand.born k 0 side) x +
            b • A.strandDot T (Strand.old 0 c) x) ∘ₗ A.bareMap T k 0) =
          (a • A.strandDot T (Strand.born k 0 side) x +
            b • A.strandDot T (Strand.old 0 c) x) ∘ₗ A.bareMap T k 0

/-- The dot on either new strand after a bare annulus is the dotted annulus. -/
theorem Theory.strandDot_born_comp_bareMap (A : Theory.{0} F 2)
    (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (side : Bool) (hp : Even p.1) (x : A.space roundUnknot p) :
    A.strandDot T (Strand.born k 0 side) x ∘ₗ A.bareMap T k 0 =
      A.strandDot T (Strand.newPos k 0) x ∘ₗ A.bareMap T k 0 := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k 0
  rw [← A.dotMap_eq_strandDot_born_comp_bareMap hE side hp x,
    ← A.dotMap_eq_strandDot_comp_bareMap hE hp x]

/-- Where the dot on `c` reaches the top row, the exchange of `c` with a new strand of its
direction fixes the dotted annulus there. -/
theorem Theory.totalMap_born_eq_self {x : A.space roundUnknot p} (hp : Even p.1)
    (hsq : ∀ (l : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (a : Strand l),
      A.strandDot T a x ∘ₗ A.strandDot T a x = 0)
    (hfac : ∀ l, A.FactorsThroughSymmetricGroups T l) {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    {side : Bool} {c : Strand k} (hc : c.direction = (bif side then (1 : ℝ) else -1))
    {σ : CablePerm (addPair k 0)}
    (hσ : σ.onStrands = Equiv.swap (Strand.born k 0 side) (Strand.old 0 c))
    (htube : A.TubeRelation T k x) {u w : ⨁ d, A.space (cable T k) d}
    (hu : A.strandDot T c x u = 0)
    (hw : A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 (A.strandDot T c x w)) ≠ 0)
    {β : CableBraid (addPair k 0)}
    {E : Diagram (fun _ : Unit => cable T (addPair k 0)) (cable T (addPair k 0))}
    (hE : E.IsBraid T β) (hβ : β.perm = σ) :
    A.totalMap E (A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 u)) =
      A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 u) := by
  obtain ⟨a, b, hab, β', E', hβ', hE', hrel⟩ := htube side c hc σ hσ
  rw [Theory.totalMap_eq_of_perm (hfac _) hE hE' (hβ.trans hβ'.symm)]
  have hside : ∀ v, A.strandDot T (Strand.born k 0 side) x (A.bareMap T k 0 v) =
      A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 v) :=
    LinearMap.congr_fun (A.strandDot_born_comp_bareMap k side hp x)
  have hold : ∀ v, A.strandDot T (Strand.old 0 c) x (A.bareMap T k 0 v) =
      A.bareMap T k 0 (A.strandDot T c x v) :=
    fun v => (LinearMap.congr_fun (A.bareMap_comp_strandDot 0 c hp x) v).symm
  have ha : a ≠ 0 := by
    intro ha
    have hb : b ≠ 0 := hab.resolve_left (by simpa using ha)
    obtain ⟨β'', E'', hβ'', hE'', hdot⟩ := A.exists_braid_strandDot (T := T) σ
    rw [Theory.totalMap_eq_of_perm (hfac _) hE' hE'' (hβ'.trans hβ''.symm)] at hrel
    have hrw := congrArg (A.strandDot T (Strand.old 0 c) x) (LinearMap.congr_fun hrel w)
    have hcc := LinearMap.congr_fun (hsq _ (Strand.old 0 c))
    have he := LinearMap.congr_fun (hdot (Strand.born k 0 side) hp x)
    simp only [hσ, Equiv.swap_apply_left, LinearMap.comp_apply] at he
    simp only [ha, zero_smul, zero_add, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
      at hrw hcc
    rw [hcc, ← he, LinearMap.zero_apply, smul_zero, hold, hside] at hrw
    refine hw ?_
    have hinv := (smul_eq_zero.1 hrw).resolve_left hb
    exact (A.totalMap_injective_of_isBraid (hfac _) hE'') (hinv.trans (map_zero _).symm)
  have hru := LinearMap.congr_fun hrel u
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hside, hold, hu,
    map_zero, smul_zero, add_zero, map_smul] at hru
  exact smul_right_injective _ ha hru

/-- Where the dot on each old strand reaches the top row, all braids fix the dotted annulus on
the classes killed by the dots. -/
theorem Theory.totalMap_eq_self_of_mem_top {x : A.space roundUnknot p} (hp : Even p.1)
    (hsq : ∀ (l : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (a : Strand l),
      A.strandDot T a x ∘ₗ A.strandDot T a x = 0)
    (hfac : ∀ l, A.FactorsThroughSymmetricGroups T l) {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    (htube : A.TubeRelation T k x) {u : ⨁ d, A.space (cable T k) d}
    (hu : ∀ c : Strand k, A.strandDot T c x u = 0)
    (hreach : ∀ c : Strand k, ∃ w,
      A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 (A.strandDot T c x w)) ≠ 0)
    {β : CableBraid (addPair k 0)}
    {E : Diagram (fun _ : Unit => cable T (addPair k 0)) (cable T (addPair k 0))}
    (hE : E.IsBraid T β) :
    A.totalMap E (A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 u)) =
      A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 u) := by
  set y := A.strandDot T (Strand.newPos k 0) x (A.bareMap T k 0 u)
  obtain ⟨act, hact⟩ := hfac (addPair k 0)
  have hcomp : ∀ (b : CableBraid (addPair k 0))
      (D : Diagram (fun _ : Unit => cable T (addPair k 0)) (cable T (addPair k 0))),
      D.IsBraid T b → ∀ z d, A.totalMap D z d = act b.perm d (z d) := fun b D hD z d => by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of d' v =>
      rw [Theory.totalMap_of, hact b D hD d' v]
      rcases eq_or_ne d' d with rfl | hne
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]
    | add a b ha hb => simp [ha, hb]
  let G : Subgroup (CablePerm (addPair k 0)) :=
    { carrier := {σ | ∀ d, act σ d (y d) = y d}
      one_mem' := fun d => by simp
      mul_mem' := fun {σ τ} hσ hτ d => by
        rw [map_mul, Pi.mul_apply, LinearEquiv.mul_apply, hτ d, hσ d]
      inv_mem' := fun {σ} hσ d => by
        conv_lhs => rw [← hσ d]
        rw [map_inv, Pi.inv_apply]
        exact (act σ d).symm_apply_apply (y d) }
  have hswap : ∀ (side : Bool) (c : Strand k), c.direction = (bif side then (1 : ℝ) else -1) →
      ∀ σ : CablePerm (addPair k 0),
        σ.onStrands = Equiv.swap (Strand.born k 0 side) (Strand.old 0 c) → σ ∈ G := by
    intro side c hc σ hσ d
    obtain ⟨b, D, hb, hD, -⟩ := A.exists_braid_strandDot (T := T) σ
    obtain ⟨w, hw⟩ := hreach c
    rw [← hb, ← hcomp b D hD y d,
      A.totalMap_born_eq_self hp hsq hfac hc hσ htube (hu c) hw hD hb]
  have hall : ∀ σ, σ ∈ G := by
    have hleft : ∀ q : Equiv.Perm (Fin ((addPair k 0).1 0)),
        (Pi.mulSingle 0 (q, 1) : CablePerm (addPair k 0)) ∈ G := fun q =>
      Subgroup.mem_comap.1 (mem_of_swap_mem (G.comap
        ((MonoidHom.mulSingle (fun i => Equiv.Perm (Fin ((addPair k 0).1 i)) ×
          Equiv.Perm (Fin ((addPair k 0).2 i))) 0).comp (MonoidHom.inl _ _)))
        (⟨k.1 0, by simp [addPair]⟩ : Fin ((addPair k 0).1 0)) (fun j hj => by
          rcases Strand.old_or_born (⟨0, Sum.inl j⟩ : Strand (addPair k 0)) with ⟨c, hc⟩ | ⟨b, hb⟩
          · refine Subgroup.mem_comap.2 (hswap true c ?_ _ ?_)
            · rw [← Strand.direction_old (i := 0) c, ← hc]; rfl
            · rw [← hc]
              exact (onStrands_mulSingle_zero_swap_inl (k := addPair k 0) j _).trans
                (Equiv.swap_comm _ _)
          · cases b <;> simp only [Strand.born, Sigma.mk.injEq, heq_eq_eq, true_and,
              Sum.inl.injEq, reduceCtorEq] at hb
            exact absurd hb hj) q)
    have hright : ∀ q : Equiv.Perm (Fin ((addPair k 0).2 0)),
        (Pi.mulSingle 0 (1, q) : CablePerm (addPair k 0)) ∈ G := fun q =>
      Subgroup.mem_comap.1 (mem_of_swap_mem (G.comap
        ((MonoidHom.mulSingle (fun i => Equiv.Perm (Fin ((addPair k 0).1 i)) ×
          Equiv.Perm (Fin ((addPair k 0).2 i))) 0).comp (MonoidHom.inr _ _)))
        (⟨k.2 0, by simp [addPair]⟩ : Fin ((addPair k 0).2 0)) (fun j hj => by
          rcases Strand.old_or_born (⟨0, Sum.inr j⟩ : Strand (addPair k 0)) with ⟨c, hc⟩ | ⟨b, hb⟩
          · refine Subgroup.mem_comap.2 (hswap false c ?_ _ ?_)
            · rw [← Strand.direction_old (i := 0) c, ← hc]; rfl
            · rw [← hc]
              exact (onStrands_mulSingle_zero_swap_inr (k := addPair k 0) j _).trans
                (Equiv.swap_comm _ _)
          · cases b <;> simp only [Strand.born, Sigma.mk.injEq, heq_eq_eq, true_and,
              Sum.inr.injEq, reduceCtorEq] at hb
            exact absurd hb hj) q)
    intro σ
    have h : σ = (Pi.mulSingle 0 ((σ 0).1, 1) : CablePerm (addPair k 0)) *
        (Pi.mulSingle 0 (1, (σ 0).2) : CablePerm (addPair k 0)) := by
      funext i
      obtain rfl := Subsingleton.elim 0 i
      simp
    rw [h]
    exact mul_mem (hleft _) (hright _)
  refine DFinsupp.ext fun d => ?_
  exact (hcomp β E hE y d).trans (hall β.perm d)

end Lasagna

end
