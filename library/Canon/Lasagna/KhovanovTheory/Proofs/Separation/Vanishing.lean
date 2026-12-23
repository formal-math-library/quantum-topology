/-
The cabled homology two steps below the top line vanishes where the top line is high.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.RowMaps
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TopLine
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TubeSign
import Canon.Lemmas.LinearAlgebra.PairSpan
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops

/-!
# Vanishing two steps below the top line

One step below the top line the dots on the strands separate all functions on the strands: a
dotted annulus carries those of the smaller cable to the old strands, and a bare annulus on the
line has the sum of the indicators of the new ones.  Two steps below, a bare annulus after one
step has, under pairs of dots, the sum of two pairs with a common point.  These span all but one
dimension of the functions on pairs, so where the row has no more dimensions it consists of bare
annuli moved by braids, and these are zero in the cabled homology.

Route: Ren–Willis compute the modules through Lee homology and a comparison of invariants; here
dots and counts of dimensions give the vanishing.

## Main results

* `Lasagna.Theory.IsTopLine.exists_dot_values`: one step below the line.
* `Lasagna.Theory.IsTopLine.cableClass_eq_zero`: two steps below.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {α : Fin 1 → ℤ} {c : ℤ}

/-- The number of strands of a cable of a knot. -/
theorem card_strand_eq (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    (Fintype.card (Strand k) : ℤ) = cableSize k := by
  simp [cableSize, Fintype.card_sigma]

omit [CharZero F] in
/-- A braid with given permutation that carries each dot along. -/
theorem Theory.exists_braid_dots (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (σ : CablePerm k) :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      E.IsBraid T b ∧ ∀ (a : Strand k) (v : ⨁ d, A.space (cable T k) d),
        A.strandDot T (σ.onStrands a) x (A.totalMap E v) =
          A.totalMap E (A.strandDot T a x v) := by
  obtain ⟨b, E, -, hE, h⟩ := A.exists_braid_strandDot (T := T) σ
  exact ⟨b, E, hE, fun a v => (LinearMap.congr_fun (h a Even.zero x) v).symm⟩

omit [CharZero F] in
/-- An old strand's dot moves through a dotted annulus. -/
theorem Theory.strandDot_old_dottedBareMap {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} (a : Strand k)
    (v : ⨁ d, A.space (cable T k) d) :
    A.strandDot T (Strand.old 0 a) x (A.dottedBareMap T x k v) =
      A.dottedBareMap T x k (A.strandDot T a x v) := by
  have h := LinearMap.congr_fun (A.strandDot_comm (T := T) (Strand.old (0 : Fin 1) a)
    (Strand.newPos k 0) Even.zero x) (A.bareMap T k 0 v)
  have h' := LinearMap.congr_fun (A.bareMap_comp_strandDot (T := T) (k := k) 0 a Even.zero x) v
  simp only [LinearMap.comp_apply] at h h' ⊢
  rw [h, ← h']

omit [CharZero F] in
/-- Both new strands of a bare annulus give the dotted annulus. -/
theorem Theory.strandDot_born_bareMap {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} (s : Bool)
    (v : ⨁ d, A.space (cable T k) d) :
    A.strandDot T (Strand.born k 0 s) x (A.bareMap T k 0 v) = A.dottedBareMap T x k v :=
  LinearMap.congr_fun (A.strandDot_born_comp_bareMap k s Even.zero x) v

/-- A new strand's dot kills a dotted annulus. -/
theorem Theory.strandDot_born_dottedBareMap (hA : A.IsKhRTwo)
    {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} (s : Bool) (v : ⨁ d, A.space (cable T k) d) :
    A.strandDot T (Strand.born k 0 s) x (A.dottedBareMap T x k v) = 0 := by
  rw [← A.strandDot_born_bareMap s v]
  exact LinearMap.congr_fun (A.strandDot_strandDot hA.hasUnlinkValues (Strand.born k 0 s) x x) _

namespace Theory.IsTopLine

variable (h : A.IsTopLine T x α c)
include h

omit [CharZero F] in
/-- A functional that sees the top line sees it through a dotted annulus. -/
theorem eq_zero_of_comp_dottedBareMap (k : Multiplicity α)
    (f : (⨁ d, A.space (cable T (addPair k.1 0)) d) →ₗ[F] F)
    (hf : ∀ v ∈ A.cableRow T (addPair k.1 0) (cableSize k.1 + 2 + c), f v = 0 → v = 0)
    {w : ⨁ d, A.space (cable T k.1) d} (hw : w ∈ A.cableRow T k.1 (cableSize k.1 + c))
    (hw0 : f (A.dottedBareMap T x k.1 w) = 0) : w = 0 := by
  have hne := h.ne_bot (k.addPair 0)
  change A.cableRow T (addPair k.1 0) (cableSize (addPair k.1 0) + c) ≠ ⊥ at hne
  rw [cableSize_addPair] at hne
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨w₀, hw₀, hwe⟩ := h.le_map k he
  have hw₀0 : w₀ ≠ 0 := fun e' => he0 (by rw [← hwe, e', map_zero])
  obtain ⟨s, rfl⟩ := h.exists_smul k w₀ hw₀ hw₀0 w hw
  rw [map_smul, hwe, map_smul, smul_eq_mul] at hw0
  rw [(mul_eq_zero.1 hw0).resolve_right fun e' => he0 (hf e he e'), zero_smul]

/-- One step below the line the dots take all values on the strands of a cable with a pair to
spare, if they do on those of the cable without it. -/
private theorem mem_dotValues (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (hα : α 0 = 1 ∨ α 0 = -1)
    (k' : Multiplicity α)
    (ih : ∀ f : (⨁ d, A.space (cable T k'.1) d) →ₗ[F] F,
      (∀ v ∈ A.cableRow T k'.1 (cableSize k'.1 + c), f v = 0 → v = 0) →
      ∀ g : Strand k'.1 → F,
        ∃ v ∈ A.cableRow T k'.1 (cableSize k'.1 + c - 2),
          ∀ a, f (A.strandDot T a x v) = g a)
    (f : (⨁ d, A.space (cable T (addPair k'.1 0)) d) →ₗ[F] F)
    (hf : ∀ v ∈ A.cableRow T (addPair k'.1 0) (cableSize k'.1 + 2 + c), f v = 0 → v = 0)
    (a : Strand (addPair k'.1 0)) :
    Pi.single a (1 : F) ∈
      (A.cableRow T (addPair k'.1 0) (cableSize k'.1 + 2 + c - 2)).map
        (LinearMap.pi fun a => f ∘ₗ A.strandDot T a x) := by
  classical
  set S := (A.cableRow T (addPair k'.1 0) (cableSize k'.1 + 2 + c - 2)).map
    (LinearMap.pi fun a => f ∘ₗ A.strandDot T a x)
  -- a nonzero class on the line
  obtain ⟨w₀, hw₀, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.ne_bot k')
  set e := f (A.dottedBareMap T x k'.1 w₀) with he
  have he0 : e ≠ 0 := fun e' => hw₀0 (h.eq_zero_of_comp_dottedBareMap k' f hf hw₀ e')
  have hold : ∀ b : Strand k'.1, Pi.single (Strand.old 0 b) (1 : F) ∈ S := by
    intro b
    obtain ⟨w, hw, hwg⟩ := ih (f ∘ₗ A.dottedBareMap T x k'.1)
      (fun w hw hw0 => h.eq_zero_of_comp_dottedBareMap k' f hf hw hw0) (Pi.single b 1)
    refine ⟨A.dottedBareMap T x k'.1 w, ?_, funext fun a => ?_⟩
    · have hm := Theory.strandDot_mem_cableRow (Strand.newPos k'.1 0) x
        (Theory.bareMap_mem_cableRow hw)
      rwa [show cableSize k'.1 + c - 2 + 2 = cableSize k'.1 + 2 + c - 2 by ring] at hm
    show f (A.strandDot T a x (A.dottedBareMap T x k'.1 w)) = _
    rcases Strand.old_or_born a with ⟨u, rfl⟩ | ⟨s, rfl⟩
    · rw [A.strandDot_old_dottedBareMap u w, ← LinearMap.comp_apply, hwg]
      simp [Pi.single_apply, Strand.old_injective.eq_iff]
    · rw [A.strandDot_born_dottedBareMap hA s w, map_zero,
        Pi.single_eq_of_ne (Strand.old_ne_born b s).symm]
  -- the bare annulus on the line, moved by braids
  have hbare : ∀ σ : CablePerm (addPair k'.1 0),
      (Pi.single (σ.onStrands (Strand.born k'.1 0 true)) (1 : F) +
      Pi.single (σ.onStrands (Strand.born k'.1 0 false)) 1) ∈ S := by
    intro σ
    obtain ⟨b, E, hE, hdot⟩ := A.exists_braid_dots (x := x) (addPair k'.1 0) σ
    have hline : A.dottedBareMap T x k'.1 w₀ ∈
        A.cableRow T (addPair k'.1 0) (cableSize k'.1 + 2 + c) := by
      have hm := Theory.strandDot_mem_cableRow (Strand.newPos k'.1 0) x
        (Theory.bareMap_mem_cableRow hw₀)
      rwa [show cableSize k'.1 + c + 2 = cableSize k'.1 + 2 + c by ring] at hm
    set e' := f (A.totalMap E (A.dottedBareMap T x k'.1 w₀)) with he'
    have he'0 : e' ≠ 0 := fun e'' => he0 (by
      have h0 := hf _ (Theory.totalMap_mem_cableRow hE hline) e''
      rw [he, Theory.totalMap_injective_of_isBraid (hfac _) hE (h0.trans (map_zero _).symm),
        map_zero])
    refine ⟨e'⁻¹ • A.totalMap E (A.bareMap T k'.1 0 w₀),
      Submodule.smul_mem _ _ (Theory.totalMap_mem_cableRow hE ?_), funext fun a => ?_⟩
    · rw [show cableSize k'.1 + 2 + c - 2 = cableSize k'.1 + c by ring]
      exact Theory.bareMap_mem_cableRow hw₀
    obtain ⟨a, rfl⟩ := σ.onStrands.surjective a
    show f (A.strandDot T _ x (e'⁻¹ • _)) = _
    rw [map_smul, map_smul, smul_eq_mul, hdot]
    simp only [Pi.add_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases Strand.old_or_born a with ⟨u, rfl⟩ | ⟨s, rfl⟩
    · have hu : A.strandDot T u x w₀ = 0 := by
        have hm := Theory.strandDot_mem_cableRow u x hw₀
        rwa [h.row_eq_bot k' _ (by omega), Submodule.mem_bot] at hm
      have hc := LinearMap.congr_fun
        (A.bareMap_comp_strandDot (T := T) (k := k'.1) 0 u Even.zero x) w₀
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hu, map_zero, map_zero, map_zero, mul_zero, if_neg (Strand.old_ne_born u true),
        if_neg (Strand.old_ne_born u false), add_zero]
    · rw [A.strandDot_born_bareMap s, ← he', inv_mul_cancel₀ he'0]
      cases s <;> simp [Strand.born]
  have hflip : ∀ s : Bool, Pi.single (Strand.born k'.1 0 s) (1 : F) ∈ S := by
    have hsum := hbare 1
    rw [CablePerm.onStrands_one, CablePerm.onStrands_one] at hsum
    have hne : Nonempty (Strand k'.1) := by
      rw [← Fintype.card_pos_iff]
      have h2 := card_strand_eq k'.1
      have h0 := k'.2 0
      simp only [cableSize] at h2
      omega
    obtain ⟨u⟩ := hne
    obtain ⟨σ, -, hσ⟩ := exists_onStrands_eq_swap (a := Strand.old 0 u)
      (b := Strand.born k'.1 0 u.2.isLeft) (Subsingleton.elim _ _) (by
        obtain ⟨j, u | u⟩ := u <;> rfl)
    have h' := hbare σ
    rw [hσ] at h'
    intro s
    cases hu : u.2.isLeft <;> rw [hu] at h'
    · rw [Equiv.swap_apply_of_ne_of_ne (Strand.old_ne_born u true).symm
        (by simp [Strand.born]), Equiv.swap_apply_right] at h'
      have ht := Submodule.sub_mem _ h' (hold u)
      rw [add_sub_cancel_right] at ht
      cases s
      · simpa using Submodule.sub_mem _ hsum ht
      · exact ht
    · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Strand.old_ne_born u false).symm
        (by simp [Strand.born])] at h'
      have ht := Submodule.sub_mem _ h' (hold u)
      rw [add_sub_cancel_left] at ht
      cases s
      · exact ht
      · simpa using Submodule.sub_mem _ hsum ht
  rcases Strand.old_or_born a with ⟨u, rfl⟩ | ⟨s, rfl⟩
  exacts [hold u, hflip s]


/-- **One step below the line the dots take all values on the strands.** -/
theorem exists_dot_values (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (hα : α 0 = 1 ∨ α 0 = -1) :
    ∀ (k : Multiplicity α) (f : (⨁ d, A.space (cable T k.1) d) →ₗ[F] F),
      (∀ v ∈ A.cableRow T k.1 (cableSize k.1 + c), f v = 0 → v = 0) →
      ∀ g : Strand k.1 → F,
        ∃ v ∈ A.cableRow T k.1 (cableSize k.1 + c - 2),
          ∀ a, f (A.strandDot T a x v) = g a := by
  intro k
  induction hn : k.1.1 0 using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  intro f hf g
  classical
  let Ψ : (⨁ d, A.space (cable T k.1) d) →ₗ[F] (Strand k.1 → F) :=
    LinearMap.pi fun a => f ∘ₗ A.strandDot T a x
  suffices hS : ∀ a, Pi.single a (1 : F) ∈
      (A.cableRow T k.1 (cableSize k.1 + c - 2)).map Ψ by
    have hg : g ∈ (A.cableRow T k.1 (cableSize k.1 + c - 2)).map Ψ := by
      rw [pi_eq_sum_univ' g]
      exact sum_mem fun a _ => Submodule.smul_mem _ _ (hS a)
    obtain ⟨v, hv, hvg⟩ := hg
    exact ⟨v, hv, fun a => congrFun hvg a⟩
  rcases cableSize_eq_one_or hα k with h1 | ⟨k', rfl⟩
  · intro a
    have : Subsingleton (Strand k.1) := by
      refine Fintype.card_le_one_iff_subsingleton.1 ?_
      have := card_strand_eq k.1
      omega
    obtain ⟨v, hv, hv0⟩ := h.exists_dot_ne_zero k h1 a
    have hmem : A.strandDot T a x v ∈ A.cableRow T k.1 (cableSize k.1 + c) := by
      have := Theory.strandDot_mem_cableRow a x hv
      rwa [show c - 1 + 2 = cableSize k.1 + c by omega] at this
    refine ⟨(f (A.strandDot T a x v))⁻¹ • v,
      Submodule.smul_mem _ _ (by rwa [show cableSize k.1 + c - 2 = c - 1 by omega]), ?_⟩
    funext b
    obtain rfl : b = a := Subsingleton.elim b a
    rw [Pi.single_eq_same]
    show f (A.strandDot T b x (_ • v)) = 1
    rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ fun e => hv0 (hf _ hmem e)]
  intro a
  have hf' := hf
  simp only [show (k'.addPair 0).1 = addPair k'.1 0 from rfl, cableSize_addPair] at hf'
  have hm := h.mem_dotValues hA hfac hα k' (fun f' hf' => ih (k'.1.1 0) (by
      subst hn
      simp [Multiplicity.addPair, addPair]) k' rfl f' hf') f hf' a
  show _ ∈ Submodule.map Ψ (A.cableRow T (addPair k'.1 0)
    (cableSize (addPair k'.1 0) + c - 2))
  rw [cableSize_addPair]
  exact hm

/-- Two steps below the line, for a cable with a pair to spare, the braided bare annuli give
everything where there is not more. -/
private theorem cableClass_addPair_eq_zero (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (hα : α 0 = 1 ∨ α 0 = -1)
    (k' : Multiplicity α)
    [FiniteDimensional F (A.cableRow T (addPair k'.1 0) (cableSize (addPair k'.1 0) + c - 4))]
    (hcount : Module.finrank F
        (A.cableRow T (addPair k'.1 0) (cableSize (addPair k'.1 0) + c - 4)) + 1 ≤
      (cableSize (addPair k'.1 0)).toNat.choose 2)
    {v : ⨁ d, A.space (cable T (addPair k'.1 0)) d}
    (hv : v ∈ A.cableRow T (addPair k'.1 0) (cableSize (addPair k'.1 0) + c - 4)) :
    CabledHomology.cableClass A T (k'.addPair 0) v = 0 := by
  classical
  have hK' : cableSize (addPair k'.1 0) = cableSize k'.1 + 2 := cableSize_addPair k'.1
  let R₀ := A.cableRow T (addPair k'.1 0) (cableSize (addPair k'.1 0) + c - 4)
  choose b E hE hdot using A.exists_braid_dots (T := T) (x := x) (addPair k'.1 0)
  let B : Submodule F (⨁ d, A.space (cable T (addPair k'.1 0)) d) :=
    ⨆ σ, (A.cableRow T k'.1 (cableSize k'.1 + c - 2)).map
      (A.totalMap (E σ) ∘ₗ A.bareMap T k'.1 0)
  have hBR : B ≤ R₀ := iSup_le fun σ => by
    rintro _ ⟨w, hw, rfl⟩
    refine Theory.totalMap_mem_cableRow (hE σ) ?_
    rw [show cableSize (addPair k'.1 0) + c - 4 = cableSize k'.1 + c - 2 by omega]
    exact Theory.bareMap_mem_cableRow hw
  have hBker : B ≤ LinearMap.ker (CabledHomology.cableClass A T (k'.addPair 0)) :=
    iSup_le fun σ => by
      rintro _ ⟨w, -, rfl⟩
      show CabledHomology.cableClass A T (k'.addPair 0) (A.totalMap (E σ) _) = 0
      refine (LinearMap.congr_fun
        (CabledHomology.cableClass_totalMap (k'.addPair 0) (hE σ)) _).trans ?_
      exact LinearMap.congr_fun (CabledHomology.cableClass_bareMap le_rfl k' 0) w
  suffices hB : B = R₀ from hBker (hB.symm ▸ hv)
  -- pairs of dots
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show A.cableRow T (addPair k'.1 0) (cableSize (addPair k'.1 0) + c) ≠ ⊥ from
      h.ne_bot (k'.addPair 0))
  obtain ⟨f, hft⟩ := Module.Projective.exists_dual_ne_zero F ht0
  have hf : ∀ v ∈ A.cableRow T (addPair k'.1 0) (cableSize (addPair k'.1 0) + c),
      f v = 0 → v = 0 := by
    intro v hv hv0
    obtain ⟨s, rfl⟩ : ∃ s : F, v = s • t := h.exists_smul (k'.addPair 0) t ht ht0 v hv
    have h0 : s * f t = 0 := (map_smul f s t).symm.trans hv0
    rw [(mul_eq_zero.1 h0).resolve_right hft, zero_smul]
  let dots : Sym2 (Strand (addPair k'.1 0)) →
      Module.End F (⨁ d, A.space (cable T (addPair k'.1 0)) d) :=
    Sym2.lift ⟨fun a a' => A.strandDot T a x * A.strandDot T a' x,
      fun a a' => A.strandDot_comm a a' Even.zero x⟩
  let Φ : (⨁ d, A.space (cable T (addPair k'.1 0)) d) →ₗ[F]
      ({z : Sym2 (Strand (addPair k'.1 0)) // ¬ z.IsDiag} → F) :=
    LinearMap.pi fun z => f ∘ₗ dots z.1
  have hgen : ∀ (a a' p : Strand (addPair k'.1 0)) (hap : p ≠ a) (ha'p : p ≠ a'),
      a.2.isLeft = true → a'.2.isLeft = false →
      (Pi.single ⟨s(a, p), by simpa using hap.symm⟩ 1 +
        Pi.single ⟨s(a', p), by simpa using ha'p.symm⟩ 1 :
          {z : Sym2 (Strand (addPair k'.1 0)) // ¬ z.IsDiag} → F) ∈ B.map Φ := by
    intro a a' p hap ha'p ha ha'
    obtain ⟨σ₁, -, h₁⟩ := exists_onStrands_eq_swap (a := Strand.born k'.1 0 true) (b := a)
      (Subsingleton.elim _ _) (by rw [ha]; rfl)
    obtain ⟨σ₂, -, h₂⟩ := exists_onStrands_eq_swap (a := Strand.born k'.1 0 false)
      (b := a')
      (Subsingleton.elim _ _) (by rw [ha']; rfl)
    set τ := σ₂ * σ₁
    have hne : a ≠ a' := fun e => by rw [e, ha'] at ha; cases ha
    have hside : ∀ s, (Strand.born k'.1 0 s).2.isLeft = s := fun s => by cases s <;> rfl
    have hPN : Strand.born k'.1 0 true ≠ Strand.born k'.1 0 false := fun e => by
      have := congrArg (fun b => b.2.isLeft) e
      simp only [hside] at this
      cases this
    have hτP : τ.onStrands (Strand.born k'.1 0 true) = a := by
      rw [CablePerm.onStrands_mul, h₁, Equiv.swap_apply_left, h₂,
        Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e, hside] at ha; cases ha) hne]
    have hτN : τ.onStrands (Strand.born k'.1 0 false) = a' := by
      rw [CablePerm.onStrands_mul, h₁,
        Equiv.swap_apply_of_ne_of_ne hPN.symm
          (fun e => by rw [← e, hside] at ha; cases ha), h₂, Equiv.swap_apply_left]
    obtain ⟨u, hu⟩ : ∃ u : Strand k'.1, τ.onStrands (Strand.old 0 u) = p := by
      obtain ⟨q, hq⟩ := τ.onStrands.surjective p
      rcases Strand.old_or_born q with ⟨u, rfl⟩ | ⟨_ | _, rfl⟩
      exacts [⟨u, hq⟩, absurd (hq.symm.trans hτN) ha'p, absurd (hq.symm.trans hτP) hap]
    obtain ⟨w, hw, hwg⟩ := h.exists_dot_values hA hfac hα k'
      (f ∘ₗ A.totalMap (E τ) ∘ₗ A.dottedBareMap T x k'.1) (fun w hw hw0 => by
        refine h.eq_zero_of_comp_dottedBareMap k' (f ∘ₗ A.totalMap (E τ))
          (fun v hv hv0 => ?_) hw hw0
        rw [← hK'] at hv
        exact Theory.totalMap_injective_of_isBraid (hfac (addPair k'.1 0)) (hE τ)
          ((hf _ (Theory.totalMap_mem_cableRow (hE τ) hv) hv0).trans (map_zero _).symm))
      (Pi.single u 1)
    refine ⟨A.totalMap (E τ) (A.bareMap T k'.1 0 w),
      Submodule.mem_iSup_of_mem τ ⟨w, hw, rfl⟩, funext fun z => ?_⟩
    obtain ⟨z, hz⟩ := z
    induction z with
    | h z₁ z₂ =>
    obtain ⟨z₁, rfl⟩ := τ.onStrands.surjective z₁
    obtain ⟨z₂, rfl⟩ := τ.onStrands.surjective z₂
    show f (A.strandDot T _ x (A.strandDot T _ x _)) = _
    rw [hdot, hdot]
    simp only [Pi.add_apply, Pi.single_apply, Subtype.mk.injEq, ← hτP, ← hτN, ← hu,
      Sym2.eq_iff,
      EmbeddingLike.apply_eq_iff_eq]
    have hbc := fun q v => LinearMap.congr_fun
      (A.bareMap_comp_strandDot (T := T) (k := k'.1) 0 q Even.zero x) v
    simp only [LinearMap.comp_apply] at hbc hwg
    rcases Strand.old_or_born z₁ with ⟨q₁, rfl⟩ | ⟨s₁, rfl⟩ <;>
      rcases Strand.old_or_born z₂ with ⟨q₂, rfl⟩ | ⟨s₂, rfl⟩
    · have h0 : A.strandDot T q₁ x (A.strandDot T q₂ x w) = 0 := by
        have hm := Theory.strandDot_mem_cableRow q₁ x
          (Theory.strandDot_mem_cableRow q₂ x hw)
        rwa [h.row_eq_bot k' _ (by omega), Submodule.mem_bot] at hm
      rw [← hbc, ← hbc, h0]
      simp [Strand.old_ne_born]
    · rw [A.strandDot_born_bareMap, A.strandDot_old_dottedBareMap]
      refine (hwg q₁).trans ?_
      cases s₂ <;> simp only [Pi.single_apply, Strand.old_ne_born, (Strand.old_ne_born _ _).symm,
        Strand.old_injective.eq_iff, hPN, hPN.symm, and_false, or_false, false_or,
        and_true, if_false, add_zero, zero_add]
    · rw [← hbc, A.strandDot_born_bareMap]
      refine (hwg q₂).trans ?_
      cases s₁ <;> simp only [Pi.single_apply, Strand.old_ne_born, (Strand.old_ne_born _ _).symm,
        Strand.old_injective.eq_iff, hPN, hPN.symm, false_and, and_false, or_false,
        true_and, if_false, add_zero, zero_add]
    · rw [A.strandDot_born_bareMap, A.strandDot_born_dottedBareMap hA, map_zero, map_zero]
      simp only [(Strand.old_ne_born _ _).symm, and_false, false_and, or_false, if_false, add_zero]
  have hσ : ∃ a a' : Strand (addPair k'.1 0), a.2.isLeft ≠ a'.2.isLeft :=
    ⟨Strand.born k'.1 0 true, Strand.born k'.1 0 false, fun e => Bool.noConfusion e⟩
  have hdim := Sym2.choose_two_le_finrank_add_one (fun a : Strand (addPair k'.1 0) => a.2.isLeft)
    hσ (B.map Φ)
    fun a a' p hap ha'p hne => by
      cases ha : a.2.isLeft
      · rw [add_comm]
        refine hgen a' a p ha'p hap ?_ ha
        exact Bool.eq_true_of_not_eq_false fun e => hne (ha.trans e.symm)
      · refine hgen a a' p hap ha'p ha ?_
        exact Bool.eq_false_of_not_eq_true fun e => hne (ha.trans e.symm)
  have hcard : Fintype.card (Strand (addPair k'.1 0)) = (cableSize (addPair k'.1 0)).toNat := by
    have := card_strand_eq (addPair k'.1 0)
    omega
  have hfinB : FiniteDimensional F B := Submodule.finiteDimensional_of_le hBR
  refine Submodule.eq_of_le_of_finrank_le hBR ?_
  have h1 := Submodule.finrank_map_le Φ B
  have hc : Module.finrank F R₀ + 1 ≤ (cableSize (addPair k'.1 0)).toNat.choose 2 := hcount
  rw [hcard] at hdim
  omega

/-- **Two steps below the line the classes are zero** in the cabled homology where there are
not too many of them. -/
theorem cableClass_eq_zero (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (hα : α 0 = 1 ∨ α 0 = -1)
    (k : Multiplicity α) (h3 : cableSize k.1 ≠ 1)
    [FiniteDimensional F (A.cableRow T k.1 (cableSize k.1 + c - 4))]
    (hcount : Module.finrank F (A.cableRow T k.1 (cableSize k.1 + c - 4)) + 1 ≤
      (cableSize k.1).toNat.choose 2)
    {v : ⨁ d, A.space (cable T k.1) d} (hv : v ∈ A.cableRow T k.1 (cableSize k.1 + c - 4)) :
    CabledHomology.cableClass A T k v = 0 := by
  obtain ⟨k', rfl⟩ := (cableSize_eq_one_or hα k).resolve_left h3
  exact @cableClass_addPair_eq_zero _ _ _ _ _ _ _ _ _ h hA hfac hα k' (by assumption) hcount _ hv

end Theory.IsTopLine

end Lasagna

end
