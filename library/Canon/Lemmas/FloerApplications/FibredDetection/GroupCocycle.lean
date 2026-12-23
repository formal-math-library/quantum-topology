/-
The cocycle of a path connected set with values in its fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.CocycleOfLoops
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.LinkHomotopy.HomotopicIn
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The cocycle with values in the fundamental group

A path connected set carries a cocycle with values in its fundamental group at one of its points
which takes every value on the paths between any two given points and which separates paths with
the same ends up to homotopy in the set.

## Main results

* `FarFloer.FibredDetection.exists_isCocycleOn_fundamentalGroup`
-/

open Set unitInterval VanKampen

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- **The cocycle of the fundamental group.**  On a loop at the base point its value is the inverse
of the class of the loop; it takes every value between any two points, and paths on which it
agrees are homotopic in the set. -/
theorem exists_isCocycleOn_fundamentalGroup (hS : IsPathConnected S) {o : X} (ho : o ∈ S) :
    ∃ Φ : ∀ a b : X, Path a b → FundamentalGroup S ⟨o, ho⟩, IsCocycleOn S Φ ∧
      (∀ (q : Path o o) (hq : ∀ t, q t ∈ S),
        Φ _ _ q = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)))⁻¹) ∧
      (∀ g {a b : X}, a ∈ S → b ∈ S →
        ∃ q : Path a b, (∀ t, q t ∈ S) ∧ Φ _ _ q = g) ∧
      ∀ {a b : X} (p q : Path a b), (∀ t, p t ∈ S) → (∀ t, q t ∈ S) → Φ _ _ p = Φ _ _ q →
        p.HomotopicIn S q := by
  classical
  let F : Path o o → FundamentalGroup S ⟨o, ho⟩ := fun q => if hq : ∀ t, q t ∈ S then
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)))⁻¹ else 1
  have hF : ∀ (q : Path o o) (hq : ∀ t, q t ∈ S),
      F q = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)))⁻¹ :=
    fun q hq => dif_pos hq
  obtain ⟨Φ, hΦ, hΦF⟩ := exists_isCocycleOn_of_loops ho (fun x hx => hS.joinedIn o ho x hx) F
    (fun q r hq hr => by
      rw [hF _ (Path.trans_mem hq hr), hF q hq, hF r hr, Path.subtypeMk_trans q r hq hr,
        ← mul_inv_rev]
      rfl)
    (fun q r hq hr h => by
      rw [hF q hq, hF r hr, Path.Homotopic.Quotient.eq.2 h])
  have hval : ∀ (q : Path o o) (hq : ∀ t, q t ∈ S),
      Φ _ _ q = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)))⁻¹ :=
    fun q hq => by rw [hΦF q hq, hF q hq]
  refine ⟨Φ, hΦ, hval, fun g a b ha hb => ?_, fun {a b} p q hp hq he => ?_⟩
  · let c := (hS.joinedIn o ho a ha).somePath
    let d := (hS.joinedIn o ho b hb).somePath
    have hc : ∀ t, c t ∈ S := (hS.joinedIn o ho a ha).somePath_mem
    have hd : ∀ t, d t ∈ S := (hS.joinedIn o ho b hb).somePath_mem
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (Φ _ _ c * g * (Φ _ _ d)⁻¹)⁻¹)
    let l' : Path o o := l.map continuous_subtype_val
    have hl' : ∀ t, l' t ∈ S := fun t => (l t).2
    refine ⟨c.symm.trans (l'.trans d),
      Path.trans_mem (Path.symm_mem hc) (Path.trans_mem hl' hd), ?_⟩
    rw [hΦ.1 _ _ (Path.symm_mem hc) (Path.trans_mem hl' hd), hΦ.1 _ _ hl' hd, hΦ.symm c hc,
      hval l' hl', show l'.subtypeMk hl' = l from Path.ext (funext fun t => Subtype.ext rfl), hl]
    show (Φ _ _ c)⁻¹ * ((Φ _ _ c * g * (Φ _ _ d)⁻¹)⁻¹⁻¹ * Φ _ _ d) = g
    group
  · have hab : a ∈ S := by simpa using hp 0
    let c := (hS.joinedIn o ho a hab).somePath
    have hc : ∀ t, c t ∈ S := (hS.joinedIn o ho a hab).somePath_mem
    have hw := Path.trans_mem hc
      (Path.trans_mem (Path.trans_mem hp (Path.symm_mem hq)) (Path.symm_mem hc))
    have h1 := hval _ hw
    rw [hΦ.1 _ _ hc (Path.trans_mem (Path.trans_mem hp (Path.symm_mem hq)) (Path.symm_mem hc)),
      hΦ.1 _ _ (Path.trans_mem hp (Path.symm_mem hq)) (Path.symm_mem hc),
      hΦ.1 _ _ hp (Path.symm_mem hq), hΦ.symm q hq, he, mul_inv_cancel, one_mul, hΦ.symm c hc,
      mul_inv_cancel, eq_comm, inv_eq_one] at h1
    refine ⟨hp, hq, Path.Homotopic.Quotient.eq.1 ?_⟩
    have h2 : Path.Homotopic.Quotient.mk ((c.trans ((p.trans q.symm).trans c.symm)).subtypeMk hw) =
        Path.Homotopic.Quotient.refl (⟨o, ho⟩ : S) := h1
    rw [Path.subtypeMk_trans c _ hc
        (Path.trans_mem (Path.trans_mem hp (Path.symm_mem hq)) (Path.symm_mem hc)),
      Path.subtypeMk_trans _ c.symm
        (Path.trans_mem hp (Path.symm_mem hq)) (Path.symm_mem hc),
      Path.subtypeMk_trans p q.symm hp (Path.symm_mem hq), Path.subtypeMk_symm q hq,
      Path.subtypeMk_symm c hc] at h2
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h2
    generalize Path.Homotopic.Quotient.mk (c.subtypeMk hc) = C at h2
    generalize Path.Homotopic.Quotient.mk (p.subtypeMk hp) = P at h2 ⊢
    generalize Path.Homotopic.Quotient.mk (q.subtypeMk hq) = Q at h2 ⊢
    have := congrArg (fun z => C.symm.trans ((z.trans C).trans Q)) h2
    have hcancel : ∀ {z : S} (Z : Path.Homotopic.Quotient _ z), C.symm.trans (C.trans Z) = Z :=
      fun Z => by rw [← Path.Homotopic.Quotient.trans_assoc]; simp
    simpa [Path.Homotopic.Quotient.trans_assoc, hcancel] using this

end FarFloer.FibredDetection
