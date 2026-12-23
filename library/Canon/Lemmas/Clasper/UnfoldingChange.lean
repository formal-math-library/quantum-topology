/-
Unfoldings under changes of marking and of parameter.
-/
import Canon.Lemmas.Clasper.Interval
import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Clasper.VassilievBridge

/-!
# Changing the marking and the parameters of an unfolding

An unfolding marks the two preimages of every double point and numbers the double points.  Any
other numbering and any other choice of representatives and of their order gives an unfolding
with the same members, and so does an orientation preserving change of parameter of the circles.

## Main results

* `Clasper.IsPositiveFrame.smul₀₁`: positive multiples of the first two vectors keep a frame
  positive.
* `Clasper.Unfolding.renumber`, `Clasper.Unfolding.remark`, `Clasper.Unfolding.reparam`: the
  three changes.
* `Clasper.Unfolding.exists_perm_of_centre_eq`: two unfoldings with one centre mark the same
  double points.
* `Clasper.Unfolding.sum_eq_of_centre_eq`: in a real normed space, closed curves with a given
  singular link in the centre have one signed sum of resolutions.
-/

open scoped Manifold ContDiff
open Module

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {o : Manifold.Orientation I M}

/-- Positive multiples of the first two vectors of a positive frame form a positive frame with
the third. -/
theorem IsPositiveFrame.smul₀₁ {p : M} {v₀ v₁ w : E} (h : IsPositiveFrame o p ![v₀, v₁, w])
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : IsPositiveFrame o p ![r • v₀, s • v₁, w] := by
  obtain ⟨h3, b, hb, hbo⟩ := h
  let t : Fin 3 → ℝ := ![r, s, 1]
  have ht : ∀ j, 0 < t j := fun j => by fin_cases j <;> simp [t, hr, hs]
  refine ⟨h3, b.unitsSMul fun i => Units.mk0 (t (Fin.cast h3 i)) (ht (Fin.cast h3 i)).ne',
    fun i => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast h3.symm j := ⟨Fin.cast h3 i, by simp⟩
    rw [Basis.unitsSMul_apply, hb]
    fin_cases j
    · rfl
    · rfl
    · exact one_smul ℝ w
  · rw [Basis.orientation_unitsSMul, hbo, Module.Ray.units_smul_of_pos]
    rw [Units.val_inv_eq_inv_val, inv_pos, Units.coe_prod]
    exact Finset.prod_pos fun i _ => ht (Fin.cast h3 i)

namespace Unfolding

variable {F F' : (Fin k → ℝ) → CurveParam a c → M} {A B A' B' : Fin k → CurveParam a c}

/-- Renumbering the double points of an unfolding gives an unfolding. -/
theorem renumber (hF : Link.vassilievFiltration.IsUnfolding o F A B) (σ : Equiv.Perm (Fin k)) :
    Link.vassilievFiltration.IsUnfolding o (fun u => F (u ∘ σ.symm)) (A ∘ σ) (B ∘ σ) := by
  have hcomp : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
      fun u : Fin k → ℝ => u ∘ σ.symm :=
    (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (σ.symm l)).contMDiff
  refine ⟨fun i => (hF.1 i).comp ((hcomp.comp contMDiff_fst).prodMk contMDiff_snd),
    fun j => (hF.2.1 j).comp ((hcomp.comp contMDiff_fst).prodMk contMDiff_snd), fun u => ?_⟩
  obtain ⟨hvel, hprop, hends, hinj, hframe⟩ := hF.2.2 (u ∘ σ.symm)
  refine ⟨hvel, hprop, hends, fun x y => (hinj x y).trans (or_congr_right ?_), fun l hl => ?_⟩
  · constructor
    · rintro ⟨m, hm, h⟩
      exact ⟨σ.symm m, hm, by simpa using h⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨σ l, (congrArg u (σ.symm_apply_apply l)).trans hl, h⟩
  · have hl' : (u ∘ σ.symm) (σ l) = u l := congrArg u (σ.symm_apply_apply l)
    have hd : ∀ x, drift I (fun u => F (u ∘ σ.symm)) u l x = drift I F (u ∘ σ.symm) (σ l) x := by
      intro x
      have e : (fun s : ℝ => F (Function.update u l s ∘ σ.symm) x) =
          fun s => F (Function.update (u ∘ σ.symm) (σ l) s) x := funext fun s =>
        congrArg (fun v => F v x) (Function.update_comp_equiv u σ.symm l s)
      exact (congrArg (fun g : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I g (u l) (1 : ℝ) : E)) e).trans
        (congrArg (fun t : ℝ => (mfderiv 𝓘(ℝ, ℝ) I
          (fun s => F (Function.update (u ∘ σ.symm) (σ l) s) x) t (1 : ℝ) : E)) hl'.symm)
    rw [hd, hd]
    exact hframe (σ l) (hl'.trans hl)

/-- Marking the double points by other parameters of the same points, in either order, gives an
unfolding. -/
theorem remark (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (h : ∀ l, (SameParam (A' l) (A l) ∧ SameParam (B' l) (B l)) ∨
      (SameParam (A' l) (B l) ∧ SameParam (B' l) (A l))) :
    Link.vassilievFiltration.IsUnfolding o F A' B' := by
  have hsame : ∀ u x y, SameParam x y → F u x = F u y := fun u x y hxy =>
    ((hF.2.2 u).2.2.2.1 x y).2 (Or.inl hxy)
  refine ⟨hF.1, hF.2.1, fun u => ?_⟩
  obtain ⟨hvel, hprop, hends, hinj, hframe⟩ := hF.2.2 u
  have hv : ∀ x y, SameParam x y → velocity I (F u) x = velocity I (F u) y := fun x y hxy =>
    velocity_eq_of_sameParam (hsame u)
      (fun j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)) hxy
  have hd : ∀ l x y, SameParam x y → drift I F u l x = drift I F u l y := fun l x y hxy => by
    exact congrArg (fun g : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I g (u l) (1 : ℝ) : E))
      (funext fun s : ℝ => hsame (Function.update u l s) x y hxy)
  refine ⟨hvel, hprop, hends, fun x y => (hinj x y).trans (or_congr_right ?_), fun l hl => ?_⟩
  · refine exists_congr fun l => and_congr_right fun _ => ?_
    rcases h l with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [Or.inl ⟨h1.trans hA.symm, h2.trans hB.symm⟩,
        Or.inr ⟨h1.trans hB.symm, h2.trans hA.symm⟩,
        Or.inl ⟨h1.trans hA, h2.trans hB⟩, Or.inr ⟨h1.trans hB, h2.trans hA⟩]
    · constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [Or.inr ⟨h1.trans hB.symm, h2.trans hA.symm⟩,
        Or.inl ⟨h1.trans hA.symm, h2.trans hB.symm⟩,
        Or.inr ⟨h1.trans hA, h2.trans hB⟩, Or.inl ⟨h1.trans hB, h2.trans hA⟩]
  · rcases h l with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [hsame u _ _ hA, hv _ _ hA, hv _ _ hB, hd l _ _ hA, hd l _ _ hB]
      exact hframe l hl
    · have hAB : F u (B l) = F u (A l) :=
        (hinj _ _).2 (Or.inr ⟨l, hl, Or.inr ⟨SameParam.refl _, SameParam.refl _⟩⟩)
      rw [hsame u _ _ hA, hAB, hv _ _ hA, hv _ _ hB, hd l _ _ hA, hd l _ _ hB, ← neg_sub]
      exact (hframe l hl).swap

/-- Two unfoldings with one centre mark the same double points. -/
theorem exists_perm_of_centre_eq (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (hF' : Link.vassilievFiltration.IsUnfolding o F' A' B') (h0 : F 0 = F' 0) :
    ∃ σ : Equiv.Perm (Fin k), ∀ l, (SameParam (A l) (A' (σ l)) ∧ SameParam (B l) (B' (σ l))) ∨
      (SameParam (A l) (B' (σ l)) ∧ SameParam (B l) (A' (σ l))) := by
  have hmark : ∀ l l' b b',
      SameParam (branchParam A B l b) (branchParam A B l' b') → l = l' ∧ b = b' :=
    fun _ _ _ _ h => branchParam_injective (fun u => (hF.2.2 u).2.2.2.1)
      (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) h
  have hex : ∀ l, ∃ m, (SameParam (A l) (A' m) ∧ SameParam (B l) (B' m)) ∨
      (SameParam (A l) (B' m) ∧ SameParam (B l) (A' m)) := by
    intro l
    have he : F' 0 (A l) = F' 0 (B l) := by
      rw [← h0]
      exact ((hF.2.2 0).2.2.2.1 _ _).2
        (Or.inr ⟨l, rfl, Or.inl ⟨SameParam.refl _, SameParam.refl _⟩⟩)
    rcases ((hF'.2.2 0).2.2.2.1 _ _).1 he with hs | ⟨m, -, hm⟩
    · exact absurd (hmark l l true false hs).2 (by decide)
    · exact ⟨m, hm⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro l l' hll
    have h1 := hf l
    have h2 := hf l'
    rw [← hll] at h2
    rcases h1 with ⟨p, -⟩ | ⟨p, -⟩ <;> rcases h2 with ⟨q, q'⟩ | ⟨q, q'⟩
    · exact (hmark l l' true true (p.trans q.symm)).1
    · exact (hmark l l' true false (p.trans q'.symm)).1
    · exact (hmark l l' true false (p.trans q'.symm)).1
    · exact (hmark l l' true true (p.trans q.symm)).1
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

/-- A change of parameter of every circle that commutes with the translation by a period. -/
noncomputable def changeParam (φ : Fin c → ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (x : CurveParam a c) :
    CurveParam a c :=
  Sum.map id (fun p => (p.1, φ p.1 p.2)) x

variable {φ : Fin c → ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ}

/-- The inverse changes of parameter undo a change of parameter. -/
theorem changeParam_apply_symm (x : CurveParam a c) :
    changeParam φ (changeParam (fun j => (φ j).symm) x) = x := by
  rcases x with p | ⟨j, s⟩
  · rfl
  · exact congrArg (fun t => Sum.inr (j, t)) ((φ j).apply_symm_apply s)

/-- A change of parameter respects and reflects standing for the same point. -/
theorem sameParam_changeParam_iff (hφ : ∀ j s, φ j (s + 2 * Real.pi) = φ j s + 2 * Real.pi)
    {x y : CurveParam a c} :
    SameParam (changeParam φ x) (changeParam φ y) ↔ SameParam x y := by
  have hper : ∀ j s (n : ℤ), φ j (s + n * (2 * Real.pi)) = φ j s + n * (2 * Real.pi) := by
    intro j s n
    have h : Function.Periodic (fun t => φ j t - t) (2 * Real.pi) := fun t => by
      simp only [hφ j t]
      ring
    have h' := h.int_mul n s
    linarith
  rcases x with p | ⟨j, s⟩ <;> rcases y with q | ⟨j', s'⟩
  · exact Iff.rfl
  · exact iff_of_false not_sameParam_inl_inr not_sameParam_inl_inr
  · exact iff_of_false not_sameParam_inr_inl not_sameParam_inr_inl
  · refine (sameParam_inr_inr.trans ?_).trans sameParam_inr_inr.symm
    refine and_congr_right fun hj => ?_
    change j = j' at hj
    subst hj
    refine exists_congr fun n => ?_
    rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    exact ⟨fun h => (φ j).injective (h.trans (hper j s' n).symm),
      fun h => (congrArg (φ j) h).trans (hper j s' n)⟩

/-- An orientation preserving change of parameter of the circles carries an unfolding to an
unfolding. -/
theorem reparam (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (hφ : ∀ j s, φ j (s + 2 * Real.pi) = φ j s + 2 * Real.pi) :
    Link.vassilievFiltration.IsUnfolding o (fun u => F u ∘ changeParam φ)
      (changeParam (fun j => (φ j).symm) ∘ A) (changeParam (fun j => (φ j).symm) ∘ B) := by
  have hT : ∀ z : CurveParam a c, changeParam φ (changeParam (fun j => (φ j).symm) z) = z :=
    changeParam_apply_symm
  have hiff : ∀ x z, SameParam x (changeParam (fun j => (φ j).symm) z) ↔
      SameParam (changeParam φ x) z := fun x z => by
    rw [← sameParam_changeParam_iff hφ, hT]
  have hvel : ∀ u x, ∃ r : ℝ, 0 < r ∧ velocity I (F u ∘ changeParam φ) x =
      r • velocity I (F u) (changeParam φ x) := by
    intro u x
    rcases x with p | ⟨j, s⟩
    · exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
    · refine ⟨deriv (φ j) s, deriv_pos_of_diffeomorph_of_add_two_pi (φ j) (hφ j) s, ?_⟩
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => F u (Sum.inr (j, t))) (φ j s) :=
        ((hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp_apply (f := φ j) (g := fun t => F u (Sum.inr (j, t))) s hd
        ((φ j).contMDiff.mdifferentiableAt (by simp)) (1 : ℝ)
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (φ j) s (1 : ℝ) = deriv (φ j) s • (1 : ℝ) := by
        rw [smul_eq_mul, mul_one, mfderiv_eq_fderiv]
        rfl
      refine h1.trans ?_
      rw [h2]
      exact map_smul (mfderiv 𝓘(ℝ, ℝ) I (fun t => F u (Sum.inr (j, t))) (φ j s)) _ _
  refine ⟨hF.1, fun j => (hF.2.1 j).comp (contMDiff_fst.prodMk
    ((φ j).contMDiff.comp contMDiff_snd)), fun u => ?_⟩
  obtain ⟨hne, hprop, hends, hinj, hframe⟩ := hF.2.2 u
  refine ⟨fun x h => ?_, ⟨hprop.1, hprop.2.1, fun j s => hprop.2.2 j (φ j s)⟩, hends,
    fun x y => (hinj _ _).trans (or_congr (sameParam_changeParam_iff hφ)
      (exists_congr fun l => and_congr_right fun _ => ?_)), fun l hl => ?_⟩
  · obtain ⟨r, hr, he⟩ := hvel u x
    rw [he] at h
    exact hne _ ((smul_eq_zero.1 h).resolve_left hr.ne')
  · simp only [Function.comp_apply, hiff]
  · obtain ⟨r, hr, hA⟩ := hvel u (changeParam (fun j => (φ j).symm) (A l))
    obtain ⟨t, ht, hB⟩ := hvel u (changeParam (fun j => (φ j).symm) (B l))
    rw [hT] at hA hB
    have hd : ∀ z, drift I (fun u => F u ∘ changeParam φ) u l
        (changeParam (fun j => (φ j).symm) z) = drift I F u l z := fun z => by
      exact congrArg (fun g : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I g (u l) (1 : ℝ) : E))
        (funext fun s : ℝ => congrArg (F (Function.update u l s)) (hT z))
    simp only [Function.comp_apply, hA, hB, hd, hT]
    exact (hframe l hl).smul₀₁ hr ht

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {oV : Manifold.Orientation 𝓘(ℝ, V) V} {G G' : (Fin k → ℝ) → CurveParam 0 c → V}
  {C D C' D' : Fin k → CurveParam 0 c} {P : Fin 0 × Bool → V}
  {R R' : (Fin k → Bool) → Link 𝓘(ℝ, V) V P c}

/-- Two unfoldings of closed curves in a real normed space with one centre have one signed sum of
the classes of their resolutions. -/
theorem sum_eq_of_centre_eq (hG : Link.vassilievFiltration.IsUnfolding oV G C D)
    (hG' : Link.vassilievFiltration.IsUnfolding oV G' C' D') (h0 : G 0 = G' 0)
    (hR : ∀ ε, (R ε).curves = G fun l => if ε l then 1 else -1)
    (hR' : ∀ ε, (R' ε).curves = G' fun l => if ε l then 1 else -1) :
    (∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
      FreeAbelianGroup.of (Quot.mk Link.Equivalent (R ε))) =
    ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
      FreeAbelianGroup.of (Quot.mk Link.Equivalent (R' ε)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_centre_eq hG hG' h0
  have hG'' : Link.vassilievFiltration.IsUnfolding oV (fun u => G' (u ∘ σ.symm)) C D :=
    remark (renumber hG' σ) hσ
  have key : ∀ ε : Fin k → Bool, (R ε).Equivalent (R' (ε ∘ σ.symm)) := fun ε =>
    Link.equivalent_of_unfoldings hG.2.1 (fun u => (hG.2.2 u).1) (fun u => (hG.2.2 u).2.2.2.1)
      (fun u => (hG.2.2 u).2.2.2.2) hG''.2.1 (fun u => (hG''.2.2 u).1)
      (fun u => (hG''.2.2 u).2.2.2.1) (fun u => (hG''.2.2 u).2.2.2.2) h0
      (u' := fun l => if ε l then (1 : ℝ) else -1)
      (fun l => by cases ε l <;> norm_num) (hR ε) (hR' (ε ∘ σ.symm))
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool)) _ _ fun ε => ?_
  exact congrArg₂ (· • ·) (Equiv.prod_comp σ.symm fun l => if ε l then (1 : ℤ) else -1).symm
    (congrArg FreeAbelianGroup.of (Quot.sound (key ε)))

end NormedSpace

end Unfolding

end Clasper
