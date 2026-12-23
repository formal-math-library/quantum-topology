/-
Dilations of observables on Euclidean space.
-/
import Canon.Lemmas.FieldTheory.BV.SubstArray
import Canon.Lemmas.FieldTheory.BV.Translation.Product

/-!
# Dilations of observables

The components of the fields on `ℝⁿ` have weights, as differential forms do; the pull-back of a
field along `y ↦ ty` multiplies a component of weight `w` by `t ^ w`.  Observables are moved by
pulling back their arguments.

## Main definitions

* `BVTheory.dilateKernel`, `BVTheory.dilateJet`: dilations of arrays and of observables.

## Main results

* `BVTheory.dilateJet_mem`: dilations move observables from `U` to every `V` that contains `tU`.
* `BVTheory.dilateJet_observableMul`: they are multiplicative.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k l : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {w : Fin E.size → ℕ}

/-- The array pulled back along `y ↦ ty`, where the component `a` of the fields has weight `w a`. -/
def dilateKernel (w : Fin E.size → ℕ) (t : ℝ) (s : Kernel E k) : Kernel E k :=
  fun y α => t ^ (∑ j, w (α j)) * s (t • y) α

/-- The dilation by `t` of sequences of functionals. -/
def dilateJet (w : Fin E.size → ℕ) (t : ℝ) : Jet E →ₗ[ℝ] Jet E where
  toFun O := fun k => onSmooth fun s => O k (dilateKernel w t s)
  map_add' O O' := funext fun k => by
    funext s
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]
  map_smul' c O := funext fun k => by
    funext s
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]

theorem dilateJet_apply (t : ℝ) (O : Jet E) {s : Kernel E k} (hs : IsSmoothKernel s) :
    dilateJet w t O k s = O k (dilateKernel w t s) :=
  onSmooth_apply (fun s => O k (dilateKernel w t s)) hs

theorem contDiff_dilateKernel {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {τ : P → ℝ}
    (hτ : ContDiff ℝ ∞ τ) {σ : P → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) :
    ContDiff ℝ ∞ fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      dilateKernel w (τ p.1) (σ p.1) p.2 :=
  contDiff_pi.2 fun α => ((hτ.comp contDiff_fst).pow _).mul ((contDiff_pi.1 hσ α).comp
    (contDiff_fst.prodMk ((hτ.comp contDiff_fst).smul contDiff_snd)))

/-- The dilates of a smooth array form a smooth family. -/
theorem IsSmoothKernel.contDiff_dilateKernel {s : Kernel E k} (hs : IsSmoothKernel s)
    (w : Fin E.size → ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => dilateKernel w p.1 s p.2 :=
  BVTheory.contDiff_dilateKernel (τ := id) contDiff_id (σ := fun _ => s)
    ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd)

theorem IsSmoothKernel.dilateKernel {s : Kernel E k} (hs : IsSmoothKernel s) (w : Fin E.size → ℕ)
    (t : ℝ) : IsSmoothKernel (dilateKernel w t s) :=
  isSmoothKernel_iff_contDiff.2 ((hs.contDiff_dilateKernel w).comp
    (contDiff_const.prodMk contDiff_id))

theorem isLocalArrayMap_dilateKernel (hE : ∀ x, E.proj x = 1) (w : Fin E.size → ℕ) (t : ℝ) :
    IsLocalArrayMap (dilateKernel w t : Kernel E k → Kernel E k) fun y => t • y where
  continuous := continuous_const_smul t
  map_add s s' _ _ := funext fun y => funext fun α => mul_add _ _ _
  map_smul c s _ := funext fun y => funext fun α => mul_left_comm _ _ _
  congr s s' _ _ y h := ((continuous_const_smul t).tendsto y).eventually h |>.mono fun z hz =>
    funext fun α => congrArg (_ * ·) (congrFun hz α)
  projectKernel s _ := by
    rw [FieldBundle.projectKernel_eq_self hE, FieldBundle.projectKernel_eq_self hE]
  family m σ hσ := contMDiff_family_iff_contDiff.2
    (contDiff_dilateKernel contDiff_const (contMDiff_family_iff_contDiff.1 hσ))

theorem dilateKernel_reindex (t : ℝ) (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    dilateKernel w t (reindex π s) = reindex π (dilateKernel w t s) := by
  funext y α
  show t ^ _ * (koszulSign π α * _) = koszulSign π α * (t ^ (∑ j, w (α (π j))) * _)
  rw [Equiv.sum_comp π fun j => w (α j)]
  exact mul_left_comm _ _ _

/-- One dilation after another. -/
theorem dilateKernel_dilateKernel (s t : ℝ) (v : Kernel E k) :
    dilateKernel w s (dilateKernel w t v) = dilateKernel w (t * s) v := by
  funext y α
  simp only [dilateKernel, mul_pow, smul_smul]
  ring

theorem dilateKernel_one (s : Kernel E k) : dilateKernel w 1 s = s := by
  funext y α
  simp [dilateKernel]

theorem dilateJet_dilateJet (s t : ℝ) (O : Jet E) :
    dilateJet w t (dilateJet w s O) = dilateJet w (t * s) O := by
  funext m v
  by_cases hv : IsSmoothKernel v
  · rw [dilateJet_apply _ _ hv, dilateJet_apply _ _ hv, dilateJet_apply _ _ (hv.dilateKernel w t),
      dilateKernel_dilateKernel]
  · simp [dilateJet, onSmooth_of_not _ hv]

/-- Dilations keep the unit. -/
theorem dilateJet_observableOne (t : ℝ) : dilateJet w t (observableOne E) = observableOne E := by
  funext m s
  cases m with
  | zero =>
    rw [dilateJet_apply _ _ (isSmoothKernel_zero_power s)]
    refine (?_ : dilateKernel w t s _ _ = s _ _)
    simp only [dilateKernel, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul]
    exact congrFun (congrArg s (Subsingleton.elim _ _)) _
  | succ m =>
    by_cases hs : IsSmoothKernel s
    · rw [dilateJet_apply _ _ hs]
      rfl
    · simp [dilateJet, onSmooth_of_not _ hs, observableOne]

variable {U V : Set (EuclideanSpace ℝ (Fin n))} {d e : ℤ} {A B O : Jet E}

/-- **Dilations keep observables**: those on `U` go to those on every open that contains `tU`. -/
theorem dilateJet_mem (hE : ∀ x, E.proj x = 1) {t : ℝ} (ht : ∀ y ∈ U, t • y ∈ V)
    (hO : IsClassicalObservable U d O) : IsClassicalObservable V d (dilateJet w t O) :=
  isClassicalObservable_comp (fun _ => isLocalArrayMap_dilateKernel hE w t)
    (fun _ _ hy j _ => ht _ (hy j trivial)) (fun _ π s _ => dilateKernel_reindex t π s)
    (fun _ _ _ α h _ => mul_eq_zero_of_right _ (h α rfl _)) hO

theorem dilateJet_one (hE : ∀ x, E.proj x = 1) (hO : IsClassicalObservable U d O) :
    dilateJet w 1 O = O :=
  (dilateJet_mem hE (V := U) (by simp) hO).ext hO fun m s hs => by
    rw [dilateJet_apply 1 O hs, dilateKernel_one]

theorem dilateKernel_append (t : ℝ) (s : Kernel E (k + l)) (y : Fin k → EuclideanSpace ℝ (Fin n))
    (z : Fin l → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) (β : Fin l → Fin E.size) :
    dilateKernel w t s (Fin.append y z) (Fin.append α β) =
      t ^ (∑ j, w (α j)) *
        (t ^ (∑ j, w (β j)) * s (Fin.append (t • y) (t • z)) (Fin.append α β)) := by
  have h : t • Fin.append y z = Fin.append (t • y) (t • z) := funext fun j =>
    Fin.addCases (fun j => by simp) (fun j => by simp) j
  simp [dilateKernel, h, Fin.sum_univ_add, pow_add, mul_assoc]

theorem dilateKernel_castKernel (t : ℝ) (h : k = l) (s : Kernel E k) :
    dilateKernel w t (castKernel h s) = castKernel h (dilateKernel w t s) := by
  subst h
  rfl

/-- **Dilations are multiplicative.** -/
theorem dilateJet_observableMul (hE : ∀ x, E.proj x = 1) (t : ℝ)
    (hB : IsClassicalObservable V e B) :
    dilateJet w t (observableMul A B) = observableMul (dilateJet w t A) (dilateJet w t B) := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · rw [dilateJet_apply t _ hs, observableMul_apply (hs.dilateKernel w t), observableMul_apply hs]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
    have hp := Finset.mem_antidiagonal.mp p.2
    have hB' := dilateJet_mem (V := (t • ·) '' V) hE (w := w) (fun _ => mem_image_of_mem _) hB
    rw [dilateJet_apply t _ (isSmoothKernel_apply_append hB' hp hs π)]
    refine congrArg _ (funext fun y => funext fun α => ?_)
    have hs' : IsSmoothKernel (fun z β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
        reindex π (castKernel hp.symm s) (Fin.append (t • y) z) (Fin.append α β) :
          Kernel E p.1.2) :=
      isSmoothKernel_iff_contDiff.2 ((contDiff_append_family (Q := ℝ) hp (s := fun _ => s)
        ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd) π α).comp
          ((contDiff_const (c := ((0 : ℝ), t • y))).prodMk contDiff_id))
    have hc := (hB.hasCompactSupportIn p.1.2).isCompact_distSupport
    refine Eq.trans ?_ (congrArg (_ * ·) (dilateJet_apply t B hs')).symm
    rw [← (hB.isDistribution p.1.2).map_smul _ _ ((isAdmissible_iff hc).2 (hs'.dilateKernel w t))]
    refine congrArg _ (funext fun z => funext fun β => ?_)
    rw [← dilateKernel_castKernel, ← dilateKernel_reindex, dilateKernel_append]
    simp only [Pi.smul_apply, smul_eq_mul, dilateKernel]
    ring
  · simp [dilateJet, observableMul, onSmooth_of_not _ hs]

end BVTheory
