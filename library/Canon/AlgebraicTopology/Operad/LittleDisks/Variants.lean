import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.AlgebraicTopology.TQFT.Extended.ChiralHomology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open Function Topology unitInterval

noncomputable section

def LinearIsometryEquiv.specialOrthogonal (k : ℕ) :
    Submonoid (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :=
  (Matrix.specialOrthogonalGroup (Fin k) ℝ).comap
    ((LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin k) ℝ).toBasis).toMonoidHom.comp
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
        ⟨⟨LinearIsometryEquiv.toLinearEquiv, rfl⟩, fun _ _ ↦ rfl⟩))

namespace Operad

def IsGenericRectilinear {k n : ℕ} (c : (littleCubes k).ops n) : Prop :=
  Injective fun p : Fin n × (Fin k → Set.Icc (0 : ℝ) 1) ↦ (c.1 p.1).toFun fun i ↦ p.2 i

def rectMap (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1 * t + p.2

def IsIntervalRect {S : Type u} (f : S → ℝ × ℝ) : Prop :=
  (∀ s, 0 < (f s).1 ∧ Set.MapsTo (rectMap (f s)) (Set.Ioo (-1) 1) (Set.Ioo (-1) 1)) ∧
    Pairwise fun s t ↦ Disjoint (rectMap (f s) '' Set.Ioo (-1) 1) (rectMap (f t) '' Set.Ioo (-1) 1)

def IntervalRect (S : Type u) : Type u := {f : S → ℝ × ℝ // IsIntervalRect f}

instance (S : Type u) : TopologicalSpace (IntervalRect S) :=
  inferInstanceAs (TopologicalSpace {f : S → ℝ × ℝ // IsIntervalRect f})

structure DiskEmbeddings (k : ℕ) where
  mem : C(EuclideanSpace.unitDisk k, EuclideanSpace.unitDisk k) → Prop
  isOpenEmbedding : ∀ f, mem f → IsOpenEmbedding f
  mem_id : mem (.id _)
  mem_comp : ∀ f g, mem f → mem g → mem (f.comp g)

def littleDisks {k : ℕ} (S : DiskEmbeddings k) : Operad.{0} where
  ops j := {c : Fin j → C(EuclideanSpace.unitDisk k, EuclideanSpace.unitDisk k) //
    (∀ r, S.mem (c r)) ∧ Pairwise fun r s ↦ Disjoint (Set.range (c r)) (Set.range (c s))}
  uniqueZero := { default := ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩,
                  uniq := fun _ ↦ Subtype.ext (funext fun r ↦ r.elim0) }
  one := ⟨fun _ ↦ .id _, fun _ ↦ S.mem_id, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩
  relabel e c := ⟨c.1 ∘ e.symm, fun _ ↦ c.2.1 _, c.2.2.comp_of_injective e.symm.injective⟩
  comp js c d := ⟨fun m ↦ match finSigmaFinEquiv.symm m with
      | ⟨i, l⟩ => (c.1 i).comp ((d i).1 l), fun _ ↦ S.mem_comp _ _ (c.2.1 _) ((d _).2.1 _), by
    have key : Pairwise fun p q : (Σ i, Fin (js i)) ↦
        Disjoint (Set.range ((c.1 p.1).comp ((d p.1).1 p.2)))
          (Set.range ((c.1 q.1).comp ((d q.1).1 q.2))) := by
      rintro ⟨i, l⟩ ⟨i', l'⟩ h
      by_cases hi : i = i'
      · subst hi
        simp only [ContinuousMap.coe_comp, Set.range_comp]
        exact (Set.disjoint_image_iff (S.isOpenEmbedding _ (c.2.1 i)).injective).2
          ((d i).2.2 fun e ↦ h (Sigma.ext rfl (heq_of_eq e)))
      · exact (c.2.2 hi).mono (Set.range_comp_subset_range ⇑((d i).1 l) ⇑(c.1 i))
          (Set.range_comp_subset_range ⇑((d i').1 l') ⇑(c.1 i'))
    exact key.comp_of_injective finSigmaFinEquiv.symm.injective⟩
  continuous_relabel e :=
    ((continuous_pi fun r ↦ continuous_apply (e.symm r)).comp continuous_subtype_val).subtype_mk _
  continuous_comp js := by
    have := (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin k))) (ε := 1)).locallyCompactSpace
    refine (continuous_pi fun m ↦ ContinuousMap.continuous_comp'.comp (.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply _).comp continuous_snd))
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext l
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
      Equiv.symm_apply_apply, ContinuousMap.id_comp]
  comp_one c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
      Equiv.symm_apply_apply, ContinuousMap.comp_id]
  comp_assoc js ls c d e := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk,
      Equiv.sigmaCongrLeft_apply]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrRight_apply] |
      rw [Equiv.sigmaCongrLeft_apply])
    rfl
  comp_relabel_left e js c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])
  comp_relabel_right js js' τ c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    have key : ∀ (Y : Σ i, Fin (js' i)) (X : Σ i, Fin (js i)) i' l', Y = ⟨i', τ i' l'⟩ →
        X = ⟨i', l'⟩ → (c.1 Y.1).comp ((d Y.1).1 ((τ Y.1).symm Y.2)) =
          (c.1 X.1).comp ((d X.1).1 X.2) := by
      rintro _ _ i' l' rfl rfl; simp only [Equiv.symm_apply_apply]
    simp only [Function.comp_apply, Equiv.trans_apply]
    exact key _ _ i l (by simp only [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply])
      (by simp only [Equiv.symm_apply_apply])

namespace DiskEmbeddings

variable (k : ℕ)

def openEmbeddings : DiskEmbeddings k where
  mem f := IsOpenEmbedding f
  isOpenEmbedding _ h := h
  mem_id := .id
  mem_comp _ _ hf hg := hf.comp hg

def projIsometry (G : Submonoid (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))) :
    DiskEmbeddings k where
  mem f := IsOpenEmbedding f ∧ ∃ γ ∈ G, ∃ c : ℝ, 0 < c ∧ ∃ v : EuclideanSpace ℝ (Fin k),
    ∀ w, (f w : EuclideanSpace ℝ (Fin k)) = v + c • γ w
  isOpenEmbedding _ h := h.1
  mem_id := ⟨.id, 1, G.one_mem, 1, one_pos, 0, fun w ↦ by
    simp only [ContinuousMap.id_apply, LinearIsometryEquiv.coe_one, id_eq, one_smul, zero_add]⟩
  mem_comp f g := by
    rintro ⟨hf, γ, hγ, c, hc, v, hv⟩ ⟨hg, δ, hδ, d, hd, u, hu⟩
    refine ⟨hf.comp hg, γ * δ, G.mul_mem hγ hδ, c * d, mul_pos hc hd, v + c • γ u, fun w ↦ ?_⟩
    simp only [ContinuousMap.comp_apply, hv, hu, map_add, map_smul, smul_add, smul_smul,
      add_assoc, LinearIsometryEquiv.coe_mul, Function.comp_apply]

end DiskEmbeddings

def topologicalLittleDisks (k : ℕ) : Operad.{0} := littleDisks (.openEmbeddings k)

def framedLittleDisks (k : ℕ) : Operad.{0} :=
  littleDisks (.projIsometry k (LinearIsometryEquiv.specialOrthogonal k))

def unorientedLittleDisks (k : ℕ) : Operad.{0} := littleDisks (.projIsometry k ⊤)

namespace LittleCube

variable {n : ℕ}

def stabilizeLeft (c : LittleCube n) : LittleCube (n + 1) where
  lo := Fin.cons 0 c.lo
  hi := Fin.cons 1 c.hi
  zero_le_lo i := by
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, le_refl, c.zero_le_lo]
  lo_lt_hi i := by
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, zero_lt_one, c.lo_lt_hi]
  hi_le_one i := by
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, le_refl, c.hi_le_one]

def unscale (c : LittleCube n) (t : I^(Fin n)) : I^(Fin n) := fun i ↦
  Set.projIcc 0 1 zero_le_one ((t i - c.lo i) / (c.hi i - c.lo i))

end LittleCube

def littleCubesStabilizeLeft (n : ℕ) : (littleCubes n).Hom (littleCubes (n + 1)) where
  app j := ⟨fun c ↦ Subtype.mk (p := fun c : Fin j → LittleCube (n + 1) ↦
      Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox) (fun r ↦ (c.1 r).stabilizeLeft) <| by
    intro r s h
    have sub : ∀ a : LittleCube n, a.stabilizeLeft.openBox ⊆ Fin.tail ⁻¹' a.openBox :=
      fun a x hx ↦ Set.mem_univ_pi.2 fun k ↦ by
        simpa only [Fin.tail, Set.mem_Ioo, LittleCube.stabilizeLeft, Fin.cons_succ] using
          Set.mem_univ_pi.1 hx k.succ
    exact ((c.2 h).preimage Fin.tail).mono (sub _) (sub _), by
    have h0 : Continuous fun c : LittleCube n ↦ (c.lo, c.hi) := continuous_induced_dom
    have hstab : Continuous (LittleCube.stabilizeLeft : LittleCube n → LittleCube (n + 1)) :=
      continuous_induced_rng.2 (.prodMk (continuous_pi fun i ↦ by
        cases i using Fin.cases
        · simp only [LittleCube.stabilizeLeft, Fin.cons_zero]; exact continuous_const
        · simp only [LittleCube.stabilizeLeft, Fin.cons_succ]
          exact (continuous_apply _).comp (continuous_fst.comp h0)) (continuous_pi fun i ↦ by
        cases i using Fin.cases
        · simp only [LittleCube.stabilizeLeft, Fin.cons_zero]; exact continuous_const
        · simp only [LittleCube.stabilizeLeft, Fin.cons_succ]
          exact (continuous_apply _).comp (continuous_snd.comp h0)))
    exact (continuous_pi fun r ↦
      hstab.comp ((continuous_apply r).comp continuous_subtype_val)).subtype_mk _⟩
  map_one := by
    have hunit : (LittleCube.unit : LittleCube n).stabilizeLeft = LittleCube.unit := by
      ext i <;> cases i using Fin.cases <;> simp only [LittleCube.stabilizeLeft, LittleCube.unit,
        Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Pi.one_apply]
    exact Subtype.ext (funext fun _ ↦ hunit)
  map_relabel _ _ := rfl
  map_comp js c d := by
    have hcomp : ∀ a b : LittleCube n,
        (a.comp b).stabilizeLeft = a.stabilizeLeft.comp b.stabilizeLeft := by
      intro a b
      ext i <;> cases i using Fin.cases <;> simp only [LittleCube.stabilizeLeft, LittleCube.comp,
        Fin.cons_zero, Fin.cons_succ, sub_zero, mul_zero, mul_one, add_zero]
    exact Subtype.ext (funext fun _ ↦ hcomp _ _)

end Operad

namespace GenLoop

open Operad Topology.Homotopy

variable {X : Type u} [TopologicalSpace X] {x : X} {k j : ℕ}

open Classical in
def littleCubesAct (c : (littleCubes k).ops j) (y : Fin j → Ω^ (Fin k) X x) :
    Ω^ (Fin k) X x :=
  let box r (t : I^(Fin k)) : Prop := (fun i ↦ (t i : ℝ)) ∈ (c.1 r).openBox
  let F (t : I^(Fin k)) : X := if h : ∃ r, box r t then y h.choose ((c.1 h.choose).unscale t) else x
  have hopen r : IsOpen {t | box r t} :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))
  have hg r : Continuous fun t ↦ y r ((c.1 r).unscale t) := (y r).1.continuous.comp
    (continuous_pi fun i ↦ continuous_projIcc.comp
      (((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).div_const _))
  have hout r t (ht : ¬ box r t) : y r ((c.1 r).unscale t) = x := by
    simp only [box, LittleCube.openBox, Set.mem_univ_pi, Set.mem_Ioo, not_forall, not_and_or,
      not_lt] at ht
    obtain ⟨i, hi⟩ := ht
    have hw := sub_pos.2 ((c.1 r).lo_lt_hi i)
    refine GenLoop.boundary (y r) _ ⟨i, ?_⟩
    rcases hi with hi | hi
    · refine .inl (Subtype.ext ?_)
      simp only [LittleCube.unscale]
      rw [Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]
      rfl
    · refine .inr (Subtype.ext ?_)
      simp only [LittleCube.unscale]
      rw [Set.projIcc_of_right_le _ ((le_div_iff₀ hw).2 (by linarith))]
      rfl
  have heq t r (hr : box r t) : F t = y r ((c.1 r).unscale t) := by
    have h : ∃ r, box r t := ⟨r, hr⟩
    have hc : h.choose = r := Classical.byContradiction fun hne ↦
      Set.disjoint_left.1 (c.2 hne) h.choose_spec hr
    simp only [F]; rw [dif_pos h, hc]
  ⟨⟨F, continuous_iff_continuousAt.2 fun t ↦ by
    by_cases h : ∃ r, box r t
    · obtain ⟨r, hr⟩ := h
      refine (hg r).continuousAt.congr ?_
      filter_upwards [(hopen r).mem_nhds hr] with s hs using (heq s r hs).symm
    · have hFt : F t = x := by simp only [F]; exact dif_neg h
      rw [ContinuousAt, hFt, Filter.tendsto_def]
      intro U hU
      have hev : ∀ᶠ s in 𝓝 t, ∀ r, y r ((c.1 r).unscale s) ∈ U :=
        Filter.eventually_all.2 fun r ↦ (hg r).continuousAt (by
          show U ∈ 𝓝 (y r ((c.1 r).unscale t)); rw [hout r t (not_exists.1 h r)]; exact hU)
      filter_upwards [hev] with s hs
      by_cases h' : ∃ r, box r s
      · obtain ⟨r, hr⟩ := h'; show F s ∈ U; rw [heq s r hr]; exact hs r
      · show F s ∈ U; simp only [F]; rw [dif_neg h']; exact mem_of_mem_nhds hU⟩,
    fun t ⟨i, hi⟩ ↦ by
      have hnot : ¬ ∃ r, box r t := fun ⟨r, hr⟩ ↦ by
        have := Set.mem_univ_pi.1 hr i
        rcases hi with hi | hi <;> simp only [hi, Set.Icc.coe_zero, Set.Icc.coe_one] at this
        · linarith [this.1, (c.1 r).zero_le_lo i]
        · linarith [this.2, (c.1 r).hi_le_one i]
      show F t = x
      simp only [F]; exact dif_neg hnot⟩

open Classical in
@[simp] lemma littleCubesAct_apply (c : (littleCubes k).ops j) (y : Fin j → Ω^ (Fin k) X x)
    (t : I^(Fin k)) : littleCubesAct c y t =
      if h : ∃ r, (fun i ↦ (t i : ℝ)) ∈ (c.1 r).openBox then
        y h.choose ((c.1 h.choose).unscale t) else x := rfl

end GenLoop

end
