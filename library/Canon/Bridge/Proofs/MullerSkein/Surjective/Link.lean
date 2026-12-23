import Canon.Bridge.Proofs.MullerSkein.LiftHeight
import Canon.Lemmas.Skein.MullerPosition.ShadowPosition
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftPath

/-!
# The link under a germ of a tangle of a marked surface

For a germ of a tangle over a marked surface with marked boundary, whose shadows are generic and
leave the marked points transversally, the shadows of the cores are a link of the marked surface,
with the heights of the cores as crossing data.  These heights also serve for its lift.

## Main definitions and results

* `Canon.MarkedSurface.germLink`: the link;
* `Canon.MarkedSurface.isLinkHeight_germLink`: its heights serve for the lift.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open _root_.Skein.KRel (core coreDom coreShadow endShadow innerDom IsTangleGerm IsTransverseEnds
  IsGenericShadows SameParam)

variable {S : MarkedSurface} {n m : ℕ} {c : Fin n → ℝ × ℝ → S.carrier × ℝ}
  {a : Fin m → ℝ × ℝ → S.carrier × ℝ}

/-- The parameters of a core are those of a curve of its kind. -/
lemma paramDomain_isRight (k : Fin n ⊕ Fin m) :
    paramDomain k.isRight = coreDom (n := n) (m := m) k := by
  cases k <;> rfl

/-- The inner parameters of a core are those of a curve of its kind. -/
lemma innerDomain_isRight (k : Fin n ⊕ Fin m) :
    innerDomain k.isRight = innerDom (n := n) (m := m) k := by
  cases k <;> rfl

/-- The height of a core, extended beyond the ends of an arc by its values there. -/
def germHeight (c : Fin n → ℝ × ℝ → S.carrier × ℝ) (a : Fin m → ℝ × ℝ → S.carrier × ℝ) :
    Fin n ⊕ Fin m → ℝ → ℝ :=
  Sum.elim (fun i s => (c i (s, 0)).2)
    fun j => IccExtend zero_le_one fun t : Icc (0 : ℝ) 1 => (a j (t, 0)).2

/-- On the parameters of a core the extended height is the height of the core. -/
lemma germHeight_eq {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) :
    germHeight c a k s = (core c a k s).2 := by
  cases k with
  | inl i => rfl
  | inr j =>
    simp only [germHeight, Sum.elim_inr, IccExtend_of_mem _ _ hs, _root_.Skein.KRel.core_inr]

variable {X : Set S.carrier}

/-- Parameters with one core point are equal up to a period. -/
lemma eq_and_exists_int_of_core_eq (hg : IsTangleGerm (𝓡∂ 2) X c a) {i i' : Fin (n + m)}
    {s s' : ℝ} (hs : s ∈ paramDomain (finSumFinEquiv.symm i).isRight)
    (hs' : s' ∈ paramDomain (finSumFinEquiv.symm i').isRight)
    (e : core c a (finSumFinEquiv.symm i) s = core c a (finSumFinEquiv.symm i') s') :
    i = i' ∧ ∃ k : ℤ, s' = s + k := by
  rw [paramDomain_isRight] at hs hs'
  obtain ⟨hk, h | ⟨-, h⟩⟩ := hg.sameParam_of_core_eq hs hs' e
  · exact ⟨finSumFinEquiv.symm.injective hk, 0, by simp [h]⟩
  · exact ⟨finSumFinEquiv.symm.injective hk, h⟩

/-- The velocity into the shadow of an arc at an end is the end velocity of the germ. -/
lemma endVelocity_coreShadow (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m) (b : Bool) :
    endVelocity S (coreShadow c a (Sum.inr j)) b = _root_.Skein.KRel.endVelocity a j b := by
  have e : _root_.Skein.KRel.endVelocity a j b = endVelocity S (endShadow a j b) false := by
    simp [endVelocity, _root_.Skein.KRel.endVelocity, curveVelocityWithin, endParam, paramDomain]
    exact (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm
  rw [e]
  cases b
  · rfl
  · exact (endVelocity_reverse (c := coreShadow c a (Sum.inr j)) false
      ((hg.contMDiffOn_coreShadow (Sum.inr j) _ (by simp [endParam])).mdifferentiableWithinAt
        (by simp))).symm

variable (hS : S.BoundaryMarked) (hg : IsTangleGerm (𝓡∂ 2) (S.marked : Set S.carrier) c a)
  (he : IsTransverseEnds a) (hs : IsGenericShadows c a)

include hS hg he hs in
/-- The shadows of the cores are a transverse multicurve. -/
theorem isTransverseMulticurve_coreShadow :
    IsTransverseMulticurve S (fun i : Fin (n + m) => (finSumFinEquiv.symm i).isRight)
      fun i => coreShadow c a (finSumFinEquiv.symm i) := by
  have hsame : ∀ {i i' : Fin (n + m)} {s s' : ℝ},
      SameParam (finSumFinEquiv.symm i) (finSumFinEquiv.symm i') s s' →
      i = i' ∧ ∃ k : ℤ, s' = s + k := by
    rintro i i' s s' ⟨hk, h | ⟨-, h⟩⟩
    · exact ⟨finSumFinEquiv.symm.injective hk, 0, by simp [h]⟩
    · exact ⟨finSumFinEquiv.symm.injective hk, h⟩
  have hend : ∀ (j : Fin m) b, coreShadow c a (Sum.inr j) (endParam b) = endShadow a j b 0 :=
    fun j b => by cases b <;> simp [endParam, coreShadow, endShadow]
  refine ⟨fun i hi => ?_, fun i => ?_, fun i t ht => ?_, fun i hi b => ?_, fun i t ht => ?_,
    fun i i' s hs₀ t ht e hne => ?_, fun i j k r hr s hs₀ t ht e e' => ?_,
    fun i i' hi hi' b b' e hne r hr => ?_⟩
  · obtain ⟨l, hl⟩ : ∃ l, finSumFinEquiv.symm i = Sum.inl l :=
      Sum.isLeft_iff.1 (Sum.isRight_eq_false.1 hi)
    intro s
    simp [hl, coreShadow, hg.closed.2.1 l s 0]
  · rw [paramDomain_isRight]
    exact hg.contMDiffOn_coreShadow _
  · simp only [paramDomain_isRight] at ht
    simp only [curveVelocityWithin, paramDomain_isRight]
    exact hs.immersed _ t ht
  · obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hi
    simp only [hj, endVelocity_coreShadow hg]
    refine ⟨?_, fun _ => he.transverse j b⟩
    cases b
    · exact (hg.end_vertical j 0 (by simp) 0).2
    · exact (hg.end_vertical j 1 (by simp) 0).2
  · simp only [innerDomain_isRight] at ht
    have h := hg.notMem_boundary_of_mem_innerDom ht
    exact ⟨((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h, fun hm => h (hS hm)⟩
  · simp only [innerDomain_isRight] at hs₀ ht
    simp only [curveVelocityWithin, paramDomain_isRight]
    exact hs.transverse _ _ s hs₀ t ht e fun h => hne (hsame h)
  · simp only [innerDomain_isRight] at hr hs₀ ht
    rcases hs.noTriple _ _ _ r hr s hs₀ t ht e e' with h | h | h
    · exact .inl (hsame h)
    · exact .inr (.inl (hsame h))
    · exact .inr (.inr (hsame h))
  · obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hi
    obtain ⟨j', hj'⟩ := Sum.isRight_iff.1 hi'
    simp only [hj, hj', endVelocity_coreShadow hg, hend] at e ⊢
    refine he.rays j j' b b' e (fun h => ?_) r hr
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact hne ⟨finSumFinEquiv.symm.injective (hj.trans hj'.symm), rfl⟩

/-- The link of the shadows of the cores, over and under as their heights say. -/
def germLink : Link S where
  numCurves := n + m
  isArc i := (finSumFinEquiv.symm i).isRight
  curve i := coreShadow c a (finSumFinEquiv.symm i)
  isTransverse := isTransverseMulticurve_coreShadow hS hg he hs
  height i := germHeight c a (finSumFinEquiv.symm i)
  continuous_height i := by
    rcases finSumFinEquiv.symm i with l | j
    · exact continuous_snd.comp ((hg.closed.1 l).continuous.comp (by fun_prop))
    · refine (continuous_snd.comp ((hg.contMDiffOn j).continuousOn.comp_continuous
        (f := fun t : Icc (0 : ℝ) 1 => ((t : ℝ), (0 : ℝ))) (by fun_prop)
        fun t => ⟨t.2, mem_univ _⟩)).Icc_extend'
  periodic_height i hi := by
    obtain ⟨l, hl⟩ := Sum.isLeft_iff.1 (Sum.isRight_eq_false.1 hi)
    intro s
    simp [hl, germHeight, hg.closed.2.1 l s 0]
  height_ne i i' s hs₀ t ht e hne he' := by
    refine hne (eq_and_exists_int_of_core_eq hg (innerDomain_subset _ hs₀)
      (innerDomain_subset _ ht) (Prod.ext e ?_))
    rwa [← germHeight_eq (paramDomain_isRight (n := n) _ ▸ innerDomain_subset _ hs₀),
      ← germHeight_eq (paramDomain_isRight (n := n) _ ▸ innerDomain_subset _ ht)]

/-- The heights of the link of a germ serve for its lift. -/
theorem isLinkHeight_germLink :
    IsLinkHeight (germLink hS hg he hs) (germLink hS hg he hs).height where
  contDiffOn i := by
    show ContDiffOn ℝ ∞ (germHeight c a (finSumFinEquiv.symm i))
      (paramDomain (finSumFinEquiv.symm i).isRight)
    rw [paramDomain_isRight]
    exact (hg.contDiffOn_coreHeight _).congr fun s hs => germHeight_eq hs
  periodic := (germLink hS hg he hs).periodic_height
  crossing i j s hs₀ t ht e hne := mul_self_pos.2
    (sub_ne_zero.2 ((germLink hS hg he hs).height_ne i j s hs₀ t ht e hne))
  end_ne i hi b i' hi' b' e hne h := by
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hi
    obtain ⟨j', hj'⟩ := Sum.isRight_iff.1 hi'
    have hb : ∀ b, endParam b ∈ ({0, 1} : Set ℝ) := fun b => by cases b <;> simp [endParam]
    have hI : ∀ b, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
    change coreShadow c a (finSumFinEquiv.symm i) (endParam b) =
      coreShadow c a (finSumFinEquiv.symm i') (endParam b') at e
    change germHeight c a (finSumFinEquiv.symm i) (endParam b) =
      germHeight c a (finSumFinEquiv.symm i') (endParam b') at h
    rw [hj, hj'] at e h
    rw [germHeight_eq (hI b), germHeight_eq (hI b')] at h
    obtain ⟨rfl, hbb⟩ := hg.end_height j j' _ (hb b) _ (hb b') (congrArg _ e) h
    refine hne ⟨finSumFinEquiv.symm.injective (hj.trans hj'.symm), ?_⟩
    cases b <;> cases b' <;> simp [endParam] at hbb <;> rfl

end Canon.MarkedSurface
