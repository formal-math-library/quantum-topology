/-
Embeddings of balls on decorated spheres are open.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.DefectTQFT.Bord.BallEmbedding
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace

/-!
# Invariance of domain for balls on decorated spheres

The cone on a complex whose realisation is the unit sphere of a Euclidean space is this space.  So
embeddings of balls on decorated spheres are open.

## Main results

* `DefectTQFT.StratifiedComplex.exists_homeomorph_cone`
* `DefectTQFT.isOpenEmbedding_of_isDefectSphere`
-/

open Set Metric Topology

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- If the realisation of a complex is the unit sphere, then the cone on the complex is the whole
space, and the norm is the distance from the apex. -/
theorem exists_homeomorph_cone (S : StratifiedComplex L c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E] (φ : S.Space ≃ₜ sphere (0 : E) 1) :
    ∃ e : S.cone univ ≃ₜ E, ∀ J y, y.1 ∈ S.cone J ↔ ‖e y‖ ∈ J := by
  have : CompactSpace S.Space := φ.symm.compactSpace
  let p : C(S.Space × Ici (0 : ℝ), E) := ⟨fun a => a.2.1 • (φ a.1 : E), by fun_prop⟩
  let q : C(S.Space × Ici (0 : ℝ), S.cone univ) :=
    ⟨fun a => ⟨a.2.1 • a.1.1, a.1, a.2.1, trivial, a.2.2, rfl⟩, by fun_prop⟩
  let σ (w : ℕ → ℝ) : ℝ := ∑ v ∈ S.vertexFinset, w v
  have hσ (t : ℝ) (x : S.Space) : σ (t • x.1) = t := by
    simp [σ, ← Finset.mul_sum, x.2.2.2.2]
  have hn (a) : ‖p a‖ = a.2.1 := by
    simp [p, norm_smul, abs_of_nonneg a.2.2.out]
  have hs : IsProperMap fun a : S.Space × Ici (0 : ℝ) => a.2.1 :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.isProperMap.comp isProperMap_snd_of_compactSpace
  have hp : IsQuotientMap p := by
    refine (isProperMap_of_comp_of_t2 p.continuous continuous_norm
      ((funext hn : norm ∘ p = _) ▸ hs)).isClosedMap.isQuotientMap p.continuous fun z => ?_
    obtain ⟨w, hw⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).2 zero_le_one
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨(φ.symm ⟨w, hw⟩, ⟨0, self_mem_Ici⟩), zero_smul _ _⟩
    · refine ⟨(φ.symm ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩, ⟨‖z‖, norm_nonneg z⟩), ?_⟩
      simp [p, smul_smul, hz]
  have hq : IsQuotientMap q := by
    have hc : Continuous fun y : S.cone univ => σ y.1 := by fun_prop
    refine (isProperMap_of_comp_of_t2 q.continuous hc
      ((funext fun a => hσ a.2.1 a.1 : (fun y : S.cone univ => σ y.1) ∘ q = _) ▸
        hs)).isClosedMap.isQuotientMap q.continuous fun y => ?_
    obtain ⟨_, x, t, -, ht, rfl⟩ := y
    exact ⟨(x, ⟨t, ht⟩), rfl⟩
  have hpq (a b) : p a = p b ↔ q a = q b := by
    obtain ⟨x, t, ht⟩ := a
    obtain ⟨y, s, hs⟩ := b
    refine ⟨fun h => Subtype.ext ?_, fun h => ?_⟩
    · obtain rfl : t = s := (hn _).symm.trans ((congrArg norm h).trans (hn _))
      rcases eq_or_ne t 0 with rfl | h0
      · exact (zero_smul _ _).trans (zero_smul _ _).symm
      · obtain rfl : x = y := φ.injective (Subtype.ext (smul_right_injective _ h0 h))
        rfl
    · obtain rfl : t = s := (hσ _ _).symm.trans ((congrArg (σ ·.1) h).trans (hσ _ _))
      rcases eq_or_ne t 0 with rfl | h0
      · exact (zero_smul _ _).trans (zero_smul _ _).symm
      · obtain rfl : x = y := Subtype.ext (smul_right_injective _ h0 (congrArg Subtype.val h))
        rfl
  have hl := DFunLike.congr_fun (hq.lift_comp p fun _ _ => (hpq _ _).2)
  have hr := DFunLike.congr_fun (hp.lift_comp q fun _ _ => (hpq _ _).1)
  refine ⟨⟨⟨hq.lift p fun _ _ => (hpq _ _).2, hp.lift q fun _ _ => (hpq _ _).1, fun y => ?_,
    fun z => ?_⟩, by fun_prop, by fun_prop⟩, fun J y => ?_⟩
  · obtain ⟨a, rfl⟩ := hq.surjective y
    exact (congrArg _ (hl a)).trans (hr a)
  · obtain ⟨a, rfl⟩ := hp.surjective z
    exact (congrArg _ (hr a)).trans (hl a)
  · obtain ⟨a, rfl⟩ := hq.surjective y
    have : ‖hq.lift p (fun _ _ => (hpq _ _).2) (q a)‖ = a.2.1 := (congrArg norm (hl a)).trans (hn a)
    refine Iff.trans ⟨?_, fun h => ⟨a.1, a.2.1, h, a.2.2, rfl⟩⟩ (this ▸ Iff.rfl)
    rintro ⟨x, t, ht, -, h⟩
    exact (hσ t x).symm.trans ((congrArg σ h).trans (hσ _ _)) ▸ ht

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- **Invariance of domain** for balls on decorated spheres: an embedding of an open ball into the
closed unit ball is open, and its image lies in the interior. -/
theorem isOpenEmbedding_of_isDefectSphere {i : Fin n} {S : StratifiedComplex D.Label (i + 1)}
    (hS : IsDefectSphere D.adjacency (i := i) S) {r : ℝ} {f : S.cone (Iio r) → S.cone (Iic 1)}
    (hf : IsEmbedding f) : IsOpenEmbedding f ∧ ∀ y, (f y).1 ∈ S.cone (Iio 1) := by
  have : Nonempty (Fin (n - i)) := ⟨0, Nat.sub_pos_of_lt i.2⟩
  obtain ⟨φ⟩ := FurtherNotions.DefectData.nonempty_homeomorph_sphere hS
  obtain ⟨e, he⟩ := S.exists_homeomorph_cone φ
  have hJ (J : Set ℝ) : S.cone J ⊆ S.cone univ := fun _ ⟨x, t, _, h⟩ => ⟨x, t, trivial, h⟩
  have ho : IsOpenEmbedding (e ∘ inclusion (hJ (Iio r))) := by
    refine e.isOpenEmbedding.comp ⟨.inclusion _, ?_⟩
    have : range (inclusion (hJ (Iio r))) = e ⁻¹' ball 0 r := by
      ext y
      simp [range_inclusion, he]
    exact this ▸ isOpen_ball.preimage e.continuous
  have hg : IsOpenMap (inclusion (hJ _) ∘ f) :=
    Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
      (fun y => have : Nonempty (S.cone (Iio r)) := ⟨y⟩; ⟨ho.toOpenPartialHomeomorph _, trivial⟩)
      (fun _ => ⟨e.toOpenPartialHomeomorph, trivial⟩)
      ((continuous_inclusion _).comp hf.continuous)
      ((inclusion_injective _).comp hf.injective)
  refine ⟨⟨hf, ?_⟩, fun y => (he _ ⟨(f y).1, hJ _ (f y).2⟩).2 (mem_ball_zero_iff.1 ?_)⟩
  · rw [← preimage_image_eq (range f) (inclusion_injective (hJ _)), ← range_comp]
    exact hg.isOpen_range.preimage (continuous_inclusion _)
  · rw [← interior_closedBall _ one_ne_zero]
    exact interior_maximal (range_subset_iff.2 fun y => mem_closedBall_zero_iff.2
      ((he (Iic 1) (inclusion (hJ _) (f y))).1 (f y).2)) (e.isOpenMap.comp hg).isOpen_range ⟨y, rfl⟩

end DefectTQFT
