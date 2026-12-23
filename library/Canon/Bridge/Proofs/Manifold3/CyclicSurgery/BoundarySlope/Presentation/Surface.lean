/-
The fundamental group of the surface of a flat split, capped off two neighbouring circles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.SplitType
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.Manifold3.CyclicSurgery.CappedWords
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup

/-!
# The group of the surface with circles capped

The group of the surface of a flat split is free so that the circle `l` is a generator and the
circle `l + 1` the last boundary word.  Capping a circle is killing the circle kernel, so off the
two circles the group is free on the handles and the circle `l`, and with all circles capped it is
the surface group.

## Main results

* `CyclicSurgery.Split.circleKernel_le_of_representsLoop`: what kills a circle kernel.
* `CyclicSurgery.Split.exists_pairBasis`: the basis at a pair of circles.
* `CyclicSurgery.Split.pairBasis_capped`: the groups of the capped surfaces.
-/

open Set Function Topology Surface FundamentalGroup Manifold3.CyclicSurgery
open Path.Homotopic.Quotient renaming mk → qmk
open scoped commutatorElement

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- A representative of one of the circles lies in the circle kernel. -/
theorem mem_circleKernel_of_representsLoop {A : Set M} {x : A} {L : Set ℕ} {l : ℕ} (hl : l ∈ L)
    (f : C(Circle, A)) (hf : ∀ u, (f u : M) = S.circle l u) {y : FundamentalGroup A x}
    (hy : RepresentsLoop y f) : y ∈ S.circleKernel x L := by
  obtain ⟨q, hq⟩ := hy
  refine Subgroup.subset_normalClosure ⟨l, hl, f, hf, 1, q, Canon.circlePath, ?_⟩
  rw [mk_trans_trans_symm, show (Canon.circlePath.map f.continuous) = circleLoop f from
    Path.ext (funext fun _ => rfl), ← hq,
    fundamentalGroupMulEquivOfPath_symm_apply]

/-- A homomorphism that is trivial on one representative of each of the circles kills the circle
kernel. -/
theorem circleKernel_le_of_representsLoop {A : Set M} {x : A} {L : Set ℕ} {G : Type*} [Group G]
    (ψ : FundamentalGroup A x →* G)
    (h : ∀ l ∈ L, ∀ f : C(Circle, A), (∀ u, (f u : M) = S.circle l u) →
      ∃ y, RepresentsLoop y f ∧ ψ y = 1) :
    S.circleKernel x L ≤ ψ.ker := by
  refine S.circleKernel_le_ker ψ fun l hl f hf => ?_
  obtain ⟨y, ⟨q, hq⟩, hy⟩ := h l hl f hf
  refine Canon.killsLoopsThrough_of_curve ψ f q ?_
  rw [mk_trans_trans_symm, show (Canon.circlePath.map f.continuous) = circleLoop f from
    Path.ext (funext fun _ => rfl), ← hq,
    fundamentalGroupMulEquivOfPath_symm_apply]
  exact hy

/-- The circles other than the two at the annulus `l`. -/
def otherCircles (l : ℕ) : Set ℕ :=
  {k | ¬ k ≡ l [MOD 2 * S.num] ∧ ¬ k ≡ l + 1 [MOD 2 * S.num]}

/-- A circle as a loop in the surface. -/
def surfaceCircle (k : ℕ) : C(Circle, S.surface) :=
  ⟨fun u => ⟨S.circle k u, S.circle_mem_surface k u⟩, (S.circle k).continuous.subtype_mk _⟩

variable {g m l : ℕ}

/-- Backwards from `l`, the residues of the first and last index are `l` and `l + 1`. -/
theorem index_cases (hm : 2 * S.num = m + 1) (j : Fin (m + 1)) :
    (l + 2 * S.num - j ≡ l [MOD 2 * S.num] ↔ j = 0) ∧
      (l + 2 * S.num - j ≡ l + 1 [MOD 2 * S.num] ↔ j = Fin.last m) := by
  have hj := j.2
  have key : ∀ a : ℕ, a ≤ 1 → (l + 2 * S.num - j ≡ l + a [MOD 2 * S.num] ↔
      (a = 0 ∧ (j : ℕ) = 0) ∨ (a = 1 ∧ (j : ℕ) = m)) := fun a ha => by
    rw [Nat.modEq_iff_dvd]
    push_cast [show (j : ℕ) ≤ l + 2 * S.num by omega]
    rw [show (l : ℤ) + a - ((l : ℤ) + 2 * S.num - (j : ℕ)) = (a : ℤ) + (j : ℕ) - 2 * S.num by ring,
      dvd_sub_self_right]
    constructor
    · rintro ⟨d, hd⟩
      have h0 : 0 ≤ d := by
        by_contra h
        nlinarith
      have h2 : d < 2 := by
        by_contra h
        nlinarith
      interval_cases d <;> simp at hd <;> omega
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> rw [h]
      · simp
      · exact ⟨1, by push_cast; omega⟩
  refine ⟨(key 0 zero_le_one).trans ?_, (key 1 le_rfl).trans ?_⟩ <;>
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last, true_and, zero_ne_one, one_ne_zero,
      false_and, or_false, false_or]

/-- Every circle has an index. -/
theorem exists_index (hm : 2 * S.num = m + 1) (k : ℕ) :
    ∃ j : Fin (m + 1), k ≡ l + 2 * S.num - j [MOD 2 * S.num] := by
  have hn : (0 : ℤ) < 2 * S.num := by omega
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg ((l : ℤ) - k) hn.ne')
  have hlt : i < m + 1 := by
    have := hi ▸ Int.emod_lt_of_pos ((l : ℤ) - k) hn
    omega
  refine ⟨⟨i, hlt⟩, Nat.modEq_iff_dvd.2 ⟨((l : ℤ) - k) / (2 * S.num) + 1, ?_⟩⟩
  have := Int.emod_add_mul_ediv ((l : ℤ) - k) (2 * S.num)
  push_cast [show i ≤ l + 2 * S.num by omega]
  rw [hi] at this
  linarith

/-- A loop of the surface along a circle is that circle. -/
theorem eq_surfaceCircle {k k' : ℕ} {f : C(Circle, S.surface)}
    (hf : ∀ u, (f u : M) = S.circle k u) (hper : S.circle k = S.circle k') :
    f = S.surfaceCircle k' :=
  ContinuousMap.ext fun u => Subtype.ext (by rw [hf u, hper]; rfl)

/-- **The basis at a pair of circles.**  The group of the surface is free so that backwards from
`l` the circles are the peripheral words, up to inversion. -/
theorem exists_pairBasis (hg : IsOfType S.surface g (2 * S.num) 0)
    (hb : ∀ y : S.surface, ¬ IsPlanarAt y ↔ ∃ l u, S.circle l u = y)
    (hm : 2 * S.num = m + 1) (x : S.surface) :
    ∃ Φ : FundamentalGroup S.surface x ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m),
      ∀ j, ∃ (δ : ℤˣ) (y : FundamentalGroup S.surface x),
        RepresentsLoop y (S.surfaceCircle (l + 2 * S.num - (j : Fin (m + 1)))) ∧
          Φ y = peripheralWord g m j ^ (δ : ℤ) := by
  rw [hm] at hg
  refine StableMappingClass.exists_mulEquiv_circles hg
    (fun j : Fin (m + 1) => S.surfaceCircle (l + 2 * S.num - j))
    (fun j u v h => ?_) (fun j u => (hb _).2 ⟨_, u, rfl⟩) (fun i j hij => ?_) x
  · have h' := congrArg (fun q : (Circle × Circle) × NNReal => q.1.1)
      (S.isOpenEmbedding_collar.injective (congrArg Subtype.val h))
    exact h'
  · refine disjoint_left.2 fun y ⟨u, hu⟩ ⟨v, hv⟩ => hij ?_
    have h : l + 2 * S.num - i ≡ l + 2 * S.num - j [MOD 2 * S.num] :=
      S.modEq_of_circle_eq (congrArg Subtype.val (hu.trans hv.symm))
    have hi := i.2
    have hj := j.2
    rw [Nat.modEq_iff_dvd] at h
    push_cast [show (i : ℕ) ≤ l + 2 * S.num by omega, show (j : ℕ) ≤ l + 2 * S.num by omega] at h
    obtain ⟨d, hd⟩ := h
    rcases lt_trichotomy d 0 with hd0 | rfl | hd0
    · exfalso; nlinarith
    · exact Fin.ext (by omega)
    · exfalso; nlinarith

variable {x : S.surface} {Φ : FundamentalGroup S.surface x ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)}

/-- In a basis at a pair of circles, what kills the words kills the circles. -/
theorem circleKernel_le_of_words (hm : 2 * S.num = m + 1)
    (hΦ : ∀ j, ∃ (δ : ℤˣ) (y : FundamentalGroup S.surface x),
      RepresentsLoop y (S.surfaceCircle (l + 2 * S.num - (j : Fin (m + 1)))) ∧
        Φ y = peripheralWord g m j ^ (δ : ℤ))
    {L : Set ℕ} {G : Type*} [Group G] (ψ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* G)
    (hψ : ∀ j, (∃ k ∈ L, k ≡ l + 2 * S.num - (j : Fin (m + 1)) [MOD 2 * S.num]) →
      ψ (peripheralWord g m j) = 1) :
    S.circleKernel x L ≤ (ψ.comp Φ.toMonoidHom).ker := by
  refine S.circleKernel_le_of_representsLoop _ fun k hk f hf => ?_
  obtain ⟨j, hj⟩ := S.exists_index (l := l) hm k
  obtain ⟨δ, y, hy, hΦy⟩ := hΦ j
  refine ⟨y, by rwa [S.eq_surfaceCircle hf (S.circle_eq_of_modEq hj)], ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hΦy, map_zpow, hψ j ⟨k, hk, hj⟩, one_zpow]

/-- Capping the other circles kills their kernel. -/
theorem otherCircles_le_ker (hm : 2 * S.num = m + 1) (hm0 : 0 < m)
    (hΦ : ∀ j, ∃ (δ : ℤˣ) (y : FundamentalGroup S.surface x),
      RepresentsLoop y (S.surfaceCircle (l + 2 * S.num - (j : Fin (m + 1)))) ∧
        Φ y = peripheralWord g m j ^ (δ : ℤ)) :
    S.circleKernel x (S.otherCircles l) ≤ ((cappedHom g m).comp Φ.toMonoidHom).ker :=
  S.circleKernel_le_of_words hm hΦ _ fun j ⟨k, ⟨hk1, hk2⟩, hkj⟩ => by
    rw [cappedHom_peripheralWord hm0,
      if_neg fun h => hk1 (hkj.trans ((S.index_cases hm j).1.2 h)),
      if_neg fun h => hk2 (hkj.trans ((S.index_cases hm j).2.2 h))]

/-- **The capped surfaces.**  Off the circles `l` and `l + 1` the group is free on the handles and
the circle `l`; with all circles capped it is the surface group. -/
theorem pairBasis_capped (hm : 2 * S.num = m + 1) (hm0 : 0 < m)
    (hΦ : ∀ j, ∃ (δ : ℤˣ) (y : FundamentalGroup S.surface x),
      RepresentsLoop y (S.surfaceCircle (l + 2 * S.num - (j : Fin (m + 1)))) ∧
        Φ y = peripheralWord g m j ^ (δ : ℤ)) :
    let θ₀ := Φ.symm.toMonoidHom.comp (pairHom g hm0)
    (S.circleKernel x (S.otherCircles l)).comap θ₀ = ⊥ ∧
      θ₀.range ⊔ S.circleKernel x (S.otherCircles l) = ⊤ ∧
      (S.circleKernel x univ).comap (θ₀.comp (FreeGroup.map Sum.inl)) =
        Subgroup.normalClosure {Port.SurfaceWord.orientableWord g} ∧
      (θ₀.comp (FreeGroup.map Sum.inl)).range ⊔ S.circleKernel x univ = ⊤ ∧
      ∃ e : ℤˣ, RepresentsLoop (θ₀ (FreeGroup.of (Sum.inr ())) ^ (e : ℤ)) (S.surfaceCircle l) := by
  intro θ₀
  have hr : ∀ x, cappedHom g m (Φ (θ₀ x)) = x := fun x => by
    simpa [θ₀] using DFunLike.congr_fun (cappedHom_comp_pairHom hm0) x
  set K := S.circleKernel x (S.otherCircles l) with hK
  have hmid : ∀ j : Fin m, (j : ℕ) ≠ 0 →
      l + 2 * S.num - (j.castSucc : Fin (m + 1)) ∈ S.otherCircles l := fun j hj =>
    ⟨fun h => hj (by simpa using congrArg Fin.val ((S.index_cases hm j.castSucc).1.1 h)),
      fun h => (Fin.castSucc_lt_last j).ne ((S.index_cases hm j.castSucc).2.1 h)⟩
  have hKker := S.otherCircles_le_ker hm hm0 hΦ
  have hallker : S.circleKernel x univ ≤
      (((closedHom g).comp (cappedHom g m)).comp Φ.toMonoidHom).ker :=
    S.circleKernel_le_of_words hm hΦ _ fun j _ => by
      rw [MonoidHom.comp_apply, cappedHom_peripheralWord hm0]
      split_ifs
      · simp [closedHom]
      · rw [map_inv, map_mul, closedHom_map_inl,
          PresentedGroup.one_of_mem (Set.mem_singleton _)]
        simp [closedHom]
      · exact map_one _
  -- the circles are in the kernels
  have hpj : ∀ j : Fin (m + 1), Φ.symm (peripheralWord g m j) ∈
      S.circleKernel x {l + 2 * S.num - (j : ℕ)} := fun j => by
    obtain ⟨δ, y, hy, hΦy⟩ := hΦ j
    have hmem := zpow_mem (S.mem_circleKernel_of_representsLoop (L := {l + 2 * S.num - (j : ℕ)})
      rfl _ (fun u => rfl) hy) (δ : ℤ)
    rw [show y = Φ.symm (peripheralWord g m j ^ (δ : ℤ)) by rw [← hΦy, Φ.symm_apply_apply],
      ← map_zpow, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at hmem
    exact hmem
  have hgen : θ₀.range ⊔ K = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨w, rfl⟩ : ∃ w, Φ.symm w = y := ⟨Φ y, Φ.symm_apply_apply y⟩
    induction w using FreeGroup.induction_on with
    | C1 => exact (map_one Φ.symm).symm ▸ one_mem _
    | of a =>
      rcases a with a | j
      · exact Subgroup.mem_sup_left ⟨FreeGroup.of (Sum.inl (handlePair g a)), by
          simp [θ₀, pairHom]⟩
      · by_cases hj : (j : ℕ) = 0
        · exact Subgroup.mem_sup_left ⟨FreeGroup.of (Sum.inr ()), by
            simp [θ₀, pairHom, show j = ⟨0, hm0⟩ from Fin.ext hj]⟩
        · refine Subgroup.mem_sup_right ?_
          have := hpj j.castSucc
          rw [peripheralWord_castSucc] at this
          exact S.circleKernel_mono x (by simpa using hmid j hj) this
    | inv_of a ha => rw [map_inv]; exact inv_mem (ha trivial)
    | mul a b ha hb => rw [map_mul]; exact mul_mem (ha trivial) (hb trivial)
  refine ⟨?_, hgen, le_antisymm ?_ ?_, ?_, ?_⟩
  · refine (Subgroup.eq_bot_iff_forall _).2 fun y hy => ?_
    rw [← hr y]
    exact MonoidHom.mem_ker.1 (hKker hy)
  · intro y hy
    have h := MonoidHom.mem_ker.1 (hallker hy)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hr, closedHom_map_inl] at h
    exact PresentedGroup.mk_eq_one_iff.1 h
  · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    have hw : θ₀ (FreeGroup.map Sum.inl (Port.SurfaceWord.orientableWord g)) =
        Φ.symm (FreeGroup.map Sum.inl (surfaceRelator g)) := by
      refine congrArg Φ.symm ?_
      rw [← map_handlePair_surfaceRelator, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply]
      exact DFunLike.congr_fun (FreeGroup.ext_hom
        (((pairHom g hm0).comp (FreeGroup.map Sum.inl)).comp
        (FreeGroup.map (handlePair g))) (FreeGroup.map Sum.inl) fun a => by simp [pairHom]) _
    rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, hw]
    have hlast := inv_mem (S.circleKernel_mono x (subset_univ _) (hpj (Fin.last m)))
    rw [peripheralWord_last, map_inv, inv_inv, map_mul] at hlast
    have hprod : Φ.symm (List.ofFn fun j => FreeGroup.of (Sum.inr j)).prod ∈
        S.circleKernel x univ := by
      rw [map_list_prod, List.map_ofFn]
      refine list_prod_mem fun z hz => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
      have := hpj j.castSucc
      rw [peripheralWord_castSucc] at this
      exact S.circleKernel_mono x (subset_univ _) this
    have h := mul_mem hlast (inv_mem hprod)
    rwa [mul_inv_cancel_right] at h
  · refine eq_top_iff.2 ?_
    rw [← hgen, sup_le_iff]
    refine ⟨?_, le_sup_of_le_right (S.circleKernel_mono x (subset_univ _))⟩
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rcases a with a | u
    · exact Subgroup.mem_sup_left ⟨FreeGroup.of a, by simp⟩
    · refine Subgroup.mem_sup_right ?_
      have := hpj (⟨0, hm0⟩ : Fin m).castSucc
      rw [peripheralWord_castSucc] at this
      exact S.circleKernel_mono x (subset_univ _) (by simpa [θ₀, pairHom] using this)
  · obtain ⟨δ, y, hy, hΦy⟩ := hΦ (⟨0, hm0⟩ : Fin m).castSucc
    refine ⟨δ, ?_⟩
    have hc : S.surfaceCircle (l + 2 * S.num - ((⟨0, hm0⟩ : Fin m).castSucc : Fin (m + 1))) =
        S.surfaceCircle l := ContinuousMap.ext fun u => Subtype.ext (by
      exact DFunLike.congr_fun
        (S.circle_eq_of_modEq ((S.index_cases (l := l) hm (⟨0, hm0⟩ : Fin m).castSucc).1.2 rfl)) u)
    rw [hc] at hy
    convert hy using 1
    rw [← map_zpow, ← Φ.symm_apply_apply y, hΦy, peripheralWord_castSucc]
    simp [θ₀, pairHom]

end CyclicSurgery.Split

end
