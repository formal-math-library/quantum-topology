/-
Spheres and summands of the three-sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies

/-!
# Spheres in the three-sphere and spherical summands

* `KneserMilnor.boundsBall_of_homeomorph_sphere`: a bicollared sphere in a three-sphere bounds a
  ball.
* `KneserMilnor.boundsBall_of_summand`: the sphere of a summand which is a three-sphere bounds a
  ball.
* `KneserMilnor.nonempty_homeomorph_sphere_summands`: a sum which is a three-sphere has three-spheres
  as summands.
-/

open Set Metric Filter Function Topology
open scoped Manifold

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

variable {X A B P : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P]

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

open Canon Canon.SphereThree in
/-- A bicollared sphere in a three-sphere bounds a ball. -/
theorem boundsBall_of_homeomorph_sphere (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) :
    Manifold3.BoundsBall (range fun v : S2 => c (v, 0)) := by
  have hS : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  -- a point off a band of the bicollar
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  set p := e (c (v₀, 2))
  have hchart : ∀ x ∈ (univ : Set SphereThree),
      ∃ k : E3 → SphereThree, IsOpenEmbedding k ∧ x ∈ range k := fun x _ => by
    rcases em (x = northPole) with rfl | hx
    · exact ⟨_, isOpenEmbedding_inversionDisc one_ne_zero, 0, inversionDisc_zero 1⟩
    · exact ⟨_, isOpenEmbedding_toSphereThree, range_toSphereThree.ge hx⟩
  obtain ⟨g, -, hg⟩ := exists_isMove_apply_eq isOpen_univ isPreconnected_univ hchart
    (mem_univ p) (mem_univ northPole)
  set G := e.trans g
  let cb : S2 × Ioo (-1 : ℝ) 1 → X := fun q => c (q.1, q.2)
  have hcb : IsOpenEmbedding cb :=
    hc.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hne : ∀ q, G (cb q) ∈ range toSphereThree := fun q => by
    rw [range_toSphereThree, mem_compl_iff, mem_singleton_iff, ← hg]
    intro h
    have h' : (q.2 : ℝ) = 2 := congrArg Prod.snd (hc.injective (G.injective h))
    linarith [q.2.2.2]
  let cE : S2 × Ioo (-1 : ℝ) 1 → E3 := fun q =>
    isOpenEmbedding_toSphereThree.isEmbedding.toHomeomorph.symm ⟨_, hne q⟩
  have hcE : ∀ q, toSphereThree (cE q) = G (cb q) := fun q => congrArg Subtype.val
    (isOpenEmbedding_toSphereThree.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hne q⟩)
  have hcEo : IsOpenEmbedding cE := IsOpenEmbedding.of_comp cE isOpenEmbedding_toSphereThree
    (by rw [show toSphereThree ∘ cE = G ∘ cb from funext hcE]
        exact G.isOpenEmbedding.comp hcb)
  obtain ⟨D, hD, hfr, -, -, -, φ, hφ⟩ := Canon.exists_ball_of_collar one_lt_rank hcEo
  let f : closedBall (0 : E3) 1 → X := fun y => G.symm (toSphereThree (φ.symm y))
  have hf : IsEmbedding f := G.symm.isEmbedding.comp (isOpenEmbedding_toSphereThree.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp φ.symm.isEmbedding))
  refine ⟨f, hf, ?_, ?_⟩
  · have : f '' {y | ‖(y : E3)‖ < 1} = G.symm '' (toSphereThree '' interior D) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
        by_contra h
        exact absurd ((hφ (φ.symm y)).2 ⟨subset_closure (φ.symm y).2, h⟩)
          (by rw [φ.apply_symm_apply]; exact hy.ne)
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨φ ⟨a, interior_subset ha⟩, lt_of_le_of_ne (mem_closedBall_zero_iff.1 (φ _).2)
          fun h => ((hφ _).1 h).2 ha, ?_⟩
        simp [f]
    rw [this]
    exact G.symm.isOpenMap _ (isOpenEmbedding_toSphereThree.isOpenMap _ isOpen_interior)
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hmem : ((φ.symm y : D) : E3) ∈ frontier D :=
        (hφ _).1 (by rwa [φ.apply_symm_apply])
      rw [hfr] at hmem
      obtain ⟨u, hu⟩ := hmem
      refine ⟨u, ?_⟩
      show c (u, 0) = G.symm (toSphereThree (φ.symm y))
      rw [← hu, hcE, G.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      have hmem : cE (u, ⟨0, by simp⟩) ∈ frontier D := hfr ▸ mem_range_self u
      have hmD : cE (u, ⟨0, by simp⟩) ∈ D := hD.isClosed.frontier_subset hmem
      refine ⟨φ ⟨_, hmD⟩, (hφ _).2 hmem, ?_⟩
      simp only [f, φ.symm_apply_apply, hcE, G.symm_apply_apply]
      rfl

/-- A map which restricts to an open embedding of the complement of a point is an injective local
homeomorphism there. -/
private theorem isLocalHomeomorphOn_injOn [T1Space A] {a : A} {j : A → P}
    (hj : IsOpenEmbedding (({a}ᶜ : Set A).domRestrict j)) :
    IsLocalHomeomorphOn j {a}ᶜ ∧ InjOn j {a}ᶜ :=
  ⟨(isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2
    fun _ hx => ⟨_, isOpen_compl_singleton.mem_nhds hx, hj⟩, injOn_iff_injective.2 hj.injective⟩

/-- The sphere of a summand which is a three-sphere bounds a ball. -/
theorem boundsBall_of_summand (e : A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {i : E3 → A} (hi : IsOpenEmbedding i) {j : A → P}
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set A).domRestrict j)) :
    Manifold3.BoundsBall (j '' (i '' sphere 0 1)) := by
  obtain ⟨k, hk, hk0, -, hksph⟩ := exists_ball_compl e hi
  have hjk : ∀ v, k v ∈ ({i 0}ᶜ : Set A) := fun v h => hk0 ⟨v, h⟩
  have : T2Space A := e.symm.t2Space
  have hJ : IsOpenEmbedding fun v => j (k v) :=
    hj.comp (f := fun v => (⟨k v, hjk v⟩ : ({i 0}ᶜ : Set A)))
      (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal hk)
  refine ⟨fun y => j (k y), hJ.isEmbedding.comp IsEmbedding.subtypeVal, ?_, ?_⟩
  · rw [show (fun y : closedBall (0 : E3) 1 => j (k y)) = (fun v => j (k v)) ∘ Subtype.val from rfl,
      image_comp]
    refine hJ.isOpenMap _ ?_
    rw [show ((↑) : closedBall (0 : E3) 1 → E3) '' {y | ‖(y : E3)‖ < 1} = ball 0 1 from ?_]
    · exact isOpen_ball
    ext v
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ mem_ball_zero_iff.2 hy,
      fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
  · rw [show (fun y : closedBall (0 : E3) 1 => j (k y)) = j ∘ k ∘ Subtype.val from rfl,
      image_comp, image_comp, ← hksph]
    congr 2
    ext v
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ mem_sphere_zero_iff_norm.2 hy,
      fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩

/-- If a sum is a three-sphere and one summand is one, so is the other: the first summand becomes
a ball in the sum, whose outside is a ball. -/
private theorem nonempty_homeomorph_sphere_other {C D : Type*} [TopologicalSpace C]
    [TopologicalSpace D] [T2Space C] [T2Space D]
    (e : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {i : E3 → C} {k : E3 → D} {j : C → P}
    {l : D → P} (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set C).domRestrict j))
    (hl : IsOpenEmbedding (({k 0}ᶜ : Set D).domRestrict l))
    (hcov : j '' {i 0}ᶜ ∪ l '' {k 0}ᶜ = univ)
    (hint : j '' {i 0}ᶜ ∩ l '' {k 0}ᶜ = j '' (i '' {0}ᶜ))
    (hglue' : ∀ x : E3, x ≠ 0 → j (i x) = l (k (EuclideanGeometry.inversion 0 1 x)))
    (hC : Nonempty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Nonempty (D ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨eC⟩ := hC
  obtain ⟨hl₁, hl₁'⟩ := isLocalHomeomorphOn_injOn hl
  have hj' : InjOn j {i 0}ᶜ := injOn_iff_injective.2 hj.injective
  obtain ⟨q, hq, hq0, hqball, hqsph⟩ := exists_ball_compl eC hi
  have hq' : ∀ v, q v ∈ ({i 0}ᶜ : Set C) := fun v h => hq0 ⟨v, h⟩
  have hQ : IsOpenEmbedding fun v => j (q v) :=
    hj.comp (f := fun v => (⟨q v, hq' v⟩ : ({i 0}ᶜ : Set C)))
      (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal hq)
  obtain ⟨s, hs, -, hsball, hssph⟩ := exists_ball_compl e hQ
  have hinv : ∀ x : E3, x ≠ 0 → EuclideanGeometry.inversion (0 : E3) 1 x ≠ 0 :=
    fun x hx => Manifold3.inversion_zero_one_ne_zero hx
  have hii : ∀ x : E3, EuclideanGeometry.inversion (0 : E3) 1
      (EuclideanGeometry.inversion 0 1 x) = x := fun x =>
    EuclideanGeometry.inversion_inversion 0 one_ne_zero x
  have hsphere : j '' (i '' sphere 0 1) = l '' (k '' sphere 0 1) := by
    ext x
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv0 : v ≠ 0 := fun h => by simp [h] at hv
      exact ⟨_, ⟨_, by simpa [Manifold3.norm_inversion_zero_one] using hv, rfl⟩,
        (hglue' v hv0).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv0 : v ≠ 0 := fun h => by simp [h] at hv
      exact ⟨_, ⟨_, by simpa [Manifold3.norm_inversion_zero_one] using hv, rfl⟩,
        (hglue' _ (hinv v hv0)).trans (by rw [hii])⟩
  have hrange : (fun v => j (q v)) '' ball 0 1 = (l '' (k '' ball 0 1)ᶜ)ᶜ := by
    have hqb : q '' ball 0 1 = (i '' closedBall 0 1)ᶜ := by
      rw [← closedBall_sdiff_sphere, image_sdiff hq.injective, hqball, hqsph, sdiff_eq,
        ← compl_union, ← image_union, ball_union_sphere]
    rw [show (fun v => j (q v)) '' ball 0 1 = j '' (q '' ball 0 1) from (image_image j q _).symm,
      hqb]
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have ha0 : a ∈ ({i 0}ᶜ : Set C) := fun h => ha ⟨0, by simp, h.symm⟩
      have hb0 : b ∈ ({k 0}ᶜ : Set D) := fun h => hb ⟨0, by simp, h.symm⟩
      obtain ⟨_, ⟨v, hv, rfl⟩, hva⟩ : j a ∈ j '' (i '' {0}ᶜ) :=
        hint ▸ ⟨⟨a, ha0, rfl⟩, ⟨b, hb0, hba⟩⟩
      have hvne : i v ∈ ({i 0}ᶜ : Set C) := fun h => hv (hi.injective h)
      obtain rfl := hj' hvne ha0 hva
      have h1 : k (EuclideanGeometry.inversion 0 1 v) = b :=
        hl₁' (fun h => hinv v hv (hk.injective h)) hb0 ((hglue' v hv).symm.trans hba.symm)
      have hv1 : 1 < ‖v‖ := by
        by_contra h
        exact ha ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
      refine hb ⟨_, ?_, h1⟩
      rw [mem_ball_zero_iff, Manifold3.norm_inversion_zero_one]
      exact (div_lt_one (by linarith)).2 hv1
    · intro hx
      rcases hcov.ge (mem_univ x) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨a, fun ⟨v, hv, hva⟩ => hx ?_, rfl⟩
        have hv0 : v ≠ 0 := fun h => ha (by rw [← hva, h]; rfl)
        refine ⟨_, fun ⟨w, hw, hwv⟩ => ?_, (hglue' v hv0).symm.trans (congrArg j hva)⟩
        rw [hk.injective hwv, mem_ball_zero_iff, Manifold3.norm_inversion_zero_one] at hw
        rw [mem_closedBall_zero_iff] at hv
        exact absurd hw (not_lt.2 ((one_le_div (norm_pos_iff.2 hv0)).2 hv))
      · obtain ⟨w, hw, hwb⟩ : b ∈ k '' ball 0 1 := by_contra fun h => hx ⟨b, h, rfl⟩
        have hw0 : w ≠ 0 := fun h => hb (by rw [← hwb, h]; rfl)
        refine ⟨i (EuclideanGeometry.inversion 0 1 w), fun ⟨v, hv, hvw⟩ => ?_, ?_⟩
        · rw [hi.injective hvw, mem_closedBall_zero_iff,
            Manifold3.norm_inversion_zero_one] at hv
          rw [mem_ball_zero_iff] at hw
          exact absurd hv (not_le.2 ((one_lt_div (norm_pos_iff.2 hw0)).2 hw))
        · rw [hglue' _ (hinv w hw0), hii, hwb]
  obtain ⟨φ, hφ, hφr, hφS⟩ := Manifold3.exists_isEmbedding_range_eq_compl_image_ball
    (i := k) hk.injective hl₁ hl₁'
    (f := fun y : closedBall (0 : E3) 1 => s y)
    (hs.isEmbedding.comp IsEmbedding.subtypeVal) (by
      rw [show (fun y : closedBall (0 : E3) 1 => s y) = s ∘ Subtype.val from rfl, range_comp,
        Subtype.range_coe, hsball, hrange, compl_compl]) (by
      rw [show (fun y : closedBall (0 : E3) 1 => s y) = s ∘ Subtype.val from rfl, image_comp,
        show ((↑) : closedBall (0 : E3) 1 → E3) '' {y | ‖(y : E3)‖ = 1} = sphere 0 1 from ?_,
        hssph, show (fun v => j (q v)) '' sphere 0 1 = j '' (q '' sphere 0 1) from
          (image_image j q _).symm, hqsph, hsphere]
      ext v
      exact ⟨fun ⟨y, hy, h⟩ => h ▸ mem_sphere_zero_iff_norm.2 hy,
        fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩)
  exact Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball hk hφ hφr hφS

/-- If a sum is a three-sphere then both summands are three-spheres. -/
theorem nonempty_homeomorph_sphere_summands [T2Space A] [T2Space B] [PreconnectedSpace A]
    [PreconnectedSpace B] (e : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {i₁ : E3 → A}
    {i₂ : E3 → B} {j₁ : A → P} {j₂ : B → P} (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set A).domRestrict j₁))
    (hj₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set B).domRestrict j₂))
    (hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hglue : ∀ x : E3, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) :
    Nonempty (A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Nonempty (B ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : T2Space P := e.symm.t2Space
  obtain ⟨h₁, h₁'⟩ := isLocalHomeomorphOn_injOn hj₁
  obtain ⟨h₂, h₂'⟩ := isLocalHomeomorphOn_injOn hj₂
  obtain ⟨r, hr, hrexp, hrr⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have hr0 : ∀ q, i₁ (r q) ∈ ({i₁ 0}ᶜ : Set A) := fun q h =>
    (hrr ▸ mem_range_self q : r q ∈ ({0}ᶜ : Set E3)) (hi₁.injective h)
  have hc : IsOpenEmbedding fun q => j₁ (i₁ (r q)) :=
    hj₁.comp (f := fun q => (⟨_, hr0 q⟩ : ({i₁ 0}ᶜ : Set A)))
      (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal (hi₁.comp hr))
  obtain ⟨f, hf, hfo, hfS⟩ := boundsBall_of_homeomorph_sphere e hc
  have hfS' : f '' {y | ‖(y : E3)‖ = 1} = j₁ '' (i₁ '' sphere 0 1) := by
    rw [hfS]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 u.2), rfl⟩,
        by simp [hrexp]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨v, hv⟩, by simp [hrexp]⟩
  have hglue₂ : ∀ x : E3, x ≠ 0 → j₂ (i₂ x) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 x)) :=
    fun x hx => by
      rw [hglue _ (Manifold3.inversion_zero_one_ne_zero hx),
        EuclideanGeometry.inversion_inversion 0 one_ne_zero]
  have hinter₂ : j₂ '' {i₂ 0}ᶜ ∩ j₁ '' {i₁ 0}ᶜ = j₂ '' (i₂ '' {0}ᶜ) := by
    rw [inter_comm, hinter]
    ext x
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, Manifold3.inversion_zero_one_ne_zero hv, rfl⟩, (hglue v hv).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, Manifold3.inversion_zero_one_ne_zero hv, rfl⟩, (hglue₂ v hv).symm⟩
  rcases Manifold3.exists_isEmbedding_range_eq_compl_image_ball_of_sum one_lt_rank hi₁ hi₂ h₁ h₁'
      h₂ h₂' hcover hinter hglue hf hfo hfS' with ⟨φ, hφ, hφr, hφS⟩ | ⟨φ, hφ, hφr, hφS⟩
  · have hA := Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball hi₁ hφ hφr hφS
    exact ⟨hA, nonempty_homeomorph_sphere_other e hi₁ hi₂ hj₁ hj₂ hcover hinter hglue hA⟩
  · have hB := Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball hi₂ hφ hφr hφS
    exact ⟨nonempty_homeomorph_sphere_other e hi₂ hi₁ hj₂ hj₁ (by rw [union_comm, hcover]) hinter₂ hglue₂ hB, hB⟩

end KneserMilnor
