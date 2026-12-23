/-
Extending a Seifert fibration with linear shells over the cores of the tubes.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Filling the tubes of a Seifert fibred link complement

Let the complement of the cores of finitely many disjoint tubes of the three-sphere have a Seifert
fibration that consists, over the radii in `(1/2, 2)` of every tube, of the orbits of
`θ • (w, z) = (θ ^ a * w, θ ^ b * z)`. The fibration is replaced inside the unit tubes by these
orbits. This gives a Seifert fibration of the complement of the cores of the tubes with `a = 0`,
in which the other cores are fibres and the tubes with `a = 0` are fibred by meridian circles.

## Main results

* `Manifold3.SeifertFibration.exists_filling`
-/

open Set Metric Topology

namespace Manifold3

namespace SeifertFibration

section Models

variable {X : Type*} [TopologicalSpace X] [T2Space X] {p q : ℤ}

/-- A continuous injection of the solid torus whose image is a neighbourhood of a class and which
carries the fibres of the fibred solid torus to the classes is a local model of a fibration. -/
theorem exists_model_of_injective {r : Setoid X} {x : X}
    (j : Metric.closedBall (0 : ℂ) 1 × Circle → X) (hj : Continuous j)
    (hji : Function.Injective j) (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hN : range j ∈ 𝓝ˢ {y | r y x}) (hsat : ∀ a b, r (j a) b → b ∈ range j)
    (hrel : ∀ a b, r (j a) (j b) ↔ (fibredSolidTorus p q).r a b) :
    ∃ (N : Set X) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y x} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  set e := (hj.isClosedEmbedding hji).isEmbedding.toHomeomorph
  refine ⟨range j, p, q, e.symm, hN, ?_, hpq, hq, fun a b => ?_⟩
  · rintro _ ⟨a, rfl⟩ b hb
    exact hsat a b hb
  · obtain ⟨u, rfl⟩ := e.surjective a
    obtain ⟨v, rfl⟩ := e.surjective b
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hrel u v

omit [T2Space X] in
/-- A local model of a fibration in an open set closed under it is one in the whole space. -/
theorem exists_model_of_isOpenEmbedding {Y : Type*} [TopologicalSpace Y] {r : Setoid X}
    {r' : Setoid Y} {ι : Y → X} (hι : IsOpenEmbedding ι) {y : Y}
    (hsat : ∀ a b, r (ι a) b → b ∈ range ι) (hrel : ∀ a b, r (ι a) (ι b) ↔ r' a b)
    (h : ∃ (N : Set Y) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {z | r' z y} ∧ (∀ a ∈ N, ∀ b, r' a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r' a b ↔ (fibredSolidTorus p q).r (e a) (e b)) :
    ∃ (N : Set X) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {z | r z (ι y)} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  obtain ⟨N, p, q, e, hN, hNsat, hpq, hq, he⟩ := h
  set k := hι.isEmbedding.homeomorphImage N
  refine ⟨ι '' N, p, q, k.symm.trans e, ?_, ?_, hpq, hq, fun a b => ?_⟩
  · rw [mem_nhdsSet_iff_forall]
    intro z hz
    obtain ⟨z', rfl⟩ := hsat y z (r.symm hz)
    exact hι.isOpenMap.image_mem_nhds (mem_nhdsSet_iff_forall.1 hN z' ((hrel z' y).1 hz))
  · rintro _ ⟨a, ha, rfl⟩ b hb
    obtain ⟨b', rfl⟩ := hsat a b hb
    exact ⟨b', hNsat a ha b' ((hrel a b').1 hb), rfl⟩
  · obtain ⟨u, rfl⟩ := k.surjective a
    obtain ⟨v, rfl⟩ := k.surjective b
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, k.symm_apply_apply, k.symm_apply_apply,
      ← he]
    exact hrel _ _

end Models

/-- The orbit map of the linear action of type `(a, b)` on `S¹ × ℂ`. -/
private theorem norm_orbit (b : ℤ) (θ : Circle) (z : ℂ) :
    ‖((θ ^ b : Circle) : ℂ) * z‖ = ‖z‖ := by
  rw [norm_mul, Circle.norm_coe, one_mul]

variable {U : Set Canon.SphereThree} {ι : Type*} [Finite ι]

/-- **Filling.** Inside the tubes with linear shells the fibration is continued linearly: over
the cores of the tubes with `a = 0` it is not defined, and there the tubes are fibred by meridian
circles; the other cores become fibres. -/
theorem exists_filling (S : SeifertFibration ↥U) (hUo : IsOpen U)
    {g : ι → Circle × ℂ → Canon.SphereThree} (hg : ∀ i, IsOpenEmbedding (g i))
    (hdis : Pairwise fun i j => Disjoint (range (g i)) (range (g j))) {a b : ι → ℤ}
    (hab : ∀ i, IsCoprime (a i) (b i)) (hU : U = (⋃ i, range fun w => g i (w, (0 : ℂ)))ᶜ)
    (hshell : ∀ i, S.HasLinearShell (g i) (a i) (b i) (Ioo (1 / 2) 2))
    {U₁ : Set Canon.SphereThree}
    (hU₁ : U₁ = (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, (0 : ℂ)))ᶜ) :
    ∃ S₁ : SeifertFibration ↥U₁,
      (∀ i, a i ≠ 0 → ∀ x ∈ range (fun w => g i (w, (0 : ℂ))), ∀ y,
        S₁.SameFibre x y ↔ y ∈ range fun w => g i (w, (0 : ℂ))) ∧
      (∀ i, a i = 0 → S₁.HasLinearShell (g i) 0 1 (Ioo 0 2)) ∧
      ∀ x y, (∀ i, x ∉ g i '' (univ ×ˢ closedBall 0 1)) →
        (S₁.SameFibre x y ↔ S.SameFibre x y) := by
  -- distinct tubes do not meet
  have hginj : ∀ {i j} {p q : Circle × ℂ}, g i p = g j q → i = j ∧ p = q := by
    intro i j p q h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (hg i).injective h⟩
    · exact ((hdis hij).le_bot ⟨⟨p, rfl⟩, ⟨q, h.symm⟩⟩).elim
  set D : Set Canon.SphereThree := ⋃ i, g i '' (univ ×ˢ ball 0 1) with hD
  set D' : Set Canon.SphereThree := ⋃ i, g i '' (univ ×ˢ closedBall 0 1) with hD'
  have hmemD : ∀ i w z, g i (w, z) ∈ D ↔ ‖z‖ < 1 := by
    intro i w z
    simp only [hD, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, mem_ball_zero_iff]
    exact ⟨fun ⟨j, q, hq, h⟩ => by obtain ⟨rfl, rfl⟩ := hginj h; exact hq,
      fun h => ⟨i, (w, z), h, rfl⟩⟩
  have hmemD' : ∀ i w z, g i (w, z) ∈ D' ↔ ‖z‖ ≤ 1 := by
    intro i w z
    simp only [hD', mem_iUnion, mem_image, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff]
    exact ⟨fun ⟨j, q, hq, h⟩ => by obtain ⟨rfl, rfl⟩ := hginj h; exact hq,
      fun h => ⟨i, (w, z), h, rfl⟩⟩
  have hDD' : D ⊆ D' := iUnion_mono fun i => image_mono (prod_mono_right ball_subset_closedBall)
  have hDU : ∀ {x}, x ∉ D → x ∈ U := by
    intro x hx
    rw [hU, mem_compl_iff, mem_iUnion]
    rintro ⟨i, w, rfl⟩
    exact hx ((hmemD i w 0).2 (by simp))
  have hUU₁ : U ⊆ U₁ := by
    rw [hU, hU₁]
    exact compl_subset_compl.2 (iUnion₂_subset fun i _ => subset_iUnion_of_subset i subset_rfl)
  have hU₁mem : ∀ i w z, g i (w, z) ∈ U₁ ↔ a i = 0 → z ≠ 0 := by
    intro i w z
    simp only [hU₁, mem_compl_iff, mem_iUnion, mem_range, mem_ofPred_eq, exists_prop, not_exists,
      not_and]
    constructor
    · rintro h hai rfl
      exact h i hai w rfl
    · intro h j hj v hv
      obtain ⟨rfl, hvz⟩ := hginj hv
      exact h hj (congrArg Prod.snd hvz).symm
  have hU₁o : IsOpen U₁ := by
    rw [hU₁, isOpen_compl_iff]
    exact (toFinite _).isClosed_biUnion fun i _ => (isCompact_range
      ((hg i).continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  -- the old fibres respect the unit tubes
  have hopen : ∀ {i w z y}, ‖z‖ < 1 → S.SameFibre (g i (w, z)) y →
      y ∈ g i '' (univ ×ˢ ball 0 1) := by
    intro i w z y hz h
    obtain ⟨hx, hy, h⟩ := h
    set T := g i '' (univ ×ˢ ball 0 1)
    set T' := g i '' (univ ×ˢ closedBall 0 1)
    have hTo : IsOpen T := (hg i).isOpenMap _ (isOpen_univ.prod isOpen_ball)
    have hT'c : IsClosed T' :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image (hg i).continuous).isClosed
    have hF : IsPreconnected (Subtype.val '' {v | S.fibres v ⟨_, hx⟩}) :=
      (S.isConnected_fibre _).isPreconnected.image _ continuous_subtype_val.continuousOn
    have hsub : Subtype.val '' {v | S.fibres v ⟨_, hx⟩} ⊆ T ∪ T'ᶜ := by
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvT : (v : Canon.SphereThree) ∈ T'
      · obtain ⟨⟨w', z'⟩, ⟨-, hz'⟩, hve⟩ := hvT
        rw [mem_closedBall_zero_iff] at hz'
        rcases hz'.lt_or_eq with h1 | h1
        · exact Or.inl ⟨(w', z'), ⟨trivial, mem_ball_zero_iff.2 h1⟩, hve⟩
        · have hfib : S.SameFibre (g i (w', z')) (g i (w, z)) := by
            rw [hve]
            exact ⟨v.2, hx, hv⟩
          obtain ⟨θ, hθ⟩ := (hshell i w' z' (by rw [h1]; norm_num) _).1 hfib
          rw [show z = _ from congrArg Prod.snd (hginj hθ).2, norm_orbit, h1] at hz
          exact absurd hz (lt_irrefl _)
      · exact Or.inr hvT
    have hdisj : Disjoint T T'ᶜ :=
      disjoint_compl_right_iff_subset.2 (image_mono (prod_mono_right ball_subset_closedBall))
    refine hF.subset_left_of_subset_union hTo hT'c.isOpen_compl hdisj hsub
      ⟨g i (w, z), ⟨⟨_, hx⟩, S.fibres.refl _, rfl⟩, (w, z), ⟨trivial, mem_ball_zero_iff.2 hz⟩, rfl⟩
      ⟨⟨y, hy⟩, S.fibres.symm h, rfl⟩
  have hout : ∀ {x y}, x ∉ D' → S.SameFibre x y → y ∉ D' := by
    intro x y hx h hy
    simp only [hD', mem_iUnion] at hy
    obtain ⟨i, ⟨w, z⟩, ⟨-, hz⟩, rfl⟩ := hy
    rw [mem_closedBall_zero_iff] at hz
    rcases hz.lt_or_eq with h1 | h1
    · obtain ⟨⟨w', z'⟩, ⟨-, hz'⟩, rfl⟩ := hopen h1 h.symm
      exact hx (hDD' ((hmemD i w' z').2 (mem_ball_zero_iff.1 hz')))
    · obtain ⟨θ, rfl⟩ := (hshell i w z (by rw [h1]; norm_num) _).1 h.symm
      exact hx ((hmemD' _ _ _).2 (by rw [norm_orbit, h1]))
  -- the new relation
  let R : Canon.SphereThree → Canon.SphereThree → Prop := fun x y =>
    (∃ i w z, ‖z‖ < 1 ∧ x = g i (w, z) ∧
      ∃ θ : Circle, y = g i (θ ^ a i * w, ((θ ^ b i : Circle) : ℂ) * z)) ∨
      (x ∉ D ∧ y ∉ D ∧ S.SameFibre x y)
  have horb : ∀ {i w z}, ‖z‖ < 2 → ∀ y, R (g i (w, z)) y ↔
      ∃ θ : Circle, y = g i (θ ^ a i * w, ((θ ^ b i : Circle) : ℂ) * z) := by
    intro i w z hz y
    rcases lt_or_ge ‖z‖ 1 with h1 | h1
    · refine ⟨?_, fun h => Or.inl ⟨i, w, z, h1, rfl, h⟩⟩
      rintro (⟨j, w', z', -, he, h⟩ | ⟨hx, -⟩)
      · obtain ⟨rfl, hwz⟩ := hginj he
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hwz
        exact h
      · exact absurd ((hmemD i w z).2 h1) hx
    · have hs := hshell i w z ⟨by linarith, hz⟩ y
      refine ⟨?_, fun h => Or.inr ⟨fun hx => ?_, fun hy => ?_, hs.2 h⟩⟩
      · rintro (⟨j, w', z', hz', he, -⟩ | ⟨-, -, h⟩)
        · rw [show z = z' from congrArg Prod.snd (hginj he).2] at h1
          linarith
        · exact hs.1 h
      · linarith [(hmemD i w z).1 hx]
      · obtain ⟨θ, rfl⟩ := h
        rw [hmemD, norm_orbit] at hy
        linarith
  let r : Setoid ↥U₁ :=
    { r := fun x y => R x y
      iseqv :=
        { refl := fun x => by
            by_cases hx : (x : Canon.SphereThree) ∈ D
            · simp only [hD, mem_iUnion] at hx
              obtain ⟨i, ⟨w, z⟩, ⟨-, hz⟩, hx⟩ := hx
              exact Or.inl ⟨i, w, z, mem_ball_zero_iff.1 hz, hx.symm, 1, by simp [hx]⟩
            · exact Or.inr ⟨hx, hx, S.sameFibre_self (hDU hx)⟩
          symm := by
            rintro x y (⟨i, w, z, hz, hx, θ, hy⟩ | ⟨hx, hy, h⟩)
            · refine Or.inl ⟨i, _, _, ?_, hy, θ⁻¹, ?_⟩
              · rwa [norm_orbit]
              · rw [hx, inv_zpow, inv_zpow, inv_mul_cancel_left, ← mul_assoc, ← Circle.coe_mul,
                  inv_mul_cancel, Circle.coe_one, one_mul]
            · exact Or.inr ⟨hy, hx, h.symm⟩
          trans := by
            rintro x y z' (⟨i, w, z, hz, hx, θ, hy⟩ | ⟨hx, hy, h⟩) h'
            · refine Or.inl ⟨i, w, z, hz, hx, ?_⟩
              rw [hy] at h'
              obtain ⟨η, hη⟩ := (horb (by rw [norm_orbit]; linarith) _).1 h'
              refine ⟨η * θ, ?_⟩
              rw [hη, mul_zpow, mul_zpow, Circle.coe_mul, mul_assoc, mul_assoc]
            · rcases h' with ⟨i, w, z, hz, hy', -⟩ | ⟨-, hz', h'⟩
              · exact absurd (hy' ▸ (hmemD i w z).2 hz) hy
              · exact Or.inr ⟨hx, hz', h.trans h'⟩ } }
  -- the local models
  have hloc : ∀ x : ↥U₁, ∃ (N : Set ↥U₁) (p q : ℤ)
      (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y x} ∧ (∀ s ∈ N, ∀ t, r s t → t ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ s t : N, r s t ↔ (fibredSolidTorus p q).r (e s) (e t) := by
    rintro ⟨x, hx⟩
    by_cases hxD : x ∈ D'
    · simp only [hD', mem_iUnion] at hxD
      obtain ⟨i, ⟨w₀, z₀⟩, ⟨-, hz₀⟩, rfl⟩ := hxD
      rw [mem_closedBall_zero_iff] at hz₀
      -- the fibre through the point
      have hfib : ∀ y : ↥U₁, r y ⟨_, hx⟩ → ∃ θ : Circle,
          (y : Canon.SphereThree) = g i (θ ^ a i * w₀, ((θ ^ b i : Circle) : ℂ) * z₀) :=
        fun y hy => (horb (by linarith) _).1 (r.symm hy)
      rcases eq_or_ne (a i) 0 with hai | hai
      · -- meridian circles
        have hbi : b i = 1 ∨ b i = -1 := Int.isUnit_eq_one_or (isCoprime_zero_left.1 (hai ▸ hab i))
        have hr₀ : 0 < ‖z₀‖ := norm_pos_iff.2 ((hU₁mem i w₀ z₀).1 hx hai)
        set j₀ : Metric.closedBall (0 : ℂ) 1 × Circle → Circle × ℂ := fun s =>
          (Circle.exp (s.1 : ℂ).re * w₀,
            ((‖z₀‖ * (1 + (s.1 : ℂ).im / 2) : ℝ) : ℂ) * (s.2 : ℂ)) with hj₀
        have hpos : ∀ s : Metric.closedBall (0 : ℂ) 1 × Circle,
            0 < ‖z₀‖ * (1 + (s.1 : ℂ).im / 2) ∧ ‖(j₀ s).2‖ = ‖z₀‖ * (1 + (s.1 : ℂ).im / 2) ∧
              ‖(j₀ s).2‖ < 2 := by
          intro s
          have h1 := (abs_le.1 ((Complex.abs_im_le_norm (s.1 : ℂ)).trans
            (mem_closedBall_zero_iff.1 s.1.2)))
          have hp : 0 < ‖z₀‖ * (1 + (s.1 : ℂ).im / 2) := mul_pos hr₀ (by linarith)
          have hn : ‖(j₀ s).2‖ = ‖z₀‖ * (1 + (s.1 : ℂ).im / 2) := by
            rw [hj₀, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
              Real.norm_of_nonneg hp.le]
          refine ⟨hp, hn, ?_⟩
          rw [hn]
          nlinarith
        have hmem : ∀ s, g i (j₀ s) ∈ U₁ := fun s => (hU₁mem i _ _).2 fun _ h => by
          have := (hpos s).2.1
          rw [show (j₀ s).2 = 0 from h, norm_zero] at this
          linarith [(hpos s).1]
        have horb₀ : ∀ s y, R (g i (j₀ s)) y ↔ ∃ θ : Circle, y = g i (j₀ (s.1, θ)) := by
          intro s y
          rw [show g i (j₀ s) = g i ((j₀ s).1, (j₀ s).2) from rfl, horb (hpos s).2.2]
          simp only [hj₀, hai, zpow_zero, one_mul]
          constructor
          · rintro ⟨θ, rfl⟩
            refine ⟨θ ^ b i * s.2, ?_⟩
            rw [Circle.coe_mul, mul_left_comm]
          · rintro ⟨θ, rfl⟩
            refine ⟨(θ / s.2) ^ b i, ?_⟩
            rw [← zpow_mul, show b i * b i = 1 by rcases hbi with h | h <;> rw [h] <;> norm_num,
              zpow_one, Circle.coe_div, mul_left_comm, div_mul_cancel₀ _ s.2.coe_ne_zero]
        refine exists_model_of_injective (p := 0) (q := 1)
          (fun s => (⟨g i (j₀ s), hmem s⟩ : ↥U₁)) ?_ ?_ isCoprime_one_right one_ne_zero ?_ ?_ ?_
        · exact ((hg i).continuous.comp (by rw [hj₀]; fun_prop)).subtype_mk _
        · intro s t h
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hg i).injective (congrArg Subtype.val h))
          have hn : ‖(j₀ s).2‖ = ‖(j₀ t).2‖ := congrArg norm h2
          rw [(hpos s).2.1, (hpos t).2.1] at hn
          have him : (s.1 : ℂ).im = (t.1 : ℂ).im := by
            nlinarith [mul_left_cancel₀ hr₀.ne' hn]
          have hre : (s.1 : ℂ).re = (t.1 : ℂ).re := by
            obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_right_cancel h1)
            have hs1 := abs_le.1 ((Complex.abs_re_le_norm (s.1 : ℂ)).trans
              (mem_closedBall_zero_iff.1 s.1.2))
            have ht1 := abs_le.1 ((Complex.abs_re_le_norm (t.1 : ℂ)).trans
              (mem_closedBall_zero_iff.1 t.1.2))
            rcases lt_trichotomy m 0 with hm0 | rfl | hm0
            · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
              nlinarith [Real.two_le_pi]
            · simpa using hm
            · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
              nlinarith [Real.two_le_pi]
          have hst : s.1 = t.1 := Subtype.ext (Complex.ext hre him)
          refine Prod.ext hst (Circle.coe_inj.1 ?_)
          simp only [hj₀, him] at h2
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (him ▸ (hpos s).1.ne')) h2
        · rw [mem_nhdsSet_iff_forall]
          intro y hy
          obtain ⟨θ, hθ⟩ := hfib y hy
          rw [hai, zpow_zero, one_mul] at hθ
          set V : Set (Circle × ℂ) := {v | (((v.1 / w₀ : Circle) : ℂ)) ∈ Complex.slitPlane} ∩
            (fun v => Complex.arg ((v.1 / w₀ : Circle) : ℂ) ^ 2 +
              ((‖v.2‖ / ‖z₀‖ - 1) * 2) ^ 2) ⁻¹' Iio 1 with hV
          have hVo : IsOpen V := by
            refine ContinuousOn.isOpen_inter_preimage (fun v hv => ?_)
              (Complex.isOpen_slitPlane.preimage (by fun_prop)) isOpen_Iio
            refine (ContinuousAt.add (ContinuousAt.pow ?_ 2) (by fun_prop)).continuousWithinAt
            exact (Complex.continuousAt_arg hv).comp (f := fun v : Circle × ℂ =>
              ((v.1 / w₀ : Circle) : ℂ)) (by fun_prop)
          have hyV : (y : Canon.SphereThree) ∈ g i '' V := by
            refine ⟨_, ⟨?_, ?_⟩, hθ.symm⟩
            · show ((w₀ / w₀ : Circle) : ℂ) ∈ Complex.slitPlane
              rw [div_self', Circle.coe_one]
              exact Complex.one_mem_slitPlane
            · show Complex.arg ((w₀ / w₀ : Circle) : ℂ) ^ 2 +
                ((‖((θ ^ b i : Circle) : ℂ) * z₀‖ / ‖z₀‖ - 1) * 2) ^ 2 < 1
              rw [div_self', Circle.coe_one, Complex.arg_one, norm_orbit, div_self hr₀.ne']
              norm_num
          refine Filter.mem_of_superset
            ((((hg i).isOpenMap _ hVo).preimage continuous_subtype_val).mem_nhds hyV) ?_
          rintro v ⟨⟨w, z⟩, ⟨-, hwz⟩, hv⟩
          have hwz' : Complex.arg ((w / w₀ : Circle) : ℂ) ^ 2 +
              ((‖z‖ / ‖z₀‖ - 1) * 2) ^ 2 < 1 := hwz
          have hz : z ≠ 0 := fun h => by
            rw [h, norm_zero, zero_div] at hwz'
            nlinarith
          refine ⟨(⟨⟨Complex.arg ((w / w₀ : Circle) : ℂ), (‖z‖ / ‖z₀‖ - 1) * 2⟩, ?_⟩,
            ⟨z / (‖z‖ : ℂ), by simp [Submonoid.unitSphere, hz]⟩), Subtype.ext ?_⟩
          · rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
            exact hwz'.le
          · show g i (j₀ _) = _
            rw [← hv]
            congr 1
            refine Prod.ext ?_ ?_
            · show Circle.exp (Complex.arg ((w / w₀ : Circle) : ℂ)) * w₀ = w
              rw [Circle.exp_arg, div_mul_cancel]
            · show ((‖z₀‖ * (1 + (‖z‖ / ‖z₀‖ - 1) * 2 / 2) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) = z
              rw [show ‖z₀‖ * (1 + (‖z‖ / ‖z₀‖ - 1) * 2 / 2) = ‖z‖ by field_simp; ring]
              rw [mul_div_cancel₀]
              exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
        · intro s t h
          obtain ⟨θ, hθ⟩ := (horb₀ s t).1 h
          exact ⟨(s.1, θ), Subtype.ext hθ.symm⟩
        · intro s t
          show R _ _ ↔ ∃ θ : Circle, (t.1 : ℂ) = (θ ^ (0 : ℤ) : Circle) * (s.1 : ℂ) ∧
            t.2 = θ ^ (1 : ℤ) * s.2
          simp only [zpow_zero, Circle.coe_one, one_mul, zpow_one]
          rw [horb₀]
          constructor
          · rintro ⟨θ, h⟩
            have hn : ‖(j₀ (t.1, t.2)).2‖ = ‖(j₀ (s.1, θ)).2‖ :=
              congrArg (fun p => ‖p.2‖) ((hg i).injective h)
            rw [(hpos _).2.1, (hpos _).2.1] at hn
            have h1 := congrArg Prod.fst ((hg i).injective h)
            refine ⟨t.2 / s.2, ?_, (div_mul_cancel _ _).symm⟩
            obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_right_cancel h1)
            have hs1 := abs_le.1 ((Complex.abs_re_le_norm (s.1 : ℂ)).trans
              (mem_closedBall_zero_iff.1 s.1.2))
            have ht1 := abs_le.1 ((Complex.abs_re_le_norm (t.1 : ℂ)).trans
              (mem_closedBall_zero_iff.1 t.1.2))
            refine Complex.ext ?_ (by nlinarith [mul_left_cancel₀ hr₀.ne' hn])
            rcases lt_trichotomy m 0 with hm0 | rfl | hm0
            · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
              nlinarith [Real.two_le_pi]
            · simpa using hm
            · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
              nlinarith [Real.two_le_pi]
          · rintro ⟨θ, h, -⟩
            exact ⟨t.2, by rw [Subtype.ext h.symm]⟩
      · -- the core becomes a fibre
        set j₀ : Metric.closedBall (0 : ℂ) 1 × Circle → Circle × ℂ := fun s =>
          (s.2, (3 / 2 : ℂ) * (s.1 : ℂ)) with hj₀
        have hn : ∀ s, ‖(j₀ s).2‖ ≤ 3 / 2 := fun s => by
          rw [hj₀, norm_mul]
          have := mem_closedBall_zero_iff.1 s.1.2
          norm_num
          linarith
        refine exists_model_of_injective (p := b i) (q := a i)
          (fun s => (⟨g i (j₀ s), (hU₁mem i _ _).2 fun h => absurd h hai⟩ : ↥U₁)) ?_ ?_
          (hab i).symm hai ?_ ?_ ?_
        · exact ((hg i).continuous.comp (by rw [hj₀]; fun_prop)).subtype_mk _
        · intro s t h
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hg i).injective (congrArg Subtype.val h))
          exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num) h2)) h1
        · rw [mem_nhdsSet_iff_forall]
          intro y hy
          obtain ⟨θ, hθ⟩ := hfib y hy
          refine Filter.mem_of_superset ((((hg i).isOpenMap _ (isOpen_univ.prod
            (isOpen_ball (x := (0 : ℂ)) (ε := 3 / 2)))).preimage continuous_subtype_val).mem_nhds
              ⟨_, ⟨trivial, ?_⟩, hθ.symm⟩) ?_
          · rw [mem_ball_zero_iff, norm_orbit]
            linarith
          · rintro v ⟨⟨w, z⟩, ⟨-, hz⟩, hv⟩
            refine ⟨(⟨(2 / 3 : ℂ) * z, ?_⟩, w), Subtype.ext ?_⟩
            · rw [mem_closedBall_zero_iff, norm_mul]
              rw [mem_ball_zero_iff] at hz
              norm_num
              linarith
            · show g i (w, (3 / 2 : ℂ) * ((2 / 3 : ℂ) * z)) = _
              rw [← hv]
              congr 2
              ring
        · intro s t h
          obtain ⟨θ, hθ⟩ := (horb (by linarith [hn s]) _).1 h
          refine ⟨(⟨((θ ^ b i : Circle) : ℂ) * s.1, ?_⟩, θ ^ a i * s.2), Subtype.ext ?_⟩
          · rw [mem_closedBall_zero_iff, norm_orbit]
            exact mem_closedBall_zero_iff.1 s.1.2
          · show g i (j₀ _) = _
            rw [hθ]
            simp only [hj₀, mul_left_comm]
        · intro s t
          show R (g i (j₀ s)) (g i (j₀ t)) ↔ ∃ θ : Circle,
            (t.1 : ℂ) = (θ ^ b i : Circle) * (s.1 : ℂ) ∧ t.2 = θ ^ a i * s.2
          rw [show g i (j₀ s) = g i ((j₀ s).1, (j₀ s).2) from rfl, horb (by linarith [hn s])]
          refine exists_congr fun θ => ?_
          rw [(hg i).injective.eq_iff, Prod.ext_iff, and_comm]
          simp only [hj₀, mul_left_comm (((θ ^ b i : Circle) : ℂ)), mul_right_inj' (by norm_num :
            (3 / 2 : ℂ) ≠ 0)]
    · -- away from the tubes the old fibres
      have hWo : IsOpen {u : ↥U | (u : Canon.SphereThree) ∉ D'} :=
        (isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod (isCompact_closedBall _ _)).image
          (hg i).continuous).isClosed).isOpen_compl.preimage continuous_subtype_val
      set W := {u : ↥U | (u : Canon.SphereThree) ∉ D'}
      have hWsat : ∀ u ∈ W, ∀ v, S.fibres u v → v ∈ W := fun u hu v h =>
        hout hu ⟨u.2, v.2, h⟩
      let κ : W → ↥U₁ := fun u => ⟨u.1.1, hUU₁ u.1.2⟩
      have hκ : IsOpenEmbedding κ := by
        have h1 : IsOpenEmbedding fun u : W => ((u : ↥U) : Canon.SphereThree) :=
          hUo.isOpenEmbedding_subtypeVal.comp hWo.isOpenEmbedding_subtypeVal
        exact IsOpenEmbedding.of_comp κ hU₁o.isOpenEmbedding_subtypeVal h1
      have hxU : x ∈ U := hDU fun h => hxD (hDD' h)
      refine exists_model_of_isOpenEmbedding hκ (y := ⟨⟨x, hxU⟩, hxD⟩) ?_ ?_
        (exists_nhds_restrict S.exists_nhds W hWo hWsat ⟨⟨x, hxU⟩, hxD⟩)
      · intro u v h
        rcases h with ⟨i, w, z, hz, he, -⟩ | ⟨-, -, h⟩
        · exact absurd (he ▸ hDD' ((hmemD i w z).2 hz)) u.2
        · exact ⟨⟨⟨v, h.2.1⟩, hout u.2 h⟩, rfl⟩
      · intro u v
        refine ⟨?_, fun h => Or.inr ⟨fun h' => u.2 (hDD' h'), fun h' => v.2 (hDD' h'),
          u.1.2, v.1.2, h⟩⟩
        rintro (⟨i, w, z, hz, he, -⟩ | ⟨-, -, _, _, h⟩)
        · exact absurd (he ▸ hDD' ((hmemD i w z).2 hz)) u.2
        · exact h
  refine ⟨SeifertFibration.ofLocalModels (isOrientableManifold_sphere.of_isOpen hU₁o) r hloc,
    ?_, ?_, ?_⟩
  · rintro i hai _ ⟨w, rfl⟩ y
    constructor
    · rintro ⟨hx, hy, h⟩
      obtain ⟨θ, rfl⟩ := (horb (i := i) (w := w) (z := 0) (by simp) y).1 h
      exact ⟨θ ^ a i * w, by simp⟩
    · rintro ⟨v, rfl⟩
      refine ⟨(hU₁mem i w 0).2 fun h => absurd h hai, (hU₁mem i v 0).2 fun h => absurd h hai,
        (horb (by simp) _).2 ⟨Circle.exp (Complex.arg ((v / w : Circle) : ℂ) / a i), ?_⟩⟩
      rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hai),
        Circle.exp_arg, div_mul_cancel, mul_zero]
  · intro i hai w z hz y
    have hbi : b i = 1 ∨ b i = -1 := Int.isUnit_eq_one_or (isCoprime_zero_left.1 (hai ▸ hab i))
    have hbb : b i * b i = 1 := by rcases hbi with h | h <;> rw [h] <;> norm_num
    have hz0 : z ≠ 0 := norm_pos_iff.1 hz.1
    constructor
    · rintro ⟨hx, hy, h⟩
      obtain ⟨θ, rfl⟩ := (horb (i := i) (w := w) (z := z) hz.2 y).1 h
      exact ⟨θ ^ b i, by simp [hai]⟩
    · rintro ⟨θ, rfl⟩
      refine ⟨(hU₁mem i w z).2 fun _ => hz0,
        (hU₁mem i _ _).2 fun _ => mul_ne_zero (Circle.coe_ne_zero _) hz0,
        (horb hz.2 _).2 ⟨θ ^ b i, ?_⟩⟩
      show g i _ = _
      simp only [hai, ← zpow_mul, hbb, zpow_zero, one_mul, zpow_one]
  · intro x y hx
    have hx' : x ∉ D' := by simpa only [hD', mem_iUnion, not_exists] using hx
    constructor
    · rintro ⟨_, _, h⟩
      rcases h with ⟨i, w, z, hz, he, -⟩ | ⟨-, -, h⟩
      · exact absurd ((show x = g i (w, z) from he).symm ▸ hDD' ((hmemD i w z).2 hz)) hx'
      · exact h
    · intro h
      exact ⟨hUU₁ h.1, hUU₁ h.2.1, Or.inr ⟨fun h' => hx' (hDD' h'),
        fun h' => hout hx' h (hDD' h'), h⟩⟩

end SeifertFibration

end Manifold3
