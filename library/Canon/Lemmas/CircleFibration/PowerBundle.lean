/-
A power of the projection of a bundle over the circle is again a bundle projection.
-/
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core

/-!
# Multiples of fibred classes

The composition of a locally trivial map with a finite covering of the base is locally trivial, a
fibre being finitely many fibres of the map.  For the power maps of the circle this shows that
every non-zero multiple of a class that fibres over the circle with surface fibres does so too.

* `Bundle.Trivialization.exists_comp_isCoveringMap`: the composed local trivialisation.
* `Manifold3.FibersOverCircle.zpow`: non-zero multiples of a fibred class fibre.
-/

open Bundle Set

namespace Bundle.Trivialization

variable {Z B E F : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace E]
  [TopologicalSpace F] {g : Z → E}

/-- Finitely many trivialisations with pairwise disjoint base sets form one. -/
theorem exists_iUnion {ι : Type*} [Finite ι] [Nonempty ι] (e : ι → Trivialization F g)
    (h : Pairwise fun i j => Disjoint (e i).baseSet (e j).baseSet) :
    ∃ e' : Trivialization F g, e'.baseSet = ⋃ i, (e i).baseSet := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, s.Nonempty →
      ∃ e' : Trivialization F g, e'.baseSet = ⋃ i ∈ s, (e i).baseSet by
    simpa using key Finset.univ Finset.univ_nonempty
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨e a, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨e', he'⟩ := ih
    refine ⟨(e a).disjointUnion e' ?_, ?_⟩
    · rw [he']
      simp only [disjoint_iUnion_right]
      exact fun i hi => h fun hai => ha (hai ▸ hi)
    · show (e a).baseSet ∪ e'.baseSet = _
      rw [he']
      simp [Finset.cons_eq_insert]

/-- Local triviality passes through a finite covering of the base. -/
theorem exists_comp_isCoveringMap {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    [Nonempty I] {c : E → B} (hc : Continuous c) (hg : Continuous g) (e₁ : Trivialization I c)
    {b : B} (hb : b ∈ e₁.baseSet) (hloc : ∀ x, ∃ e : Trivialization F g, x ∈ e.baseSet) :
    ∃ e : Trivialization (I × F) (c ∘ g), b ∈ e.baseSet := by
  classical
  let ζ : I → E := fun i => e₁.toOpenPartialHomeomorph.symm (b, i)
  choose e he using fun i => hloc (ζ i)
  -- the sheet through each point over `b`, cut to the trivialisation there
  have hσ : ∀ i, ContinuousOn (fun x => e₁.toOpenPartialHomeomorph.symm (x, i)) e₁.baseSet :=
    fun i => e₁.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => e₁.mem_target.2 hx
  let T : Set B := ⋂ i, (e₁.baseSet ∩
    (fun x => e₁.toOpenPartialHomeomorph.symm (x, i)) ⁻¹' (e i).baseSet)
  have hT : IsOpen T := isOpen_iInter_of_finite fun i =>
    (hσ i).isOpen_inter_preimage e₁.open_baseSet (e i).open_baseSet
  have hbT : b ∈ T := mem_iInter.2 fun i => ⟨hb, he i⟩
  -- the sheets over `T`
  let W : I → Set E := fun i =>
    e₁.source ∩ (fun z => e₁ z) ⁻¹' {y | y.2 = i} ∩ (e i).baseSet
  have hW : ∀ i, IsOpen (W i) := fun i => (e₁.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_discrete {i} |>.preimage continuous_snd)).inter (e i).open_baseSet
  obtain ⟨e₂, he₂⟩ := exists_iUnion (fun i => (e i).restrOpen (W i) (hW i)) fun i j hij =>
    disjoint_left.2 fun z hz hz' => hij (hz.2.1.2.symm.trans hz'.2.1.2)
  obtain ⟨e', he'⟩ := exists_comp hc hg (e₁.restrOpen T hT) e₂ (by
    intro z hz
    rw [he₂, mem_iUnion]
    have hz1 : z ∈ e₁.source := e₁.mem_source.2 hz.1
    have hzT : c z ∈ e₁.baseSet ∩
        (fun x => e₁.toOpenPartialHomeomorph.symm (x, (e₁ z).2)) ⁻¹' (e (e₁ z).2).baseSet :=
      mem_iInter.1 hz.2 _
    have h2 : e₁.toOpenPartialHomeomorph.symm (c z, (e₁ z).2) = z := by
      rw [show (c z, (e₁ z).2) = e₁ z from Prod.ext (e₁.coe_fst hz1).symm rfl]
      exact e₁.toOpenPartialHomeomorph.left_inv hz1
    have h3 : z ∈ (e (e₁ z).2).baseSet := by
      have h4 := hzT.2
      rw [mem_preimage, h2] at h4
      exact h4
    exact ⟨(e₁ z).2, h3, ⟨hz1, rfl⟩, h3⟩)
  exact ⟨e', he' ▸ ⟨hb, hbT⟩⟩

end Bundle.Trivialization

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] {x₀ : N}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}

/-- **Multiples of fibred classes.**  A positive multiple of a class that fibres over the circle
with compact orientable surfaces as fibres does so too. -/
theorem FibersOverCircle.pow (h : FibersOverCircle φ) {n : ℕ} (hn : 0 < n) :
    FibersOverCircle (φ ^ n) := by
  obtain ⟨f, hf, hS, hφ⟩ := h
  -- all fibres are copies of the fibre over one
  have hloc : ∀ x : Circle, ∃ e : Trivialization (f ⁻¹' {(1 : Circle)}) f, x ∈ e.baseSet :=
    fun x => by
      obtain ⟨e, he⟩ := hf x
      obtain ⟨θ⟩ := Trivialization.nonempty_homeomorph_fiber hf x 1
      exact ⟨e.transFiberHomeomorph θ, he⟩
  obtain ⟨k, C, hCo, hCd, hCu, hCt⟩ := hS 1
  let f' : C(N, Circle) := f ^ (n : ℤ)
  have key : ∀ b : Circle, ∃ (I : Type) (_ : TopologicalSpace I) (_ : DiscreteTopology I)
      (_ : Finite I) (e : Trivialization (I × ↥(f ⁻¹' {(1 : Circle)})) f'),
      b ∈ e.baseSet := by
    intro b
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    obtain ⟨e₁, he₁⟩ := Circle.exists_trivialization_zpow hn' b
    have hfin := Circle.finite_zpow_preimage hn b
    have : Nonempty ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {b}) :=
      Nat.card_pos_iff.1 (by rw [Circle.card_zpow_preimage hn b]; exact hn) |>.1
    obtain ⟨e, he⟩ := Trivialization.exists_comp_isCoveringMap (continuous_zpow (n : ℤ))
      f.continuous e₁ he₁ hloc
    exact ⟨_, _, Finite.instDiscreteTopology, hfin, e, he⟩
  refine ⟨f', fun b => ?_, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨I, _, _, _, e, he⟩ := key b
    obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
    exact ⟨e', he' ▸ he⟩
  · obtain ⟨I, _, _, _, e, he⟩ := key b
    obtain ⟨c, hc⟩ : ∃ c : ℕ, Surface.HasChiMinus (I × ↥(f ⁻¹' {(1 : Circle)})) c := by
      classical
      have := Fintype.ofFinite I
      refine Surface.exists_hasChiMinus_iff.2 ⟨Fintype.card I * k,
        fun j => {(Fintype.equivFin I).symm (finProdFinEquiv.symm j).1} ×ˢ
          C (finProdFinEquiv.symm j).2, fun j => (isOpen_discrete _).prod (hCo _), ?_, ?_, ?_⟩
      · intro i j hij
        show Disjoint (_ ×ˢ _) (_ ×ˢ _)
        rw [Set.disjoint_prod]
        rcases eq_or_ne (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 with h1 | h1
        · exact .inr (hCd fun h2 => hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2)))
        · exact .inl (disjoint_singleton.2 fun h2 => h1 ((Fintype.equivFin I).symm.injective h2))
      · refine eq_univ_iff_forall.2 fun ⟨i, x⟩ => ?_
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hCu.ge (mem_univ x))
        exact mem_iUnion.2 ⟨finProdFinEquiv (Fintype.equivFin I i, j), by simp [hj]⟩
      · intro j
        obtain ⟨g, m, hgm⟩ := hCt (finProdFinEquiv.symm j).2
        refine ⟨g, m, hgm.of_homeomorph ?_⟩
        exact (((Homeomorph.Set.prod _ _).trans (Homeomorph.uniqueProd _ _))).symm
    exact Surface.exists_hasChiMinus_iff.1
      ⟨c, hc.of_homeomorph (e.preimageSingletonHomeomorph he).symm⟩
  · rw [Circle.windingNumber_zpow_apply, hφ, zpow_natCast]
    rfl

/-- The negative of a fibred class fibres. -/
theorem FibersOverCircle.neg (h : FibersOverCircle φ) : FibersOverCircle φ⁻¹ := by
  obtain ⟨f, hf, hS, hφ⟩ := h
  have hset : ∀ b : Circle, (⇑(f ^ (-1 : ℤ)) : N → Circle) ⁻¹' {b} = f ⁻¹' {b⁻¹} := fun b => by
    ext x
    simp [inv_eq_iff_eq_inv]
  refine ⟨f ^ (-1 : ℤ), fun b => ?_, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := hf b⁻¹
    have hb : b ∈ (e.homeomorphComp (Homeomorph.inv Circle)).baseSet := he
    obtain ⟨e', he'⟩ := ((e.homeomorphComp (Homeomorph.inv Circle))).exists_preimage_singleton hb
    have hfun : (Homeomorph.inv Circle ∘ f : N → Circle) = ⇑(f ^ (-1 : ℤ)) := funext fun x => by
      simp
    rw [← hfun]
    exact ⟨e', he' ▸ hb⟩
  · obtain ⟨c, hc⟩ := Surface.exists_hasChiMinus_iff.2 (hS b⁻¹)
    exact Surface.exists_hasChiMinus_iff.1 ⟨c, hc.of_homeomorph (Homeomorph.setCongr (hset b)).symm⟩
  · rw [Circle.windingNumber_zpow_apply, hφ]
    simp

/-- Every non-zero multiple of a fibred class fibres. -/
theorem FibersOverCircle.zpow (h : FibersOverCircle φ) {m : ℤ} (hm : m ≠ 0) :
    FibersOverCircle (φ ^ m) := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast]
    exact h.pow (by omega)
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact h.neg.pow (by omega)

end Manifold3
