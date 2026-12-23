import Canon.Bridge.Proofs.Heegaard.Waldhausen.CollarPaste
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# A homeomorphism of smoothly split three-manifolds made a diffeomorphism

If a homeomorphism of compact smooth three-manifolds carries the two sides of a regular zero level
to the two sides of another, a diffeomorphism does so too. The restriction to the surfaces is
isotopic to a diffeomorphism. The homeomorphism becomes the product with it along the collars,
and is then straightened by an isotopy that is fixed near the surface and so keeps the sides.

Route: the straightening is the smoothing of homeomorphisms of three-manifolds relative to a
closed set where they are regular; no uniqueness of smooth structures is cited.

## Main results

* `Manifold3.exists_diffeomorph_collar_eq`
* `Manifold3.exists_diffeomorph_of_homeomorph_sides`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Manifold3

/-- A homeomorphism isotopic to the identity relative to a set that holds the zeros of a
continuous function keeps the sign of the function. -/
theorem sign_eq_of_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set X} {φ : X ≃ₜ X}
    (hφ : Canon.IsIsotopicToIdRel A φ) {g : X → ℝ} (hg : Continuous g)
    (hA : ∀ x, g x = 0 → x ∈ A) (x : X) :
    (0 < g (φ x) ↔ 0 < g x) ∧ (g (φ x) = 0 ↔ g x = 0) := by
  obtain ⟨G, hG, hG0, hG1, hGA⟩ := hφ
  by_cases hx : g x = 0
  · have h : φ x = x := congrArg Prod.snd ((hG1 x).symm.trans (hGA 1 x (hA x hx)))
    rw [h]
    exact ⟨Iff.rfl, Iff.rfl⟩
  let γ : I → ℝ := fun s => g (G (s, x)).2
  have hγ : Continuous γ := hg.comp (continuous_snd.comp (G.continuous.comp (by fun_prop)))
  have hne : ∀ s, γ s ≠ 0 := fun s h0 => by
    have h1 : G (s, (G (s, x)).2) = G (s, x) := by
      rw [hGA s _ (hA _ h0)]
      exact Prod.ext (hG (s, x)).symm rfl
    have h2 : (G (s, x)).2 = x := congrArg Prod.snd (G.injective h1)
    exact hx (by rw [← h2]; exact h0)
  have h0 : γ 0 = g x := by simp [γ, hG0]
  have h1 : γ 1 = g (φ x) := by simp [γ, hG1]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, iff_of_false (h1 ▸ hne 1) hx⟩
  · by_contra hcon
    obtain ⟨s, hs⟩ := intermediate_value_univ (0 : I) 1 hγ
      (show (0 : ℝ) ∈ Icc (γ 0) (γ 1) from ⟨h0 ▸ not_lt.1 hcon, h1 ▸ h.le⟩)
    exact hne s hs
  · by_contra hcon
    obtain ⟨s, hs⟩ := intermediate_value_univ (1 : I) 0 hγ
      (show (0 : ℝ) ∈ Icc (γ 1) (γ 0) from ⟨h1 ▸ not_lt.1 hcon, h0 ▸ h.le⟩)
    exact hne s hs

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [CompactSpace N] in
/-- A homeomorphism that carries the sign of one continuous function to that of another, with
zeros in the middles of two collars, gives a diffeomorphism that does so and restricts on the middle
to any diffeomorphism isotopic to the restriction of the homeomorphism. -/
theorem exists_diffeomorph_collar_eq {S S' : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S']
    [CompactSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    {c : S × ℝ → M} (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) (hci : Injective c)
    {c' : S' × ℝ → N} (hc' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c')
    (hci' : Injective c') {g : M → ℝ} {g' : N → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (hpos : ∀ s t, 0 < g (c (s, t)) ↔ 0 < t) (hzero : ∀ s t, g (c (s, t)) = 0 ↔ t = 0)
    (hsub : ∀ x, g x = 0 → x ∈ range c) (hpos' : ∀ s t, 0 < g' (c' (s, t)) ↔ 0 < t)
    (hzero' : ∀ s t, g' (c' (s, t)) = 0 ↔ t = 0) (hsub' : ∀ x, g' x = 0 → x ∈ range c')
    (F : M ≃ₜ N) (hFp : ∀ x, 0 < g x ↔ 0 < g' (F x)) (hFz : ∀ x, g x = 0 ↔ g' (F x) = 0)
    {b : S ≃ₜ S'} (hb : ∀ s, F (c (s, 0)) = c' (b s, 0)) (φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S')
    (hiso : Canon.AreIsotopic b φ.toHomeomorph) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, 0 < g x ↔ 0 < g' (Φ x)) ∧
      (∀ x, g x = 0 ↔ g' (Φ x) = 0) ∧ ∀ s, Φ (c (s, 0)) = c' (φ s, 0) := by
  have hco : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous hci hc.isLocalHomeomorph.isOpenMap
  have hco' : IsOpenEmbedding c' := .of_continuous_injective_isOpenMap hc'.contMDiff.continuous
    hci' hc'.isLocalHomeomorph.isOpenMap
  obtain ⟨F', hF'p, hF'z, hF'c⟩ := CollarPaste.exists_homeomorph_collar_eq hco hpos hzero hsub
    hco' hpos' hzero' hsub' hg hg' F hFp hFz hb hiso
  set P : Set M := c '' (univ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) with hP
  have hPc : IsClosed P := ((isCompact_univ.prod isCompact_Icc).image hco.continuous).isClosed
  have hPr : P ⊆ Canon.Smoothing.regularSet F' := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    have : Nonempty (S × ℝ) := ⟨(s, t)⟩
    let Φm := IsLocalDiffeomorph.toPartialDiffeomorphOfInjective hc hci
    show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F' (c (s, t))
    have hleft : ∀ p, Φm.symm (c p) = p := fun p =>
      Φm.left_inv (mem_univ p : p ∈ Φm.source)
    have hmodel : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        ((c' ∘ (φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞))) ∘ Φm.symm) (c (s, t)) := by
      refine IsLocalDiffeomorphAt.comp (𝓡 3) N ⟨Φm.symm, ?_, fun _ _ => rfl⟩
        (IsLocalDiffeomorphAt.comp (𝓡 3) N
          ((φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph _) (hc' _))
      exact Φm.map_source (mem_univ (s, t) : (s, t) ∈ Φm.source)
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq hmodel ?_
    have hopen : IsOpen (c '' (univ ×ˢ Ioo (-1 : ℝ) 1)) :=
      hco.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    filter_upwards [hopen.mem_nhds ⟨(s, t), ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩,
      rfl⟩]
    rintro _ ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩
    rw [hF'c s' t' (abs_le.2 ⟨ht'.1.le, ht'.2.le⟩)]
    simp only [comp_apply, hleft]
    rfl
  obtain ⟨ψ, hψ, -, hψr⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular F' isCompact_univ hPc
    hPr isOpen_univ (subset_univ _)
  rw [compl_univ, empty_union] at hψ
  have hall : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ.trans F') := fun x => hψr (.inl (mem_univ x))
  have hzP : ∀ x, g x = 0 → x ∈ P := fun x hx => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hsub x hx
    exact ⟨(s, t), ⟨trivial, by constructor <;> linarith [(hzero s t).1 hx]⟩, rfl⟩
  refine ⟨hall.diffeomorphOfBijective (ψ.trans F').bijective,
    fun x => ((sign_eq_of_isIsotopicToIdRel hψ hg hzP x).1.symm).trans (hF'p (ψ x)),
    fun x => ((sign_eq_of_isIsotopicToIdRel hψ hg hzP x).2.symm).trans (hF'z (ψ x)), fun s => ?_⟩
  obtain ⟨G, hG, hG0, hG1, hGA⟩ := hψ
  have hs : ψ (c (s, 0)) = c (s, 0) := congrArg Prod.snd
    ((hG1 _).symm.trans (hGA 1 _ (hzP _ ((hzero s 0).2 rfl))))
  show F' (ψ (c (s, 0))) = c' (φ s, 0)
  rw [hs]
  exact hF'c s 0 (by simp)

/-- If a homeomorphism carries the sign of one smooth function with regular zeros to that of
another, a diffeomorphism does so too. -/
theorem exists_diffeomorph_of_homeomorph_sides (oM : Canon.ManifoldOrientation (𝓡 3) M)
    (oN : Canon.ManifoldOrientation (𝓡 3) N) {h : M → ℝ} {k : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hhr : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkr : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (F : M ≃ₜ N) (hFp : ∀ x, 0 < h x ↔ 0 < k (F x)) (hFz : ∀ x, h x = 0 ↔ k (F x) = 0) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, 0 < h x ↔ 0 < k (Φ x)) ∧ ∀ x, h x = 0 ↔ k (Φ x) = 0 := by
  have : SigmaCompactSpace M := inferInstance
  have : SigmaCompactSpace N := inferInstance
  obtain ⟨m⟩ := Canon.Chartwise.nonempty_levelModel_of_isCompact oM hh hhr (b := 1) one_pos
    (isClosed_le hh.continuous.abs continuous_const).isCompact
  obtain ⟨m'⟩ := Canon.Chartwise.nonempty_levelModel_of_isCompact oN hk hkr (b := 1) one_pos
    (isClosed_le hk.continuous.abs continuous_const).isCompact
  let b : m.surface.carrier ≃ₜ m'.surface.carrier :=
    (m.zeroHomeomorph.trans (F.subtype (p := (· ∈ {x | h x = 0})) (q := (· ∈ {y | k y = 0})) hFz)).trans m'.zeroHomeomorph.symm
  have hb : ∀ s, F (m.collar (s, 0)) = m'.collar (b s, 0) := fun s => by
    have h1 := congrArg Subtype.val
      (m'.zeroHomeomorph.apply_symm_apply ((F.subtype (p := (· ∈ {x | h x = 0})) (q := (· ∈ {y | k y = 0})) hFz) (m.zeroHomeomorph s)))
    exact h1.symm
  obtain ⟨φ, hiso⟩ := Canon.exists_diffeomorph_areIsotopic b
  obtain ⟨Φ, hΦp, hΦz, -⟩ := exists_diffeomorph_collar_eq m.isLocalDiffeomorph m.injective
    m'.isLocalDiffeomorph m'.injective hh.continuous hk.continuous m.pos_iff m.zero_iff
    (fun x hx => m.zeros_subset hx) m'.pos_iff m'.zero_iff (fun x hx => m'.zeros_subset hx)
    F hFp hFz hb φ hiso
  exact ⟨Φ, hΦp, hΦz⟩

end Manifold3
