/-
The multiplicities at the basepoints in a strong domain antichain are bounded.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDeformation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation

/-!
# A bound on the multiplicities at the basepoints

On a set of generators with a strong domain antichain the classes of index one with domains that
are nowhere negative have pairwise incomparable exponents at the marked points, so they have
finitely many multiplicities at the basepoints (Ozsváth and Szabó, Holomorphic disks,
Lemma 4.14).  The bound does not involve a path or a complex structure: an orientation preserving
diffeomorphism carries the antichain and the bound to the image diagram.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasMultiplicityBound N D S`: the bound `N`.

## Main results

* `FloerAnalysis.FlavourLevels.HasStrongDomainAntichain.exists_hasMultiplicityBound`: it exists.
* `FloerAnalysis.FlavourLevels.HasMultiplicityBound.setCount_eq_zero`: no counts beyond it.
* `FloerAnalysis.FlavourLevels.HasMultiplicityBound.pushforward`: the image diagram.
* `FloerAnalysis.FlavourLevels.HasMultiplicityBound.of_isImageSet`: back along diffeomorphisms.
-/

open Set Function HeegaardFloer FloerAnalysis.Degeneration FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {D : PointedDiagram} {S : Set D.Generator}

/-- The classes of index one between generators of `S` whose domains are nowhere negative have
multiplicity at most `N` at the basepoints. -/
def HasMultiplicityBound (N : ℕ) (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) → ∀ i, f (D.w i) ≤ (N : ℤ)

/-- **A strong antichain has a bound.** -/
theorem HasStrongDomainAntichain.exists_hasMultiplicityBound
    (h : HasStrongDomainAntichain D S) : ∃ N, HasMultiplicityBound N D S := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have := D.finite_generator
  let T : D.Generator × D.Generator → Set (Fin l → ℕ) := fun p => {k | p.1 ∈ S ∧ p.2 ∈ S ∧
    ∃ φ : Cls D.lower D.upper p.1 p.2, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r) ∧
      ⇑(exponent D.lower D.upper w φ) = k}
  have hT : ∀ p, (T p).Finite := fun p => by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro k ⟨hx, hy, φ, hμ, hpos, rfl⟩ k' ⟨-, -, φ', hμ', hpos', rfl⟩ hne hle
    exact hne (congrArg (fun k : Fin l →₀ ℕ => ⇑k)
      (A.exponent_eq_of_le_of_strong hw h hx hy hμ hμ' hpos hpos' hle))
  obtain ⟨N, hN⟩ := ((Set.finite_iUnion hT).image fun k : Fin l → ℕ => ∑ j, k j).bddAbove
  refine ⟨N, fun x hx y hy φ f hμ hf hf0 i => ?_⟩
  obtain ⟨j, hj⟩ : D.w i ∈ range w := hw.symm ▸ A.w_mem i
  have hpos : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r :=
    fun i r hr => (hf _ (hoff i) r).1 hr ▸ hf0 _ (hoff i)
  have h1 : ∑ j, exponent D.lower D.upper w φ j ≤ N := hN ⟨⇑(exponent D.lower D.upper w φ),
    mem_iUnion.2 ⟨(x, y), hx, hy, φ, hμ, hpos, rfl⟩, rfl⟩
  have h2 := Finset.single_le_sum (f := fun j => exponent D.lower D.upper w φ j)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
  have h3 := exponent_apply hoff ((hf _ (hoff j) _).2 rfl)
  simp only [hj] at h3 ⊢
  have h4 := hf0 _ (hj ▸ hoff j)
  omega

/-- **Beyond the bound there are no counts.** -/
theorem HasMultiplicityBound.setCount_eq_zero {N : ℕ} (hN : HasMultiplicityBound N D S)
    (hk : D.k = 1) (hanti : HasStrongDomainAntichain D S) {A : AnalyticData D} {J : PlusPath D}
    (hJ : IsPlusRegular A J) (m : Fin D.k) (x y : S) {n : ℤ} (hn : (N : ℤ) < n) :
    setCount D m J S x y n = 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  by_contra hne
  have hfin := A.finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk hanti hJ.1 hJ.2 x.2 y.2
  replace hne : DiscLevels.count D.lower D.upper (D.w m) J x.1 y.1 n ≠ 0 := hne
  rw [DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (D.w_notMem m) (by omega) inferInstance] at hne
  obtain ⟨⟨⟨⟨φ, hμ⟩, O, u, hu, hOu⟩, ht⟩⟩ :=
    (Nat.card_ne_zero.1 fun h => hne (by rw [h, Nat.cast_zero])).1
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have h1 := hN x.1 x.2 y.1 y.2 φ f hμ hf
    (fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ.1 hu hq
      ((hf q hq _).2 rfl)) m
  have h2 := (hf _ (D.w_notMem m) n).1 ht
  omega

section Pushforward

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hh : IsOrientationPreservingOn h univ)

variable {S' : Set (D.pushforward h hh).Generator}
  (hS : ∀ x, x ∈ S ↔ D.pushGenerator h hh x ∈ S')

include hS

/-- The image set keeps a strong antichain. -/
theorem HasStrongDomainAntichain.pushforward (hanti : HasStrongDomainAntichain D S) :
    HasStrongDomainAntichain (D.pushforward h hh) S' := by
  intro x' hx y' hy φ φ' f f' μ hμ hμ' hf hf' hle q hq
  obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective x'
  obtain ⟨y, rfl⟩ := (D.pushGenerator h hh).surjective y'
  obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ
  obtain ⟨φ', rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ'
  obtain ⟨p, rfl⟩ := h.surjective q
  refine hanti x ((hS x).2 hx) y ((hS y).2 hy) φ φ' _ _ μ
    ((D.isMaslovIndex_pushClass_iff h hh x y φ μ).1 hμ)
    ((D.isMaslovIndex_pushClass_iff h hh x y φ' μ).1 hμ') (isDomain_comp_of_pushClass h hh hf)
    (isDomain_comp_of_pushClass h hh hf')
    (fun p hp => hle _ (mem_offCurves_pushforward h hh hp)) p fun hp => hq ?_
  rcases hp with hp | hp <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
  exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)]

/-- The image set keeps the bound. -/
theorem HasMultiplicityBound.pushforward {N : ℕ} (hN : HasMultiplicityBound N D S) :
    HasMultiplicityBound N (D.pushforward h hh) S' := by
  intro x' hx y' hy φ f hμ hf hf0 i
  obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective x'
  obtain ⟨y, rfl⟩ := (D.pushGenerator h hh).surjective y'
  obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ
  exact hN x ((hS x).2 hx) y ((hS y).2 hy) φ _
    ((D.isMaslovIndex_pushClass_iff h hh x y φ 1).1 hμ) (isDomain_comp_of_pushClass h hh hf)
    (fun p hp => hf0 _ (mem_offCurves_pushforward h hh hp)) i

end Pushforward

section ImageSet

variable {D' : PointedDiagram} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
  (he : D.IsPointedDiffeomorphism D' e) {S' : Set D'.Generator} (himg : IsImageSet e S S')

include he himg in
/-- **Classes follow a pointed diffeomorphism.**  Between generators over two generators there is,
for each class, one with the same indices whose domains pull back to domains of the class. -/
theorem exists_cls_of_isImageSet (x y : D.Generator) :
    ∃ x' y' : D'.Generator, (x ∈ S ↔ x' ∈ S') ∧ (y ∈ S ↔ y' ∈ S') ∧
      ∀ φ : Cls D.lower D.upper x y, ∃ φ' : Cls D'.lower D'.upper x' y',
        (∀ μ, IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ' μ ↔
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        (∀ f, IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ' f →
          IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f ∘ e)) ∧
        ∀ q, q ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) →
          e.symm q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  obtain ⟨g', k', d', hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain ⟨he1, hl, hu, -⟩ := he
  have hd : d' = D.d := by
    have hi : Injective fun i => range (e ∘ D.lower i) := fun i i' hii' =>
      Transport.injective_range_of_disjoint D.lower_disjoint
        ((show Injective (⇑e) from e.injective).image_injective (by
          simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq hi
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hd
  set E := D.pushforward e he1
  have hinj : Injective (⇑e) := e.injective
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hinj D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hinj D.upper_disjoint hud' hu
  let σ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T := Diffeomorph.refl 𝓘(ℂ) T ∞
  have ha' : ∀ k, (range ∘ lo') k = σ '' (range ∘ E.lower) (π k) := fun k =>
    (ha k).trans ((image_id _).trans (range_comp e _)).symm
  have hb' : ∀ k, (range ∘ up') k = σ '' (range ∘ E.upper) (ρ k) := fun k =>
    (hb k).trans ((image_id _).trans (range_comp e _)).symm
  have hoff : ∀ q, q ∈ offCurves (range ∘ lo') (range ∘ up') →
      q ∈ offCurves (range ∘ E.lower) (range ∘ E.upper) := fun q hq h' => hq <| by
    rcases h' with h' | h' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · exact Or.inl (mem_iUnion.2 ⟨π.symm i, (ha' _).symm ▸ ⟨q, by rwa [π.apply_symm_apply], rfl⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨ρ.symm i, (hb' _).symm ▸ ⟨q, by rwa [ρ.apply_symm_apply], rfl⟩⟩)
  let push : D.Generator →
      ↥(torus (range ∘ lo') ∩ torus (range ∘ up')) := fun z =>
    ⟨Transport.symMap σ (D.pushGenerator e he1 z).1,
      Transport.mapsTo_symMap ha' (D.pushGenerator e he1 z).2.1,
      Transport.mapsTo_symMap hb' (D.pushGenerator e he1 z).2.2⟩
  have hmem : ∀ z, z ∈ S ↔ push z ∈ S' := fun z => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective z.1
    refine himg rfl z (push z) p hp.symm ?_
    show Transport.symMap σ (symmetricMap e z.1) = _
    rw [← hp, symmetricMap_mk, Transport.symMap_mk]
    rfl
  refine ⟨push x, push y, hmem x, hmem y, fun φ => ⟨Transport.classMap ha' hb' _ _
    (D.pushClass e he1 x.1 y.1 φ), fun μ => ?_, fun f hf q hq n => ?_, fun q hq => ?_⟩⟩
  · exact (Transport.isMaslovIndex_classMap_iff ha' hb' _ μ).trans
      (D.isMaslovIndex_pushClass_iff e he1 x y φ μ)
  · refine (D.isClassMultiplicity_pushClass_iff e he1 x.1 y.1 φ q n).symm.trans
      ((Transport.isClassMultiplicity_classMap_iff ha' hb' (e q) _ n).symm.trans ?_)
    refine hf (e q) (fun h' => ?_) n
    rcases h' with h' | h' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · obtain ⟨u, hu', huq⟩ := ha i ▸ hi
      exact hq (Or.inl (mem_iUnion.2 ⟨π i, hinj huq ▸ hu'⟩))
    · obtain ⟨u, hu', huq⟩ := hb i ▸ hi
      exact hq (Or.inr (mem_iUnion.2 ⟨ρ i, hinj huq ▸ hu'⟩))
  · intro h'
    refine hoff q hq ?_
    rcases h' with h' | h' <;> obtain ⟨i, u, hu'⟩ := mem_iUnion.1 h'
    · exact Or.inl (mem_iUnion.2 ⟨i, u, (congrArg e hu').trans (e.apply_symm_apply q)⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, u, (congrArg e hu').trans (e.apply_symm_apply q)⟩)

include he himg in
/-- A strong antichain comes back along a pointed diffeomorphism. -/
theorem HasStrongDomainAntichain.of_isImageSet (h : HasStrongDomainAntichain D' S') :
    HasStrongDomainAntichain D S := by
  intro x hx y hy φ φ' f f' μ hμ hμ' hf hf' hle q hq
  obtain ⟨x', y', hx', hy', hcls⟩ := exists_cls_of_isImageSet he himg x y
  obtain ⟨ψ, hψ, hψd, hoff⟩ := hcls φ
  obtain ⟨ψ', hψ', hψd', -⟩ := hcls φ'
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨g', hg'⟩ := exists_isDomain ψ'
  have heq : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g (e p) = f p ∧ g' (e p) = f' p :=
    fun p hp => ⟨((hf p hp _).1 ((hψd g hg p hp _).2 rfl)),
      ((hf' p hp _).1 ((hψd' g' hg' p hp _).2 rfl))⟩
  have he' : ∀ p, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      e p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) := fun p hp h' => by
    obtain ⟨-, hl, hu, -⟩ := he
    rcases h' with h' | h' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · obtain ⟨j, hj⟩ := hl.symm.subset (mem_range_self i)
      obtain ⟨u, hu'⟩ := ((Set.ext_iff.1 hj (e p)).2 hi)
      exact hp (Or.inl (mem_iUnion.2 ⟨j, u, e.injective hu'⟩))
    · obtain ⟨j, hj⟩ := hu.symm.subset (mem_range_self i)
      obtain ⟨u, hu'⟩ := ((Set.ext_iff.1 hj (e p)).2 hi)
      exact hp (Or.inr (mem_iUnion.2 ⟨j, u, e.injective hu'⟩))
  obtain ⟨h1, h2⟩ := heq q hq
  rw [← h1, ← h2]
  refine h x' (hx'.1 hx) y' (hy'.1 hy) ψ ψ' g g' μ ((hψ μ).2 hμ) ((hψ' μ).2 hμ') hg hg'
    (fun p hp => ?_) _ (he' q hq)
  obtain ⟨h3, h4⟩ := heq _ (hoff p hp)
  rw [e.apply_symm_apply] at h3 h4
  rw [h3, h4]
  exact hle _ (hoff p hp)

include he himg in
/-- **A bound comes back along a pointed diffeomorphism.** -/
theorem HasMultiplicityBound.of_isImageSet {N : ℕ} (h : HasMultiplicityBound N D' S') :
    HasMultiplicityBound N D S := by
  intro x hx y hy φ f hμ hf hf0 i
  obtain ⟨x', y', hx', hy', hcls⟩ := exists_cls_of_isImageSet he himg x y
  obtain ⟨ψ, hψ, hψd, hoff⟩ := hcls φ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have heq : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g (e p) = f p :=
    fun p hp => (hf p hp _).1 ((hψd g hg p hp _).2 rfl)
  obtain ⟨-, -, -, hw⟩ := he
  obtain ⟨j, hj⟩ := hw.subset (mem_image_of_mem e (mem_range_self i))
  rw [← heq _ (D.w_notMem i), ← hj]
  refine h x' (hx'.1 hx) y' (hy'.1 hy) ψ g ((hψ 1).2 hμ) hg (fun p hp => ?_) j
  have h3 := heq _ (hoff p hp)
  rw [e.apply_symm_apply] at h3
  rw [h3]
  exact hf0 _ (hoff p hp)

end ImageSet

end FloerAnalysis.FlavourLevels

end
