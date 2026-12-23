import Canon.Bridge.Proofs.Manifold3.SeifertLinks.ClosedBase
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.ClosedModel
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Filling
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.LinearTubes
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.MeridianModel
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.MeridianRegular
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.MoveFibres
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Mirror
import Canon.Lemmas.Knot.RingKeys

/-!
# Links with Seifert fibred complements are Seifert links or key chains

A Seifert fibration of the complement of a link in the 3-sphere is made linear near the link and
filled by the components that are not meridians of it.  Either all are fibres of a fibration of
the sphere, which is linear in suitable coordinates, or there is one meridian and the others are
fibres of the fibration of its open complementary solid torus.

## Main results

* `Manifold3.exists_standard_of_seifertFibration`.
-/

noncomputable section

open Set Topology Metric
open Canon Canon.SphereThree
open scoped Function Manifold

namespace Manifold3

/-- The union of the cores of disjoint tubes with Seifert fibred complement is ambient isotopic
to a Seifert link or to a key-chain link. -/
theorem exists_standard_of_seifertFibration {n : ℕ} (hn : 0 < n)
    (f : Fin n → Circle × ℂ → SphereThree) (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise (Disjoint on fun i => range (f i)))
    (S : SeifertFibration ↥(⋃ i, range fun w => f i (w, 0))ᶜ) :
    (∃ (p q : ℤ) (X : Set (Fin 2)), p ≠ 0 ∧ q ≠ 0 ∧
        Knot.AmbientIsotopic (⋃ i, range fun w => f i (w, 0)) (Knot.seifertLink p q X)) ∨
      ∃ k : ℕ, Knot.AmbientIsotopic (⋃ i, range fun w => f i (w, 0)) (Knot.keyChainLink k) := by
  obtain ⟨g, a, b, hg, hgd, hgK, hab, hgs⟩ := S.exists_linearTubes f hf hd rfl
  have hL : (⋃ i, range fun w => f i (w, 0)) = ⋃ i, range fun w => g i (w, 0) :=
    iUnion_congr fun i => (hgK i).symm
  obtain ⟨S₁, hfib, hmer, -⟩ := S.exists_filling
    ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((hf i).continuous.comp (Continuous.prodMk_left 0))).isClosed).isOpen_compl)
    hg hgd hab (congrArg compl hL) hgs rfl
  rw [hL]
  rcases isEmpty_or_nonempty {i // a i = 0} with hJ | ⟨⟨j₀⟩⟩
  · -- every core is a fibre of a fibration of the sphere
    have hU : (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, 0))ᶜ = (univ : Set SphereThree) :=
      compl_univ_iff.2 (eq_empty_of_forall_notMem fun x hx =>
        let ⟨i, hi, _⟩ := mem_iUnion₂.1 hx
        (hJ.false ⟨i, hi⟩).elim)
    obtain ⟨ψ, hψ⟩ := SeifertFibration.exists_fibreSpace_homeomorph_onePoint hU S₁
    obtain ⟨a', b', hab', ha', hb', h, hh⟩ := SeifertFibration.exists_closedModel hU S₁ ψ hψ
    refine Knot.isSeifertLinkClass_of_coarseEquivalent ⟨h, rfl⟩ ?_
    have hne : ∀ i, a i ≠ 0 := fun i hi => hJ.false ⟨i, hi⟩
    have hP : h '' (⋃ i, range fun w => g i (w, 0)) = {y | ∃ (i : Fin n) (θ : Circle),
        firstCoord y = ((θ ^ a' : Circle) : ℂ) * firstCoord (h (g i (1, 0))) ∧
          secondCoord y = ((θ ^ b' : Circle) : ℂ) * secondCoord (h (g i (1, 0)))} := by
      ext y
      obtain ⟨x, rfl⟩ := h.surjective y
      rw [h.injective.mem_set_image, mem_iUnion, mem_ofPred_eq]
      refine exists_congr fun i => ?_
      rw [← hfib i (hne i) _ ⟨1, rfl⟩ x]
      exact hh _ x
    have hne₀ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine Knot.exists_ambientIsotopic_seifertLink_or_keyChainLink hab' ha' hb'
      (finite_range fun i => h (g i (1, 0))) (range_nonempty _) fun y => ?_
    rw [hP, mem_ofPred_eq, exists_range_iff]
    rfl
  · -- one meridian core, the others fibres about it
    have : Nonempty {i // a i = 0} := ⟨j₀⟩
    obtain ⟨hsub, hreg, hB⟩ := SeifertFibration.exists_regular_plane_of_meridians
      (fun i : {i // a i = 0} => g i) (fun i => hg i)
      (fun i j hij => hgd fun hh => hij (Subtype.ext hh))
      (congrArg compl (by simp [iUnion_subtype])) S₁ (fun i => hmer i i.2)
    have hJeq : (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, 0)) =
        range fun w => g j₀ (w, 0) := by
      refine Subset.antisymm (iUnion₂_subset fun i hi => ?_) fun y hy => mem_biUnion j₀.2 hy
      rw [show i = j₀.1 from congrArg Subtype.val (Subsingleton.elim (⟨i, hi⟩ : {i // a i = 0}) j₀)]
    obtain ⟨h, hring, hh⟩ := SeifertFibration.exists_meridianModel (hg j₀) (congrArg compl hJeq)
      S₁ (hmer j₀ j₀.2) hreg hB
    set C : Set ℂ := (fun i => secondCoord (h (g i (1, 0)))) '' {i | a i ≠ 0}
    have hmemU : ∀ i, a i ≠ 0 → ∀ x ∈ range (fun w => g i (w, 0)),
        x ∈ (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, 0))ᶜ := by
      intro i hi x hx hx'
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
      obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hxj
      exact disjoint_left.1 (hgd fun hij : i = j => hi (by rw [hij]; exact hj))
        ⟨(w, 0), hw⟩ ⟨(w', 0), hw'⟩
    have hlt : ∀ c ∈ C, ‖c‖ < 1 := by
      rintro _ ⟨i, hi, rfl⟩
      have hns : h (g i (1, 0)) ∉ {y | firstCoord y = 0} := by
        rw [← hring, h.injective.mem_set_image]
        exact fun hx => hmemU i hi _ ⟨1, rfl⟩ (hJeq ▸ hx)
      have h1 := normSq_firstCoord_add (h (g i (1, 0)))
      have h2 : 0 < Complex.normSq (firstCoord (h (g i (1, 0)))) := Complex.normSq_pos.2 hns
      rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      linarith
    obtain ⟨k, hk⟩ :=
      Knot.exists_ambientIsotopic_keyChainLink ((toFinite {i | a i ≠ 0}).image _) hlt
    rw [show ({p : SphereThree | p.1 0 = 0 ∧ p.1 1 = 0}) = {y | firstCoord y = 0} from
      Set.ext fun p => (by simp [firstCoord, Complex.ext_iff])] at hk
    refine Knot.isSeifertLinkClass_of_coarseEquivalent ⟨h, ?_⟩ (Or.inr ⟨k, hk⟩)
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [h.injective.mem_set_image, mem_iUnion, mem_union, ← hring, h.injective.mem_set_image]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hai : a i = 0
      · exact Or.inl (hJeq ▸ mem_biUnion (show i ∈ {i | a i = 0} from hai) hi)
      · refine Or.inr ⟨i, hai, ?_⟩
        exact (((hh _ (hmemU i hai _ ⟨1, rfl⟩) x).1
          ((hfib i hai _ ⟨1, rfl⟩ x).2 hi)).2).symm
    · rintro (hx | ⟨i, hai, hc⟩)
      · exact ⟨j₀, hx⟩
      · by_cases hxU : x ∈ (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, 0))ᶜ
        · exact ⟨i, (hfib i hai _ ⟨1, rfl⟩ x).1
            ((hh _ (hmemU i hai _ ⟨1, rfl⟩) x).2 ⟨hxU, hc.symm⟩)⟩
        · exact ⟨j₀, hJeq ▸ notMem_compl_iff.1 hxU⟩

end Manifold3
