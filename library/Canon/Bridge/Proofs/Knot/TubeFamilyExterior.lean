/-
Topological tubes about the components of a smooth link have the exterior of a smooth tube.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Knot.OpenTube
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Reduction.Exterior

/-!
# The exterior of a family of topological tubes

Disjoint open embeddings of `S¹ × ℂ` in the 3-sphere whose cores are the components of a smooth
link leave a space homeomorphic to the exterior of any tube of the link: below both families lies
a third, and the region between two nested tubes with one core is a product, absorbed one
component at a time.

## Main results

* `Knot.Tube.nonempty_homeomorph_exterior_of_isOpenEmbedding`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold

namespace Canon.GordonLuecke

open SolidTorus Smoothing

variable {ι : Type*}

/-- Replacing each of finitely many disjoint tubes by a tube inside it with the same core does
not change the exterior. -/
theorem nonempty_homeomorph_compl_iUnion_of_nested [Finite ι]
    {g f : ι → Circle × ℂ → SphereThree} (hg : ∀ i, IsOpenEmbedding (g i))
    (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hsub : ∀ i, f i '' (univ ×ˢ closedBall 0 1) ⊆ g i '' (univ ×ˢ ball 0 1))
    (hcore : ∀ i, g i ⁻¹' (f i '' (univ ×ˢ {0})) = univ ×ˢ {0}) :
    Nonempty (↥(⋃ i, g i '' (univ ×ˢ ball 0 1))ᶜ ≃ₜ ↥(⋃ i, f i '' (univ ×ˢ ball 0 1))ᶜ) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, Nonempty (↥(⋃ i, g i '' (univ ×ˢ ball 0 1))ᶜ ≃ₜ
      ↥(⋃ i, (if i ∈ s then f i else g i) '' (univ ×ˢ ball 0 1))ᶜ) by
    obtain ⟨e⟩ := key Finset.univ
    exact ⟨e.trans (Homeomorph.setCongr (by simp only [Finset.mem_univ, if_true]))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using ⟨Homeomorph.refl _⟩
  | insert a s has ih =>
    obtain ⟨e⟩ := ih
    set O : Set SphereThree :=
      ⋃ j, ⋃ (_ : j ≠ a), (if j ∈ s then f j else g j) '' (univ ×ˢ ball 0 1) with hO
    have hOa : Disjoint O (range (g a)) := by
      rw [hO, disjoint_iUnion₂_left]
      intro j hj
      refine (hd hj).mono_left ?_
      split_ifs
      · exact ((image_mono (prod_mono_right ball_subset_closedBall)).trans (hsub j)).trans
          (image_subset_range _ _)
      · exact image_subset_range _ _
    have hsplit : ∀ (k : ι → Circle × ℂ → SphereThree) (h : Circle × ℂ → SphereThree),
        k a = h → (∀ j ≠ a, k j = if j ∈ s then f j else g j) →
        (⋃ i, k i '' (univ ×ˢ ball 0 1)) = h '' (univ ×ˢ ball 0 1) ∪ O := fun k h ha hk => by
      ext x
      simp only [hO, mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hia : i = a
        · exact Or.inl (ha ▸ hia ▸ hi)
        · exact Or.inr ⟨i, hia, hk i hia ▸ hi⟩
      · rintro (hx | ⟨i, hia, hi⟩)
        · exact ⟨a, ha.symm ▸ hx⟩
        · exact ⟨i, (hk i hia).symm ▸ hi⟩
    let ι₀ : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}}) :=
      ⟨fun u => ⟨boundaryMap u, fun h => Circle.coe_ne_zero u.2 h.2⟩,
        (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
    obtain ⟨k, hk, hk0, -, hkr⟩ := exists_product_of_bijective_nested handleStraightens (hg a)
      (hf a) (hsub a) (hcore a) ι₀ (fun _ => rfl)
      (bijective_map_boundary_compl_core ι₀ fun _ => rfl)
    obtain ⟨Ψ, hΨ, -⟩ := exists_homeomorph_knotExterior_of_product (hg a) hk hk0 hkr (hsub a)
    have hout : ∀ x : ↥(knotExterior fun p : SolidTorus => g a (p.1, p.2)),
        (x : SphereThree) ∈ O → (Ψ x : SphereThree) = x := fun x hx =>
      hΨ x fun h => disjoint_left.1 hOa hx (image_subset_range _ _ h)
    have hback : ∀ x, (Ψ x : SphereThree) ∈ O → (x : SphereThree) ∈ O := fun x hx => by
      have hmem : (Ψ x : SphereThree) ∈ knotExterior fun p : SolidTorus => g a (p.1, p.2) :=
        (knotExterior_eq (g a)).ge fun h => disjoint_left.1 hOa hx (image_subset_range _ _ h)
      rwa [← Ψ.injective (Subtype.ext (hout ⟨_, hmem⟩ hx) : Ψ ⟨_, hmem⟩ = Ψ x)]
    refine ⟨e.trans ((Homeomorph.setCongr (congrArg compl (hsplit _ (g a) (if_neg has)
      fun _ _ => rfl))).trans (Homeomorph.trans ?_ (Homeomorph.setCongr (congrArg compl
        (hsplit _ (f a) (if_pos (Finset.mem_insert_self a s)) fun j hj => by
          simp [Finset.mem_insert, hj]).symm))))⟩
    refine
      { toFun := fun x => ⟨Ψ ⟨x, (knotExterior_eq (g a)).ge fun h => x.2 (Or.inl h)⟩, fun h => ?_⟩
        invFun := fun y => ⟨Ψ.symm ⟨y, (knotExterior_eq (f a)).ge fun h => y.2 (Or.inl h)⟩,
          fun h => ?_⟩
        left_inv := fun x => by simp
        right_inv := fun y => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    · exact h.elim (fun h => (knotExterior_eq (f a)).le (Ψ _).2 h)
        fun h => x.2 (Or.inr (hback _ h))
    · refine h.elim (fun h => (knotExterior_eq (g a)).le (Ψ.symm _).2 h) fun h => y.2 (Or.inr ?_)
      have := hout _ h
      rw [Ψ.apply_symm_apply] at this
      exact this ▸ h

end Canon.GordonLuecke

namespace Knot.Tube

open Canon SolidTorus

/-- **The exterior of topological tubes.** Disjoint open embeddings of `S¹ × ℂ` whose cores are
the components of a link leave a space homeomorphic to the exterior of each tube of the link. -/
theorem nonempty_homeomorph_exterior_of_isOpenEmbedding {n : ℕ} {L : Link (𝓡 3) SphereThree n}
    (T : Tube L) {g : Fin n → Circle × ℂ → SphereThree} (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hcore : ∀ i, (range fun z => g i (z, 0)) = range (L i)) :
    Nonempty (↥(⋃ i, g i '' (univ ×ˢ ball 0 1))ᶜ ≃ₜ T.exterior) := by
  have hK : ∀ (k : Circle × ℂ → SphereThree), k '' (univ ×ˢ {0}) = range fun z => k (z, 0) :=
    fun k => by
    ext x
    exact ⟨fun ⟨⟨z, w⟩, ⟨_, hw⟩, e⟩ => ⟨z, by rw [mem_singleton_iff] at hw; subst hw; exact e⟩,
      fun ⟨z, e⟩ => ⟨(z, 0), ⟨mem_univ _, rfl⟩, e⟩⟩
  have hc : ∀ i, (range fun z => T.circleTube i (z, 0)) = range (L i) := T.range_circleTube_core
  choose r hr hrg using fun i => exists_pos_image_subset (T.isOpenEmbedding_circleTube i).continuous
    ((hg i).isOpenMap _ (isOpen_univ.prod isOpen_ball)) fun z => by
      obtain ⟨z', hz'⟩ := (hcore i).ge ((hc i).le ⟨z, rfl⟩)
      exact ⟨(z', 0), ⟨mem_univ _, mem_ball_self one_pos⟩, hz'⟩
  set f : Fin n → Circle × ℂ → SphereThree := fun i => T.circleTube i ∘ squeezeTube (r i) with hfd
  have hf : ∀ i, IsOpenEmbedding (f i) := fun i =>
    (T.isOpenEmbedding_circleTube i).comp (isOpenEmbedding_squeezeTube _)
  have hfc : ∀ i, (range fun z => f i (z, 0)) = range (L i) := fun i => by
    rw [← hc i]; simp [f]
  have hfT : ∀ i, f i '' (univ ×ˢ closedBall 0 1) ⊆ T.circleTube i '' (univ ×ˢ ball 0 1) :=
    fun i => by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨squeezeTube (r i) p, ⟨mem_univ _, mem_ball_zero_iff.2
      ((norm_squeezeTube_lt (hr i).1 p).trans (hr i).2)⟩, rfl⟩
  have hfg : ∀ i, f i '' (univ ×ˢ closedBall 0 1) ⊆ g i '' (univ ×ˢ ball 0 1) := fun i => by
    rintro _ ⟨p, -, rfl⟩
    exact hrg i ⟨squeezeTube (r i) p,
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_squeezeTube_lt (hr i).1 p).le⟩, rfl⟩
  have hpre : ∀ i (k : Circle × ℂ → SphereThree), Injective k → (range fun z => k (z, 0)) =
      range (L i) →
      k ⁻¹' (f i '' (univ ×ˢ {0})) = univ ×ˢ {0} := fun i k hk hkc => by
    rw [hK, hfc, ← hkc, ← hK, hk.preimage_image]
  obtain ⟨e₁⟩ := GordonLuecke.nonempty_homeomorph_compl_iUnion_of_nested hg hf hd hfg
    fun i => hpre i _ (hg i).injective (hcore i)
  obtain ⟨e₂⟩ := GordonLuecke.nonempty_homeomorph_compl_iUnion_of_nested
    (fun i => T.isOpenEmbedding_circleTube i) hf (fun i j h => T.disjoint_range_circleTube h) hfT
    fun i => hpre i _ (T.injective_circleTube i) (hc i)
  exact ⟨e₁.trans (e₂.symm.trans (Homeomorph.setCongr
    (congrArg compl T.openTube_eq_iUnion_circleTube.symm)))⟩

end Knot.Tube

end
