/-
The 4-simplices of singular combinatorial 4-manifolds are good facets.
-/
import Canon.Bridge.Proofs.DouglasReutter.Pachner.Linked
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces
import Canon.Bridge.Proofs.Pachner.SphereLinks

/-!
# Singular combinatorial manifolds are good complexes

In a singular combinatorial 4-manifold the link of a vertex is a combinatorial 3-manifold, so
the link of a face with two or more vertices is a sphere for bistellar moves.  Hence the
tetrahedra lie in two 4-simplices each, the 4-simplices around an edge or a triangle are connected
through tetrahedra, the link of an edge has Euler characteristic two, and what is not a face of
a 4-simplex is an isolated point.

* `DouglasReutter.SingularPachner.isGoodComplex_of_hasSphereLinks`: the combinatorial statement.
* `DouglasReutter.SingularPachner.hasSphereLinks_link_of_isSingularCombinatorialManifold`: the
  links of the vertices.
* `DouglasReutter.SingularPachner.Presents.isGoodComplex`: presentations of singular manifolds.
* `DouglasReutter.SingularPachner.isGoodComplex_baseFaces`: singular manifolds themselves.
-/

open Canon Canon.Pachner Function

namespace DouglasReutter.SingularPachner

variable {U : Type*} [LinearOrder U] {A : Set (Finset U)}

/-- The link of the image of a face under an injection. -/
theorem link_image {V : Type*} [DecidableEq V] {f : V → U} (hf : Injective f)
    (K : Set (Finset V)) (X : Finset V) :
    _root_.Pachner.link (_root_.Pachner.rename f K) (X.image f) =
      _root_.Pachner.rename f (_root_.Pachner.link K X) := by
  ext t
  constructor
  · rintro ⟨hd, u, hu, hut⟩
    obtain ⟨r, hr, rfl⟩ :=
      Finset.subset_image_iff.1 (Finset.subset_union_right.trans hut.symm.subset)
    rw [← Finset.image_union] at hut
    exact ⟨r, ⟨(Finset.disjoint_image hf).1 hd, Finset.image_injective hf hut ▸ hu⟩, rfl⟩
  · rintro ⟨r, ⟨hd, hm⟩, rfl⟩
    exact ⟨(Finset.disjoint_image hf).2 hd, X ∪ r, hm, Finset.image_union _ _⟩

/-- A finite complex whose vertex links have spherical links of dimension three is good. -/
theorem isGoodComplex_of_hasSphereLinks (hA : _root_.Pachner.IsFiniteComplex A)
    (h : ∀ v, {v} ∈ A → _root_.Pachner.HasSphereLinks 4 (_root_.Pachner.link A {v})) :
    IsGoodComplex A := by
  classical
  have hlink : ∀ X ∈ A, 2 ≤ X.card →
      X.card ≤ 5 ∧ _root_.Pachner.IsSphere (5 - X.card) (_root_.Pachner.link A X) := by
    intro X hX h2
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
    have hvA := hA.mem_of_subset hX (Finset.singleton_subset_iff.2 hv)
    have hd : Disjoint {v} (X.erase v) :=
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase v X)
    have hu : {v} ∪ X.erase v = X := by rw [← Finset.insert_eq, Finset.insert_erase hv]
    have hc : (X.erase v).card = X.card - 1 := Finset.card_erase_of_mem hv
    obtain ⟨hle, hs⟩ := (h v hvA).isSphere_link (hA.link hvA) (by norm_num)
      (Finset.card_pos.1 (by omega)) ⟨hd, hu.symm ▸ hX⟩
    rw [_root_.Pachner.link_link A hd, hu, hc, show 4 - (X.card - 1) = 5 - X.card by omega] at hs
    exact ⟨by omega, hs⟩
  obtain ⟨W, hW⟩ := hA.bounded
  set F := W.powerset.filter fun f => f ∈ A ∧ f.card = 5
  have hF : ∀ f, f ∈ F ↔ f ∈ A ∧ f.card = 5 := fun f =>
    ⟨fun hf => (Finset.mem_filter.1 hf).2,
      fun hf => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hW f hf.1), hf⟩⟩
  have pure : ∀ t ∈ A, 2 ≤ t.card → ∃ f ∈ F, t ⊆ f := by
    intro t ht h2
    obtain ⟨hle, hs⟩ := hlink t ht h2
    obtain ⟨g, ⟨hd, hg⟩, -, hgc⟩ :=
      hs.exists_facet (show ∅ ∈ _root_.Pachner.link A t from
        ⟨Finset.disjoint_empty_right t, by rwa [Finset.union_empty]⟩)
    exact ⟨t ∪ g, (hF _).2 ⟨hg, by rw [Finset.card_union_of_disjoint hd]; omega⟩,
      Finset.subset_union_left⟩
  -- a 4-simplex at a face, as a facet of the link
  have facet : ∀ {e f : Finset U}, f ∈ F → e ⊆ f →
      f \ e ∈ _root_.Pachner.link A e ∧ (f \ e).card = 5 - e.card := fun {e f} hf hef =>
    ⟨⟨Finset.disjoint_sdiff, by rw [Finset.union_sdiff_of_subset hef]; exact ((hF f).1 hf).1⟩,
      by rw [Finset.card_sdiff_of_subset hef, ((hF f).1 hf).2]⟩
  have hgood : IsGoodFacets F := by
    refine ⟨fun f hf => ((hF f).1 hf).2, fun τ hτ f hf hτf => ?_,
      fun e he f hf g hg hef heg => ?_, fun e he f hf hef => ?_⟩
    · obtain ⟨-, hs⟩ := hlink τ (hA.mem_of_subset ((hF f).1 hf).1 hτf) (by omega)
      rw [hτ] at hs
      obtain ⟨a, b, hab, hiff⟩ := hs.exists_pair
      obtain ⟨ha, haA⟩ := (hiff a).2 (Or.inl rfl)
      obtain ⟨hb, hbA⟩ := (hiff b).2 (Or.inr rfl)
      rw [Finset.disjoint_singleton_right] at ha hb
      rw [Finset.union_comm, ← Finset.insert_eq] at haA hbA
      refine Finset.card_eq_two.2 ⟨insert a τ, insert b τ,
        fun e => hab ((Finset.insert_inj ha).1 e), Finset.ext fun g => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hF]
      constructor
      · rintro ⟨⟨hgA, hgc⟩, hτg⟩
        obtain ⟨c, hc⟩ := Finset.card_eq_one.1
          (show (g \ τ).card = 1 by rw [Finset.card_sdiff_of_subset hτg]; omega)
        have hmem : {c} ∈ _root_.Pachner.link A τ :=
          hc ▸ ⟨Finset.disjoint_sdiff, by rw [Finset.union_sdiff_of_subset hτg]; exact hgA⟩
        have hg : g = insert c τ := by
          rw [← Finset.union_sdiff_of_subset hτg, hc, Finset.union_comm, ← Finset.insert_eq]
        exact ((hiff c).1 hmem).imp (fun e => by rw [hg, e]) fun e => by rw [hg, e]
      · rintro (rfl | rfl)
        · exact ⟨⟨haA, by rw [Finset.card_insert_of_notMem ha, hτ]⟩, Finset.subset_insert _ _⟩
        · exact ⟨⟨hbA, by rw [Finset.card_insert_of_notMem hb, hτ]⟩, Finset.subset_insert _ _⟩
    · obtain ⟨hle, hs⟩ := hlink e (hA.mem_of_subset ((hF f).1 hf).1 hef) (by omega)
      rw [← Finset.union_sdiff_of_subset hef, ← Finset.union_sdiff_of_subset heg]
      refine (hs.connected (facet hf hef).1 (facet hf hef).2 (facet hg heg).1
        (facet hg heg).2).lift (e ∪ ·) ?_
      rintro r s ⟨⟨hdr, hr⟩, ⟨hds, hsA⟩, hrc, hsc, hrs⟩
      refine ⟨(hF _).2 ⟨hr, by rw [Finset.card_union_of_disjoint hdr]; omega⟩,
        (hF _).2 ⟨hsA, by rw [Finset.card_union_of_disjoint hds]; omega⟩,
        Finset.subset_union_left, Finset.subset_union_left, ?_⟩
      rw [← Finset.union_inter_distrib_left,
        Finset.card_union_of_disjoint (hdr.mono_right Finset.inter_subset_left)]
      omega
    · obtain ⟨-, hs⟩ := hlink e (hA.mem_of_subset ((hF f).1 hf).1 hef) (by omega)
      rw [he] at hs
      set T := (Finset.Icc 2 5).biUnion (cofacesOfCard F e)
      have hco : ∀ k s, s ∈ cofacesOfCard F e k ↔
          (∃ g ∈ F, s ⊆ g ∧ s.card = k) ∧ e ⊆ s := fun k s => by
        simp [cofacesOfCard, facesOfCard]
      have hT : ∀ s ∈ T, e ⊆ s := fun s hs => by
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hs
        exact ((hco k s).1 hk).2
      have hdisj : ((Finset.Icc 2 5 : Finset ℕ) : Set ℕ).PairwiseDisjoint (cofacesOfCard F e) := by
        intro j _ k _ hjk
        rw [Function.onFun, Finset.disjoint_left]
        intro s hj hk
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := (hco j s).1 hj
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := (hco k s).1 hk
        exact hjk rfl
      have hmem : ∀ t, t ∈ T.image (· \ e) ↔ t ∈ _root_.Pachner.link A e := by
        intro t
        constructor
        · intro ht
          obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.1 ht
          obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hsT
          obtain ⟨⟨g, hg, hsg, -⟩, hes⟩ := (hco k s).1 hk
          exact ⟨Finset.disjoint_sdiff,
            (Finset.union_sdiff_of_subset hes).symm ▸ hA.mem_of_subset ((hF g).1 hg).1 hsg⟩
        · rintro ⟨hd, ht⟩
          have hc : 2 ≤ (e ∪ t).card := he ▸ Finset.card_le_card Finset.subset_union_left
          obtain ⟨g, hg, hsub⟩ := pure _ ht hc
          refine Finset.mem_image.2 ⟨e ∪ t, Finset.mem_biUnion.2 ⟨(e ∪ t).card, ?_,
            (hco _ _).2 ⟨⟨g, hg, hsub, rfl⟩, Finset.subset_union_left⟩⟩, ?_⟩
          · exact Finset.mem_Icc.2 ⟨hc, (Finset.card_le_card hsub).trans ((hF g).1 hg).2.le⟩
          · rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
      have heul := hs.euler hmem
      rw [Finset.sum_image fun a ha b hb hab => by
        rw [← Finset.union_sdiff_of_subset (hT a ha), ← Finset.union_sdiff_of_subset (hT b hb),
          hab],
        Finset.sum_biUnion hdisj, Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl
          fun s hs => by
            rw [Finset.card_sdiff_of_subset ((hco k s).1 hs).2, ((hco k s).1 hs).1.choose_spec.2.2,
              he]] at heul
      have h2 : cofacesOfCard F e 2 = {e} := by
        ext s
        rw [hco, Finset.mem_singleton]
        exact ⟨fun ⟨⟨_, _, _, hc⟩, hes⟩ =>
            (Finset.eq_of_subset_of_card_le hes (by omega)).symm,
          by rintro rfl; exact ⟨⟨f, hf, hef, he⟩, subset_rfl⟩⟩
      rw [show Finset.Icc 2 5 = ({2, 3, 4, 5} : Finset ℕ) from by decide] at heul
      simp [h2] at heul
      linarith
  refine ⟨F, W.filter fun z => {z} ∈ A ∧ ∀ f ∈ F, z ∉ f, hgood,
    fun z hz => (Finset.mem_filter.1 hz).2.2, Set.ext fun t => ⟨fun ht => ?_, ?_⟩⟩
  · by_cases h2 : 2 ≤ t.card
    · exact Or.inl (Or.inr (pure t ht h2))
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (Or.inl rfl)
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 (show t.card = 1 by have := hne.card_pos; omega)
    by_cases hz : ∃ f ∈ F, z ∈ f
    · obtain ⟨f, hf, hzf⟩ := hz
      exact Or.inl (Or.inr ⟨f, hf, Finset.singleton_subset_iff.2 hzf⟩)
    · exact Or.inr ⟨z, Finset.mem_filter.2 ⟨hW _ ht (Finset.mem_singleton_self z), ht,
        fun f hf hzf => hz ⟨f, hf, hzf⟩⟩, rfl⟩
  · rintro ((rfl | ⟨f, hf, htf⟩) | ⟨z, hz, rfl⟩)
    · exact hA.empty_mem
    · exact hA.mem_of_subset ((hF f).1 hf).1 htf
    · exact (Finset.mem_filter.1 hz).2.1

/-- In a singular combinatorial manifold, read in `ℕ`, the vertex links have spherical links. -/
theorem hasSphereLinks_link_of_isSingularCombinatorialManifold {n : ℕ}
    {P : PreAbstractSimplicialComplex (Fin n)} (h : P.IsSingularCombinatorialManifold 4) :
    ∀ v, {v} ∈ _root_.Pachner.rename (Fin.val : Fin n → ℕ) (_root_.Pachner.augment P) →
      _root_.Pachner.HasSphereLinks 4 (_root_.Pachner.link
        (_root_.Pachner.rename (Fin.val : Fin n → ℕ) (_root_.Pachner.augment P)) {v}) := by
  classical
  have hval : Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  rintro v ⟨s, hs, hsv⟩
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by
    rw [← Finset.card_image_of_injective _ hval]
    exact (congrArg Finset.card hsv).trans (Finset.card_singleton v))
  rw [← hsv]
  have hw : {w} ∈ P.faces :=
    (_root_.Pachner.mem_augment_iff_of_nonempty (Finset.singleton_nonempty w)).1 hs
  show _root_.Pachner.HasSphereLinks 4
    (_root_.Pachner.link (_root_.Pachner.rename (Fin.val : Fin n → ℕ) _) _)
  rw [link_image hval, ← _root_.Pachner.augment_link _ hw, ← _root_.Pachner.augment_map]
  have hlk : (P.link {w}).faces.Finite := Set.toFinite _
  obtain ⟨φ⟩ := PreAbstractSimplicialComplex.nonempty_plEquiv_of_injOn
    (f := (Fin.val : Fin n → ℕ)) hlk hval.injOn
    (Q := (P.link {w}).map (Fin.val : Fin n → ℕ)) rfl
  exact _root_.Pachner.hasSphereLinks_of_plEquiv (n := 3) (hlk.image _) (h.2 w hw) φ.symm

/-- **A presentation of a singular combinatorial manifold is good.** -/
theorem Presents.isGoodComplex {x : OrientedComplex} {c : (Fin 5 → U) →₀ ℤ}
    (hx : Presents x A c)
    (h : x.2.1.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4) :
    IsGoodComplex A := by
  classical
  obtain ⟨g, hg, rfl, -⟩ := hx
  obtain ⟨n, K, o⟩ := x
  dsimp only at h hg ⊢
  have hgood : IsGoodComplex (Finset.image (Fin.val : Fin n → ℕ) '' Stellar.baseFaces K) :=
    isGoodComplex_of_hasSphereLinks
      ((_root_.Pachner.isFiniteComplex_augment (Set.toFinite _)).rename _)
      (hasSphereLinks_link_of_isSingularCombinatorialManifold h)
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · refine ⟨∅, ∅, ⟨by simp, by simp, by simp, by simp⟩, by simp, Set.ext fun t => ?_⟩
    constructor
    · rintro ⟨s, -, rfl⟩
      exact Or.inl (Or.inl (by rw [Finset.eq_empty_of_isEmpty s, Finset.image_empty]))
    · rintro ((rfl | ⟨f, hf, -⟩) | ⟨z, hz, -⟩)
      · exact ⟨∅, Or.inl rfl, Finset.image_empty g⟩
      · simp at hf
      · simp at hz
  let e : ℕ → U := fun k => if hk : k < n then g ⟨k, hk⟩ else g i₀
  have he : e ∘ Fin.val = g := funext fun i => dif_pos i.2
  have := hgood.image (e := e) fun a ha b hb hab => by
    obtain ⟨_, ⟨s, -, rfl⟩, ha⟩ := ha
    obtain ⟨_, ⟨r, -, rfl⟩, hb⟩ := hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact congrArg Fin.val (hg (by simpa [← he] using hab))
  rw [Set.image_image] at this
  simpa only [Finset.image_image, he] using this

/-- A face of a good complex has at most five vertices. -/
theorem IsGoodComplex.card_le (hA : IsGoodComplex A) {t : Finset U} (ht : t ∈ A) : t.card ≤ 5 := by
  obtain ⟨F, S, hF, -, rfl⟩ := hA
  obtain (rfl | ⟨f, hf, htf⟩) | ⟨z, -, rfl⟩ := ht
  · simp
  · exact (Finset.card_le_card htf).trans (hF.card_eq f hf).le
  · simp

/-- **The faces of an oriented singular combinatorial manifold form a good complex.** -/
theorem isGoodComplex_baseFaces {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (o : K.stdTriangulation.Orientation 4)
    (h : K.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4) :
    IsGoodComplex (Stellar.baseFaces K) :=
  (presents_self ⟨n, K, o⟩).isGoodComplex h

end DouglasReutter.SingularPachner
