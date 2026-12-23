/-
Spherical links of complexes realising a combinatorial manifold.
-/
import Canon.Bridge.Proofs.Pachner.CommonSubdivision
import Canon.Lemmas.SimplicialComplex.OnFinsuppLink
import Canon.Lemmas.SimplicialComplex.Pachner.Faces
import Canon.Lemmas.SimplicialComplex.Pachner.Sphere

/-!
# Spherical links of complexes realising a combinatorial manifold

Piecewise linearly homeomorphic finite complexes are joined by a chain of exchanges, up to
renaming. With the vertex links of a combinatorial manifold this shows that the complexes
realising it have links that are spheres for bistellar moves.

* `Pachner.exists_chain_of_plEquiv`: the chain of exchanges.
* `Pachner.hasSphereLinks_of_plEquiv`: the links.
-/

open PreAbstractSimplicialComplex Geometry.SimplicialComplex

noncomputable section

namespace Pachner

variable {V W E : Type*} [DecidableEq V] [DecidableEq W] [Infinite V]

omit [DecidableEq W] [Infinite V] in
/-- A bijection between two finite sets extends to a permutation. -/
theorem exists_perm_eqOn {U : Type*} [DecidableEq U] {S : Finset U} {f : U → V} {g : U → V}
    (hf : Set.InjOn f S) (hg : Set.InjOn g S) :
    ∃ π : Equiv.Perm V, ∀ x ∈ S, π (f x) = g x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl V, by simp⟩
  | insert x S hx ih =>
    rw [Finset.coe_insert, Set.injOn_insert (Finset.mem_coe.not.2 hx)] at hf hg
    obtain ⟨π, hπ⟩ := ih hf.1 hg.1
    refine ⟨π.trans (Equiv.swap (π (f x)) (g x)), fun y hy => ?_⟩
    rw [Equiv.trans_apply]
    obtain rfl | hy := Finset.mem_insert.1 hy
    · exact Equiv.swap_apply_left _ _
    · rw [hπ y hy, Equiv.swap_apply_of_ne_of_ne]
      · intro e
        rw [← hπ y hy] at e
        exact hf.2 ⟨y, hy, π.injective e⟩
      · exact fun e => hg.2 ⟨y, hy, e⟩

omit [Infinite V] in
/-- An isomorphism reads one complex as a renaming of the other. -/
theorem exists_rename_of_isIsomorphic [Nonempty V] {X : PreAbstractSimplicialComplex V}
    {Y : PreAbstractSimplicialComplex W} (h : X.IsIsomorphic Y) :
    ∃ f : W → V, Set.InjOn f Y.vertices ∧ augment X = rename f (augment Y) := by
  classical
  obtain ⟨e, he⟩ := h
  have hXv : ∀ {s : Finset V}, s ∈ X.faces → ∀ i ∈ s, i ∈ X.vertices := fun hs i hi =>
    (X.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
  have hYv : ∀ {t : Finset W}, t ∈ Y.faces → ∀ i ∈ t, i ∈ Y.vertices := fun ht i hi =>
    (Y.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
  let f : W → V := fun i => if hi : i ∈ Y.vertices then e.symm ⟨i, hi⟩ else Classical.arbitrary V
  have hinj : Set.InjOn f Y.vertices := by
    intro i hi j hj hij
    simp only [f, dif_pos hi, dif_pos hj] at hij
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hij))
  have hmap : ∀ s : Finset X.vertices,
      (s.map (e.toEmbedding.trans (Function.Embedding.subtype _))).image f =
        s.map (Function.Embedding.subtype _) := by
    intro s
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp [f]
  refine ⟨f, hinj, ?_⟩
  rw [← augment_map]
  congr 1
  ext s
  constructor
  · intro hs
    let s₀ := s.subtype (· ∈ X.vertices)
    have h₀ : s₀.map (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem (hXv hs)
    exact ⟨_, (he s₀).1 (h₀.symm ▸ hs), (hmap s₀).trans h₀⟩
  · rintro ⟨t, ht, rfl⟩
    let s₀ : Finset X.vertices := (t.subtype (· ∈ Y.vertices)).map e.symm.toEmbedding
    have h₀ : s₀.map (e.toEmbedding.trans (Function.Embedding.subtype _)) = t := by
      simp only [s₀, Finset.map_map]
      refine Eq.trans (congrArg (fun g => Finset.map g _) ?_)
        ((Finset.subtype_map_of_mem (hYv ht)))
      ext i
      simp
    show t.image f ∈ X.faces
    rw [← h₀, hmap]
    exact (he s₀).2 (h₀.symm ▸ ht)

/-- Piecewise linearly homeomorphic finite complexes are joined by exchanges and a renaming. -/
theorem exists_chain_of_plEquiv {P : PreAbstractSimplicialComplex V}
    {Q : PreAbstractSimplicialComplex W} (hP : P.faces.Finite) (hQ : Q.faces.Finite)
    (e : PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q)) :
    ∃ f : W → V, Set.InjOn f Q.vertices ∧ Chain none (augment P) (rename f (augment Q)) := by
  obtain ⟨Q', hPQ, hiso⟩ := exists_stellarEquivalent_of_plEquiv hP hQ e
  obtain ⟨f, hf, he⟩ := exists_rename_of_isIsomorphic hiso
  exact ⟨f, hf, he ▸ (chain_of_stellarEquivalent hPQ).2⟩

variable [AddCommGroup E] [Module ℝ E] [DecidableEq E]

omit [DecidableEq V] [DecidableEq W] [Infinite V] in
/-- A finite geometric complex is piecewise linearly homeomorphic to the standard realisation of
its abstract complex. -/
theorem nonempty_plEquiv_onFinsupp (M : Geometry.SimplicialComplex ℝ E) (hM : M.faces.Finite) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) M.toPreAbstractSimplicialComplex) M) :=
  nonempty_plEquiv_of_image hM id M (Set.injOn_id _) (by simp)

omit [DecidableEq W] in
/-- The link of a vertex of a combinatorial manifold, read on an infinite type of vertices, is a
sphere for bistellar moves. -/
theorem isSphere_rename_link {n : ℕ} {M : Geometry.SimplicialComplex ℝ E}
    (hM : M.IsCombinatorialManifold n) {v : E} (hv : v ∈ M.vertices) {f : E → V}
    (hf : Set.InjOn f M.vertices) :
    IsSphere n (rename f (augment (M.toPreAbstractSimplicialComplex.link {v}))) := by
  classical
  set Lk := M.toPreAbstractSimplicialComplex.link {v}
  have hLk : Lk.faces.Finite := hM.1.subset fun t ht => by
    obtain ⟨hne, -, hm⟩ := ht
    exact M.down_closed hm Finset.subset_union_left hne
  have hlink := hM.2 v hv
  have htoPre := toPreAbstractSimplicialComplex_link_eq M {v}
  cases n with
  | zero =>
    have h0 : Lk.faces = ∅ := by
      show (M.toPreAbstractSimplicialComplex.link {v}).faces = ∅
      rw [← htoPre]
      exact hlink
    obtain ⟨w⟩ : Nonempty V := inferInstance
    refine ⟨{w}, rfl, ?_⟩
    have e : rename f (augment Lk) = boundary {w} := by
      ext t
      simp [rename, augment, h0, boundary, Finset.ssubset_singleton_iff]
    exact e ▸ .refl
  | succ m =>
    obtain ⟨eM⟩ := hlink
    obtain ⟨g⟩ : Nonempty (Fin (m + 2) ↪ V) :=
      ⟨Fin.valEmbedding.trans (Infinite.natEmbedding V)⟩
    set P := (properFaces (m + 1)).map g
    have hP : P.faces.Finite := (Set.toFinite _).image _
    obtain ⟨e₁⟩ := nonempty_plEquiv_of_injOn (f := g) (Q := P)
      (Set.toFinite (properFaces (m + 1)).faces) g.injective.injOn rfl
    obtain ⟨e₂⟩ := nonempty_plEquiv_onFinsupp (M.link {v})
      (hM.1.subset fun t ht => ht.1)
    rw [htoPre] at e₂
    obtain ⟨h, hh, hch⟩ := exists_chain_of_plEquiv hP hLk
      ((e₁.symm.trans eM.symm).trans e₂.symm)
    have hPb : augment P = boundary ((Finset.univ : Finset (Fin (m + 2))).map g) := by
      ext t
      rw [augment_map, mem_boundary]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Finset.map_eq_image]
        refine ⟨Finset.image_subset_image (Finset.subset_univ u), fun hs => ?_⟩
        rw [Finset.image_subset_image_iff g.injective, Finset.univ_subset_iff] at hs
        rcases hu with hu | hu
        · exact Finset.univ_nonempty.ne_empty (hs.symm.trans hu)
        · exact hu.2 hs
      · rintro ⟨hsub, hn⟩
        rw [Finset.map_eq_image] at hsub hn
        obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hsub
        refine ⟨u, ?_, rfl⟩
        obtain rfl | hne := u.eq_empty_or_nonempty
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, fun hu => hn (hu ▸ subset_rfl)⟩
    rw [hPb] at hch
    have hcard : ((Finset.univ : Finset (Fin (m + 2))).map g).card = m + 1 + 1 := by simp
    obtain ⟨Δ, hΔ, hΔch⟩ : IsSphere (m + 1) (rename h (augment Lk)) :=
      ⟨_, hcard, hch.chain_of_hasSphereLinks m.succ_pos
        (isSphere_boundary hcard).hasSphereLinks⟩
    have hfin := isFiniteComplex_augment hLk
    have hsub : Lk.vertices ⊆ M.vertices := fun x hx =>
      M.down_closed hx.2.2 Finset.subset_union_left (Finset.singleton_nonempty x)
    obtain ⟨π, hπ⟩ := exists_perm_eqOn (S := (vertexSet_augment Lk ▸ hfin.finite_vertexSet).toFinset)
      (f := h) (g := f) (by rw [Set.Finite.coe_toFinset]; exact hh)
      (by rw [Set.Finite.coe_toFinset]; exact hf.mono hsub)
    refine ⟨Δ, hΔ, hΔch.trans ?_⟩
    have e : rename π (rename h (augment Lk)) = rename f (augment Lk) := by
      rw [rename_rename]
      refine rename_congr hfin fun x hx => hπ x ?_
      rw [Set.Finite.mem_toFinset, ← vertexSet_augment]
      exact hx
    exact e ▸ Chain.of_rename (hfin.rename h) π

/-- A complex realising a combinatorial manifold has spherical links. -/
theorem hasSphereLinks_of_plEquiv {n : ℕ} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {M : Geometry.SimplicialComplex ℝ E}
    (hM : M.IsCombinatorialManifold n) (φ : PLEquiv (onFinsupp (𝕜 := ℝ) K) M) :
    HasSphereLinks (n + 1) (augment K) := by
  classical
  obtain ⟨e⟩ := nonempty_plEquiv_onFinsupp M hM.1
  obtain ⟨f, hf, hch⟩ := exists_chain_of_plEquiv hK hM.1 (φ.trans e.symm)
  have hfin := isFiniteComplex_augment (K := M.toPreAbstractSimplicialComplex) hM.1
  have hlinks : HasSphereLinks (n + 1) (rename f (augment M.toPreAbstractSimplicialComplex)) := by
    rintro x ⟨s, hs, hsx⟩
    obtain ⟨v, rfl⟩ : ∃ v, s = {v} := by
      refine Finset.card_eq_one.1 ?_
      rw [← Finset.card_image_of_injOn (f := f) fun a ha b hb h => hf
        (vertexSet_augment M.toPreAbstractSimplicialComplex ▸ hfin.subset_vertexSet hs ha)
        (vertexSet_augment M.toPreAbstractSimplicialComplex ▸ hfin.subset_vertexSet hs hb) h]
      exact congrArg Finset.card hsx |>.trans (Finset.card_singleton x)
    obtain rfl : f v = x := Finset.singleton_injective ((Finset.image_singleton f v).symm.trans hsx)
    have hv : v ∈ M.vertices :=
      (mem_augment_iff_of_nonempty (Finset.singleton_nonempty v)).1 hs
    have key := isSphere_rename_link hM hv hf
    rw [augment_link _ hv] at key
    suffices e : link (rename f (augment M.toPreAbstractSimplicialComplex)) {f v} =
        rename f (link (augment M.toPreAbstractSimplicialComplex) {v}) from
      e ▸ (Nat.add_sub_cancel n 1).symm ▸ key
    ext t
    constructor
    · rintro ⟨hd, u, hu, hut⟩
      obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1
        (Finset.subset_union_right.trans hut.symm.subset)
      have hu' := hfin.subset_vertexSet hu
      rw [vertexSet_augment] at hu'
      have hvt : v ∉ t' := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self _)
        (Finset.mem_image_of_mem f h)
      refine ⟨t', ⟨Finset.disjoint_singleton_left.2 hvt, hfin.mem_of_subset hu ?_⟩, rfl⟩
      refine Finset.union_subset (Finset.singleton_subset_iff.2 ?_) ht'
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1
        (hut.symm.subset (Finset.mem_union_left _ (Finset.mem_singleton_self (f v))))
      rwa [← hf (hu' hw) hv hwv]
    · rintro ⟨t', ⟨hd, hm⟩, rfl⟩
      have hm' := hfin.subset_vertexSet hm
      rw [vertexSet_augment] at hm'
      refine ⟨Finset.disjoint_singleton_left.2 fun h => ?_,
        {v} ∪ t', hm, by simp only [Finset.image_union, Finset.image_singleton]⟩
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h
      exact Finset.disjoint_singleton_left.1 hd
        (hf (hm' (Finset.mem_union_right _ hw)) hv hwv ▸ hw)
  have hD : Chain (some (n + 1)) (rename f (augment M.toPreAbstractSimplicialComplex)) (augment K) :=
    hch.symm.chain_of_hasSphereLinks n.succ_pos hlinks
  exact hD.hasSphereLinks hlinks

end Pachner
