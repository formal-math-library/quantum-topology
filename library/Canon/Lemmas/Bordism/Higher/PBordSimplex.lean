import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.Higher.Calculus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The simplicial structure maps of the spaces of embedded bordisms are well defined

For a simplex `σ : HigherBord.PBordSimplex r n d k l` this file proves that the conditions on
`σ.M` are inherited

* by its preimage under the map of total spaces induced by a map of vertex sets
  (the spatial structure maps),
* by its part over the smaller family of boxes obtained by selecting some of the intervals
  (the simplicial structure maps in the `d` box directions),
* by the union with finitely many disjoint simplices with the same intervals, and
* by its image under the inclusion `ℝ^r ⊂ ℝ^(r+1)` (`HigherBord.PBordSimplex.stabilize`).
-/

open scoped ContDiff

namespace HigherBord

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-! ### The ambient vector space -/

/-- The linear map of ambient spaces induced by a map of vertex sets: the identity on
`ℝ^r × ℝ^d` and the linear pushforward on `ℝ^(m+1)`. -/
def Ambient.map (r d : ℕ) {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    Ambient r d m →L[ℝ] Ambient r d l :=
  (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
    ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prodMap (ExtSimplex.pushforward f))

/-- The components of the image under the linear map of ambient spaces. -/
theorem Ambient.map_apply (f : Fin (m + 1) → Fin (l + 1)) (e : Ambient r d m) :
    Ambient.map r d f e = (e.1, e.2.1, ExtSimplex.pushforward f e.2.2) := rfl

/-- The inclusion into the ambient space intertwines the maps induced by a map of vertex
sets. -/
theorem Total.toAmbient_map (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) :
    (Total.map f x).toAmbient = Ambient.map r d f x.toAmbient := rfl

/-- The inclusion of the total space into the ambient space is injective. -/
theorem Total.toAmbient_injective :
    Function.Injective (Total.toAmbient (r := r) (d := d) (l := l)) := by
  rintro ⟨v, t, s⟩ ⟨v', t', s'⟩ h
  simp only [Total.toAmbient, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp [h1, h2, Subtype.ext h3]

/-- The inclusion of the total space into the ambient space is continuous. -/
theorem Total.continuous_toAmbient :
    Continuous (Total.toAmbient (r := r) (d := d) (l := l)) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- The maps of total spaces induced by maps of vertex sets are continuous. -/
theorem Total.continuous_map (f : Fin (m + 1) → Fin (l + 1)) :
    Continuous (Total.map (r := r) (d := d) f) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((ExtSimplex.continuous_map f).comp (continuous_snd.comp continuous_snd)))

/-- The map of total spaces induced by the identity is the identity. -/
theorem Total.map_id (x : Total r d l) : Total.map (id : Fin (l + 1) → Fin (l + 1)) x = x := by
  obtain ⟨v, t, s⟩ := x
  simp [Total.map, ExtSimplex.map_id]

/-- The map of total spaces induced by a composite is the composite. -/
theorem Total.map_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (x : Total r d m) : Total.map (g ∘ f) x = Total.map g (Total.map f x) := by
  obtain ⟨v, t, s⟩ := x
  simp [Total.map, ExtSimplex.map_comp]

/-- The preimage, under the linear map of ambient spaces, of the image of a set of the total
space is the image of its preimage under the map of total spaces. -/
theorem Ambient.map_preimage_image (f : Fin (m + 1) → Fin (l + 1)) (M : Set (Total r d l)) :
    Ambient.map r d f ⁻¹' (Total.toAmbient '' M) = Total.toAmbient '' (Total.map f ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [Ambient.map_apply] at hxe
    have hsum : ∑ i, e.2.2 i = 1 := by
      rw [← ExtSimplex.sum_pushforward f]
      have : ExtSimplex.pushforward f e.2.2 = x.2.2.1 := by
        simpa [Total.toAmbient] using (congrArg (fun y => y.2.2) hxe).symm
      rw [this]
      exact x.2.2.2
    refine ⟨(e.1, e.2.1, ⟨e.2.2, hsum⟩), ?_, rfl⟩
    have : Total.map f (e.1, e.2.1, ⟨e.2.2, hsum⟩) = x := by
      apply Total.toAmbient_injective
      rw [Total.toAmbient_map]
      exact hxe.symm
    simpa [Set.mem_preimage, this] using hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Total.map f x, hx, rfl⟩

/-- A vector is a direction of the extended simplex exactly when its coordinates sum to zero. -/
theorem mem_simplexDirection {l : ℕ} (h : Fin (l + 1) → ℝ) :
    h ∈ simplexDirection l ↔ ∑ i, h i = 0 := by
  simp [simplexDirection, LinearMap.mem_ker]

/-- The dimension of the ambient vector space. -/
theorem finrank_ambient (r d l : ℕ) : Module.finrank ℝ (Ambient r d l) = r + d + (l + 1) := by
  simp [Ambient, Module.finrank_prod, add_assoc]

/-- The linear pushforward preserves the directions of the extended simplices. -/
theorem ExtSimplex.pushforward_mem_simplexDirection (f : Fin (m + 1) → Fin (l + 1))
    {h : Fin (m + 1) → ℝ} (hh : h ∈ simplexDirection m) :
    ExtSimplex.pushforward f h ∈ simplexDirection l := by
  rw [mem_simplexDirection] at hh ⊢
  rw [ExtSimplex.sum_pushforward, hh]

/-- A subspace of the ambient space whose simplex components fill the directions of the simplex
spans the ambient space together with the range of the map induced by `f`. -/
theorem Ambient.exists_map_add (f : Fin (m + 1) → Fin (l + 1)) (K : Submodule ℝ (Ambient r d l))
    (hK : ∀ h ∈ simplexDirection l, ∃ e ∈ K, e.2.2 = h) (y : Ambient r d l) :
    ∃ e' : Ambient r d m, ∃ e ∈ K, y = Ambient.map r d f e' + e := by
  set c : ℝ := ∑ i, y.2.2 i with hc
  have hw : y.2.2 - Pi.single (f 0) c ∈ simplexDirection l := by
    rw [mem_simplexDirection]
    simp [Finset.sum_sub_distrib, hc]
  obtain ⟨e, heK, he⟩ := hK _ hw
  refine ⟨(y.1 - e.1, y.2.1 - e.2.1, Pi.single 0 c), e, heK, ?_⟩
  rw [Ambient.map_apply]
  simp only [ExtSimplex.pushforward_single]
  ext : 1
  · simp
  · ext : 1
    · simp
    · simp [he]

/-! ### The spatial structure maps -/

/-- The spatial structure map keeps the manifold inside the family of boxes. -/
theorem PBordSimplex.spatial_subset_box (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) (hx : Total.map f x ∈ σ.M) :
    x.2 ∈ boxFamily fun i => (σ.I i).spatial f :=
  σ.subset_box _ hx

/-- The spatial structure map keeps the image in `ℝ^r` bounded. -/
theorem PBordSimplex.spatial_isBounded (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) : Bornology.IsBounded (Prod.fst '' (Total.map f ⁻¹' σ.M)) := by
  refine σ.isBounded.subset ?_
  rintro v ⟨x, hx, rfl⟩
  exact ⟨Total.map f x, hx, rfl⟩

/-- The spatial structure map keeps the manifold closed in the family of boxes. -/
theorem PBordSimplex.spatial_isClosed (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) (hx : x ∈ closure (Total.map f ⁻¹' σ.M))
    (hbox : x.2 ∈ boxFamily fun i => (σ.I i).spatial f) : Total.map f x ∈ σ.M :=
  σ.isClosed _ ((Total.continuous_map f).closure_preimage_subset _ hx) hbox

/-- The spatial structure map keeps the projection to the family of boxes proper. -/
theorem PBordSimplex.spatial_proper (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (K : Set ((Fin d → ℝ) × ExtSimplex m))
    (hK : K ⊆ boxFamily fun i => (σ.I i).spatial f) (hKc : IsCompact K) :
    IsCompact (Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' K) := by
  set φ : (Fin d → ℝ) × ExtSimplex m → (Fin d → ℝ) × ExtSimplex l :=
    fun q => (q.1, ExtSimplex.map f q.2) with hφ
  have hφc : Continuous φ :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)
  have hK2 : φ '' K ⊆ boxFamily σ.I := by
    rintro _ ⟨q, hq, rfl⟩
    exact hK hq
  have hC : IsCompact (σ.M ∩ Prod.snd ⁻¹' (φ '' K)) := σ.proper _ hK2 (hKc.image hφc)
  have hsub : Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' K ⊆
      (Prod.fst '' (σ.M ∩ Prod.snd ⁻¹' (φ '' K))) ×ˢ K := by
    rintro x ⟨hxM, hxK⟩
    exact ⟨⟨Total.map f x, ⟨hxM, ⟨x.2, hxK, rfl⟩⟩, rfl⟩, hxK⟩
  have hclosed : IsClosed (Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' K) := by
    have h1 : Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' K =
        Total.map f ⁻¹' (σ.M ∩ Prod.snd ⁻¹' (φ '' K)) ∩ Prod.snd ⁻¹' K := by
      ext x
      constructor
      · rintro ⟨hxM, hxK⟩
        exact ⟨⟨hxM, ⟨x.2, hxK, rfl⟩⟩, hxK⟩
      · rintro ⟨⟨hxM, -⟩, hxK⟩
        exact ⟨hxM, hxK⟩
    rw [h1]
    exact (hC.isClosed.preimage (Total.continuous_map f)).inter
      (hKc.isClosed.preimage continuous_snd)
  exact ((hC.image continuous_fst).prod hKc).of_isClosed_subset hclosed hsub

/-- The linear pushforward detects the directions of the extended simplices: it preserves the sum
of the coordinates. -/
theorem ExtSimplex.mem_simplexDirection_of_pushforward (f : Fin (m + 1) → Fin (l + 1))
    {h : Fin (m + 1) → ℝ} (hh : ExtSimplex.pushforward f h ∈ simplexDirection l) :
    h ∈ simplexDirection m := by
  rw [mem_simplexDirection] at hh ⊢
  rwa [ExtSimplex.sum_pushforward] at hh

/-- The spatial structure map keeps the submersion onto the extended simplex. -/
theorem PBordSimplex.spatial_submersion (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) (hx : Total.map f x ∈ σ.M) :
    IsSubmersiveOnAt (n + m) (Total.toAmbient '' (Total.map f ⁻¹' σ.M)) (simplexProj r d m)
      (simplexDirection m) x.toAmbient := by
  rw [← Ambient.map_preimage_image]
  have h := σ.submersion _ hx
  rw [Total.toAmbient_map] at h
  refine h.preimage_linear (Ambient.map r d f) ?_ ?_ ?_
    fun e' he' => ExtSimplex.mem_simplexDirection_of_pushforward f he'
  · rw [finrank_ambient, finrank_ambient]; omega
  · intro K hK y
    exact Ambient.exists_map_add f K (fun h hh => hK h hh) y
  · intro K hK w' hw'
    obtain ⟨e, heK, he⟩ := hK _ (ExtSimplex.pushforward_mem_simplexDirection f hw')
    refine ⟨(e.1, e.2.1, w'), ?_, rfl⟩
    have : Ambient.map r d f (e.1, e.2.1, w') = e := by
      rw [Ambient.map_apply]
      change simplexProj r d l e = _ at he
      simp only [simplexProj, LinearMap.coe_mk, AddHom.coe_mk] at he
      simp [← he]
    rw [this]
    exact heK

/-- The spatial structure map keeps the submersivity of `p_{i,…,d}` over the intervals. -/
theorem PBordSimplex.spatial_cut_submersive (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (i : Fin d) (j : Fin (k i + 1)) (x : Total r d m)
    (hx : Total.map f x ∈ σ.M)
    (h1 : (σ.I i).a j (ExtSimplex.map f x.2.2) ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j (ExtSimplex.map f x.2.2)) :
    IsSubmersiveOnAt (n + m) (Total.toAmbient '' (Total.map f ⁻¹' σ.M)) (cutProj r d m i)
      (Submodule.prod ⊤ (simplexDirection m)) x.toAmbient := by
  rw [← Ambient.map_preimage_image]
  have h := σ.cut_submersive i j _ hx h1 h2
  rw [Total.toAmbient_map] at h
  refine h.preimage_linear (Ambient.map r d f) ?_ ?_ ?_
    fun e' he' => ⟨trivial, ExtSimplex.mem_simplexDirection_of_pushforward f he'.2⟩
  · rw [finrank_ambient, finrank_ambient]; omega
  · intro K hK y
    refine Ambient.exists_map_add f K (fun h hh => ?_) y
    obtain ⟨e, heK, he⟩ := hK (0, h) ⟨Submodule.mem_top, hh⟩
    exact ⟨e, heK, congrArg Prod.snd he⟩
  · rintro K hK ⟨u, h'⟩ ⟨-, hh'⟩
    obtain ⟨e, heK, he⟩ := hK (u, ExtSimplex.pushforward f h')
      ⟨Submodule.mem_top, ExtSimplex.pushforward_mem_simplexDirection f hh'⟩
    have he1 : (fun j : {j : Fin d // i ≤ j} => e.2.1 j.1) = u := congrArg Prod.fst he
    have he2 : e.2.2 = ExtSimplex.pushforward f h' := congrArg Prod.snd he
    refine ⟨(e.1, e.2.1, h'), ?_, ?_⟩
    · have : Ambient.map r d f (e.1, e.2.1, h') = e := by
        rw [Ambient.map_apply]
        simp [← he2]
      rw [this]
      exact heK
    · change ((fun j : {j : Fin d // i ≤ j} => e.2.1 j.1), h') = (u, h')
      rw [he1]

/-! ### The simplicial structure maps -/

/-- The family of boxes spanned by a selection of the intervals lies in the family of boxes
spanned by all of them. -/
theorem boxFamily_reindex_subset (I : ∀ i : Fin d, IntSimplex (k i) l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    boxFamily (fun i => (I i).reindex (g i)) ⊆ boxFamily I := by
  intro q hq i
  obtain ⟨h1, h2⟩ := hq i
  exact ⟨lt_of_le_of_lt ((I i).a_mono 0 (g i 0) (Fin.zero_le _) q.2) h1,
    lt_of_lt_of_le h2 ((I i).b_mono (g i (Fin.last (k' i))) (Fin.last (k i)) (Fin.le_last _) q.2)⟩

/-- The family of boxes is cut out of the total space by an open subset of the ambient vector
space. -/
theorem exists_isOpen_ambient_box (r : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧
      ∀ x : Total r d l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I := by
  have hA : ∀ i : Fin d, ∃ A : (Fin (l + 1) → ℝ) → ℝ, Continuous A ∧
      ∀ s : ExtSimplex l, A s.1 = (I i).a 0 s := fun i => by
    obtain ⟨G, hG, hGg⟩ := (I i).smooth_a 0
    exact ⟨G, hG.continuous, hGg⟩
  have hB : ∀ i : Fin d, ∃ B : (Fin (l + 1) → ℝ) → ℝ, Continuous B ∧
      ∀ s : ExtSimplex l, B s.1 = (I i).b (Fin.last (k i)) s := fun i => by
    obtain ⟨G, hG, hGg⟩ := (I i).smooth_b (Fin.last (k i))
    exact ⟨G, hG.continuous, hGg⟩
  choose A hAc hAI using hA
  choose B hBc hBI using hB
  refine ⟨⋂ i : Fin d, ({e : Ambient r d l | A i e.2.2 < e.2.1 i} ∩
    {e : Ambient r d l | e.2.1 i < B i e.2.2}), ?_, ?_⟩
  · refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
    · exact isOpen_lt ((hAc i).comp (continuous_snd.comp continuous_snd))
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    · exact isOpen_lt ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
        ((hBc i).comp (continuous_snd.comp continuous_snd))
  · intro x
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, boxFamily, Total.toAmbient,
      hAI, hBI]

/-- The image in the ambient space of the part of a set over a family of boxes is cut out of the
image of the set by any subset of the ambient space that cuts out the family of boxes. -/
theorem Total.image_inter_box (M : Set (Total r d l)) (I : ∀ i : Fin d, IntSimplex (k i) l)
    {W : Set (Ambient r d l)} (hW : ∀ x : Total r d l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I) :
    Total.toAmbient '' (M ∩ Prod.snd ⁻¹' boxFamily I) = Total.toAmbient '' M ∩ W := by
  ext e
  constructor
  · rintro ⟨x, ⟨hxM, hxI⟩, rfl⟩
    exact ⟨⟨x, hxM, rfl⟩, (hW x).2 hxI⟩
  · rintro ⟨⟨x, hxM, rfl⟩, hxW⟩
    exact ⟨x, ⟨hxM, (hW x).1 hxW⟩, rfl⟩

/-- Selecting intervals keeps the image in `ℝ^r` bounded. -/
theorem PBordSimplex.simplicial_isBounded (σ : PBordSimplex r n d k l)
    (J : Set ((Fin d → ℝ) × ExtSimplex l)) :
    Bornology.IsBounded (Prod.fst '' (σ.M ∩ Prod.snd ⁻¹' J)) :=
  σ.isBounded.subset (Set.image_mono Set.inter_subset_left)

/-- Selecting intervals keeps the manifold closed in the smaller family of boxes. -/
theorem PBordSimplex.simplicial_isClosed (σ : PBordSimplex r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (x : Total r d l)
    (hx : x ∈ closure (σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i)))
    (hbox : x.2 ∈ boxFamily fun i => (σ.I i).reindex (g i)) :
    x ∈ σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i) :=
  ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) (boxFamily_reindex_subset σ.I g hbox),
    hbox⟩

/-- Selecting intervals keeps the projection to the smaller family of boxes proper. -/
theorem PBordSimplex.simplicial_proper (σ : PBordSimplex r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (K : Set ((Fin d → ℝ) × ExtSimplex l))
    (hK : K ⊆ boxFamily fun i => (σ.I i).reindex (g i)) (hKc : IsCompact K) :
    IsCompact (σ.M ∩ Prod.snd ⁻¹' (boxFamily fun i => (σ.I i).reindex (g i)) ∩
      Prod.snd ⁻¹' K) := by
  have h : σ.M ∩ Prod.snd ⁻¹' (boxFamily fun i => (σ.I i).reindex (g i)) ∩ Prod.snd ⁻¹' K =
      σ.M ∩ Prod.snd ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨⟨hxM, -⟩, hxK⟩
      exact ⟨hxM, hxK⟩
    · rintro ⟨hxM, hxK⟩
      exact ⟨⟨hxM, hK hxK⟩, hxK⟩
  rw [h]
  exact σ.proper K (hK.trans (boxFamily_reindex_subset σ.I g)) hKc

/-- Selecting intervals keeps the submersion onto the extended simplex. -/
theorem PBordSimplex.simplicial_submersion (σ : PBordSimplex r n d k l)
    (I' : ∀ i : Fin d, IntSimplex (k' i) l) (x : Total r d l) (hx : x ∈ σ.M)
    (hbox : x.2 ∈ boxFamily I') :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' boxFamily I'))
      (simplexProj r d l) (simplexDirection l) x.toAmbient := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I'
  rw [Total.image_inter_box σ.M I' hW]
  exact (σ.submersion x hx).inter_open hWo ((hW x).2 hbox)

/-- Selecting intervals keeps the submersivity of `p_{i,…,d}` over the selected intervals. -/
theorem PBordSimplex.simplicial_cut_submersive (σ : PBordSimplex r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (i : Fin d) (j : Fin (k' i + 1))
    (x : Total r d l) (hx : x ∈ σ.M)
    (hbox : x.2 ∈ boxFamily fun i => (σ.I i).reindex (g i))
    (h1 : ((σ.I i).reindex (g i)).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ ((σ.I i).reindex (g i)).b j x.2.2) :
    IsSubmersiveOnAt (n + l)
      (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i)))
      (cutProj r d l i) (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r fun i => (σ.I i).reindex (g i)
  rw [Total.image_inter_box σ.M _ hW]
  exact (σ.cut_submersive i (g i j) x hx h1 h2).inter_open hWo ((hW x).2 hbox)

/-! ### Disjoint unions

A finite family of simplices of the space of embedded bordisms with the same intervals and
pairwise disjoint manifolds has a union: the union of the manifolds, with the common intervals,
is again a simplex.  This is what makes the maps of the `Γ`-object of embedded bordisms well
defined. -/

section Union

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The total space carries the topology induced from the ambient vector space. -/
theorem Total.isInducing_toAmbient :
    Topology.IsInducing (Total.toAmbient (r := r) (d := d) (l := l)) :=
  Topology.IsInducing.prodMap .id (Topology.IsInducing.prodMap .id .subtypeVal)

/-- A point of the total space outside the closure of a set has an open neighbourhood in the
ambient vector space that misses the set. -/
theorem Total.exists_isOpen_ambient_of_notMem_closure {N : Set (Total r d l)} {x : Total r d l}
    (hx : x ∉ closure N) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧ ∀ y ∈ N, y.toAmbient ∉ W := by
  obtain ⟨W, hW, hWN⟩ :=
    Total.isInducing_toAmbient.isOpen_iff.1 (isOpen_compl_iff.2 (isClosed_closure (s := N)))
  refine ⟨W, hW, ?_, fun y hy hyW => ?_⟩
  · have : x ∈ Total.toAmbient ⁻¹' W := by rw [hWN]; exact hx
    exact this
  · have : y ∈ Total.toAmbient ⁻¹' W := hyW
    rw [hWN] at this
    exact this (subset_closure hy)

/-- In a finite family of simplices with the same intervals and pairwise disjoint manifolds, a
point of one of the manifolds is not in the closure of the union of the others. -/
theorem PBordSimplex.notMem_closure_iUnion_ne {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → PBordSimplex r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (β : ι) (x : Total r d l) (hx : x ∈ (σ β).M) :
    x ∉ closure (⋃ γ : {γ : ι // γ ≠ β}, (σ γ.1).M) := by
  have hxbox : x.2 ∈ boxFamily I := hI β ▸ (σ β).subset_box x hx
  rw [closure_iUnion_of_finite]
  intro hmem
  obtain ⟨⟨γ, hγ⟩, hxγ⟩ := Set.mem_iUnion.1 hmem
  have hxM : x ∈ (σ γ).M := (σ γ).isClosed x hxγ ((hI γ).symm ▸ hxbox)
  exact Set.disjoint_left.1 (hdisj hγ) hxM hx

/-- In a finite family of simplices with the same intervals and pairwise disjoint manifolds, each
point of one of the manifolds has an open neighbourhood in the ambient vector space in which the
union of the manifolds coincides with that manifold. -/
theorem PBordSimplex.exists_isOpen_iUnion_inter {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → PBordSimplex r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (β : ι) (x : Total r d l) (hx : x ∈ (σ β).M) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' (σ β).M ∩ W = Total.toAmbient '' (⋃ γ, (σ γ).M) ∩ W := by
  have hnot := PBordSimplex.notMem_closure_iUnion_ne I σ hI hdisj β x hx
  obtain ⟨W, hW, hxW, hWN⟩ := Total.exists_isOpen_ambient_of_notMem_closure hnot
  refine ⟨W, hW, hxW, ?_⟩
  ext e
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, heW⟩
    exact ⟨⟨y, Set.mem_iUnion.2 ⟨β, hy⟩, rfl⟩, heW⟩
  · rintro ⟨⟨y, hy, rfl⟩, heW⟩
    obtain ⟨γ, hyγ⟩ := Set.mem_iUnion.1 hy
    by_cases hγ : γ = β
    · subst hγ
      exact ⟨⟨y, hyγ, rfl⟩, heW⟩
    · exact absurd heW (hWN y (Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, hyγ⟩))

/-- The union of a finite family of simplices with the same intervals and pairwise disjoint
manifolds: a simplex with these intervals whose manifold is the union of the manifolds. -/
theorem PBordSimplex.exists_iUnion {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → PBordSimplex r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) :
    ∃ τ : PBordSimplex r n d k l, τ.I = I ∧ τ.M = ⋃ β, (σ β).M := by
  refine ⟨{ I := I
            M := ⋃ β, (σ β).M
            subset_box := ?_
            isBounded := ?_
            isClosed := ?_
            proper := ?_
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl⟩
  · intro x hx
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    exact hI β ▸ (σ β).subset_box x hβ
  · rw [Set.image_iUnion]
    exact (Bornology.isBounded_iUnion).2 fun β => (σ β).isBounded
  · intro x hx hbox
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨β, (σ β).isClosed x hβ ((hI β).symm ▸ hbox)⟩
  · intro K hK hKc
    rw [Set.iUnion_inter]
    exact isCompact_iUnion fun β => (σ β).proper K ((hI β).symm ▸ hK) hKc
  · intro x hx
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    obtain ⟨W, hW, hxW, hWeq⟩ := PBordSimplex.exists_isOpen_iUnion_inter I σ hI hdisj β x hβ
    exact ((σ β).submersion x hβ).congr_inter hW hxW hWeq
  · intro i j x hx h1 h2
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    obtain ⟨W, hW, hxW, hWeq⟩ := PBordSimplex.exists_isOpen_iUnion_inter I σ hI hdisj β x hβ
    have hIβ := hI β
    subst hIβ
    exact ((σ β).cut_submersive i j x hβ h1 h2).congr_inter hW hxW hWeq

end Union

/-! ### Adding a coordinate to `V` -/

/-- The map `ℝ^(r+1) × ℝ^d × |Δ^l|_e → ℝ^r × ℝ^d × |Δ^l|_e` that forgets the last coordinate
of `ℝ^(r+1)`. -/
def Total.dropLast (x : Total (r + 1) d l) : Total r d l := (fun i => x.1 i.castSucc, x.2)

/-- The linear map `ℝ^(r+1) × ℝ^d × ℝ^(l+1) → ℝ^r × ℝ^d × ℝ^(l+1)` that forgets the last
coordinate of `ℝ^(r+1)`. -/
def Ambient.dropLast (r d l : ℕ) : Ambient (r + 1) d l →L[ℝ] Ambient r d l :=
  (Pi.compRightL ℝ (fun _ => ℝ) Fin.castSucc).prodMap
    (ContinuousLinearMap.id ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))

/-- The last coordinate of `ℝ^(r+1)` as a linear functional on `ℝ^(r+1) × ℝ^d × ℝ^(l+1)`. -/
def Ambient.lastCoord (r d l : ℕ) : Ambient (r + 1) d l →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (Fin.last r)).comp
    (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))

/-- Forgetting the last coordinate is continuous. -/
theorem Total.continuous_dropLast :
    Continuous (Total.dropLast (r := r) (d := d) (l := l)) :=
  (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_fst).prodMk continuous_snd

/-- The image in the ambient space of the set of points with vanishing last coordinate that a
set `M` contains after the last coordinate is forgotten. -/
theorem Total.image_dropLast_preimage (M : Set (Total r d l)) :
    Total.toAmbient '' {x : Total (r + 1) d l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} =
      Ambient.dropLast r d l ⁻¹' (Total.toAmbient '' M) ∩
        {e | Ambient.lastCoord r d l e = 0} := by
  ext e
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨x.dropLast, hx, rfl⟩, hx0⟩
  · rintro ⟨⟨y, hy, hye⟩, he0⟩
    have h1 : y.1 = fun i => e.1 i.castSucc := congrArg Prod.fst hye
    have h2 : (y.2.1, y.2.2.1) = e.2 := congrArg Prod.snd hye
    refine ⟨(e.1, y.2), ⟨?_, he0⟩, Prod.ext rfl h2⟩
    have : Total.dropLast (e.1, y.2) = y := Prod.ext h1.symm rfl
    exact this ▸ hy

/-- Submersivity is kept when a coordinate is added to `V`. -/
theorem IsSubmersiveOnAt.dropLast {c : ℕ} {M : Set (Total r d l)} {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G} {x : Total (r + 1) d l}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T x.dropLast.toAmbient)
    (hlast : x.1 (Fin.last r) = 0) :
    IsSubmersiveOnAt c
      (Total.toAmbient '' {x : Total (r + 1) d l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0})
      (p.comp (Ambient.dropLast r d l : Ambient (r + 1) d l →ₗ[ℝ] Ambient r d l)) T
      x.toAmbient := by
  rw [Total.image_dropLast_preimage]
  refine IsSubmersiveOnAt.preimage_inter_ker (Ambient.dropLast r d l) (Ambient.lastCoord r d l)
    (fun e => (Fin.snoc e.1 0, e.2)) (fun e => ?_) (fun e => ?_)
    (u := (Pi.single (Fin.last r) 1, 0)) ?_ ?_ ?_ h
    (by simpa [Ambient.lastCoord, Total.toAmbient] using hlast)
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [Ambient.dropLast]
  · simp [Ambient.lastCoord]
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [Ambient.dropLast, Fin.castSucc_ne_last]
  · simp [Ambient.lastCoord]
  · rw [finrank_ambient, finrank_ambient]
    omega

/-- Adding a coordinate to `V` keeps the image in `V` bounded. -/
theorem PBordSimplex.stabilize_isBounded (σ : PBordSimplex r n d k l) :
    Bornology.IsBounded (Prod.fst ''
      {x : Total (r + 1) d l | x.dropLast ∈ σ.M ∧ x.1 (Fin.last r) = 0}) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [hx0, norm_zero]
    exact le_max_right C 0
  · exact ((norm_le_pi_norm (Total.dropLast x).1 i).trans (hC _ ⟨_, hx, rfl⟩)).trans
      (le_max_left C 0)

/-- Adding a coordinate to `V` keeps the manifold closed in `V` times the family of boxes. -/
theorem PBordSimplex.stabilize_isClosed (σ : PBordSimplex r n d k l) (x : Total (r + 1) d l)
    (hx : x ∈ closure {x : Total (r + 1) d l | x.dropLast ∈ σ.M ∧ x.1 (Fin.last r) = 0})
    (hbox : x.2 ∈ boxFamily σ.I) : x.dropLast ∈ σ.M ∧ x.1 (Fin.last r) = 0 := by
  have h1 : x.dropLast ∈ closure σ.M :=
    Total.continuous_dropLast.closure_preimage_subset σ.M (closure_mono (fun y hy => hy.1) hx)
  have h2 : x.1 (Fin.last r) = 0 :=
    closure_minimal (fun y hy => hy.2)
      (isClosed_eq ((continuous_apply (Fin.last r)).comp continuous_fst) continuous_const) hx
  exact ⟨σ.isClosed _ h1 hbox, h2⟩

/-- A family of bordisms embedded in `ℝ^r × ℝ^d`, regarded as embedded in `ℝ^(r+1) × ℝ^d`
through the inclusion of `ℝ^r` as the vectors with vanishing last coordinate. -/
def PBordSimplex.stabilize (σ : PBordSimplex r n d k l) : PBordSimplex (r + 1) n d k l where
  I := σ.I
  M := {x | x.dropLast ∈ σ.M ∧ x.1 (Fin.last r) = 0}
  subset_box _ hx := σ.subset_box _ hx.1
  isBounded := σ.stabilize_isBounded
  isClosed := σ.stabilize_isClosed
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded σ.stabilize_isBounded σ.stabilize_isClosed hK hKc
  submersion _ hx := (σ.submersion _ hx.1).dropLast hx.2
  cut_submersive i j _ hx h1 h2 := (σ.cut_submersive i j _ hx.1 h1 h2).dropLast hx.2

end HigherBord
