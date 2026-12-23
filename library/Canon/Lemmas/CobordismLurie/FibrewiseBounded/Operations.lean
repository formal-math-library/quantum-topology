import Canon.CobordismLurie.FibrewiseSimplex

/-!
# Pullback, cutting and union of fibrewise bounded families of bordisms

The conditions on a fibrewise bounded family are inherited by its pullback along a map of
extended simplices, by its part over the boxes of selected intervals, and by the union of
finitely many disjoint families with the same intervals.  The statements about submersions and
vertical tangent spaces need no boundedness and are stated for a set `M` with the hypothesis that
they use.
-/

open HigherBord

namespace CobordismLurie

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-! ### Pullback along maps of extended simplices -/

/-- The submersion of a set onto the extended simplex is kept by pullback along the map induced
by a map of vertex sets. -/
theorem submersion_preimage_map {M : Set (Total r d l)}
    (hsub : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
      (simplexDirection l) x.toAmbient)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) (hx : Total.map f x ∈ M) :
    IsSubmersiveOnAt (n + m) (Total.toAmbient '' (Total.map f ⁻¹' M)) (simplexProj r d m)
      (simplexDirection m) x.toAmbient := by
  rw [← Ambient.map_preimage_image]
  have h := hsub _ hx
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

/-- The submersivity of the projection to the later coordinates is kept by pullback along the map
induced by a map of vertex sets. -/
theorem cut_preimage_map {M : Set (Total r d l)} (f : Fin (m + 1) → Fin (l + 1)) (i : Fin d)
    (x : Total r d m)
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj r d l i)
      (Submodule.prod ⊤ (simplexDirection l)) (Total.map f x).toAmbient) :
    IsSubmersiveOnAt (n + m) (Total.toAmbient '' (Total.map f ⁻¹' M)) (cutProj r d m i)
      (Submodule.prod ⊤ (simplexDirection m)) x.toAmbient := by
  rw [← Ambient.map_preimage_image]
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

/-- Pullback along the map induced by a map of vertex sets does not change the vertical tangent
spaces of a set submersed onto the extended simplex. -/
theorem verticalSpace_preimage_map {M : Set (Total r d l)}
    (hsub : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
      (simplexDirection l) x.toAmbient)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) (hx : Total.map f x ∈ M) :
    verticalSpace (Total.map f ⁻¹' M) x = verticalSpace M (Total.map f x) := by
  obtain ⟨-, c, F, -, hF, -, hT⟩ := hsub _ hx
  rw [Total.toAmbient_map] at hF hT
  have hsurj : ∀ y : Fin c → ℝ, ∃ e' : Ambient r d m,
      fderiv ℝ F (Ambient.map r d f x.toAmbient) (Ambient.map r d f e') = y := by
    intro y
    obtain ⟨e, rfl⟩ := hF.2.1 y
    obtain ⟨e', e₀, he₀, rfl⟩ := Ambient.exists_map_add f
      (LinearMap.ker (fderiv ℝ F (Ambient.map r d f x.toAmbient) : Ambient r d l →ₗ[ℝ] Fin c → ℝ))
      (fun h hh => by
        obtain ⟨e, he, hpe⟩ := hT h hh
        exact ⟨e, by simpa using he, hpe⟩) e
    refine ⟨e', ?_⟩
    have : fderiv ℝ F (Ambient.map r d f x.toAmbient) e₀ = 0 := by simpa using he₀
    rw [map_add, this, add_zero]
  have hmem : Ambient.map r d f x.toAmbient ∈ Total.toAmbient '' M := ⟨_, hx, rfl⟩
  unfold verticalSpace
  rw [← Ambient.map_preimage_image, tangentSpace_preimage_linear (Ambient.map r d f) hmem hF hsurj,
    Total.toAmbient_map]
  ext a
  simp only [Submodule.mem_comap]
  have : (Ambient.map r d f : Ambient r d m →ₗ[ℝ] Ambient r d l)
      ((LinearMap.id.prodMap (LinearMap.inl ℝ (Fin d → ℝ) (Fin (m + 1) → ℝ))) a) =
      (LinearMap.id.prodMap (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) a := by
    change Ambient.map r d f (a.1, a.2, 0) = (a.1, a.2, 0)
    rw [Ambient.map_apply, map_zero]
  rw [this]

namespace FibPBordSimplex

/-- The members of a pullback are members of the family, so their images in `V` are bounded. -/
theorem spatial_isBounded_fibre (σ : FibPBordSimplex r n d k l) (f : Fin (m + 1) → Fin (l + 1))
    (s : ExtSimplex m) :
    Bornology.IsBounded
      (Prod.fst '' {x : Total r d m | x ∈ Total.map f ⁻¹' σ.M ∧ x.2.2 = s}) := by
  refine (σ.isBounded_fibre (ExtSimplex.map f s)).subset ?_
  rintro v ⟨x, ⟨hx, rfl⟩, rfl⟩
  exact ⟨Total.map f x, ⟨hx, rfl⟩, rfl⟩

/-- A pullback is closed in `V` times the pulled back boxes. -/
theorem spatial_isClosed (σ : FibPBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) (hx : x ∈ closure (Total.map f ⁻¹' σ.M))
    (hbox : x.2 ∈ boxFamily fun i => (σ.I i).spatial f) : Total.map f x ∈ σ.M :=
  σ.isClosed _ ((Total.continuous_map f).closure_preimage_subset _ hx) hbox

/-- A pullback is proper over the pulled back boxes. -/
theorem spatial_proper (σ : FibPBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (K : Set ((Fin d → ℝ) × ExtSimplex m))
    (hK : K ⊆ boxFamily fun i => (σ.I i).spatial f) (hKc : IsCompact K) :
    IsCompact (Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' K) := by
  set φ : (Fin d → ℝ) × ExtSimplex m → (Fin d → ℝ) × ExtSimplex l :=
    fun q => (q.1, ExtSimplex.map f q.2)
  have hφc : Continuous φ :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)
  have hK2 : φ '' K ⊆ boxFamily σ.I := by
    rintro _ ⟨q, hq, rfl⟩
    exact hK hq
  have hC : IsCompact (σ.M ∩ Prod.snd ⁻¹' (φ '' K)) := σ.proper _ hK2 (hKc.image hφc)
  refine ((hC.image continuous_fst).prod hKc).of_isClosed_subset ?_ ?_
  · have h1 : Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' K =
        Total.map f ⁻¹' (σ.M ∩ Prod.snd ⁻¹' (φ '' K)) ∩ Prod.snd ⁻¹' K := by
      ext x
      exact ⟨fun h => ⟨⟨h.1, x.2, h.2, rfl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h1]
    exact (hC.isClosed.preimage (Total.continuous_map f)).inter
      (hKc.isClosed.preimage continuous_snd)
  · rintro x ⟨hxM, hxK⟩
    exact ⟨⟨Total.map f x, ⟨hxM, x.2, hxK, rfl⟩, rfl⟩, hxK⟩

/-! ### Parts over the boxes of selected intervals -/

/-- The members of a part of a family have bounded image in `V`. -/
theorem inter_isBounded_fibre (σ : FibPBordSimplex r n d k l) (J : Set (Total r d l))
    (s : ExtSimplex l) :
    Bornology.IsBounded (Prod.fst '' {x : Total r d l | x ∈ σ.M ∩ J ∧ x.2.2 = s}) :=
  (σ.isBounded_fibre s).subset (Set.image_mono fun _ h => ⟨h.1.1, h.2⟩)

/-- The part over the boxes of selected intervals is closed in `V` times these boxes. -/
theorem simplicial_isClosed (σ : FibPBordSimplex r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (x : Total r d l)
    (hx : x ∈ closure (σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i)))
    (hbox : x.2 ∈ boxFamily fun i => (σ.I i).reindex (g i)) :
    x ∈ σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i) :=
  ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) (boxFamily_reindex_subset σ.I g hbox),
    hbox⟩

/-- The part over the boxes of selected intervals is proper over these boxes. -/
theorem simplicial_proper (σ : FibPBordSimplex r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (K : Set ((Fin d → ℝ) × ExtSimplex l))
    (hK : K ⊆ boxFamily fun i => (σ.I i).reindex (g i)) (hKc : IsCompact K) :
    IsCompact (σ.M ∩ Prod.snd ⁻¹' (boxFamily fun i => (σ.I i).reindex (g i)) ∩
      Prod.snd ⁻¹' K) := by
  have h : σ.M ∩ Prod.snd ⁻¹' (boxFamily fun i => (σ.I i).reindex (g i)) ∩ Prod.snd ⁻¹' K =
      σ.M ∩ Prod.snd ⁻¹' K := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩⟩
  rw [h]
  exact σ.proper K (hK.trans (boxFamily_reindex_subset σ.I g)) hKc

/-- The part over the boxes of selected intervals is submersed onto the extended simplex. -/
theorem simplicial_submersion (σ : FibPBordSimplex r n d k l)
    (I' : ∀ i : Fin d, IntSimplex (k' i) l) (x : Total r d l) (hx : x ∈ σ.M)
    (hbox : x.2 ∈ boxFamily I') :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' boxFamily I'))
      (simplexProj r d l) (simplexDirection l) x.toAmbient := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I'
  rw [Total.image_inter_box σ.M I' hW]
  exact (σ.submersion x hx).inter_open hWo ((hW x).2 hbox)

/-- The part over the boxes of selected intervals is cut transversally over these intervals. -/
theorem simplicial_cut_submersive (σ : FibPBordSimplex r n d k l)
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

/-! ### Disjoint unions -/

/-- In a finite family of disjoint fibrewise bounded families with the same intervals each point
of one of them has an open neighbourhood in the ambient vector space in which the union is that
one family. -/
theorem exists_isOpen_iUnion_inter {ι : Type*} [Finite ι] (I : ∀ i : Fin d, IntSimplex (k i) l)
    (σ : ι → FibPBordSimplex r n d k l) (hI : ∀ β, (σ β).I = I)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (β : ι) (x : Total r d l) (hx : x ∈ (σ β).M) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' (σ β).M ∩ W = Total.toAmbient '' (⋃ γ, (σ γ).M) ∩ W := by
  have hnot : x ∉ closure (⋃ γ : {γ : ι // γ ≠ β}, (σ γ.1).M) := by
    have hxbox : x.2 ∈ boxFamily I := hI β ▸ (σ β).subset_box x hx
    rw [closure_iUnion_of_finite]
    intro hmem
    obtain ⟨⟨γ, hγ⟩, hxγ⟩ := Set.mem_iUnion.1 hmem
    have hxM : x ∈ (σ γ).M := (σ γ).isClosed x hxγ ((hI γ).symm ▸ hxbox)
    exact Set.disjoint_left.1 (hdisj hγ) hxM hx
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

/-- A finite union of disjoint fibrewise bounded families with the same intervals is one. -/
theorem exists_iUnion {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → FibPBordSimplex r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) :
    ∃ τ : FibPBordSimplex r n d k l, τ.I = I ∧ τ.M = ⋃ β, (σ β).M := by
  refine ⟨{ I := I
            M := ⋃ β, (σ β).M
            subset_box := ?_
            isBounded_fibre := ?_
            isClosed := ?_
            proper := ?_
            submersion := ?_
            cut_submersive := ?_ }, rfl, rfl⟩
  · intro x hx
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    exact hI β ▸ (σ β).subset_box x hβ
  · intro s
    refine ((Bornology.isBounded_iUnion).2 fun β => (σ β).isBounded_fibre s).subset ?_
    rintro v ⟨x, ⟨hx, hs⟩, rfl⟩
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨β, x, ⟨hβ, hs⟩, rfl⟩
  · intro x hx hbox
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨β, (σ β).isClosed x hβ ((hI β).symm ▸ hbox)⟩
  · intro K hK hKc
    rw [Set.iUnion_inter]
    exact isCompact_iUnion fun β => (σ β).proper K ((hI β).symm ▸ hK) hKc
  · intro x hx
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    obtain ⟨W, hW, hxW, hWeq⟩ := exists_isOpen_iUnion_inter I σ hI hdisj β x hβ
    exact ((σ β).submersion x hβ).congr_inter hW hxW hWeq
  · intro i j x hx h1 h2
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    obtain ⟨W, hW, hxW, hWeq⟩ := exists_isOpen_iUnion_inter I σ hI hdisj β x hβ
    have hIβ := hI β
    subst hIβ
    exact ((σ β).cut_submersive i j x hβ h1 h2).congr_inter hW hxW hWeq

end FibPBordSimplex

end CobordismLurie
