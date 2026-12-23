/-
The bijection of the blocks at the vertices and edges of two shadows.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeBlocks
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexBlocks
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Gluing

/-!
# The blocks at vertices and edges

Let two 4-manifolds contain flat simple polyhedra as full subcomplexes, an isomorphism between
these respecting the centres.  The bijections of the blocks of vertices and of edges glue to one
bijection of their unions that extends the isomorphism, keeps the orientation and carries the
cells at two comparable faces onto the corresponding cells.

## Main results

* `HandleCalculus.exists_lowUnion`: the bijection of the unions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (restrict fullSet IsVertexIso)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F}

omit [FiniteDimensional ℝ E] [DecidableEq E] [FiniteDimensional ℝ F] in
/-- The cells at the images of incomparable faces are apart. -/
theorem dualCell_image_pair_eq_empty (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hinj : InjOn f X) (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    {s t : Finset E} (hs : s ∈ (restrict K X).faces) (ht : t ∈ (restrict K X).faces)
    (h₁ : ¬ t ⊆ s) (h₂ : ¬ s ⊆ t) :
    dualCell (derived K' c' hc') c₁' {f (c s), f (c t)} = ∅ := by
  have key : ∀ a b : Finset E, (a : Set E) ⊆ X → (b : Set E) ⊆ X →
      a.image f ⊆ b.image f → a ⊆ b := fun a b ha hb h x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hx))
    exact hinj (hb hy) (ha hx) hyx ▸ hy
  rw [← hcc s hs, ← hcc t ht]
  exact dualCell_pair_eq_empty (hiso.image_mem hs).1 (hiso.image_mem ht).1
    (fun h ↦ h₁ (key _ _ ht.2 hs.2 h)) fun h ↦ h₂ (key _ _ hs.2 ht.2 h)

/-- **The blocks at vertices and edges.**  They have an orientation keeping bijection that extends
the isomorphism and carries the cells at two comparable faces onto the corresponding cells. -/
theorem exists_lowUnion (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4) (ω' : K'.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hf : IsPiecewiseAffineBijOn f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r)) :
    ∃ H : E → F, IsPiecewiseAffineBijOn H
        (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ})
        (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2},
          dualCell (derived K' c' hc') c₁' {f (c τ)}) ∧
      EqOn H f (X ∩
        ⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ}) ∧
      HasSign ω ω' H
        (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ}) 1 ∧
      ∀ ρ ∈ (restrict K X).faces, ∀ τ ∈ (restrict K X).faces, ρ.card ≤ 2 → ρ ⊆ τ →
        H '' dualCell (derived K c hc) c₁ {c ρ, c τ} =
          dualCell (derived K' c' hc') c₁' {f (c ρ), f (c τ)} := by
  classical
  have hsing : ∀ v, ({v} : Finset E) ∈ K.faces → c {v} = v := fun v hv ↦ hc.apply_singleton hv
  have hinj : InjOn f X := hf.bijOn.injOn
  have hvert : ∀ v, ∃ H : E → F, ({v} : Finset E) ∈ K.faces → v ∈ X →
      IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {v})
          (dualCell (derived K' c' hc') c₁' {f v}) ∧
        EqOn H f (X ∩ dualCell (derived K c hc) c₁ {v}) ∧
        HasSign ω ω' H (dualCell (derived K c hc) c₁ {v}) 1 ∧
        ∀ τ ∈ K.faces, {v} ⊂ τ → (τ : Set E) ⊆ X →
          H '' dualCell (derived K c hc) c₁ {v, c τ} =
            dualCell (derived K' c' hc') c₁' {f v, f (c τ)} := fun v ↦ by
    by_cases h : ({v} : Finset E) ∈ K.faces ∧ v ∈ X
    · obtain ⟨H, hH⟩ := exists_vertexBlock hK hK' ω ω' hX hX' hfull hfull' hiso hf haff hcc hc₁
        hc₁' hcent h.1 h.2
      exact ⟨H, fun _ _ ↦ hH⟩
    · exact ⟨f, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩
  choose Hv hHv using hvert
  set L : Set (Finset E) := {τ ∈ (restrict K X).faces | τ.card ≤ 2}
  have hblock : ∀ i : L, ∃ h : E → F,
      (IsPiecewiseAffineBijOn h (dualCell (derived K c hc) c₁ {c (i : Finset E)})
          (dualCell (derived K' c' hc') c₁' {f (c (i : Finset E))}) ∧
        EqOn h f (X ∩ dualCell (derived K c hc) c₁ {c (i : Finset E)}) ∧
        HasSign ω ω' h (dualCell (derived K c hc) c₁ {c (i : Finset E)}) 1) ∧
      (∀ τ ∈ (restrict K X).faces, (i : Finset E) ⊆ τ →
        h '' dualCell (derived K c hc) c₁ {c (i : Finset E), c τ} =
          dualCell (derived K' c' hc') c₁' {f (c (i : Finset E)), f (c τ)}) ∧
      ∀ v ∈ (i : Finset E),
        EqOn h (Hv v) (dualCell (derived K c hc) c₁ {v, c (i : Finset E)}) := by
    rintro ⟨τ, ⟨hτ, hτX⟩, hτ2⟩
    dsimp only
    have hne := K.nonempty_of_mem_faces hτ
    rcases Nat.lt_or_ge τ.card 2 with h1 | h1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (by have := hne.card_pos; omega : τ.card = 1)
      obtain ⟨hb, hX₁, hs, hp⟩ := hHv v hτ (hτX (by simp))
      rw [hsing v hτ]
      refine ⟨Hv v, ⟨hb, hX₁, hs⟩, fun t ht hvt ↦ ?_, fun u hu ↦ ?_⟩
      · rcases eq_or_ne ({v} : Finset E) t with rfl | h
        · rw [hsing v hτ, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
            Finset.insert_eq_of_mem (Finset.mem_singleton_self _), hb.bijOn.image_eq]
        · exact hp t ht.1 (Finset.ssubset_iff_subset_ne.2 ⟨hvt, h⟩) ht.2
      · rw [Finset.mem_singleton.1 hu]
        exact eqOn_refl _ _
    · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 (le_antisymm hτ2 h1)
      obtain ⟨hv, hw⟩ := singleton_mem_of_pair hτ
      obtain ⟨hbv, hXv, hsv, hpv⟩ := hHv v hv (hτX (by simp))
      obtain ⟨hbw, hXw, hsw, hpw⟩ := hHv w hw (hτX (by simp))
      obtain ⟨H, hb, hX₁, hHv', hHw', hs, hp⟩ := exists_edgeBlock hK hK' ω ω' hX hX' hfull hfull'
        hiso hf haff hcc hc₁ hc₁' hcent hvw hτ hτX hbv hXv hsv hpv hbw hXw hsw hpw
      refine ⟨H, ⟨hb, hX₁, hs⟩, fun t ht hvt ↦ ?_, fun u hu ↦ ?_⟩
      · rcases eq_or_ne ({v, w} : Finset E) t with rfl | h
        · rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
            Finset.insert_eq_of_mem (Finset.mem_singleton_self _), hb.bijOn.image_eq]
        · exact hp t ht.1 (Finset.ssubset_iff_subset_ne.2 ⟨hvt, h⟩) ht.2
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hHv'
        · rw [Finset.mem_singleton.1 hu]
          exact hHw'
  choose h hh hexact hend using hblock
  set B : L → Set E := fun i ↦ dualCell (derived K c hc) c₁ {c (i : Finset E)}
  set B' : L → Set F := fun i ↦ dualCell (derived K' c' hc') c₁' {f (c (i : Finset E))}
  have hmeet : ∀ i j : L, B i ∩ B j =
      dualCell (derived K c hc) c₁ {c (i : Finset E), c (j : Finset E)} := fun i j ↦ by
    rw [dualCell_inter hc₁, Finset.singleton_union]
  have hmeet' : ∀ i j : L, B' i ∩ B' j =
      dualCell (derived K' c' hc') c₁' {f (c (i : Finset E)), f (c (j : Finset E))} := fun i j ↦ by
    rw [dualCell_inter hc₁', Finset.singleton_union]
  -- at a vertex of an edge the two bijections agree
  have hstep : ∀ i j : L, (i : Finset E) ⊆ (j : Finset E) →
      EqOn (h j) (h i) (B i ∩ B j) := fun i j hij ↦ by
    rcases eq_or_ne i j with rfl | hne
    · exact eqOn_refl _ _
    have hlt : (i : Finset E) ⊂ (j : Finset E) :=
      Finset.ssubset_iff_subset_ne.2 ⟨hij, fun he ↦ hne (Subtype.ext he)⟩
    have h2 := Finset.card_lt_card hlt
    have h0 := (K.nonempty_of_mem_faces i.2.1.1).card_pos
    have h3 : (j : Finset E).card ≤ 2 := j.2.2
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (by omega : (i : Finset E).card = 1)
    have hvK : ({v} : Finset E) ∈ K.faces := hv ▸ i.2.1.1
    have hci : c (i : Finset E) = v := by rw [hv, hsing v hvK]
    have hi : B i ∩ B j ⊆ dualCell (derived K c hc) c₁ {v, c (j : Finset E)} := by
      rw [hmeet, hci]
    have hi' : B i ∩ B j ⊆ dualCell (derived K c hc) c₁ {v, c (i : Finset E)} := by
      rw [hci, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
      exact inter_subset_left.trans (show B i ⊆ _ by simp only [B, hci, subset_rfl])
    exact ((hend j v (hij (hv ▸ Finset.mem_singleton_self v))).mono hi).trans
      ((hend i v (hv ▸ Finset.mem_singleton_self v)).mono hi').symm
  have hempty : ∀ i j : L, ¬ (i : Finset E) ⊆ j → ¬ (j : Finset E) ⊆ i →
      B i ∩ B j = ∅ ∧ B' i ∩ B' j = ∅ := fun i j hij hji ↦ by
    rw [hmeet, hmeet']
    exact ⟨dualCell_pair_eq_empty i.2.1.1 j.2.1.1 hji hij,
      dualCell_image_pair_eq_empty hiso hinj hcc i.2.1 j.2.1 hji hij⟩
  have heq : ∀ i j, EqOn (h i) (h j) (B i ∩ B j) := fun i j ↦ by
    by_cases hij : (i : Finset E) ⊆ j
    · exact (hstep i j hij).symm
    by_cases hji : (j : Finset E) ⊆ i
    · rw [inter_comm]
      exact hstep j i hji
    rw [(hempty i j hij hji).1]
    exact eqOn_empty _ _
  have hex : ∀ i j, B' i ∩ B' j ⊆ h i '' (B i ∩ B j) := fun i j ↦ by
    by_cases hij : (i : Finset E) ⊆ j
    · rw [hmeet, hmeet', hexact i _ j.2.1 hij]
    by_cases hji : (j : Finset E) ⊆ i
    · rw [image_congr (heq i j), inter_comm (B i), inter_comm (B' i), hmeet, hmeet',
        hexact j _ i.2.1 hji]
    rw [(hempty i j hij hji).2]
    exact empty_subset _
  have hfin : L.Finite := hK.1.subset fun τ hτ ↦ hτ.1.1
  have : Finite L := hfin.to_subtype
  have hBc : ∀ i, IsCompactPolyhedron (B i) := fun i ↦
    isCompactPolyhedron_dualCell (finite_derived hK.1)
  obtain ⟨H, hH, hHi⟩ := exists_bijOn_glue hBc (fun i ↦ (hh i).1) heq hex
  have hU : (⋃ τ ∈ L, dualCell (derived K c hc) c₁ {c τ}) = ⋃ i : L, B i := biUnion_eq_iUnion _ _
  have hU' : (⋃ τ ∈ L, dualCell (derived K' c' hc') c₁' {f (c τ)}) = ⋃ i : L, B' i :=
    biUnion_eq_iUnion _ _
  rw [hU, hU']
  refine ⟨H, hH, ?_, hasSign_glue hK.1
    (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs) hBc
    (fun i ↦ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset) hHi
    fun i ↦ (hh i).2.2, fun ρ hρ τ hτ hρ2 hρτ ↦ ?_⟩
  · rintro x ⟨hxX, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hHi i hi).trans ((hh i).2.1 ⟨hxX, hi⟩)
  · rw [((hHi ⟨ρ, hρ, hρ2⟩).mono (dualCell_anti (by simp))).image_eq]
    exact hexact ⟨ρ, hρ, hρ2⟩ τ hτ hρτ

end HandleCalculus
